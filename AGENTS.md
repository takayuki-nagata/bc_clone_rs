# bc_clone_rs: Design, Verification Architecture & Agent Guide

This document describes the architecture, numerical algorithms, and verification strategy of
`bc_clone_rs`, a Rust implementation of the POSIX `bc` calculator (binary: `bc_clone`). It is the
reference for both human contributors and AI coding agents.

> Development history: v0.1.0–v0.3.0 were written by the Antigravity agent. From v0.4.0 the project
> is developed with Claude Code. Statements in this file are kept in sync with the code; when you
> change behavior or verification coverage, update this file in the same commit.

## Specification

- **Authoritative specification**: POSIX.1-2024 (Issue 8), `bc` utility —
  <https://pubs.opengroup.org/onlinepubs/9799919799/utilities/bc.html>.
- Where POSIX leaves behavior undefined or unspecified, `bc_clone` chooses behavior close to
  GNU `bc` 1.08 and documents it as implementation-defined in `docs/COMPATIBILITY.md`.
- The GNU extensions listed in `docs/COMPATIBILITY.md` §4 (multi-letter names, relational
  expressions as statements, `return` without parentheses, one-line function bodies) are accepted
  by default; `-s` rejects and `-w` warns about them. `else`, `print`, `continue`, `&&` and the
  other GNU additions are not supported.
- The executable specification in `crates/bc_spec` encodes POSIX and these implementation-defined
  choices as a function from input bytes to stdout, stderr and exit status. It is the primary
  oracle of the differential tests; GNU `bc` remains a secondary check of the specification.
- Results of the `-l` math library are defined as the mathematically exact value truncated toward
  zero at the current `scale`; GNU `bc` output is *not* the oracle for these functions.

## Workspace Layout

```mermaid
graph TD
    CLI[crates/bc_cli: CLI & REPL] --> Core[crates/bc_core: no_std + alloc engine]
    CAPI[crates/bc_c_api: C ABI staticlib] --> Core
    Zephyr[crates/bc_zephyr: Zephyr RTOS app logic] --> Core
    QEMU[crates/bc_qemu_riscv32: bare-metal self-test] --> Core
    Wasm[examples/wasm_web_app/crate: wasm-bindgen] --> Core
    CLI & CAPI & Zephyr & QEMU & Wasm --> Info[crates/bc_build_info: version and commit]
    Core --> Parser[parser/: Lexer + Pratt parser]
    Core --> Eval[eval/: Evaluator]
    Core --> Math[math.rs: BCNum]
    Core --> MathLib[mathlib/: certified -l library]
    Core --> Kernels[verified_kernels.rs: dual-mode kernels]
```

| Path | Role |
|---|---|
| `crates/bc_core` | `#![no_std]` + `alloc` engine: lexer, parser, evaluator, arithmetic, math library (`mathlib/`) |
| `crates/bc_cli` | `bc_clone` binary: option parsing (arguments as bytes), file/stdin processing, interactive REPL, exit status (failed writes included); SIGINT and, on Unix, SIGPIPE keep their default action |
| `crates/bc_c_api` | C ABI (`include/bc_core.h`): `bc_eval`, `bc_eval_callback`, `bc_session_*`, `bc_version` |
| `crates/bc_zephyr` | Zephyr RTOS application logic (self-tests, serial REPL); C trampoline in `examples/zephyr_app` |
| `crates/bc_qemu_riscv32` | Bare-metal RISC-V 32 self-test runner for QEMU `virt`: a library (the self-tests, the nesting workloads, the M5Stamp measurement loop, the serial writer, the peak-counting allocator), which the host's unit tests run and the M5Stamp C3 application uses too, and a riscv32-only binary with the hardware glue, whose dependencies are behind the default feature `bin` |
| `crates/bc_build_info` | `no_std` constants `VERSION`, `COMMIT` and `VERSION_LINE` (`bc_clone 0.5.0 (a916de2)`), which every front end displays (`bc_clone -v`, `bc_version()`, Wasm `version()`, the embedded banners). Its `build.rs` reads the commit from git (`-dirty`, `unknown`, or `BC_CLONE_GIT_COMMIT`) and never fails the build; the decisions are in `src/commit.rs`, which `build.rs` includes with `#[path]` and the library's unit tests run on a fake git. `bc_core` does not depend on it, so a new commit does not rebuild the engine or disturb the Verus and mutants caches |
| `crates/bc_spec` | Executable formal specification: Verus `spec fn`s from input bytes to stdout, stderr and exit status, compiled by `exec_spec_verified!` into the reference interpreter `bc_spec_oracle` (`scripts/build_spec_oracle.sh`). A workspace member outside `default-members`: `cargo verus verify -p bc_spec` checks it, and a normal `cargo build` compiles the oracle, because `verus!` erases the specifications |
| `crates/bc_inventory` | Verification tool: assigns every production function of the workspace and the examples to the tier that covers it (Verus, assumed by Verus, Kani, Miri, branch-free shim) from its `// coverage:` tag, and writes `docs/VERIFICATION_INVENTORY.md`; `--check` fails when that file is out of date. The rules are `spec fn`s in `src/rules.rs`, and the decisions are verified against them (`cargo verus verify -p bc_inventory`); the source reader (`syn`) and the writer are checked by tests |
| `examples/m5stamp_c3` | ESP32-C3 bare-metal app (`esp-hal`), outside the workspace: a library (the self-test report and the stack budget, the serial REPL), which the host's unit tests run, and an ESP32-C3-only binary with the hardware glue. It runs the QEMU runner's self-tests and workloads (`bc_qemu_riscv32` without `bin`) |
| `examples/wasm_web_app` | Browser frontend backed by `bc_core` compiled to `wasm32-unknown-unknown` |

## Core Engine (`crates/bc_core`)

### Lexer and parser (`src/parser/`)
- The lexer is proved against the specification's `lex`: `Lexer::rest` is the tokens not yet
  returned, and `try_get_next_token` and `try_peek_token` take a token off it or look into it. It
  assumes the one-line wrappers `ascii_string` and `copy_bytes`.
- The lexer works on bytes, which need not be UTF-8. It tracks line numbers and handles
  `/* */` comments, strings, and backslash-newline continuation. A string keeps its bytes
  (`Node::Str(Vec<u8>)`). An illegal character is the well-formed UTF-8 sequence
  that starts at that byte, or the byte alone (`verified_utf8_char_len`).
- The parser is recursive descent, with Pratt precedence climbing for expressions. Assignment and
  `^` are right-associative. Precedence and associativity come from `verified_pratt_infix_info`.
  Its functions are proved to terminate: each decreases `16 × (tokens left) + level`, where the
  level orders the functions that call each other before consuming a token (the measure of
  `bc_spec::parser_fuel`), and each loop consumes a token per round.
- The syntax trees of a unit are a flat arena, `Code { nodes: Vec<Node> }`, with `usize` children.
  It has the variants and the indices of the specification's arena: the parser adds a node
  exactly when the specification's `add_node` does. Dropping or copying it does not recurse.
  A defined function, `FunctionDef { code: Rc<Code>, def }`, shares the arena of its unit, so a
  call does not copy the body, and a running body survives its redefinition; the arena stays
  in memory while a function defined in it does.
- Fallible API: `Lexer::try_get_next_token`, `Lexer::try_peek_token`, `Parser::try_new`,
  `Parser::try_parse_program`.
  `quit` makes `try_parse_program` return `Err(BcError::Quit)` so execution stops at that point, as
  POSIX requires.

### Numbers (`src/math.rs`)
- `BCNum { coeff: BigInt, scale: usize }` represents `coeff × 10^-scale`. Arithmetic follows the
  POSIX scale rules. The scale and shift computations are delegated to kernels in
  `verified_kernels.rs`.
- `add`, `sub`, `mul`, `try_div`, `try_mod_op`, `try_pow`, `try_sqrt`, `length`, `scale_func`,
  `cmp_val` (comparison) and `from_digit_values` (the value of a constant) are written inside
  `verus!` and proved to compute the L0 operations of `spec_num` and `bc_spec` (`spec_add`, …,
  `spec_pow`, `is_isqrt`, `is_digit_count`, `spec_horner`, through `BCNum::val`), given scales of
  at most `BC_SCALE_MAX`. They use `BigInt` only through `bigint.rs`, which derives every
  operation in verified code from nine primitives in `trusted_bigint.rs` (`+`, `-`, `*`, the
  truncating quotient and remainder, comparison, clone, the conversions from `u64` and to `i64`,
  and the bit length). Verus assumes those one-line wrappers correct; each is checked by a test,
  the arithmetic ones on multi-limb values against the specification's decimal arithmetic and,
  for long products, against schoolbook multiplication. The output `format_bytes` (`src/format.rs`) is
  proved to write the specification's `l0_format` of the value for every `obase` from 2 to
  `BC_BASE_MAX`. Constants are read with the verified `math::literal_digit_values`, by the
  evaluator and by the public `BCNum::try_from_string` alike.
- Public API: nothing checks the scale bound of these operations at run time, so they are
  `pub(crate)`, as are `format_bytes` and the `-l` functions; the evaluator is their only
  caller. Outside the crate a `BCNum` is built with `new`, `zero` or `try_from_string` and
  printed with `try_format_obase`. These two conversions check their preconditions in verified
  code (`from_digit_values_checked`, `checked_format_bytes`) and return `BaseOutOfRange` or
  `ScaleTooLarge`. Do not make a function with a `requires` clause public.
- Fallible API: `try_from_string`, `try_format_obase` (public), and inside the crate `try_div`,
  `try_mod_op`, `try_pow`, `try_sqrt`. The panicking wrappers (`from_string`, `format_obase`,
  `div`, `pow`, …) are compiled only under `cfg(test)`, as are `Lexer::get_next_token`,
  `Parser::new`, `Parser::parse_program`, `Evaluator::evaluate`, and
  `Evaluator::execute`.
- Output for `obase != 10` uses exact `BigInt` arithmetic. The number of fractional digits is the
  smallest `k` with `obase^k >= 10^scale`, so no floating point or `libm` is needed.

### Math library (`-l`, `src/mathlib/`)
Every function computes a **ball** (midpoint and radius in ulps of a working precision) that
provably contains the exact value. Each ball operation carries its own error bound, and series
add a bound on their omitted tail. `certified_trunc` returns the truncation to `scale` only if
every value in the ball truncates to it; otherwise `certify` doubles the guard digits and
recomputes (Ziv's strategy). Exact results (`s(0)`, `c(0)`, `a(0)`, `e(0)`, `l(1)`, `j(n,0)`) are
returned directly; every other result is transcendental, so the loop ends.
`docs/MATH_ERROR_BOUNDS.md` derives every bound.

| Function | Algorithm (as implemented) |
|---|---|
| π, ln 2 (internal) | Machin's formula `π = 16·atan(1/5) − 4·atan(1/239)` and `ln 2 = 2·artanh(1/3)`, summed with exact integer terms (`arc_inv`) |
| `s(x)`, `c(x)` | Reduce `x` by the integer multiple of 2π nearest to it, with π carrying one extra digit per integer digit of `x` (`reduce_angle`), then the Taylor series |
| `a(x)` | For `|x| > 1` use `π/2 − atan(1/|x|)`. Then four argument halvings `y/(1+√(1+y²))`, the Taylor series, and multiply by 16 |
| `l(x)` | Write `x = m·2^k` with `m` in `[0.7, 1.43)`, then `ln m = 2·artanh((m−1)/(m+1))`, plus `k·ln 2` |
| `e(x)` | Write `x = n·ln2 + r`, the Taylor series for `e^r`, then multiply by `2^n`. Results that truncate to 0 are returned without computation; `|x|` above `EXP_ARG_MAX` is an error |
| `j(n,x)` | Power series of `J_n`; for negative orders, `J_{-n} = (-1)^n J_n`. Orders large enough that the result truncates to 0 return 0 without computation |

Accuracy contract: every result is the exact value truncated toward zero
(`docs/COMPATIBILITY.md` §3.4). Verus proves this in place for all six functions (`bc_sin`,
`bc_cos`, `bc_atan`, `bc_ln`, `bc_exp`, `bc_bessel`): an `Ok` result has the caller's scale and is
the exact value truncated toward zero at that scale. The proof covers the ball operations, the
truncation decision and the retry loop (`certify`), the constants, every series with its tail
bound, and every argument reduction (lemmas in `real_arith.rs` and `mathlib/`). It assumes the
facts of real analysis stated as axioms in `trusted_math.rs`, and it is partial correctness (that
a series loop ends is argued in `docs/MATH_ERROR_BOUNDS.md`, not proved). The tests remain
(`mathlib::tests`, and `test_math_library_against_high_precision_oracle`, which compares with GNU
bc at `scale + 100`).
GNU's own results are *not* exact at the requested scale. When you change a function, keep its
section of `docs/MATH_ERROR_BOUNDS.md` in sync.

### Evaluator (`src/eval/`)
- Expressions and statements run on an explicit stack of frames (`eval/machine.rs` and its submodules), so their
  nesting does not use the native stack. A frame is what remains of one syntactic form once a sub-computation has
  a result; the proof relates it to the specification's `bc_spec::den::K` and keeps the meaning
  of the stack (`den`) equal to the result of the whole evaluation, so `eval_ref` has the same
  theorem as when it recursed; `exec_ref` likewise. Function calls are frames too (the
  arguments, the running body and the caller's saved state), and so are the arguments of the
  `-l` functions, so recursion depth is bounded by `max_eval_depth` and the heap, not by the
  native stack. The parser still recurses, within `max_depth`.
- The fast path (`eval/machine/quick.rs`) runs a call-free expression, or a statement made of
  them, by native recursion when it is at most `QUICK_BUDGET` (8) levels deep: it saves the
  frames of the common shallow cases, and its recursion is bounded by the budget, not by the
  input. Verus checks the bound: every function of the fast path decreases `(b, stage)`, where
  `b` is the budget left and `stage` orders the functions that pass the same `b` on, and only
  the loop of `while` and `for` in `quick_loop` is exempt (it need not end). The check of
  whether a statement may take the fast path looks at no more than `QUICK_STMTS` (64)
  statement nodes, the enclosing ones included, and leaves a larger statement to the machine,
  which checks each statement inside again; so the check made at each step looks at a bounded
  number of nodes however wide a block is (a block skipped by `if (0)` is not scanned on every
  pass of a loop). Its functions have the theorems of the machine's steps (`bs_ev`, `bs_exec`,
  …), and it counts the levels of `max_eval_depth` as the machine does. A shortcut whose recursion
  grows with the input (such as one argument after another, which `push_sub` therefore leaves
  to the machine) must not be added.
- Dynamic scoping: each variable or array name maps to a stack. Function parameters and `auto`
  locals push a new entry on entry. `BTreeMap` keeps the storage `no_std`-friendly and deterministic.
- `Evaluator::leave_call` pops the parameter and `auto` frames and restores the caller's
  control-flow flags and invocation `ibase` on every return path of a call, including `Err`
  returns (`ret_call` in `eval/machine/func.rs`). It is called explicitly (there is no RAII guard, which Verus cannot
  reason about), so a panic inside a call would leave the frames pushed; `bc_core` must not
  panic.
- Output goes through the `BcWriter` trait. `WrappedStdout` wraps long numbers at 70 columns with
  `\` + newline, as POSIX requires. The wrapping itself is `format::wrap_output`, verified against
  the specification's `write_wrapped`; `write_str` passes its result to the writer in one call.
- Fallible API: `Evaluator::try_evaluate`, `Evaluator::try_execute`.
- The evaluator's state (variables, arrays, functions, registers, flags, output streams) is
  `pub(crate)`, so `Evaluator::inv` is established by `new` (the verified `with_streams`) and
  kept by the verified functions alone, the public setters included; the documentation of
  `inv` gives the argument. Front ends configure it (`configure`, which `bc_clone` uses and which keeps the specification's initial state, or `set_scale`, `max_depth`, `max_eval_depth`, `extension_policy`) and use
  `stderr_writer`, `request_quit`, `clear_quit` and `reset_control_flags`; do not add a method
  that stores a number without going through the verified storage layer.

### Error handling contract
- `bc_core` itself never needs to panic on user input. Every syntax or runtime error must be
  reachable as an `Err` from the `try_*` APIs.
- `lib.rs` denies `clippy::unwrap_used`, `expect_used`, `panic`, and the lossy-cast lints outside
  tests. Every remaining exception is an `#[allow(..., reason = "...")]` that names the invariant
  justifying it (the Verus-proved casts in `verified_kernels.rs`, `math.rs` and `mathlib/`). Do not replace an `unwrap` with a silent default (`unwrap_or(0)`):
  return an error or derive the value so that no default is needed.
- Clippy lints the code inside `verus!` as well (a normal build erases only the specifications
  and proofs). Allow a style lint on the function that needs it, with its reason (Ghost
  arguments, a binding used only by the proof, no `let` chains in Verus), not on a module.
- Front ends must not rely on unwinding: `catch_unwind` does not work under `panic = "abort"` or on
  `wasm32-unknown-unknown`.
- Errors are typed: `BcError` (`Quit`, `Syntax`, `Runtime { kind: RuntimeError, func }`) in
  `src/error.rs`. Do not match on message strings.
- `src/driver.rs` is the only place that turns input into executed units. `UnitAccumulator`
  groups lines into units, `SourceUnits` splits a whole text into units one at a time,
  `Evaluator::run_unit` / `run_next_unit` / `run_source` parse and execute them, `InputRun`
  runs `bc_clone`'s inputs in order one unit at a time and gives its exit status, `Session`
  (`driver/session.rs`) owns the evaluator of the C API's and Wasm's sessions and one-shot
  evaluations, runs input after input and sets the scale, the extension policy and the limits
  between them, `SerialRepl` (`driver/serial.rs`) owns that of the embedded serial REPLs, edits their lines and groups them into units, and diagnostics are written in the format of `docs/COMPATIBILITY.md` §3.2. `run_unit` parses with
  the verified `parse_unit_ref`, and `run_parsed` executes the statements and writes every
  diagnostic. A unit starts at depth 0 with the evaluation limit its caller passes (the
  evaluator's own `max_eval_depth`, or the one `InputRun`, `Session` or `SerialRepl` holds),
  as the specification's `unit_start` takes it from the options, so the theorems need not
  know that earlier units left the limit unchanged. Every front end (CLI,
  C API, Zephyr, QEMU, ESP32-C3, Wasm) uses this driver, so error recovery is identical on all
  targets. The driver takes bytes; the CLI and the C API pass their input without decoding it.
- Recursion is bounded: `Evaluator::max_depth` limits the depth of the syntax tree (checked while
  parsing, the only part whose native recursion grows with the input), and `Evaluator::max_eval_depth` the number of
  levels evaluated at once, function calls included, on the heap (`eval/machine.rs` and its
  submodules). Each front end sets the first for the stack it runs on (`bc_cli` runs the engine on a 512 MiB-stack
  thread) and the second for the heap (`bc_cli`: 2 000 000, about 320 bytes a level; the other
  targets use one limit for both). Do not add a recursive walk over the arena: the trees in it
  can be as deep as `max_depth`, and evaluation must not use more native stack than the fast
  path's constant budget.
- `bc_cli` additionally wraps each unit in `catch_unwind` (each call of `InputRun::run_next_unit`,
  and of `InputRun::run_line` in the REPL). A panic there is a bug in
  `bc_core`; it is reported as `bc_clone: internal error: …` and counted as a failed unit
  (`InputRun::record_unmodeled`, which ends `InputRun`'s theorem). After such a panic the
  evaluator's state may be inconsistent (frames of an interrupted call are not popped), and so
  may the `InputRun` of a step that panicked; the position of its units has already moved past
  the line being read, so the loop still ends.

## Verified Kernels (`src/verified_kernels.rs`)

Small pure functions are defined once with `dual_verified!` (defined in the trusted
`trusted_dual.rs`: the normal expansion is assumed to keep the body Verus checked):

- under Verus (`cfg(verus_keep_ghost)`), they expand inside `verus! {}` with their
  `requires`/`ensures` contracts;
- under normal builds, the same bodies compile as `#[inline]` functions that are called from
  production code.

Examples are the POSIX scale and shift computations for `+ - * / sqrt ^`, digit parsing,
`ibase`/`obase` clamping, the `WrappedStdout` column step, lexer cursor and lookahead bounds, the
UTF-8 sequence length of an illegal character, Pratt
precedence, the C-FFI buffer-capacity check, the C API's status of a run, the number of an extension policy (C API and Wasm), the serial REPLs' character class and line-editing action, the value written to QEMU's test device, the M5Stamp C3's stack budget, the run-once of the `no_std` heaps (`verified_init_once`, a generic function written in `verus!`), the Zephyr console's input, the step of the stack-painting loops, the allocation counters of the measurement allocator, the CLI argument
class, the length of an option letter and the exit status, and the REPL block-completeness scanner.

A kernel with a loop cannot go through `dual_verified!`, whose normal expansion keeps the body
as written; such a kernel (the REPL block scanner, `verified_cli_parse_options`) and the `spec fn`s
that kernel contracts use (`cli_parse`, `is_version_option`) are written directly in `verus!`,
which a normal build compiles with the specifications, invariants and proofs erased.
`verified_cli_parse_options` reads the options of `bc_clone` from the classes of its arguments
and is proved equal to the recursive specification `cli_parse`; `run_app` classifies the
arguments and calls it.

**Preconditions are not checked at runtime; callers establish them.** Several kernels require
`scale <= MAX_VERIFIED_SCALE` (10^9). The evaluator maintains the invariant "every `BCNum` scale is
at most `BC_SCALE_MAX` (= `MAX_VERIFIED_SCALE`)":

- the `scale` register is clamped by `verified_clamp_register`;
- `%` and `^` return `scale too large` instead of producing a larger scale;
- numeric literals with more fractional digits are rejected.

Decimal shifts go through `math::pow10_within`, whose precondition `n <= u32::MAX` Verus checks
at every call in verified code (all of `math.rs`, `format.rs`, `eval/` and `mathlib/`). The
`-l` functions require scales of at most `MAX_VERIFIED_SCALE`, which their verified callers
`Evaluator::finish_math1` and `finish_bessel` establish from `Evaluator::inv`. Review any new code that creates a `BCNum` scale against
this invariant.

A kernel is `pub` only if a front end calls it; of those, only `verified_repl_block_completeness`,
`verified_next_word` and `verified_init_once` have a precondition. Every call of a function with
a `requires` clause is in verified code, except the following, whose preconditions are argued
here but not proved:

- The CLI's `count_open_braces` and `is_block_incomplete`, compiled only for tests and Kani, call
  `verified_repl_block_completeness`, which requires at most 10^9 bytes.
- The QEMU runner's `for_each_word` and `first_unpainted` call `verified_next_word`, which
  requires `word < to`, only inside a loop whose condition is `word < to`.
- The `no_std` `init_heap_if_needed` of the C API and Zephyr calls `verified_init_once`, which
  requires `init.requires(())`; a closure declared outside `verus!` has no precondition.
- The trusted glue. `WrappedStdout::write_str` passes its column to `format::wrap_output`; the
  column is 0 or a column that `wrap_output` returned, so at most `POSIX_WRAP_COL_LIMIT`.
  The public `run_unit`, `run_next_unit`, `run_source`, `UnitAccumulator::push_line`,
  `InputRun::start_input`, `InputRun::start_line_input`, `InputRun::run_line`,
  `InputRun::run_next_unit`, `Session::run` and `Session::eval_line` are `external_body`
  wrappers of `run_unit_ref`, `run_next_source_unit_ref`, `run_source_ref`, `push_line_ref`,
  `start_input_ref`, `start_line_input_ref`, `run_line_ref`, `run_next_unit_ref`, `run_ref` and
  `eval_line_ref`, and the front ends call them and `try_evaluate`
  and `try_execute`, which require `Evaluator::inv` (or `UnitAccumulator::inv`,
  `SourceUnits::inv`, `InputRun::wf`, `Session::inv`); the invariants hold
  for every value outside the crate, because their fields are private to the crate.
  `SourceUnits::new` wraps `new_ref`, which requires a text shorter than `usize::MAX - 2`
  bytes, as `run_source_ref` does, and so do `start_input_ref` and `run_ref` (`eval_line_ref`,
  which adds a newline, one byte shorter); a `Vec<u8>` holds at most
  `isize::MAX` bytes. The public `Parser::try_new`, `set_max_depth` and
  `try_parse_program`, used by tests only, are not related to the theorem (`run_unit_ref` calls
  `parse_unit_ref`), and nothing establishes the preconditions of `parse_program_ref` for them.

## Verification Stack — What Is and Is Not Covered

| Layer | Tool / script | What it actually establishes |
|---|---|---|
| Deductive proofs | Verus — `scripts/run_verus_verification.sh` (`verified_kernels.rs`, `math.rs`, `format.rs`, `parser/`, `eval/`, `driver.rs`, `refine.rs`, `mathlib/`, `real_arith.rs`, `bigint.rs`, the trusted `trusted_bigint.rs`, `trusted_std.rs`, `trusted_math.rs`, `trusted_dual.rs` and the `trusted*` files of `driver/`, `eval/` and `parser/`, `crates/bc_spec` including `spec_num.rs`) | The kernels meet their contracts for all inputs that satisfy their preconditions, and production code establishes those preconditions (e.g. `BC_SCALE_MAX`). The production `BCNum::add`, `sub`, `mul`, `try_div`, `try_mod_op`, `try_pow`, `try_sqrt`, `length`, `scale_func`, `cmp_val` and `from_digit_values` compute the L0 operations exactly, and `format_bytes` writes `l0_format` of the value, assuming the `num-bigint` wrappers in `trusted_bigint.rs`. `try_evaluate` and `try_execute` refine the specification's `ev` and `exec` (every finishing fuel gives a corresponding result and state, including output, diagnostics and runtime errors), assuming in addition the axioms of `trusted_std.rs` and the output-stream wrappers (`WrappedStdout::print_bytes`, `ErrWriter::write_bytes` and `flush_err`; a print may fail, after the number of prints `out_left` that the device takes); this is partial correctness. This holds with `-l` too, assuming in addition the axioms of `trusted_math.rs`: a call of `s`, `c`, `a`, `l`, `e` or `j` gives the specification's `math_call` (the exact value truncated toward zero, or the argument error of `e` and `j`), except an error with which a function gave up (`MathPrecisionExhausted`, `gave_up`), which leaves the model as memory exhaustion does: the relations accept it whatever the specification gives. The driver returns a ghost flag for it, which implies a failed unit, and `InputRun`, `Session` and `SerialRepl` record it (`escaped_view`, which stays set): their theorem stops applying exactly when it did before or when this flag is set. That `MathPrecisionExhausted` comes only from `certify`, when no working precision up to `MAX_WORKING_PREC` gave a certified truncation, is a matter of code review: the proofs do not exclude a function that returned it earlier. The lexer (`parser/lexer.rs`) produces the specification's `tokenize`, and the parser (`parser/parse.rs` and `parser/parse/`) the specification's `parse_unit`, which is proved not to run out of fuel on a unit of at most `BC_UNIT_MAX` bytes (`bc_spec::parser_fuel`), assuming in addition the one-line wrappers `ascii_string`, `copy_bytes`, `append_bytes` and `subslice`. The parser's functions are also proved to terminate (total correctness), so parsing a unit ends with that result. `Evaluator::run_unit_ref` refines the specification's `run_unit` (diagnostics, `quit`, the failure count), and `run_source_ref` refines `run_units` on `split_units` of the text: state, output, diagnostics, `quit`, and whether a unit failed. `run_source_ref` is a loop over `run_next_unit_ref`, whose theorem (`r_step`) is one step of `run_units` on the units of the text not yet run (`UnitCursor::rest`): `None` when none is left, and otherwise the outcome of the first. `with_streams` gives the specification's `initial` state except for `scale` (`is_fresh_state`), and `Evaluator::configure` makes it the `initial` state of `bc_clone`'s settings (`scale` 20 with `-l`). `InputRun` runs inputs in order one unit at a time (`start_input` for a whole text, or `start_line_input` and then `run_line` for each line of an input given line by line, then `run_next_unit` until `None`, which for a line input marks its end and runs the lines left over), and decides when an input has ended and the exit status; its theorem (`r_run`, kept by every step, and the `ensures` of `finish`): if the evaluator was in the initial state when the run began and nothing else touched it, then once the last input has ended or the run has stopped (`quit`, or a print that failed, which ends its unit and the run), its output (of the prints that succeeded), its diagnostics (the report of the failed write included) and the exit status are those of the specification's `run` on the inputs started and on a device that takes as many prints, unless that leaves its model. The reason in that report is the argument of `finish`. The text of a line input is its lines one after another; a line that is empty, has a newline before its end or follows one without a final newline, or a saturated line count (`takes_line`; `run_line` ensures that a line read with `read_until` keeps the theorem for the next one), and a unit run outside (`record_unmodeled`), end the theorem. Not proved: the front ends' loops that read lines or files and call these steps (and pass the same evaluator to each), `catch_unwind`, `bc_clone`'s interactive loop, the loops of the other front ends, and that evaluation terminates (it need not: `while (1) 1`); stack and memory exhaustion are outside the model. The C API and Wasm run every input through `Session`, which owns its evaluator: if that evaluator was the initial state up to its `scale` (`is_fresh_state`, which `Evaluator::new`, not verified, gives through the verified `with_streams` and the empty logs of the new streams), every method keeps it corresponding to a state of the specification (`state_view`), whose options are the evaluator's settings and then those set, `run` and `eval_line` move that state as `run_units` does on the input (as standard input; `quit` ends only that input) and give its failures and `quit`, the setters (`set_scale`, `set_extension_policy`, `set_limits`) change the register or limit they set, and the output and diagnostics written so far are the state's, until an input leaves the model. What the front ends return of them (the part written since their last clearing of the buffers, the status code) is not proved. The embedded targets call `run_source` (the self-tests), and their serial REPLs (Zephyr's and the M5Stamp C3's) run through `SerialRepl` (`driver/serial.rs`), which owns its evaluator and is proved against the specification's `bc_spec::serial`, a function of the bytes typed: whatever the evaluator, `feed` writes the specification's echo, edits the line and keeps the unit a line completes (its text and first line) as `echo`, `ed_feed` and `ed_unit` say, `run` runs that unit and ends the REPL as `ed_feed` says given whether it read `quit`, and `prompt` writes its prompt (the front end writes the echo before calling `run`, so that it comes before the unit's output); and if the evaluator was the initial state (`hyp_view`), its state, output and diagnostics are those of `serial_feed` after every byte, until a unit leaves the model. Ctrl-C (which discards the line and an unfinished unit, whose lines still count) and `quit` ending only its unit (the M5Stamp C3) are part of `bc_spec::serial`, not of `run`; the loops that read the console and write what `SerialRepl` returns are not proved. `bc_clone` configures its evaluator with `configure`, runs its files and piped standard input through `InputRun`, calling `run_next_unit` until `None`, each call under `catch_unwind` (`run_non_interactive_block`), and ends with `finish`, to which it passes the error that its writer recorded. A standard input that is a terminal is a line input: `run_interactive_loop` gives each line it reads to `run_line`, under `catch_unwind`, and at the end of the input (or a read error) calls `run_next_unit` until `None`; the theorem then speaks of the lines read. These loops are not proved; besides reading and calling the steps they decide only to stop reading when the run has stopped (`is_stopped`), and whether standard input is interactive. The six functions of the math library (`mathlib/`) return the exact value truncated toward zero at `scale` digits (partial correctness over the reals, assuming the facts of real analysis stated as axioms in `trusted_math.rs`), reject exactly the arguments the specification rejects, and fail otherwise only with `MathPrecisionExhausted`; the evaluator calls them from the verified `finish_math1` and `finish_bessel`, which ensure the specification's `math_er` of the arguments' values (`mathlib::math_matches`). The real functions themselves (`sin_r`, …) are the specification's (`bc_spec::reals`), so the axioms of `trusted_math.rs` and the specification speak of the same functions. |
| Bounded model checking | Kani — `scripts/run_kani_verification.sh` (`kani_proofs.rs`, `bc_c_api`, `bc_cli`) | Kernels are free of overflow and panics over symbolic inputs (64-bit host only; the 32-bit targets are exercised by the QEMU and Zephyr self-tests). The production C-FFI output helper `write_c_string` never writes at or beyond `buf_size` and always NUL-terminates. C-API NULL and zero-size guards hold. The CLI brace scanner is consistent, and `verified_cli_parse_options` agrees with a direct statement of the option rules on command lines of up to 5 entries. |
| C linkage | `scripts/run_c_api_link_tests.sh` | A C program compiled against `include/bc_core.h` links with the `bc_c_api` static library, built with `std` and as `no_std` (its own heap, critical section and panic handler), and gets the expected status, output and session state from every entry point. On the host only; the embedded builds of the library are compiled in CI but not run. |
| UB / memory safety | Miri — `scripts/run_miri_tests.sh` | No UB or leaks in the `--lib` unit tests of `bc_core`, `bc_c_api`, `bc_zephyr`, `bc_qemu_riscv32`, `m5stamp_c3_bc`, `bc_wasm` (with `stack-probe`), `bc_build_info` (the decisions of its build script), and `bc_cli` (strict provenance, symbolic alignment, Stacked Borrows), and `bc_c_api` again under Tree Borrows. CI runs each stage as its own job and splits `bc_core` by test name (`run_miri_tests.sh STAGE -- FILTER`). |
| Executable specification | Verus — `crates/bc_spec`, `scripts/build_spec_oracle.sh`; `crates/bc_cli/tests/spec_differential.rs` | `bc_spec` defines the observable behavior of `bc_clone` (units, tokens, parsing, evaluation, output, diagnostics, exit status), mirroring the production structure; with `-l`, the values of the library's functions are the exact values of the real functions (`reals.rs`; declared without a definition in `trusted_reals.rs`), truncated, and the argument checks of `e` and `j`. `exec_spec_verified!` proves that the compiled oracle equals the `spec fn`s, except for `vstd`'s unverified `Seq` translations and `exec_math_call` (`trusted_math_exec.rs`), which ends the oracle with "not modeled" at a call of a `-l` function instead of computing its value (assuming that `std::process::exit` does not return); lemmas prove that its arithmetic (`+ - * / % ^ sqrt`, comparison, `length`, constants under `ibase`) computes the integer definitions of `spec_num.rs` exactly. The differential tests then show that `bc_clone` matches the specification **on the generated inputs only**. Deductively, a whole input given to `run_source` refines the specification, and so does each step of `bc_clone`'s own loop (the Verus row above). `prop_parser_output_corresponds_to_*` still compares the parser's output with the specification's on generated inputs, which also checks the unproved public wrappers around the parser. The specification itself is checked against POSIX only by review, the POSIX suite, and GNU bc. `exec_spec_verified!` copies the fields of every struct it builds, so the parts of the state that grow with the run (scope and call stacks, arenas, output streams, the token and unit lists) are types of `persist.rs`, which the compiled code shares through `Rc`; their `exec_*` operations are written and verified there by hand, and `lex_toks` and `split_units_into` are compiled twins of `lex` and `split_units_from`, proved equal to them. The oracle's time therefore grows about linearly with nesting depth and with the number of units and of output lines, and the tests nest a thousand levels deep. Other sequences are still copied at every step, so it stays quadratic in the number of statements or extension uses in one unit, the length of a number or string, and the number of set array elements, and it is slow for large powers (its digit arithmetic copies a sequence at every step); the tests skip a case where the oracle exceeds the time limit. |
| Property tests | proptest — `crates/bc_core/tests/proptest_suite.rs` | `+ - * / % ^ sqrt` against an exact `BigInt` reference truncated to the POSIX result scale (scales up to 40, negative values). Also checks the scale and exponent limits, integer and fractional base conversion, and that the parser and evaluator never panic. |
| Differential fuzzing | proptest — `crates/bc_cli/tests/differential_proptest.rs` | Random programs (expressions, registers, arrays, control flow, recursion, runtime errors) produce the same stdout, diagnostics, and exit status as GNU bc. A second generator produces deeply nested programs (operator chains, parentheses, blocks, recursion thousands of levels deep, functions that change `ibase`). 300 + 40 cases per `cargo test`; set `PROPTEST_CASES` for long runs. Inputs where GNU knowingly deviates from POSIX are not generated. |
| Differential tests | `crates/bc_cli/tests/integration_tests.rs` (helpers in `tests/common`), `scripts/run_gnu_reference_tests.sh` | stdout, diagnostics (GNU's text without `adr=N`), and exit status match GNU bc 1.08 (CI builds 1.08.2 with `scripts/install_gnu_bc.sh`), except for the documented differences. The math library is checked against GNU bc at `scale + 100`, truncated. |
| POSIX conformance | `scripts/run_posix_compliance_tests.sh` | Expected outputs derived from POSIX.1-2024 (not from GNU bc). Each case runs in the default mode and with `-s`. `BC_BIN=bc` runs the same cases against GNU bc to sanity-check the expectations, and `BC_BIN=target/bc_spec_oracle` against the executable specification (the cases that call a `-l` function are skipped). |
| Mutation testing | `cargo mutants` (`.cargo/mutants.toml`) | Diff-based in CI, split into shards (`--shard`). Some exclusions are broader than the equivalent mutants they target. |
| Coverage tiers | `bc_inventory` — `cargo run -p bc_inventory -- --check` (pre-commit and CI) | Every production function of the workspace and the examples is counted in `docs/VERIFICATION_INVENTORY.md` by the tier that covers it, and each one outside Verus is listed: verified by Verus (partial correctness listed separately), assumed by Verus, Kani, Miri, or a branch-free shim run by an integration test, from the function's `// coverage:` tag; the check fails when the file is out of date. The rules (assumptions only in `trusted*` files, a tested trusted wrapper, a valid tag with reasons on every function outside Verus, no `assume`/`admit`, …) are `spec fn`s that the tool's decisions are proved to follow; whether a named test or harness covers a function is approximated by its mentioning the function's name. The check fails on a violation in any crate ("Verification tiers" below) |
| Coverage | `cargo llvm-cov` | Line coverage gate of 97% in CI. Most uncovered lines are branches that the proofs or the design make unreachable (an arena index out of range or a node of the wrong kind on the machine, cases the fast path always takes, a parser error the driver never sees from execution), overflow guards of the `-l` functions, and test code; tests cannot reach them, and removing them would mean rewriting proved code. |

The gaps listed above are known and remain open. Do not describe any layer as proving
"bug-freedom" or "100% compliance" of the whole program.

## Embedded and Wasm Targets

- **QEMU bare metal** (`scripts/run_qemu_riscv32_tests.sh`): builds for `riscv32imac` and
  `riscv32imc` and boots under `qemu-system-riscv32 -M virt -bios none`. It uses a 2 MiB
  `embedded-alloc` heap, an NS16550A UART at `0x1000_0000`, and the SiFive test device at
  `0x10_0000` to report the exit status, which is `verified_qemu_test_exit_code` of whether every
  self-test passed. The script then builds the M5Stamp measurement (`--features m5stamp-probe`,
  through `scripts/measure_m5stamp_stack.sh`) and requires every workload to finish at 128
  levels with status 0, and the 128 KiB heap to run out at 160 levels, ending in the panic
  handler with status 1.
- **Zephyr** (`scripts/run_zephyr_tests.sh`): `examples/zephyr_app` builds the `bc_zephyr`
  staticlib through CMake. It is tested on `qemu_riscv32`; `stamp_c3` is the hardware target.
  `scripts/setup_zephyr_workspace.sh` pins Zephyr v3.7.2 and SDK 0.16.8 for CI and releases.
  `CONFIG_BC_QEMU_REPL=y` starts the REPL on QEMU instead of exiting after the self-tests.
  The script requires QEMU to exit with status 0 through the test device after the self-tests,
  then builds the REPL image, types into its serial console through FIFOs, and checks that
  exhausting the 64 KiB heap prints the panic and then halts (QEMU still runs and prints
  nothing more).
  The 96 KiB main stack (`prj.conf`) is sized for `bc_zephyr::ZEPHYR_MAX_DEPTH`; the self-tests
  run at the nesting limit, so a larger per-level stack use shows up as a test failure there:
  on QEMU, `CONFIG_HW_STACK_PROTECTION` turns an overflow into a fatal error, and `main.c`'s
  fatal-error handler exits QEMU with a failure status.
- **Nesting limits of Wasm and the M5Stamp C3** come from the workloads in
  `crates/bc_qemu_riscv32/src/stack_workloads.rs`, mirrored in
  `examples/wasm_web_app/tests/nesting_limit.mjs`. `deepest` finds the largest input the limit
  accepts, so each workload reaches the limit. The QEMU runner and the M5Stamp self-tests run them
  (the M5Stamp C3 runs the QEMU runner's whole self-test suite, at its own limit).
  - M5Stamp C3 (`M5STAMP_MAX_DEPTH` = 128): the criteria are at most 60% of the 185 KB stack and
    completing in the 128 KiB heap. Since evaluation runs on an explicit stack, the heap decides:
    `scripts/measure_m5stamp_stack.sh` gives 34 KB of stack and 87 KB of heap at 128 (nested
    `for`), and no heap left at 160. It measures a QEMU build with the same optimization settings
    and another allocator. The application's self-tests, which fail above 60% of the stack
    (`verified_m5stamp_stack_within_budget`), passed on a board with the QEMU runner's whole
    suite: 34 360 of 185 152 bytes of stack (19%; 82 104 bytes, 44%, with the recursive
    evaluator), and 88 640 of 131 072 bytes of heap at most (esp-alloc's `internal-heap-stats`,
    which counts the sizes requested, as the QEMU measurement does). Both agree with the QEMU
    measurement. The REPL has the same limit, and the board reaches the prompt about 8 seconds
    after a reset. An overflow runs into `.bss`; esp-hal's watchpoint only sees a write to its
    one guard word, so it may miss one.
  - Wasm (`WASM_MAX_DEPTH` = 1000): the criteria are at most 50% of the 1 MiB stack in linear
    memory, and at least twice the limit before an engine failure. `nesting_limit.mjs`, which
    `scripts/build_wasm.sh` runs when `node` is available, checks the first on the built module
    (12.3%; 46% with the recursive evaluator). With the recursive evaluator and the `stack-probe` feature, 2000 levels ran and 3000 did not, and 1000 levels ran
    with `--stack-size=492`, half of V8's default, but not with 250. The workloads also ran once by
    hand in headless Firefox 159 on aarch64, with the same stack use: 1000 and 2000 levels ran, 3000
    did not; the margin of Firefox's own stack was not measured separately. No automated test runs
    in a browser, and **Safari is not measured**.
  - A change to the per-level stack or heap use (the size of `Node` or `Frame`, the frames a
    construct pushes, the fast path's budget) requires measuring again.
- **C API**: `bc_c_api` embeds a 64 KiB LLFF heap on `no_std` targets. Status codes are defined in
  `include/bc_core.h`. `scripts/run_c_api_link_tests.sh` (CI job `c_api_link`) links
  `crates/bc_c_api/tests/c/smoke.c` against the static library on the host, built with `std` and
  without it (`panic = "abort"`), and checks every entry point from C; for `no_std` it also
  exhausts the heap and checks that the program then halts without returning (the run that the
  `std` build finishes at once is ended by `timeout`), which is taken as the panic handler's
  spin loop; no debugger confirms where it stops.
- **ESP32-C3** (`examples/m5stamp_c3`): built in CI by `scripts/build_m5stamp_c3.sh`, and its
  library's unit tests run on the host. Flashing scripts exist for manual hardware testing.
- **Wasm** (`scripts/build_wasm.sh`): runs the `bc_wasm` tests and Clippy on the host (with
  `stack-probe`) and Clippy for wasm32, and produces the bundle.

## Release Packaging

`scripts/package_release.sh VERSION OUT_DIR wasm|m5stamp|qemu|zephyr...` builds the example
targets and archives each one with the scripts and `README.txt` from `packaging/<name>/`. The
release workflow (`.github/workflows/release.yml`) runs it for every tag and smoke-tests the QEMU
packages before uploading. When you change how an example is built or run, update its
`packaging/` directory too.

## Agent Workflow Rules

### Pre-commit verification (mandatory)
Run before every commit; do not commit unless everything passes:

```bash
cargo fmt --check && cargo fmt --check --manifest-path examples/m5stamp_c3/Cargo.toml && cargo fmt --check --manifest-path examples/wasm_web_app/crate/Cargo.toml && cargo clippy --package bc_core --package bc_clone --package bc_c_api --package bc_zephyr --package bc_build_info --package bc_inventory --all-targets -- -D warnings && cargo clippy --package bc_qemu_riscv32 --lib --tests -- -D warnings && cargo clippy --manifest-path examples/m5stamp_c3/Cargo.toml --lib --tests -- -D warnings && cargo clippy --manifest-path examples/wasm_web_app/crate/Cargo.toml --all-targets --all-features -- -D warnings && cargo clippy --package bc_qemu_riscv32 --target riscv32imac-unknown-none-elf -- -D warnings && cargo clippy --package bc_c_api --target riscv32imac-unknown-none-elf --no-default-features -- -D warnings && cargo clippy --package bc_zephyr --target riscv32imac-unknown-none-elf --no-default-features -- -D warnings && cargo test && cargo test --package bc_qemu_riscv32 --lib && cargo test --manifest-path examples/m5stamp_c3/Cargo.toml --lib && cargo test --manifest-path examples/wasm_web_app/crate/Cargo.toml --lib --all-features && cargo run -q -p bc_inventory -- --check
```

### Dividing work among subagents
- Implementing, proving and fixing stay in one agent: a proof is a tight loop of writing, verifying
  and reading errors, and a new agent would have to rebuild the invariants and the design.
- Use a separate agent for what gains from fresh eyes or a small report:
  - independent review of a finished change, in particular whether a theorem states what is
    claimed and whether the specification matches POSIX;
  - running a heavy check and reporting the verdict with its decisive log lines;
  - broad searches, and classifying the survivors of a mutants run.
- A reviewer or verifier does not take the author's word: it reads the code and the logs itself,
  and confirms that a result belongs to the commit or tree under discussion.
- Give each agent the commit, the files and the question, since it starts without this context.

### Verification tiers (`bc_inventory`)
Every production function belongs to exactly one tier; `docs/VERIFICATION_INVENTORY.md` counts
them and lists each one outside Verus, and `cargo run -p bc_inventory -- --check` checks the rules below. Use the highest tier that
can work, and lift a function to a higher one when you can:

| Tier | Guarantee | Mark |
|---|---|---|
| Verus | The function meets its contract for all inputs (partial correctness for `exec_allows_no_decreases_clause`); with no `ensures`, only that it cannot panic or overflow | none: inside `verus!` or `dual_verified!`, no trusted attribute |
| assumed | Verus takes it as true | in a file whose name starts with `trusted`; a wrapper with a body names the test that runs it: `// coverage: miri(<test>)` |
| Kani | No panic, overflow or failed assertion for the harness's symbolic inputs, within its bounds | `// coverage: kani(<harness>); why: <reasons>` |
| Miri | No undefined behavior or leak on the paths the tests run; functional correctness as far as they assert | `// coverage: miri(<test>, …); why: <reasons>` (`via <caller>` for a function the tests reach only through a tagged caller) |
| shim | No branch (checked; a `loop` without `break`, which only halts, is not one); run by the named integration test | `// coverage: shim(<path of the integration test>); why: <reasons>` |

- The comment goes on the line before the `fn` or just above the item's doc comment. The reasons
  say why a higher tier cannot work, from a fixed vocabulary: `dyn`, `fmt`, `string`, `ffi`,
  `io`, `signal`, `hw`, `bindgen`, `build`, `boundary` (a public entry point whose precondition,
  the invariant of a type private to the crate, its callers cannot state, or that lets them act
  outside the model) and `trait` (a
  standard trait whose vstd specification does not fit).
- A named test or harness must mention the function's name in its body (or, for a method of a
  trait implementation, the implementing type), and a Miri test must be one that
  `scripts/run_miri_tests.sh` runs (not `cfg(not(miri))` or ignored). This is an approximation
  of "runs the function"; check it when you add a tag.
- In `bc_core`, assumptions live only in `trusted*` files, and a function outside Verus only in
  `trusted*` or `unverified*` files (`driver/`, `eval/`, `parser/` and the crate root each have
  them). No crate calls `assume` or `admit`.
- The Verus tier means what the function's contract says; for a function with no `ensures`
  (a setter, a `Clone`), only that it cannot panic or overflow and meets its callees'
  preconditions. Give it an `ensures` when there is something to state.
- `--check` enforces the rules for `bc_core`, `bc_spec` and `bc_inventory`: for `bc_core` all of
  them, for the other two only the placement of assumptions, the ban on `assume`/`admit` and the
  form of tags (their other functions are verification tools and only counted). For every front
  end (the crates of `CRATES` in `crates/bc_inventory/src/scan.rs` with the product role) it
  enforces every rule but bc_core's own (functions outside Verus only in
  `trusted*`/`unverified*` files). A crate added to the workspace or the examples must be added
  to `CRATES` (the check fails otherwise), and its violations fail the check from the start.
- In `bc_clone`, `main` and the other entry points (`run_on_stdio`, `spawn_engine`) are shims:
  their decisions are in verified code (the kernels `verified_cli_*`, `RunSummary::record`, and
  `InputRun`) or in functions the unit tests run under Miri (`run_app`, the two input loops, the
  `WriteStatus` that records the reason of the first failed write, `run_with_engine_stack`, which falls back
  to the current thread when the large engine stack cannot be reserved). `main` resets SIGPIPE
  to its default action on Unix (`test_closed_pipe_ends_by_sigpipe`); no signal handler is
  installed.
- In `bc_c_api`, the unit tests call the `extern "C"` functions themselves under Miri (Stacked
  and Tree Borrows), so they are in the Miri tier rather than shims; `write_c_string` is Kani's.
  The `no_std` build's own parts (the heap's `init_heap_if_needed`, whose decision is the
  verified kernel `verified_init_once`, the critical section and the panic handler) are shims run by
  `scripts/run_c_api_link_tests.sh`.
- In `bc_wasm`, the `#[wasm_bindgen]` exports are plain Rust functions on the host, and the unit
  tests call them under Miri (stage `wasm`), so they are in the Miri tier rather than shims; the
  JavaScript glue that `wasm-bindgen` generates is outside the tiers, and is run by
  `tests/nesting_limit.mjs` from `scripts/build_wasm.sh` (when `node` is available). `set_max_depth` exists only with the
  feature `stack-probe`, so the host checks (pre-commit, CI, Miri, mutants) use
  `--all-features`. The number of an extension policy is read by the kernel
  `verified_extension_policy`, which `bc_c_api` shares. The crate is outside the workspace, so
  host checks use `--manifest-path examples/wasm_web_app/crate/Cargo.toml`, and CI mutates it
  on its own (`--in-place --dir examples/wasm_web_app/crate`).
- In `bc_zephyr`, the unit tests define the C trampoline's `zephyr_putc`, `zephyr_getchar` and
  `zephyr_msleep`, so the entry point `zephyr_rust_main`, the REPL and the console writer run
  under Miri; the REPL reads what `zephyr_getchar` returns with `verified_zephyr_input` and passes each byte to the verified `SerialRepl`, which edits the line and runs the units. The `no_std` build's own parts (the heap, with `verified_init_once`, the critical section,
  the panic handler, and the write of `verified_qemu_test_exit_code` to QEMU's test device) are
  shims run by `scripts/run_zephyr_tests.sh`.
- In `bc_qemu_riscv32`, the library takes the hardware as arguments (a writer, a byte sink, a
  `measure` closure, an inner allocator, address-reading closures), so the self-tests and their
  verdict, `deepest`, the measurement loop, `CrlfWriter`, `PeakAllocator` and the stack-painting
  loops run under Miri; the loops' step (`verified_next_word`) and the allocator's counters
  (`verified_used_after_alloc`, `verified_used_after_dealloc`) are verified kernels. The binary (`main.rs`, `uart.rs`, `qemu_exit.rs`) and the two
  stack-painting wrappers are shims run by `scripts/run_qemu_riscv32_tests.sh`; the binary is
  built for riscv32 only, so host checks use `--lib` (`cargo test -p bc_qemu_riscv32 --lib`).
- In `m5stamp_c3_bc`, the library takes the hardware as arguments (the terminal, the evaluator's
  writers, the result of each serial read, closures measuring the stack and returning the heap's
  statistics, a byte reader and a clock), so the self-test report, the stack budget (the kernel
  `verified_m5stamp_stack_within_budget`), the heap report, the discarding of the input that
  arrived before the REPL starts and the REPL (whose editing and units are the verified
  `SerialRepl`'s) run under Miri (stage `m5stamp`); the self-tests, the workloads and `CrlfWriter` are the QEMU
  runner's library. The binary (`main`, `put`, `stack_region`, the panic handler) is shims run on
  a board by `scripts/flash_and_test_m5stamp_c3.sh`, by hand: it flashes the board, waits for the
  self-tests' verdict, checks that the REPL received nothing before its first prompt, types
  `scale` and `2^10` into it, and then a number larger than the heap, which must end in the panic
  handler. Without a board the script only builds, so CI
  compiles the shims but never runs them. The example is outside the workspace, so
  `cargo mutants --workspace` does not mutate it; CI mutates its library on its own
  (`--in-place --dir examples/m5stamp_c3`, the host target, `--lib`; the binary and `build.rs`
  are excluded in its `.cargo/mutants.toml`). `build.rs`, which only prints the link
  argument, is a shim run by `scripts/build_m5stamp_c3.sh`, which builds inside the example so
  that its `.cargo/config.toml` (`force-frame-pointers`) applies. The crate is outside the workspace and
  its config selects the ESP32-C3 only inside its directory, so host checks run from the
  repository root with `--manifest-path examples/m5stamp_c3/Cargo.toml --lib`.
- A build script (`build.rs`) is production code, a root of its crate's module tree in the
  inventory (`build::…`). `bc_qemu_riscv32`'s only prints its directives, a shim run by
  `scripts/run_qemu_riscv32_tests.sh`. In `bc_build_info`, `build.rs` is a shim run by
  `crates/bc_cli/tests/integration_tests.rs` (`test_clone_cli_version` checks that the commit
  is `HEAD`'s in the work tree): it passes the environment, the file system and git (the
  `Host` trait) to `src/commit.rs`, whose decisions the library's unit tests run under Miri,
  including it under `cfg(test)` and passing a fake `Host`.
- The scanner does not see functions generated by a macro invocation (such as `bc_spec`'s
  `persistent_stack!`); do not put production code, `external_body` or `assume` in a
  `macro_rules!` body. The front ends invoke two such macros of other crates, and neither
  generates a decision: `thread_local!` declares a variable, and `critical_section::set_impl!`
  two `#[no_mangle]` functions that only forward to the tagged methods of the implementation. A test named in a tag is matched by its path within the crate
  (`parser::trusted::tests::name`, or a suffix of it) or by a bare name that no other test of
  the crate has.
- After changing code, run `cargo run -p bc_inventory` and commit the regenerated document.

### Process-global state in tests
Signal dispositions and panic hooks are process-global. `bc_cli` installs no signal handler
(`main`, which tests do not run, only resets SIGPIPE), and tests that touch global state
serialize on `TEST_MUTEX`. The integration tests that send SIGINT start `bc_clone` with SIGINT
at its default action, since a test runner started in the background inherits it ignored.

### Mutation-testing exclusions
Only exclude mutants that are semantically equivalent (e.g. changes to over-precision guard digits
that cannot change a truncated result). Keep each `exclude_re` in `.cargo/mutants.toml` as narrow
as possible and state the reason next to it.

### Formal-verification hygiene
- `bc_core` is verified with `cargo verus verify -p bc_core --features verify`
  (`scripts/run_verus_verification.sh`). The `verify` feature links `vstd` and `crates/bc_spec`,
  and `bc_core::spec_num` re-exports the L0 model of `bc_spec`. Production builds never link
  either: `vstd` needs atomic compare-and-swap, which riscv32imc (ESP32-C3) lacks, and `bc_spec`
  needs `std`. In a normal build, `verus!` comes from `verus_builtin_macros` (a normal
  dependency, `no_std` and free of atomics) and erases specifications and proofs; import it with
  `#[cfg(not(verus_keep_ghost))] use verus_builtin_macros::verus;` and `vstd::prelude` only under
  `cfg(verus_keep_ghost)`. A `Ghost<T>` parameter stays in the signature after erasure, so its
  type must exist without `vstd` and `bc_spec`.
- The refinement relations between `bc_core` and `bc_spec` are in `src/refine.rs` (the arena,
  numbers, variables, arrays, functions) and `Evaluator::r_state` in `src/eval/` (the whole
  state; it reads `pub(crate)` fields, so it must stay `pub(crate)`). The arena's types are
  declared outside `verus!` and made visible to Verus with `external_type_specification`; the output streams `WrappedStdout` and `ErrWriter`
  are opaque (`external_body`) and modeled by `out_log`, `out_col` and `err_log`;
  `ErrWriter::write_bytes` is the trusted statement that a diagnostic write appends exactly its
  bytes to `err_log`.
- Variables and arrays are read and written only through the verified storage functions
  (`var_get`, `var_set`, `var_push`, `var_pop`, `arr_get`, `arr_set`, `arr_push`, `arr_pop` in
  `src/eval/`), which maintain `Evaluator::inv` (registers in range, every stored scale at most
  `BC_SCALE_MAX`). Reading a name does not create its binding. Other trusted facts about the
  standard library (`String` keys, the derived `Clone` of `FunctionDef`) are the axioms in
  `trusted_std.rs`.
- The refinement theorem of expression evaluation is the postcondition of `Evaluator::eval_ref`
  (behind `try_evaluate`): if the state corresponds to the specification's (`r_state`) and the
  arena to the specification's (`r_rc`), then for every fuel with which the specification's
  `ev` finishes, the result and the new state correspond to it (`r_result`). Statement execution
  has the same theorem in `Evaluator::exec_ref` (behind `try_execute`) against the
  specification's `exec`, with `r_unit`. Both cover every node of a related arena, including
  function calls (`step_call`, `enter_call`, `ret_call`) and the functions of `-l`
  (`math_start`, `ret_math1`, `ret_mathj1`, `ret_mathj2`, `finish_math1`, `finish_bessel`). The
  one escape is `gave_up`: an error `MathPrecisionExhausted` corresponds to any result of the
  specification. Keep it to that kind; `run_parsed` and the steps above it return it as a ghost
  flag, and `InputRun`, `Session` and `SerialRepl` drop their `hyp` when it is set.
- The trusted base of the refinement theorems (`run_source_ref`, `run_unit_ref`, `try_evaluate`, `try_execute`) is:
  Verus, Z3, rustc and `vstd` (including its specifications of `Vec`, `BTreeMap`, `String` and
  `str`); the `num-bigint` wrappers and `axiom_bigint_size` in `trusted_bigint.rs`; the axioms of
  `trusted_std.rs`; the output-stream wrappers in `eval/trusted_io.rs` (`WrappedStdout::print_bytes`,
  `ErrWriter::write_bytes`, `flush_err`: the device takes the number of prints `out_left` and then fails (fewer than 2^64, or it never fails); what it did with the failed print is not described, a diagnostic that cannot be written is not reported, and a writer is taken to store exactly the bytes of a write that succeeds, which the default `BcWriter::write_bytes` does not do for invalid UTF-8, nor the bare-metal UART, which turns `\n` into `\r\n`); and
  the one-line wrappers `ascii_string`, `share_code` and `copy_bytes` (`parser/trusted.rs`), `append_bytes` and `subslice`
  (`driver/trusted.rs`). `WrappedStdout::new` and `ErrWriter::new` are taken to start with an empty log.
  Every assumption is in a file whose name starts with `trusted`, and each trusted wrapper is run
  by the test its `// coverage:` comment names (`docs/VERIFICATION_INVENTORY.md`).
  The theorems assume a text shorter than `usize::MAX - 2` bytes and a nesting limit below
  `usize::MAX - 2`. With `-l`, they assume in addition the axioms of `trusted_math.rs` (through the library's theorems), and an error `MathPrecisionExhausted` leaves the model (`gave_up`). Not covered: the front ends' loops over lines
  and inputs (reading files, `catch_unwind`, passing the same evaluator to every step of
  `InputRun`, reading the lines of `bc_clone`'s interactive loop) and the embedded REPLs' loops over the console (`SerialRepl`'s theorem is in the Verus row); for the C API and Wasm,
  only what they make of `Session`'s results.
- The trusted base of the math-library theorems (`bc_sin`, …, `bc_bessel` in `mathlib/`) is:
  Verus, Z3, rustc and `vstd`; the `num-bigint` wrappers in `trusted_bigint.rs`; and the facts of
  real analysis in `trusted_math.rs`. Facts about the real functions go only in
  `trusted_math.rs`, as one-statement `axiom fn`s that name their DLMF section; derive anything
  else (ln 2 = 2·artanh(1/3), sin 0 = 0, e^2.3026 > 10, n! >= (n/3)^n, …) instead of assuming
  it. After adding an axiom, check that calling it does not make `assert(false)` provable.
- Trusted assumptions about `BigInt` go only in `trusted_bigint.rs`, as `#[verifier::external_body]`
  one-line wrappers with a test each (in `oracle_tests` against the specification's arithmetic
  as well). Derive any other operation in verified code in `bigint.rs` instead of adding a
  wrapper. Call a function of `bigint.rs` rather than using an operator on `BigInt` in verified
  code.
- A change to observable behavior must change `crates/bc_spec` in the same commit, so that the
  specification and the implementation stay equal; the differential tests against the
  specification catch the commits that forget one side. Follow the writing rules in the crate
  documentation of `bc_spec` (forced by `exec_spec_verified!`), and list any function that has to
  fall back to `exec_spec_unverified!` there.
- New kernels go in `verified_kernels.rs` via `dual_verified!` (or directly in `verus!` if they
  need a loop) and must be called from production
  code. A proof about a re-implementation does not count as coverage of the production code.
- Every caller must establish the kernel's `requires` clause.
- Add or extend a Kani harness for each new kernel.
