# Changelog

## Unreleased

The execution of every input unit after parsing, with or without `-l`, is now proved with Verus
to refine an executable formal specification of `bc`, and each `-l` function is proved to return
the exact value truncated toward zero at `scale`. The lexer, the parser and the unit splitting are
proved too. `bc_clone` runs files, piped input and interactive input one proved step at a time,
and its exit status follows from proved steps, given an evaluator in the initial state; the loops
of the front ends themselves are not proved. Only a `-l` function that gives up at its largest
working precision leaves the model, as memory exhaustion does. AGENTS.md lists what the proofs
assume.

### Changed
- **`bc_clone` reads its arguments as bytes.** A file name or an option that is not UTF-8 made
  it panic (status 101). Such a file is now opened and named byte for byte in diagnostics, and
  such an option letter is reported as that raw byte, as GNU's `getopt` does
  (`docs/COMPATIBILITY.md` §3.1).
- **An interrupt ends `bc_clone` by the signal.** SIGINT printed `(interrupt) Exiting bc.` and
  exited with status 0, even after errors. It now keeps its default action, as POSIX specifies
  for `bc`: the process ends by SIGINT without a message (a shell reports 130), as GNU `bc`
  does outside its REPL. The `ctrlc` dependency is removed.
- **Output that cannot be written makes the status 1.** A failed write to standard output
  (`>/dev/full`) was ignored, with status 0. `bc_clone` now stops at the
  print that failed, even in a unit that never ends (`while (1) 1`), executes nothing
  further and writes nothing beyond that print, reports `bc: cannot write standard output: <reason>` once, and exits with
  status 1; so does `-v` when its line cannot be written. On Unix, SIGPIPE has its default action again, so `bc_clone f | head -1` ends when
  `head` does; it used to run on, ignoring the closed pipe, until its input ended (forever for
  `while (1) 1`). A closed standard output (`>&-`) is still not detected
  (`docs/COMPATIBILITY.md` §3.1).
- **The serial REPLs of Zephyr and the M5Stamp C3 start with `scale` 20.** They always load the
  math library, but `scale` started at 0, so `4*a(1)` printed `0`; they now start as `bc -l`
  does (`docs/COMPATIBILITY.md` §1.1).
- **The M5Stamp C3's REPL no longer starts with a stray error.** The board's USB port is
  enumerated again at every reset, and until a program puts the new port in raw mode the host's
  terminal echoes what the board prints; the REPL read that echo (part of the self-tests' report)
  as its first line and printed `illegal character`. It now discards the input that arrived
  before it starts, until none has arrived for 100 ms.
- **The M5Stamp C3 is built with its own settings, and reports its heap.**
  `scripts/build_m5stamp_c3.sh` (also used by CI and the release package) ran cargo from the
  directory it was called from, so the application's `.cargo/config.toml`
  (`force-frame-pointers`) applied only when it was called from the application's directory;
  it now builds there. The self-tests also print the largest heap use (esp-alloc's
  `internal-heap-stats`): 88 640 of 131 072 bytes on the board, with 34 360 of 185 152 bytes of
  stack.
- **The M5Stamp C3 runs the QEMU runner's self-tests.** Its self-tests at reset are now the same
  suite as the bare-metal QEMU runner's, at the M5Stamp's nesting limit: two cases for 32-bit
  `usize` (a power with an exponent beyond `u32`, and the clamping of `scale`) and five
  nesting-limit cases are new, and a failure prints the expected and actual output quoted as
  Rust strings. In the REPL, the bytes of a string that are not UTF-8 are printed as they are,
  instead of as U+FFFD. The build no longer registers esp-hal's linker error-handling
  script, which only added hints for a missing `defmt` or `linkall.x` to a failed link.
  `scripts/flash_and_test_m5stamp_c3.sh` and `scripts/repl_m5stamp_c3.sh` reset the board through
  its USB-Serial/JTAG port (`--before usb-reset`): espflash's default reset could not connect,
  and the test script's own DTR/RTS sequence booted the chip into download mode, so the test
  could not pass. The test now reads the board with `espflash monitor`.
- **The QEMU RISC-V 32 package names its emulator package for Ubuntu 26.04.** There,
  `qemu-system-riscv32` is in `qemu-system-riscv`, no longer in `qemu-system-misc`; CI and the
  release workflow install whichever the runner has, and the Zephyr workspace script rebuilds
  a cached Python environment that the runner's Python cannot use.
- **Evaluation runs on an explicit stack, with its own nesting limit.** Expressions, statements
  and function calls no longer recurse on the native stack (beyond a fixed eight levels for
  shallow call-free code of at most 64 statements, the enclosing ones included, which runs
  without frames), so deep recursion in a bc program needs heap, not stack. The nesting limit
  is split in two: `Evaluator::max_depth` still bounds the syntax (the parser recurses), and
  the new `Evaluator::max_eval_depth`
  (`bc_session_set_max_eval_depth` in the C API) bounds evaluation. `bc_clone` allows 2 000 000
  levels of evaluation, so recursion about 1 000 000 calls deep (it was about 50 000), which
  takes about 630 MB; the other targets keep their limit for both (`docs/COMPATIBILITY.md` §2).
  A program that raised only `max_depth` must now raise `max_eval_depth` too: a new `Evaluator`
  starts both at `DEFAULT_MAX_DEPTH` (128).
- **The syntax tree is a flat arena.** The public `Expr`, `Stmt` and `ExprOrArray` are replaced by
  `Code`, `Node` and `Arg` (`Node::Define` holds a boxed `FunctionDecl`, which keeps a node at
  24 bytes on 32-bit targets); `Evaluator::try_evaluate` and `try_execute` take the arena and a node
  index, and `Parser::try_parse_program` returns indices into `Parser::take_code`. A function call
  no longer copies the function's body.
- **Nesting limit on Wasm and the M5Stamp C3.** Both now set their limit from measurements of the
  stack, instead of inheriting the library default. Wasm allows 1000 levels (it was 128), so
  deeper programs run in the browser. The M5Stamp C3 keeps 128, now stated explicitly, and its
  self-tests run inputs at the limit and report the stack high-water mark, which adds to the time
  from reset to the prompt (about 5 seconds). The stack use is confirmed on the board; Wasm was
  measured in V8 and Firefox, not in Safari (`AGENTS.md`).
- **Faster output and `length` of large numbers.** Printing a number takes one division per digit
  instead of two (about twice as fast for large numbers), and `length` no longer converts the
  number to decimal text (`length(2^3000000)`: five times as fast).

### Verification
- **Parsing a unit is proved to finish within the specification's fuel.** The specification's
  parser has a fuel of 2^62 that bounds the depth of its calls; `bc_spec::parser_fuel` proves
  that it never runs out on a unit of at most 10^9 bytes, so the theorem of the parser no longer
  assumes that the
  specification finished, and a run leaves the model only when its evaluation runs out of fuel
  (or a `-l` function gives up). Behavior is unchanged.
- **The parser is proved to terminate.** Every function of the production parser has a
  `decreases` clause (the tokens left, and a level for the calls made before a token is
  consumed), so parsing a unit is proved to end and to give the specification's
  `parse_unit`; it was partial correctness before. Behavior is unchanged.
- **The refinement theorems cover `-l`.** A call of `s`, `c`, `a`, `l`, `e` or `j` is proved
  to give the specification's value of the function (the exact value truncated toward zero) or
  its argument error, and the theorems of `InputRun` (`bc_clone -l`), `Session` (the C API and
  Wasm with the math library) and `SerialRepl` (the serial REPLs, which always load it) now
  apply with it. The argument checks of `e` and `j`, including the results returned as 0
  without computation, are proved to be exactly the specification's. The one exception is the
  limit of Ziv's loop (a working precision of 3·10^9 digits): a function that reaches it
  reports `argument too large` as before, but the run leaves the model there
  (`docs/COMPATIBILITY.md` §3.4). A `Session` whose evaluator is new now has the theorem
  whatever its `scale` (`Evaluator::is_fresh_state`). Behavior is unchanged.
- The serial REPLs of Zephyr and the M5Stamp C3 share the new `bc_core::SerialRepl`, which owns
  the evaluator and is verified against a new part of the specification, `bc_spec::serial`, a
  function of the bytes typed (editing, Ctrl-C, prompts, `quit`; `docs/COMPATIBILITY.md` §3.1).
  For any evaluator, and with the front end calling `SerialRepl::run` after each completed
  line, what each byte echoes, the line being typed, the units a line completes (their text
  and first line, kept for `run`) and the end of the REPL are proved to be the
  specification's; a line's echo is written before its unit runs. With an evaluator in
  the initial state, so is the evaluation, math library included. The two copies of the editing loop in the front ends
  are gone; they now only read the console and write what `SerialRepl` returns. Behavior is
  unchanged.
- `bc_clone`'s interactive standard input runs through `InputRun` as well, as an input given
  line by line (`start_line_input`, then `run_line` for each line read, and `run_next_unit` at
  its end). The theorem of `InputRun` now covers a run whose standard input is a terminal: its
  text is the lines read, one after another (a line that is empty, has a newline before its
  end, or follows one without a final newline, or a saturated line count, would end the theorem;
  each line that `read_until` returns keeps it for the next one). The loop that reads the lines is not proved.
  Behavior is unchanged.
- The C API's and Wasm's sessions and one-shot evaluations run through the new
  `bc_core::Session`, which owns the evaluator and is verified: if the evaluator
  began in the initial state (up to its `scale`), each input moves it as the specification's `run_units` does on
  that input (output, diagnostics, failures and `quit`, which ends only that input), and setting
  the scale, the extension policy or the nesting limits between inputs changes only what it
  sets. Behavior is unchanged; Wasm's `BcSession::eval` no longer calls `clear_quit`, which had
  no effect (`quit` does not set the evaluator's quit request).
- A failing write to standard output is part of the specification and of the theorems. The
  specification's `run` takes the device as an argument: how many prints it takes before one
  fails, and the reason it gives. A print that fails ends its unit and the run, through the
  same steps as a runtime error, and `InputRun::finish` writes the diagnostic and returns the
  status; output (of the prints that succeeded), diagnostics and status are the specification's
  without the former exception for a failed write. `WrappedStdout` gives its writer nothing more
  after a failure. The number of prints is an assumption about the device (`out_left` in
  `eval/trusted_io.rs`), and what the device did with the failed print is not described.
  For users of `bc_core`: `BcError::OutputFailed`, `UnitOutcome::OutputFailed` and
  `RunSummary::write_failed` are new, so exhaustive matches and literals must add them;
  such a unit counts in `RunSummary::errors`. `InputRun::exit_status` is replaced by
  `finish`, and `InputRun::is_stopped` is new. An evaluator whose writer failed stays failed.
  The executable specification's `BC_SPEC_OUT_WRITES` sets the device, and the differential
  tests run programs on a file that takes a limited number of bytes.
- The C API's status of an evaluation (`BC_STATUS_ERR_EXECUTION` exactly when a unit failed) is
  the verified kernel `verified_c_run_status` (also checked by Kani). `BcStatus` is now defined
  in `bc_core::verified_kernels` and re-exported by `bc_c_api` under the same name, with the
  same values; the behavior is unchanged.
- The specification now takes the evaluation nesting limit from its options at the start of
  every unit, as it already did for the syntax limit, and the driver sets the evaluator's limit
  there too. So the limit that `Session::limits` reports is, by the theorem, the one each unit
  of the next input uses; before, nothing related the two once an input had run. The value
  set is always the one the evaluator already had, so the behavior is unchanged. As with the
  syntax limit already, `InputRun` uses the evaluation limit the evaluator had when `InputRun::new`
  was called: a later change to `Evaluator::max_eval_depth` no longer takes effect during the run.
- `bc_clone` runs its inputs through the new `bc_core::InputRun`, which is verified: it starts
  each input, runs its next unit, decides when the input has ended or `quit` stops the run, and
  gives the exit status. Its theorem states that, once the last input has ended,
  the output, the diagnostics and the exit status are those of the specification's `run` on the
  inputs (unless that leaves its model), if the evaluator
  began in the initial state and nothing else touched it (the new verified `Evaluator::configure` keeps it for
  `bc_clone`'s settings). `bc_clone`'s own loops now only read the files and call these steps
  under `catch_unwind`. This replaces the composition
  lemma `lemma_outcome`, which no front end used, and `run_non_interactive_block` takes the
  `InputRun` instead of returning a `RunSummary`.
- The decisions left in the front ends are verified kernels, proved by Verus and checked by
  Kani: the run-once of the `no_std` heaps of the C API and Zephyr (`verified_init_once`, which
  replaces a copy in each crate; that it skips `init` once `done` is set is Kani's), the reading of the Zephyr console's input
  (`verified_zephyr_input`), and the step and the allocation counters of the QEMU runner's
  stack and heap measurement (`verified_next_word`, `verified_used_after_alloc`,
  `verified_used_after_dealloc`). Fixed with them, for values the targets never reach: a stack
  scan ending at an address that is not a multiple of 4 returned an address past its end, the
  scan's step and the allocator's counters could overflow, and Zephyr's REPL read a console
  value above 255 as its low byte instead of ignoring it.
- `crates/bc_inventory` counts every production function of the workspace and the examples by
  the tool that covers it (Verus, an assumption of Verus, Kani, Miri, or a branch-free shim run
  by an integration test) in `docs/VERIFICATION_INVENTORY.md`, and lists each one outside Verus
  with what covers it, read from the function's `// coverage:` comment. Functions generated by
  macro invocations are not seen. Its rules are written as Verus specifications, and its decisions are
  proved to follow them. `cargo run -p bc_inventory -- --check` (pre-commit and CI) fails when
  the file is out of date or any crate breaks a rule; a crate added to the workspace or the
  examples is checked from the start.
- Every function of `bc_clone` is in a tier: its entry points (`main`, the Ctrl-C handler, the
  creation of the engine thread) are branch-free shims, and the rest is run by unit tests under
  Miri. Two decisions moved into verified code in bc_core: counting the outcome of a unit
  (`RunSummary::record`, also checked by Kani) and choosing the interactive mode
  (`verified_cli_is_interactive`).
- Every function of `bc_c_api` is in a tier: the `extern "C"` functions and the output writers
  are run by unit tests under Miri, `write_c_string` by Kani, and the parts of the `no_std` build
  (its heap, critical section and panic handler) are shims run by the new
  `scripts/run_c_api_link_tests.sh`, which links a C program against `include/bc_core.h` and the
  static library built with and without `std` (CI job `c_api_link`). Nothing compiled the header
  from C before. The heap's run-once decision is the verified kernel `verified_init_once`.
- Every function of `bc_zephyr` is in a tier: the entry point called from C, the REPL, the
  self-tests and the console writer are run by unit tests under Miri, and the parts of the
  `no_std` build (its heap, critical section, panic handler and the report to QEMU's test
  device, whose value is chosen by the new verified kernel `verified_qemu_test_exit_code`) are
  shims run by `scripts/run_zephyr_tests.sh`. That script now fails when QEMU does not exit with
  status 0 through the test device (it only read the output before), and it also builds the REPL
  image (`CONFIG_BC_QEMU_REPL=y`), types into its serial console, and checks that exhausting the
  heap prints the panic and halts; neither the REPL on Zephyr nor its panic handler ran before.
- Every function of `bc_qemu_riscv32` is in a tier. The crate has a library, run by host unit
  tests under Miri (new stage `qemu` of `scripts/run_miri_tests.sh`): the self-tests and their
  verdict, the nesting workloads, the M5Stamp measurement loop, the serial writer and the
  peak-counting allocator. The riscv32-only binary keeps the hardware glue as branch-free shims,
  and its exit status is `verified_qemu_test_exit_code` instead of its own constants.
  `scripts/run_qemu_riscv32_tests.sh` now also runs the M5Stamp measurement build at 128 levels
  (every workload must finish) and at 160 (the heap must run out and end in the panic handler
  with status 1); neither that build nor the runner's panic handler ran in a test before.
  `scripts/measure_m5stamp_stack.sh` prints QEMU's exit status for each limit. The stack
  painting shared by the measurement and the M5Stamp C3 application's self-test leaves 1 KiB
  below the stack pointer unpainted instead of 64 bytes, so that the frames of the functions it
  calls are not overwritten; on QEMU every stack figure grew by 16 bytes, and none of the heap
  figures changed.
- Every function of `bc_build_info` is in a tier, and build scripts are counted as production
  code. The decisions of its `build.rs` (the override, whether the crate is in the workspace's
  work tree, the short commit, `-dirty`, the files to watch) moved to `src/commit.rs`, which the
  library's unit tests run under Miri on a fake git (new stage `build_info` of
  `scripts/run_miri_tests.sh`); `build.rs` passes it the real environment, file system and git
  and prints the same directives as before. The test of `bc_clone -v` now checks that the
  commit is `HEAD`'s when the workspace is a git work tree; before, only its form was
  checked (and, in the release workflow, that it is neither `unknown` nor `-dirty`). `bc_qemu_riscv32`'s build script points the linker at its directory for
  `memory.x` instead of copying the file into `OUT_DIR`.
- The M5Stamp C3's board test (`scripts/flash_and_test_m5stamp_c3.sh`) also checks that the
  REPL received nothing before its first prompt, types into it (`scale`, `2^10`) and then
  exhausts the heap, which must end in the panic handler with
  nothing printed after it, so every shim of the binary is run on the board. CI's mutation
  testing also mutates the application's library, which is outside the workspace (on its own,
  in place, with the host target); the binary and the build script, which only the board runs,
  are excluded.
- Every function of the M5Stamp C3 application is in a tier. Its decisions (the self-test report,
  the stack budget and the serial REPL) moved from the binary to the application's library,
  whose unit tests run on the host and under Miri (new stage `m5stamp` of
  `scripts/run_miri_tests.sh`). The 60% stack budget is the verified kernel
  `verified_m5stamp_stack_within_budget` (also checked by Kani). The application uses the QEMU
  runner's library for the self-tests, the nesting workloads and the serial writer, instead of
  copying them and including `stack_workloads.rs` by path; that library's binary dependencies
  are now behind its default feature `bin`. The binary (`main`, the panic handler, the serial
  output and the stack region) is a set of branch-free shims run on the board, and `build.rs`
  only prints the link argument.
- Every function of the Wasm binding is in a tier: the exported functions and the session are
  run by its unit tests under Miri (new stage `wasm` of `scripts/run_miri_tests.sh`), including
  `set_max_depth` of the feature `stack-probe`, which no test ran before. The host checks
  (pre-commit, CI, `scripts/build_wasm.sh`) now cover it with `--all-features`, pre-commit and CI
  check its formatting, and CI mutates it. The number of an extension policy, which the Wasm
  binding and `bc_session_set_extension_policy` of the C API take, is read by the verified kernel
  `verified_extension_policy` (also checked by Kani); the behavior is unchanged.
- CI's mutation testing fails when a mutant is missed even if another one timed out:
  cargo-mutants then exits with the status of a timeout, which the job accepted. The nesting
  workloads' computed expectations are now checked against the evaluator at even and odd depths;
  the deepest depth that the self-tests check had always been odd, so a wrong expectation for even
  depths went unnoticed.
- A shim may contain a `loop` that has no `break`: such a loop only halts (a panic handler's
  spin loop) and decides nothing. Its body is still checked for branches.
- In bc_core, everything Verus assumes is in a file whose name starts with `trusted` and every
  function Verus does not check is in a file whose name starts with `trusted` or `unverified`,
  with the Miri-run test that exercises it. Fourteen small functions moved into Verus
  (`Evaluator::scale`, `ibase` and `obase`; `UnitAccumulator::finish`, `is_pending`, `clear`,
  `Default` and `Clone`; `BcError::syntax`; `Parser::take_code`, `set_max_depth`,
  `set_extension_policy` and `take_extension_uses`; the lexer's `input unit too long` error),
  and each trusted wrapper has a test of its contract.
- `bc_clone` reads its options with the verified kernel `verified_cli_parse_options`, which is
  proved equal to a recursive specification of the rules (left to right, the first invalid
  option or `-v` ends the reading, `-s` wins over `-w`). It replaces the Verus design model of
  the option parsing, which production did not call, and with it `verus_proofs.rs`.
- The serial REPLs of Zephyr and the M5Stamp C3 choose their line-editing action with the
  verified kernel `verified_zephyr_repl_action`, which proves that a backspace is chosen only for
  a non-empty line and a character is appended only below the line limit. The Verus design models of the C-FFI copy (covered by the
  Kani harness on the production `write_c_string`) and of the Zephyr line editor were removed.
- The parsing of an input is proved against the specification, so that the theorem now
  covers `Evaluator::run_source`, and `bc_clone`'s run over its inputs (`InputRun`):
  the lexer (`tokenize`), the parser (`parse_unit`), the unit splitting (`split_units`) and each unit
  (`run_unit`). The front ends' loops over lines and files remain unproved (`AGENTS.md`).
- `run_source` is a loop over a proved step, `Evaluator::run_next_unit` on `SourceUnits`, that
  splits off the next unit and runs it. `bc_clone` runs files and piped standard input through
  this step, guarding each unit against an internal panic as before, instead of its own unproved
  loop over `UnitAccumulator::push_line` and `run_unit`. `run_source` no longer splits the whole
  text into units before running the first one, so it no longer holds a second copy of the text.
- **Executable specification.** `crates/bc_spec` defines `bc_clone`'s stdout, stderr and exit
  status for any input: input units, tokens, parsing, evaluation, output
  and diagnostics. With `-l`, `scale` starts at 20 and each function of the library gives the
  exact value of its real function truncated toward zero, or `argument too large` for the
  arguments of `e` and `j` that `bc_clone` rejects (`crates/bc_spec/src/reals.rs`).
  `exec_spec_verified!` compiles it into the reference interpreter
  `bc_spec_oracle` (`scripts/build_spec_oracle.sh`) and proves the compiled code equal to the
  specification, except that the oracle cannot compute the library's values: it stops with
  "not modeled" at the first call of one (assuming that `std::process::exit` does not
  return; the real functions are declared without a definition in `trusted_reals.rs`), and lemmas prove its arithmetic and output exact against integer definitions
  (`spec_num.rs`, `l0_format`). It is a Cargo package outside `default-members`, verified with
  `cargo verus verify -p bc_spec`.
- **Arithmetic and output.** `BCNum`'s operations (`add`, `sub`, `mul`, `try_div`, `try_mod_op`,
  `try_pow`, `try_sqrt`, `length`, `scale_func`, the comparison `cmp_val`) and the value of a
  constant compute the integer definitions of the POSIX operations exactly. The output of a
  number (`format_bytes`) writes the specification's `l0_format` for every `obase`, and the
  70-column wrapping matches the specification's `write_wrapped`.
- **Evaluator.** Expression evaluation, statement execution, function calls and the execution of
  an input unit (`Evaluator::run_parsed`: `-w`/`-s` diagnostics, syntax and runtime diagnostics,
  `quit`, whether the unit failed) refine the specification for every program the parser builds,
  with or without `-l` (partial correctness).
  `Evaluator::new` and the public setters are proved to establish and keep the invariant that
  these theorems assume.
- **Math library.** Verus proves, over the reals, that the ball operations contain their exact
  results, that the retry loop returns the truncation of the true value, that the balls of π and
  ln 2 and of each series with its tail bound contain their values, and so that an `Ok` result of
  `s`, `c`, `a`, `l`, `e` or `j` is the exact value truncated toward zero (partial correctness:
  that a series loop ends is not proved). The facts of real analysis the proofs assume are stated
  as axioms with their sources in `crates/bc_core/src/trusted_math.rs`.
- **Tests.** `crates/bc_cli/tests/spec_differential.rs` compares `bc_clone` with the specification
  on random programs, including inputs that cannot be compared with GNU `bc` (syntax errors,
  `ibase` changes, `-s`/`-w`, `-l` without calls of its functions, `quit`, invalid UTF-8), checks the parser's output against the
  specification's, and checks the specification against GNU `bc`. The POSIX conformance script
  also runs against the specification (`BC_BIN=target/bc_spec_oracle`). A second differential
  fuzzer generates deeply nested programs.
- **Integers.** Only nine primitive `num-bigint` operations are trusted (`+`, `-`, `*`, the
  truncating quotient and remainder, comparison, clone, two conversions and the bit length);
  the others, including the integer square root and the decimal digit count, are derived from
  them in verified code. The arithmetic primitives are tested on multi-limb values against the
  specification's decimal arithmetic, and long products (where `num-bigint` uses Karatsuba and
  Toom-3) against schoolbook multiplication.
- **Build.** `bc_core` is verified with `cargo verus verify -p bc_core --features verify`; the
  `verify` feature links `vstd` and the specification, which production builds never link.
- **CI.** The checks run as parallel jobs, each with a time limit: lint, tests with coverage,
  the specification, the embedded targets, Zephyr, Verus, Kani, Miri (one job per crate, and
  `bc_core` split by test name) and mutation testing (split with `cargo mutants --shard`). The
  differential tests run against GNU `bc` 1.08.2 built from source (`scripts/install_gnu_bc.sh`)
  rather than the runner's `bc`. `scripts/run_miri_tests.sh STAGE [-- ARGS]` runs one stage.
- **Coverage gate.** The line-coverage gate is 97% (it was 98%). Most uncovered lines are
  branches that the proofs make unreachable, which tests cannot reach.

### Math library
- `s`, `c`, `a`, `l`, `e`, `j` compute with rigorous error bounds (midpoint-radius interval
  arithmetic) and return a result only when every value within the bounds truncates to it,
  recomputing with twice the guard digits otherwise. The result is the exact value truncated
  toward zero for every argument, not only where fixed guard digits happened to suffice.
  `docs/MATH_ERROR_BOUNDS.md` derives the bounds.
- `e(x)` with a very large argument no longer crashes or returns 0 (`e(-(10^20))` aborted with an
  internal error and `e(10^20)` printed `0`), and `j(n,x)` with an order outside the 64-bit range
  no longer computes `J_0` (`j(10^20,1)` printed `.765…`) or aborts
  (`j(-9223372036854775808,1)`). Results that truncate to 0 are returned without computing them;
  an argument of `e` or `j` whose integer part exceeds 2 000 000 000, and an order of `j` outside
  the range whose result is not provably 0, are the new runtime error `argument too large`.

### Behavior changes and fixes
- **A failing self-test run on QEMU exits with status 1.** The bare-metal runner and the Zephyr
  application wrote the SiFive test device's failure value with exit code 0, so QEMU exited with
  status 0 whether or not the self-tests passed. `scripts/run_qemu_riscv32_tests.sh` reads only
  that status, so a failing bare-metal self-test or a panic passed it; the Zephyr script read the
  output. The same holds for a fatal error during the Zephyr self-tests, such as a stack overflow.
- `UnitAccumulator::default()` starts at line 1, like `new`.
- A unit of many lines is split in linear time. Each line used to rescan the whole unit, so that
  the time grew with the square of the number of lines (a function of 60000 lines took minutes).
- An input unit longer than 1 000 000 000 bytes is now the syntax error `input unit too long`
  (`docs/COMPATIBILITY.md` §2), instead of leaving the range the lexer's bounds were checked for.
- **Input.** A NUL character no longer ends the input unit silently: it is reported as
  `illegal character: ^@` and processing continues. Other control characters are shown as `^X`,
  and DEL and non-ASCII characters as octal escapes (`\177`), as in GNU `bc`. Input that is not
  valid UTF-8 is no longer discarded without a diagnostic: invalid bytes are reported as illegal
  characters and the rest is processed, on standard input (also interactively) and in files, and
  such a file is no longer `cannot open file`. Input is read as bytes and not decoded: the
  bytes of a string are printed unchanged (as in GNU; before, invalid UTF-8 became U+FFFD), and
  outside a string an invalid byte is shown as itself (`\377`), while a well-formed multi-byte
  character is shown as one (`\303\251`). The C API no longer rejects code that is not UTF-8
  with `BC_STATUS_ERR_EXECUTION`. An unterminated string is reported at the line where it
  starts.
- **Nesting limit.** Deep nesting no longer crashes with a stack overflow (a 20 000-term sum,
  10 000 nested parentheses or recursion 10 000 calls deep aborted the process, and could corrupt
  memory on embedded targets). Statements, expressions and pending calls have a nesting limit
  (`docs/COMPATIBILITY.md` §2), reported as `nesting too deep`. The CLI evaluates on a 512 MiB
  stack with a limit of 100 000 levels; embedders set `Evaluator::max_depth` or call the new
  `bc_session_set_max_depth`. The Zephyr main stack grows to 96 KiB.
- **`ibase` in functions.** Numeric constants in a function body are interpreted in the `ibase` in
  effect when the function was invoked, as POSIX requires, even if the body changes `ibase`:
  `define f() { ibase = 16; return (10) }; f()` printed 16 and now prints 10.
- **Powers on 32-bit targets.** On RISC-V and Wasm, a power of a number without fractional digits
  whose exponent does not fit in 32 bits, such as `1^5000000000`, is no longer
  `scale too large`.
- **Diagnostics.** A syntax error no longer clears the `break` and `return` flags (only a runtime
  error does; no unit leaves them set). A diagnostic's line number above 2³² − 1 is replaced by
  the unit's first line (`docs/COMPATIBILITY.md` §3.2).
- A name repeated in a function's parameter and `auto` lists is accepted (now documented).

### Command line
- Options follow the XBD 12.2 Utility Syntax Guidelines, as POSIX requires: options may be grouped
  (`-lw`), `--` ends the options, and `-` is a file operand. Long options are reported as
  `bc: unrecognized option '--name'`.
- `-v` and `--version` print `bc_clone VERSION (COMMIT)`, such as `bc_clone 0.5.0 (a916de2)`,
  and exit with status 0 without reading any input. `COMMIT` is the first 7 digits of the git
  commit of the build, with `-dirty` if a tracked file differed from it (best effort: an edit is
  seen once it reaches git's index), or `unknown` without git
  (`BC_CLONE_GIT_COMMIT` sets it). The new crate `bc_build_info` records them; the C API
  (`bc_version()`), the Wasm module (`version()`, shown on the web page) and the start-up banners
  of Zephyr, the M5Stamp C3 and the bare-metal QEMU build show the same line, and the release
  workflow checks that the binaries and the QEMU packages name the tag's version
  (`scripts/check_version_line.sh`).

### API changes (`bc_core`)
- New `InputRun` (`new`, `start_input`, `start_line_input`, `run_line`, `run_next_unit`,
  `record_unmodeled`, `is_stopped`, `is_quit`, `summary`, `finish`) runs a front end's inputs in order,
  each given as a whole text or line by line, and `Evaluator::configure` sets the nesting limits, the extension policy and the initial
  `scale` as `bc_clone` does.
- The name of an input (`source` of `Evaluator::run_unit`, `run_source` and `run_next_unit`,
  and `STDIN_SOURCE`) is bytes (`&[u8]`), as the input is, so that a file name need not be
  UTF-8. `ErrWriter::write_raw` writes bytes to the diagnostic stream. The new kernels
  `verified_cli_option_letter_len` and `verified_cli_exit_status` are public.
- `BinOp::from_symbol` and `AssignOp::from_symbol` are removed, and `RelOp::from_symbol` exists only
  in tests: the parser reads the operator from the token's bytes.
- `BcError::Syntax` no longer has the debug-only field `detail`, and `BcError::syntax` takes only
  the line. `Lexer::try_peek_token` returns the token's kind. `Lexer::line` and `Parser::lexer` are
  private.
- The `Evaluator`'s state is no longer public: `variables`, `arrays`, `functions`,
  `math_enabled`, the output streams, the `break`/`return`/`quit` flags and `return_value` are
  crate-private, so that code outside `bc_core` cannot store a number that breaks the invariant
  the proofs rely on (every scale at most `BC_SCALE_MAX`). Front ends use the new methods
  `stderr_writer()` (an `ErrWriter` with `write_fmt` and `flush`, so `writeln!` works),
  `request_quit()`, `clear_quit()` and `reset_control_flags()`; `max_depth` and
  `extension_policy` stay public.
- The panicking convenience wrappers (`BCNum::from_string`, `div`, `mod_op`, `pow`, `sqrt`,
  `Lexer::get_next_token`, `Lexer::peek_token`, `Parser::new`, `Parser::parse_program`,
  `Evaluator::evaluate`, `Evaluator::execute`) are removed from the public API. Use the `try_*`
  forms, which return every error as an `Err`.
- `BCNum`'s arithmetic (`add`, `sub`, `mul`, `try_div`, `try_mod_op`, `try_pow`, `try_sqrt`,
  `length`, `cmp_val`, `from_digit_values`), `format_bytes`, the math library functions
  (`math::bc_sin`, …, `bc_bessel`) and the kernels in `verified_kernels` that no front end
  calls are no longer public. They require bounds that nothing checks at run time (every scale
  at most `BC_SCALE_MAX`), so a caller outside `bc_core` could break the proofs' preconditions
  with a `BCNum` built by `BCNum::new`. Evaluate through `Evaluator` instead.
- `BCNum::format_obase` is replaced by `try_format_obase`. It returns the new
  `RuntimeError::BaseOutOfRange` for an `obase` outside 2 to `BC_BASE_MAX`, and `ScaleTooLarge`
  for a scale above `BC_SCALE_MAX`.
- `BCNum::try_from_string` returns `BaseOutOfRange` for an `ibase` outside 2 to 16, and
  `ScaleTooLarge` for a constant with more than `BC_SCALE_MAX` fraction digits before converting it, and reads a constant with the evaluator's verified digit
  conversion. Lowercase letters read as uppercase; the result for characters that cannot appear
  in a constant is unspecified (they used to read as 0).
- The new `RuntimeError::MathArgumentTooLarge` is reported as `argument too large` (see
  Math library), and so is the new `RuntimeError::MathPrecisionExhausted`, returned by a `-l`
  function that reached its largest working precision.
- Operators in the syntax tree are enums instead of strings: `Expr::BinaryOp(BinOp, …)`,
  `RelationalOp(RelOp, …)`, `AssignOp(AssignOp, …)` (`Assign` or `Compound(BinOp)`),
  `Negate(…)` instead of `UnaryOp(char, …)`, and `Update(increment, prefix, target)` instead of
  `UpdateOp(String, prefix, target)`, in the order of the specification's operator codes.
- Array frames are `BTreeMap<usize, BCNum>` instead of `BTreeMap<BigInt, BCNum>` (subscripts are
  below `BC_DIM_MAX`). `BcError::in_function` takes the function name as `&String`.
  `Register::name` is removed.
- Input is bytes: `Lexer::new`, `Evaluator::run_source`, `Evaluator::run_unit` and
  `UnitAccumulator::push_line` take `&[u8]`, `UnitAccumulator` returns units as `Vec<u8>`,
  `Token::value` is a `Vec<u8>`, and a string in the syntax tree is
  `Stmt::StringLiteral(Vec<u8>)`. Pass `text.as_bytes()` where a `&str` was passed.
  `bc_cli`'s `count_open_braces` and `is_block_incomplete` take `&[u8]` too, and
  `run_non_interactive_block` takes the text as a `Vec<u8>`.
- New: `SourceUnits` (the units of a text, split off one at a time) and
  `Evaluator::run_next_unit`, which runs the next of them, for a front end that runs the units
  of a text itself.
- `BcWriter` has a new method `write_bytes`, through which the evaluator writes all output.
  Its default implementation passes the bytes to `write_str`, replacing invalid UTF-8 with
  U+FFFD; a writer to a byte stream overrides it to write them unchanged (`bc_cli`'s
  `IoWriter` does). The output streams used to drop a chunk that was not UTF-8.
- `bc_core` denies `unwrap`, `expect`, `panic!`, and lossy integer casts outside tests.

## v0.4.0 — 2026-10-26

This release makes POSIX.1-2024 the authoritative specification and fixes the defects found by
reviewing the verification suite and testing against GNU `bc`. All behavior is specified in
[docs/COMPATIBILITY.md](docs/COMPATIBILITY.md).

### Release assets
- Releases now also include the example targets, each with run/flash scripts and a README:
  the WebAssembly web app, the bare-metal M5Stamp C3 firmware, the bare-metal QEMU RISC-V 32
  self-test images, and the Zephyr RTOS images (QEMU RISC-V 32 with self-test and REPL variants,
  and M5Stamp C3). `scripts/package_release.sh` builds them.
- `scripts/setup_zephyr_workspace.sh` creates a pinned Zephyr v3.7.2 / SDK 0.16.8 workspace.
  CI now builds and tests the Zephyr application on QEMU on every push.
- The Zephyr application has a `CONFIG_BC_QEMU_REPL` option to start the REPL on QEMU.

### Behavior changes
- **Runtime errors no longer print Rust panic messages.** Errors use GNU `bc`'s wording without the
  bytecode address, e.g. `Runtime error (func=f): Divide by zero` and
  `(standard_in) 3: syntax error`. Processing continues with the next input unit. A unit is one
  line, or one multi-line construct.
- **Exit status**: 1 if any syntax or runtime error occurred, otherwise 0. Earlier files no
  longer stop later files and stdin from being processed.
- **Limits** (`docs/COMPATIBILITY.md` §2):
  - `scale` is clamped to 0..1 000 000 000, `obase` to 2..2 147 483 647, and `ibase` to 2..16,
    with GNU-style warnings (`negative scale, set to 0`, …);
  - array subscripts outside 0..16 777 215 are runtime errors;
  - exponents outside the 64-bit range are errors;
  - a non-integer exponent warns.
- Syntax errors are reported with line numbers that count across the whole input.
- `break` outside a loop and `return` outside a function are syntax errors.
- `return ()` returns 0, as POSIX allows.
- New options `-s` (reject GNU extensions) and `-w` (warn about them).
- In a multi-digit number, a digit ≥ `ibase` counts as `ibase`−1, as in GNU `bc`.
- `l(x)` for x ≤ 0 returns 1 − 10^scale at the caller's scale.

### Fixed
- `scale=4294967297; x = 1/3; x == 0.3` printed 1. Scales were silently truncated to 32 bits.
- `s(x)` and `c(x)` lost accuracy for large arguments (`scale=20; s(10^40)`).
- `A = 1` (a number on the left of `=`) was accepted. `a + b = 3` silently did nothing; it is now
  `a + (b = 3)`, as in GNU `bc`.
- `(a = 5)` was not printed.
- A name first used as a function parameter or `auto` local caused an internal panic when it was
  assigned at top level after the call.
- An array subscript in `a[i++] += 1` or `a[i++]++` was evaluated twice. The target of `op=` is now
  read before the right-hand side, so `c = 5; c += c++` gives 10, as in GNU `bc`.
- An unterminated block at the end of input was silently ignored.
- `%` by zero reports `Modulo by zero`; zero to a negative power reports `divide by zero`.
- C API: a `default_scale` above the limit could break the evaluator's scale invariant. An
  output that does not fit the caller's buffer now leaves an empty string instead of an
  untouched buffer.
- Zephyr and ESP32-C3 REPLs: multi-line input (including POSIX function definitions) now works,
  and input lines are capped at 1024 bytes so typing cannot exhaust the heap.

### API changes (`bc_core`)
- Errors are typed: `BcError` / `RuntimeError` replace `String` and `&'static str`.
- New `driver` module: `UnitAccumulator`, `Evaluator::run_unit`, and `Evaluator::run_source`.
- The `scale`, `ibase`, and `obase` fields are private. Use `scale()` / `set_scale()` (clamping),
  `ibase()`, and `obase()`.
- New `Evaluator::extension_policy` (`ExtensionPolicy`) and `Expr::Paren`. Registers are
  `Expr::RegisterAccess(Register)`.
- C API: `bc_session_set_extension_policy()`. Wasm: `BcSession.set_extension_policy()`.

### Verification
- `docs/COMPATIBILITY.md`: a POSIX.1-2024 based specification used as the test oracle.
- The differential tests compare stdout, diagnostics, and exit status (they previously compared
  stdout only).
- The POSIX conformance suite has expected outputs derived from the standard, and each case runs
  in the default mode and with `-s`.
- Property tests check the arithmetic against an exact reference. Random programs are compared
  with GNU `bc`. The math library is checked against GNU `bc` at `scale + 100`.
- Kani verifies the production C-FFI output helper. Miri also runs the C API under Tree Borrows.
- Documentation states what the Verus, Kani, Miri, property, differential, and mutation layers
  do and do not cover.
