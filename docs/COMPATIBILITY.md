# bc_clone Compatibility Specification

This document defines the behavior that `bc_clone` v0.4.0 implements. It is the oracle for the
test suites: if the implementation and this document disagree, that is a bug in one of them.

- **Normative base**: POSIX.1-2024 (IEEE Std 1003.1-2024, Issue 8), *bc — arbitrary-precision
  arithmetic language*: <https://pubs.opengroup.org/onlinepubs/9799919799/utilities/bc.html>.
- **Implementation-defined behavior**: where POSIX says *undefined* or *unspecified*, or leaves a
  value to the implementation, `bc_clone` follows GNU `bc` 1.08 closely and records the choice in
  §2 and §3.
- **Extensions**: §4 lists the non-POSIX syntax that `bc_clone` accepts. `-s` rejects these
  extensions and `-w` warns about them.
- **Known differences from GNU bc**: §5.

> **Status.** Every item in this document is implemented and covered by tests in
> `crates/bc_cli/tests/integration_tests.rs`, `scripts/run_posix_compliance_tests.sh`, or the unit
> tests of `bc_core`. A change in behavior must update this document in the same commit.
>
> **Executable specification.** `crates/bc_spec` states the same behavior as a
> Verus function from input bytes to stdout, stderr and exit status, which the differential tests
> run as their oracle. The values of the `-l` functions are the exact values of §3.4, which the
> oracle cannot compute: it stops at the first call of one. Where this document is silent, for example on the exact order of
> evaluation in §3.5, the specification is the reference.

---

## 1. POSIX requirements

Each item below is a normative requirement. `scripts/run_posix_compliance_tests.sh` checks each one
against an expected output written by hand (not against GNU `bc`).

### 1.1 Invocation
| Requirement | Notes |
|---|---|
| `bc [-l] [file ...]` | Files are read in order, then standard input. `bc_clone` also accepts `-s`, `-w` and `-v`/`--version` (§4). Options follow the XBD 12.2 Utility Syntax Guidelines that POSIX requires: they may be grouped (`-ls`), `--` ends them, and `-` is an operand (a file named `-`). A long option (`--name`) other than `--version` is an error |
| `-l` defines `s c a l e j` and sets `scale` to 20 | The serial REPLs of Zephyr and the M5Stamp C3 always have the library, so they start at 20 too |
| An unreadable file operand produces a diagnostic (`bc: cannot open file <f>`) and terminates bc with status 1 without processing anything further | Operands before it have already been processed, as in GNU |
| Standard error is used only for diagnostics | |

### 1.2 Lexical conventions
| Requirement | Notes |
|---|---|
| `NUMBER`: digits `0-9` and `A-F`, at most one radix point; `integer`, `.integer`, `integer.`, `integer.integer` | A lone `.` is not a number (§5) |
| Backslash-newline inside a `NUMBER` is ignored | |
| `STRING`: any characters except `"`; a backslash-newline inside a string is kept as-is | Issue 8 wording |
| Comments are `/* ... */` | |
| Keywords: `auto break define ibase if for length obase quit return scale sqrt while` | |
| A `NUMBER` is not a named expression: `A = 1` is a syntax error | |

### 1.3 Registers
| Requirement | Notes |
|---|---|
| `ibase` must be in 2..16 and `obase` in 2..`BC_BASE_MAX`; both default to 10 | Out-of-range handling: §3 |
| `scale` must be in 0..`BC_SCALE_MAX` and defaults to 0 | |
| Values assigned to `ibase`, `obase`, and `scale` are truncated to integers | |
| A single-digit value assigned to `ibase` or `obase` is read as hexadecimal (`ibase=A` always means 10) | |

### 1.4 Arithmetic and scale rules
Let *a* and *b* be the scales of the operands and *scale* the register value. Results that are not
exact are **truncated** (toward zero).

| Operation | Result scale |
|---|---|
| `-e` (unary minus), `++` / `--` | scale of the operand |
| `e1 + e2`, `e1 - e2` | max(*a*, *b*) |
| `e1 * e2` | min(*a*+*b*, max(*scale*, *a*, *b*)) |
| `e1 / e2` | *scale* |
| `e1 % e2` | max(*scale*+*b*, *a*). The value is `e1 - (e1/e2)*e2`, with `e1/e2` computed at *scale* |
| `e1 ^ e2`, `e2 >= 0` | min(*a*·\|e2\|, max(*scale*, *a*)) |
| `e1 ^ e2`, `e2 < 0` | *scale* |
| `sqrt(e)` | max(*scale*, *a*) |
| `length(e)`, `scale(e)` | 0 |
| assignment | the scale of the assigned value |

### 1.5 Output
| Requirement | Notes |
|---|---|
| Bases 2..16 use the digits `0-9A-F` | |
| For `obase > 16`, each digit is written as a decimal number zero-padded to the width of `obase-1` and preceded by a space (1024 in base 25 is ` 01 15 24`) | |
| Long numbers are split at 70 characters per line; each continued line ends with `\` | |
| Values with \|x\| < 1 print without a leading `0` (`.5`) | |

### 1.6 Statements and functions
| Requirement | Notes |
|---|---|
| `quit` stops execution at the point where it appears in the input, even inside a function definition or a compound statement | |
| `return`, `return ()`, `return (e)`; `return ()` returns 0 | GNU bc rejects `return ()` (§5) |
| Function parameters and `auto` variables are dynamically scoped | |
| Numeric constants in a function body are interpreted in the `ibase` in effect when the function is invoked (POSIX: "The values of numeric constants within a function shall be interpreted in the base specified by the value of the `ibase` register when the function is invoked") | The base is fixed for the whole call: in `define f() { ibase = 16; return (10) }`, `f()` returns 10 when called with `ibase` 10. At top level each constant uses the current `ibase` |
| Arrays may be passed as parameters (`f(a[])`), including as the last parameter (Issue 8, Austin Group Defect 1230) | |
| A relational expression is valid as the condition of `if`, of `while`, and as the middle clause of `for` | Other positions: §4 |
| An expression statement is printed unless it is an assignment | As in GNU's grammar, an assignment binds to the named expression right before it: `a + b = 3` is `a + (b = 3)` and is printed; `-a = 5` is `-(a = 5)` and is not printed; `(a = 5)` is printed |

### 1.7 Math library (`-l`)
POSIX defines `s(x)`, `c(x)`, `a(x)`, `l(x)`, `e(x)`, and `j(n,x)`. Each result is computed to the
`scale` in effect at the call, and `scale` is restored afterwards. POSIX states no accuracy
requirement; §3.4 defines the one `bc_clone` meets.

---

## 2. Implementation-defined limits

| Limit | Value | Rationale |
|---|---|---|
| `BC_SCALE_MAX` | 1 000 000 000 | Equals `MAX_VERIFIED_SCALE`, so every verified kernel's precondition holds and `2·scale` cannot overflow a 32-bit `usize`. |
| `BC_BASE_MAX` | 2 147 483 647 | Same value as GNU `bc`. |
| `BC_DIM_MAX` | 16 777 216 | Valid subscripts are 0..16 777 215 (POSIX: 0..`BC_DIM_MAX`−1), the same range GNU `bc` accepts. |
| `BC_STRING_MAX` | 2 147 483 647 | Same value as GNU `bc`. |
| Exponent of `^` | The integer part must fit in a signed 64-bit integer | Same as GNU's "MAX Exponent". |
| Length of an input unit | 1 000 000 000 bytes (`BC_UNIT_MAX`) | Keeps token positions, line numbers and the brace count within the proved bounds. A longer unit is not parsed: it is the syntax error `input unit too long`, on its first line, and counts as a failed unit. Accumulating lines stops at the limit, so the rest of an over-long construct is read as new units. GNU `bc` has no fixed limit |
| Nesting depth of the syntax | `bc_clone` CLI: 100 000 (20 000 in debug builds); library default (`DEFAULT_MAX_DEPTH`): 128; Zephyr: 80; QEMU bare metal: 1000; Wasm: 1000; M5Stamp C3: 128. Set with `Evaluator::max_depth` or `bc_session_set_max_depth` | Bounds the native stack of the parser. A statement, and an expression operator or operand, count as levels: the syntax tree of an input unit may be at most this deep, otherwise the syntax error `nesting too deep`. GNU `bc` has no fixed limit |
| Nesting depth of evaluation | `bc_clone` CLI: 2 000 000; the other targets and the library default: as the syntax limit. Set with `Evaluator::max_eval_depth` or `bc_session_set_max_eval_depth` (`bc_session_set_max_depth` sets both) | Evaluation runs on the heap, not the native stack, so this bounds the memory of deep and runaway recursion (about 320 bytes per level in the CLI). A statement, an expression operator or operand, and each pending function call count as levels: at most this many levels may be evaluated at once, otherwise the runtime error `nesting too deep`. A call `f(n - 1)` in `return (...)` takes 2 levels, so the CLI allows recursion about 1 000 000 deep. GNU `bc` has no fixed limit |
| Argument of `e(x)` | The integer part of \|x\| must be at most 2 000 000 000 (`EXP_ARG_MAX`), unless the result truncates to 0 | e^x then has at most about 8.7·10^8 integer digits, and the working precision stays within `MAX_VERIFIED_SCALE` |
| Arguments of `j(n,x)` | The order must fit in a signed 64-bit integer (excluding its minimum), and the integer part of \|x\| must be at most 2 000 000 000, unless the result truncates to 0 | The power series needs about \|x\|/2 extra digits; a larger order that is not provably 0 needs \|x\| > 3·10^18 |
| Exact scale of `a ^ b` | `scale(a) · \|b\|` must not exceed `BC_SCALE_MAX` | `bc_clone` computes the exact power and then truncates it. GNU truncates intermediate results, so it can evaluate `0.5 ^ 2000000000` (slowly). |

Every `BCNum` scale stays at most `BC_SCALE_MAX`. This invariant establishes the
`scale <= MAX_VERIFIED_SCALE` preconditions of the Verus-verified scale kernels, and keeps every
decimal shift below `u32::MAX`, including on 32-bit targets.

The library's public conversions check their arguments instead of clamping them as the
registers do (§3.3). `BCNum::try_from_string` with an `ibase` outside 2 to 16 and
`BCNum::try_format_obase` with an `obase` outside 2 to `BC_BASE_MAX` return
`RuntimeError::BaseOutOfRange`. `try_format_obase` of a value with a scale above `BC_SCALE_MAX`,
which only `BCNum::new` can build, returns `ScaleTooLarge`. Evaluation never raises
`BaseOutOfRange`.

Running out of memory (for example `scale=1000000000; 1/3`) is outside the language semantics: the
process may abort, as GNU `bc` does.

---

## 3. Behavior for undefined or unspecified cases

### 3.1 Errors and recovery
- **Runtime errors**: `bc_clone` prints a diagnostic to stderr, discards the remainder of the
  current *input unit*, and continues with the next one. An input unit is one line, or one complete
  multi-line construct (a braced block or a `define`). Example: `printf '1/0; 5\n7\n'` prints the
  diagnostic and then `7`.
- **Syntax errors**: a diagnostic, then processing continues with the next input unit.
- Dynamic scopes (parameters and `auto`) are restored when an error unwinds out of a function.
- **Input that is not valid UTF-8**: POSIX requires the input files to be text files, so other
  input is undefined. `bc_clone` reads each file and standard input as bytes and does not decode
  them (the C API reads its code string the same way). Inside a string, the bytes are printed
  unchanged, as in GNU. Outside a string, an invalid byte is an illegal character
  (`illegal character: \377`, §3.2) and processing continues with the next input unit.
  Command-line arguments are bytes too: a file whose name is not UTF-8 is opened, and its name
  is written byte for byte in diagnostics; an option letter that is not UTF-8 is reported as
  that raw byte (as GNU's `getopt` does), and a well-formed non-ASCII letter as itself
  (`bc: invalid option -- 'é'`).
- **Output that cannot be written**: when a write to standard output fails (a full disk,
  `>/dev/full`), `bc_clone` stops at once: it executes nothing after the print that failed, in
  its input unit (even one that never ends, `while (1) 1`) or after it, and writes nothing beyond
  that print to standard output, even if the device recovers. It writes
  `bc: cannot write standard output: <reason>` once, and exits with status 1 (so does
  `-v` when its line cannot be written). The device may have taken a part of the print that
  failed, and, if it recovers, the standard library may still write the rest of that print
  when the process exits. A *closed* standard output
  (`>&-`) is not detected: Rust's standard library treats it as `/dev/null`. A failure to write
  a diagnostic is not reported.
- **Signals**: `bc_clone` installs no handler for SIGINT, so it keeps the disposition it
  inherited, normally the default action, as POSIX specifies for `bc` (ASYNCHRONOUS EVENTS:
  Default): an interrupt ends `bc_clone` at once by the signal, in the REPL too, without a
  message (a shell reports status 130); a background job started with SIGINT ignored keeps
  ignoring it. On Unix, SIGPIPE is set to its default action, which the Rust runtime would
  otherwise replace with "ignore" (an ignored SIGPIPE inherited from the parent is not kept), so
  a closed pipe (`bc_clone f | head -1`) ends `bc_clone` by the signal, even inside a unit that
  never ends. On Windows, Ctrl-C ends the process with the console's default action.
- **The serial REPLs of the embedded targets** (Zephyr and the M5Stamp C3, `bc_core::SerialRepl`;
  specified in `crates/bc_spec/src/serial.rs`) group the lines typed into input units as
  standard input does and run each one as standard input (`(standard_in)`). They edit the line
  being typed themselves: carriage return or newline ends it; backspace or DEL erases its last
  character (echo `\b \b`); a printable ASCII character is appended and echoed while the line
  is shorter than 1024 characters, and every other byte is ignored. Ctrl-C discards the line
  and an unfinished unit (echo `^C`, then a new prompt); the discarded lines still count in the
  line numbers of later diagnostics. The prompt is `bc> `, or `... ` while a unit is
  unfinished. `quit` ends the REPL on Zephyr; on the M5Stamp C3, which has no process to end, it
  ends only its unit. POSIX does not describe an interactive editor, so these are
  implementation-defined.
- **Exit status**: 0 when all input was processed without any error. 1 when any syntax or runtime
  error occurred (processing still continues to the end), when an option is invalid, when a file
  cannot be opened, or when standard output cannot be written. Warnings do not change the exit
  status. `-v` exits with status 0 (§4). An interrupt or a closed pipe ends the process by the
  signal, with no exit status of its own.

### 3.2 Diagnostic formats
| Kind | Format |
|---|---|
| Syntax error | `<source> <line>: syntax error`, or `<source> <line>: illegal character: <c>` for a character that cannot start a token (`<source>` is the file name, or `(standard_in)` for stdin). As in GNU, `<c>` is written as `^X` for a control character (NUL is `^@`) and as octal escapes for DEL and non-ASCII bytes (`\177`). A well-formed UTF-8 sequence is one character, written as the escapes of all its bytes (`\303\251`); any other non-ASCII byte is a character of its own (`\377`; the surrogate encoding `\355\240\200` is reported as `\355`). GNU reports every byte separately and goes on reading the line, so its first diagnostic for an invalid byte is the same, but for a multi-byte character it prints one diagnostic per byte, and further ones for the rest of the line. A NUL is an ordinary illegal character, not the end of input. An unterminated string is reported at the line where it starts |
| Runtime error | `Runtime error (func=<name>): <message>` (`<name>` is `(main)` at top level) |
| Runtime warning | `Runtime warning (func=<name>): <message>` |

The message texts follow GNU `bc`: `Divide by zero`, `Modulo by zero`, `divide by zero` (zero to a
negative power),
`Square root of a negative number`, `Parameter type mismatch parameter <p>.`,
`Function <f> not defined.`, `Parameter number mismatch`, `Array <a> subscript out of bounds.`,
`exponent too large in raise`, `scale too large`, `argument too large` (math library), and
`nesting too deep` (§2). The last two are not in GNU. Input nested too deeply to parse is reported
as `<source> <line>: nesting too deep` instead of `syntax error`, and an input unit beyond the limit of §2 as
`<source> <line>: input unit too long`. Unlike GNU, `bc_clone` does not print a bytecode
address (`adr=N`). `<line>` is the line within the source; a line number above 4294967295 (2³² − 1), within the
unit or of the unit's first line, is not computed, and the unit's first line is printed instead.

### 3.3 Out-of-range and undefined operations
| Situation (POSIX: undefined) | Behavior |
|---|---|
| Division by zero / modulus by zero | Runtime error `Divide by zero` / `Modulo by zero` |
| `sqrt` of a negative number | Runtime error `Square root of a negative number` |
| Non-integer exponent | Warning `non-zero scale in exponent`; the integer part is used |
| `ibase` < 0, < 2, or > 16 | Warning `negative ibase, set to 2` / `ibase too small, set to 2` / `ibase too large, set to 16`; value clamped |
| `obase` < 0, < 2, or > `BC_BASE_MAX` | Warning `negative obase, set to 2` / `obase too small, set to 2` / `obase too large, set to 2147483647`; value clamped |
| `scale` < 0 or > `BC_SCALE_MAX` | Warning `negative scale, set to 0` / `scale too large, set to 1000000000`; value clamped. The sign is that of the assigned value (`scale=-0.5` warns). Also applies to `++`/`--` |
| Value of an assignment to a register | The value assigned, before clamping (`x = (scale = 2.7)` sets `x` to 2.7), as in GNU |
| A result or literal whose scale would exceed `BC_SCALE_MAX` (`%` with `scale + scale(b)` too large, `a^b` with a too-large exact scale) | Runtime error `scale too large` |
| Exponent outside the signed 64-bit range | Runtime error `exponent too large in raise` |
| Array subscript < 0 (including fractions like `-0.5`) or ≥ `BC_DIM_MAX` | Runtime error `Array <a> subscript out of bounds.` |
| Input digit ≥ `ibase` | As in GNU: a single-digit number keeps its face value (`ibase=2; 3` → 3); in a multi-digit number, such a digit counts as `ibase`−1 (`ibase=2; 12` → 3) |
| `break` outside a loop, `return` outside a function | Syntax error `Break outside a for/while` / `Return outside of a function.` (GNU wording) |
| Calling an undefined function, or calling with the wrong number of arguments | Runtime error |
| `e(x)` with x <= −2.3026·(`scale`+1) | 0, without computing e^x: 2.3026 > ln 10, so the result is below 10^−(`scale`+1) |
| `j(n,x)` with \|n\| >= 3·⌈\|x\|⌉ and \|n\| >= 4·(`scale`+1) | 0, without computing the series: \|J_n(x)\| <= (e\|x\|/(2\|n\|))^\|n\| <= 2^−\|n\| < 10^−`scale` |
| `e(x)` or `j(n,x)` outside the limits of §2 | Runtime error `argument too large` |
| A name repeated in a function's parameter and `auto` lists (`define f(x) { auto x ...`, `define f(x, x)`) | Each occurrence pushes a frame in order, so the last one is visible in the body (`auto x` starts at 0 and hides the parameter); all are popped on return. GNU rejects such a definition |
| `l(x)` with `x <= 0` | Returns −(10^scale − 1) for the caller's `scale`, like GNU's library (`scale=3; l(0)` → `-999.000`) |

### 3.4 Accuracy of the math library
For `s`, `c`, `a`, `l`, `e`, `j`, the result is the exact mathematical value **truncated toward
zero** to the current `scale`, for every argument within the limits of §2. The implementation
computes rigorous error bounds (interval arithmetic) and returns a result only when every value
within the bounds truncates to it; otherwise it recomputes with more digits.
[MATH_ERROR_BOUNDS.md](MATH_ERROR_BOUNDS.md) gives the argument, and Verus proves the whole
result of each function (partial correctness, assuming the facts of real analysis stated in
`crates/bc_core/src/trusted_math.rs`). The integration test `test_math_library_against_high_precision_oracle` also
checks every function against GNU `bc` evaluated at `scale + 100` and truncated.

The recomputation stops at a working precision of 3·10^9 digits (`MAX_WORKING_PREC`), with the
diagnostic `argument too large`, the same as the argument errors of `e` and `j` (§2). The
specification models the argument errors exactly but not this limit: whether it is reached is
not determined by the exact value, which is all the specification describes. Like the
exhaustion of memory, it is outside the specification, and the refinement theorem does not
speak of a run in which it is reached.

---

### 3.5 Order of evaluation
POSIX does not specify the order in which operands and side effects are evaluated. `bc_clone`
(and `crates/bc_spec`) use this order, which also decides which error is reported first:
- The operands of a binary or relational operator are evaluated left to right.
- In an assignment, the named expression (including an array subscript) is resolved first, then
  the right-hand side is evaluated, then the value is stored: `a[i++] = i` stores into `a[0]`, and
  `c += c++` adds the old value of `c`. The value of the assignment is the value assigned, even
  when a register clamps the stored value.
- In a call, the number of arguments is checked first; then the arguments are evaluated left to
  right (an array argument is copied when it is reached, and a type mismatch is reported when its
  argument is reached); then all parameter frames are pushed, followed by the `auto` frames.
- A whole input unit is parsed before any of it is executed, so a syntax error anywhere in the
  unit prevents the whole unit from running, and `quit` anywhere in it stops before the unit
  runs.

## 4. Extensions

These are accepted by default. Each use is reported with GNU bc's wording, as
`<source> <line>: (Warning) <description>` under `-w` (the unit still runs), or as
`<source> <line>: Error: <description>` under `-s` (the unit is not executed and counts as an
error). If both are given, `-s` wins. Embedders select the same behavior with
`Evaluator::extension_policy`, `bc_session_set_extension_policy` (C), or
`BcSession.set_extension_policy` (Wasm).

| Extension | Example |
|---|---|
| Identifiers longer than one letter (letters, digits, `_`) for variables, arrays, functions, parameters, and `auto` names — `multiple letter name - <name>` | `total = 5`, `define fib(n)` |
| A relational expression as a statement (its value, 0 or 1, is printed) — `comparison in expression` | `1 < 2` |
| `return` with an expression that is not in parentheses — `return expression requires parenthesis` | `return x + 1` |
| A function body that does not begin with a newline after `{` — `End of line required` | `define f(x) { return (x) }` |

### Command-line option `-v` / `--version`
`bc_clone -v` (or `--version`) writes one line to standard output and exits with status 0 (1 if
the line cannot be written) without reading any file or standard input:

```
bc_clone 0.4.0 (e574d44)
```

The part in parentheses is the commit the program was built from (its first 7 hexadecimal
digits), followed by `-dirty` if a tracked file differed from that commit, or `unknown` when the
build had no git repository (it can be set with the environment variable `BC_CLONE_GIT_COMMIT` at
build time). `-dirty` is best effort: it is updated when the git index changes, so an edit that
has not been staged is not seen. Unlike GNU `bc`, an abbreviation such as `--vers` is an error. The options are
read from left to right, as GNU `bc` does: an invalid option before `-v` is reported (status 1),
and nothing after `-v` is read. After `--`, `-v` is a file operand. `-s` rejects extensions of
the language only, not this option. The C API (`bc_version()`), the Wasm module (`version()`)
and the start-up banners of the embedded targets show the same line.

### Not supported in v0.4.0
These GNU `bc` extensions are a syntax error in every mode: `else`, `print`, `continue`, `halt`,
`limits`, `warranty`, `read()`, `&&`, `||`, `!`, `#` comments, relational operators inside larger
expressions (`x = (1 < 2)`), empty `for` clauses (`for (;;)`), `last` and `.` as "last printed
value", `define void`, and array references (`*a[]`). The names `last`, `halt`, etc. are ordinary
multi-letter identifiers.

---

## 5. Known differences from GNU bc 1.08

| Area | GNU bc | bc_clone |
|---|---|---|
| Math library accuracy | Can be wrong at low `scale` for large arguments (`scale=5; s(1000000)` → `-.27332`) | Exact truncation (`-.34999`) |
| Maximum `ibase`, digits | 36; digits `G`–`Z` are accepted | 16 (POSIX); only `0-9A-F` are digits, so `1G` is a syntax error |
| `BC_SCALE_MAX` | 2 147 483 647 | 1 000 000 000 |
| Exit status after errors | 0 | 1 (§3.1) |
| Output that cannot be written (`>/dev/full`) | Ignored, status 0 | Processing stops at the print that failed, a diagnostic, status 1 (§3.1) |
| Ctrl-C in the REPL | Prints `(interrupt) Exiting bc.` and exits with status 0 (outside the REPL, GNU too ends by the signal) | Ends by the signal, without a message (SIGINT's default action, §3.1) |
| `sqrt` of an exact value | `sqrt(1.000)` prints `1` | `1.0000` at `scale=4`, as POSIX's scale rule requires |
| `return ()` | Syntax error | Returns 0, as POSIX's grammar allows |
| A name repeated in the parameter and `auto` lists | Syntax error (`duplicate parameter names`, …) | Accepted (§3.3) |
| Negative result of `^` that truncates to zero | A "negative zero": `scale=6; (-0.008264)^3` prints `-0` and is `< 0` | `0`, equal to 0 |
| Diagnostics | Include `adr=N` | No address |
| Recovery after a syntax error | yacc error recovery; may report several errors per line and sometimes also discard the following line | One diagnostic, then the rest of the input unit is discarded (§3.1) |
| Unsupported extensions | — | §4 "Not supported" |
| Command-line options | `-h -i -l -q -s -v -w` and long forms; options can be grouped | Only `-l`, `-s`, `-w`, `-v` (groupable) and `--version`; any other option, including every other long option, is an error (status 1) |
| `-v` output | GNU's version and copyright notice | `bc_clone VERSION (COMMIT)` (§4) |
