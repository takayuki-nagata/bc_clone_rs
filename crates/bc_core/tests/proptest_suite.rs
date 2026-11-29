// SPDX-License-Identifier: MIT

//! Property-based tests (`proptest`) of `bc_core`'s public API: base-conversion round trips, and
//! that the parser and evaluator never panic. The arithmetic and the `-l` functions are tested
//! against exact references in the crate's unit tests (`src/math/proptests.rs`).

#![cfg(not(miri))]

use bc_core::verified_kernels::{
    REPL_ACTION_APPEND_CHAR, REPL_ACTION_BACKSPACE, REPL_ACTION_CTRL_C, REPL_ACTION_EVAL_LINE,
    verified_m5stamp_stack_within_budget, verified_repl_block_completeness,
    verified_zephyr_repl_action,
};
use bc_core::{
    BCNum, BcWriter, DEFAULT_MAX_DEPTH, Evaluator, ExtensionPolicy, Fed, InputRun, Lexer, Parser,
    RunSummary, SERIAL_MAX_LINE, STDIN_SOURCE, SerialRepl, UnitAccumulator, UnitOutcome,
};
use num_bigint::BigInt;
use proptest::prelude::*;
use std::sync::{Arc, Mutex};

fn pow10(n: usize) -> BigInt {
    BigInt::from(10).pow(n as u32)
}

/// Compares numeric value and scale (the coefficient representation must match exactly).
fn same(actual: &BCNum, expected: &BCNum) -> bool {
    actual.scale == expected.scale && actual.coeff == expected.coeff
}

/// A writer whose text the test reads afterwards.
#[derive(Clone, Default)]
struct Shared(Arc<Mutex<String>>);

impl core::fmt::Write for Shared {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        self.0.lock().map_err(|_| core::fmt::Error)?.push_str(s);
        Ok(())
    }
}

impl BcWriter for Shared {}

/// Runs `text` as standard input through an `InputRun`, as a whole text or line by line, and
/// returns the outcomes, the output, the diagnostics and the summary.
fn run_stdin(text: &[u8], by_lines: bool) -> (Vec<UnitOutcome>, String, String, RunSummary) {
    let out = Shared::default();
    let err = Shared::default();
    let mut ev = Evaluator::new(false, Box::new(out.clone()), Box::new(err.clone()));
    ev.configure(DEFAULT_MAX_DEPTH, DEFAULT_MAX_DEPTH, ExtensionPolicy::Allow);
    let mut run = InputRun::new(&ev);
    let mut outcomes = Vec::new();
    if by_lines {
        run.start_line_input(STDIN_SOURCE.to_vec());
        for line in text.split_inclusive(|&b| b == b'\n') {
            outcomes.extend(run.run_line(&mut ev, line));
        }
    } else {
        run.start_input(text.to_vec(), STDIN_SOURCE.to_vec());
    }
    while let Some(outcome) = run.run_next_unit(&mut ev) {
        outcomes.push(outcome);
    }
    let out = out.0.lock().map(|s| s.clone()).unwrap_or_default();
    let err = err.0.lock().map(|s| s.clone()).unwrap_or_default();
    (outcomes, out, err, run.summary())
}

/// Programs mixing every statement kind with bounded loops, recursion, arrays, registers, and
/// runtime errors.
fn arb_bounded_bc_program() -> impl Strategy<Value = String> {
    (
        0usize..=8usize,
        -1_000i64..=1_000i64,
        -1_000i64..=1_000i64,
        -100i64..=100i64,
        -4i32..=4i32,
        prop::sample::select(vec!["+", "-", "*", "/", "%", "^"]),
        prop::sample::select(vec!["==", "!=", "<=", ">=", "<", ">"]),
        0u32..=12u32,
        2usize..=20usize,
    )
        .prop_map(
            |(scale, a, b, c, exp, arith_op, rel_op, depth, obase)| {
                format!(
                    "scale = {scale}\n\
                     x = ({a}) {arith_op} ({b}); y = ({c}) ^ ({exp}); z = sqrt({a})\n\
                     if (({a}) {rel_op} ({b})) x\n\
                     define f(n) {{\nauto t[]\nt[n] = n\nif (n <= 0) return (t[n])\nreturn (n + f(n - 1))\n}}\n\
                     f({depth})\n\
                     for (i = 0; i < {depth}; i++) {{ q[i] = i * x; if (i == 5) break }}\n\
                     obase = {obase}; x + y + z; q[{depth} % 6]; obase = 10\n\
                     ({a}) / ({b} - {b})\n"
                )
            },
        )
}

proptest! {
    #![proptest_config(ProptestConfig {
        cases: 256,
        fork: false,
        .. ProptestConfig::default()
    })]

    #[test]
    fn prop_obase_ibase_integer_roundtrip(
        val in -1_000_000_000_000_000_000_000_000_000i128..=1_000_000_000_000_000_000_000_000_000i128,
        base in 2usize..=16usize
    ) {
        let n = BCNum::new(BigInt::from(val), 0);
        let formatted = n.try_format_obase(base).expect("base in range");
        let (negative, digits) = match formatted.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, formatted.as_str()),
        };
        let parsed = BCNum::try_from_string(digits, base).expect("at most BC_SCALE_MAX fraction digits");
        let parsed = if negative { BCNum::new(-parsed.coeff, parsed.scale) } else { parsed };
        prop_assert!(same(&parsed, &n));
    }

    #[test]
    fn prop_fraction_output_in_base_is_a_truncation(
        coeff in 0i64..=1_000_000i64,
        scale in 1usize..=6usize,
        base in 2usize..=16usize
    ) {
        // POSIX: the output has the smallest number k of base digits with base^k >= 10^scale,
        // and its value f = digits / base^k satisfies x - base^-k < f <= x (truncation).
        let x = BCNum::new(BigInt::from(coeff), scale);
        let printed = x.try_format_obase(base).expect("base in range");
        let (int_digits, frac_digits) = printed.split_once('.').unwrap_or((&printed, ""));
        let k = frac_digits.len();
        let base_k = BigInt::from(base).pow(k as u32);
        prop_assert!(base_k >= pow10(scale));
        prop_assert!(k == 0 || BigInt::from(base).pow(k as u32 - 1) < pow10(scale));
        let digits = format!("0{int_digits}{frac_digits}");
        let num = BigInt::parse_bytes(digits.as_bytes(), base as u32).unwrap();
        let f_scaled = &num * pow10(scale);
        let x_scaled = &x.coeff * &base_k;
        prop_assert!(f_scaled <= x_scaled);
        prop_assert!(x_scaled - f_scaled < pow10(scale));
    }

    #[test]
    fn prop_parser_never_panics_on_arbitrary_ascii(s in "[\\x20-\\x7E\\n]{0,256}") {
        if let Ok(mut parser) = Parser::try_new(Lexer::new(s.as_bytes())) {
            let _ = parser.try_parse_program();
        }
    }

    #[test]
    fn prop_evaluator_never_panics_on_bounded_programs(prog in arb_bounded_bc_program()) {
        let mut ev = Evaluator::new(false, Box::new(String::new()), Box::new(String::new()));
        let summary = ev.run_source(prog.as_bytes(), STDIN_SOURCE);
        // The last line always divides by zero; everything before it is valid.
        prop_assert!(summary.errors >= 1);
        prop_assert!(!summary.quit);
    }
}

proptest! {
    /// A standard input given line by line (`InputRun::run_line`, as `bc_clone`'s interactive
    /// loop gives it) runs as the whole text does.
    #[test]
    fn prop_a_line_input_runs_as_its_text(
        pieces in prop::collection::vec(
            prop::sample::select(vec![
                &b"1"[..], b"x = 2", b"x", b"1/0", b"@", b"quit", b"{", b"}", b"/*", b"*/",
                b"\"", b"\\", b"\r", b"\n", b"\n", b"\n", b";", b" ", b"\xff",
            ]),
            0..40,
        )
    ) {
        let text = pieces.concat();
        prop_assert_eq!(run_stdin(&text, false), run_stdin(&text, true));
    }

    /// `push_line` scans each line once, and its answers are those of scanning the whole
    /// accumulated text at every line, including lines that do not end in a newline.
    #[test]
    fn prop_push_line_matches_a_scan_of_the_whole_unit(
        lines in prop::collection::vec(
            (
                prop::collection::vec(
                    prop::sample::select(vec![
                        &b"{"[..], b"}", b"/", b"*", b"\"", b"\\", b"\r", b"\n", b"a", b"/*", b"*/",
                    ]),
                    0..6,
                ),
                any::<bool>(),
            ),
            0..30,
        )
    ) {
        let mut acc = UnitAccumulator::new();
        let mut buf = Vec::new();
        for (pieces, newline) in lines {
            let mut line = pieces.concat();
            if newline {
                line.push(b'\n');
            }
            buf.extend_from_slice(&line);
            let waits = buf.ends_with(b"\\\n")
                || buf.ends_with(b"\\\r\n")
                || verified_repl_block_completeness(&buf).1;
            let unit = acc.push_line(&line);
            if waits || buf.is_empty() {
                prop_assert_eq!(unit, None);
            } else {
                prop_assert_eq!(unit.map(|(text, _)| text), Some(core::mem::take(&mut buf)));
            }
        }
    }
}

/// A serial REPL's evaluator, with the math library as on the embedded targets.
fn serial_evaluator() -> (Evaluator, Shared, Shared) {
    let out = Shared::default();
    let err = Shared::default();
    let mut ev = Evaluator::new(true, Box::new(out.clone()), Box::new(err.clone()));
    ev.configure(64, 64, ExtensionPolicy::Allow);
    (ev, out, err)
}

/// The terminal, output, diagnostics and end of `input` typed into a `SerialRepl`.
fn serial_repl(input: &[u8], quit_ends: bool) -> (Vec<u8>, String, String, bool) {
    let (ev, out, err) = serial_evaluator();
    let mut repl = SerialRepl::new(ev, quit_ends);
    let mut term = Vec::new();
    for &b in input {
        if repl.feed(b, &mut term) == Fed::Line {
            repl.run();
            repl.prompt(&mut term);
        }
    }
    let out = out.0.lock().unwrap().clone();
    let err = err.0.lock().unwrap().clone();
    (term, out, err, repl.is_ended())
}

/// The same, by the loop that the Zephyr and M5Stamp REPLs ran before `SerialRepl`.
fn serial_old_loop(input: &[u8], quit_ends: bool) -> (Vec<u8>, String, String, bool) {
    let (mut ev, out, err) = serial_evaluator();
    let mut acc = UnitAccumulator::new();
    let mut line = Vec::new();
    let mut term = Vec::new();
    let mut ended = false;
    for &b in input {
        if ended {
            break;
        }
        match verified_zephyr_repl_action(b, line.len(), SERIAL_MAX_LINE) {
            REPL_ACTION_EVAL_LINE => {
                term.extend_from_slice(b"\r\n");
                line.push(b'\n');
                let outcome = acc
                    .push_line(&line)
                    .map(|(unit, first)| ev.run_unit(&unit, STDIN_SOURCE, first));
                line.clear();
                if quit_ends && outcome == Some(UnitOutcome::Quit) {
                    ended = true;
                    continue;
                }
                if outcome.is_some() && !quit_ends {
                    ev.clear_quit();
                }
                term.extend_from_slice(if acc.is_pending() { b"... " } else { b"bc> " });
            }
            REPL_ACTION_BACKSPACE => {
                line.pop();
                term.extend_from_slice(b"\x08 \x08");
            }
            REPL_ACTION_CTRL_C => {
                line.clear();
                acc.clear();
                term.extend_from_slice(b"^C\r\nbc> ");
            }
            REPL_ACTION_APPEND_CHAR => {
                line.push(b);
                term.push(b);
            }
            _ => {}
        }
    }
    let out = out.0.lock().unwrap().clone();
    let err = err.0.lock().unwrap().clone();
    (term, out, err, ended)
}

proptest! {
    /// `SerialRepl` behaves as the embedded REPLs' loop did, with either meaning of `quit`.
    #[test]
    fn prop_serial_repl_matches_the_old_loop(
        pieces in prop::collection::vec(
            prop::sample::select(vec![
                &b"1"[..], b"x = 2", b"x", b"1/0", b"@", b"quit", b"{", b"}", b"/*", b"*/",
                b"\"", b"\\", b"define f(x) {", b"return (x)", b"f(3)", b"\r", b"\n", b"\n",
                b"\x08", b"\x7f", b"\x03", b"\x01", b"\x1b", b"\xff", b";", b" ",
            ]),
            0..60,
        ),
        quit_ends in any::<bool>(),
    ) {
        let input = pieces.concat();
        prop_assert_eq!(serial_repl(&input, quit_ends), serial_old_loop(&input, quit_ends));
    }
}

/// The M5Stamp C3's stack budget is 60%, inclusive, and does not overflow at the extremes.
#[test]
fn test_m5stamp_stack_budget_boundaries() {
    assert!(verified_m5stamp_stack_within_budget(60, 100));
    assert!(!verified_m5stamp_stack_within_budget(61, 100));
    assert!(verified_m5stamp_stack_within_budget(0, 0));
    assert!(!verified_m5stamp_stack_within_budget(1, 0));
    assert!(verified_m5stamp_stack_within_budget(32_376, 185_204));
    assert!(!verified_m5stamp_stack_within_budget(
        usize::MAX,
        usize::MAX
    ));
    assert!(verified_m5stamp_stack_within_budget(
        usize::MAX / 2,
        usize::MAX
    ));
}
