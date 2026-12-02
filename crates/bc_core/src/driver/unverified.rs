// SPDX-License-Identifier: MIT

//! The public entry points of the driver, which front ends call. Not verified: each calls the
//! verified function of the same name with `_ref`, whose precondition is the invariant of a
//! type whose fields are private to the crate (`AGENTS.md`), and passes arbitrary ghost
//! arguments, for which the theorems hold.

use alloc::vec::Vec;

use super::{
    Fed, InputRun, RunSummary, SerialRepl, Session, SourceUnits, UnitAccumulator, UnitOutcome,
};
use crate::eval::Evaluator;
#[cfg(not(verus_keep_ghost))]
use verus_builtin::Ghost;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

impl Evaluator {
    /// Parses and executes one input unit, reporting any error to `stderr_writer`.
    ///
    /// `source` names the input in syntax diagnostics (a file name, or [`STDIN_SOURCE`]) and
    /// `first_line` is the line number of the unit's first line within that source.
    #[verifier::external_body]
    // coverage: miri(unit_beyond_the_limit_is_rejected_without_being_scanned); why: boundary
    pub fn run_unit(&mut self, unit: &[u8], source: &[u8], first_line: usize) -> UnitOutcome {
        let policy = self.extension_policy;
        let max_depth = self.max_depth;
        let max_eval_depth = self.max_eval_depth;
        self.run_unit_ref(unit, source, first_line, policy, max_depth, max_eval_depth, Ghost(arbitrary()), Ghost(arbitrary()), Ghost(arbitrary())).0
    }

    /// Splits `text` into units and runs each one, continuing after errors until the end of
    /// the text or `quit`. `text` is bytes and need not be UTF-8.
    #[verifier::external_body]
    // coverage: miri(running_the_units_one_at_a_time_is_running_the_source); why: boundary
    pub fn run_source(&mut self, text: &[u8], source: &[u8]) -> RunSummary {
        self.run_source_ref(text, source, Ghost(arbitrary()), Ghost(arbitrary())).0
    }

    /// Runs the next unit of `units`, or returns `None` after the last one. A front end that
    /// calls this until `None`, [`UnitOutcome::Quit`] or [`UnitOutcome::OutputFailed`] runs the text as [`Evaluator::run_source`]
    /// does.
    #[verifier::external_body]
    // coverage: miri(running_the_units_one_at_a_time_is_running_the_source); why: boundary
    pub fn run_next_unit(&mut self, units: &mut SourceUnits, source: &[u8]) -> Option<UnitOutcome> {
        let policy = self.extension_policy;
        let limit = self.max_depth;
        let eval_limit = self.max_eval_depth;
        self.run_next_source_unit_ref(units, source, policy, limit, eval_limit, Ghost(arbitrary()), Ghost(arbitrary())).0
    }
}

impl UnitAccumulator {
    /// Appends one line (with its trailing newline, if any). Returns the completed unit and the
    /// line number of its first line when the accumulated text forms a complete unit.
    #[verifier::external_body]
    // coverage: miri(accumulator_groups_continuations_and_blocks); why: boundary
    pub fn push_line(&mut self, line: &[u8]) -> Option<(Vec<u8>, usize)> {
        self.push_line_ref(line)
    }
}

impl InputRun {
    /// Starts the next input, `text` named `source` in diagnostics (a file name, or
    /// [`STDIN_SOURCE`]). `text` is bytes and need not be UTF-8.
    #[verifier::external_body]
    // coverage: miri(input_run_runs_the_inputs_in_order); why: boundary
    pub fn start_input(&mut self, text: Vec<u8>, source: Vec<u8>) {
        self.start_input_ref(text, source)
    }

    /// Starts the next input, named `source` in diagnostics, whose lines are then given one at a
    /// time with [`InputRun::run_line`] (an interactive standard input). Its end is marked by
    /// calling [`InputRun::run_next_unit`] until `None`.
    #[verifier::external_body]
    // coverage: miri(a_line_input_runs_as_its_text); why: boundary
    pub fn start_line_input(&mut self, source: Vec<u8>) {
        self.start_line_input_ref(source)
    }

    /// Gives the next line of the current line input (with its trailing newline, if any; bytes,
    /// not necessarily UTF-8) and runs the unit it completes on `evaluator`, if any. Returns
    /// `None` when the line completes no unit, after `quit`, or when the current input is not a
    /// line input still taking lines.
    #[verifier::external_body]
    // coverage: miri(a_line_input_runs_as_its_text); why: boundary
    pub fn run_line(&mut self, evaluator: &mut Evaluator, line: &[u8]) -> Option<UnitOutcome> {
        self.run_line_ref(evaluator, line)
    }

    /// Runs the next unit of the current input on `evaluator`, or returns `None` once the input
    /// has ended or `quit` was read. A front end calls this until `None`; for a line input, this
    /// ends the input and runs the lines left over.
    #[verifier::external_body]
    // coverage: miri(input_run_runs_the_inputs_in_order); why: boundary
    pub fn run_next_unit(&mut self, evaluator: &mut Evaluator) -> Option<UnitOutcome> {
        self.run_next_unit_ref(evaluator)
    }
}

impl Session {
    /// Runs `text` as standard input until its end or `quit`, which ends only this input. `text`
    /// is bytes and need not be UTF-8.
    #[verifier::external_body]
    // coverage: miri(a_session_runs_input_after_input); why: boundary
    pub fn run(&mut self, text: &[u8]) -> RunSummary {
        self.run_ref(text)
    }

    /// Runs `code` as [`Session::run`] does, with a newline added unless it ends in one (an
    /// interactive line).
    #[verifier::external_body]
    // coverage: miri(a_session_runs_input_after_input); why: boundary
    pub fn eval_line(&mut self, code: &[u8]) -> RunSummary {
        self.eval_line_ref(code)
    }
}

impl SerialRepl {
    /// Handles the byte `b` typed at the console: edits the line, or ends it and keeps the unit
    /// it completes, if any. Appends the echo to `term`; after [`Fed::Line`], the front end
    /// writes the echo, calls [`SerialRepl::run`], writes the evaluator's output if it holds it
    /// back, and then calls [`SerialRepl::prompt`].
    #[verifier::external_body]
    // coverage: miri(driver::serial::tests::the_serial_repl_edits_and_runs_lines); why: boundary
    pub fn feed(&mut self, b: u8, term: &mut Vec<u8>) -> Fed {
        self.feed_ref(b, term)
    }

    /// Runs the unit that the last line completed ([`Fed::Line`]), if any, and returns its
    /// outcome.
    #[verifier::external_body]
    // coverage: miri(driver::serial::tests::the_serial_repl_edits_and_runs_lines); why: boundary
    pub fn run(&mut self) -> Option<UnitOutcome> {
        self.run_ref()
    }
}

impl SourceUnits {
    /// The units of `text`, which is bytes and need not be UTF-8.
    #[verifier::external_body]
    // coverage: miri(running_the_units_one_at_a_time_is_running_the_source); why: boundary
    pub fn new(text: Vec<u8>) -> Self {
        Self::new_ref(text)
    }
}

} // verus!

impl core::fmt::Debug for UnitAccumulator {
    // coverage: miri(accumulator_debug_shows_its_lines); why: fmt
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("UnitAccumulator")
            .field("buf", &self.buf)
            .field("start_line", &self.start_line)
            .field("next_line", &self.next_line)
            .finish()
    }
}
