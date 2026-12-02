// SPDX-License-Identifier: MIT

//! The serial REPL of the embedded targets (Zephyr and the M5Stamp C3): the line being typed,
//! the lines of an unfinished unit, and the evaluator that runs each unit. The front ends only
//! read the console and write what this returns.

use alloc::vec::Vec;

use super::trusted::append_bytes;
use super::{UnitAccumulator, UnitOutcome};
#[cfg(verus_keep_ghost)]
use super::{acc_step_cap, r_outcome, r_top, unit_of};
use crate::eval::Evaluator;
use crate::parser::ExtensionPolicy;
use crate::verified_kernels::{
    REPL_ACTION_APPEND_CHAR, REPL_ACTION_BACKSPACE, REPL_ACTION_CTRL_C, REPL_ACTION_EVAL_LINE,
    verified_zephyr_repl_action,
};
#[cfg(verus_keep_ghost)]
use bc_spec::lexer::{Unit, unit_pending};
#[cfg(verus_keep_ghost)]
use bc_spec::serial::{
    Editor, Key, Serial, SerialCfg, cancel_echo, crlf, echo, ed_feed, ed_key, ed_unit, erase_echo,
    line_push, main_prompt, more_prompt, prompt, serial_feed, serial_source,
};
#[cfg(verus_keep_ghost)]
use bc_spec::top::{Options, RunState, initial, run_unit as spec_run_unit};
#[cfg(not(verus_keep_ghost))]
use verus_builtin::Ghost;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
type SpecRun = RunState;
#[cfg(not(verus_keep_ghost))]
type SpecRun = ();
#[cfg(verus_keep_ghost)]
type SpecSerial = Serial;
#[cfg(not(verus_keep_ghost))]
type SpecSerial = ();
#[cfg(verus_keep_ghost)]
type SpecPre = (Editor, u8);
#[cfg(not(verus_keep_ghost))]
type SpecPre = ();

verus! {

/// The longest line the serial REPL accepts: further characters are ignored (not echoed), so
/// that typing cannot exhaust the heap.
pub const SERIAL_MAX_LINE: usize = 1024;

/// What a byte typed at the serial REPL did.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fed {
    /// The line was edited, or nothing happened.
    Edited,
    /// The line ended. The front end writes the echo, then calls [`SerialRepl::run`], which
    /// runs the unit the line completed, if any, and then [`SerialRepl::prompt`].
    Line,
}

/// The serial REPL of the embedded targets: Zephyr's (`quit` ends it) and the M5Stamp C3's
/// (`quit` ends only its unit). It owns the evaluator.
///
/// A byte is handled in two steps, so that the echo of a line reaches the terminal before the
/// output of its unit: `feed` edits the line and keeps the unit a line completes, and `run`
/// runs it. Its theorem is the `ensures` of `feed`, `run` and `prompt`, against the
/// specification's `bc_spec::serial`, for a front end that calls `run` after each
/// [`Fed::Line`] (a `feed` before it runs the kept unit itself, and the theorem stops applying).
/// Whatever the evaluator, the bytes written to the terminal, the line being typed, the units
/// given to the evaluator (their text and first line) and the end of the REPL are those of the
/// specification (`echo`, `ed_feed`, `ed_unit`, `prompt`), given whether each unit read `quit`.
/// If the evaluator it was made from was the specification's initial state (`hyp_view`), its
/// state, output and diagnostics are those of the specification's `serial_feed` after each
/// byte, until a unit leaves the specification's model (or a `-l` function gives up at its
/// largest working precision).
pub struct SerialRepl {
    evaluator: Evaluator,
    acc: UnitAccumulator,
    line: Vec<u8>,
    /// The unit that the last line completed, not yet run, and its first line.
    staged: Option<(Vec<u8>, usize)>,
    quit_ends: bool,
    ended: bool,
    policy: ExtensionPolicy,
    limit: usize,
    #[allow(dead_code, reason = "read only by the specification (`opts_view`)")]
    eval_limit: usize,
    /// The theorem of the evaluation applies.
    hyp: Ghost<bool>,
    /// The specification's run of the units so far.
    rs: Ghost<SpecRun>,
    /// While a unit is kept: the editor before the byte that completed it, and that byte.
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    pre: Ghost<SpecPre>,
    /// While a unit is kept: the specification's REPL after that byte.
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    goal: Ghost<SpecSerial>,
    /// The math library is loaded (the evaluator's, when the REPL was made).
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    math: Ghost<bool>,
    /// A unit left the model because a `-l` function gave up at its largest working precision,
    /// while the theorem applied; it no longer does.
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    escaped: Ghost<bool>,
}

impl SerialRepl {
    /// The structure that every method keeps.
    pub closed spec fn inv(self) -> bool {
        &&& self.evaluator.inv()
        &&& self.hyp@ ==> !self.escaped@
        &&& self.acc.inv()
        &&& self.line@.len() <= SERIAL_MAX_LINE
        &&& self.acc.buf_view().len() <= 1_000_000_000
        &&& self.ended ==> self.quit_ends
        &&& self.staged is Some ==> {
            let pre = self.pre@;
            &&& !self.ended
            &&& self.ed_view() == ed_feed(self.cfg_view(), pre.0, pre.1, false)
            &&& ed_unit(self.cfg_view(), pre.0, pre.1) == self.staged_view()
            &&& self.hyp@ ==> self.goal@ == serial_feed(self.opts_view(), self.cfg_view(), Serial { ed: pre.0, rs: self.rs@, term: seq![] }, pre.1)
        }
        &&& self.hyp@ ==> {
            &&& r_top(self.evaluator, self.rs@.st)
            &&& self.limit < usize::MAX - 2
            &&& !self.rs@.not_modeled
            &&& !self.rs@.write_failed
            &&& !self.ended ==> !self.rs@.quit
        }
    }

    /// The settings of the REPL in the specification.
    pub closed spec fn cfg_view(self) -> SerialCfg {
        SerialCfg { quit_ends: self.quit_ends, max_line: SERIAL_MAX_LINE as u64, line_cap: usize::MAX as u64 }
    }

    /// The specification's options: the evaluator's extension policy and nesting limits.
    pub closed spec fn opts_view(self) -> Options {
        Options {
            mathlib: self.math@,
            reject_extensions: self.policy == ExtensionPolicy::Reject,
            warn_extensions: self.policy == ExtensionPolicy::Warn,
            max_depth: self.limit as u64,
            max_eval_depth: self.eval_limit as u64,
        }
    }

    /// The editor: the line being typed and the unfinished unit.
    pub closed spec fn ed_view(self) -> Editor {
        Editor {
            line: self.line@,
            buf: self.acc.buf_view(),
            start: self.acc.start_view(),
            next: self.acc.next_view(),
            ended: self.ended,
        }
    }

    /// The unit kept for `run`, if any.
    pub closed spec fn staged_view(self) -> Option<Unit> {
        match self.staged {
            Some(u) => Some(unit_of(u)),
            None => None,
        }
    }

    /// While a unit is kept: the editor before the byte that completed it, and that byte.
    pub closed spec fn pre_view(self) -> (Editor, u8) {
        self.pre@
    }

    /// While a unit is kept: the specification's REPL after the byte that completed it.
    pub closed spec fn goal_view(self) -> Serial {
        self.goal@
    }

    /// Whether the theorem of the evaluation applies.
    pub closed spec fn hyp_view(self) -> bool {
        self.hyp@
    }

    /// Whether the theorem stopped applying because a `-l` function gave up at its largest
    /// working precision (`gave_up`).
    pub closed spec fn escaped_view(self) -> bool {
        self.escaped@
    }

    /// The specification's run of the units so far.
    pub closed spec fn state_view(self) -> RunState {
        self.rs@
    }

    /// What the evaluator has written to standard output.
    pub closed spec fn out_view(self) -> Seq<u8> {
        self.evaluator.out_view()
    }

    /// What the evaluator has written to the diagnostic stream.
    pub closed spec fn err_view(self) -> Seq<u8> {
        self.evaluator.err_view()
    }

    /// The specification's REPL after `b` (its terminal is what that byte writes).
    pub open spec fn goal(self, b: u8) -> Serial {
        serial_feed(self.opts_view(), self.cfg_view(), Serial { ed: self.ed_view(), rs: self.state_view(), term: seq![] }, b)
    }

    /// Under the theorem, the output and the diagnostics are the specification's.
    proof fn lemma_hyp_views(self)
        requires
            self.inv(),
            self.hyp@,
        ensures
            self.out_view() == self.rs@.st.out.s,
            self.err_view() == self.rs@.st.err.s,
    {
        self.evaluator.lemma_views();
    }

    /// A REPL with the evaluator `e` and its settings; `quit_ends` says whether `quit` ends the
    /// REPL or only its unit. The theorem of the evaluation applies if `e` is the
    /// specification's initial state.
    pub fn new(e: Evaluator, quit_ends: bool) -> (r: Self)
        ensures
            e.inv() ==> r.inv(),
            r.hyp_view() == e.is_initial_state(),
            r.cfg_view().quit_ends == quit_ends,
            r.opts_view() == (Options {
                mathlib: e.math_view(),
                reject_extensions: e.settings_view().0 == ExtensionPolicy::Reject,
                warn_extensions: e.settings_view().0 == ExtensionPolicy::Warn,
                max_depth: e.settings_view().1 as u64,
                max_eval_depth: e.settings_view().2 as u64,
            }),
            r.ed_view() == bc_spec::serial::editor_start(),
            r.staged_view() is None,
            r.hyp_view() ==> r.state_view() == bc_spec::serial::serial_start(initial(e.settings_view().2 as u64, e.left_view(), e.math_view())).rs,
            r.hyp_view() ==> r.out_view() == r.state_view().st.out.s && r.err_view() == r.state_view().st.err.s,
    {
        proof { e.lemma_views(); }
        let ghost hyp = e.is_initial_state();
        let ghost rs = bc_spec::serial::serial_start(initial(e.max_eval_depth as u64, e.left_view(), e.math_enabled)).rs;
        let ghost pre = arbitrary();
        let ghost goal = arbitrary();
        let policy = e.extension_policy;
        let limit = e.max_depth;
        let eval_limit = e.max_eval_depth;
        let ghost math = e.math_enabled;
        let ghost no_escape = false;
        let r = SerialRepl {
            evaluator: e,
            acc: UnitAccumulator::new(),
            line: Vec::new(),
            staged: None,
            quit_ends,
            ended: false,
            policy,
            limit,
            eval_limit,
            hyp: Ghost(hyp),
            rs: Ghost(rs),
            pre: Ghost(pre),
            goal: Ghost(goal),
            math: Ghost(math),
            escaped: Ghost(no_escape),
        };
        proof {
            r.evaluator.lemma_views();
            assert(r.line@ =~= Seq::<u8>::empty());
            assert(r.acc.buf_view() =~= Seq::<u8>::empty());
            assert(r.ed_view() == bc_spec::serial::editor_start());
        }
        r
    }

    /// Whether the REPL has ended (`quit`, when it ends the REPL).
    pub fn is_ended(&self) -> (r: bool)
        ensures
            r == self.ed_view().ended,
    {
        self.ended
    }

    /// Writes the prompt that follows a line ([`Fed::Line`], after [`SerialRepl::run`]) to
    /// `term`: `bc> `, or `... ` while a unit is unfinished, or nothing once the REPL has ended.
    pub fn prompt(&self, term: &mut Vec<u8>)
        ensures
            final(term)@ == old(term)@ + prompt(self.ed_view()),
    {
        if self.ended {
            proof { assert(old(term)@ + Seq::<u8>::empty() =~= old(term)@); }
        } else if self.acc.is_pending() {
            let p = [46u8, 46, 46, 32];
            proof { assert(p@ =~= more_prompt()); }
            append_bytes(term, p.as_slice());
        } else {
            let p = [98u8, 99, 62, 32];
            proof { assert(p@ =~= main_prompt()); }
            append_bytes(term, p.as_slice());
        }
    }

    /// `run`: runs the unit that the last line completed, if any, and returns its outcome.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    pub(crate) fn run_ref(&mut self) -> (r: Option<UnitOutcome>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).cfg_view() == old(self).cfg_view(),
            final(self).opts_view() == old(self).opts_view(),
            final(self).staged_view() is None,
            (r is Some) == (old(self).staged_view() is Some),
            old(self).staged_view() is None ==> {
                &&& final(self).ed_view() == old(self).ed_view()
                &&& final(self).hyp_view() == old(self).hyp_view()
                &&& final(self).state_view() == old(self).state_view()
            },
            old(self).staged_view() is Some ==> {
                let pre = old(self).pre_view();
                &&& final(self).ed_view() == ed_feed(old(self).cfg_view(), pre.0, pre.1, r == Some(UnitOutcome::Quit))
                &&& final(self).hyp_view() == (old(self).hyp_view() && !old(self).goal_view().rs.not_modeled && !final(self).escaped_view())
                &&& final(self).hyp_view() ==> final(self).state_view() == old(self).goal_view().rs
                    && final(self).ed_view() == old(self).goal_view().ed
            },
            final(self).hyp_view() ==> final(self).out_view() == final(self).state_view().st.out.s
                && final(self).err_view() == final(self).state_view().st.err.s,
            old(self).escaped_view() ==> final(self).escaped_view(),
            (final(self).escaped_view() && !old(self).escaped_view()) ==> r == Some(UnitOutcome::Failed),
    {
        let ghost s0 = *self;
        let ghost cfg = self.cfg_view();
        let mut staged = None;
        core::mem::swap(&mut self.staged, &mut staged);
        match staged {
            None => {
                proof { if s0.hyp@ { self.lemma_hyp_views(); } }
                None
            },
            Some(u) => {
                let ghost pre = s0.pre@;
                let ghost ed1 = self.ed_view();
                let source = [40u8, 115, 116, 97, 110, 100, 97, 114, 100, 95, 105, 110, 41];
                proof { assert(source@ =~= serial_source()); }
                let ghost opts = self.opts_view();
                let ghost rs = self.rs@;
                let ghost x = unit_of(u);
                let ghost rs2 = spec_run_unit(opts, rs, serial_source(), x);
                let (o, escaped) = self.evaluator.run_unit_ref(u.0.as_slice(), source.as_slice(), u.1, self.policy, self.limit, self.eval_limit, Ghost(opts), Ghost(rs), Ghost(x));
                let ghost e1 = self.evaluator;
                proof { e1.lemma_views(); }
                if !self.quit_ends {
                    self.evaluator.clear_quit();
                }
                if self.quit_ends && matches!(o, UnitOutcome::Quit) {
                    self.ended = true;
                }
                let ghost rs3 = bc_spec::serial::unit_end(cfg, rs2);
                // A unit in which a `-l` function gave up leaves the model.
                let ghost hyp2 = s0.hyp@ && !rs2.not_modeled && !escaped@;
                let ghost esc2 = s0.escaped@ || (s0.hyp@ && !rs2.not_modeled && escaped@);
                self.hyp = Ghost(hyp2);
                self.escaped = Ghost(esc2);
                self.rs = Ghost(rs3);
                proof {
                    let q = (o == UnitOutcome::Quit);
                    assert(ed_unit(cfg, pre.0, pre.1) == Some(x));
                    assert(!pre.0.ended && ed_key(cfg, pre.0, pre.1) is Eval);
                    assert(self.ed_view() =~= ed_feed(cfg, pre.0, pre.1, q));
                    if s0.hyp@ {
                        assert(s0.goal@.rs.not_modeled == rs2.not_modeled);
                    }
                    if hyp2 {
                        assert(r_outcome(o, e1, rs, rs2));
                        assert(q == (rs2.quit && !rs2.write_failed));
                        assert(e1.quit_flag == false);
                        assert(self.evaluator == e1);
                        assert(self.ed_view() =~= s0.goal@.ed);
                        assert(rs3 == s0.goal@.rs);
                        self.lemma_hyp_views();
                    }
                }
                Some(o)
            },
        }
    }

    /// `feed`: handles the byte `b` typed at the console, and appends its echo to `term`. A
    /// unit the line completes is kept for `run`.
    pub(crate) fn feed_ref(&mut self, b: u8, term: &mut Vec<u8>) -> (r: Fed)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).cfg_view() == old(self).cfg_view(),
            final(self).opts_view() == old(self).opts_view(),
            old(self).staged_view() is Some ==> !final(self).hyp_view(),
            old(self).staged_view() is None ==> {
                let cfg = old(self).cfg_view();
                let ed = old(self).ed_view();
                &&& final(term)@ == old(term)@ + echo(cfg, ed, b)
                &&& (r == Fed::Line) == (!ed.ended && ed_key(cfg, ed, b) is Eval)
                &&& final(self).ed_view() == ed_feed(cfg, ed, b, false)
                &&& final(self).staged_view() == ed_unit(cfg, ed, b)
                &&& final(self).staged_view() is Some ==> final(self).pre_view() == (ed, b)
                &&& final(self).hyp_view() == old(self).hyp_view()
                &&& final(self).hyp_view() ==> {
                    &&& final(self).state_view() == old(self).state_view()
                    &&& final(self).staged_view() is Some ==> final(self).goal_view() == old(self).goal(b)
                    &&& final(self).staged_view() is None ==> final(self).state_view() == old(self).goal(b).rs
                        && final(self).ed_view() == old(self).goal(b).ed
                }
            },
            final(self).hyp_view() ==> final(self).out_view() == final(self).state_view().st.out.s
                && final(self).err_view() == final(self).state_view().st.err.s,
    {
        if self.staged.is_some() {
            // The front end did not call `run`: run the kept unit now, outside the theorem.
            let _ = self.run_ref();
            let ghost no = false;
            self.hyp = Ghost(no);
        }
        let ghost s0 = *self;
        let ghost cfg = self.cfg_view();
        let ghost ed0 = self.ed_view();
        proof { reveal_with_fuel(echo, 1); }
        if self.ended {
            proof {
                assert(old(term)@ + Seq::<u8>::empty() =~= old(term)@);
                if s0.hyp@ {
                    assert(ed_unit(cfg, ed0, b) is None);
                    assert(s0.goal(b).rs == s0.rs@);
                    assert(s0.goal(b).ed == ed0);
                    self.lemma_hyp_views();
                }
            }
            return Fed::Edited;
        }
        let action = verified_zephyr_repl_action(b, self.line.len(), SERIAL_MAX_LINE);
        if action == REPL_ACTION_EVAL_LINE {
            let nl = [13u8, 10];
            proof { assert(nl@ =~= crlf()); }
            append_bytes(term, nl.as_slice());
            self.line.push(10u8);
            let ghost full = self.line@;
            proof { assert(full =~= ed0.line.push(10u8)); }
            let r = self.acc.push_line_ref(self.line.as_slice());
            let ghost p = line_push(cfg, ed0, full);
            proof {
                assert(acc_step_cap(s0.acc, self.acc, full, r, usize::MAX as u64));
                assert(ed0.buf + full =~= s0.acc.buf_view().add(full));
            }
            self.line = Vec::new();
            proof {
                assert(self.line@ =~= Seq::<u8>::empty());
                assert(self.acc.buf_view() =~= p.0.buf);
                assert(self.ed_view() =~= ed_feed(cfg, ed0, b, false));
            }
            match r {
                None => {
                    proof {
                        if s0.hyp@ {
                            assert(ed_unit(cfg, ed0, b) is None);
                            assert(self.ed_view() =~= s0.goal(b).ed);
                            assert(s0.goal(b).rs == s0.rs@);
                            self.lemma_hyp_views();
                        }
                    }
                },
                Some(u) => {
                    proof { assert(unit_of(u) == p.1->Some_0); }
                    self.staged = Some(u);
                    let ghost pre = (ed0, b);
                    let ghost goal = s0.goal(b);
                    self.pre = Ghost(pre);
                    self.goal = Ghost(goal);
                    proof {
                        assert(self.staged_view() == ed_unit(cfg, ed0, b));
                        if s0.hyp@ { self.lemma_hyp_views(); }
                    }
                },
            }
            Fed::Line
        } else if action == REPL_ACTION_BACKSPACE {
            let bs = [8u8, 32, 8];
            proof { assert(bs@ =~= erase_echo()); }
            append_bytes(term, bs.as_slice());
            self.line.pop();
            proof {
                assert(self.line@ =~= ed0.line.drop_last());
                assert(self.ed_view() =~= ed_feed(cfg, ed0, b, false));
                if s0.hyp@ {
                    assert(self.ed_view() =~= s0.goal(b).ed);
                    assert(s0.goal(b).rs == s0.rs@);
                    self.lemma_hyp_views();
                }
            }
            Fed::Edited
        } else if action == REPL_ACTION_CTRL_C {
            let c = [94u8, 67, 13, 10, 98, 99, 62, 32];
            proof { assert(c@ =~= cancel_echo()); }
            append_bytes(term, c.as_slice());
            self.line = Vec::new();
            self.acc.clear();
            proof {
                assert(self.line@ =~= Seq::<u8>::empty());
                assert(self.acc.buf_view() =~= Seq::<u8>::empty());
                assert(self.ed_view() =~= ed_feed(cfg, ed0, b, false));
                if s0.hyp@ {
                    assert(self.ed_view() =~= s0.goal(b).ed);
                    assert(s0.goal(b).rs == s0.rs@);
                    self.lemma_hyp_views();
                }
            }
            Fed::Edited
        } else if action == REPL_ACTION_APPEND_CHAR {
            term.push(b);
            self.line.push(b);
            proof {
                assert(old(term)@ + seq![b] =~= old(term)@.push(b));
                assert(self.ed_view() =~= ed_feed(cfg, ed0, b, false));
                if s0.hyp@ {
                    assert(self.ed_view() =~= s0.goal(b).ed);
                    assert(s0.goal(b).rs == s0.rs@);
                    self.lemma_hyp_views();
                }
            }
            Fed::Edited
        } else {
            proof {
                assert(old(term)@ + Seq::<u8>::empty() =~= old(term)@);
                if s0.hyp@ {
                    assert(self.ed_view() =~= s0.goal(b).ed);
                    assert(s0.goal(b).rs == s0.rs@);
                    self.lemma_hyp_views();
                }
            }
            Fed::Edited
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::driver::STDIN_SOURCE;
    use alloc::boxed::Box;
    use alloc::rc::Rc;
    use alloc::string::String;
    use core::cell::RefCell;
    use core::fmt;

    #[derive(Clone, Default)]
    struct Shared(Rc<RefCell<String>>);

    // SAFETY: test-only writer used from a single thread.
    unsafe impl Send for Shared {}

    impl fmt::Write for Shared {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            self.0.borrow_mut().push_str(s);
            Ok(())
        }
    }

    impl crate::eval::BcWriter for Shared {}

    /// Types `input` into a REPL, calling `prompt` after every line as the front ends do, and
    /// returns the terminal, the output and the diagnostics, and whether the REPL ended.
    fn session(input: &[u8], math: bool, quit_ends: bool) -> (String, String, String, bool) {
        let out = Shared::default();
        let err = Shared::default();
        let mut ev = Evaluator::new(math, Box::new(out.clone()), Box::new(err.clone()));
        ev.configure(64, 64, ExtensionPolicy::Allow);
        let mut repl = SerialRepl::new(ev, quit_ends);
        let mut term = Vec::new();
        for &b in input {
            if repl.feed(b, &mut term) == Fed::Line {
                repl.run();
                repl.prompt(&mut term);
            }
        }
        let term = String::from_utf8(term).unwrap();
        let out = out.0.borrow().clone();
        let err = err.0.borrow().clone();
        (term, out, err, repl.is_ended())
    }

    #[test]
    fn the_serial_repl_edits_and_runs_lines() {
        let (term, out, err, ended) = session(
            b"2^10\rdefine f(x) {\n  return (x * 2)\n}\nf(21)\n1+\x7f2\n\x08x\x01\n",
            false,
            true,
        );
        assert_eq!(out, "1024\n42\n12\n0\n");
        assert_eq!(err, "");
        assert!(!ended);
        let ev = Evaluator::new(
            false,
            Box::new(Shared::default()),
            Box::new(Shared::default()),
        );
        let mut repl = SerialRepl::new(ev, true);
        let mut echo = Vec::new();
        assert_eq!(repl.feed(b'7', &mut echo), Fed::Edited);
        assert_eq!(repl.run(), None);
        assert_eq!(repl.feed(b'\n', &mut echo), Fed::Line);
        assert_eq!(repl.run(), Some(UnitOutcome::Completed));
        assert_eq!(repl.run(), None);
        // An empty line is a unit too; a `feed` before `run` runs the kept unit first.
        assert_eq!(repl.feed(b'\n', &mut echo), Fed::Line);
        assert_eq!(repl.feed(b'{', &mut echo), Fed::Edited);
        assert_eq!(repl.feed(b'\n', &mut echo), Fed::Line);
        assert_eq!(repl.run(), None);
        assert_eq!(echo, b"7\r\n\r\n{\r\n");
        assert_eq!(
            term,
            "2^10\r\nbc> define f(x) {\r\n...   return (x * 2)\r\n... }\r\nbc> f(21)\r\nbc> \
             1+\x08 \x082\r\nbc> x\r\nbc> "
        );
    }

    #[test]
    fn ctrl_c_discards_the_line_and_the_unfinished_unit_but_not_their_line_numbers() {
        // At the main prompt only the line is discarded; in a block, the block too. The
        // discarded lines count, so the error is on line 5.
        let (term, out, err, _) = session(b"x = 5\n7\x03{\nx = 6\n\x03x\n1/0\n", false, true);
        assert_eq!(out, "5\n");
        assert_eq!(err, "Runtime error (func=(main)): Divide by zero\n");
        assert_eq!(
            term,
            "x = 5\r\nbc> 7^C\r\nbc> {\r\n... x = 6\r\n... ^C\r\nbc> x\r\nbc> 1/0\r\nbc> "
        );
        let (_, _, err, _) = session(b"{\n\x03@\n", false, true);
        assert_eq!(err, "(standard_in) 2: illegal character: @\n");
    }

    #[test]
    fn quit_ends_the_repl_or_only_its_unit() {
        let (term, out, _, ended) = session(b"1\nquit\n2\n", false, true);
        assert!(ended);
        assert_eq!(out, "1\n");
        assert_eq!(term, "1\r\nbc> quit\r\n");
        let (term, out, _, ended) = session(b"1\nquit\n2\n", false, false);
        assert!(!ended);
        assert_eq!(out, "1\n2\n");
        assert_eq!(term, "1\r\nbc> quit\r\nbc> 2\r\nbc> ");
    }

    #[test]
    fn a_line_stops_at_the_longest_and_ignores_control_characters() {
        let mut input = alloc::vec![b'1'; SERIAL_MAX_LINE + 5];
        input.extend_from_slice(b"\x02\x1b\xff\n");
        let (term, out, _, _) = session(&input, true, true);
        let ones = "1".repeat(SERIAL_MAX_LINE);
        assert_eq!(term, alloc::format!("{ones}\r\nbc> "));
        assert_eq!(out.replace("\\\n", ""), alloc::format!("{ones}\n"));
        // Erasing an empty line does nothing.
        let (term, _, _, _) = session(b"\x08\x7f\n", true, true);
        assert_eq!(term, "\r\nbc> ");
        // The math library is loaded: `scale` starts at 20.
        let (_, out, _, _) = session(b"scale\n", true, true);
        assert_eq!(out, "20\n");
    }

    #[test]
    fn the_serial_repl_names_its_input_standard_input() {
        let (_, _, err, _) = session(b"\n\n@\n", false, true);
        let name = core::str::from_utf8(STDIN_SOURCE).unwrap();
        assert_eq!(err, alloc::format!("{name} 3: illegal character: @\n"));
    }
}
