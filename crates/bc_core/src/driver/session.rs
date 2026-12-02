// SPDX-License-Identifier: MIT

//! A session: one evaluator that runs input after input (the C API's and Wasm's sessions, and
//! their one-shot evaluations), with the settings changed in between. Each method keeps the
//! evaluator corresponding to a state of the specification.

use alloc::vec::Vec;

use super::RunSummary;
use super::trusted::append_bytes;
#[cfg(verus_keep_ghost)]
use super::{initial_at, r_settings, r_step_pre, r_text, r_text_pre, r_top};
use crate::eval::Evaluator;
#[cfg(verus_keep_ghost)]
use crate::eval::{SpecState, lemma_inv_frame, lemma_inv_scale};
use crate::parser::ExtensionPolicy;
use crate::verified_kernels::{BC_SCALE_MAX, verified_clamp_register};
#[cfg(verus_keep_ghost)]
use bc_spec::eval::EState;
#[cfg(verus_keep_ghost)]
use bc_spec::lexer::split_units;
#[cfg(verus_keep_ghost)]
use bc_spec::top::{Options, RunState, initial, run_units};
#[cfg(not(verus_keep_ghost))]
use verus_builtin::Ghost;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
type SpecState = ();

verus! {

/// The name of standard input in diagnostics, `(standard_in)`.
pub open spec fn stdin_name() -> Seq<u8> {
    seq![40u8, 115, 116, 97, 110, 100, 97, 114, 100, 95, 105, 110, 41]
}

/// The state before an input of a session: the evaluator `st`, no failure yet, no `quit`.
pub open spec fn session_start(st: EState) -> RunState {
    RunState { st: st, errors: 0u64, quit: false, write_failed: false, not_modeled: false }
}

/// `text`, ending in a newline: a newline is added unless it ends in one.
pub open spec fn with_newline(text: Seq<u8>) -> Seq<u8> {
    if text.len() > 0 && text.last() == 10u8 { text } else { text.push(10u8) }
}

/// `code` with a newline added unless it ends in one, as a session's input.
fn with_final_newline(code: &[u8]) -> (r: Vec<u8>)
    requires
        code@.len() < usize::MAX,
    ensures
        r@ == with_newline(code@),
{
    let mut r = Vec::new();
    append_bytes(&mut r, code);
    proof { assert(r@ =~= code@); }
    let n = r.len();
    if n == 0 || r[n - 1] != 10u8 {
        r.push(10u8);
    }
    r
}

/// One evaluator running input after input: the C API's and Wasm's sessions, and their one-shot
/// evaluations. Every input is run as standard input (`(standard_in)`, line numbers from 1),
/// until its end, `quit` or a failed write; `quit` ends only that input. After a failed write
/// the device stays failed: every later input ends at its first print, as a failed unit.
///
/// Its theorem is the `ensures` of each method. If the evaluator it was made from was the
/// specification's initial state up to its `scale` (`hyp_view`, `Evaluator::is_fresh_state`,
/// which `Evaluator::new` gives), the session stays in a state of
/// the specification (`state_view`): `run` and `eval_line` move it as the specification's
/// `run_units` does from that state, the setters change the register or limit they set, and the
/// output and the diagnostics written so far are the state's. So after any sequence of calls the
/// output, the diagnostics and the failures of each input are those of the specification on the
/// inputs and settings given, unless an input leaves its model (`not_modeled`: the fuel of the
/// specification ran out, or a `-l` function gave up at its largest working precision), after
/// which the theorem no longer applies.
pub struct Session {
    evaluator: Evaluator,
    policy: ExtensionPolicy,
    limit: usize,
    eval_limit: usize,
    /// The theorem applies.
    hyp: Ghost<bool>,
    /// The specification's state.
    st: Ghost<SpecState>,
    /// The math library is loaded (the evaluator's, when the session was made).
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    math: Ghost<bool>,
    /// An input left the model because a `-l` function gave up at its largest working
    /// precision, while the theorem applied; it no longer does.
    escaped: Ghost<bool>,
}

impl Session {
    /// The structure that every method keeps.
    pub closed spec fn inv(self) -> bool {
        &&& self.evaluator.inv()
        &&& self.hyp@ ==> !self.escaped@
        &&& self.hyp@ ==> {
            &&& r_top(self.evaluator, self.st@)
            &&& self.limit < usize::MAX - 2
        }
    }

    /// Whether the theorem applies.
    pub closed spec fn hyp_view(self) -> bool {
        self.hyp@
    }

    /// Whether the theorem stopped applying because a `-l` function gave up at its largest
    /// working precision (`gave_up`).
    pub closed spec fn escaped_view(self) -> bool {
        self.escaped@
    }

    /// The specification's state of the session.
    pub closed spec fn state_view(self) -> EState {
        self.st@
    }

    /// The specification's options for the next input: the extension policy and the two
    /// nesting limits as last set. Every unit of the input starts with the evaluation limit of
    /// these options (the specification's `unit_start`).
    pub closed spec fn opts_view(self) -> Options {
        Options {
            mathlib: self.math@,
            reject_extensions: self.policy == ExtensionPolicy::Reject,
            warn_extensions: self.policy == ExtensionPolicy::Warn,
            max_depth: self.limit as u64,
            max_eval_depth: self.eval_limit as u64,
        }
    }

    /// What has been written to standard output.
    pub closed spec fn out_view(self) -> Seq<u8> {
        self.evaluator.out_view()
    }

    /// What has been written to the diagnostic stream.
    pub closed spec fn err_view(self) -> Seq<u8> {
        self.evaluator.err_view()
    }

    /// The run of `text` from the session's state, in the specification.
    pub open spec fn goal(self, text: Seq<u8>) -> RunState {
        run_units(self.opts_view(), session_start(self.state_view()), stdin_name(), split_units(text))
    }

    /// A session of the evaluator `e`, with its settings. The theorem applies if `e` is the
    /// specification's initial state.
    pub fn new(e: Evaluator) -> (r: Self)
        ensures
            e.inv() ==> r.inv(),
            r.hyp_view() == e.is_fresh_state(),
            r.opts_view() == (Options {
                mathlib: e.math_view(),
                reject_extensions: e.settings_view().0 == ExtensionPolicy::Reject,
                warn_extensions: e.settings_view().0 == ExtensionPolicy::Warn,
                max_depth: e.settings_view().1 as u64,
                max_eval_depth: e.settings_view().2 as u64,
            }),
            r.hyp_view() ==> r.state_view() == initial_at(e.settings_view().2 as u64, e.left_view(), e.math_view(), e.scale_view() as u32),
            r.hyp_view() ==> r.out_view() == r.state_view().out.s && r.err_view() == r.state_view().err.s,
    {
        proof { e.lemma_views(); }
        let ghost hyp = e.is_fresh_state();
        let ghost st = initial_at(e.max_eval_depth as u64, e.left_view(), e.math_enabled, e.scale as u32);
        let policy = e.extension_policy;
        let limit = e.max_depth;
        let eval_limit = e.max_eval_depth;
        let ghost math = e.math_enabled;
        let ghost no_escape = false;
        let r = Session { evaluator: e, policy, limit, eval_limit, hyp: Ghost(hyp), st: Ghost(st), math: Ghost(math), escaped: Ghost(no_escape) };
        proof { r.evaluator.lemma_views(); }
        r
    }

    /// `run`: runs `text` (bytes, which need not be UTF-8) until its end or `quit`.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    pub(crate) fn run_ref(&mut self, text: &[u8]) -> (r: RunSummary)
        requires
            old(self).inv(),
            text@.len() < usize::MAX - 2,
        ensures
            final(self).inv(),
            final(self).opts_view() == old(self).opts_view(),
            final(self).hyp_view() == (old(self).hyp_view() && !old(self).goal(text@).not_modeled && !final(self).escaped_view()),
            old(self).escaped_view() ==> final(self).escaped_view(),
            (final(self).escaped_view() && !old(self).escaped_view()) ==> r.errors > 0,
            final(self).hyp_view() ==> {
                let g = old(self).goal(text@);
                &&& final(self).state_view() == g.st
                &&& final(self).out_view() == g.st.out.s
                &&& final(self).err_view() == g.st.err.s
                &&& r.stopped() == g.quit
                &&& r.write_failed == g.write_failed
                &&& (r.errors > 0) == (g.errors > 0)
            },
    {
        let source = [40u8, 115, 116, 97, 110, 100, 97, 114, 100, 95, 105, 110, 41];
        proof { assert(source@ =~= stdin_name()); }
        let ghost opts = self.opts_view();
        let ghost rs = session_start(self.st@);
        let ghost goal = self.goal(text@);
        let ghost e0 = self.evaluator;
        proof {
            if self.hyp@ {
                assert(r_settings(self.policy, self.limit, self.eval_limit, opts));
                assert(r_step_pre(e0, self.policy, self.limit, self.eval_limit, opts, rs));
                assert(r_text_pre(e0, self.policy, self.limit, self.eval_limit, opts, rs));
            }
        }
        let (r, escaped) = self.evaluator.run_text_ref(text, source.as_slice(), self.policy, self.limit, self.eval_limit, Ghost(opts), Ghost(rs));
        proof {
            if !escaped@ {
                assert(r_text(r, e0, self.evaluator, self.policy, self.limit, self.eval_limit, opts, rs, source@, text@));
            }
        }
        // An input in which a `-l` function gave up leaves the model.
        let ghost esc2 = self.escaped@ || (self.hyp@ && !goal.not_modeled && escaped@);
        let ghost hyp = self.hyp@ && !goal.not_modeled && !escaped@;
        self.escaped = Ghost(esc2);
        self.hyp = Ghost(hyp);
        self.st = Ghost(goal.st);
        proof {
            self.evaluator.lemma_views();
        }
        r
    }

    /// `eval_line`: runs `code` with a newline added unless it ends in one.
    pub(crate) fn eval_line_ref(&mut self, code: &[u8]) -> (r: RunSummary)
        requires
            old(self).inv(),
            code@.len() < usize::MAX - 3,
        ensures
            final(self).inv(),
            final(self).opts_view() == old(self).opts_view(),
            final(self).hyp_view() == (old(self).hyp_view() && !old(self).goal(with_newline(code@)).not_modeled && !final(self).escaped_view()),
            old(self).escaped_view() ==> final(self).escaped_view(),
            (final(self).escaped_view() && !old(self).escaped_view()) ==> r.errors > 0,
            final(self).hyp_view() ==> {
                let g = old(self).goal(with_newline(code@));
                &&& final(self).state_view() == g.st
                &&& final(self).out_view() == g.st.out.s
                &&& final(self).err_view() == g.st.err.s
                &&& r.stopped() == g.quit
                &&& r.write_failed == g.write_failed
                &&& (r.errors > 0) == (g.errors > 0)
            },
    {
        let text = with_final_newline(code);
        proof { assert(text@.len() <= code@.len() + 1); }
        self.run_ref(text.as_slice())
    }

    /// Sets the `scale` register, clamped to `BC_SCALE_MAX` (a front end's default scale).
    pub fn set_scale(&mut self, scale: usize)
        ensures
            old(self).inv() ==> final(self).inv(),
            final(self).opts_view() == old(self).opts_view(),
            final(self).hyp_view() == old(self).hyp_view(),
            final(self).state_view() == (EState {
                scale: (if scale <= BC_SCALE_MAX { scale } else { BC_SCALE_MAX }) as u32,
                ..old(self).state_view()
            }),
            final(self).out_view() == old(self).out_view(),
            final(self).err_view() == old(self).err_view(),
    {
        let ghost e0 = self.evaluator;
        proof { e0.lemma_views(); }
        let s = verified_clamp_register(scale, false, 0, BC_SCALE_MAX).0;
        self.evaluator.scale = s;
        proof {
            if e0.inv() {
                lemma_inv_scale(e0, s);
            }
            assert(self.evaluator == Evaluator { scale: s, ..e0 });
        }
        let ghost st = EState { scale: s as u32, ..self.st@ };
        self.st = Ghost(st);
        proof { self.evaluator.lemma_views(); }
    }

    /// Sets how non-POSIX syntax is treated, from the next input on.
    pub fn set_extension_policy(&mut self, policy: ExtensionPolicy)
        ensures
            old(self).inv() ==> final(self).inv(),
            final(self).opts_view() == (Options {
                reject_extensions: policy == ExtensionPolicy::Reject,
                warn_extensions: policy == ExtensionPolicy::Warn,
                ..old(self).opts_view()
            }),
            final(self).hyp_view() == old(self).hyp_view(),
            final(self).state_view() == old(self).state_view(),
            final(self).out_view() == old(self).out_view(),
            final(self).err_view() == old(self).err_view(),
    {
        let ghost e0 = self.evaluator;
        proof { e0.lemma_views(); }
        self.policy = policy;
        self.evaluator.extension_policy = policy;
        proof {
            self.evaluator.lemma_views();
            if e0.inv() {
                lemma_inv_frame(e0, self.evaluator);
            }
        }
    }

    /// Sets the nesting limits, from the next input on: `max_depth` for the syntax,
    /// `max_eval_depth` for evaluation. The theorem stops applying if `max_depth` is not below
    /// `usize::MAX - 2`. The state's `max_depth` is set too, but every unit replaces it with the
    /// limit of `opts_view` when it starts, so only the options matter.
    pub fn set_limits(&mut self, max_depth: usize, max_eval_depth: usize)
        ensures
            old(self).inv() ==> final(self).inv(),
            final(self).opts_view() == (Options {
                max_depth: max_depth as u64,
                max_eval_depth: max_eval_depth as u64,
                ..old(self).opts_view()
            }),
            final(self).hyp_view() == (old(self).hyp_view() && max_depth < usize::MAX - 2),
            final(self).state_view() == (EState { max_depth: max_eval_depth as u64, ..old(self).state_view() }),
            final(self).out_view() == old(self).out_view(),
            final(self).err_view() == old(self).err_view(),
    {
        let ghost e0 = self.evaluator;
        proof { e0.lemma_views(); }
        self.limit = max_depth;
        self.eval_limit = max_eval_depth;
        self.evaluator.max_depth = max_depth;
        self.evaluator.max_eval_depth = max_eval_depth;
        let ghost hyp = self.hyp@ && max_depth < usize::MAX - 2;
        self.hyp = Ghost(hyp);
        let ghost st = EState { max_depth: max_eval_depth as u64, ..self.st@ };
        self.st = Ghost(st);
        proof {
            self.evaluator.lemma_views();
            if e0.inv() {
                lemma_inv_frame(e0, self.evaluator);
            }
        }
    }

    /// The `scale` register.
    pub fn scale(&self) -> (r: usize)
        ensures
            self.inv() && self.hyp_view() ==> r == self.state_view().scale,
    {
        self.evaluator.scale
    }

    /// The nesting limits: the syntax's, then evaluation's.
    pub fn limits(&self) -> (r: (usize, usize))
        ensures
            r.0 as u64 == self.opts_view().max_depth,
            r.1 as u64 == self.opts_view().max_eval_depth,
    {
        (self.limit, self.eval_limit)
    }
}

} // verus!
