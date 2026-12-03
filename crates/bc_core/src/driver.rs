// SPDX-License-Identifier: MIT

//! Input-unit driver shared by every front end (CLI, C API, Zephyr, bare metal, Wasm).
//!
//! Implements `docs/COMPATIBILITY.md` §3.1–3.2: input is split into *units* (one line, or one
//! complete multi-line construct). Each unit is parsed and executed on its own; an error is
//! reported and discards only the rest of its unit, and `quit` stops processing.

use alloc::string::String;
use alloc::vec::Vec;

use crate::error::BcError;
#[cfg(verus_keep_ghost)]
use crate::error::RuntimeError;
use crate::eval::Evaluator;
#[cfg(verus_keep_ghost)]
use crate::eval::{
    err_log, gave_up, lemma_inv_frame, out_col, out_log, r_state, r_unit, same_but_err,
};
use crate::format::push_dec;
use crate::parser::{Code, ExtensionPolicy, ascii_string, parse_unit_ref};
#[cfg(verus_keep_ghost)]
use crate::refine::{r_code, r_err, text_view};
use crate::verified_kernels::{
    verified_cli_exit_status, verified_repl_block_scan, verified_unit_within_limit,
};
use trusted::{append_bytes, subslice};

mod serial;
mod session;
mod trusted;
mod unverified;
use alloc::rc::Rc;
#[cfg(verus_keep_ghost)]
use bc_spec::eval::{
    EState, bytes_add, with_call, with_depth, with_err, with_flags, with_max_depth,
};
#[cfg(verus_keep_ghost)]
use bc_spec::fuel::done;
#[cfg(verus_keep_ghost)]
use bc_spec::lexer::{
    BlockScan, Unit, block_scan, split_units, split_units_from, take_line, tokenize, unit_pending,
};
#[cfg(verus_keep_ghost)]
use bc_spec::lexer_lemmas::lemma_block_scan_split;
#[cfg(verus_keep_ghost)]
use bc_spec::parser::{ExtUse, PCfg, PErr, PR, PState, parse_unit, pr_err};
#[cfg(verus_keep_ghost)]
use bc_spec::top::{
    Device, Input, Options, RunState, at_line, ext_diags, initial, run, run_inputs,
    run_parse_result, run_parsed_unit, run_unit as spec_run_unit, run_units, unit_start,
    unit_too_long_msg, write_diag,
};
pub use serial::{Fed, SERIAL_MAX_LINE, SerialRepl};
pub use session::Session;
#[cfg(not(verus_keep_ghost))]
use verus_builtin::Ghost;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// Source name used in syntax diagnostics for standard input, as in GNU bc.
pub const STDIN_SOURCE: &[u8] = b"(standard_in)";

/// Diagnostic for an input unit longer than `BC_UNIT_MAX` (`docs/COMPATIBILITY.md` §2).
pub const UNIT_TOO_LONG: &str = "input unit too long";

verus! {

/// The diagnostic `input unit too long`.
fn unit_too_long_text() -> (r: String)
    ensures
        text_view(r) == unit_too_long_msg(),
{
    let m = [105u8, 110, 112, 117, 116, 32, 117, 110, 105, 116, 32, 116, 111, 111, 32, 108, 111, 110, 103];
    proof { assert(m@ =~= unit_too_long_msg()); }
    ascii_string(m.as_slice())
}

/// Result of processing one input unit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnitOutcome {
    /// The unit was parsed and executed without error.
    Completed,
    /// A syntax or runtime error was reported; the rest of the unit was discarded.
    Failed,
    /// `quit` was read; processing must stop.
    Quit,
    /// A print failed: standard output cannot be written. The unit ended there and counts as
    /// failed; processing must stop.
    OutputFailed,
}

#[cfg(verus_keep_ghost)]
type SpecOptions = Options;
#[cfg(not(verus_keep_ghost))]
type SpecOptions = ();
#[cfg(verus_keep_ghost)]
type SpecRun = RunState;
#[cfg(not(verus_keep_ghost))]
type SpecRun = ();
#[cfg(verus_keep_ghost)]
type SpecUnit = Unit;
#[cfg(not(verus_keep_ghost))]
type SpecUnit = ();
#[cfg(verus_keep_ghost)]
type SpecParse = PR;
#[cfg(not(verus_keep_ghost))]
type SpecParse = ();
#[cfg(verus_keep_ghost)]
type SpecInputs = Seq<Input>;
#[cfg(not(verus_keep_ghost))]
type SpecInputs = ();
#[cfg(verus_keep_ghost)]
type SpecBytes = Seq<u8>;
#[cfg(not(verus_keep_ghost))]
type SpecBytes = ();
#[cfg(verus_keep_ghost)]
type SpecExt = Seq<ExtUse>;
#[cfg(not(verus_keep_ghost))]
type SpecExt = ();

/// The evaluator between units corresponds to the specification's state `st`: once both reset
/// the depth, the invocation `ibase` and the evaluation limit (as `run_unit` does, taking the
/// limit from the options), `r_state` holds.
pub(crate) open spec fn r_top(e: Evaluator, st: EState) -> bool {
    r_state(
        Evaluator { eval_depth: 0, invocation_ibase: None, max_eval_depth: 0, ..e },
        with_max_depth(with_call(with_depth(st, 0), st.calls, false, st.inv_ibase), 0),
    )
}

/// The options of the specification are the evaluator's extension policy and nesting limits.
pub(crate) open spec fn r_opts(e: Evaluator, opts: Options) -> bool {
    r_settings(e.extension_policy, e.max_depth, e.max_eval_depth, opts)
}

/// The options of the specification are this extension policy and these nesting limits. Whether
/// the math library is loaded is the state's (`r_state`); the options' only decides the initial
/// state of `run`, which `start_state` takes from them.
pub(crate) open spec fn r_settings(policy: ExtensionPolicy, max_depth: usize, max_eval_depth: usize, opts: Options) -> bool {
    &&& opts.reject_extensions == (policy == ExtensionPolicy::Reject)
    &&& opts.warn_extensions == (policy == ExtensionPolicy::Warn)
    &&& opts.max_depth == max_depth as u64
    &&& opts.max_eval_depth == max_eval_depth as u64
}

/// The parser configuration of the specification's `run_unit`.
pub(crate) open spec fn unit_cfg(opts: Options) -> PCfg {
    PCfg { record_extensions: opts.reject_extensions || opts.warn_extensions, max_depth: opts.max_depth }
}

/// The extension uses the parser recorded: line within the unit and description.
pub(crate) open spec fn r_ext(ext: Seq<(usize, String)>, sext: Seq<ExtUse>) -> bool {
    ext.len() == sext.len() && forall|i: int| 0 <= i < ext.len() ==> sext[i].line == (#[trigger] ext[i]).0 as u64
        && sext[i].desc == text_view(ext[i].1)
}

/// The statements, or the error, and the extension uses correspond to the specification's
/// result `p` of parsing the unit.
pub(crate) open spec fn r_parsed(parsed: Result<Vec<usize>, BcError>, ext: Seq<(usize, String)>, code: Code, p: PR) -> bool {
    &&& r_ext(ext, p.st.ext)
    &&& match parsed {
        Ok(stmts) => p.ok && r_code(code, p.st.nodes.s) && stmts@ == p.list,
        Err(BcError::Quit) => !p.ok && p.err.quit,
        Err(BcError::Syntax { line, message, .. }) => !p.ok && !p.err.quit && p.err.line == line as u64
            && p.err.msg == text_view(message),
        Err(BcError::Runtime { .. }) | Err(BcError::OutputFailed) => false,
    }
}

/// The outcome of a unit corresponds to the specification's step from `rs` to `rs2`, unless the
/// specification leaves its model there (its evaluation ran out of fuel; its parsing does not,
/// `bc_spec::parser_fuel`).
pub(crate) open spec fn r_outcome(r: UnitOutcome, e: Evaluator, rs: RunState, rs2: RunState) -> bool {
    !rs2.not_modeled ==> r_top(e, rs2.st) && !rs2.not_modeled && match r {
        UnitOutcome::Completed => !rs2.quit && !rs2.write_failed && rs2.errors == rs.errors,
        UnitOutcome::Failed => !rs2.quit && !rs2.write_failed && rs2.errors == bc_spec::top::failed(rs, rs2.st).errors,
        UnitOutcome::Quit => rs2.quit && !rs2.write_failed && rs2.errors == rs.errors,
        UnitOutcome::OutputFailed => rs2.quit && rs2.write_failed && rs2.errors == bc_spec::top::failed(rs, rs2.st).errors,
    }
}

/// `r_top` ignores the depth and the invocation `ibase`.
proof fn lemma_r_top(e: Evaluator, st: EState, d: u64)
    requires
        r_state(e, with_depth(st, d)),
    ensures
        r_top(e, st),
{
}

impl Evaluator {
    /// Flushes the diagnostic stream.
    fn flush_stderr(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            same_but_err(*old(self), *final(self)),
            err_log(&final(self).stderr_writer) == err_log(&old(self).stderr_writer),
    {
        let ghost e0 = *self;
        self.stderr_writer.flush_err();
        proof {
            lemma_inv_frame(e0, *self);
        }
    }

    /// Clears a pending `break` or `return` after an error.
    fn clear_flags(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            *final(self) == (Evaluator { break_flag: false, return_flag: false, ..*old(self) }),
    {
        let ghost e0 = *self;
        self.break_flag = false;
        self.return_flag = false;
        proof {
            lemma_inv_frame(e0, *self);
        }
    }

    /// Writes `<source> <line>: ` for line `line` of a unit that starts at line `first` (the
    /// specification's `at_line`).
    fn write_at_line(&mut self, source: &[u8], first: usize, line: usize)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            same_but_err(*old(self), *final(self)),
            err_log(&final(self).stderr_writer) == err_log(&old(self).stderr_writer).add(at_line(source@, first as u64, line as u64)),
    {
        let ghost log0 = err_log(&self.stderr_writer);
        let ghost e0 = *self;
        self.stderr_writer.write_bytes(source);
        let sp: [u8; 1] = [32];
        self.stderr_writer.write_bytes(&sp);
        let f = first as u64;
        let l = line as u64;
        let n = if l >= 1 && f <= 0xffff_ffff && l <= 0xffff_ffff { f + l - 1 } else { f };
        let mut digits = Vec::new();
        push_dec(&mut digits, n);
        self.stderr_writer.write_bytes(digits.as_slice());
        let sep: [u8; 2] = [58, 32];
        self.stderr_writer.write_bytes(&sep);
        proof {
            assert(sp@ =~= seq![32u8]);
            assert(sep@ =~= seq![58u8, 32]);
            assert(err_log(&self.stderr_writer) =~= log0.add(at_line(source@, first as u64, line as u64)));
            lemma_inv_frame(e0, *self);
        }
    }

    /// Writes the `-w` / `-s` diagnostics of the extension uses `ext` (the specification's
    /// `ext_diags`), with GNU bc's prefixes.
    #[allow(clippy::ptr_arg, reason = "the specification relates the list to the unit")]
    #[allow(clippy::redundant_as_str, reason = "Verus specifies str::as_bytes and String::as_str, not String::as_bytes")]
    fn write_ext_diags(&mut self, ext: &Vec<(usize, String)>, source: &[u8], first: usize, reject: bool, Ghost(sext): Ghost<SpecExt>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            same_but_err(*old(self), *final(self)),
            r_ext(ext@, sext) ==> err_log(&final(self).stderr_writer)
                == err_log(&old(self).stderr_writer).add(ext_diags(sext, source@, first as u64, reject)),
    {
        let ghost log0 = err_log(&self.stderr_writer);
        let ghost hyp = r_ext(ext@, sext);
        let ghost src = source@;
        let error: [u8; 7] = [69, 114, 114, 111, 114, 58, 32];
        let warning: [u8; 10] = [40, 87, 97, 114, 110, 105, 110, 103, 41, 32];
        let nl: [u8; 1] = [10];
        let mut i: usize = 0;
        proof {
            if hyp {
                assert(sext.skip(0) =~= sext);
                assert(log0.add(ext_diags(sext, src, first as u64, reject)) =~= log0.add(ext_diags(sext.skip(0), src, first as u64, reject)));
            }
        }
        while i < ext.len()
            invariant
                self.inv(),
                same_but_err(*old(self), *self),
                i <= ext.len(),
                hyp == r_ext(ext@, sext),
                src == source@,
                error@ == seq![69u8, 114, 114, 111, 114, 58, 32],
                warning@ == seq![40u8, 87, 97, 114, 110, 105, 110, 103, 41, 32],
                nl@ == seq![10u8],
                hyp ==> log0.add(ext_diags(sext, src, first as u64, reject))
                    == err_log(&self.stderr_writer).add(ext_diags(sext.skip(i as int), src, first as u64, reject)),
            decreases ext.len() - i,
        {
            let ghost log1 = err_log(&self.stderr_writer);
            let ghost e1 = *self;
            let (line, desc) = &ext[i];
            self.write_at_line(source, first, *line);
            if reject {
                self.stderr_writer.write_bytes(&error);
            } else {
                self.stderr_writer.write_bytes(&warning);
            }
            self.stderr_writer.write_bytes(desc.as_str().as_bytes());
            self.stderr_writer.write_bytes(&nl);
            proof {
                if hyp {
                    let rest = sext.skip(i as int);
                    assert(rest[0] == sext[i as int]);
                    assert(rest.drop_first() =~= sext.skip(i as int + 1));
                    assert(sext[i as int].line == *line as u64 && sext[i as int].desc == text_view(*desc));
                    let prefix = if reject { seq![69u8, 114, 114, 111, 114, 58, 32] } else { seq![40u8, 87, 97, 114, 110, 105, 110, 103, 41, 32] };
                    let one = at_line(src, first as u64, rest[0].line).add(prefix).add(rest[0].desc).push(10u8);
                    assert(ext_diags(rest, src, first as u64, reject) == one.add(ext_diags(rest.drop_first(), src, first as u64, reject)));
                    assert(err_log(&self.stderr_writer) =~= log1.add(one));
                    assert(log1.add(one).add(ext_diags(sext.skip(i as int + 1), src, first as u64, reject))
                        =~= log1.add(one.add(ext_diags(sext.skip(i as int + 1), src, first as u64, reject))));
                }
            }
            proof {
                lemma_inv_frame(e1, *self);
            }
            i += 1;
        }
        proof {
            if hyp {
                assert(sext.skip(i as int) =~= Seq::<ExtUse>::empty());
                assert(err_log(&self.stderr_writer).add(Seq::<u8>::empty()) =~= err_log(&self.stderr_writer));
            }
        }
    }

    /// Writes the diagnostic `<source> <line>: <message>` of a syntax error.
    #[allow(clippy::ptr_arg, reason = "the specification relates the message to the String")]
    #[allow(clippy::redundant_as_str, reason = "Verus specifies str::as_bytes and String::as_str, not String::as_bytes")]
    fn write_syntax_diag(&mut self, source: &[u8], first: usize, line: usize, message: &String)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            same_but_err(*old(self), *final(self)),
            err_log(&final(self).stderr_writer) == err_log(&old(self).stderr_writer)
                .add(at_line(source@, first as u64, line as u64)).add(text_view(*message)).push(10u8),
    {
        let ghost log0 = err_log(&self.stderr_writer);
        self.write_at_line(source, first, line);
        self.stderr_writer.write_bytes(message.as_str().as_bytes());
        let nl: [u8; 1] = [10];
        self.stderr_writer.write_bytes(&nl);
        proof {
            assert(nl@ =~= seq![10u8]);
            assert(err_log(&self.stderr_writer) =~= log0.add(at_line(source@, first as u64, line as u64)).add(text_view(*message)).push(10u8));
            lemma_inv_frame(*old(self), *self);
        }
    }

    /// Writes `bc: cannot write standard output: <reason>` (the specification's `write_diag`).
    fn write_output_diag(&mut self, reason: &[u8])
        ensures
            old(self).inv() ==> final(self).inv(),
            same_but_err(*old(self), *final(self)),
            err_log(&final(self).stderr_writer) == err_log(&old(self).stderr_writer).add(write_diag(reason@)),
    {
        let ghost e0 = *self;
        let ghost log0 = err_log(&self.stderr_writer);
        let head: [u8; 34] = [98, 99, 58, 32, 99, 97, 110, 110, 111, 116, 32, 119, 114, 105, 116, 101, 32, 115, 116, 97, 110, 100, 97, 114, 100, 32, 111, 117, 116, 112, 117, 116, 58, 32];
        self.stderr_writer.write_bytes(&head);
        self.stderr_writer.write_bytes(reason);
        let nl: [u8; 1] = [10];
        self.stderr_writer.write_bytes(&nl);
        self.stderr_writer.flush_err();
        proof {
            assert(err_log(&self.stderr_writer) =~= log0.add(write_diag(reason@))) by {
                assert(head@ =~= seq![98u8, 99, 58, 32, 99, 97, 110, 110, 111, 116, 32, 119, 114, 105, 116, 101, 32, 115, 116, 97, 110, 100, 97, 114, 100, 32, 111, 117, 116, 112, 117, 116, 58, 32]);
            }
            if e0.inv() {
                lemma_inv_frame(e0, *self);
            }
        }
    }

    /// The part of `run_unit` after parsing (the specification's `run_unit` after
    /// `parse_unit`): the `-w` / `-s` diagnostics, the statements, and the diagnostic of an
    /// error. Its postcondition is the refinement theorem of a unit given the result `p` of
    /// parsing it (`r_parsed`, which `parse_unit_ref` establishes).
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(90)]
    #[allow(
        clippy::too_many_arguments,
        reason = "three of them are the Ghost arguments of the refinement proof"
    )]
    pub(crate) fn run_parsed(&mut self, parsed: Result<Vec<usize>, BcError>, ext: &Vec<(usize, String)>, code: Code, source: &[u8], first_line: usize, policy: ExtensionPolicy, eval_limit: usize, Ghost(opts): Ghost<SpecOptions>, Ghost(rs): Ghost<SpecRun>, Ghost(p): Ghost<SpecParse>) -> (r: (UnitOutcome, Ghost<bool>))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            r.1@ ==> r.0 == UnitOutcome::Failed,
            (r_top(*old(self), rs.st) && opts.reject_extensions == (policy == ExtensionPolicy::Reject) && opts.max_eval_depth == eval_limit as u64 && r_parsed(parsed, ext@, code, p) && !r.1@)
                ==> r_outcome(r.0, *final(self), rs, run_parse_result(opts, rs, source@, first_line as u64, p)),
    {
        let ghost hyp = r_top(*self, rs.st) && opts.reject_extensions == (policy == ExtensionPolicy::Reject) && opts.max_eval_depth == eval_limit as u64 && r_parsed(parsed, ext@, code, p);
        let ghost first = first_line as u64;
        let ghost src = source@;
        let ghost rs2 = run_parse_result(opts, rs, src, first, p);
        let ghost st0 = unit_start(opts, rs.st);
        let ghost e_old = *self;
        // A unit starts at the top level; this also recovers if a front end caught a panic in
        // the middle of the previous unit.
        self.eval_depth = 0;
        self.invocation_ibase = None;
        self.max_eval_depth = eval_limit;
        proof {
            lemma_inv_frame(e_old, *self);
            if hyp {
                assert(*self == (Evaluator { eval_depth: 0, invocation_ibase: None, max_eval_depth: eval_limit, ..e_old }));
                assert(r_state(*self, st0));
            }
        }
        let reject = matches!(policy, ExtensionPolicy::Reject);
        self.write_ext_diags(ext, source, first_line, reject, Ghost(p.st.ext));
        let ghost st1 = with_err(st0, bytes_add(st0.err, ext_diags(p.st.ext, src, first, reject)));
        proof {
            if hyp {
                assert(r_state(*self, st1));
            }
        }
        if reject && !ext.is_empty() && parsed.is_ok() {
            self.flush_stderr();
            proof {
                if hyp {
                    lemma_r_top(*self, st1, 0);
                }
            }
            return (UnitOutcome::Failed, Ghost(false));
        }
        match parsed {
            Ok(stmts) => {
                let ghost e1 = *self;
                let code = Rc::new(code);
                let r = self.exec_items_ref(&code, &stmts, Ghost(p.st.nodes.s), Ghost(p.list), Ghost(st1));
                let ghost e_run = *self;
                let ghost x = bc_spec::top::exec_items(p.st.nodes.s, p.list, st1, 0x4000_0000_0000_0000u64);
                match r {
                    Ok(()) => {
                        proof {
                            if hyp && !rs2.not_modeled {
                                assert(!p.err.out_of_fuel && p.ok);
                                assert(done(x));
                                assert(r_state(e1, st1));
                                assert(r_unit(r, e_run, x, 0));
                                lemma_r_top(*self, x.st, x.st.depth);
                            }
                        }
                        (UnitOutcome::Completed, Ghost(false))
                    },
                    Err(BcError::Runtime { kind, func }) => {
                        // A `-l` function that gave up at its largest working precision leaves the
                        // model (`gave_up`): the diagnostic is written as for any other error.
                        let ghost escaped = gave_up(BcError::Runtime { kind, func });
                        self.clear_flags();
                        let ghost e2 = *self;
                        self.write_runtime_diag(&kind, &func);
                        self.flush_stderr();
                        proof {
                            if hyp && !rs2.not_modeled && !escaped {
                                assert(!p.err.out_of_fuel && p.ok);
                                assert(done(x));
                                assert(r_state(e1, st1));
                                assert(r_unit(Err(BcError::Runtime { kind, func }), e_run, x, 0));
                                assert(r_err(BcError::Runtime { kind, func }, x.err));
                                let st2 = with_flags(x.st, false, false, x.st.ret_val);
                                assert(r_state(e2, with_depth(st2, 0)));
                                lemma_r_top(*self, with_err(st2, bytes_add(st2.err, bc_spec::top::runtime_diag(x.err))), 0);
                            }
                        }
                        (UnitOutcome::Failed, Ghost(escaped))
                    },
                    Err(BcError::OutputFailed) => {
                        self.clear_flags();
                        proof {
                            if hyp && !rs2.not_modeled {
                                assert(!p.err.out_of_fuel && p.ok);
                                assert(done(x));
                                assert(r_state(e1, st1));
                                assert(r_unit(Err(BcError::OutputFailed), e_run, x, 0));
                                assert(r_err(BcError::OutputFailed, x.err));
                                lemma_r_top(*self, with_flags(x.st, false, false, x.st.ret_val), 0);
                            }
                        }
                        (UnitOutcome::OutputFailed, Ghost(false))
                    },
                    Err(BcError::Quit) => (UnitOutcome::Quit, Ghost(false)),
                    Err(BcError::Syntax { line, message, .. }) => {
                        // Not produced by execution.
                        self.write_syntax_diag(source, first_line, line, &message);
                        self.flush_stderr();
                        (UnitOutcome::Failed, Ghost(false))
                    },
                }
            },
            Err(BcError::Quit) => {
                proof {
                    if hyp {
                        lemma_r_top(*self, st1, 0);
                    }
                }
                (UnitOutcome::Quit, Ghost(false))
            },
            Err(BcError::Syntax { line, message, .. }) => {
                self.write_syntax_diag(source, first_line, line, &message);
                self.flush_stderr();
                proof {
                    if hyp {
                        lemma_r_top(*self, with_err(st1, bc_spec::eval::bytes_push(bytes_add(bytes_add(st1.err, at_line(src, first, p.err.line)), p.err.msg), 10u8)), 0);
                    }
                }
                (UnitOutcome::Failed, Ghost(false))
            },
            Err(BcError::Runtime { kind, func }) => {
                // Not produced by the parser.
                self.clear_flags();
                self.write_runtime_diag(&kind, &func);
                self.flush_stderr();
                (UnitOutcome::Failed, Ghost(false))
            },
            // Not produced by the parser.
            Err(BcError::OutputFailed) => (UnitOutcome::OutputFailed, Ghost(false)),
        }
    }
}

} // verus!

verus! {

impl Evaluator {
    /// `run_unit`: the refinement theorem of one unit, against the specification's `run_unit`.
    /// A syntax nesting limit `limit` that leaves no room to count is not a limit at all, and is
    /// lowered to one that is still out of reach; the evaluation limit `eval_limit` is stored in
    /// the evaluator as given when the unit starts.
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    pub(crate) fn run_unit_ref(&mut self, unit: &[u8], source: &[u8], first_line: usize, policy: ExtensionPolicy, limit: usize, eval_limit: usize, Ghost(opts): Ghost<SpecOptions>, Ghost(rs): Ghost<SpecRun>, Ghost(u): Ghost<SpecUnit>) -> (r: (UnitOutcome, Ghost<bool>))
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            r.1@ ==> r.0 == UnitOutcome::Failed,
            (r_top(*old(self), rs.st) && r_settings(policy, limit, eval_limit, opts) && u.line == first_line as u64 && u.text == unit@
                && limit < usize::MAX - 2 && !r.1@)
                ==> r_outcome(r.0, *final(self), rs, spec_run_unit(opts, rs, source@, u)),
    {
        if !verified_unit_within_limit(unit.len()) {
            let ghost e0 = PState { cur: 0usize, depth: 0u64, last_line: 1u64, loop_depth: 0u64, in_function: false, ext: seq![], nodes: bc_spec::eval::arena_empty() };
            let ghost p = pr_err(e0, PErr { quit: false, out_of_fuel: false, line: 1u64, msg: unit_too_long_msg() });
            let too_long = Err(BcError::Syntax { line: 1, message: unit_too_long_text() });
            let none = Vec::new();
            proof { assert(r_ext(none@, e0.ext)); }
            let r = self.run_parsed(too_long, &none, Code { nodes: Vec::new() }, source, first_line, policy, eval_limit, Ghost(opts), Ghost(rs), Ghost(p));
            proof {
                let st0 = unit_start(opts, rs.st);
                let src = source@;
                assert(ext_diags(e0.ext, src, first_line as u64, opts.reject_extensions) == Seq::<u8>::empty());
                assert(st0.err.s.add(Seq::<u8>::empty()) =~= st0.err.s);
                assert(bytes_add(st0.err, Seq::<u8>::empty()) == st0.err);
                assert(with_err(st0, st0.err) == st0);
            }
            return r;
        }
        let max_depth = if limit < usize::MAX - 2 { limit } else { usize::MAX - 3 };
        let ghost cfg = PCfg { record_extensions: policy != ExtensionPolicy::Allow, max_depth: max_depth as u64 };
        let (parsed, extension_uses, code) = parse_unit_ref(unit, policy, max_depth, Ghost(cfg));
        let ghost p = parse_unit(tokenize(unit@), cfg);
        self.run_parsed(parsed, &extension_uses, code, source, first_line, policy, eval_limit, Ghost(opts), Ghost(rs), Ghost(p))
    }
}

impl UnitOutcome {
    /// Whether processing must stop after the unit.
    pub open spec fn stops(self) -> bool {
        self == UnitOutcome::Quit || self == UnitOutcome::OutputFailed
    }
}

/// Summary of processing a whole source text.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct RunSummary {
    /// Number of units that failed: with a syntax or runtime error, or with output that could not
    /// be written.
    pub errors: usize,
    /// Whether `quit` stopped processing.
    pub quit: bool,
    /// Whether a failed write to standard output stopped processing.
    pub write_failed: bool,
}

impl RunSummary {
    /// Whether processing stopped, because of `quit` or a failed write.
    pub open spec fn stopped(self) -> bool {
        self.quit || self.write_failed
    }

    /// Whether processing stopped, because of `quit` or a failed write.
    pub fn is_stopped(&self) -> (r: bool)
        ensures
            r == self.stopped(),
    {
        self.quit || self.write_failed
    }

    /// Counts the outcome of one unit: a failed unit adds an error (at most `usize::MAX`), and
    /// `quit` or a failed write is recorded. Returns `true` when processing must stop, that is
    /// after `quit` or a failed write.
    pub fn record(&mut self, outcome: UnitOutcome) -> (stop: bool)
        ensures
            stop == outcome.stops(),
            outcome == UnitOutcome::Completed ==> *final(self) == *old(self),
            outcome == UnitOutcome::Failed || outcome == UnitOutcome::OutputFailed ==> final(self).quit == old(self).quit
                && final(self).errors == (if old(self).errors < usize::MAX { (old(self).errors + 1) as usize } else { old(self).errors }),
            outcome == UnitOutcome::Failed ==> final(self).write_failed == old(self).write_failed,
            outcome == UnitOutcome::OutputFailed ==> final(self).write_failed,
            outcome == UnitOutcome::Quit ==> final(self).quit && final(self).errors == old(self).errors
                && final(self).write_failed == old(self).write_failed,
    {
        match outcome {
            UnitOutcome::Completed => false,
            UnitOutcome::Failed => {
                if self.errors < usize::MAX {
                    self.errors += 1;
                }
                false
            },
            UnitOutcome::Quit => {
                self.quit = true;
                true
            },
            UnitOutcome::OutputFailed => {
                if self.errors < usize::MAX {
                    self.errors += 1;
                }
                self.write_failed = true;
                true
            },
        }
    }
}

/// Accumulates input lines until they form a complete unit.
///
/// A unit is complete when it does not end with a backslash-newline continuation and has no
/// open brace, comment, or string (see `verified_repl_block_completeness`), or when it is longer
/// than `BC_UNIT_MAX`. Lines are bytes and need not be UTF-8.
pub struct UnitAccumulator {
    buf: Vec<u8>,
    start_line: usize,
    next_line: usize,
    /// `buf[..scanned]` is whole lines, already scanned to the state `scan`. A step of the scan
    /// looks ahead only within a line, so scanning can resume there and the result is that of
    /// scanning all of `buf` (`lemma_block_scan_split`).
    scanned: usize,
    scan: (i32, bool, bool),
}

/// The state of a scan from the start of a unit.
pub(crate) open spec fn scan_start() -> BlockScan {
    BlockScan { count: 0i64, in_comment: false, in_string: false }
}

/// The accumulator's state after a line, as in the specification's `split_units_from`.
pub(crate) open spec fn acc_step(old: UnitAccumulator, new: UnitAccumulator, line: Seq<u8>, r: Option<(Vec<u8>, usize)>) -> bool {
    let b2 = old.buf_view().add(line);
    let start2 = if old.buf_view().len() == 0 { old.next_view() } else { old.start_view() };
    let next2 = if line.len() > 0 && line[line.len() - 1] == 10u8 && old.next_view() < 0xffff_ffff_ffff_ffffu64 { (old.next_view() + 1) as u64 } else { old.next_view() };
    &&& new.next_view() == next2
    &&& new.start_view() == start2
    &&& if unit_pending(b2) {
        new.buf_view() == b2 && r is None
    } else {
        new.buf_view().len() == 0 && (r matches Some((text, first)) && text@ == b2 && first as u64 == start2)
    }
}

/// `acc_step`, with `cap` as the line count's limit (`usize::MAX` for the accumulator itself).
pub(crate) open spec fn acc_step_cap(old: UnitAccumulator, new: UnitAccumulator, line: Seq<u8>, r: Option<(Vec<u8>, usize)>, cap: u64) -> bool {
    let b2 = old.buf_view().add(line);
    let start2 = if old.buf_view().len() == 0 { old.next_view() } else { old.start_view() };
    let next2 = if line.len() > 0 && line[line.len() - 1] == 10u8 && old.next_view() < cap { (old.next_view() + 1) as u64 } else { old.next_view() };
    &&& new.next_view() == next2
    &&& new.start_view() == start2
    &&& if unit_pending(b2) {
        new.buf_view() == b2 && r is None
    } else {
        new.buf_view().len() == 0 && (r matches Some((text, first)) && text@ == b2 && first as u64 == start2)
    }
}

/// Below the accumulator's limit, its step is `acc_step`.
proof fn lemma_acc_step_of_cap(old: UnitAccumulator, new: UnitAccumulator, line: Seq<u8>, r: Option<(Vec<u8>, usize)>)
    requires
        acc_step_cap(old, new, line, r, usize::MAX as u64),
        old.next_ok(0),
    ensures
        acc_step(old, new, line, r),
{
}

impl UnitAccumulator {
    pub closed spec fn buf_view(self) -> Seq<u8> {
        self.buf@
    }

    pub closed spec fn start_view(self) -> u64 {
        self.start_line as u64
    }

    pub closed spec fn next_view(self) -> u64 {
        self.next_line as u64
    }

    /// Whether the line count can still grow without saturating.
    pub closed spec fn next_ok(self, n: int) -> bool {
        self.next_line + n < usize::MAX
    }

    /// The scan state is that of the whole lines at the start of the buffer.
    pub closed spec fn inv(self) -> bool {
        &&& self.scanned <= self.buf@.len()
        &&& self.scanned <= 1_000_000_000
        &&& -(self.scanned as int) <= (self.scan.0 as int) && (self.scan.0 as int) <= (self.scanned as int)
        &&& !(self.scan.1 && self.scan.2)
        &&& self.scanned == 0 || self.buf@[self.scanned - 1] == 10u8
        &&& (BlockScan { count: self.scan.0 as i64, in_comment: self.scan.1, in_string: self.scan.2 })
            == block_scan(self.buf@.subrange(0, self.scanned as int), scan_start())
    }

    /// Creates an empty accumulator whose first line is line 1.
    pub fn new() -> (r: Self)
        ensures
            r.inv(),
            r.buf_view().len() == 0,
            r.start_view() == 1,
            r.next_view() == 1,
            r.next_ok(0),
    {
        let r = Self { buf: Vec::new(), start_line: 1, next_line: 1, scanned: 0, scan: (0, false, false) };
        proof { assert(r.buf@.subrange(0, 0) =~= Seq::<u8>::empty()); }
        r
    }

    /// `push_line`: one step of the specification's `split_units_from`, for a line that is not
    /// empty.
    pub(crate) fn push_line_ref(&mut self, line: &[u8]) -> (r: Option<(Vec<u8>, usize)>)
        requires
            old(self).inv(),
            line@.len() > 0 ==> old(self).buf_view().len() + line@.len() < usize::MAX,
        ensures
            final(self).inv(),
            line@.len() > 0 ==> acc_step_cap(*old(self), *final(self), line@, r, usize::MAX as u64),
            forall|n: int| old(self).next_ok(n + 1) ==> final(self).next_ok(n),
    {
        if self.buf.is_empty() {
            self.start_line = self.next_line;
        }
        let ghost before = self.buf@;
        append_bytes(&mut self.buf, line);
        proof {
            if self.scanned > 0 { assert(self.buf@[self.scanned - 1] == before[self.scanned - 1]); }
            assert(self.buf@.subrange(0, self.scanned as int) =~= before.subrange(0, self.scanned as int));
        }
        let ends_nl = !line.is_empty() && line[line.len() - 1] == b'\n';
        if ends_nl && self.next_line < usize::MAX {
            self.next_line += 1;
        }
        // Text beyond the limit is passed on as it is, and `run_unit` rejects it.
        if verified_unit_within_limit(self.buf.len()) {
            let n = self.buf.len();
            if (n >= 2 && self.buf[n - 1] == b'\n' && self.buf[n - 2] == b'\\')
                || (n >= 3 && self.buf[n - 1] == b'\n' && self.buf[n - 2] == b'\r' && self.buf[n - 3] == b'\\')
            {
                return None;
            }
            let scan = verified_repl_block_scan(self.buf.as_slice(), self.scanned, self.scan);
            proof {
                let k = self.scanned as int;
                let a = self.buf@.subrange(0, k);
                let b = self.buf@.skip(k);
                assert(a + b =~= self.buf@);
                if a.len() > 0 { assert(a[a.len() - 1] == self.buf@[k - 1]); }
                lemma_block_scan_split(a, b, scan_start());
            }
            if scan.0 > 0 || scan.1 || scan.2 {
                if ends_nl {
                    self.scanned = n;
                    self.scan = scan;
                    proof {
                        assert(self.buf@.subrange(0, n as int) =~= self.buf@);
                        assert(self.buf@.skip(0) =~= self.buf@);
                    }
                }
                return None;
            }
        }
        self.take()
    }

    /// Returns the incomplete text left at end of input, if any, so that it can be reported.
    pub fn finish(&mut self) -> (r: Option<(Vec<u8>, usize)>)
        ensures
            final(self).inv(),
    {
        self.take()
    }

    /// Whether lines of an incomplete unit are waiting for more input (e.g. an open `{`).
    pub fn is_pending(&self) -> (r: bool)
        ensures
            r == (self.buf_view().len() > 0),
    {
        !self.buf.is_empty()
    }

    /// Discards any partially accumulated unit (used after an interrupt).
    pub fn clear(&mut self)
        ensures
            final(self).inv(),
            final(self).buf_view().len() == 0,
            final(self).start_view() == old(self).start_view(),
            final(self).next_view() == old(self).next_view(),
            forall|n: int| old(self).next_ok(n) ==> final(self).next_ok(n),
    {
        self.buf.clear();
        self.scanned = 0;
        self.scan = (0, false, false);
        proof { assert(self.buf@.subrange(0, 0) =~= Seq::<u8>::empty()); }
    }

    fn take(&mut self) -> (r: Option<(Vec<u8>, usize)>)
        requires
            old(self).inv() || old(self).buf@.len() >= 0,
        ensures
            final(self).inv(),
            final(self).buf@.len() == 0,
            final(self).start_line == old(self).start_line,
            final(self).next_line == old(self).next_line,
            if old(self).buf@.len() == 0 {
                r is None
            } else {
                r matches Some((text, first)) && text@ == old(self).buf@ && first == old(self).start_line
            },
    {
        self.scanned = 0;
        self.scan = (0, false, false);
        let mut out = Vec::new();
        core::mem::swap(&mut self.buf, &mut out);
        proof { assert(self.buf@.subrange(0, 0) =~= Seq::<u8>::empty()); }
        if out.is_empty() {
            None
        } else {
            Some((out, self.start_line))
        }
    }

    /// `finish`, with its theorem.
    pub(crate) fn finish_ref(&mut self) -> (r: Option<(Vec<u8>, usize)>)
        ensures
            final(self).inv(),
            final(self).buf_view().len() == 0,
            final(self).start_view() == old(self).start_view(),
            final(self).next_view() == old(self).next_view(),
            forall|n: int| old(self).next_ok(n) ==> final(self).next_ok(n),
            if old(self).buf_view().len() == 0 {
                r is None
            } else {
                r matches Some((text, first)) && text@ == old(self).buf_view() && first as u64 == old(self).start_view()
            },
    {
        self.take()
    }
}


/// The first line of the text from `pos`.
proof fn lemma_take_line(t: Seq<u8>, pos: int, end: int)
    requires
        0 <= pos < end <= t.len(),
        forall|k: int| pos <= k < end - 1 ==> t[k] != 10u8,
        t[end - 1] == 10u8 || end == t.len(),
    ensures
        take_line(t.skip(pos)) == (t.subrange(pos, end), t.skip(end)),
    decreases end - pos,
{
    let u = t.skip(pos);
    assert(u[0] == t[pos]);
    assert(u.drop_first() =~= t.skip(pos + 1));
    reveal_with_fuel(take_line, 2);
    if t[pos] == 10u8 {
        assert(end == pos + 1);
        assert(t.subrange(pos, end) =~= seq![10u8]);
    } else if pos + 1 == end {
        assert(end == t.len());
        assert(t.skip(end).len() == 0);
        assert(t.skip(end) =~= Seq::<u8>::empty());
        assert(t.subrange(pos, end) =~= seq![t[pos]].add(Seq::<u8>::empty()));
    } else {
        lemma_take_line(t, pos + 1, end);
        assert(t.subrange(pos, end) =~= seq![t[pos]].add(t.subrange(pos + 1, end)));
    }
}

/// A unit of the specification, from the text and first line of an implementation's unit.
pub(crate) open spec fn unit_of(u: (Vec<u8>, usize)) -> Unit {
    Unit { text: u.0@, line: u.1 as u64 }
}

/// The units already split off do not change the rest of the split.
proof fn lemma_split_out(t: Seq<u8>, buf: Seq<u8>, start: u64, next: u64, out: Seq<Unit>)
    ensures
        split_units_from(t, buf, start, next, out) == out + split_units_from(t, buf, start, next, seq![]),
    decreases t.len(),
{
    if t.len() == 0 {
        if buf.len() == 0 {
            assert(out + Seq::<Unit>::empty() =~= out);
        } else {
            assert(out.push(Unit { text: buf, line: start }) =~= out + seq![Unit { text: buf, line: start }]);
        }
    } else {
        let lr = take_line(t);
        if lr.1.len() < t.len() {
            let start2 = if buf.len() == 0 { next } else { start };
            let b2 = buf.add(lr.0);
            let ends_nl = lr.0.len() > 0 && lr.0[lr.0.len() - 1] == 10u8;
            let next2 = if ends_nl && next < 0xffff_ffff_ffff_ffffu64 { (next + 1) as u64 } else { next };
            if unit_pending(b2) {
                lemma_split_out(lr.1, b2, start2, next2, out);
            } else {
                let x = Unit { text: b2, line: start2 };
                let rest = split_units_from(lr.1, seq![], start2, next2, seq![]);
                lemma_split_out(lr.1, seq![], start2, next2, out.push(x));
                lemma_split_out(lr.1, seq![], start2, next2, seq![x]);
                assert(Seq::<Unit>::empty().push(x) =~= seq![x]);
                assert(out.push(x) + rest =~= out + (seq![x] + rest));
            }
        } else {
            assert(out + Seq::<Unit>::empty() =~= out);
        }
    }
}

/// A position in a text, with the lines read since the last unit: the state of splitting the
/// text into units.
pub(crate) struct UnitCursor {
    pos: usize,
    acc: UnitAccumulator,
}

impl UnitCursor {
    /// The cursor is at a place in the text `t` from which splitting can go on.
    pub(crate) closed spec fn inv(self, t: Seq<u8>) -> bool {
        &&& self.pos <= t.len()
        &&& t.len() < usize::MAX - 2
        &&& self.acc.inv()
        &&& self.acc.buf_view().len() <= self.pos
        &&& self.acc.next_ok(t.len() - self.pos)
    }

    /// The units of `t` not yet split off.
    pub(crate) closed spec fn rest(self, t: Seq<u8>) -> Seq<Unit> {
        split_units_from(t.skip(self.pos as int), self.acc.buf_view(), self.acc.start_view(), self.acc.next_view(), seq![])
    }

    /// The cursor at the start of a text.
    pub(crate) closed spec fn fresh(self) -> bool {
        &&& self.pos == 0
        &&& self.acc.inv()
        &&& self.acc.buf_view().len() == 0
        &&& self.acc.start_view() == 1
        &&& self.acc.next_view() == 1
    }

    /// A cursor at the start of a text.
    pub(crate) fn new() -> (r: Self)
        ensures
            r.fresh(),
    {
        UnitCursor { pos: 0, acc: UnitAccumulator::new() }
    }

    /// At the start of a text, the units not yet split off are all the units of the text.
    pub(crate) proof fn lemma_fresh(self, t: Seq<u8>)
        requires
            self.fresh(),
            t.len() < usize::MAX - 2,
        ensures
            self.inv(t),
            self.rest(t) == split_units(t),
    {
        bc_spec::lexer_lemmas::lemma_split_units(t);
        assert(t.skip(0) =~= t);
        assert(self.acc.buf_view() =~= Seq::<u8>::empty());
    }

    /// Splits off the next unit of `text`, or returns `None` at the end of the text.
    pub(crate) fn next_unit_ref(&mut self, text: &[u8]) -> (r: Option<(Vec<u8>, usize)>)
        requires
            old(self).inv(text@),
        ensures
            final(self).inv(text@),
            match r {
                Some(u) => old(self).rest(text@) == seq![unit_of(u)] + final(self).rest(text@),
                None => old(self).rest(text@).len() == 0 && final(self).rest(text@).len() == 0,
            },
    {
        let ghost r0 = self.rest(text@);
        let mut result: Option<(Vec<u8>, usize)> = None;
        let mut found = false;
        while !found && self.pos < text.len()
            invariant
                self.inv(text@),
                r0 == old(self).rest(text@),
                found ==> (result matches Some(u) && r0 == seq![unit_of(u)] + self.rest(text@)),
                !found ==> r0 == self.rest(text@),
            decreases text@.len() - self.pos,
        {
            let pos = self.pos;
            let mut end = pos + 1;
            while end < text.len() && text[end - 1] != b'\n'
                invariant
                    pos < end <= text@.len(),
                    forall|k: int| pos <= k < end - 1 ==> text@[k] != 10u8,
                decreases text@.len() - end,
            {
                end += 1;
            }
            let line = subslice(text, pos, end);
            let ghost b0 = self.acc.buf_view();
            let ghost a0 = self.acc;
            proof {
                lemma_take_line(text@, pos as int, end as int);
                assert(line@[line@.len() - 1] == text@[end - 1]);
            }
            // The position moves past the line first, so that a front end that recovers from a
            // panic inside the step goes on after the line instead of reading it again.
            self.pos = end;
            let r = self.acc.push_line_ref(line);
            proof {
                if line@.len() > 0 && a0.next_ok(0) {
                    lemma_acc_step_of_cap(a0, self.acc, line@, r);
                }
                let t = text@.skip(pos as int);
                assert(t.len() > 0);
                assert(take_line(t).1.len() < t.len());
                assert(acc_step(a0, self.acc, line@, r));
                if !unit_pending(b0.add(line@)) {
                    assert(self.acc.buf_view() =~= Seq::<u8>::empty());
                    let x = Unit { text: b0.add(line@), line: self.acc.start_view() };
                    lemma_split_out(text@.skip(end as int), seq![], self.acc.start_view(), self.acc.next_view(), seq![x]);
                    assert(Seq::<Unit>::empty().push(x) =~= seq![x]);
                }
                assert(a0.next_ok((text@.len() - end) + 1));
            }
            if let Some(u) = r {
                result = Some(u);
                found = true;
            }
        }
        if !found {
            let ghost b0 = self.acc.buf_view();
            let ghost st0 = self.acc.start_view();
            proof { assert(text@.skip(self.pos as int).len() == 0); }
            result = self.acc.finish_ref();
            proof {
                assert(text@.skip(self.pos as int).len() == 0);
                assert(self.acc.buf_view() =~= Seq::<u8>::empty());
                if b0.len() > 0 {
                    assert(Seq::<Unit>::empty().push(Unit { text: b0, line: st0 }) =~= seq![Unit { text: b0, line: st0 }]);
                    assert(seq![Unit { text: b0, line: st0 }] + Seq::<Unit>::empty() =~= seq![Unit { text: b0, line: st0 }]);
                }
            }
        }
        result
    }
}

/// The units of a text, split off one at a time and run by [`Evaluator::run_next_unit`]. This
/// is the loop of [`Evaluator::run_source`] for a front end that runs each unit itself (`bc_clone`
/// guards each one against an internal panic).
pub struct SourceUnits {
    text: Vec<u8>,
    cur: UnitCursor,
}

impl SourceUnits {
    /// The cursor is at a place in the text from which splitting can go on.
    pub closed spec fn inv(self) -> bool {
        self.cur.inv(self.text@)
    }

    /// The units of the text not yet split off.
    pub closed spec fn rest(self) -> Seq<Unit> {
        self.cur.rest(self.text@)
    }

    /// `new`, for a text that is not too long to count.
    pub(crate) fn new_ref(text: Vec<u8>) -> (r: Self)
        requires
            text@.len() < usize::MAX - 2,
        ensures
            r.inv(),
            r.rest() == split_units(text@),
    {
        let cur = UnitCursor::new();
        proof { cur.lemma_fresh(text@); }
        SourceUnits { text, cur }
    }
}

/// `run_units` runs the first unit, then the others.
proof fn lemma_run_units_first(opts: Options, rs: RunState, src: Seq<u8>, us: Seq<Unit>)
    requires
        us.len() > 0,
        !rs.quit,
    ensures
        run_units(opts, rs, src, us) == run_units(opts, spec_run_unit(opts, rs, src, us[0]), src, us.drop_first()),
{
}

/// The hypothesis of the theorem of a step: the state corresponds to the specification's and the
/// settings to its options.
pub(crate) open spec fn r_step_pre(e: Evaluator, policy: ExtensionPolicy, limit: usize, eval_limit: usize, opts: Options, rs: RunState) -> bool {
    &&& r_top(e, rs.st)
    &&& r_settings(policy, limit, eval_limit, opts)
    &&& limit < usize::MAX - 2
}

/// The theorem of a step: `None` at the end of the units, and otherwise the outcome of the first
/// unit, unless that unit left the model (`escaped`: a `-l` function gave up).
pub(crate) open spec fn r_step(r: Option<UnitOutcome>, escaped: bool, e0: Evaluator, e: Evaluator, rest0: Seq<Unit>, rest: Seq<Unit>, policy: ExtensionPolicy, limit: usize, eval_limit: usize, opts: Options, rs: RunState, src: Seq<u8>) -> bool {
    match r {
        None => rest0.len() == 0 && rest.len() == 0 && e == e0 && !escaped,
        Some(o) => {
            &&& rest0.len() > 0
            &&& rest == rest0.drop_first()
            &&& r_step_pre(e0, policy, limit, eval_limit, opts, rs) && !escaped ==> r_outcome(o, e, rs, spec_run_unit(opts, rs, src, rest0[0]))
        },
    }
}

impl Evaluator {
    /// `run_next_unit`: one step of the specification's `run_units` on the units not yet run.
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    pub(crate) fn run_next_source_unit_ref(&mut self, units: &mut SourceUnits, source: &[u8], policy: ExtensionPolicy, limit: usize, eval_limit: usize, Ghost(opts): Ghost<SpecOptions>, Ghost(rs): Ghost<SpecRun>) -> (r: (Option<UnitOutcome>, Ghost<bool>))
        requires
            old(self).inv(),
            old(units).inv(),
        ensures
            final(self).inv(),
            final(units).inv(),
            r.1@ ==> r.0 == Some(UnitOutcome::Failed),
            r_step(r.0, r.1@, *old(self), *final(self), old(units).rest(), final(units).rest(), policy, limit, eval_limit, opts, rs, source@),
    {
        self.run_next_unit_ref(units.text.as_slice(), &mut units.cur, source, policy, limit, eval_limit, Ghost(opts), Ghost(rs))
    }

    /// One step of the specification's `run_units` on the units of `text` not yet split off.
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    pub(crate) fn run_next_unit_ref(&mut self, text: &[u8], cur: &mut UnitCursor, source: &[u8], policy: ExtensionPolicy, limit: usize, eval_limit: usize, Ghost(opts): Ghost<SpecOptions>, Ghost(rs): Ghost<SpecRun>) -> (r: (Option<UnitOutcome>, Ghost<bool>))
        requires
            old(self).inv(),
            old(cur).inv(text@),
        ensures
            final(self).inv(),
            final(cur).inv(text@),
            r.1@ ==> r.0 == Some(UnitOutcome::Failed),
            r_step(r.0, r.1@, *old(self), *final(self), old(cur).rest(text@), final(cur).rest(text@), policy, limit, eval_limit, opts, rs, source@),
    {
        let ghost rest0 = cur.rest(text@);
        match cur.next_unit_ref(text) {
            None => (None, Ghost(false)),
            Some(u) => {
                proof {
                    assert(rest0[0] == unit_of(u));
                    assert(rest0.drop_first() =~= cur.rest(text@));
                }
                let ghost su = unit_of(u);
                let (o, escaped) = self.run_unit_ref(u.0.as_slice(), source, u.1, policy, limit, eval_limit, Ghost(opts), Ghost(rs), Ghost(su));
                (Some(o), escaped)
            },
        }
    }

    /// `run_source`: the refinement theorem of one input. The error count is related only as far
    /// as it matters for the exit status, because the specification's count saturates.
    pub(crate) fn run_source_ref(&mut self, text: &[u8], source: &[u8], Ghost(opts): Ghost<SpecOptions>, Ghost(rs): Ghost<SpecRun>) -> (r: (RunSummary, Ghost<bool>))
        requires
            old(self).inv(),
            text@.len() < usize::MAX - 2,
        ensures
            final(self).inv(),
            r.1@ ==> r.0.errors > 0,
            !r.1@ ==> r_source(r.0, *old(self), *final(self), opts, rs, source@, text@),
    {
        let policy = self.extension_policy;
        let limit = self.max_depth;
        let eval_limit = self.max_eval_depth;
        self.run_text_ref(text, source, policy, limit, eval_limit, Ghost(opts), Ghost(rs))
    }

    /// The units of `text` run one after another with the extension policy `policy` and the
    /// nesting limits `limit` (syntax) and `eval_limit` (evaluation), until the end of the text
    /// or `quit`.
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    pub(crate) fn run_text_ref(&mut self, text: &[u8], source: &[u8], policy: ExtensionPolicy, limit: usize, eval_limit: usize, Ghost(opts): Ghost<SpecOptions>, Ghost(rs): Ghost<SpecRun>) -> (r: (RunSummary, Ghost<bool>))
        requires
            old(self).inv(),
            text@.len() < usize::MAX - 2,
        ensures
            final(self).inv(),
            r.1@ ==> r.0.errors > 0,
            !r.1@ ==> r_text(r.0, *old(self), *final(self), policy, limit, eval_limit, opts, rs, source@, text@),
    {
        let ghost src = source@;
        let ghost goal = run_units(opts, rs, src, split_units(text@));
        let ghost mut esc = false;
        let ghost mut hyp = r_text_pre(*self, policy, limit, eval_limit, opts, rs);
        let mut units = UnitCursor::new();
        proof { units.lemma_fresh(text@); }
        let mut summary = RunSummary { errors: 0, quit: false, write_failed: false };
        let ghost mut cur = rs;
        let mut done = false;
        while !done
            invariant
                self.inv(),
                units.inv(text@),
                !summary.quit && !summary.write_failed,
                hyp == (r_text_pre(*old(self), policy, limit, eval_limit, opts, rs) && !esc),
                esc ==> summary.errors > 0,
                goal == run_units(opts, rs, src, split_units(text@)),
                src == source@,
                done ==> units.rest(text@).len() == 0,
                (hyp && !goal.not_modeled) ==> r_top(*self, cur.st) && !cur.quit && !cur.write_failed && !cur.not_modeled
                    && run_units(opts, cur, src, units.rest(text@)) == goal
                    && (cur.errors > 0) == (rs.errors > 0 || summary.errors > 0),
            decreases units.rest(text@).len(), if done { 0int } else { 1int },
        {
            let ghost rest0 = units.rest(text@);
            let ghost next = if rest0.len() > 0 { spec_run_unit(opts, cur, src, rest0[0]) } else { cur };
            let (step, escaped) = self.run_next_unit_ref(text, &mut units, source, policy, limit, eval_limit, Ghost(opts), Ghost(cur));
            proof {
                esc = esc || escaped@;
                hyp = hyp && !escaped@;
            }
            match step {
                None => {
                    done = true;
                },
                Some(outcome) => {
                    proof {
                        if hyp && !goal.not_modeled {
                            lemma_run_units_first(opts, cur, src, rest0);
                            if next.not_modeled {
                                lemma_run_units_stop(opts, next, src, units.rest(text@));
                            }
                        }
                    }
                    match outcome {
                        UnitOutcome::Completed => {},
                        UnitOutcome::Failed => {
                            if summary.errors < usize::MAX {
                                summary.errors += 1;
                            }
                        },
                        UnitOutcome::Quit => {
                            summary.quit = true;
                            proof {
                                if hyp && !goal.not_modeled {
                                    assert(!next.not_modeled);
                                    assert(next.quit);
                                    lemma_run_units_stop(opts, next, src, units.rest(text@));
                                    assert(goal == next);
                                    assert(next.errors == cur.errors);
                                }
                            }
                            return (summary, Ghost(esc));
                        },
                        UnitOutcome::OutputFailed => {
                            if summary.errors < usize::MAX {
                                summary.errors += 1;
                            }
                            summary.write_failed = true;
                            proof {
                                if hyp && !goal.not_modeled {
                                    assert(!next.not_modeled);
                                    assert(next.quit);
                                    lemma_run_units_stop(opts, next, src, units.rest(text@));
                                    assert(goal == next);
                                }
                            }
                            return (summary, Ghost(esc));
                        },
                    }
                    proof { if hyp && !goal.not_modeled { cur = next; } }
                },
            }
        }
        (summary, Ghost(esc))
    }
}

/// What the theorem of `run_source_ref` assumes of the state before a unit.
pub(crate) open spec fn r_source_pre(e: Evaluator, opts: Options, rs: RunState) -> bool {
    &&& r_top(e, rs.st)
    &&& r_opts(e, opts)
    &&& e.max_depth < usize::MAX - 2
    &&& !rs.quit
    &&& !rs.write_failed
    &&& !rs.not_modeled
}

/// What the theorem of `run_text_ref` assumes of the state before a unit.
pub(crate) open spec fn r_text_pre(e: Evaluator, policy: ExtensionPolicy, limit: usize, eval_limit: usize, opts: Options, rs: RunState) -> bool {
    &&& r_step_pre(e, policy, limit, eval_limit, opts, rs)
    &&& !rs.quit
    &&& !rs.write_failed
    &&& !rs.not_modeled
}

/// The theorem of `run_text_ref`: unless the specification leaves its model, the state and the
/// error status are those of `run_units` on the units of the text.
pub(crate) open spec fn r_text(r: RunSummary, e0: Evaluator, e: Evaluator, policy: ExtensionPolicy, limit: usize, eval_limit: usize, opts: Options, rs: RunState, src: Seq<u8>, text: Seq<u8>) -> bool {
    let goal = run_units(opts, rs, src, split_units(text));
    (r_text_pre(e0, policy, limit, eval_limit, opts, rs) && !goal.not_modeled) ==> {
        &&& r_top(e, goal.st)
        &&& goal.quit == r.stopped()
        &&& goal.write_failed == r.write_failed
        &&& (goal.errors > 0) == (rs.errors > 0 || r.errors > 0)
    }
}

/// The theorem of `run_source_ref`: unless the specification leaves its model, the state and the
/// error status are those of `run_units` on the units of the text.
pub(crate) open spec fn r_source(r: RunSummary, e0: Evaluator, e: Evaluator, opts: Options, rs: RunState, src: Seq<u8>, text: Seq<u8>) -> bool {
    let goal = run_units(opts, rs, src, split_units(text));
    (r_source_pre(e0, opts, rs) && !goal.not_modeled) ==> {
        &&& r_top(e, goal.st)
        &&& goal.quit == r.stopped()
        &&& goal.write_failed == r.write_failed
        &&& (goal.errors > 0) == (rs.errors > 0 || r.errors > 0)
    }
}

/// A front end may set the nesting limit of a new evaluator: the state is then the initial one
/// for that limit.
pub(crate) proof fn lemma_set_limit(e: Evaluator, d: u64, left: Option<u64>, limit: usize, eval_limit: usize)
    requires
        r_top(e, initial_at(d, left, e.math_enabled, e.scale as u32)),
    ensures
        r_top(Evaluator { max_depth: limit, max_eval_depth: eval_limit, ..e }, initial_at(eval_limit as u64, left, e.math_enabled, e.scale as u32)),
{
}

/// The specification's initial state with the `scale` register set to `scale` (a front end's
/// default scale, which it may set before the first input).
pub open spec fn initial_at(d: u64, left: Option<u64>, mathlib: bool, scale: u32) -> EState {
    EState { scale: scale, ..initial(d, left, mathlib) }
}

/// The state before the first input of `bc_clone` (the start of the specification's `run`), with
/// a device that takes `left` prints.
pub(crate) open spec fn start_state(opts: Options, left: Option<u64>) -> RunState {
    RunState { st: initial(opts.max_eval_depth, left, opts.mathlib), errors: 0u64, quit: false, write_failed: false, not_modeled: false }
}

/// The specification's options for the settings of an evaluator.
pub closed spec fn opts_of(e: Evaluator) -> Options {
    Options {
        mathlib: e.math_enabled,
        reject_extensions: e.extension_policy == ExtensionPolicy::Reject,
        warn_extensions: e.extension_policy == ExtensionPolicy::Warn,
        max_depth: e.max_depth as u64,
        max_eval_depth: e.max_eval_depth as u64,
    }
}

/// Running one more input after `xs` runs its units on the state after `xs`.
proof fn lemma_run_inputs_push(opts: Options, rs: RunState, xs: Seq<Input>, i: Input)
    ensures
        run_inputs(opts, rs, xs.push(i)) == run_units(opts, run_inputs(opts, rs, xs), i.name, split_units(i.text)),
    decreases xs.len(),
{
    if rs.quit {
        lemma_run_units_stop(opts, rs, i.name, split_units(i.text));
    } else if xs.len() == 0 {
        assert(xs.push(i).drop_first() =~= Seq::<Input>::empty());
        assert(xs.push(i)[0] == i);
        reveal_with_fuel(run_inputs, 2);
    } else {
        assert(xs.push(i).drop_first() =~= xs.drop_first().push(i));
        assert(xs.push(i)[0] == xs[0]);
        lemma_run_inputs_push(opts, run_units(opts, rs, xs[0].name, split_units(xs[0].text)), xs.drop_first(), i);
    }
}

/// One step of splitting a text that goes on with `s` after the line `line`: the step of the
/// accumulator (`acc_step`) is the first step of `split_units_from`. A line that does not end
/// with a newline is the last one (`s` is empty).
proof fn lemma_line_step(a0: UnitAccumulator, a1: UnitAccumulator, line: Seq<u8>, r: Option<(Vec<u8>, usize)>, s: Seq<u8>)
    requires
        line.len() > 0,
        forall|k: int| 0 <= k < line.len() - 1 ==> line[k] != 10u8,
        line[line.len() - 1] == 10u8 || s.len() == 0,
        acc_step(a0, a1, line, r),
    ensures
        split_units_from(line + s, a0.buf_view(), a0.start_view(), a0.next_view(), seq![]) == match r {
            Some(u) => seq![unit_of(u)] + split_units_from(s, a1.buf_view(), a1.start_view(), a1.next_view(), seq![]),
            None => split_units_from(s, a1.buf_view(), a1.start_view(), a1.next_view(), seq![]),
        },
{
    let t = line + s;
    let end = line.len() as int;
    assert forall|k: int| 0 <= k < end - 1 implies t[k] != 10u8 by {
        assert(t[k] == line[k]);
    }
    assert(t[end - 1] == line[end - 1]);
    lemma_take_line(t, 0, end);
    assert(t.skip(0) =~= t);
    assert(t.subrange(0, end) =~= line);
    assert(t.skip(end) =~= s);
    assert(take_line(t) == (line, s));
    assert(t.len() > 0);
    let b2 = a0.buf_view().add(line);
    if !unit_pending(b2) {
        assert(a1.buf_view() =~= Seq::<u8>::empty());
        let x = Unit { text: b2, line: a1.start_view() };
        lemma_split_out(s, seq![], a1.start_view(), a1.next_view(), seq![x]);
        assert(Seq::<Unit>::empty().push(x) =~= seq![x]);
    }
}

/// The run of `bc_clone` over its inputs (the file operands in order, then standard input), one
/// unit at a time: what has to be done between the units, and the exit status.
///
/// A front end starts each input with `start_input` (a whole text) or `start_line_input` (a
/// text given line by line with `run_line`, such as an interactive standard input), and calls
/// `run_next_unit` until it returns `None` (the input has ended, or `quit` was read), guarding
/// each call on its own if it likes. For a line input, `run_next_unit` marks the end of the
/// input: it runs the lines left over, which do not form a complete unit.
///
/// Its theorem: if the evaluator started in the specification's initial state (`Evaluator::new`
/// and `configure`) and the front end did nothing else to it, then once the last input has
/// ended, the output, the diagnostics and the exit status (`finish`) are those of the
/// specification's `run` on the inputs started, unless it leaves its model. The text of a line
/// input is its lines one after another; the theorem stops applying if a line is empty, has a
/// newline before its end, or follows one that does not end with a newline, or if the line count
/// saturates (`takes_line`; `run_line` ensures that it goes on applying otherwise). A print that
/// the device refuses ends its unit and the run, as in the specification, whose device takes as
/// many prints as the evaluator's (`left_view`). A unit run outside (`record_unmodeled`) is counted, but the theorem no longer applies.
///
/// `new` takes the extension policy and the two nesting limits from the evaluator, and every unit
/// runs with them: a change to the evaluator's settings after `new` does not take effect.
pub struct InputRun {
    summary: RunSummary,
    units: SourceUnits,
    /// The lines of the current line input that do not form a unit yet.
    lines: UnitAccumulator,
    source: Vec<u8>,
    /// The current input is given line by line (`start_line_input`).
    by_lines: bool,
    /// The current line input still takes lines: its end has not been reached.
    open: bool,
    /// The current input has ended, or `quit` was read.
    finished: bool,
    policy: ExtensionPolicy,
    limit: usize,
    eval_limit: usize,
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    opts: Ghost<SpecOptions>,
    /// How many prints the device of standard output took when the run began.
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    left: Ghost<Option<u64>>,
    /// The theorem applies: the first evaluator corresponded to the initial state, every input
    /// was started after the previous one ended, every line given was a line, and no unit was
    /// run outside.
    hyp: Ghost<bool>,
    /// A unit left the model because a `-l` function gave up at its largest working precision,
    /// while the theorem applied; it no longer does.
    escaped: Ghost<bool>,
    inputs: Ghost<SpecInputs>,
    /// The specification's state after the units run so far.
    cur: Ghost<SpecRun>,
    /// The lines given so far to the current line input.
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    seen: Ghost<SpecBytes>,
    /// Those lines end at the start of a line: there are none, or the last ends with a newline.
    #[allow(dead_code, reason = "a ghost field, read only by the specification")]
    at_start: Ghost<bool>,
}

impl InputRun {
    /// The structure that every method keeps.
    pub closed spec fn wf(self) -> bool {
        &&& self.units.inv()
        &&& self.lines.inv()
        &&& self.open ==> self.by_lines
        &&& (self.open && !self.summary.stopped()) ==> !self.finished
        &&& self.by_lines ==> self.inputs@.len() > 0 && self.inputs@.last() == (Input { name: self.source@, text: self.seen@ })
        &&& self.finished ==> (self.summary.stopped() || self.rest_with(seq![]).len() == 0)
        &&& self.hyp@ ==> !self.escaped@
    }

    /// Whether the theorem stopped applying because a `-l` function gave up at its largest
    /// working precision (`gave_up`), the only way a unit run by `InputRun` leaves the model
    /// besides the specification's own.
    pub closed spec fn escaped_view(self) -> bool {
        self.escaped@
    }

    /// The inputs started so far, with the current one as given so far.
    pub closed spec fn inputs_view(self) -> Seq<Input> {
        self.inputs@
    }

    /// The specification's options of the run.
    pub closed spec fn opts_view(self) -> Options {
        self.opts@
    }

    /// How many prints the device of standard output takes over the run (`None`: it never fails).
    pub closed spec fn left_view(self) -> Option<u64> {
        self.left@
    }

    /// Whether the theorem applies.
    pub closed spec fn hyp_view(self) -> bool {
        self.hyp@
    }

    /// Whether the current input has ended (or `quit` was read).
    pub closed spec fn finished_view(self) -> bool {
        self.finished
    }

    /// The failures and `quit` so far.
    pub closed spec fn summary_view(self) -> RunSummary {
        self.summary
    }

    /// The current input takes lines (`run_line`): it is a line input whose end has not been
    /// reached, and `quit` was not read.
    pub closed spec fn line_open(self) -> bool {
        self.by_lines && self.open && !self.summary.stopped()
    }

    /// `line` goes on with the current line input as the theorem needs: it is a line (not empty,
    /// with no newline before its end), the lines before it end with a newline, and neither the
    /// line count nor the length of the pending lines saturates.
    pub closed spec fn takes_line(self, line: Seq<u8>) -> bool {
        &&& self.line_open()
        &&& self.at_start@
        &&& self.lines.next_ok(0)
        &&& self.lines.buf_view().len() + line.len() < usize::MAX
        &&& line.len() > 0
        &&& forall|k: int| 0 <= k < line.len() - 1 ==> line[k] != 10u8
    }

    /// The length of the lines of the current line input that do not form a unit yet.
    pub closed spec fn pending_len(self) -> int {
        self.lines.buf_view().len() as int
    }

    /// The line count of the current line input can grow by `n` more lines without saturating.
    pub closed spec fn counts_lines(self, n: int) -> bool {
        self.lines.next_ok(n)
    }

    /// The inputs, if the current one goes on with `s` after what it has been given so far.
    closed spec fn inputs_with(self, s: Seq<u8>) -> Seq<Input> {
        if self.by_lines {
            self.inputs@.drop_last().push(Input { name: self.source@, text: self.seen@ + s })
        } else {
            self.inputs@
        }
    }

    /// The units of the current input not yet run, if it goes on with `s`.
    closed spec fn rest_with(self, s: Seq<u8>) -> Seq<Unit> {
        if self.by_lines {
            split_units_from(s, self.lines.buf_view(), self.lines.start_view(), self.lines.next_view(), seq![])
        } else {
            self.units.rest()
        }
    }

    /// The current input may still go on with `s`.
    closed spec fn may_follow(self, s: Seq<u8>) -> bool {
        s.len() == 0 || (self.by_lines && self.open && self.at_start@)
    }

    /// The run corresponds to the specification's on the inputs started so far, with the
    /// evaluator `e`: the specification's state `cur` after the units run so far, followed by the
    /// units of the current input not yet run, gives the specification's `run_inputs`, whatever
    /// a line input is still given.
    pub closed spec fn r_run(self, e: Evaluator) -> bool {
        self.hyp@ ==> {
            &&& self.r_cur(e)
            &&& forall|s: Seq<u8>| #[trigger] self.may_follow(s) ==>
                run_inputs(self.opts@, start_state(self.opts@, self.left@), self.inputs_with(s)) == run_units(self.opts@, self.cur@, self.source@, self.rest_with(s))
        }
    }

    /// The settings correspond to the specification's options, and the evaluator `e` and the
    /// summary to the specification's state `cur` after the units run so far.
    closed spec fn r_cur(self, e: Evaluator) -> bool {
        let cur = self.cur@;
        &&& r_settings(self.policy, self.limit, self.eval_limit, self.opts@)
        &&& self.limit < usize::MAX - 2
        &&& cur.not_modeled ==> cur.quit
        &&& !cur.not_modeled ==> {
            &&& r_top(e, cur.st)
            &&& cur.quit == self.summary.stopped()
            &&& cur.write_failed == self.summary.write_failed
            &&& cur.write_failed ==> cur.errors > 0
            &&& (cur.errors > 0) == (self.summary.errors > 0)
        }
    }

    /// The current input as given so far is the last input.
    proof fn lemma_with_empty(self)
        requires
            self.wf(),
        ensures
            self.inputs_with(seq![]) == self.inputs@,
            self.may_follow(seq![]),
    {
        if self.by_lines {
            assert(self.seen@ + Seq::<u8>::empty() =~= self.seen@);
            assert(self.inputs@.drop_last().push(self.inputs@.last()) =~= self.inputs@);
        }
    }

    /// A run with no input yet, for the evaluator `e`, which is to run every input, with the
    /// settings `e` has now.
    pub fn new(e: &Evaluator) -> (r: Self)
        ensures
            r.wf(),
            r.r_run(*e),
            r.hyp_view() == e.is_initial_state(),
            r.opts_view() == opts_of(*e),
            r.left_view() == e.left_view(),
            r.inputs_view() == Seq::<Input>::empty(),
            r.finished_view(),
            r.summary_view() == (RunSummary { errors: 0, quit: false, write_failed: false }),
    {
        let units = SourceUnits::new_ref(Vec::new());
        proof {
            bc_spec::lexer_lemmas::lemma_split_units(Seq::<u8>::empty());
        }
        let ghost opts = opts_of(*e);
        let ghost left = e.left_view();
        proof { e.lemma_views(); }
        let ghost hyp = e.is_initial_state();
        let ghost no_escape = false;
        let ghost inputs = Seq::<Input>::empty();
        let ghost cur = start_state(opts, left);
        let ghost seen = Seq::<u8>::empty();
        let ghost at_start = true;
        let r = InputRun {
            summary: RunSummary { errors: 0, quit: false, write_failed: false },
            units,
            lines: UnitAccumulator::new(),
            source: Vec::new(),
            by_lines: false,
            open: false,
            finished: true,
            policy: e.extension_policy,
            limit: e.max_depth,
            eval_limit: e.max_eval_depth,
            opts: Ghost(opts),
            left: Ghost(left),
            hyp: Ghost(hyp),
            escaped: Ghost(no_escape),
            inputs: Ghost(inputs),
            cur: Ghost(cur),
            seen: Ghost(seen),
            at_start: Ghost(at_start),
        };
        proof {
            assert(r.units.rest().len() == 0);
            lemma_run_units_empty(opts, start_state(opts, left), r.source@, r.units.rest());
            assert forall|s: Seq<u8>| #[trigger] r.may_follow(s) implies
                run_inputs(opts, start_state(opts, left), r.inputs_with(s)) == run_units(opts, cur, r.source@, r.rest_with(s)) by {}
        }
        r
    }

    /// `start_input`: the next input, `text` named `source`. The theorem stops applying if the
    /// current input has not ended.
    pub(crate) fn start_input_ref(&mut self, text: Vec<u8>, source: Vec<u8>)
        requires
            old(self).wf(),
            text@.len() < usize::MAX - 2,
        ensures
            final(self).wf(),
            final(self).inputs_view() == old(self).inputs_view().push(Input { name: source@, text: text@ }),
            final(self).opts_view() == old(self).opts_view(),
            final(self).left_view() == old(self).left_view(),
            final(self).hyp_view() == (old(self).hyp_view() && old(self).finished_view()),
            final(self).summary_view() == old(self).summary_view(),
            forall|e: Evaluator| old(self).r_run(e) ==> #[trigger] final(self).r_run(e),
    {
        let ghost i = Input { name: source@, text: text@ };
        let ghost old_rest = self.rest_with(seq![]);
        let ghost old_source = self.source@;
        let ghost opts = self.opts@;
        let ghost left = self.left@;
        let ghost cur = self.cur@;
        let ghost hyp = self.hyp@ && self.finished;
        let ghost done = run_inputs(opts, start_state(opts, left), self.inputs@);
        proof { self.lemma_with_empty(); }
        self.units = SourceUnits::new_ref(text);
        self.source = source;
        self.by_lines = false;
        self.open = false;
        self.finished = false;
        let ghost inputs = self.inputs@.push(i);
        self.inputs = Ghost(inputs);
        self.hyp = Ghost(hyp);
        proof {
            lemma_run_inputs_push(opts, start_state(opts, left), self.inputs@.drop_last(), i);
            assert(self.inputs@.drop_last() =~= old(self).inputs@);
            assert(self.units.rest() == split_units(i.text));
            assert forall|e: Evaluator| old(self).r_run(e) implies #[trigger] self.r_run(e) by {
                if hyp {
                    assert(old(self).may_follow(seq![]));
                    // The current input has ended, so the state after it is `cur`.
                    if old_rest.len() == 0 {
                        lemma_run_units_empty(opts, cur, old_source, old_rest);
                    } else {
                        assert(old(self).summary.stopped());
                        assert(cur.quit);
                        lemma_run_units_stop(opts, cur, old_source, old_rest);
                    }
                    assert(done == cur);
                    assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                        run_inputs(opts, start_state(opts, left), self.inputs_with(s)) == run_units(opts, cur, self.source@, self.rest_with(s)) by {}
                }
            }
        }
    }

    /// `start_line_input`: the next input, named `source`, whose lines are given by `run_line`.
    /// The theorem stops applying if the current input has not ended.
    pub(crate) fn start_line_input_ref(&mut self, source: Vec<u8>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).inputs_view() == old(self).inputs_view().push(Input { name: source@, text: seq![] }),
            final(self).opts_view() == old(self).opts_view(),
            final(self).left_view() == old(self).left_view(),
            final(self).hyp_view() == (old(self).hyp_view() && old(self).finished_view()),
            final(self).summary_view() == old(self).summary_view(),
            final(self).line_open() == !old(self).summary_view().stopped(),
            forall|line: Seq<u8>| (final(self).line_open() && 0 < line.len() < usize::MAX && forall|k: int| 0 <= k < line.len() - 1 ==> line[k] != 10u8)
                ==> #[trigger] final(self).takes_line(line),
            final(self).pending_len() == 0,
            forall|n: int| 1 + n < usize::MAX ==> #[trigger] final(self).counts_lines(n),
            forall|e: Evaluator| old(self).r_run(e) ==> #[trigger] final(self).r_run(e),
    {
        let ghost i = Input { name: source@, text: seq![] };
        let ghost old_rest = self.rest_with(seq![]);
        let ghost old_source = self.source@;
        let ghost opts = self.opts@;
        let ghost left = self.left@;
        let ghost cur = self.cur@;
        let ghost hyp = self.hyp@ && self.finished;
        let ghost done = run_inputs(opts, start_state(opts, left), self.inputs@);
        proof { self.lemma_with_empty(); }
        self.lines = UnitAccumulator::new();
        self.source = source;
        self.by_lines = true;
        self.open = true;
        self.finished = false;
        let ghost inputs = self.inputs@.push(i);
        let ghost seen = Seq::<u8>::empty();
        let ghost at_start = true;
        self.inputs = Ghost(inputs);
        self.seen = Ghost(seen);
        self.at_start = Ghost(at_start);
        self.hyp = Ghost(hyp);
        proof {
            assert(self.inputs@.drop_last() =~= old(self).inputs@);
            assert forall|e: Evaluator| old(self).r_run(e) implies #[trigger] self.r_run(e) by {
                if hyp {
                    assert(old(self).may_follow(seq![]));
                    if old_rest.len() == 0 {
                        lemma_run_units_empty(opts, cur, old_source, old_rest);
                    } else {
                        assert(old(self).summary.stopped());
                        assert(cur.quit);
                        lemma_run_units_stop(opts, cur, old_source, old_rest);
                    }
                    assert(done == cur);
                    assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                        run_inputs(opts, start_state(opts, left), self.inputs_with(s)) == run_units(opts, cur, self.source@, self.rest_with(s)) by {
                        let j = Input { name: self.source@, text: s };
                        assert(seen + s =~= s);
                        assert(self.inputs_with(s) == old(self).inputs@.push(j));
                        lemma_run_inputs_push(opts, start_state(opts, left), old(self).inputs@, j);
                        bc_spec::lexer_lemmas::lemma_split_units(s);
                    }
                }
            }
        }
    }

    /// Runs the unit `u` of the current input, which the specification takes as its next one.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    fn run_taken_unit(&mut self, e: &mut Evaluator, u: (Vec<u8>, usize)) -> (r: UnitOutcome)
        requires
            old(e).inv(),
            !old(self).summary.stopped(),
            old(self).hyp@ ==> !old(self).escaped@,
        ensures
            final(e).inv(),
            *final(self) == (InputRun { summary: final(self).summary, finished: final(self).finished, cur: final(self).cur, hyp: final(self).hyp, escaped: final(self).escaped, ..*old(self) }),
            final(self).hyp@ == (old(self).hyp@ && !final(self).escaped@),
            old(self).escaped@ ==> final(self).escaped@,
            (final(self).escaped@ && !old(self).escaped@) ==> r == UnitOutcome::Failed,
            final(self).finished == r.stops(),
            final(self).summary.stopped() == r.stops(),
            final(self).cur@ == (if old(self).cur@.quit { old(self).cur@ } else { spec_run_unit(old(self).opts@, old(self).cur@, old(self).source@, unit_of(u)) }),
            (old(self).r_cur(*old(e)) && final(self).hyp@) ==> final(self).r_cur(*final(e)),
            forall|rest: Seq<Unit>| #[trigger] run_units(old(self).opts@, old(self).cur@, old(self).source@, seq![unit_of(u)] + rest)
                == run_units(old(self).opts@, final(self).cur@, old(self).source@, rest),
    {
        let ghost e0 = *e;
        let ghost opts = self.opts@;
        let ghost left = self.left@;
        let ghost cur = self.cur@;
        let ghost src = self.source@;
        let ghost x = unit_of(u);
        let ghost next = if cur.quit { cur } else { spec_run_unit(opts, cur, src, x) };
        let (o, escaped) = e.run_unit_ref(u.0.as_slice(), self.source.as_slice(), u.1, self.policy, self.limit, self.eval_limit, Ghost(opts), Ghost(cur), Ghost(x));
        // A unit that left the model (a `-l` function gave up) ends the theorem.
        let ghost esc2 = self.escaped@ || (self.hyp@ && escaped@);
        let ghost h = self.hyp@ && !escaped@;
        self.escaped = Ghost(esc2);
        self.hyp = Ghost(h);
        self.finished = self.summary.record(o);
        self.cur = Ghost(next);
        proof {
            assert forall|rest: Seq<Unit>| #[trigger] run_units(opts, cur, src, seq![x] + rest) == run_units(opts, next, src, rest) by {
                if cur.quit {
                    lemma_run_units_stop(opts, cur, src, seq![x] + rest);
                    lemma_run_units_stop(opts, cur, src, rest);
                } else {
                    lemma_run_units_first(opts, cur, src, seq![x] + rest);
                    assert((seq![x] + rest).drop_first() =~= rest);
                    assert((seq![x] + rest)[0] == x);
                }
            }
        }
        o
    }

    /// `run_line`: gives the next line of the current line input, and runs the unit it completes,
    /// if any. Does nothing unless the current input takes lines (`line_open`).
    pub(crate) fn run_line_ref(&mut self, e: &mut Evaluator, line: &[u8]) -> (r: Option<UnitOutcome>)
        requires
            old(self).wf(),
            old(e).inv(),
        ensures
            final(self).wf(),
            final(e).inv(),
            old(self).r_run(*old(e)) ==> final(self).r_run(*final(e)),
            final(self).opts_view() == old(self).opts_view(),
            final(self).left_view() == old(self).left_view(),
            final(self).hyp_view() == (old(self).hyp_view() && (!old(self).line_open() || old(self).takes_line(line@)) && !final(self).escaped_view()),
            old(self).escaped_view() ==> final(self).escaped_view(),
            (final(self).escaped_view() && !old(self).escaped_view()) ==> r == Some(UnitOutcome::Failed),
            final(self).inputs_view() == (if old(self).line_open() {
                old(self).inputs_view().drop_last().push(Input {
                    name: old(self).inputs_view().last().name,
                    text: old(self).inputs_view().last().text + line@,
                })
            } else {
                old(self).inputs_view()
            }),
            !old(self).line_open() ==> r is None && final(self).summary_view() == old(self).summary_view(),
            r is None ==> final(self).summary_view() == old(self).summary_view(),
            final(self).line_open() == (old(self).line_open() && !final(self).summary_view().stopped()),
            // The theorem goes on applying to the next line: after a line that ends with a
            // newline, every line that is not too long can follow.
            forall|n: int| old(self).counts_lines(n + 1) ==> #[trigger] final(self).counts_lines(n),
            (old(self).takes_line(line@) && line@[line@.len() - 1] == 10u8 && old(self).counts_lines(1))
                ==> forall|l: Seq<u8>| (final(self).line_open() && 0 < l.len() && final(self).pending_len() + l.len() < usize::MAX
                    && forall|k: int| 0 <= k < l.len() - 1 ==> l[k] != 10u8) ==> #[trigger] final(self).takes_line(l),
    {
        if !self.by_lines || !self.open || self.summary.is_stopped() {
            return None;
        }
        let ghost e0 = *e;
        let ghost opts = self.opts@;
        let ghost left = self.left@;
        let ghost cur = self.cur@;
        let ghost src = self.source@;
        let ghost a0 = self.lines;
        let ghost s0 = *self;
        let ghost good = self.takes_line(line@);
        let ghost hyp = self.r_run(e0) && self.hyp@ && good;
        let ghost seen2 = self.seen@ + line@;
        let ghost at2 = line@.len() > 0 && line@[line@.len() - 1] == 10u8;
        let ghost inputs2 = self.inputs@.drop_last().push(Input { name: src, text: seen2 });
        let ghost hyp2 = self.hyp@ && good;
        self.seen = Ghost(seen2);
        self.at_start = Ghost(at2);
        self.inputs = Ghost(inputs2);
        self.hyp = Ghost(hyp2);
        proof {
            assert(self.inputs@.last() == Input { name: src, text: seen2 });
        }
        if line.len() >= usize::MAX - self.lines.buf.len() {
            // Not reached: a line and the lines before it are never that long. The line is run on
            // its own, where it is too long to be a unit, outside the theorem.
            let ghost no = false;
            self.hyp = Ghost(no);
            let o = e.run_unit_ref(line, self.source.as_slice(), self.lines.next_line, self.policy, self.limit, self.eval_limit, Ghost(opts), Ghost(cur), Ghost(arbitrary())).0;
            self.finished = self.summary.record(o);
            return Some(o);
        }
        let r = self.lines.push_line_ref(line);
        let ghost a1 = self.lines;
        proof {
            if line@.len() > 0 && a0.next_ok(0) {
                lemma_acc_step_of_cap(a0, a1, line@, r);
            }
        }
        match r {
            None => {
                proof {
                    if hyp {
                        assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                            run_inputs(opts, start_state(opts, left), self.inputs_with(s)) == run_units(opts, cur, self.source@, self.rest_with(s)) by {
                            assert(s0.may_follow(line@ + s));
                            assert(seen2 + s =~= s0.seen@ + (line@ + s));
                            assert(self.inputs@.drop_last() =~= s0.inputs@.drop_last());
                            assert(self.inputs_with(s) == s0.inputs_with(line@ + s));
                            lemma_line_step(a0, a1, line@, r, s);
                        }
                    }
                }
                None
            },
            Some(u) => {
                proof { if hyp { assert(self.r_cur(e0)); } }
                let o = self.run_taken_unit(e, u);
                proof {
                    if hyp {
                        let next = self.cur@;
                        assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                            run_inputs(opts, start_state(opts, left), self.inputs_with(s)) == run_units(opts, next, self.source@, self.rest_with(s)) by {
                            assert(s0.may_follow(line@ + s));
                            assert(seen2 + s =~= s0.seen@ + (line@ + s));
                            assert(self.inputs@.drop_last() =~= s0.inputs@.drop_last());
                            assert(self.inputs_with(s) == s0.inputs_with(line@ + s));
                            lemma_line_step(a0, a1, line@, r, s);
                        }
                    }
                }
                Some(o)
            },
        }
    }

    /// `run_next_unit`: runs the next unit of the current input on `e`, or returns `None` once the
    /// input has ended or `quit` was read. For a line input, this is its end: it takes no more
    /// lines, and the lines left over are run as its last unit.
    pub(crate) fn run_next_unit_ref(&mut self, e: &mut Evaluator) -> (r: Option<UnitOutcome>)
        requires
            old(self).wf(),
            old(e).inv(),
        ensures
            final(self).wf(),
            final(e).inv(),
            old(self).r_run(*old(e)) ==> final(self).r_run(*final(e)),
            final(self).inputs_view() == old(self).inputs_view(),
            final(self).opts_view() == old(self).opts_view(),
            final(self).left_view() == old(self).left_view(),
            final(self).hyp_view() == (old(self).hyp_view() && !final(self).escaped_view()),
            old(self).escaped_view() ==> final(self).escaped_view(),
            (final(self).escaped_view() && !old(self).escaped_view()) ==> r == Some(UnitOutcome::Failed),
            !final(self).line_open(),
            r is None ==> final(self).finished_view(),
            r is None ==> final(self).summary_view() == old(self).summary_view(),
    {
        if self.summary.is_stopped() {
            let ghost s0 = *self;
            proof { if s0.r_run(*e) && s0.hyp@ { s0.lemma_with_empty(); } }
            self.finished = true;
            self.open = false;
            proof {
                if s0.r_run(*e) && s0.hyp@ {
                    assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                        run_inputs(self.opts@, start_state(self.opts@, self.left@), self.inputs_with(s)) == run_units(self.opts@, self.cur@, self.source@, self.rest_with(s)) by {
                        assert(s =~= seq![]);
                        assert(self.inputs_with(s) == s0.inputs_with(s));
                        assert(self.rest_with(s) == s0.rest_with(s));
                    }
                }
            }
            return None;
        }
        if self.by_lines {
            self.end_lines(e)
        } else {
            self.next_text_unit(e)
        }
    }

    /// `run_next_unit` for a line input: its end.
    fn end_lines(&mut self, e: &mut Evaluator) -> (r: Option<UnitOutcome>)
        requires
            !old(self).summary.stopped(),
            old(self).by_lines,
            old(self).wf(),
            old(e).inv(),
        ensures
            final(self).wf(),
            final(e).inv(),
            old(self).r_run(*old(e)) ==> final(self).r_run(*final(e)),
            final(self).inputs_view() == old(self).inputs_view(),
            final(self).opts_view() == old(self).opts_view(),
            final(self).left_view() == old(self).left_view(),
            final(self).hyp_view() == (old(self).hyp_view() && !final(self).escaped_view()),
            old(self).escaped_view() ==> final(self).escaped_view(),
            (final(self).escaped_view() && !old(self).escaped_view()) ==> r == Some(UnitOutcome::Failed),
            !final(self).line_open(),
            r is None ==> final(self).finished_view(),
            r is None ==> final(self).summary_view() == old(self).summary_view(),
    {
        let ghost e0 = *e;
        let ghost opts = self.opts@;
        let ghost left = self.left@;
        let ghost cur = self.cur@;
        let ghost src = self.source@;
        let ghost s0 = *self;
        let ghost hyp = self.r_run(e0) && self.hyp@;
        proof { if hyp { self.lemma_with_empty(); } }
        let ghost rest0 = self.rest_with(seq![]);
        self.open = false;
        let ghost b0 = self.lines.buf_view();
        let ghost st0 = self.lines.start_view();
        match self.lines.finish_ref() {
            None => {
                self.finished = true;
                proof {
                    if hyp {
                        assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                            run_inputs(opts, start_state(opts, left), self.inputs_with(s)) == run_units(opts, cur, self.source@, self.rest_with(s)) by {
                            assert(s =~= seq![]);
                            assert(self.inputs_with(s) == s0.inputs_with(s));
                        }
                    }
                }
                None
            },
            Some(u) => {
                proof {
                    assert(rest0 == seq![unit_of(u)]);
                }
                let o = self.run_taken_unit(e, u);
                proof {
                    assert(self.rest_with(seq![]).len() == 0);
                    if hyp {
                        let next = self.cur@;
                        assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                            run_inputs(opts, start_state(opts, left), self.inputs_with(s)) == run_units(opts, next, self.source@, self.rest_with(s)) by {
                            assert(s =~= seq![]);
                            assert(self.inputs_with(s) == s0.inputs_with(s));
                            assert(seq![unit_of(u)] + self.rest_with(s) =~= rest0);
                        }
                    }
                }
                Some(o)
            },
        }
    }

    /// `run_next_unit` for an input given as a whole text.
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    fn next_text_unit(&mut self, e: &mut Evaluator) -> (r: Option<UnitOutcome>)
        requires
            !old(self).summary.stopped(),
            !old(self).by_lines,
            old(self).wf(),
            old(e).inv(),
        ensures
            final(self).wf(),
            final(e).inv(),
            old(self).r_run(*old(e)) ==> final(self).r_run(*final(e)),
            final(self).inputs_view() == old(self).inputs_view(),
            final(self).opts_view() == old(self).opts_view(),
            final(self).left_view() == old(self).left_view(),
            final(self).hyp_view() == (old(self).hyp_view() && !final(self).escaped_view()),
            old(self).escaped_view() ==> final(self).escaped_view(),
            (final(self).escaped_view() && !old(self).escaped_view()) ==> r == Some(UnitOutcome::Failed),
            !final(self).line_open(),
            r is None ==> final(self).finished_view(),
            r is None ==> final(self).summary_view() == old(self).summary_view(),
    {
        let ghost e0 = *e;
        let ghost opts = self.opts@;
        let ghost left = self.left@;
        let ghost cur = self.cur@;
        let ghost src = self.source@;
        let ghost s0 = *self;
        let ghost hyp = self.r_run(e0) && self.hyp@;
        proof { if hyp { self.lemma_with_empty(); } }
        let ghost rest0 = self.units.rest();
        let (r, escaped) = e.run_next_source_unit_ref(&mut self.units, self.source.as_slice(), self.policy, self.limit, self.eval_limit, Ghost(opts), Ghost(cur));
        // A unit that left the model (a `-l` function gave up) ends the theorem.
        let ghost esc2 = self.escaped@ || (self.hyp@ && escaped@);
        let ghost h = self.hyp@ && !escaped@;
        self.escaped = Ghost(esc2);
        self.hyp = Ghost(h);
        let ghost hyp = hyp && !escaped@;
        match r {
            None => {
                self.finished = true;
                proof {
                    if hyp {
                        assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                            run_inputs(opts, start_state(opts, left), self.inputs_with(s)) == run_units(opts, cur, self.source@, self.rest_with(s)) by {
                            assert(s =~= seq![]);
                        }
                    }
                }
                None
            },
            Some(o) => {
                let ghost next = if cur.quit { cur } else { spec_run_unit(opts, cur, src, rest0[0]) };
                self.finished = self.summary.record(o);
                self.cur = Ghost(next);
                proof {
                    if hyp {
                        if cur.quit {
                            lemma_run_units_stop(opts, cur, src, rest0);
                            lemma_run_units_stop(opts, cur, src, self.units.rest());
                        } else {
                            lemma_run_units_first(opts, cur, src, rest0);
                            assert(r_step_pre(e0, self.policy, self.limit, self.eval_limit, opts, cur));
                        }
                        assert forall|s: Seq<u8>| #[trigger] self.may_follow(s) implies
                            run_inputs(opts, start_state(opts, left), self.inputs_with(s)) == run_units(opts, next, self.source@, self.rest_with(s)) by {
                            assert(s =~= seq![]);
                        }
                    }
                }
                Some(o)
            },
        }
    }

    /// Counts a unit that the front end ran without `run_next_unit` or `run_line` (a unit that
    /// ended in an internal error); the theorem then no longer applies. After `quit` the current
    /// input has ended.
    pub fn record_unmodeled(&mut self, outcome: UnitOutcome)
        ensures
            old(self).wf() ==> final(self).wf(),
            !final(self).hyp_view(),
            final(self).inputs_view() == old(self).inputs_view(),
    {
        if self.summary.record(outcome) {
            self.finished = true;
        }
        let ghost no = false;
        self.hyp = Ghost(no);
    }

    /// Whether the run has stopped, because `quit` was read or a write to standard output failed:
    /// no further input is to be run.
    pub fn is_stopped(&self) -> (r: bool)
        ensures
            r == self.summary_view().stopped(),
    {
        self.summary.is_stopped()
    }

    /// Whether `quit` was read.
    pub fn is_quit(&self) -> (r: bool)
        ensures
            r == self.summary_view().quit,
    {
        self.summary.quit
    }

    /// The failures and `quit` so far.
    pub fn summary(&self) -> (r: RunSummary)
        ensures
            r == self.summary_view(),
    {
        self.summary
    }

    /// Once the input has ended, the specification's state is that of its run on the inputs, and
    /// the evaluator's output and diagnostics and the summary correspond to it.
    proof fn lemma_finished(self, e: Evaluator)
        requires
            self.wf(),
            self.r_run(e),
            self.hyp@,
            self.finished,
        ensures
            ({
                let g = run_inputs(self.opts@, start_state(self.opts@, self.left@), self.inputs@);
                !g.not_modeled ==> {
                    &&& out_log(&e.stdout_writer) == g.st.out.s
                    &&& err_log(&e.stderr_writer) == g.st.err.s
                    &&& g.quit == self.summary.stopped()
                    &&& g.write_failed == self.summary.write_failed
                    &&& g.write_failed ==> g.errors > 0
                    &&& (g.errors > 0) == (self.summary.errors > 0)
                }
            }),
    {
        let opts = self.opts@;
        let cur = self.cur@;
        let rest = self.rest_with(seq![]);
        self.lemma_with_empty();
        if rest.len() == 0 {
            lemma_run_units_empty(opts, cur, self.source@, rest);
        } else {
            lemma_run_units_stop(opts, cur, self.source@, rest);
        }
        let g = run_inputs(opts, start_state(opts, self.left@), self.inputs@);
        assert(g == cur);
        if !g.not_modeled {
            assert(r_state(
                Evaluator { eval_depth: 0, invocation_ibase: None, max_eval_depth: 0, ..e },
                with_max_depth(with_call(with_depth(g.st, 0), g.st.calls, false, g.st.inv_ibase), 0),
            ));
        }
    }

    /// Ends the run: if a write to standard output failed, reports it on `e`'s diagnostic stream
    /// with `reason`, the device's error. Returns the exit status of `bc_clone`
    /// (`docs/COMPATIBILITY.md` §3.1): 0 if no unit failed and every write to standard output
    /// succeeded, 1 otherwise. Once the last input has ended or the run has stopped, under the
    /// theorem, `e`'s output (the prints that succeeded), its diagnostics and this status are
    /// those of the specification's `run`; and once it has stopped, they are the same whatever
    /// inputs would have followed. It ends the run, so it is called once.
    pub fn finish(self, e: &mut Evaluator, reason: &[u8]) -> (res: i32)
        ensures
            old(e).inv() ==> final(e).inv(),
            res == 0 <==> (self.summary_view().errors == 0 && !self.summary_view().write_failed),
            res == 0 || res == 1,
            ({
                let dev = Device { left: self.left_view(), reason: reason@ };
                let g = run(self.opts_view(), self.inputs_view(), dev);
                (self.wf() && self.r_run(*old(e)) && self.hyp_view() && self.finished_view() && !g.not_modeled) ==> {
                    &&& final(e).out_view() == g.stdout
                    &&& final(e).err_view() == g.stderr
                    &&& res == g.status as i32
                    &&& self.summary_view().stopped() ==> forall|more: Seq<Input>| #[trigger] run(self.opts_view(), self.inputs_view() + more, dev) == g
                }
            }),
    {
        let ghost e0 = *e;
        let ghost dev = Device { left: self.left@, reason: reason@ };
        if self.summary.write_failed {
            e.write_output_diag(reason);
        }
        proof {
            if self.wf() && self.r_run(e0) && self.hyp@ && self.finished {
                self.lemma_finished(e0);
                e0.lemma_views();
                e.lemma_views();
                let g = run_inputs(self.opts@, start_state(self.opts@, self.left@), self.inputs@);
                if !g.not_modeled && self.summary.stopped() {
                    assert forall|more: Seq<Input>| #[trigger] run(self.opts_view(), self.inputs_view() + more, dev) == run(self.opts_view(), self.inputs_view(), dev) by {
                        lemma_run_inputs_stop(self.opts@, start_state(self.opts@, self.left@), self.inputs@, more);
                    }
                }
            }
        }
        verified_cli_exit_status(self.summary.errors, self.summary.write_failed)
    }
}

/// Inputs that follow a run that stopped change nothing.
proof fn lemma_run_inputs_stop(opts: Options, rs: RunState, xs: Seq<Input>, more: Seq<Input>)
    requires
        run_inputs(opts, rs, xs).quit,
    ensures
        run_inputs(opts, rs, xs + more) == run_inputs(opts, rs, xs),
    decreases xs.len(),
{
    if xs.len() == 0 || rs.quit {
        assert(rs.quit);
    } else {
        assert((xs + more)[0] == xs[0]);
        assert((xs + more).drop_first() =~= xs.drop_first() + more);
        lemma_run_inputs_stop(opts, run_units(opts, rs, xs[0].name, split_units(xs[0].text)), xs.drop_first(), more);
    }
}

/// `run_units` of no units leaves the state as it is.
proof fn lemma_run_units_empty(opts: Options, rs: RunState, src: Seq<u8>, us: Seq<Unit>)
    requires
        us.len() == 0,
    ensures
        run_units(opts, rs, src, us) == rs,
{
}

/// `run_units` stops at `quit`.
proof fn lemma_run_units_stop(opts: Options, rs: RunState, src: Seq<u8>, us: Seq<Unit>)
    requires
        rs.quit,
    ensures
        run_units(opts, rs, src, us) == rs,
{
}

} // verus!

verus! {

impl Default for UnitAccumulator {
    fn default() -> Self {
        Self::new()
    }
}

impl Clone for UnitAccumulator {
    fn clone(&self) -> Self {
        Self {
            buf: self.buf.clone(),
            start_line: self.start_line,
            next_line: self.next_line,
            scanned: self.scanned,
            scan: self.scan,
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::DEFAULT_MAX_DEPTH;
    use alloc::boxed::Box;
    use alloc::rc::Rc;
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

    fn run(text: &str) -> (RunSummary, String, String) {
        let out = Shared::default();
        let err = Shared::default();
        let mut ev = Evaluator::new(false, Box::new(out.clone()), Box::new(err.clone()));
        let summary = ev.run_source(text.as_bytes(), STDIN_SOURCE);
        let out = out.0.borrow().clone();
        let err = err.0.borrow().clone();
        (summary, out, err)
    }

    #[test]
    fn a_summary_records_failures_and_stops_at_quit() {
        let mut s = RunSummary::default();
        assert!(!s.record(UnitOutcome::Completed));
        assert_eq!(s, RunSummary::default());
        assert!(!s.record(UnitOutcome::Failed));
        assert!(!s.record(UnitOutcome::Failed));
        assert_eq!(
            s,
            RunSummary {
                errors: 2,
                quit: false,
                write_failed: false
            }
        );
        assert!(s.record(UnitOutcome::Quit));
        assert_eq!(
            s,
            RunSummary {
                errors: 2,
                quit: true,
                write_failed: false
            }
        );
        let mut full = RunSummary {
            errors: usize::MAX,
            quit: false,
            write_failed: false,
        };
        assert!(!full.record(UnitOutcome::Failed));
        assert_eq!(full.errors, usize::MAX);
    }

    /// Texts whose units are split in every way the accumulator can: continuations (also after
    /// `\r`), blocks, comments and strings over several lines, a last line without a newline,
    /// an incomplete unit at the end, `quit`, and errors.
    const SPLIT_CASES: &[&[u8]] = &[
        b"",
        b"\n",
        b"1\n2\n",
        b"1\n2",
        b"1 + \\\n2\n3\n",
        b"1 + \\\r\n2\r\n",
        b"{\n1\n}\n2\n",
        b"define f(x) {\nreturn (x)\n}\nf(3)\n",
        b"/* a\nb */ 4\n\"x\ny\"\n",
        b"{\n1\n",
        b"1\nquit\n2\n",
        b"1 +\n2 +; 3\n4/0\n5\n",
        b"\xff\n6\n",
    ];

    /// The units of a text as the accumulator gives them line by line.
    fn units_by_lines(text: &[u8]) -> Vec<(Vec<u8>, usize)> {
        let mut acc = UnitAccumulator::new();
        let mut units: Vec<(Vec<u8>, usize)> = text
            .split_inclusive(|&b| b == b'\n')
            .filter_map(|l| acc.push_line(l))
            .collect();
        units.extend(acc.finish());
        units
    }

    #[test]
    fn the_cursor_splits_a_text_as_the_accumulator_does_line_by_line() {
        for &text in SPLIT_CASES {
            let mut cur = UnitCursor::new();
            let mut units = Vec::new();
            while let Some(u) = cur.next_unit_ref(text) {
                units.push(u);
            }
            assert_eq!(cur.next_unit_ref(text), None);
            assert_eq!(units, units_by_lines(text), "{:?}", text);
        }
    }

    #[test]
    fn running_the_units_one_at_a_time_is_running_the_source() {
        let run_bytes = |step: bool, text: &[u8]| {
            let out = Shared::default();
            let err = Shared::default();
            let mut ev = Evaluator::new(false, Box::new(out.clone()), Box::new(err.clone()));
            let summary = if step {
                let mut units = SourceUnits::new(text.to_vec());
                let mut summary = RunSummary::default();
                while let Some(outcome) = ev.run_next_unit(&mut units, STDIN_SOURCE) {
                    match outcome {
                        UnitOutcome::Completed => {}
                        UnitOutcome::Failed => summary.errors += 1,
                        UnitOutcome::Quit => {
                            summary.quit = true;
                            break;
                        }
                        UnitOutcome::OutputFailed => unreachable!(),
                    }
                }
                summary
            } else {
                ev.run_source(text, STDIN_SOURCE)
            };
            (summary, out.0.borrow().clone(), err.0.borrow().clone())
        };
        for &text in SPLIT_CASES {
            assert_eq!(run_bytes(true, text), run_bytes(false, text), "{:?}", text);
        }
    }

    #[test]
    fn a_session_runs_input_after_input() {
        let out = Shared::default();
        let err = Shared::default();
        let ev = Evaluator::new(false, Box::new(out.clone()), Box::new(err.clone()));
        let mut session = Session::new(ev);
        assert_eq!(session.limits(), (DEFAULT_MAX_DEPTH, DEFAULT_MAX_DEPTH));
        let take = || (out.0.take(), err.0.take());

        // The state carries over, `quit` ends only its input, and every input is standard input
        // from line 1, with a newline added to a line.
        assert_eq!(
            session.eval_line(b"x = 5"),
            RunSummary {
                errors: 0,
                quit: false,
                write_failed: false
            }
        );
        assert_eq!(
            session.eval_line(b"x; quit; 7\n"),
            RunSummary {
                errors: 0,
                quit: true,
                write_failed: false
            }
        );
        assert_eq!(
            session.eval_line(b"x + 1\n1/0"),
            RunSummary {
                errors: 1,
                quit: false,
                write_failed: false
            }
        );
        // `quit` is read while parsing, so nothing of its line runs.
        assert_eq!(
            take(),
            (
                "6\n".into(),
                "Runtime error (func=(main)): Divide by zero\n".into()
            )
        );
        assert_eq!(
            session.eval_line(b"1 + * 2"),
            RunSummary {
                errors: 1,
                quit: false,
                write_failed: false
            }
        );
        assert_eq!(take().1, "(standard_in) 1: syntax error\n");
        // `run` adds no newline: the last unit is the end of the text.
        assert_eq!(
            session.run(b"x"),
            RunSummary {
                errors: 0,
                quit: false,
                write_failed: false
            }
        );
        assert_eq!(
            session.run(b""),
            RunSummary {
                errors: 0,
                quit: false,
                write_failed: false
            }
        );
        assert_eq!(take().0, "5\n");

        // The setters take effect from the next input on.
        session.set_scale(3);
        assert_eq!(session.scale(), 3);
        session.eval_line(b"1/3");
        assert_eq!(take().0, ".333\n");
        session.set_scale(usize::MAX);
        assert_eq!(session.scale(), crate::verified_kernels::BC_SCALE_MAX);
        session.set_scale(0);
        session.set_extension_policy(ExtensionPolicy::Reject);
        assert_eq!(
            session.eval_line(b"ab = 1"),
            RunSummary {
                errors: 1,
                quit: false,
                write_failed: false
            }
        );
        assert!(take().1.contains("Error: "));
        session.set_extension_policy(ExtensionPolicy::Allow);
        assert_eq!(
            session.eval_line(b"ab = 1; ab"),
            RunSummary {
                errors: 0,
                quit: false,
                write_failed: false
            }
        );
        assert_eq!(take().0, "1\n");
        session.set_limits(2, 3);
        assert_eq!(session.limits(), (2, 3));
        assert_eq!(
            session.eval_line(b"((((1))))"),
            RunSummary {
                errors: 1,
                quit: false,
                write_failed: false
            }
        );
        assert_eq!(take().1, "(standard_in) 1: nesting too deep\n");
        assert_eq!(
            session
                .eval_line(b"define f(n) { return f(n) }; f(1)")
                .errors,
            1
        );
        assert!(take().1.contains("nesting too deep"));
        assert_eq!(STDIN_SOURCE, b"(standard_in)");
    }

    /// A writer that takes `left` writes, and then fails.
    struct Limited {
        out: Shared,
        left: usize,
    }

    impl fmt::Write for Limited {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            self.left = self.left.checked_sub(1).ok_or(fmt::Error)?;
            self.out.write_str(s)
        }
    }

    // SAFETY: the tests use it on one thread.
    unsafe impl Send for Limited {}
    impl crate::eval::BcWriter for Limited {}

    #[test]
    fn a_failed_print_ends_the_unit_and_the_run() {
        let program: &[u8] = b"define f(x) { auto y; y = 1; \"f\"; g = 1; return (x) }\n\
            for (i = 0; i < 3; i++) { f(i); h = i }\nj = 1\n";
        // The device takes 0 to 5 of the 6 prints: the failing one is in the body of `f` or the
        // statement that prints its value.
        for left in 0..6 {
            let out = Shared::default();
            let err = Shared::default();
            let limited = Limited {
                out: out.clone(),
                left,
            };
            let mut ev = Evaluator::new(false, Box::new(limited), Box::new(err.clone()));
            let mut run = InputRun::new(&ev);
            run.start_input(program.to_vec(), b"f".to_vec());
            assert_eq!(run.run_next_unit(&mut ev), Some(UnitOutcome::Completed));
            assert!(!run.is_stopped());
            assert_eq!(run.run_next_unit(&mut ev), Some(UnitOutcome::OutputFailed));
            assert_eq!(run.run_next_unit(&mut ev), None);
            assert!(run.is_stopped() && !run.is_quit());
            assert_eq!(
                run.summary(),
                RunSummary {
                    errors: 1,
                    quit: false,
                    write_failed: true
                }
            );
            assert_eq!(out.0.borrow().as_str(), &"f0\nf1\nf2\n"[..left + left / 2]);
            // Nothing after the failed print ran, and the call was left.
            let value = |name: &str| {
                let v = ev.variables.get(name).and_then(|v| v.last());
                v.map(|v| alloc::format!("{}", v.coeff))
            };
            let i = alloc::format!("{}", left / 2);
            assert_eq!(value("i").as_deref(), Some(i.as_str()));
            assert_eq!(value("g").is_some(), left >= 1);
            assert_eq!(value("h").is_some(), left >= 2);
            assert_eq!(value("j"), None);
            // The frame of `y` was popped: at most its global binding, 0, is left.
            assert!(ev.variables.get("y").is_none_or(|v| v.len() == 1));
            assert_ne!(value("y").as_deref(), Some("1"));
            assert!(ev.call_stack.is_empty() && !ev.break_flag && !ev.return_flag);
            // A line input ends in the same way; the diagnostic is written once.
            run.start_line_input(b"g".to_vec());
            assert_eq!(run.run_line(&mut ev, b"1\n"), None);
            assert_eq!(run.finish(&mut ev, b"no space\xff"), 1);
            assert_eq!(
                err.0.borrow().as_str(),
                "bc: cannot write standard output: no space\u{fffd}\n"
            );
            assert_eq!(ev.run_source(b"2\n", b"s").errors, 1);
        }

        // A loop that never ends, and an input given line by line.
        let dev = || Limited {
            out: Shared::default(),
            left: 3,
        };
        let mut ev = Evaluator::new(false, Box::new(dev()), Box::new(String::new()));
        let mut run = InputRun::new(&ev);
        run.start_line_input(b"s".to_vec());
        let outcome = run.run_line(&mut ev, b"while (1) 1\n");
        assert_eq!(outcome, Some(UnitOutcome::OutputFailed));
        assert_eq!(run.run_next_unit(&mut ev), None);

        // In a session, the device stays failed: only an input that prints fails.
        let ev = Evaluator::new(false, Box::new(dev()), Box::new(String::new()));
        let mut session = Session::new(ev);
        let r = session.run(b"1\n2;3;4;5\n6\n");
        assert!(r.write_failed && !r.quit && r.errors == 1);
        assert_eq!(session.run(b"a = 1\n"), RunSummary::default());
        assert!(session.run(b"a\n").write_failed);
    }

    #[test]
    fn input_run_runs_the_inputs_in_order() {
        // Each input runs as `run_source` would run it on the same evaluator, until `quit`.
        let inputs: [&[u8]; 4] = [b"a = 1\n1/0\n", b"a\n{ a + 1\n}\n", b"a\nquit\n7\n", b"9\n"];
        let out = Shared::default();
        let err = Shared::default();
        let mut ev = Evaluator::new(false, Box::new(out.clone()), Box::new(err.clone()));
        ev.configure(DEFAULT_MAX_DEPTH, DEFAULT_MAX_DEPTH, ExtensionPolicy::Allow);
        let mut run = InputRun::new(&ev);
        assert_eq!(run.summary(), RunSummary::default());
        assert_eq!(run.run_next_unit(&mut ev), None);
        let mut outcomes = Vec::new();
        for (k, &text) in inputs.iter().enumerate() {
            run.start_input(text.to_vec(), alloc::format!("f{k}").into_bytes());
            while let Some(outcome) = run.run_next_unit(&mut ev) {
                outcomes.push(outcome);
            }
            assert_eq!(run.run_next_unit(&mut ev), None);
        }
        assert_eq!(
            outcomes,
            [
                UnitOutcome::Completed,
                UnitOutcome::Failed,
                UnitOutcome::Completed,
                UnitOutcome::Completed,
                UnitOutcome::Completed,
                UnitOutcome::Quit,
            ]
        );
        assert_eq!(
            run.summary(),
            RunSummary {
                errors: 1,
                quit: true,
                write_failed: false
            }
        );
        assert!(run.is_quit());
        assert_eq!(run.finish(&mut ev, b""), 1);

        let out2 = Shared::default();
        let err2 = Shared::default();
        let mut ev2 = Evaluator::new(false, Box::new(out2.clone()), Box::new(err2.clone()));
        for (k, &text) in inputs[..3].iter().enumerate() {
            ev2.run_source(text, alloc::format!("f{k}").as_bytes());
        }
        assert_eq!(*out.0.borrow(), *out2.0.borrow());
        assert_eq!(*err.0.borrow(), *err2.0.borrow());
        assert_eq!(out.0.borrow().as_str(), "1\n2\n1\n");

        // The exit status counts units run outside, and `quit` ends the input.
        let mut run = InputRun::new(&ev);
        run.record_unmodeled(UnitOutcome::Completed);
        assert_eq!(run.summary(), RunSummary::default());
        run.record_unmodeled(UnitOutcome::Failed);
        assert_eq!(
            run.summary(),
            RunSummary {
                errors: 1,
                quit: false,
                write_failed: false
            }
        );
        run.record_unmodeled(UnitOutcome::Failed);
        assert_eq!(
            run.summary(),
            RunSummary {
                errors: 2,
                quit: false,
                write_failed: false
            }
        );
        run.start_input(b"1\n2\n".to_vec(), b"g".to_vec());
        assert_eq!(run.run_next_unit(&mut ev), Some(UnitOutcome::Completed));
        run.record_unmodeled(UnitOutcome::Quit);
        assert_eq!(run.run_next_unit(&mut ev), None);
        let mut run = InputRun::new(&ev);
        run.record_unmodeled(UnitOutcome::Quit);
        assert_eq!(
            run.summary(),
            RunSummary {
                errors: 0,
                quit: true,
                write_failed: false
            }
        );
        run.start_input(b"1\n".to_vec(), b"h".to_vec());
        assert_eq!(run.run_next_unit(&mut ev), None);
        assert_eq!(run.finish(&mut ev, b""), 0);
    }

    /// Runs `inputs` through one `InputRun` (each as a whole text, or line by line), and returns
    /// the outcomes, the output, the diagnostics, the summary and the exit status.
    fn run_inputs_with(
        inputs: &[&[u8]],
        by_lines: bool,
    ) -> (Vec<UnitOutcome>, String, String, RunSummary, i32) {
        let out = Shared::default();
        let err = Shared::default();
        let mut ev = Evaluator::new(false, Box::new(out.clone()), Box::new(err.clone()));
        ev.configure(DEFAULT_MAX_DEPTH, DEFAULT_MAX_DEPTH, ExtensionPolicy::Allow);
        let mut run = InputRun::new(&ev);
        let mut outcomes = Vec::new();
        for &text in inputs {
            if run.is_quit() {
                break;
            }
            if by_lines {
                run.start_line_input(STDIN_SOURCE.to_vec());
                for line in text.split_inclusive(|&b| b == b'\n') {
                    if let Some(outcome) = run.run_line(&mut ev, line) {
                        outcomes.push(outcome);
                    }
                }
            } else {
                run.start_input(text.to_vec(), STDIN_SOURCE.to_vec());
            }
            while let Some(outcome) = run.run_next_unit(&mut ev) {
                outcomes.push(outcome);
            }
            assert_eq!(run.run_next_unit(&mut ev), None);
        }
        let summary = run.summary();
        let status = run.finish(&mut ev, b"");
        let out = out.0.borrow().clone();
        let err = err.0.borrow().clone();
        (outcomes, out, err, summary, status)
    }

    #[test]
    fn a_line_input_runs_as_its_text() {
        // Given line by line, an input runs as the whole text does.
        let cases: [&[&[u8]]; 9] = [
            &[b"1 + 2\nif (1) {\n  3\n}\n"],
            &[b"1/0\n@\nsqrt(-1)\n"],
            &[b"x = 1 + \\\n2\nx\n/* a\ncomment */ 4\n\"a\nstring\"\n"],
            &[b"5\n6"],
            &[b"7\nquit\n8\n", b"9\n"],
            &[b"1\n{ 2\n"],
            &[b"a = 3\n", b"a\ndefine f(x) {\n return x * 2\n}\nf(a)\n"],
            &[b""],
            &[b"\xff\n\"\xc3\xa9\"\n"],
        ];
        for inputs in cases {
            let whole = run_inputs_with(inputs, false);
            let lines = run_inputs_with(inputs, true);
            assert_eq!(whole, lines, "{inputs:?}");
        }
        let (_, out, err, summary, status) = run_inputs_with(&[b"7\nquit\n8\n", b"9\n"], true);
        assert_eq!((out.as_str(), err.as_str()), ("7\n", ""));
        assert_eq!(
            summary,
            RunSummary {
                errors: 0,
                quit: true,
                write_failed: false
            }
        );
        assert_eq!(status, 0);

        // A line input takes lines only until its end, `quit`, or another input.
        let out = Shared::default();
        let mut ev = Evaluator::new(false, Box::new(out.clone()), Box::new(Shared::default()));
        let mut run = InputRun::new(&ev);
        assert_eq!(run.run_line(&mut ev, b"1\n"), None);
        run.start_input(b"2\n".to_vec(), b"f".to_vec());
        assert_eq!(run.run_line(&mut ev, b"3\n"), None);
        assert_eq!(run.run_next_unit(&mut ev), Some(UnitOutcome::Completed));
        assert_eq!(run.run_next_unit(&mut ev), None);
        run.start_line_input(STDIN_SOURCE.to_vec());
        assert_eq!(run.run_line(&mut ev, b"{ 4\n"), None);
        assert_eq!(run.run_line(&mut ev, b"}\n"), Some(UnitOutcome::Completed));
        // A line without its newline, then more lines: not a line input's text, but no panic.
        assert_eq!(run.run_line(&mut ev, b"5"), Some(UnitOutcome::Completed));
        assert_eq!(
            run.run_line(&mut ev, b"6\n7\n"),
            Some(UnitOutcome::Completed)
        );
        assert_eq!(run.run_next_unit(&mut ev), None);
        assert_eq!(run.run_line(&mut ev, b"8\n"), None);
        assert_eq!(out.0.borrow().as_str(), "2\n4\n5\n6\n7\n");
        assert_eq!(run.finish(&mut ev, b""), 0);
    }

    #[test]
    fn accumulator_debug_shows_its_lines() {
        let mut acc = UnitAccumulator::new();
        assert_eq!(acc.push_line(b"{\n"), None);
        let shown = alloc::format!("{:?}", acc);
        assert!(shown.starts_with("UnitAccumulator {"), "{shown}");
        assert!(
            shown.contains("start_line: 1") && shown.contains("next_line: 2"),
            "{shown}"
        );
    }

    #[cfg(all(not(miri), target_pointer_width = "64"))]
    #[test]
    fn test_accumulator_clone_keeps_the_scan_and_debug_shows_the_lines() {
        let mut acc = UnitAccumulator::new();
        assert_eq!(acc.push_line(b"{\n"), None);
        let mut copy = acc.clone();
        assert_eq!(copy.push_line(b"}\n"), Some((b"{\n}\n".to_vec(), 1)));
        assert_eq!(acc.push_line(b"}\n"), Some((b"{\n}\n".to_vec(), 1)));
        assert_eq!(
            UnitAccumulator::default().push_line(b"1\n"),
            Some((b"1\n".to_vec(), 1))
        );
        assert!(alloc::format!("{:?}", copy).contains("next_line: 3"));
    }

    #[test]
    fn unit_beyond_the_limit_is_rejected_without_being_scanned() {
        use crate::verified_kernels::BC_UNIT_MAX;
        // An open brace and a final continuation would both keep the unit waiting, but the text
        // is over the limit. The rest of these bytes are NUL, illegal characters if ever lexed.
        let mut line = alloc::vec![0u8; BC_UNIT_MAX + 1];
        line[0] = b'{';
        line[BC_UNIT_MAX - 1] = b'\\';
        line[BC_UNIT_MAX] = b'\n';
        let mut acc = UnitAccumulator::new();
        let (unit, first_line) = acc.push_line(&line).expect("a complete unit");
        assert_eq!((unit.len(), first_line), (BC_UNIT_MAX + 1, 1));
        assert!(!acc.is_pending());

        let out = Shared::default();
        let err = Shared::default();
        let mut ev = Evaluator::new(false, Box::new(out.clone()), Box::new(err.clone()));
        assert_eq!(ev.run_unit(&unit, STDIN_SOURCE, 7), UnitOutcome::Failed);
        assert_eq!(out.0.borrow().as_str(), "");
        assert_eq!(
            err.0.borrow().as_str(),
            "(standard_in) 7: input unit too long\n"
        );
    }

    #[test]
    fn nesting_beyond_max_depth_is_an_error_not_an_overflow() {
        let rep = |s: &str, n: usize| s.repeat(n);
        let max = DEFAULT_MAX_DEPTH;
        // Each statement nests 3 levels before its expression (statement, expression, operand)
        // and a call nests 2 more, so these are the largest inputs within the limit.
        let max_parens = max - 3;
        let max_calls = max / 2 - 3;
        let recursion = |n: usize| {
            alloc::format!(
                "define f(n) {{\nif (n == 0) return (0)\nreturn (f(n - 1))\n}}\nf({n})\n"
            )
        };
        let cases = [
            (
                alloc::format!("{}1{}\n", rep("(", max_parens), rep(")", max_parens)),
                "1\n",
                "",
            ),
            (
                alloc::format!(
                    "{}1{}\n",
                    rep("(", max_parens + 1),
                    rep(")", max_parens + 1)
                ),
                "",
                "(standard_in) 1: nesting too deep\n",
            ),
            // A left-associative chain grows the tree without recursion in the parser.
            (
                alloc::format!("1{}\n", rep("+1", max_parens)),
                &alloc::format!("{}\n", max_parens + 1),
                "",
            ),
            (
                alloc::format!("1{}\n", rep("+1", max_parens + 1)),
                "",
                "(standard_in) 1: nesting too deep\n",
            ),
            (
                alloc::format!("{}1{}\n", rep("{", max_parens), rep("}", max_parens)),
                "1\n",
                "",
            ),
            (
                alloc::format!("{}1\n", rep("if (1) ", max_parens + 1)),
                "",
                "(standard_in) 1: nesting too deep\n",
            ),
            (recursion(max_calls), "0\n", ""),
            (
                recursion(max_calls + 1),
                "",
                "Runtime error (func=f): nesting too deep\n",
            ),
        ];
        for (text, out, err) in &cases {
            let (summary, actual_out, actual_err) = run(text);
            assert_eq!(
                (actual_out.as_str(), actual_err.as_str()),
                (*out, *err),
                "{text}"
            );
            assert_eq!(summary.errors, usize::from(!err.is_empty()));
        }

        // After an error the next unit starts at depth 0 again.
        let (_, out, _) = run(&alloc::format!("{}\n2\n", recursion(max_calls + 1)));
        assert_eq!(out, "2\n");
    }

    #[test]
    fn accumulator_groups_continuations_and_blocks() {
        let mut acc = UnitAccumulator::new();
        assert!(!acc.is_pending());
        assert_eq!(acc.push_line(b"1 + \\\n"), None);
        assert_eq!(
            acc.push_line(b"2\n"),
            Some(("1 + \\\n2\n".as_bytes().to_vec(), 1))
        );
        assert_eq!(acc.push_line(b"{\n"), None);
        assert!(acc.is_pending());
        assert_eq!(acc.push_line(b"3\n"), None);
        assert_eq!(
            acc.push_line(b"}\n"),
            Some(("{\n3\n}\n".as_bytes().to_vec(), 3))
        );
        assert!(!acc.is_pending());
        assert_eq!(acc.push_line(b"4"), Some(("4".as_bytes().to_vec(), 6)));
        assert_eq!(acc.finish(), None);

        assert_eq!(acc.push_line(b"/* open\n"), None);
        acc.clear();
        assert_eq!(acc.finish(), None);
    }

    #[test]
    fn register_getters_reflect_assignments() {
        let mut ev = Evaluator::new(
            false,
            Box::new(Shared::default()),
            Box::new(Shared::default()),
        );
        assert_eq!((ev.scale(), ev.ibase(), ev.obase()), (0, 10, 10));
        ev.run_source(b"scale = 5; obase = 8; ibase = 3\n", STDIN_SOURCE);
        assert_eq!((ev.scale(), ev.ibase(), ev.obase()), (5, 3, 8));
        ev.set_scale(usize::MAX);
        assert_eq!(ev.scale(), crate::verified_kernels::BC_SCALE_MAX);
    }

    #[test]
    fn errors_discard_only_the_rest_of_their_unit() {
        let (summary, out, err) = run("1/0; 5\n7\n");
        assert_eq!(
            summary,
            RunSummary {
                errors: 1,
                quit: false,
                write_failed: false
            }
        );
        assert_eq!(out, "7\n");
        assert_eq!(err, "Runtime error (func=(main)): Divide by zero\n");
    }

    #[test]
    fn syntax_errors_report_the_line_within_the_source() {
        let (summary, out, err) = run("1\n2\n3 +\n4\n");
        assert_eq!(summary.errors, 1);
        assert_eq!(out, "1\n2\n4\n");
        assert_eq!(err, "(standard_in) 4: syntax error\n");
    }

    #[test]
    fn incomplete_unit_at_end_of_input_is_reported() {
        let (summary, out, err) = run("1\n{ 2\n");
        assert_eq!(summary.errors, 1);
        assert_eq!(out, "1\n");
        assert_eq!(err, "(standard_in) 3: syntax error\n");
    }

    #[test]
    fn runtime_errors_name_the_innermost_function() {
        let (_, _, err) = run("define g() { return (1/0) }\ndefine f() { return (g()) }\nf()\n");
        assert_eq!(err, "Runtime error (func=g): Divide by zero\n");
    }

    #[test]
    fn quit_stops_processing_without_running_its_unit() {
        let (summary, out, err) = run("1\n2; quit\n3\n");
        assert_eq!(
            summary,
            RunSummary {
                errors: 0,
                quit: true,
                write_failed: false
            }
        );
        assert_eq!(out, "1\n");
        assert_eq!(err, "");
    }

    /// Runs `text` on an evaluator prepared by `setup`, with the math library if `math`.
    fn run_on(
        text: &str,
        math: bool,
        setup: impl FnOnce(&mut Evaluator),
    ) -> (RunSummary, String, String) {
        let out = Shared::default();
        let err = Shared::default();
        let mut ev = Evaluator::new(math, Box::new(out.clone()), Box::new(err.clone()));
        setup(&mut ev);
        let summary = ev.run_source(text.as_bytes(), STDIN_SOURCE);
        let out = out.0.borrow().clone();
        let err = err.0.borrow().clone();
        (summary, out, err)
    }

    /// Cutting a valid program after any of its tokens and adding an illegal character gives
    /// exactly that lexical error: the parser passes it on from wherever it reads the next
    /// token, and nothing of the prefix is an error.
    #[test]
    fn lexical_error_after_any_token_is_reported_as_itself() {
        let program: &[&str] = &[
            "define", "f", "(", "a", ",", "b", "[", "]", ",", "c", ")", "{", "\n", //
            "auto", "x", ",", "y", "[", "]", "\n", //
            "x", "=", "a", ";", "y", "[", "0", "]", "=", "c", ";", "++", "x", ";", "--", "y", "[",
            "0", "]", ";", "x", "++", ";", "y", "[", "0", "]", "--", "\n", //
            "x", "+=", "b", "[", "1", "]", "*", "-", "2", "^", "2", "%", "3", "/", "1", "-", "(",
            "1", ")", "\n", //
            "if", "(", "x", "<=", "1", ")", "x", "=", "1", "\n", //
            "while", "(", "x", ">", "9", ")", "break", "\n", //
            "for", "(", "x", "=", "0", ";", "x", "!=", "1", ";", "x", "++", ")", "{", "}", "\n",
            "return", "(", "sqrt", "(", "x", ")", "+", "length", "(", "x", ")", "+", "scale", "(",
            "x", ")", "+", "g", "(", ")", ")", "\n", //
            "}", "\n", //
            "define", "g", "(", ")", "{", "\n", "return", "\n", "return", "(", ")", "\n", "}",
            "\n", //
            "b", "[", "1", "]", "=", "1", ";", "z", "=", "f", "(", "1", ",", "b", "[", "]", ",",
            "2", ")", ";", "ibase", "=", "A", ";", "obase", ";", "scale", ";", "\"s\"", "\n",
        ];
        let (summary, _, err) = run(&alloc::format!("{}\n", program.join(" ")));
        assert_eq!((summary.errors, err.as_str()), (0, ""));
        for k in 0..=program.len() {
            let prefix = program[..k].join(" ");
            let line = 1 + program[..k].iter().filter(|t| **t == "\n").count();
            let (_, _, err) = run(&alloc::format!("{prefix} @\n"));
            assert_eq!(
                err,
                alloc::format!("(standard_in) {line}: illegal character: @\n"),
                "after {prefix:?}"
            );
        }
    }

    /// For every limit on the levels evaluated at once, a program with statements and calls
    /// nested in each other either runs to the end or stops at the limit, and a larger limit
    /// never stops it earlier.
    #[test]
    fn every_evaluation_limit_stops_cleanly_or_completes() {
        let program = "define f(n) {\nauto i\nif (n > 0) {\nfor (i = 0; i < 1; i++) {\n\
                       while (0) { }\nif (f(n - 1) == 0) { x = x + 1 }\n}\n}\nreturn (0)\n}\n\
                       f(3)\nx\n";
        let mut completed = false;
        for k in 1..=48 {
            let (summary, out, err) = run_on(program, false, |ev| ev.max_eval_depth = k);
            if summary.errors == 0 {
                assert_eq!((out.as_str(), err.as_str()), ("0\n3\n", ""), "k = {k}");
                completed = true;
            } else {
                // Under a small enough limit the last line, `x`, fails as well.
                assert!(
                    !completed,
                    "k = {k}: stopped after a smaller limit completed"
                );
                assert_eq!(summary.errors, err.lines().count(), "k = {k}: {err}");
                assert!(
                    err.lines().all(|l| l.ends_with(": nesting too deep")),
                    "k = {k}: {err}"
                );
            }
        }
        assert!(completed);
    }

    /// For every limit on the depth of the syntax tree, a relational expression with nested
    /// operands either parses or is rejected as too deep.
    #[test]
    fn every_parse_depth_limit_accepts_or_rejects_cleanly() {
        let mut accepted = false;
        for k in 1..=16 {
            let (_, out, err) = run_on("if (((1)) < ((((2))))) 3\n", false, |ev| ev.max_depth = k);
            if err.is_empty() {
                assert_eq!(out, "3\n", "k = {k}");
                accepted = true;
            } else {
                assert!(
                    !accepted,
                    "k = {k}: rejected after a smaller limit accepted"
                );
                assert_eq!(err, "(standard_in) 1: nesting too deep\n", "k = {k}");
            }
        }
        assert!(accepted);
    }

    #[test]
    fn runtime_diagnostics_of_less_common_errors() {
        let cases: &[(&str, &str, &str)] = &[
            (
                "define f(a[]) {\nreturn (0)\n}\nf(1)\n",
                "",
                "Runtime error (func=(main)): Parameter type mismatch parameter a.\n",
            ),
            (
                "define f(a) {\nreturn (0)\n}\nf(b[])\n",
                "",
                "Runtime error (func=(main)): Parameter type mismatch parameter a.\n",
            ),
            // A subscript computed by a call is evaluated on the machine, not the fast path.
            (
                "define f() {\nreturn (-1)\n}\na[f()]++\n",
                "",
                "Runtime error (func=(main)): Array a subscript out of bounds.\n",
            ),
            (
                "for (x = 1/0; x < 1; x++) 5\n",
                "",
                "Runtime error (func=(main)): Divide by zero\n",
            ),
            (
                "for (x = 0; 1/0; x++) 5\n",
                "",
                "Runtime error (func=(main)): Divide by zero\n",
            ),
            (
                "for (x = 0; x < 1; x = 1/0) 5\n",
                "5\n",
                "Runtime error (func=(main)): Divide by zero\n",
            ),
            (
                "define f() {\nibase = 99\nreturn (ibase)\n}\nf()\n",
                "16\n",
                "Runtime warning (func=f): ibase too large, set to 16\n",
            ),
            (
                "scale = 2; .1 ^ 2000000000\n",
                "",
                "Runtime error (func=(main)): scale too large\n",
            ),
        ];
        for (text, out, err) in cases {
            let (_, actual_out, actual_err) = run(text);
            assert_eq!(
                (actual_out.as_str(), actual_err.as_str()),
                (*out, *err),
                "{text}"
            );
        }
        let (_, out, err) = run_on("j(1, 10000000000)\n", true, |_| {});
        assert_eq!(
            (out.as_str(), err.as_str()),
            ("", "Runtime error (func=(main)): argument too large\n")
        );
    }

    #[test]
    fn diagnostic_stream_flushes_its_writer() {
        let (_, _, _) = run_on("", false, |ev| {
            assert_eq!(ev.stderr_writer().flush(), Ok(()));
        });
    }
}
