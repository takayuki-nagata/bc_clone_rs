// SPDX-License-Identifier: MIT

//! The serial REPL of the embedded targets (`bc_core::SerialRepl`, which the Zephyr application
//! and the M5Stamp C3 use), as a function of the bytes typed at the console
//! (`docs/COMPATIBILITY.md` §3.1, "The serial REPLs of the embedded targets"). These are
//! `spec fn`s only: the oracle does not run the REPL.
//!
//! The REPL edits the line being typed (erase, cancel, a longest line, control characters
//! ignored), groups the lines into units as standard input does (`split_units_from`, one line at
//! a time), runs each unit with the specification's `run_unit`, and writes its echo and prompts
//! to the terminal. Two choices are not those of `run`: Ctrl-C discards the line and the lines
//! of an unfinished unit, which still count for line numbers, and with `quit_ends` false (the
//! M5Stamp C3) `quit` ends only its unit. Without these, a session is meant to be standard input
//! given as the lines typed; that is not proved here.

use crate::eval::EState;
use crate::lexer::*;
use crate::top::*;
use vstd::prelude::*;

verus! {

/// The settings of a serial REPL: whether `quit` ends it (Zephyr) or only its unit (M5Stamp
/// C3), the longest line, and the line count at which line numbers stop growing (`usize::MAX`
/// of the target).
pub struct SerialCfg {
    pub quit_ends: bool,
    pub max_line: u64,
    pub line_cap: u64,
}

/// The editor's state: the line being typed, the lines of an unfinished unit (`buf`, with the
/// number `start` of its first line), the number `next` of the next line, and whether the REPL
/// has ended.
pub struct Editor {
    pub line: Seq<u8>,
    pub buf: Seq<u8>,
    pub start: u64,
    pub next: u64,
    pub ended: bool,
}

/// What a byte typed does (`verified_zephyr_repl_action`).
pub enum Key {
    /// Carriage return or newline: the line is complete.
    Eval,
    /// Backspace or DEL, on a line that is not empty: erase its last byte.
    Erase,
    /// Ctrl-C: discard the line and the unfinished unit.
    Cancel,
    /// A printable ASCII byte, on a line shorter than the longest: append it.
    Append,
    /// Anything else.
    Ignore,
}

/// What `b` does on a line of `len` bytes, with lines of at most `max` bytes.
pub open spec fn key(b: u8, len: int, max: int) -> Key {
    if b == 13u8 || b == 10u8 {
        Key::Eval
    } else if (b == 8u8 || b == 127u8) && len > 0 {
        Key::Erase
    } else if b == 3u8 {
        Key::Cancel
    } else if 32u8 <= b && b <= 126u8 && len < max {
        Key::Append
    } else {
        Key::Ignore
    }
}

/// The editor at the start: no line, no unit, line 1.
pub open spec fn editor_start() -> Editor {
    Editor { line: seq![], buf: seq![], start: 1u64, next: 1u64, ended: false }
}

/// One line given to the unfinished unit: a step of `split_units_from` (with `cfg.line_cap` as
/// the line count's limit). Returns the editor and the unit the line completes, if any.
pub open spec fn line_push(cfg: SerialCfg, ed: Editor, line: Seq<u8>) -> (Editor, Option<Unit>) {
    let b2 = ed.buf + line;
    let start2 = if ed.buf.len() == 0 { ed.next } else { ed.start };
    let ends_nl = line.len() > 0 && line[line.len() - 1] == 10u8;
    let next2 = if ends_nl && ed.next < cfg.line_cap { (ed.next + 1) as u64 } else { ed.next };
    if unit_pending(b2) {
        (Editor { buf: b2, start: start2, next: next2, ..ed }, None)
    } else {
        (Editor { buf: seq![], start: start2, next: next2, ..ed }, Some(Unit { text: b2, line: start2 }))
    }
}

/// What `b` does to the editor `ed`.
pub open spec fn ed_key(cfg: SerialCfg, ed: Editor, b: u8) -> Key {
    key(b, ed.line.len() as int, cfg.max_line as int)
}

/// The unit that `b` completes, if any: a newline ends the line, which goes to the unfinished
/// unit with a newline.
pub open spec fn ed_unit(cfg: SerialCfg, ed: Editor, b: u8) -> Option<Unit> {
    if !ed.ended && ed_key(cfg, ed, b) is Eval {
        line_push(cfg, ed, ed.line.push(10u8)).1
    } else {
        None
    }
}

/// The editor after `b`; `quit` says whether the unit it completes, if any, read `quit`.
pub open spec fn ed_feed(cfg: SerialCfg, ed: Editor, b: u8, quit: bool) -> Editor {
    if ed.ended {
        ed
    } else {
        match ed_key(cfg, ed, b) {
            Key::Eval => {
                let p = line_push(cfg, ed, ed.line.push(10u8));
                Editor { line: seq![], ended: cfg.quit_ends && p.1 is Some && quit, ..p.0 }
            },
            Key::Erase => Editor { line: ed.line.drop_last(), ..ed },
            Key::Cancel => Editor { line: seq![], buf: seq![], ..ed },
            Key::Append => Editor { line: ed.line.push(b), ..ed },
            Key::Ignore => ed,
        }
    }
}

/// `\r\n`.
pub open spec fn crlf() -> Seq<u8> {
    seq![13u8, 10]
}

/// The echo of an erased byte, `\x08 \x08`.
pub open spec fn erase_echo() -> Seq<u8> {
    seq![8u8, 32, 8]
}

/// The echo of Ctrl-C, `^C\r\nbc> `.
pub open spec fn cancel_echo() -> Seq<u8> {
    seq![94u8, 67, 13, 10, 98, 99, 62, 32]
}

/// The prompt for a new unit, `bc> `.
pub open spec fn main_prompt() -> Seq<u8> {
    seq![98u8, 99, 62, 32]
}

/// The prompt for a line of an unfinished unit, `... `.
pub open spec fn more_prompt() -> Seq<u8> {
    seq![46u8, 46, 46, 32]
}

/// What the terminal shows when `b` is typed on `ed`, before a completed line is evaluated.
pub open spec fn echo(cfg: SerialCfg, ed: Editor, b: u8) -> Seq<u8> {
    if ed.ended {
        seq![]
    } else {
        match ed_key(cfg, ed, b) {
            Key::Eval => crlf(),
            Key::Erase => erase_echo(),
            Key::Cancel => cancel_echo(),
            Key::Append => seq![b],
            Key::Ignore => seq![],
        }
    }
}

/// The prompt after a completed line, on the editor `ed` after it: none once the REPL has ended.
pub open spec fn prompt(ed: Editor) -> Seq<u8> {
    if ed.ended {
        seq![]
    } else if ed.buf.len() == 0 {
        main_prompt()
    } else {
        more_prompt()
    }
}

/// The name of the REPL's input in diagnostics, `(standard_in)`.
pub open spec fn serial_source() -> Seq<u8> {
    seq![40u8, 115, 116, 97, 110, 100, 97, 114, 100, 95, 105, 110, 41]
}

/// A serial REPL: the editor, the run of its units, and what it has written to the terminal
/// (after its greeting, which ends with the first prompt).
pub struct Serial {
    pub ed: Editor,
    pub rs: RunState,
    pub term: Seq<u8>,
}

/// A serial REPL with the evaluator `st`.
pub open spec fn serial_start(st: EState) -> Serial {
    Serial {
        ed: editor_start(),
        rs: RunState { st: st, errors: 0u64, quit: false, write_failed: false, not_modeled: false },
        term: seq![],
    }
}

/// The run after a unit that ended in `rs`: a failed write ends only its unit, and so does `quit`
/// unless it ends the REPL.
pub open spec fn unit_end(cfg: SerialCfg, rs: RunState) -> RunState {
    if rs.write_failed || (rs.quit && !cfg.quit_ends) { RunState { quit: false, write_failed: false, ..rs } } else { rs }
}

/// The serial REPL after `b` is typed. The unit a line completes runs with `run_unit`; with
/// `quit_ends` false, `quit` ends only that unit; so does a failed write, always.
pub open spec fn serial_feed(opts: Options, cfg: SerialCfg, s: Serial, b: u8) -> Serial {
    let rs2 = match ed_unit(cfg, s.ed, b) {
        Some(u) => run_unit(opts, s.rs, serial_source(), u),
        None => s.rs,
    };
    let ed2 = ed_feed(cfg, s.ed, b, rs2.quit && !rs2.write_failed);
    let rs3 = unit_end(cfg, rs2);
    let shown = if !s.ed.ended && ed_key(cfg, s.ed, b) is Eval { prompt(ed2) } else { seq![] };
    Serial { ed: ed2, rs: rs3, term: s.term + echo(cfg, s.ed, b) + shown }
}

/// The serial REPL after the bytes `t` are typed.
pub open spec fn serial_run(opts: Options, cfg: SerialCfg, s: Serial, t: Seq<u8>) -> Serial
    decreases t.len()
{
    if t.len() == 0 { s } else { serial_run(opts, cfg, serial_feed(opts, cfg, s, t[0]), t.drop_first()) }
}

} // verus!
