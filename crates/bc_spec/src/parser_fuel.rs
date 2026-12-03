// SPDX-License-Identifier: MIT

//! The parser finishes within its fuel: `parse_unit` of the tokens of a unit of at most
//! `BC_UNIT_MAX` (10^9) bytes never runs out of fuel ([`lemma_parse_unit_fuel`]), so the
//! `out_of_fuel` branch of `top::run_parse_result` is never taken for such a unit.
//!
//! Every parsing function passes `fuel - 1` both to the functions it calls and to its own
//! continuation, so the fuel bounds the depth of the call tree. The calls a function makes
//! before it consumes a token form an acyclic graph, which gives each function a level `c`
//! (from 1 for the functions that consume a token first to 12 for `p_program`), and every loop
//! consumes a token per round. With `need(toks, st, c) = 16 * (toks.len() - st.cur) + c`, each
//! lemma below shows that a function given at least its `need` does not run out of fuel and,
//! when it succeeds, leaves `cur` within the tokens (and past at least one of them, for the
//! functions that always consume one). Only `p_input_item` consumes the final `Eof`.

use crate::lexer::*;
use crate::lexer_lemmas::*;
use crate::parser::*;
use vstd::prelude::*;

verus! {

/// The tokens of a unit as `tokenize` gives them for at most 10^9 bytes.
#[verifier::opaque]
pub open spec fn ptoks(toks: Seq<Token>) -> bool {
    toks_shape(toks) && toks.len() < 0x7000_0000
}

/// The fuel that suffices for a function of level `c` at `st`.
pub open spec fn need(toks: Seq<Token>, st: PState, c: int) -> int {
    16 * (toks.len() - st.cur) + c
}

/// `r` did not run out of fuel, and if it succeeded, it stayed within the tokens, past at least
/// one of them if `strict`.
pub open spec fn adv(toks: Seq<Token>, st: PState, r: PR, strict: bool) -> bool {
    &&& !r.err.out_of_fuel
    &&& r.ok ==> st.cur <= r.st.cur && r.st.cur < toks.len()
    &&& (r.ok && strict) ==> st.cur < r.st.cur
}

// ---------------------------------------------------------------------------------------------
// Tokens
// ---------------------------------------------------------------------------------------------

pub proof fn lemma_ptoks_last(toks: Seq<Token>, st: PState)
    requires
        ptoks(toks),
    ensures
        toks.len() > 0,
        st.cur == toks.len() ==> cur_tok(toks, st) == toks.last(),
{
    reveal(ptoks);
}

/// `eat` moves to the next token; only the final `Eof` takes it past the last one.
pub proof fn lemma_eat(toks: Seq<Token>, st: PState, kind: Tok)
    requires
        ptoks(toks),
        st.cur < toks.len(),
    ensures
        !eat(toks, st, kind).err.out_of_fuel,
        eat(toks, st, kind).ok ==> eat(toks, st, kind).st.cur == st.cur + 1,
        eat(toks, st, kind).ok ==> eat(toks, st, kind).st.cur < toks.len() || (kind is Eof && toks.last().kind is Eof),
{
    reveal(ptoks);
    let t = cur_tok(toks, st);
    assert(t == toks[st.cur as int]);
    if t.kind == kind {
        if st.cur + 1 < toks.len() {
            assert(tok_good(toks[st.cur as int]));
        } else {
            assert(t == toks.last());
            assert(token_at(toks, (st.cur + 1) as usize) == toks.last());
        }
    }
}

pub proof fn lemma_eat_name(toks: Seq<Token>, cfg: PCfg, st: PState)
    requires
        ptoks(toks),
        st.cur < toks.len(),
    ensures
        !eat_name(toks, cfg, st).err.out_of_fuel,
        eat_name(toks, cfg, st).ok ==> eat_name(toks, cfg, st).st.cur == st.cur + 1 && eat_name(toks, cfg, st).st.cur < toks.len(),
{
    lemma_eat(toks, st, Tok::Letter);
}

// ---------------------------------------------------------------------------------------------
// Functions without fuel
// ---------------------------------------------------------------------------------------------

pub proof fn lemma_p_string_stmt(toks: Seq<Token>, st: PState)
    requires
        ptoks(toks),
        st.cur < toks.len(),
    ensures
        adv(toks, st, p_string_stmt(toks, st), true),
{
    lemma_eat(toks, st, Tok::Str);
}

pub proof fn lemma_p_break_stmt(toks: Seq<Token>, st: PState)
    requires
        ptoks(toks),
        st.cur < toks.len(),
    ensures
        adv(toks, st, p_break_stmt(toks, st), true),
{
    lemma_eat(toks, st, Tok::Break);
}

pub proof fn lemma_p_block_end(toks: Seq<Token>, st: PState, list: Seq<usize>)
    requires
        ptoks(toks),
        st.cur < toks.len(),
    ensures
        adv(toks, st, p_block_end(toks, st, list), true),
{
    lemma_eat(toks, st, Tok::Rbrace);
}

pub proof fn lemma_p_reg(toks: Seq<Token>, st: PState, t: Token)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        !(t.kind is Eof),
    ensures
        adv(toks, st, p_reg(toks, st, t), true),
{
    lemma_eat(toks, st, t.kind);
}

// ---------------------------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------------------------

/// `p_program` finishes; at `cur == toks.len()` the current token is the final `Eof`.
pub proof fn lemma_p_program(toks: Seq<Token>, cfg: PCfg, st: PState, acc: Seq<usize>, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len() || (st.cur == toks.len() && toks.last().kind is Eof),
        fuel as int >= need(toks, st, 12),
    ensures
        !p_program(toks, cfg, st, acc, fuel).err.out_of_fuel,
    decreases fuel
{
    lemma_ptoks_last(toks, st);
    if fuel > 0 && !(cur_tok(toks, st).kind is Eof) {
        lemma_p_input_item(toks, cfg, st, (fuel - 1) as u64);
        let r = p_input_item(toks, cfg, st, (fuel - 1) as u64);
        if r.ok {
            if r.flag {
                lemma_p_program(toks, cfg, r.st, acc.push(r.node), (fuel - 1) as u64);
            } else {
                lemma_p_program(toks, cfg, r.st, acc, (fuel - 1) as u64);
            }
        }
    }
}

/// `p_input_item` consumes a token, possibly the final `Eof`.
pub proof fn lemma_p_input_item(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 11),
    ensures
        !p_input_item(toks, cfg, st, fuel).err.out_of_fuel,
        p_input_item(toks, cfg, st, fuel).ok ==> st.cur < p_input_item(toks, cfg, st, fuel).st.cur,
        p_input_item(toks, cfg, st, fuel).ok ==> p_input_item(toks, cfg, st, fuel).st.cur < toks.len()
            || (p_input_item(toks, cfg, st, fuel).st.cur == toks.len() && toks.last().kind is Eof),
    decreases fuel
{
    if cur_tok(toks, st).kind is Define {
        lemma_p_function(toks, cfg, st, (fuel - 1) as u64);
    } else {
        lemma_p_semicolon_list(toks, cfg, st, seq![], (fuel - 1) as u64);
        let r = p_semicolon_list(toks, cfg, st, seq![], (fuel - 1) as u64);
        if r.ok {
            if cur_tok(toks, r.st).kind is Newline {
                lemma_eat(toks, r.st, Tok::Newline);
            } else {
                lemma_eat(toks, r.st, Tok::Eof);
            }
        }
    }
}

pub proof fn lemma_p_semicolon_list(toks: Seq<Token>, cfg: PCfg, st: PState, acc: Seq<usize>, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 10),
    ensures
        adv(toks, st, p_semicolon_list(toks, cfg, st, acc, fuel), false),
    decreases fuel
{
    let k = cur_tok(toks, st).kind;
    if k is Newline || k is Eof || k is Rbrace {
    } else if k is Semicolon {
        lemma_eat(toks, st, Tok::Semicolon);
        let e = eat(toks, st, Tok::Semicolon);
        if e.ok {
            lemma_p_semicolon_list(toks, cfg, e.st, acc, (fuel - 1) as u64);
        }
    } else {
        lemma_p_statement(toks, cfg, st, (fuel - 1) as u64);
        let r = p_statement(toks, cfg, st, (fuel - 1) as u64);
        if r.ok && cur_tok(toks, r.st).kind is Semicolon {
            lemma_eat(toks, r.st, Tok::Semicolon);
            let e = eat(toks, r.st, Tok::Semicolon);
            if e.ok {
                lemma_p_semicolon_list(toks, cfg, e.st, acc.push(r.node), (fuel - 1) as u64);
            }
        }
    }
}

pub proof fn lemma_p_skip_newlines(toks: Seq<Token>, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_skip_newlines(toks, st, fuel), false),
    decreases fuel
{
    if cur_tok(toks, st).kind is Newline {
        lemma_eat(toks, st, Tok::Newline);
        let e = eat(toks, st, Tok::Newline);
        if e.ok {
            lemma_p_skip_newlines(toks, e.st, (fuel - 1) as u64);
        }
    }
}

pub proof fn lemma_p_statement_list(toks: Seq<Token>, cfg: PCfg, st: PState, acc: Seq<usize>, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 10),
    ensures
        adv(toks, st, p_statement_list(toks, cfg, st, acc, fuel), false),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    lemma_p_skip_newlines(toks, st, f);
    let s = p_skip_newlines(toks, st, f);
    if s.ok {
        let k = cur_tok(toks, s.st).kind;
        if !(k is Eof || k is Rbrace) {
            lemma_p_statement(toks, cfg, s.st, f);
            let r = p_statement(toks, cfg, s.st, f);
            if r.ok {
                let nk = cur_tok(toks, r.st).kind;
                if nk is Semicolon {
                    lemma_eat(toks, r.st, Tok::Semicolon);
                    let e = eat(toks, r.st, Tok::Semicolon);
                    if e.ok {
                        lemma_p_statement_list(toks, cfg, e.st, acc.push(r.node), f);
                    }
                } else if nk is Newline {
                    lemma_eat(toks, r.st, Tok::Newline);
                    let e = eat(toks, r.st, Tok::Newline);
                    if e.ok {
                        lemma_p_statement_list(toks, cfg, e.st, acc.push(r.node), f);
                    }
                }
            }
        }
    }
}

pub proof fn lemma_p_statement(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 9),
    ensures
        adv(toks, st, p_statement(toks, cfg, st, fuel), true),
    decreases fuel
{
    if within(st.depth, 1u64, cfg.max_depth) {
        lemma_p_statement_inner(toks, cfg, st_set_depth(st, (st.depth + 1) as u64), (fuel - 1) as u64);
    }
}

pub proof fn lemma_p_loop_body(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 10),
    ensures
        adv(toks, st, p_loop_body(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_p_statement(toks, cfg, st_set_loop(st, inc(st.loop_depth), st.in_function), (fuel - 1) as u64);
}

pub proof fn lemma_p_statement_inner(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 8),
    ensures
        adv(toks, st, p_statement_inner(toks, cfg, st, fuel), true),
    decreases fuel
{
    let k = cur_tok(toks, st).kind;
    let f = (fuel - 1) as u64;
    if k is Str {
        lemma_p_string_stmt(toks, st);
    } else if k is Break {
        lemma_p_break_stmt(toks, st);
    } else if k is Quit {
    } else if k is Return {
        lemma_p_return_stmt(toks, cfg, st, f);
    } else if k is For {
        lemma_p_for(toks, cfg, st, f);
    } else if k is If {
        lemma_p_if(toks, cfg, st, f);
    } else if k is While {
        lemma_p_while(toks, cfg, st, f);
    } else if k is Lbrace {
        lemma_p_block(toks, cfg, st, f);
    } else {
        lemma_p_expr_stmt(toks, cfg, st, f);
    }
}

pub proof fn lemma_p_return_stmt(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 2),
    ensures
        adv(toks, st, p_return_stmt(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_p_return(toks, cfg, st, (fuel - 1) as u64);
}

pub proof fn lemma_p_block(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_block(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_eat(toks, st, Tok::Lbrace);
    let e = eat(toks, st, Tok::Lbrace);
    if e.ok {
        lemma_p_statement_list(toks, cfg, e.st, seq![], (fuel - 1) as u64);
        let l = p_statement_list(toks, cfg, e.st, seq![], (fuel - 1) as u64);
        if l.ok {
            lemma_p_block_end(toks, l.st, l.list);
        }
    }
}

pub proof fn lemma_p_expr_stmt(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 7),
    ensures
        adv(toks, st, p_expr_stmt(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_p_relational(toks, cfg, st, (fuel - 1) as u64);
}

/// `for ( init ; cond ; post )`, after the parenthesis: the three expressions and the body.
pub proof fn lemma_p_for(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_for(toks, cfg, st, fuel), true),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    lemma_eat(toks, st, Tok::For);
    let e1 = eat(toks, st, Tok::For);
    if e1.ok {
        lemma_eat(toks, e1.st, Tok::Lparen);
        let e2 = eat(toks, e1.st, Tok::Lparen);
        if e2.ok {
            lemma_p_expr_prec(toks, cfg, e2.st, 0i8, f);
            let init = p_expr_prec(toks, cfg, e2.st, 0i8, f);
            if init.ok {
                lemma_eat(toks, init.st, Tok::Semicolon);
                let e3 = eat(toks, init.st, Tok::Semicolon);
                if e3.ok {
                    lemma_p_relational(toks, cfg, e3.st, f);
                    let cond = p_relational(toks, cfg, e3.st, f);
                    if cond.ok {
                        lemma_eat(toks, cond.st, Tok::Semicolon);
                        let e4 = eat(toks, cond.st, Tok::Semicolon);
                        if e4.ok {
                            lemma_p_expr_prec(toks, cfg, e4.st, 0i8, f);
                            let post = p_expr_prec(toks, cfg, e4.st, 0i8, f);
                            if post.ok {
                                lemma_eat(toks, post.st, Tok::Rparen);
                                let e5 = eat(toks, post.st, Tok::Rparen);
                                if e5.ok {
                                    lemma_p_loop_body(toks, cfg, e5.st, f);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// `( relational_expression )` after `if` or `while`.
pub proof fn lemma_p_cond(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        !(cur_tok(toks, st).kind is Eof),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_cond(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_eat(toks, st, cur_tok(toks, st).kind);
    let e1 = eat(toks, st, cur_tok(toks, st).kind);
    if e1.ok {
        lemma_eat(toks, e1.st, Tok::Lparen);
        let e2 = eat(toks, e1.st, Tok::Lparen);
        if e2.ok {
            lemma_p_relational(toks, cfg, e2.st, (fuel - 1) as u64);
            let cond = p_relational(toks, cfg, e2.st, (fuel - 1) as u64);
            if cond.ok {
                lemma_eat(toks, cond.st, Tok::Rparen);
            }
        }
    }
}

pub proof fn lemma_p_if(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        !(cur_tok(toks, st).kind is Eof),
        fuel as int >= need(toks, st, 2),
    ensures
        adv(toks, st, p_if(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_p_cond(toks, cfg, st, (fuel - 1) as u64);
    let c = p_cond(toks, cfg, st, (fuel - 1) as u64);
    if c.ok {
        lemma_p_statement(toks, cfg, c.st, (fuel - 1) as u64);
    }
}

pub proof fn lemma_p_while(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        !(cur_tok(toks, st).kind is Eof),
        fuel as int >= need(toks, st, 2),
    ensures
        adv(toks, st, p_while(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_p_cond(toks, cfg, st, (fuel - 1) as u64);
    let c = p_cond(toks, cfg, st, (fuel - 1) as u64);
    if c.ok {
        lemma_p_loop_body(toks, cfg, c.st, (fuel - 1) as u64);
    }
}

pub proof fn lemma_p_return(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_return(toks, cfg, st, fuel), true),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    lemma_eat(toks, st, Tok::Return);
    let e = eat(toks, st, Tok::Return);
    if e.ok {
        if cur_tok(toks, e.st).kind is Lparen {
            lemma_eat(toks, e.st, Tok::Lparen);
            let e2 = eat(toks, e.st, Tok::Lparen);
            if e2.ok {
                if cur_tok(toks, e2.st).kind is Rparen {
                    lemma_eat(toks, e2.st, Tok::Rparen);
                } else {
                    lemma_p_expr_prec(toks, cfg, e2.st, 0i8, f);
                    let v = p_expr_prec(toks, cfg, e2.st, 0i8, f);
                    if v.ok {
                        lemma_eat(toks, v.st, Tok::Rparen);
                    }
                }
            }
        } else {
            let nk = cur_tok(toks, e.st).kind;
            if !(nk is Newline) && !(nk is Semicolon) && !(nk is Rbrace) && !(nk is Eof) {
                lemma_p_expr_prec(toks, cfg, e.st, 0i8, f);
            }
        }
    }
}

pub proof fn lemma_p_function(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_function(toks, cfg, st, fuel), true),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    lemma_eat(toks, st, Tok::Define);
    let e1 = eat(toks, st, Tok::Define);
    if e1.ok && cur_tok(toks, e1.st).kind is Letter {
        lemma_eat(toks, e1.st, Tok::Letter);
        let e2 = eat(toks, e1.st, Tok::Letter);
        if e2.ok {
            lemma_eat(toks, e2.st, Tok::Lparen);
            let e3 = eat(toks, e2.st, Tok::Lparen);
            if e3.ok {
                let ps = if cur_tok(toks, e3.st).kind is Rparen { pr_params(e3.st, seq![]) } else { p_define_list(toks, cfg, e3.st, seq![], f) };
                if !(cur_tok(toks, e3.st).kind is Rparen) {
                    lemma_p_define_list(toks, cfg, e3.st, seq![], f);
                }
                if ps.ok {
                    lemma_p_function_body(toks, cfg, ps.st, cur_tok(toks, e1.st).text, ps.params, f);
                }
            }
        }
    }
}

pub proof fn lemma_p_function_body(toks: Seq<Token>, cfg: PCfg, st: PState, name: Seq<u8>, params: Seq<Param>, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_function_body(toks, cfg, st, name, params, fuel), true),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    lemma_eat(toks, st, Tok::Rparen);
    let e4 = eat(toks, st, Tok::Rparen);
    if e4.ok {
        lemma_eat(toks, e4.st, Tok::Lbrace);
        let e5 = eat(toks, e4.st, Tok::Lbrace);
        if e5.ok {
            let st6 = if !(cur_tok(toks, e5.st).kind is Newline) { extension(toks, cfg, e5.st, eol_msg()) } else { e5.st };
            let st7 = note_name(toks, cfg, st6, name);
            assert(st7.cur == e5.st.cur);
            lemma_p_skip_newlines(toks, st7, f);
            let s = p_skip_newlines(toks, st7, f);
            if s.ok {
                lemma_p_opt_auto(toks, cfg, s.st, f);
                let au = p_opt_auto(toks, cfg, s.st, f);
                if au.ok {
                    lemma_p_function_stmts(toks, cfg, au.st, name, params, au.params, f);
                }
            }
        }
    }
}

pub proof fn lemma_p_function_stmts(toks: Seq<Token>, cfg: PCfg, st: PState, name: Seq<u8>, params: Seq<Param>, autos: Seq<Param>, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 11),
    ensures
        adv(toks, st, p_function_stmts(toks, cfg, st, name, params, autos, fuel), true),
    decreases fuel
{
    lemma_p_statement_list(toks, cfg, st_set_loop(st, 0u64, true), seq![], (fuel - 1) as u64);
    let body = p_statement_list(toks, cfg, st_set_loop(st, 0u64, true), seq![], (fuel - 1) as u64);
    if body.ok {
        lemma_eat(toks, st_set_loop(body.st, st.loop_depth, st.in_function), Tok::Rbrace);
    }
}

pub proof fn lemma_p_define_list(toks: Seq<Token>, cfg: PCfg, st: PState, acc: Seq<Param>, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_define_list(toks, cfg, st, acc, fuel), true),
    decreases fuel
{
    if cur_tok(toks, st).kind is Letter {
        lemma_eat_name(toks, cfg, st);
        let n = eat_name(toks, cfg, st);
        if n.ok {
            let arr = if cur_tok(toks, n.st).kind is Lbracket {
                let e1 = eat(toks, n.st, Tok::Lbracket);
                if !e1.ok { e1 } else { let e2 = eat(toks, e1.st, Tok::Rbracket); if !e2.ok { e2 } else { pr_node(e2.st, 1usize, 0u64) } }
            } else { pr_node(n.st, 0usize, 0u64) };
            if cur_tok(toks, n.st).kind is Lbracket {
                lemma_eat(toks, n.st, Tok::Lbracket);
                let e1 = eat(toks, n.st, Tok::Lbracket);
                if e1.ok {
                    lemma_eat(toks, e1.st, Tok::Rbracket);
                }
            }
            if arr.ok {
                let acc2 = acc.push(Param { name: n.name, is_array: arr.node == 1 });
                if cur_tok(toks, arr.st).kind is Comma {
                    lemma_eat(toks, arr.st, Tok::Comma);
                    let e = eat(toks, arr.st, Tok::Comma);
                    if e.ok {
                        lemma_p_define_list(toks, cfg, e.st, acc2, (fuel - 1) as u64);
                    }
                }
            }
        }
    }
}

pub proof fn lemma_p_opt_auto(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_opt_auto(toks, cfg, st, fuel), false),
    decreases fuel
{
    if cur_tok(toks, st).kind is Auto {
        lemma_eat(toks, st, Tok::Auto);
        let e = eat(toks, st, Tok::Auto);
        if e.ok {
            lemma_p_define_list(toks, cfg, e.st, seq![], (fuel - 1) as u64);
            let l = p_define_list(toks, cfg, e.st, seq![], (fuel - 1) as u64);
            if l.ok {
                let k = cur_tok(toks, l.st).kind;
                if k is Newline {
                    lemma_eat(toks, l.st, Tok::Newline);
                } else if k is Semicolon {
                    lemma_eat(toks, l.st, Tok::Semicolon);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------------------------

pub proof fn lemma_p_relational(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 6),
    ensures
        adv(toks, st, p_relational(toks, cfg, st, fuel), true),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    lemma_p_expr_prec(toks, cfg, st, 0i8, f);
    let l = p_expr_prec(toks, cfg, st, 0i8, f);
    if l.ok && cur_tok(toks, l.st).kind is RelOp {
        lemma_eat(toks, l.st, Tok::RelOp);
        let e = eat(toks, l.st, Tok::RelOp);
        if e.ok {
            lemma_p_expr_prec(toks, cfg, e.st, 0i8, f);
        }
    }
}

pub proof fn lemma_p_expr_prec(toks: Seq<Token>, cfg: PCfg, st: PState, min_prec: i8, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        min_prec >= 0,
        fuel as int >= need(toks, st, 5),
    ensures
        adv(toks, st, p_expr_prec(toks, cfg, st, min_prec, fuel), true),
    decreases fuel
{
    if within(st.depth, 1u64, cfg.max_depth) {
        let f = (fuel - 1) as u64;
        let st1 = st_set_depth(st, (st.depth + 1) as u64);
        lemma_p_prefix(toks, cfg, st1, f);
        let p = p_prefix(toks, cfg, st1, f);
        if p.ok {
            lemma_p_expr_loop(toks, cfg, p.st, p.node, p.h, min_prec, f);
        }
    }
}

pub proof fn lemma_p_expr_loop(toks: Seq<Token>, cfg: PCfg, st: PState, left: usize, h: u64, min_prec: i8, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        min_prec >= 0,
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_expr_loop(toks, cfg, st, left, h, min_prec, fuel), false),
    decreases fuel
{
    let t = cur_tok(toks, st);
    let info = infix_info(t.kind);
    if info.0 >= min_prec && !info.1 {
        assert(!(t.kind is Eof));
        assert(info.2 >= 0);
        lemma_eat(toks, st, t.kind);
        let e = eat(toks, st, t.kind);
        if e.ok {
            lemma_p_expr_prec(toks, cfg, e.st, info.2, (fuel - 1) as u64);
            let r = p_expr_prec(toks, cfg, e.st, info.2, (fuel - 1) as u64);
            if r.ok {
                let h2 = inc(max_u64(h, r.h));
                if within(r.st.depth, h2, cfg.max_depth) {
                    let n = add_node(r.st, Node::Binary(binop_code(t), left, r.node), h2);
                    lemma_p_expr_loop(toks, cfg, n.st, n.node, h2, min_prec, (fuel - 1) as u64);
                }
            }
        }
    }
}

pub proof fn lemma_p_prefix(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 4),
    ensures
        adv(toks, st, p_prefix(toks, cfg, st, fuel), true),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    let t = cur_tok(toks, st);
    if t.kind is Minus {
        lemma_eat(toks, st, Tok::Minus);
        let e = eat(toks, st, Tok::Minus);
        if e.ok {
            lemma_p_expr_prec(toks, cfg, e.st, 5i8, f);
        }
    } else if t.kind is IncrDecr {
        lemma_eat(toks, st, Tok::IncrDecr);
        let e = eat(toks, st, Tok::IncrDecr);
        if e.ok {
            lemma_p_named(toks, cfg, e.st, f);
        }
    } else {
        lemma_p_primary(toks, cfg, st, f);
    }
}

pub proof fn lemma_p_parenthesized(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_parenthesized(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_eat(toks, st, Tok::Lparen);
    let e = eat(toks, st, Tok::Lparen);
    if e.ok {
        lemma_p_expr_prec(toks, cfg, e.st, 0i8, (fuel - 1) as u64);
        let x = p_expr_prec(toks, cfg, e.st, 0i8, (fuel - 1) as u64);
        if x.ok {
            lemma_eat(toks, x.st, Tok::Rparen);
        }
    }
}

pub proof fn lemma_p_builtin(toks: Seq<Token>, cfg: PCfg, st: PState, which: u8, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        !(cur_tok(toks, st).kind is Eof),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_builtin(toks, cfg, st, which, fuel), true),
    decreases fuel
{
    lemma_eat(toks, st, cur_tok(toks, st).kind);
    let e = eat(toks, st, cur_tok(toks, st).kind);
    if e.ok {
        lemma_p_parenthesized(toks, cfg, e.st, (fuel - 1) as u64);
    }
}

pub proof fn lemma_p_primary(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 3),
    ensures
        adv(toks, st, p_primary(toks, cfg, st, fuel), true),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    let t = cur_tok(toks, st);
    if t.kind is Number {
        lemma_eat(toks, st, Tok::Number);
    } else if t.kind is Lparen {
        lemma_p_parenthesized(toks, cfg, st, f);
    } else if t.kind is Length {
        lemma_p_builtin(toks, cfg, st, 0u8, f);
    } else if t.kind is Sqrt {
        lemma_p_builtin(toks, cfg, st, 1u8, f);
    } else if t.kind is Scale || t.kind is Letter {
        let pk = peek_kind(toks, st, 0usize);
        if pk.0 {
            if pk.1 is Lparen && t.kind is Scale {
                lemma_p_builtin(toks, cfg, st, 2u8, f);
            } else if pk.1 is Lparen {
                lemma_p_call(toks, cfg, st, f);
            } else {
                lemma_p_named_tail(toks, cfg, st, f);
            }
        }
    } else {
        lemma_p_named_tail(toks, cfg, st, f);
    }
}

pub proof fn lemma_p_call(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_call(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_eat_name(toks, cfg, st);
    let n = eat_name(toks, cfg, st);
    if n.ok {
        lemma_eat(toks, n.st, Tok::Lparen);
        let e = eat(toks, n.st, Tok::Lparen);
        if e.ok {
            let a = if cur_tok(toks, e.st).kind is Rparen { pr_args(e.st, seq![], 0u64) } else { p_arg_list(toks, cfg, e.st, seq![], 0u64, (fuel - 1) as u64) };
            if !(cur_tok(toks, e.st).kind is Rparen) {
                lemma_p_arg_list(toks, cfg, e.st, seq![], 0u64, (fuel - 1) as u64);
            }
            if a.ok {
                lemma_eat(toks, a.st, Tok::Rparen);
            }
        }
    }
}

pub proof fn lemma_p_named_tail(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 2),
    ensures
        adv(toks, st, p_named_tail(toks, cfg, st, fuel), true),
    decreases fuel
{
    lemma_p_named(toks, cfg, st, (fuel - 1) as u64);
    let x = p_named(toks, cfg, st, (fuel - 1) as u64);
    if x.ok {
        let t = cur_tok(toks, x.st);
        if t.kind is IncrDecr {
            lemma_eat(toks, x.st, Tok::IncrDecr);
        } else if t.kind is AssignOp {
            lemma_eat(toks, x.st, Tok::AssignOp);
            let e = eat(toks, x.st, Tok::AssignOp);
            if e.ok {
                lemma_p_expr_prec(toks, cfg, e.st, 1i8, (fuel - 1) as u64);
            }
        }
    }
}

pub proof fn lemma_p_named(toks: Seq<Token>, cfg: PCfg, st: PState, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_named(toks, cfg, st, fuel), true),
    decreases fuel
{
    let t = cur_tok(toks, st);
    if t.kind is Scale || t.kind is Ibase || t.kind is Obase {
        lemma_p_reg(toks, st, t);
    } else if t.kind is Letter {
        lemma_eat_name(toks, cfg, st);
        let n = eat_name(toks, cfg, st);
        if n.ok && cur_tok(toks, n.st).kind is Lbracket {
            lemma_p_subscript(toks, cfg, n.st, n.name, (fuel - 1) as u64);
        }
    }
}

pub proof fn lemma_p_subscript(toks: Seq<Token>, cfg: PCfg, st: PState, name: Seq<u8>, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 1),
    ensures
        adv(toks, st, p_subscript(toks, cfg, st, name, fuel), true),
    decreases fuel
{
    lemma_eat(toks, st, Tok::Lbracket);
    let e = eat(toks, st, Tok::Lbracket);
    if e.ok {
        lemma_p_expr_prec(toks, cfg, e.st, 0i8, (fuel - 1) as u64);
        let i = p_expr_prec(toks, cfg, e.st, 0i8, (fuel - 1) as u64);
        if i.ok {
            lemma_eat(toks, i.st, Tok::Rbracket);
        }
    }
}

/// One argument of `p_arg_list`: a whole array `name[]`, or an expression.
pub open spec fn arg_one(toks: Seq<Token>, cfg: PCfg, st: PState, is_arr: bool, f: u64) -> PR {
    if is_arr {
        let n = eat_name(toks, cfg, st);
        if !n.ok { n } else {
        let e1 = eat(toks, n.st, Tok::Lbracket);
        if !e1.ok { e1 } else {
        let e2 = eat(toks, e1.st, Tok::Rbracket);
        if !e2.ok { e2 } else {
        PR { ok: true, err: no_err(), st: e2.st, node: 0usize, h: 1u64, flag: false, list: seq![], params: seq![], args: seq![], name: n.name }
        }}}
    } else {
        p_expr_prec(toks, cfg, st, 0i8, f)
    }
}

pub proof fn lemma_p_arg_list(toks: Seq<Token>, cfg: PCfg, st: PState, acc: Seq<Arg>, h: u64, fuel: u64)
    requires
        ptoks(toks),
        st.cur < toks.len(),
        fuel as int >= need(toks, st, 6),
    ensures
        adv(toks, st, p_arg_list(toks, cfg, st, acc, h, fuel), true),
    decreases fuel
{
    let f = (fuel - 1) as u64;
    let is_letter = cur_tok(toks, st).kind is Letter;
    let p0 = if is_letter { peek_kind(toks, st, 0usize) } else { (true, Tok::Eof, cur_tok(toks, st)) };
    let p1 = if is_letter && p0.0 && p0.1 is Lbracket { peek_kind(toks, st, 1usize) } else { (true, Tok::Eof, cur_tok(toks, st)) };
    if p0.0 && p1.0 {
        let is_arr = is_letter && p0.1 is Lbracket && p1.1 is Rbracket;
        let a = arg_one(toks, cfg, st, is_arr, f);
        if is_arr {
            lemma_eat_name(toks, cfg, st);
            let n = eat_name(toks, cfg, st);
            if n.ok {
                lemma_eat(toks, n.st, Tok::Lbracket);
                let e1 = eat(toks, n.st, Tok::Lbracket);
                if e1.ok {
                    lemma_eat(toks, e1.st, Tok::Rbracket);
                }
            }
        } else {
            lemma_p_expr_prec(toks, cfg, st, 0i8, f);
        }
        assert(adv(toks, st, a, true));
        if a.ok && cur_tok(toks, a.st).kind is Comma {
            lemma_eat(toks, a.st, Tok::Comma);
            let e = eat(toks, a.st, Tok::Comma);
            if e.ok {
                let arg = Arg { is_array: is_arr, name: a.name, expr: a.node };
                lemma_p_arg_list(toks, cfg, e.st, acc.push(arg), max_u64(h, a.h), f);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Units
// ---------------------------------------------------------------------------------------------

/// The tokens of a unit of at most 10^9 bytes satisfy [`ptoks`].
pub proof fn lemma_tokenize_ptoks(text: Seq<u8>)
    requires
        text.len() <= 1_000_000_000,
    ensures
        ptoks(tokenize(text)),
{
    reveal(ptoks);
    lemma_tokenize(text);
    lemma_lex_shape(text, normal(1u64), seq![]);
    lemma_lex_len(text, normal(1u64), seq![]);
}

/// Parsing a unit of at most `BC_UNIT_MAX` bytes does not run out of fuel.
pub proof fn lemma_parse_unit_fuel(text: Seq<u8>, cfg: PCfg)
    requires
        text.len() <= 1_000_000_000,
    ensures
        !parse_unit(tokenize(text), cfg).err.out_of_fuel,
{
    let toks = tokenize(text);
    lemma_tokenize_ptoks(text);
    let st0 = PState { cur: 0usize, depth: 0u64, last_line: 1u64, loop_depth: 0u64, in_function: false, ext: seq![], nodes: crate::persist::arena_empty() };
    lemma_ptoks_last(toks, st0);
    if !lex_error_at(toks, 0usize) {
        assert(toks.len() < 0x7000_0000) by { reveal(ptoks); }
        lemma_p_program(toks, cfg, st0, seq![], 0x4000_0000_0000_0000u64);
    }
}

} // verus!
