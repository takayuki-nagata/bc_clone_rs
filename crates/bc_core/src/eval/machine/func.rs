// SPDX-License-Identifier: MIT

//! The machine's function calls: the arguments (`step_call`, `args_next`, `ret_argval`),
//! entering and leaving the body (`enter_call`, `body_next`, `ret_body`, `ret_call`), and the
//! `-l` functions (`math_start`, `finish_math1`, `finish_bessel`).

use super::*;

verus! {

/// Collecting the arguments of the call at node `n` from the `i`-th on.
pub(crate) open spec fn m_args(e: Evaluator, fr: Seq<Frame>, code: Rc<Code>, nodes: SpecNodes, n: usize, fd: FunctionDef, i: usize, vals: Seq<(String, ArgValue)>, gf: Func, acc: Seq<bc_spec::eval::ArgVal>, g: MG, goal: ER) -> bool {
    &&& r_rc(code, nodes)
    &&& r_state(e, g.s)
    &&& r_mframes(fr, g.ks, code, nodes)
    &&& done(goal)
    &&& r_func(fd, gf)
    &&& n < nodes.len()
    &&& call_named(code, n, gf.name)
    &&& nodes[n as int] is Call
    &&& i <= call_args(nodes, n).len()
    &&& call_args(nodes, n).len() == gf.params.len()
    &&& den(g.ks, after_args(gf, bs_args(nodes, call_args(nodes, n).skip(i as int), gf.params.skip(i as int), g.s, acc))) == goal
    &&& vals.len() == i
    &&& r_argvals(vals, acc)
}

/// The parameters of a function.
pub(crate) open spec fn fd_params(fd: FunctionDef) -> Seq<Param> {
    if fd.def < fd.code.nodes@.len() {
        match fd.code.nodes@[fd.def as int] {
            PNode::Define(decl) => decl.params@,
            _ => Seq::empty(),
        }
    } else {
        Seq::empty()
    }
}

impl Evaluator {
    /// A call (the specification's `ev_call`): the function, then its arguments.
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(30)]
    #[allow(clippy::ptr_arg, reason = "the precondition states the call node as `PNode::Call(*name, *args)`")]
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    pub(super) fn step_call(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, n: usize, name: &String, args: &Vec<PArg>, Ghost(g): Ghost<MG>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            n < code.nodes@.len(),
            code.nodes@[n as int] == PNode::Call(*name, *args),
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_node(*old(self), old(frames)@, *code, cx.nodes, n, g, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = m_node(*self, frames@, *code, nodes, n, g, goal);
        let ghost parent = bs_ev_node(nodes, n, g.s);
        let ghost sname = text_view(*name);
        let ghost sargs = match nodes[n as int] { Node::Call(_, a) => a, _ => Seq::empty() };
        proof {
            axiom_string_obeys_cmp();
            broadcast use vstd::std_specs::btree::group_btree_axioms;
            if hyp {
                lemma_den_done(g.ks, parent);
                assert(r_node(code.nodes@[n as int], nodes[n as int]));
            }
        }
        let fd = match self.functions.get(name) {
            Some(fd) => fd.clone(),
            None => {
                if self.math_enabled {
                    return self.math_start(frames, code, n, name, args, Ghost(g), Ghost(cx));
                }
                let r = Err(BcError::Runtime { kind: RuntimeError::UndefinedFunction(name.clone()), func: None });
                proof {
                    if hyp {
                        lemma_func_absent(self.functions@, g.s.funcs, *name);
                        lemma_step_call_undefined(nodes, n, sname, sargs, g.s);
                        assert(with_depth(g.s, self.eval_depth as u64) == g.s);
                    }
                }
                return (Step::Ret(r), Ghost(MG { nodes: nodes, ks: g.ks, s: g.s, x: parent }));
            },
        };
        let ghost gf = bc_spec::eval::find_func(g.s.funcs, sname)->Some_0;
        proof {
            if hyp {
                assert(self.functions@.contains_key(*name));
                assert(r_func(fd, gf));
                lemma_find_func_index(g.s.funcs, sname);
                assert(r_node(fd.code.nodes@[fd.def as int], gf.nodes.s[fd.def as int]));
            }
        }
        if fd.def >= fd.code.nodes.len() {
            return (Step::Ret(Ok(BCNum::zero())), Ghost(g));
        }
        let nparams = match &fd.code.nodes[fd.def] {
            PNode::Define(decl) => decl.params.len(),
            _ => { return (Step::Ret(Ok(BCNum::zero())), Ghost(g)); },
        };
        if args.len() != nparams {
            let r = Err(BcError::Runtime { kind: RuntimeError::ParameterMismatch, func: None });
            proof {
                if hyp {
                    assert(r_args(args@, sargs));
                    lemma_step_call_mismatch(nodes, n, sname, sargs, g.s, gf);
                    assert(with_depth(g.s, self.eval_depth as u64) == g.s);
                }
            }
            return (Step::Ret(r), Ghost(MG { nodes: nodes, ks: g.ks, s: g.s, x: parent }));
        }
        proof {
            if hyp {
                assert(r_args(args@, sargs));
                lemma_step_call(nodes, n, sname, sargs, g.s, gf);
                assert(sargs.skip(0) =~= sargs);
                assert(gf.params.skip(0) =~= gf.params);
            }
        }
        self.args_next(frames, code, n, fd, 0, Vec::new(), Ghost(gf), Ghost(Seq::empty()), Ghost(g), Ghost(cx))
    }

    /// The arguments of the call at node `n` from the `i`-th on (the specification's `ev_args`),
    /// then the call.
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(80)]
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    fn args_next(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, n: usize, fd: FunctionDef, i0: usize, vals0: Vec<(String, ArgValue)>, Ghost(gf): Ghost<SpecFunc>, Ghost(acc0): Ghost<SpecArgVals>, Ghost(g): Ghost<MG>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            args_ok(vals0@),
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_args(*old(self), old(frames)@, *code, cx.nodes, n, fd, i0, vals0@, gf, acc0, g, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost nodes = cx.nodes; let ghost goal = cx.goal; let ghost d0 = cx.d0;
        let ghost hyp = m_args(*self, frames@, *code, nodes, n, fd, i0, vals0@, gf, acc0, g, goal);
        let ghost sargs = call_args(nodes, n);
        let mut i = i0;
        let mut vals = vals0;
        let ghost mut acc = acc0;
        proof { if hyp { assert(r_node(code.nodes@[n as int], nodes[n as int])); assert(r_node(fd.code.nodes@[fd.def as int], gf.nodes.s[fd.def as int])); } }
        if n >= code.nodes.len() || fd.def >= fd.code.nodes.len() {
            return (Step::Ret(Ok(BCNum::zero())), Ghost(g));
        }
        let args = match &code.nodes[n] {
            PNode::Call(_, args) => args,
            _ => { return (Step::Ret(Ok(BCNum::zero())), Ghost(g)); },
        };
        let params = match &fd.code.nodes[fd.def] {
            PNode::Define(decl) => &decl.params,
            _ => { return (Step::Ret(Ok(BCNum::zero())), Ghost(g)); },
        };
        loop
            invariant
                cx == (MCx { nodes: nodes, goal: goal, d0: d0 }),
                self.inv(),
                frames_ok(frames@, self.eval_depth, d0),
                wants(frames@, d0),
                args_ok(vals@),
                n < code.nodes@.len(),
                code.nodes@[n as int] matches PNode::Call(_, a) && a == *args,
                fd.def < fd.code.nodes@.len(),
                fd.code.nodes@[fd.def as int] matches PNode::Define(decl) && decl.params == *params,
                sargs == call_args(nodes, n),
                hyp == m_args(*old(self), old(frames)@, *code, nodes, n, fd, i0, vals0@, gf, acc0, g, goal),
                hyp ==> r_params(params@, gf.params) && r_args(args@, sargs) && sargs.len() == gf.params.len(),
                hyp ==> m_args(*self, frames@, *code, nodes, n, fd, i, vals@, gf, acc, g, goal),
            decreases args.len() - i,
        {
            let ghost a = sargs.skip(i as int);
            let ghost p = gf.params.skip(i as int);
            let ghost parent = after_args(gf, bs_args(nodes, a, p, g.s, acc));
            proof {
                if hyp {
                    lemma_den_done(g.ks, parent);
                    if i < args.len() {
                        lemma_r_args_index(args@, sargs, i as int);
                        assert(r_param(params@[i as int], gf.params[i as int]));
                        assert(r_arg(args@[i as int], sargs[i as int]));
                        assert(a[0] == sargs[i as int]);
                        assert(p[0] == gf.params[i as int]);
                        assert(a.drop_first() =~= sargs.skip(i as int + 1));
                        assert(p.drop_first() =~= gf.params.skip(i as int + 1));
                    }
                }
            }
            if i >= args.len() || i >= params.len() {
                proof {
                    if hyp {
                        assert(a.len() == 0);
                        lemma_args_end(nodes, a, p, g.s, acc);
                        assert(r_argvals(vals@, acc));
                        assert(call_named(*code, n, gf.name));
                        assert(parent == leave(gf, saved_of(g.s), bs_body(gf.nodes.s, gf.body, enter(gf, acc, g.s))));
                        assert(den(g.ks, parent) == goal);
                        assert(r_mframes(frames@, g.ks, *code, nodes));
                        assert(r_state(*self, g.s));
                        assert(r_func(fd, gf));
                        assert(done(goal));
                        assert(r_rc(*code, nodes));
                    }
                }
                return self.enter_call(frames, code, n, fd, vals, Ghost(gf), Ghost(acc), Ghost(g), Ghost(cx));
            }
            let param = &params[i];
            match &args[i] {
                PArg::Array(arg_name) => {
                    proof { if hyp { assert(a[0].is_array && a[0].name == text_view(*arg_name)); assert(p[0].is_array == param.is_array && p[0].name == text_view(param.name)); } }
                    if !param.is_array {
                        let r = Err(BcError::Runtime { kind: RuntimeError::ParameterTypeMismatch(param.name.clone()), func: None });
                        proof {
                            if hyp {
                                lemma_args_end(nodes, a, p, g.s, acc);
                                assert(with_depth(g.s, self.eval_depth as u64) == g.s);
                                assert(parent == bc_spec::eval::er_err(g.s, bc_spec::eval::msg_parameter_type(p[0].name)));
                                assert(r_err(r->Err_0, parent.err));
                                assert(den(g.ks, parent) == goal);
                            }
                        }
                        return (Step::Ret(r), Ghost(MG { nodes: nodes, ks: g.ks, s: g.s, x: parent }));
                    }
                    let frame = self.arr_frame_clone(arg_name, Ghost(g.s));
                    let ghost v = bc_spec::eval::ArgVal { is_array: true, name: param_name(gf, i), val: bc_spec::eval::zero_num(), frame: arr_top(g.s.arrays, text_view(*arg_name)) };
                    let ghost vals0 = vals@;
                    vals.push((param.name.clone(), ArgValue::Array(frame)));
                    proof {
                        assert(vals@ == vals0.push(vals@.last()));
                        assert forall|j: int| 0 <= j < vals@.len() implies match (#[trigger] vals@[j]).1 {
                            ArgValue::Array(f) => frame_ok(f@),
                            ArgValue::Scalar(v) => v.scale <= BC_SCALE_MAX,
                        } by { if j < vals0.len() { assert(vals@[j] == vals0[j]); } }
                        if hyp {
                            lemma_step_arg_array(nodes, a, p, g.s, acc);
                            assert(r_arg(PArg::Array(*arg_name), a[0]));
                            assert(r_argval(vals@.last(), v));
                            assert forall|j: int| 0 <= j < vals@.len() implies #[trigger] r_argval(vals@[j], acc.push(v)[j]) by {
                                if j < vals0.len() { assert(vals@[j] == vals0[j]); }
                            }
                            assert(sargs.skip(i as int + 1) == a.drop_first());
                            acc = acc.push(v);
                        }
                    }
                    i += 1;
                },
                PArg::Expr(e) => {
                    proof { if hyp { assert(!a[0].is_array && a[0].expr == *e); assert(p[0].is_array == param.is_array && p[0].name == text_view(param.name)); } }
                    if param.is_array {
                        let r = Err(BcError::Runtime { kind: RuntimeError::ParameterTypeMismatch(param.name.clone()), func: None });
                        proof { if hyp { lemma_args_end(nodes, a, p, g.s, acc); assert(with_depth(g.s, self.eval_depth as u64) == g.s); } }
                        return (Step::Ret(r), Ghost(MG { nodes: nodes, ks: g.ks, s: g.s, x: parent }));
                    }
                    let e = *e;
                    let ghost k = K::ArgVal(nodes, gf, a.drop_first(), p.drop_first(), param_name(gf, i), acc);
                    proof {
                        if hyp {
                            lemma_step_arg(nodes, gf, a, p, g.s, acc);
                            assert(param_name(gf, i) == p[0].name);
                            assert(r_mframe(Frame::ArgVal(fd, n, i, vals), k, *code, nodes));
                            assert(den(g.ks, parent) == goal);
                            assert(r_mframes(frames@, g.ks, *code, nodes));
                            assert(r_state(*self, g.s));
                            assert(done(parent) ==> parent == apply(k, bs_ev(nodes, e, g.s)));
                        }
                    }
                    return self.push_sub(frames, code, Frame::ArgVal(fd, n, i, vals), e, Ghost(k), Ghost(g), Ghost(parent), Ghost(cx));
                },
            }
        }
    }

    /// Enters the function with its arguments (the specification's `run_call`, up to its body).
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(40)]
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    fn enter_call(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, n: usize, fd: FunctionDef, vals: Vec<(String, ArgValue)>, Ghost(gf): Ghost<SpecFunc>, Ghost(acc): Ghost<SpecArgVals>, Ghost(g): Ghost<MG>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            args_ok(vals@),
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            (r_rc(*code, cx.nodes) && r_state(*old(self), g.s) && r_mframes(old(frames)@, g.ks, *code, cx.nodes) && done(cx.goal)
                && r_func(fd, gf) && r_argvals(vals@, acc) && n < code.nodes@.len() && call_named(*code, n, gf.name)
                && den(g.ks, leave(gf, saved_of(g.s), bs_body(gf.nodes.s, gf.body, enter(gf, acc, g.s)))) == cx.goal)
                ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost nodes = cx.nodes; let ghost goal = cx.goal; let ghost d0 = cx.d0;
        let ghost hyp = r_rc(*code, nodes) && r_state(*self, g.s) && r_mframes(frames@, g.ks, *code, nodes) && done(goal)
                && r_func(fd, gf) && r_argvals(vals@, acc) && n < code.nodes@.len() && call_named(*code, n, gf.name)
                && den(g.ks, leave(gf, saved_of(g.s), bs_body(gf.nodes.s, gf.body, enter(gf, acc, g.s)))) == goal;
        proof { if hyp { assert(r_node(fd.code.nodes@[fd.def as int], gf.nodes.s[fd.def as int])); } }
        if n >= code.nodes.len() || fd.def >= fd.code.nodes.len() {
            return (Step::Ret(Ok(BCNum::zero())), Ghost(g));
        }
        let name = match &code.nodes[n] {
            PNode::Call(name, _) => name.clone(),
            _ => { return (Step::Ret(Ok(BCNum::zero())), Ghost(g)); },
        };
        let callee = share_code(&fd.code);
        let def = fd.def;
        let (params, autos) = match &callee.nodes[def] {
            PNode::Define(decl) => (&decl.params, &decl.autos),
            _ => { return (Step::Ret(Ok(BCNum::zero())), Ghost(g)); },
        };
        let ghost s0 = g.s;
        let ghost sv = saved_of(s0);
        self.push_args_ref(vals, Ghost(acc), Ghost(s0));
        let ghost sp = bc_spec::eval::push_args(s0, acc);
        self.push_autos_ref(autos, Ghost(gf.autos), Ghost(sp));
        let ghost s1 = bc_spec::eval::push_autos(sp, gf.autos);
        let saved_flag = self.return_flag;
        let saved_inv = self.invocation_ibase;
        let mut saved_val = BCNum::zero();
        core::mem::swap(&mut self.return_value, &mut saved_val);
        self.return_flag = false;
        self.invocation_ibase = Some(self.ibase);
        let ghost calls1 = self.call_stack@;
        self.call_stack.push(name.clone());
        let ghost s2 = bc_spec::eval::with_flags(s1, s1.brk, false, bc_spec::eval::zero_num());
        let ghost s3 = bc_spec::eval::with_call(s2, bc_spec::eval::names_push(s2.calls, gf.name), true, s2.ibase);
        proof {
            if hyp {
                lemma_push_args_keeps(s0, acc);
                lemma_push_autos_keeps(sp, gf.autos);
                assert(r_calls(self.call_stack@, s3.calls.s)) by {
                    assert forall|i: int| 0 <= i < self.call_stack@.len() implies #[trigger] text_view(self.call_stack@[i]) == s3.calls.s[i] by {
                        if i < calls1.len() {
                            assert(self.call_stack@[i] == calls1[i]);
                        }
                    }
                }
                assert(r_state(*self, s3));
                assert(s3 == enter(gf, acc, s0));
            }
        }
        let ghost f0 = frames@;
        let ghost k = K::Call(gf, sv, nodes);
        let caller = share_code(code);
        let fr = Frame::Call(caller, def, name, saved_flag, saved_inv, saved_val);
        let ghost fv = fr;
        frames.push(fr);
        proof {
            assert(frames@ == f0.push(fv));
            assert(frames@.drop_last() =~= f0);
            assert(frames_ok(frames@, self.eval_depth, d0));
            if hyp {
                lemma_den_done(g.ks, leave(gf, sv, bs_body(gf.nodes.s, gf.body, s3)));
                lemma_den_push(g.ks, k, bs_body(gf.nodes.s, gf.body, s3));
                assert(r_call_frame(fv, k, callee, gf.nodes.s));
                lemma_push_call(f0, g.ks, fv, k, *code, nodes, callee, gf.nodes.s);
                assert(gf.body.skip(0) =~= gf.body);
            }
        }
        (Step::Enter(callee, def), Ghost(MG { nodes: gf.nodes.s, ks: g.ks.push(k), s: s3, x: g.x }))
    }

    /// The body of the function at node `def` from statement `i` on (the specification's
    /// `exec_body`).
    #[verifier::exec_allows_no_decreases_clause]
    #[allow(clippy::collapsible_if, reason = "Verus does not support `let` chains")]
    pub(super) fn body_next(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, def: usize, i: usize, Ghost(g): Ghost<MG>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            old(frames)@.len() > 0 && (old(frames)@.last() is Call || old(frames)@.last() is Body) || !wants(old(frames)@, cx.d0),
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_body(*old(self), old(frames)@, *code, cx.nodes, def, i, g, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = m_body(*self, frames@, *code, nodes, def, i, g, goal);
        proof { if hyp { assert(r_node(code.nodes@[def as int], nodes[def as int])); } }
        if def < code.nodes.len() {
            if let PNode::Define(decl) = &code.nodes[def] {
                let body = &decl.body;
                let ghost rest = body@.skip(i as int);
                let ghost parent = bs_body(nodes, rest, g.s);
                if i >= body.len() {
                    proof { if hyp { lemma_body_end(nodes, rest, g.s); } }
                    return (Step::Ret(Ok(BCNum::zero())), Ghost(MG { nodes: nodes, ks: g.ks, s: g.s, x: parent }));
                }
                let ghost k = K::Body(nodes, body@.skip(i as int + 1));
                proof {
                    if hyp {
                        lemma_den_done(g.ks, parent);
                        lemma_step_body(nodes, rest, g.s);
                        assert(rest.drop_first() =~= body@.skip(i as int + 1));
                        assert(rest[0] == body@[i as int]);
                    }
                }
                return self.push_sub_s(frames, code, Frame::Body(def, i + 1), body[i], Ghost(k), Ghost(g), Ghost(parent), Ghost(cx));
            }
        }
        (Step::Ret(Ok(BCNum::zero())), Ghost(g))
    }

    /// Leaves the function whose body gave the result `ret` (the specification's `leave`).
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(30)]
    #[allow(clippy::ptr_arg, reason = "every frame handler takes the machine's stack in the same form")]
    #[allow(clippy::too_many_arguments, reason = "the caller's saved state, and the Ghost arguments of the refinement proof")]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    pub(super) fn ret_call(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, caller: Rc<Code>, def: usize, name: String, saved_flag: bool, saved_inv: Option<usize>, saved_val: BCNum, ret: Result<BCNum, BcError>, Ghost(pop): Ghost<MPop>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            saved_val.scale <= BC_SCALE_MAX,
            match saved_inv {
                Some(b) => 2 <= b <= IBASE_MAX,
                None => true,
            },
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            (r_rc(*code, cx.nodes) && r_ret(ret, *old(self), pop.x, false) && r_call_frame(Frame::Call(caller, def, name, saved_flag, saved_inv, saved_val), pop.k, *code, cx.nodes)
                && (pop.k matches K::Call(_, _, cn) && r_rc(caller, cn) && r_mframes(old(frames)@, pop.ks, caller, cn))
                && den(pop.ks, apply(pop.k, pop.x)) == cx.goal && done(cx.goal))
                ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost k = pop.k; let ghost ks1 = pop.ks; let ghost x = pop.x; let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = r_rc(*code, nodes) && r_ret(ret, *self, x, false) && r_call_frame(Frame::Call(caller, def, name, saved_flag, saved_inv, saved_val), k, *code, nodes)
                && (k matches K::Call(_, _, cn) && r_rc(caller, cn) && r_mframes(frames@, ks1, caller, cn))
                && den(ks1, apply(k, x)) == goal && done(goal);
        let ghost (gf, sv, cn) = match k { K::Call(f, s, c) => (f, s, c), _ => arbitrary() };
        let ghost y = apply(k, x);
        let ghost d = self.eval_depth;
        proof { if hyp { assert(r_node(code.nodes@[def as int], nodes[def as int])); lemma_den_done(ks1, y); } }
        if def >= code.nodes.len() {
            return (Step::Leave(caller, Ok(BCNum::zero())), Ghost(MG { nodes: cn, ks: ks1, s: x.st, x: y }));
        }
        let (params, autos) = match &code.nodes[def] {
            PNode::Define(decl) => (&decl.params, &decl.autos),
            _ => { return (Step::Leave(caller, Ok(BCNum::zero())), Ghost(MG { nodes: cn, ks: ks1, s: x.st, x: y })); },
        };
        let ghost sl = if ret is Ok { x.st } else { with_depth(x.st, d as u64) };
        let ret_val = self.leave_call(autos, params, saved_flag, saved_inv, saved_val, Ghost(gf), Ghost(sv), Ghost(sl));
        let r = match ret {
            Ok(_) => Ok(ret_val),
            Err(e) => Err(e.in_function(&name)),
        };
        proof {
            if hyp {
                lemma_leave_call_depth(x.st, gf, sv, d as u64);
            }
        }
        (Step::Leave(caller, r), Ghost(MG { nodes: cn, ks: ks1, s: x.st, x: y }))
    }

    /// With the result of the function body's statement (the frame `K::Body`).
    #[verifier::exec_allows_no_decreases_clause]
    pub(super) fn ret_body(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, def: usize, i: usize, Ghost(pop): Ghost<MPop>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            !wants(old(frames)@, cx.d0),
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_after_s(*old(self), old(frames)@, *code, cx.nodes, Frame::Body(def, i), pop.k, pop.ks, pop.x, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost k = pop.k; let ghost ks1 = pop.ks; let ghost x = pop.x; let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = m_after_s(*self, frames@, *code, nodes, Frame::Body(def, i), k, ks1, x, goal);
        let ghost y = apply(k, x);
        proof { if hyp { lemma_den_done(ks1, y); } }
        if self.return_flag {
            return (Step::Ret(Ok(BCNum::zero())), Ghost(MG { nodes: nodes, ks: ks1, s: x.st, x: y }));
        }
        self.body_next(frames, code, def, i, Ghost(MG { nodes: nodes, ks: ks1, s: x.st, x: y }), Ghost(cx))
    }

    /// With the value of a value argument (the frame `K::ArgVal`).
    #[verifier::exec_allows_no_decreases_clause]
    #[allow(clippy::too_many_arguments, reason = "the fields of the frame, and the Ghost arguments of the refinement proof")]
    pub(super) fn ret_argval(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, fd: FunctionDef, n: usize, i: usize, vals: Vec<(String, ArgValue)>, v: BCNum, Ghost(pop): Ghost<MPop>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            v.scale <= BC_SCALE_MAX,
            args_ok(vals@),
            i < usize::MAX,
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_after(*old(self), old(frames)@, *code, cx.nodes, Frame::ArgVal(fd, n, i, vals), v, pop.k, pop.ks, pop.x, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost k = pop.k; let ghost ks1 = pop.ks; let ghost x = pop.x; let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = m_after(*self, frames@, *code, nodes, Frame::ArgVal(fd, n, i, vals), v, k, ks1, x, goal);
        let ghost (gf, acc, pname) = match k { K::ArgVal(_, f, _, _, nm, a) => (f, a, nm), _ => arbitrary() };
        let ghost sv = bc_spec::eval::ArgVal { is_array: false, name: pname, val: x.val, frame: bc_spec::eval::empty_frame() };
        proof { if hyp { assert(r_node(fd.code.nodes@[fd.def as int], gf.nodes.s[fd.def as int])); } }
        let pn = if fd.def < fd.code.nodes.len() {
            match &fd.code.nodes[fd.def] {
                PNode::Define(decl) => if i < decl.params.len() { decl.params[i].name.clone() } else { String::new() },
                _ => String::new(),
            }
        } else {
            String::new()
        };
        let mut vals = vals;
        let ghost vals0 = vals@;
        vals.push((pn, ArgValue::Scalar(v)));
        proof {
            assert(vals@ == vals0.push(vals@.last()));
            assert forall|j: int| 0 <= j < vals@.len() implies match (#[trigger] vals@[j]).1 {
                ArgValue::Array(f) => frame_ok(f@),
                ArgValue::Scalar(v) => v.scale <= BC_SCALE_MAX,
            } by { if j < vals0.len() { assert(vals@[j] == vals0[j]); } }
            if hyp {
                assert(r_param(fd_params(fd)[i as int], gf.params[i as int]));
                assert(r_argval(vals@.last(), sv));
                assert forall|j: int| 0 <= j < vals@.len() implies #[trigger] r_argval(vals@[j], acc.push(sv)[j]) by {
                    if j < vals0.len() { assert(vals@[j] == vals0[j]); }
                }
            }
        }
        self.args_next(frames, code, n, fd, i + 1, vals, Ghost(gf), Ghost(acc.push(sv)), Ghost(MG { nodes: nodes, ks: ks1, s: x.st, x: x }), Ghost(cx))
    }

    /// A call that no user function answers, with the math library loaded (the specification's
    /// `ev_call` without a function): `s`, `c`, `a`, `l` or `e` of an expression, or `j` of two,
    /// pushes its frame and evaluates its first argument (`ev_math1`, `ev_math2`); any other is a
    /// call of an undefined function.
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(30)]
    #[allow(clippy::collapsible_if, reason = "Verus does not support `let` chains")]
    #[allow(clippy::ptr_arg, reason = "the precondition states the call node as `PNode::Call(*name, *args)`")]
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    fn math_start(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, n: usize, name: &String, args: &Vec<PArg>, Ghost(g): Ghost<MG>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            old(self).math_enabled,
            !old(self).functions@.contains_key(*name),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            n < code.nodes@.len(),
            code.nodes@[n as int] == PNode::Call(*name, *args),
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_node(*old(self), old(frames)@, *code, cx.nodes, n, g, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = m_node(*self, frames@, *code, nodes, n, g, goal);
        let ghost parent = bs_ev_node(nodes, n, g.s);
        let ghost sname = text_view(*name);
        let ghost sargs = match nodes[n as int] { Node::Call(_, a) => a, _ => Seq::empty() };
        proof {
            if hyp {
                lemma_den_done(g.ks, parent);
                assert(r_node(code.nodes@[n as int], nodes[n as int]));
                assert(r_args(args@, sargs));
                lemma_func_absent(self.functions@, g.s.funcs, *name);
                assert(g.s.mathlib);
                if args@.len() > 0 {
                    assert(r_arg(args@[0], sargs[0]));
                    if args@.len() > 1 {
                        assert(r_args(args@.drop_first(), sargs.drop_first()));
                        assert(args@.drop_first()[0] == args@[1]);
                        assert(sargs.drop_first()[0] == sargs[1]);
                        assert(r_arg(args@[1], sargs[1]));
                    }
                }
            }
        }
        let nb = name.as_str().as_bytes();
        proof { assert(nb@ == sname); }
        if nb.len() == 1 && args.len() == 1 {
            let c = nb[0];
            if c == 115 || c == 99 || c == 97 || c == 108 || c == 101 {
                if let PArg::Expr(e) = &args[0] {
                    let e = *e;
                    let ghost k = K::Math1(sname);
                    proof {
                        if hyp {
                            assert(math1_name(sname));
                            assert(is_math1(sname, sargs));
                            lemma_step_call_math1(nodes, n, sname, sargs, g.s);
                        }
                    }
                    return self.push_sub(frames, code, Frame::Math1(n), e, Ghost(k), Ghost(g), Ghost(parent), Ghost(cx));
                }
            }
        }
        if nb.len() == 1 && nb[0] == 106 && args.len() == 2 {
            if let PArg::Expr(e) = &args[0] {
                if let PArg::Expr(e2) = &args[1] {
                    let e = *e;
                    let ghost k = K::MathJ1(nodes, sname, *e2);
                    proof {
                        if hyp {
                            assert(sname =~= seq![106u8]);
                            assert(!is_math1(sname, sargs));
                            assert(is_math2(sname, sargs));
                            lemma_step_call_math2(nodes, n, sname, sargs, g.s);
                        }
                    }
                    return self.push_sub(frames, code, Frame::MathJ1(n), e, Ghost(k), Ghost(g), Ghost(parent), Ghost(cx));
                }
            }
        }
        let r = Err(BcError::Runtime { kind: RuntimeError::UndefinedFunction(name.clone()), func: None });
        proof {
            if hyp {
                assert(!is_math1(sname, sargs));
                assert(!is_math2(sname, sargs));
                lemma_step_call_undefined(nodes, n, sname, sargs, g.s);
                assert(with_depth(g.s, self.eval_depth as u64) == g.s);
            }
        }
        (Step::Ret(r), Ghost(MG { nodes: nodes, ks: g.ks, s: g.s, x: parent }))
    }

    /// The result of `-l`'s function: `Ok` with the computed value, or the error of `kind`.
    fn math_result(res: Result<BCNum, RuntimeError>) -> (r: Result<BCNum, BcError>)
        ensures
            r == as_bc(res),
    {
        match res {
            Ok(v) => Ok(v),
            Err(kind) => Err(BcError::Runtime { kind, func: None }),
        }
    }

    /// `j(n, x)`: the specification's `math_er` of the values `sa` and `sb` of the arguments.
    #[verifier::rlimit(40)]
    pub(super) fn finish_bessel(&self, n: &BCNum, x: &BCNum, Ghost(sa): Ghost<SpecNum>, Ghost(sb): Ghost<SpecNum>, Ghost(st): Ghost<SpecState>) -> (r: Result<BCNum, BcError>)
        requires
            self.inv(),
            n.scale <= BC_SCALE_MAX,
            x.scale <= BC_SCALE_MAX,
        ensures
            r is Ok ==> r->Ok_0.scale <= BC_SCALE_MAX,
            (r_state(*self, st) && r_num(*n, sa) && r_num(*x, sb))
                ==> r_result(r, *self, math_er(st, seq![106u8], sa, sb), self.eval_depth),
    {
        let res = bc_bessel(n, x, self.scale);
        proof {
            if r_state(*self, st) && r_num(*n, sa) && r_num(*x, sb) {
                let s = self.scale as u32;
                let j = seq![106u8];
                lemma_r_num_bessel(n, x, sa, sb, s);
                assert(j != seq![115u8] && j != seq![99u8] && j != seq![97u8] && j != seq![108u8] && j != seq![101u8]) by {
                    assert(seq![115u8][0] == 115u8 && seq![99u8][0] == 99u8 && seq![97u8][0] == 97u8);
                    assert(seq![108u8][0] == 108u8 && seq![101u8][0] == 101u8 && j[0] == 106u8);
                }
                if res is Ok {
                    if bessel_tiny(n, x, s as nat) {
                        bc_spec::reals::lemma_num_of(0, s);
                    } else {
                        bc_spec::reals::lemma_num_of(trunc_r(bessel_int_r(bessel_order(n), bcnum_real(x)) * (spec_num::pow10(s as nat) as real)), s);
                    }
                }
                assert(math_matches(res, j, sa, sb, s));
                lemma_math_value(*self, st, res, j, sa, sb, s);
            }
        }
        Self::math_result(res)
    }

    /// `s`, `c`, `a`, `l` or `e` (`sname`, the name of the call at node `n`) of `x`: the
    /// specification's `math_er` of the argument's value `sa`, with the `scale` in effect.
    #[verifier::rlimit(60)]
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    pub(super) fn finish_math1(&self, code: &Rc<Code>, n: usize, x: BCNum, Ghost(sname): Ghost<SpecName>, Ghost(sa): Ghost<SpecNum>, Ghost(st): Ghost<SpecState>) -> (r: Result<BCNum, BcError>)
        requires
            self.inv(),
            x.scale <= BC_SCALE_MAX,
        ensures
            r is Ok ==> r->Ok_0.scale <= BC_SCALE_MAX,
            (r_state(*self, st) && r_num(x, sa) && n < code.nodes@.len()
                && (code.nodes@[n as int] matches PNode::Call(name, _) && text_view(name) == sname) && math1_name(sname))
                ==> r_result(r, *self, math_er(st, sname, sa, sa), self.eval_depth),
    {
        let ghost hyp = r_state(*self, st) && r_num(x, sa) && n < code.nodes@.len()
            && (code.nodes@[n as int] matches PNode::Call(name, _) && text_view(name) == sname) && math1_name(sname);
        if n >= code.nodes.len() {
            return Err(BcError::Runtime { kind: RuntimeError::NestingTooDeep, func: None });
        }
        let name = match &code.nodes[n] {
            PNode::Call(name, _) => name,
            _ => { return Err(BcError::Runtime { kind: RuntimeError::NestingTooDeep, func: None }); },
        };
        let nb = name.as_str().as_bytes();
        if nb.len() != 1 {
            return Err(BcError::Runtime { kind: RuntimeError::UndefinedFunction(name.clone()), func: None });
        }
        let c = nb[0];
        let scale = self.scale;
        let ghost s = scale as u32;
        let ghost p = spec_num::pow10(s as nat) as real;
        let ghost xr = bcnum_real(&x);
        proof {
            if hyp {
                assert(nb@ == sname);
                assert(sname =~= seq![c]);
                lemma_r_num_math(&x, sa, s);
                assert(seq![115u8][0] == 115u8 && seq![99u8][0] == 99u8 && seq![97u8][0] == 97u8);
                assert(seq![108u8][0] == 108u8 && seq![101u8][0] == 101u8);
            }
        }
        let res = if c == 115 {
            let r = bc_sin(&x, scale);
            proof { if hyp { assert(sname =~= seq![115u8]); bc_spec::reals::lemma_num_of(trunc_r(sin_r(xr) * p), s); } }
            r
        } else if c == 99 {
            let r = bc_cos(&x, scale);
            proof { if hyp { assert(sname =~= seq![99u8]); bc_spec::reals::lemma_num_of(trunc_r(cos_r(xr) * p), s); } }
            r
        } else if c == 97 {
            let r = bc_atan(&x, scale);
            proof { if hyp { assert(sname =~= seq![97u8]); bc_spec::reals::lemma_num_of(trunc_r(atan_r(xr) * p), s); } }
            r
        } else if c == 108 {
            let r = bc_ln(&x, scale);
            proof {
                if hyp {
                    assert(sname =~= seq![108u8]);
                    bc_spec::reals::lemma_num_of(trunc_r(ln_r(xr) * p), s);
                    bc_spec::reals::lemma_num_of((1 - spec_num::pow10(s as nat)) * spec_num::pow10(s as nat), s);
                }
            }
            r
        } else if c == 101 {
            let r = bc_exp(&x, scale);
            proof {
                if hyp {
                    assert(sname =~= seq![101u8]);
                    bc_spec::reals::lemma_num_of(trunc_r(exp_r(xr) * p), s);
                    bc_spec::reals::lemma_num_of(0, s);
                }
            }
            r
        } else {
            return Err(BcError::Runtime { kind: RuntimeError::UndefinedFunction(name.clone()), func: None });
        };
        proof {
            if hyp {
                assert(math_matches(res, sname, sa, sa, s));
                lemma_math_value(*self, st, res, sname, sa, sa, s);
            }
        }
        Self::math_result(res)
    }

    /// With the value of the argument of `s`, `c`, `a`, `l` or `e` (`Frame::Math1`).
    #[verifier::rlimit(30)]
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    #[allow(clippy::ptr_arg, reason = "every frame handler takes the machine's stack in the same form")]
    pub(super) fn ret_math1(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, n: usize, v: BCNum, Ghost(pop): Ghost<MPop>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            v.scale <= BC_SCALE_MAX,
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_after(*old(self), old(frames)@, *code, cx.nodes, Frame::Math1(n), v, pop.k, pop.ks, pop.x, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost k = pop.k; let ghost ks1 = pop.ks; let ghost x = pop.x; let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = m_after(*self, frames@, *code, nodes, Frame::Math1(n), v, k, ks1, x, goal);
        let ghost y = apply(k, x);
        let ghost sname = match k { K::Math1(s) => s, _ => Seq::empty() };
        proof { if hyp { lemma_den_done(ks1, y); } }
        let r = self.finish_math1(code, n, v, Ghost(sname), Ghost(x.val), Ghost(x.st));
        (Step::Ret(r), Ghost(MG { nodes: nodes, ks: ks1, s: x.st, x: y }))
    }

    /// With the value of the order of `j(n, x)` (`Frame::MathJ1`): evaluates `x`.
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(30)]
    #[allow(clippy::collapsible_if, reason = "Verus does not support `let` chains")]
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    pub(super) fn ret_mathj1(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, n: usize, v: BCNum, Ghost(pop): Ghost<MPop>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            v.scale <= BC_SCALE_MAX,
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_after(*old(self), old(frames)@, *code, cx.nodes, Frame::MathJ1(n), v, pop.k, pop.ks, pop.x, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost k = pop.k; let ghost ks1 = pop.ks; let ghost x = pop.x; let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = m_after(*self, frames@, *code, nodes, Frame::MathJ1(n), v, k, ks1, x, goal);
        let ghost y = apply(k, x);
        proof { if hyp { lemma_den_done(ks1, y); } }
        if n < code.nodes.len() {
            if let PNode::Call(_, args) = &code.nodes[n] {
                if args.len() == 2 {
                    if let PArg::Expr(e2) = &args[1] {
                        let e2 = *e2;
                        let ghost sname = match k { K::MathJ1(_, s, _) => s, _ => Seq::empty() };
                        let ghost k2 = K::MathJ2(sname, x.val);
                        let ghost g2 = MG { nodes: nodes, ks: ks1, s: x.st, x: x };
                        return self.push_sub(frames, code, Frame::MathJ2(v), e2, Ghost(k2), Ghost(g2), Ghost(y), Ghost(cx));
                    }
                }
            }
        }
        (Step::Ret(Ok(v)), Ghost(MG { nodes: nodes, ks: ks1, s: x.st, x: y }))
    }

    /// With the value of `x` in `j(n, x)` (`Frame::MathJ2`, which holds the order's value).
    #[verifier::rlimit(30)]
    #[allow(clippy::too_many_arguments, reason = "the Ghost arguments of the refinement proof")]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables, reason = "used only by the proof, which a normal build erases"))]
    #[allow(clippy::ptr_arg, reason = "every frame handler takes the machine's stack in the same form")]
    pub(super) fn ret_mathj2(&mut self, frames: &mut Vec<Frame>, code: &Rc<Code>, a: BCNum, v: BCNum, Ghost(pop): Ghost<MPop>, Ghost(cx): Ghost<MCx>) -> (r: (Step, Ghost<MG>))
        requires
            old(self).inv(),
            frames_ok(old(frames)@, old(self).eval_depth, cx.d0),
            wants(old(frames)@, cx.d0),
            v.scale <= BC_SCALE_MAX,
            a.scale <= BC_SCALE_MAX,
        ensures
            final(self).inv(),
            frames_ok(final(frames)@, final(self).eval_depth, cx.d0),
            step_ok(r.0, final(frames)@, cx.d0),
            m_after(*old(self), old(frames)@, *code, cx.nodes, Frame::MathJ2(a), v, pop.k, pop.ks, pop.x, cx.goal) ==> m_step(*final(self), final(frames)@, *code, cx.nodes, r.0, r.1@, cx.goal, cx.d0),
    {
        let ghost k = pop.k; let ghost ks1 = pop.ks; let ghost x = pop.x; let ghost nodes = cx.nodes; let ghost goal = cx.goal;
        let ghost hyp = m_after(*self, frames@, *code, nodes, Frame::MathJ2(a), v, k, ks1, x, goal);
        let ghost y = apply(k, x);
        let ghost sa = match k { K::MathJ2(_, a) => a, _ => x.val };
        proof { if hyp { lemma_den_done(ks1, y); } }
        let r = self.finish_bessel(&a, &v, Ghost(sa), Ghost(x.val), Ghost(x.st));
        (Step::Ret(r), Ghost(MG { nodes: nodes, ks: ks1, s: x.st, x: y }))
    }
}

/// The production result of a `-l` function as an evaluation result.
pub(crate) open spec fn as_bc(res: Result<BCNum, RuntimeError>) -> Result<BCNum, BcError> {
    match res {
        Ok(v) => Ok(v),
        Err(kind) => Err(BcError::Runtime { kind, func: None }),
    }
}

/// A result of `-l`'s function that matches the specification's `math_call` corresponds to its
/// `math_er`.
proof fn lemma_math_value(e: Evaluator, st: SpecState, res: Result<BCNum, RuntimeError>, name: Seq<u8>, a: SpecNum, b: SpecNum, s: u32)
    requires
        e.inv(),
        r_state(e, st),
        st.scale == s,
        e.scale == s,
        math_matches(res, name, a, b, s),
    ensures
        r_result(as_bc(res), e, math_er(st, name, a, b), e.eval_depth),
{
    assert(with_depth(st, e.eval_depth as u64) == st);
}

} // verus!
