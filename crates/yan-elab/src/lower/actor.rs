use super::*;

impl Lower<'_, '_, '_> {
    /// `h.f(args)` on an `Actor[S]` calls the handler `def f(var self: S, ...)` (R435) on the
    /// actor's state: `take` it, run the handler, then `put` or `settle` it back with the outcome.
    pub(super) fn handler_call(
        &mut self,
        b: &j::Expr,
        m: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<Option<(Rhs, Ty, Option<Ty>)>> {
        if let j::ExprKind::Call(f, hs) = &b.kind
            && matches!(&f.kind, j::ExprKind::Attr(a, op, _) if op == "send"
                && matches!(&a.kind, j::ExprKind::Name(n) if n == "actor" && !self.locals.contains_key(n)))
            && let [h] = &hs[..]
            && h.name.is_none()
            && let j::ArgKind::Expr(h) = &h.kind
        {
            return self.send_call(h, m, args, at).map(Some);
        }
        let (kind, ts, remote) = match self.ty_of_local(b) {
            Some(Ty::Coll(k @ ("Actor" | "SendOnly"), ts)) => (k, ts, false),
            Some(Ty::Coll("Remote", r)) => match r.into_iter().next() {
                Some(Ty::Coll("Actor", ts)) => ("Actor", ts, true),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let (state, policy) = (ts[0].clone(), ts[1].clone());
        let Some(sig) = self
            .g
            .fns
            .get(m)
            .filter(|s| s.params.first().is_some_and(|p| p.ty == state))
            .cloned()
        else {
            return Ok(None);
        };
        // A message crosses to the actor's task, so every capability the handler uses is Send: a
        // thread-affine library's is not (RFC 0135 D4). Every argument is Send too (6.4), checked
        // once by its own type in Yan Core (`yan_check::actor_msg`), where a generic handler's
        // instantiation is known (#4371).
        let g = self.g;
        let send = |t: &y::Type| yan_core::auto_traits::auto_traits(&|n| g.decl(n), t).send;
        for c in &sig.caps {
            let t = sig.cap_trait(c);
            if !send(&y::Type::Named(y::Named {
                path: vec![t.clone()],
                args: Vec::new(),
            })) {
                let msg = yan_diag::message("E415.thread_affine_actor", &[("cap", c), ("m", m)]);
                self.err("E415", at, msg);
            }
        }
        if kind == "SendOnly"
            && !matches!((&b.kind, &self.sent_through), (j::ExprKind::Name(n), Some(s)) if n == s)
        {
            self.err(
                "E201",
                at,
                yan_diag::message("E201.sendonly_handle_send", &[("m", m)]),
            );
            return Ok(Some((
                Rhs::Atom(Atom::Lit(Literal::Unit, at)),
                Ty::Err,
                None,
            )));
        }
        let reentrant = self.g.reentrant.contains(m);
        let mut fail = actor_fail(self.g, sig.fail.as_ref());
        let (mut h, _) = self.atom(b, None)?;
        // A call through `Remote` fails `RemoteError` too (R408, RFC 0063 D4) and runs on the
        // actor's home node (D1).
        if remote {
            if !self
                .sig
                .caps
                .iter()
                .chain(&self.handlers)
                .any(|c| c == "cluster")
            {
                self.err("E301", at, yan_diag::message("E301", &[("m", m)]));
            }
            if let Ty::Union(ms) = &mut fail {
                for f in crate::stdlib::TRANSPORT {
                    crate::union_add(ms, self.g.std_ty_of(f));
                }
            }
            let actor = Ty::Coll("Actor", vec![state.clone(), policy.clone()]);
            let c = call(
                "std.cluster.reach",
                vec![state.targ(), policy.targ()],
                vec![let_arg(h)],
                at,
            );
            h = self.tmp(&actor, Rhs::Call(c), at);
        }
        let took = Ty::Result(Box::new(state.clone()), Box::new(fail.clone()));
        let take = call(
            "std.actor.take",
            vec![state.targ(), policy.targ(), fail.targ()],
            vec![let_arg(h.clone())],
            at,
        );
        let took = self.tmp(&took, Rhs::Call(take), at);
        let (v, rt) = self.join(at, |l, k| {
            let (o, s) = (l.fresh("o"), l.fresh("s"));
            let mut ret = Ty::Err;
            let ok = l.block_with(|l| {
                l.declare(&o, state.clone());
                l.bind(
                    &s,
                    true,
                    &state,
                    Rhs::Atom(Atom::Name(o.clone(), at)),
                    at,
                    at,
                );
                let recv = j::Expr {
                    kind: j::ExprKind::Name(s.clone()),
                    span: b.span,
                    paren: false,
                };
                let (mut r, t, e) = l.call_sig(m, &sig, Some(&recv), args, at)?;
                let mut copies = Vec::new();
                if remote && let Rhs::Call(c) = &mut r {
                    let ps: Vec<Ty> = sig.params.iter().map(|p| p.ty.clone()).collect();
                    copies = l.remote_args(c, &ps)?;
                }
                let rt = Ty::Result(Box::new(t.clone()), Box::new(fail.clone()));
                ret = rt.clone();
                let back = Atom::Name(s.clone(), at);
                let rest = |l: &mut Self, k: &str| -> R<()> {
                    let (e, r) = match r {
                        // It lends the state back at each suspension (9.6).
                        Rhs::Call(mut c) if reentrant => {
                            c.path = vec![super::reentrant::lent_name(m)];
                            c.targs.push(policy.targ());
                            c.args.push(let_arg(h.clone()));
                            (Some(fail.clone()), Rhs::Call(c))
                        }
                        r => (e, r),
                    };
                    let out = match (e, r) {
                        (Some(e), Rhs::Call(c)) => {
                            let tried = Ty::Result(Box::new(t.clone()), Box::new(e.clone()));
                            let mut tried_a = l.tmp(&tried, Rhs::Try(c), at);
                            if remote {
                                tried_a = l.remote_wire(&tried, tried_a, true, at)?;
                            }
                            let inback = l.inout_replies(&copies)?;
                            let tried = tried_a;
                            let targs =
                                vec![state.targ(), policy.targ(), t.targ(), e.targ(), fail.targ()];
                            let args = vec![let_arg(h.clone()), sink_arg(back), sink_arg(tried)];
                            let c = call("std.actor.settle", targs, args, at);
                            let settled = l.tmp(&rt, Rhs::Call(c), at);
                            let out = l.arrive(&rt, settled, remote, at);
                            l.commit_inouts(inback);
                            out
                        }
                        (Some(_), _) => {
                            return unsupported(yan_diag::message(
                                "E017.fallible_handler_call",
                                &[],
                            ));
                        }
                        (None, r) => {
                            let mut v = l.tmp(&t, r, at);
                            if remote {
                                v = l.remote_wire(&t, v, true, at)?;
                            }
                            let inback = l.inout_replies(&copies)?;
                            let put = call(
                                "std.actor.put",
                                vec![state.targ(), policy.targ()],
                                vec![let_arg(h.clone()), sink_arg(back)],
                                at,
                            );
                            l.emit(StmtKind::Rhs(Rhs::Call(put)), at);
                            let ok = l.tmp(&rt, ctor("Ok", "value", v), at);
                            let out = l.arrive(&rt, ok, remote, at);
                            l.commit_inouts(inback);
                            out
                        }
                    };
                    l.jump(k, out, at);
                    Ok(())
                };
                // An argument that cannot be encoded fails the call before the handler runs (R408).
                if remote {
                    let none = Ty::Result(Box::new(Ty::Unit), Box::new(fail.clone()));
                    let adm = call("std.cluster.admit", vec![fail.targ()], Vec::new(), at);
                    let adm = l.tmp(&none, Rhs::Call(adm), at);
                    let (u, e2) = (l.fresh("u"), l.fresh("e"));
                    let (v2, _) = l.join(at, |l, k2| {
                        let ok2 = l.block_with(|l| {
                            l.declare(&u, Ty::Unit);
                            rest(l, k2)
                        })?;
                        let bad = l.block_with(|l| {
                            l.declare(&e2, fail.clone());
                            let put = call(
                                "std.actor.put",
                                vec![state.targ(), policy.targ()],
                                vec![let_arg(h.clone()), sink_arg(Atom::Name(s.clone(), at))],
                                at,
                            );
                            l.emit(StmtKind::Rhs(Rhs::Call(put)), at);
                            let out =
                                l.tmp(&rt, ctor("Err", "error", Atom::Name(e2.clone(), at)), at);
                            l.jump(k2, out, at);
                            Ok(())
                        })?;
                        let arm = |c: &str, f: &str, n: &str| y::Pat::Ctor {
                            path: vec![c.into()],
                            fields: Some((vec![(f.into(), y::Pat::Bind(n.into()))], false)),
                        };
                        let m = y::Stmt {
                            kind: StmtKind::Match {
                                scrutinee: adm,
                                arms: vec![
                                    (arm("Ok", "value", &u), ok2),
                                    (arm("Err", "error", &e2), bad),
                                ],
                            },
                            span: at,
                        };
                        Ok((m, rt.clone()))
                    })?;
                    l.jump(k, v2, at);
                } else {
                    rest(l, k)?;
                }
                Ok(())
            })?;
            let e = l.fresh("e");
            let err = l.block_with(|l| {
                l.declare(&e, fail.clone());
                let out = l.tmp(&ret, ctor("Err", "error", Atom::Name(e.clone(), at)), at);
                l.jump(k, out, at);
                Ok(())
            })?;
            let arm = |c: &str, f: &str, n: &str| y::Pat::Ctor {
                path: vec![c.into()],
                fields: Some((vec![(f.into(), y::Pat::Bind(n.into()))], false)),
            };
            let m = y::Stmt {
                kind: StmtKind::Match {
                    scrutinee: took,
                    arms: vec![(arm("Ok", "value", &o), ok), (arm("Err", "error", &e), err)],
                },
                span: at,
            };
            Ok((m, ret.clone()))
        })?;
        let Ty::Result(t, _) = &rt else {
            return Ok(Some((Rhs::Atom(v), Ty::Err, None)));
        };
        let t = (**t).clone();
        let c = call(
            "std.actor.reply",
            vec![t.targ(), fail.targ()],
            vec![sink_arg(v)],
            at,
        );
        Ok(Some((Rhs::Call(c), t, Some(fail))))
    }
}

/// A handler call fails with the handler's own failures plus `ActorError` (RFC 0056 D1).
pub(super) fn actor_fail(g: &Globals, own: Option<&Ty>) -> Ty {
    let mut ms = Vec::new();
    let actor = crate::stdlib::ACTOR_ERROR.map(|f| g.std_ty_of(f));
    for t in own.into_iter().cloned().chain(actor) {
        crate::union_add(&mut ms, t);
    }
    Ty::Union(ms)
}

fn ctor(name: &str, field: &str, a: Atom) -> Rhs {
    Rhs::Ctor(y::Ctor::Named {
        path: vec![name.into()],
        targs: Vec::new(),
        fields: vec![(field.into(), a)],
    })
}

impl Lower<'_, '_, '_> {
    /// `actor.spawn(state, capacity=1024)` moves `state` into a new actor (R956) whose overflow
    /// policy is the one the expected type names (R974).
    pub(super) fn spawn_call(
        &mut self,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let (state, cap) = match args {
            [s] if s.name.is_none() => (arg_expr(s), None),
            [s, c] if s.name.is_none() && c.name.as_deref().is_none_or(|n| n == "capacity") => {
                (arg_expr(s), arg_expr(c))
            }
            _ => (None, None),
        };
        let Some(state) = state else {
            self.err("E201", at, yan_diag::message("E201.actor_spawn_takes", &[]));
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        let (state, st) = self.atom(state, None)?;
        let cap = self.capacity(cap, at)?;
        let (p, code) = self.policy(want, at);
        let c = call(
            "std.actor.spawn_as",
            vec![st.targ(), p.targ()],
            vec![sink_arg(state), let_arg(cap), let_arg(code)],
            at,
        );
        Ok((Rhs::Call(c), Ty::Coll("Actor", vec![st, p]), None))
    }

    /// `actor.send_only(h)`: the same handle as a `SendOnly[S, P]`, which sends but cannot call
    /// (R975).
    pub(super) fn send_only_call(&mut self, args: &[j::Arg], at: Span) -> R<(Rhs, Ty, Option<Ty>)> {
        let h = match args {
            [h] if h.name.is_none() => arg_expr(h),
            _ => None,
        };
        let typed = match h {
            Some(h) => {
                let (a, t) = self.atom(h, None)?;
                match t {
                    Ty::Coll("Actor", ts) => Some((a, ts)),
                    _ => None,
                }
            }
            None => None,
        };
        let Some((h, ts)) = typed else {
            self.err("E201", at, yan_diag::message("E201.actor_send_takes", &[]));
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        let c = call(
            "std.actor.send_only",
            ts.iter().map(Ty::targ).collect(),
            vec![let_arg(h)],
            at,
        );
        Ok((Rhs::Call(c), Ty::Coll("SendOnly", ts), None))
    }

    fn capacity(&mut self, cap: Option<&j::Expr>, at: Span) -> R<Atom> {
        Ok(match cap {
            Some(e) => {
                let (c, ct) = self.atom(e, Some(&Ty::Int))?;
                self.expect(&ct, &Ty::Int, e.span);
                c
            }
            None => Atom::Lit(Literal::Int("1024".into()), at),
        })
    }

    /// The overflow policy `P` of the `Actor[S, P]` a spawn is expected to make, `Block` when
    /// none is expected, and its runtime code. Any but `Block` needs `uses nondet` (R974, E709).
    fn policy(&mut self, want: Option<&Ty>, at: Span) -> (Ty, Atom) {
        let p = match want {
            Some(Ty::Coll("Actor", ts)) => ts[1].clone(),
            _ => Ty::Data("Block".into()),
        };
        // `Actor[S]` is `Actor[S, Block]` also beside a module's own `Block`; any other type of the module's own is no
        // policy, whatever its name.
        let code = match &p {
            Ty::Err => Some(0),
            Ty::Data(n) if n == "Block" => Some(0),
            p => (yan_core::nondet::POLICIES.iter()).position(|q| self.g.is_std(p, q)),
        };
        let Some(code) = code else {
            let t = self.ty_text(&p);
            self.err(
                "E201",
                at,
                yan_diag::message("E201.overflow_policy_p", &[("t", &t)]),
            );
            return (Ty::Err, Atom::Lit(Literal::Int("0".into()), at));
        };
        if code != 0 && !self.sig.caps.iter().any(|c| c == "nondet") {
            self.err(
                "E709",
                at,
                yan_diag::message("E709", &[("code", yan_core::nondet::POLICIES[code])]),
            );
        }
        (p, Atom::Lit(Literal::Int(code.to_string()), at))
    }
}

impl Lower<'_, '_, '_> {
    /// `actor.send(h).f(args)` (R813): move the arguments now and enqueue `lambda: h.f(args)` in
    /// the actor's mailbox; the actor runs it when it is next scheduled.
    fn send_call(
        &mut self,
        h: &j::Expr,
        m: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let (ha, ht) = self.atom(h, None)?;
        // A send through `Remote` crosses nodes, so it is faulted at admission (RFC 0063 D5);
        // the message itself runs on the plain handle.
        let (ha, ht, remote) = match ht {
            Ty::Coll("Remote", r)
                if matches!(r.first(), Some(Ty::Coll("Actor" | "SendOnly", _))) =>
            {
                let inner = r.into_iter().next().expect("matched");
                if !self
                    .sig
                    .caps
                    .iter()
                    .chain(&self.handlers)
                    .any(|c| c == "cluster")
                {
                    self.err(
                        "E301",
                        at,
                        yan_diag::message("E301.sent_through_remote", &[("m", m)]),
                    );
                }
                let Ty::Coll(_, ts) = &inner else {
                    unreachable!("matched")
                };
                let c = call(
                    "std.cluster.handle",
                    vec![ts[0].targ(), ts[1].targ()],
                    vec![let_arg(ha.clone())],
                    at,
                );
                let plain = self.tmp(&inner, Rhs::Call(c), at);
                let rt = Ty::Coll("Remote", vec![inner]);
                (plain, rt, Some(ha))
            }
            ht => (ha, ht, None),
        };
        let remote_h = remote;
        let ht = match &ht {
            Ty::Coll("Remote", r) => r[0].clone(),
            _ => ht,
        };
        let Ty::Coll("Actor" | "SendOnly", ts) = &ht else {
            self.err(
                "E201",
                h.span,
                yan_diag::message("E201.actor_send_takes_2", &[]),
            );
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        let sig = self
            .g
            .fns
            .get(m)
            .filter(|s| s.params.first().is_some_and(|p| p.ty == ts[0]))
            .cloned();
        match sig {
            None => {
                return unsupported(yan_diag::message("E017.actor_send_name", &[]));
            }
            Some(s) if s.ret != Ty::Unit || s.fail.is_some() => {
                let what = match (&s.ret, &s.fail) {
                    (Ty::Unit, Some(e)) => format!("fails `{}`", self.ty_text(e)),
                    (t, _) => format!("returns `{}`", self.ty_text(t)),
                };
                self.err(
                    "E729",
                    at,
                    yan_diag::message("E729", &[("m", m), ("what", &what)]),
                );
                return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
            }
            // R397 runs a message under its supervisor's capabilities, which no actor holds yet;
            // the sender's would escape in the message (E306).
            Some(s) if !s.caps.is_empty() => {
                return unsupported(yan_diag::message("E017.actor_send_handler", &[]));
            }
            Some(_) => {}
        }
        let name = |n: String, span: Span| j::Expr {
            kind: j::ExprKind::Name(n),
            span,
            paren: false,
        };
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        // The message borrows the handle, which does not own the actor (9.6), so the sender
        // keeps it. The message outlives the call, so it takes the handle a `var` holds now, not
        // the `var` (R1587).
        let ha = match ha {
            Atom::Name(n, sp) if self.by_reference(&n) => {
                self.copied_key(Atom::Name(n, sp), &ht, at)
            }
            a => a,
        };
        let hn = match ha {
            Atom::Name(n, _) => n,
            a => {
                let n = self.fresh("h");
                self.bind(&n, false, &ht, Rhs::Atom(a), at, at);
                n
            }
        };
        let hv = Atom::Name(hn.clone(), at);
        // The arguments move into a tuple that the message takes, or that a failed send returns
        // in `Undelivered.args` (R976).
        let mut moved = Vec::with_capacity(args.len());
        let mut keys = Vec::with_capacity(args.len());
        let mut tys = Vec::with_capacity(args.len());
        for a in args {
            let j::ArgKind::Expr(e) = &a.kind else {
                return unsupported(yan_diag::message("E017.reference_argument_actor", &[]));
            };
            let (v, t) = self.atom(e, None)?;
            let n = self.fresh("m");
            self.bind(&n, false, &t, Rhs::Atom(v), e.span, e.span);
            moved.push(name(n, e.span));
            keys.push(a.name.clone());
            tys.push(t);
        }
        // The request is faulted once the arguments are evaluated, then each one is encoded: one
        // the codec rejects fails the send `SchemaMismatch` (R408).
        if let Some(rh) = &remote_h {
            let f = call(
                "std.cluster.fault_send",
                vec![ts[0].targ(), ts[1].targ()],
                vec![let_arg(rh.clone())],
                at,
            );
            self.emit(StmtKind::Rhs(Rhs::Call(f)), at);
            for (m, t) in moved.iter_mut().zip(&tys) {
                let sp = m.span;
                let Atom::Name(n, _) = self.send_wire(t, m.clone(), sp)? else {
                    unreachable!("a temporary is a name")
                };
                *m = name(n, sp);
            }
        }
        let (tup, at_ty) = self.atom(&ex(j::ExprKind::Tuple(moved)), None)?;
        let tup = self.tmp(&at_ty, Rhs::Atom(tup), at);
        let pn = self.fresh("a");
        let unpacked = keys
            .into_iter()
            .enumerate()
            .map(|(i, key)| j::Arg {
                name: key,
                kind: j::ArgKind::Expr(ex(j::ExprKind::Index(
                    Box::new(name(pn.clone(), at)),
                    Box::new(ex(j::ExprKind::Lit(j::Lit::Int(i.to_string())))),
                ))),
                span: at,
            })
            .collect();
        let handler = ex(j::ExprKind::Attr(
            Box::new(name(hn.clone(), h.span)),
            m.into(),
            at,
        ));
        let msg = ex(j::ExprKind::Call(Box::new(handler), unpacked));
        // A sent handler has no failure of its own, and an admitted message runs on an idle
        // actor, so the call's `ActorError` cannot occur; a stopped actor drops it (R813).
        let none = j::Fallback::Bind(self.fresh("e"), ex(j::ExprKind::Lit(j::Lit::None)));
        let body = ex(j::ExprKind::Fallback(Box::new(msg), Box::new(none)));
        let want = Ty::Fn(
            crate::ty::FnKind::default(),
            vec![at_ty.clone()],
            Box::new(Ty::Unit),
            None,
            None,
        );
        let was = self.sent_through.replace(hn);
        let clo = self.lambda(&[pn], &body, Some(&want));
        self.sent_through = was;
        let (clo, ct) = clo?;
        let clo = self.tmp(&ct, clo, at);
        let mut reason = send_reasons(self.g, &ts[1]);
        if remote_h.is_some() {
            let mut ms = match reason {
                Ty::Union(ms) => ms,
                r => vec![r],
            };
            for f in crate::stdlib::TRANSPORT {
                crate::union_add(&mut ms, self.g.std_ty_of(f));
            }
            reason = Ty::Union(ms);
        }
        let fail = Ty::Coll("Undelivered", vec![at_ty.clone(), reason.clone()]);
        let c = call(
            "std.actor.send",
            vec![ts[0].targ(), ts[1].targ(), at_ty.targ(), fail.targ()],
            vec![let_arg(hv), sink_arg(tup), sink_arg(clo)],
            at,
        );
        Ok((Rhs::Call(c), Ty::Unit, Some(fail)))
    }
}

/// Why a send under policy `p` can fail (R976), each failure std's whatever the module
/// declares (#4145).
fn send_reasons(g: &Globals, p: &Ty) -> Ty {
    let [stopped, timeout, cancelled, _] = crate::stdlib::ACTOR_ERROR.map(|f| g.std_ty_of(f));
    match p {
        p if g.is_std(p, "Reject") => Ty::Union(vec![stopped, g.std_ty_of(crate::stdlib::FULL)]),
        p if g.is_std(p, "DropOldest") || g.is_std(p, "DropNew") => stopped,
        _ => Ty::Union(vec![stopped, timeout, cancelled]),
    }
}

impl Lower<'_, '_, '_> {
    /// `with supervisor(spec): body`: the actors started in `body` are children of a supervisor
    /// with `spec`, stopped in shutdown order when `body` ends (9.6).
    pub(super) fn with_supervisor(&mut self, spec: &j::Expr, body: &j::Block, at: Span) -> R<()> {
        let want = self.g.std_ty("Supervisor");
        let (a, t) = self.atom(spec, Some(&want))?;
        self.expect(&t, &want, spec.span);
        let b = self.block(&body.stmts)?;
        self.emit(
            StmtKind::With {
                name: "supervisor".into(),
                dyn_: false,
                handler: a,
                body: b,
            },
            at,
        );
        Ok(())
    }
}

impl Lower<'_, '_, '_> {
    /// `actor.start(ChildSpec(f, (args...), restart=permanent), capacity=1024)`: a restartable
    /// child whose every start calls the top-level `f(args)`, the arguments evaluated once (R958).
    pub(super) fn start_call(
        &mut self,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let (spec, cap) = match args {
            [s] if s.name.is_none() => (arg_expr(s), None),
            [s, c] if s.name.is_none() && c.name.as_deref().is_none_or(|n| n == "capacity") => {
                (arg_expr(s), arg_expr(c))
            }
            _ => (None, None),
        };
        let parts = spec.and_then(|e| match &e.kind {
            j::ExprKind::Call(f, cargs)
                if matches!(&f.kind, j::ExprKind::Name(n) if n == "ChildSpec") =>
            {
                child_spec(cargs)
            }
            _ => None,
        });
        let Some((f, fargs, restart)) = parts else {
            self.err("E201", at, yan_diag::message("E201.actor_start_takes", &[]));
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        let Some(sig) = self.g.fns.get(f.0.as_str()).cloned() else {
            self.err(
                "E201",
                f.1,
                yan_diag::message(
                    "E201.start_childspec_top",
                    &[("function", &f.0.to_string())],
                ),
            );
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        if sig.fail.is_some() {
            return unsupported(yan_diag::message("E017.childspec_start_function", &[]));
        }
        // R958 gives a start the capabilities of the scope that binds the supervisor, which no
        // actor holds yet; the starter's would escape in the child.
        if !sig.caps.is_empty() {
            return unsupported(yan_diag::message("E017.childspec_start_function_2", &[]));
        }
        let name = |n: String, span: Span| j::Expr {
            kind: j::ExprKind::Name(n),
            span,
            paren: false,
        };
        let mut moved = Vec::with_capacity(fargs.len());
        for e in fargs {
            let (v, t) = self.atom(e, None)?;
            let n = self.fresh("a");
            self.bind(&n, false, &t, Rhs::Atom(v), e.span, e.span);
            moved.push(j::Arg {
                name: None,
                kind: j::ArgKind::Expr(name(n, e.span)),
                span: e.span,
            });
        }
        let body = j::Expr {
            kind: j::ExprKind::Call(Box::new(name(f.0.clone(), f.1)), moved),
            span: at,
            paren: false,
        };
        let state = sig.ret.clone();
        let starts = Ty::Fn(
            crate::ty::FnKind::default(),
            Vec::new(),
            Box::new(state.clone()),
            None,
            None,
        );
        let (clo, ct) = self.lambda(&[], &body, Some(&starts))?;
        let clo = self.tmp(&ct, clo, at);
        let cap = self.capacity(cap, at)?;
        let (p, code) = self.policy(want, at);
        let restart = Atom::Lit(Literal::Int(restart.to_string()), at);
        let c = call(
            "std.actor.start",
            vec![state.targ(), p.targ()],
            vec![sink_arg(clo), let_arg(restart), let_arg(cap), let_arg(code)],
            at,
        );
        Ok((Rhs::Call(c), Ty::Coll("Actor", vec![state, p]), None))
    }
}

/// The start function, its arguments and the restart type (0 `permanent`, 1 `transient`,
/// 2 `temporary`) of `ChildSpec(start, (args...), restart=...)`.
fn arg_expr(a: &j::Arg) -> Option<&j::Expr> {
    match &a.kind {
        j::ArgKind::Expr(e) => Some(e),
        _ => None,
    }
}

pub(super) fn child_spec(args: &[j::Arg]) -> Option<((String, Span), &[j::Expr], u8)> {
    let expr = arg_expr;
    let (f, a, r) = match args {
        [f, a] => (f, a, None),
        [f, a, r] if r.name.as_deref() == Some("restart") => (f, a, Some(r)),
        _ => return None,
    };
    if f.name.is_some() || a.name.is_some() {
        return None;
    }
    let j::ExprKind::Name(n) = &expr(f)?.kind else {
        return None;
    };
    let j::ExprKind::Tuple(xs) = &expr(a)?.kind else {
        return None;
    };
    let restart = match r {
        None => 0,
        Some(r) => match &expr(r)?.kind {
            j::ExprKind::Name(r) if r == "permanent" => 0,
            j::ExprKind::Name(r) if r == "transient" => 1,
            j::ExprKind::Name(r) if r == "temporary" => 2,
            _ => return None,
        },
    };
    Some(((n.clone(), expr(f)?.span), xs, restart))
}
