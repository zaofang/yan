use super::*;

impl Lower<'_, '_, '_> {
    /// `e` with its indexes lowered once, left to right, into temporaries when one of them
    /// calls anything, so a target that is both read and written evaluates its indexes once
    /// and in order (R457, #3489).
    fn pinned_place(&mut self, e: &j::Expr) -> R<j::Expr> {
        fn calls(e: &j::Expr) -> bool {
            match &e.kind {
                j::ExprKind::Index(b, k) => calls(b) || super::borrows::has_call(k),
                j::ExprKind::Attr(b, ..) => calls(b),
                _ => false,
            }
        }
        if calls(e) {
            self.pinned(e)
        } else {
            Ok(e.clone())
        }
    }

    fn pinned(&mut self, e: &j::Expr) -> R<j::Expr> {
        let kind = match &e.kind {
            j::ExprKind::Index(b, k) => {
                let b = self.pinned(b)?;
                // A dict key is lowered at the key type, so `d[0 + 0]` of a `dict[uint8, _]` is
                // a `uint8` as it is unpinned.
                let key = match self.ty_of_local(&b) {
                    Some(Ty::Dict(k, _)) => Some(*k),
                    _ => None,
                };
                // The parts of an array's tuple index are pinned each, so it stays a tuple.
                let k = match &k.kind {
                    j::ExprKind::Tuple(xs) => j::Expr {
                        kind: j::ExprKind::Tuple(
                            xs.iter()
                                .map(|x| self.pinned_index(x, None))
                                .collect::<R<_>>()?,
                        ),
                        ..(**k).clone()
                    },
                    _ => self.pinned_index(k, key.as_ref())?,
                };
                j::ExprKind::Index(Box::new(b), Box::new(k))
            }
            j::ExprKind::Attr(b, n, at) => {
                j::ExprKind::Attr(Box::new(self.pinned(b)?), n.clone(), *at)
            }
            _ => return Ok(e.clone()),
        };
        Ok(j::Expr { kind, ..e.clone() })
    }

    /// An index read before a later index's call: a name of a copy type is copied too, since
    /// the call can change it through `&`.
    fn pinned_index(&mut self, k: &j::Expr, want: Option<&Ty>) -> R<j::Expr> {
        if let j::ExprKind::Name(n) = &k.kind
            && self.locals.get(n).is_some_and(|l| l.ty.is_copy())
        {
            let (a, t) = self.atom(k, want)?;
            let v = self.fresh("t");
            self.bind(&v, false, &t, Rhs::Atom(a), k.span, k.span);
            return Ok(j::Expr {
                kind: j::ExprKind::Name(v),
                span: k.span,
                paren: false,
            });
        }
        self.reusable_as(k, want)
    }

    /// Lowers `s`; the views its expressions make are found before it lowers, against the
    /// borrows that stand before it, and checked after, beside what its calls report (E402).
    pub(super) fn stmt_inner(&mut self, s: &j::Stmt) -> R<()> {
        let loans = self.statement_loans(s);
        let r = self.stmt_lowered(s);
        self.report_loans(loans);
        r
    }

    fn stmt_lowered(&mut self, s: &j::Stmt) -> R<()> {
        use j::StmtKind as K;
        let at = s.span;
        if !self.open.is_empty() {
            self.learn(s);
        }
        if let Some(inlined) = self.inline_sub(s) {
            for t in inlined? {
                self.stmt(&t)?;
            }
            return Ok(());
        }
        match &s.kind {
            K::Pass | K::Reveal(_) | K::Yield(_) => {}
            K::Expr(e) | K::Return(Some(e)) if matches!(e.kind, j::ExprKind::Hole) => {
                self.hole(e.span);
            }
            K::Ghost { name, .. } => {
                self.ghosts.insert(name.clone());
            }
            K::Expr(j::Expr {
                kind: j::ExprKind::Stage(x),
                ..
            }) if matches!(&x.kind, j::ExprKind::Call(f, _) if matches!(&f.kind, j::ExprKind::Name(n) if n == "compile_error" || n == "compile_warn")) =>
            {
                let j::ExprKind::Call(f, args) = &x.kind else {
                    unreachable!("matched")
                };
                let msg = match args.as_slice() {
                    [
                        j::Arg {
                            kind:
                                j::ArgKind::Expr(j::Expr {
                                    kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                                    ..
                                }),
                            ..
                        },
                    ] => value.clone(),
                    _ => return unsupported(yan_diag::message("E017.compile_error_other", &[])),
                };
                let item = self.item.clone();
                if matches!(&f.kind, j::ExprKind::Name(n) if n == "compile_error") {
                    // In a type function it is raised when the application reaches it (10.4).
                    if self.g.stage0_fn(&item) {
                        let arg = Arg::Value(y::Conv::Let, Atom::Lit(Literal::Str(msg), at), at);
                        let c = call("std.meta.compile_error", vec![], vec![arg], at);
                        self.emit(StmtKind::Rhs(Rhs::Call(c)), at);
                    } else {
                        self.cx.err("E270", at, &item, msg);
                    }
                } else {
                    self.cx.warn("W816", at, &item, msg);
                }
            }
            K::Expr(e) => {
                let (rhs, t) = self.rhs(e, None)?;
                if !matches!(t, Ty::Unit | Ty::Never | Ty::Err)
                    && (matches!(rhs, Rhs::Call(_)) || matches!(e.kind, j::ExprKind::Name(_)))
                {
                    let hint = if t == self.sig.ret {
                        &yan_diag::message("stmt_form.loop_does_yield", &[])
                    } else {
                        ""
                    };
                    self.err(
                        "E312",
                        at,
                        yan_diag::message(
                            "E312",
                            &[("t", &self.ty_text(&t).to_string()), ("hint", hint)],
                        ),
                    );
                }
                if !matches!(rhs, Rhs::Atom(_)) {
                    // A discarded copy is reported at the `copy` expression (E416).
                    let sp = if matches!(rhs, Rhs::Copy(_)) {
                        e.span
                    } else {
                        at
                    };
                    self.emit(StmtKind::Rhs(rhs), sp);
                }
            }
            K::Assign { target, ty, value } => {
                // `x = x + e` and `x += e` elaborate alike; the mark keeps the written form.
                if let j::ExprKind::Binary(op, lhs, _) = &value.kind
                    && ["+", "-", "*", "/", "//", "%"].contains(op)
                    && same_place(lhs, target)
                {
                    self.cx.marks.push(crate::marks::Pending {
                        span: at,
                        kind: crate::marks::Kind::Stmt,
                        call: None,
                        mark: yan_surface::Mark::Expanded,
                    });
                }
                // An annotated assignment to a bound local assigns that local (R214, #3437):
                // `assign` checks the annotation, and the loans are those of the assignment.
                let ann = match &target.kind {
                    j::ExprKind::Name(n) if self.locals.contains_key(n) => None,
                    _ => ty.as_ref(),
                };
                let mut borrowed = self.assigned_by(target, value, ann);
                let mut parts = self.unpacked(target, value);
                self.guard_escape_expr(value);
                self.try_lock_named(value);
                self.target_exclusive(target, false, at);
                self.assign(target, ty.as_ref(), value, at)?;
                self.after_call(&mut borrowed, value, ann);
                self.after_call_unpacked(&mut parts, target, value);
                // `assign` resolved the annotation: the new binding lends at its own type.
                if ann.is_some()
                    && let Some(t) = self.ty_of_local(target)
                {
                    self.lend_into(&mut borrowed, value, &t);
                }
                match &target.kind {
                    j::ExprKind::Tuple(_) => self.note_unpack(parts),
                    j::ExprKind::Name(n) => {
                        // An annotated name is a new binding, never a parameter.
                        if ann.is_none()
                            && let Some(from) = &borrowed
                        {
                            self.leaves_through(n, from, value.span);
                        }
                        self.note_borrow(n, borrowed)
                    }
                    _ => self.note_place_store(target, borrowed, value.span),
                }
            }
            K::Bind {
                mutable,
                target,
                target_span,
                ty,
                value,
                ..
            } => {
                if self.locals.contains_key(target) {
                    self.err(
                        "E230",
                        *target_span,
                        yan_diag::message("E230.already_bound_pick", &[("target", target)]),
                    );
                    return Ok(());
                }
                let t = j::Expr {
                    kind: j::ExprKind::Name(target.clone()),
                    span: *target_span,
                    paren: false,
                };
                let mut borrowed = self.borrowed_by(value, ty.as_ref());
                self.guard_escape_expr(value);
                if !target
                    .strip_prefix('_')
                    .is_some_and(|t| t.starts_with(super::matching::TRY_LOCK_TMP))
                {
                    self.try_lock_named(value);
                }
                // The declaration says, not the name: a `let` of the same name in a sibling
                // branch does not make this `var` immutable.
                if *mutable {
                    self.mutable.insert(target.clone());
                } else {
                    self.mutable.remove(target);
                }
                self.assign(&t, ty.as_ref(), value, at)?;
                self.after_call(&mut borrowed, value, ty.as_ref());
                self.note_borrow(target, borrowed);
            }
            K::AugAssign { target, op, value } => {
                let op: &'static str = op.trim_end_matches('=');
                if !["+", "-", "*", "/", "//", "%"].contains(&op) {
                    return unsupported(yan_diag::message("E017.message_2", &[("op", op)]));
                }
                // The target is read and written, so its place is chosen once (R457, #3489).
                let target = &self.pinned_place(target)?;
                let bin = j::Expr {
                    kind: j::ExprKind::Binary(
                        op,
                        Box::new(target.clone()),
                        Box::new(value.clone()),
                    ),
                    span: value.span,
                    paren: false,
                };
                if let j::ExprKind::Index(d, k) = &target.kind
                    && let Some(Ty::Dict(kt, vt)) = self.ty_of_local(d)
                {
                    self.insert_default(d, k, &kt, &vt, at)?;
                }
                self.target_exclusive(target, true, at);
                self.assign(target, None, &bin, at)?;
            }
            K::Return(e) => {
                let want = self.sig.ret.clone();
                let a = match e {
                    None => Atom::Lit(Literal::Unit, at),
                    Some(e) => {
                        let seen = self.cx.diags.len();
                        self.view_escape(e);
                        let checked = self.cx.diags.len() > seen;
                        let lowered = &self.become_in_ctor(e, true);
                        let (a, t) = self.atom(lowered, Some(&want))?;
                        self.expect(&t, &want, lowered.span);
                        self.guard_escape(&t, lowered.span);
                        self.implicit_copy(&a, &t, lowered.span);
                        self.escape_after_call(lowered, checked);
                        a
                    }
                };
                self.ret(a, at)?;
            }
            K::Fail(e) => {
                let want = self.sig.fail.clone();
                if want.is_none() && !self.inferring() {
                    return unsupported(yan_diag::message("E017.fail_function_without", &[]));
                }
                let (a, t) = self.atom(e, want.as_ref())?;
                match &want {
                    Some(want) => self.expect(&t, want, e.span),
                    // The failure of a function whose `fail` is inferred (15.3).
                    None => self.raise(&t, at),
                }
                self.emit(StmtKind::Fail(a), at);
            }
            K::Become(e) => {
                // A `become` returns its callee's result, so it is checked as that value
                // returned (#3343).
                let seen = self.cx.diags.len();
                self.view_escape(e);
                let checked = self.cx.diags.len() > seen;
                self.in_become = true;
                let r = self.rhs(e, None);
                self.in_become = false;
                let (rhs, _) = r?;
                self.escape_after_call(e, checked);
                let Rhs::Call(c) = rhs else {
                    return unsupported(yan_diag::message("E017.become_constructor", &[]));
                };
                self.emit(StmtKind::Become(c), at);
            }
            K::Break | K::Continue
                if self
                    .stage_loops
                    .last()
                    .is_some_and(|&(l, _)| l == self.loops.len()) =>
            {
                if self
                    .stage_loops
                    .last()
                    .is_some_and(|&(_, d)| d != self.scopes.len())
                {
                    return crate::refuse("E341", yan_diag::message("E341", &[]));
                }
                self.stage_jump = Some(matches!(s.kind, K::Break));
            }
            K::Break | K::Continue | K::BreakTo(_) | K::ContinueTo(_) => {
                let label = match &s.kind {
                    K::BreakTo(n) | K::ContinueTo(n) => self
                        .loops
                        .iter()
                        .rev()
                        .find(|(_, name, _)| name.as_ref() == Some(n))
                        .map(|(l, _, d)| (l.clone(), *d)),
                    _ => self.loops.last().map(|(l, _, d)| (l.clone(), *d)),
                };
                let Some((label, depth)) = label else {
                    return unsupported(yan_diag::message("E017.break_outside_loop", &[]));
                };
                let now = self.loans_at(depth);
                super::borrows::join_loans(self.jumped.entry(label.clone()).or_default(), &now);
                if matches!(s.kind, K::Continue | K::ContinueTo(_)) {
                    super::borrows::join_loans(
                        self.continued.entry(label.clone()).or_default(),
                        &now,
                    );
                }
                let kind = if matches!(s.kind, K::Break | K::BreakTo(_)) {
                    StmtKind::Break { label, value: None }
                } else {
                    StmtKind::Continue { label }
                };
                self.emit(kind, at);
            }
            K::Assert(e) => {
                let a = self.cond(e)?;
                self.emit(StmtKind::Assert(y::Expr::Atom(a)), at);
            }
            K::Unreachable => self.emit(StmtKind::Unreachable, at),
            K::If { arms, els } => self.if_(arms, els.as_ref(), at)?,
            K::While {
                label: name,
                cond,
                body,
                ..
            } => {
                self.unnarrow_loop(name.as_deref(), Some(cond), &[], body);
                let label = self.label();
                self.loops
                    .push((label.clone(), name.clone(), self.scopes.len()));
                let before = self.loop_entry(at);
                let b = self.block_with(|l| {
                    let c = l.cond(cond)?;
                    let stop = y::Block {
                        stmts: vec![y::Stmt {
                            kind: StmtKind::Break {
                                label: label.clone(),
                                value: None,
                            },
                            span: at,
                        }],
                    };
                    l.emit(
                        StmtKind::If {
                            cond: c,
                            then: y::Block { stmts: Vec::new() },
                            els: Some(stop),
                        },
                        at,
                    );
                    for (x, inner) in l.narrowings(cond, true) {
                        l.narrow_to(&x, inner, cond.span);
                    }
                    l.stmts(body)?;
                    l.body_ends = super::reaches_end(body, &l.stage);
                    Ok(())
                });
                self.loops.pop();
                self.loop_exit(&label, &before);
                let body = b?;
                self.emit(
                    StmtKind::Loop {
                        label,
                        invariants: Vec::new(),
                        decreases: Vec::new(),
                        body,
                    },
                    at,
                );
            }
            K::For {
                label,
                target,
                iter,
                body,
                ..
            } => self.for_(label.as_deref(), target, iter, at, |l| {
                l.unnarrow_loop(label.as_deref(), None, target, body);
                l.stmts(body)?;
                l.body_ends = super::reaches_end(body, &l.stage);
                Ok(())
            })?,
            K::Match { scrutinee, cases } => self.match_(scrutinee, cases, at)?,
            K::Par {
                concurrent,
                limit: None,
                body: j::ParBody::Block(b),
            } => {
                self.par_waits(b, *concurrent);
                self.par_shares(b, at);
                if *concurrent && self.sched.not_concurrent {
                    self.err("E708", at, yan_diag::message("E708", &[]));
                }
                let mut blocks = Vec::new();
                let mut called: Vec<String> = Vec::new();
                for s in b {
                    let start = self.fn_calls.len();
                    blocks.push(self.block_scoped(|l| l.stmts(std::slice::from_ref(s)), true)?);
                    let mine: Vec<(String, Span)> = self.fn_calls[start..].to_vec();
                    for (n, sp) in &mine {
                        if called.contains(n) {
                            self.err("E716", *sp, yan_diag::message("E716", &[("n", n)]));
                        }
                    }
                    called.extend(mine.into_iter().map(|(n, _)| n));
                }
                self.emit(
                    StmtKind::Par {
                        concurrent: *concurrent,
                        blocks,
                    },
                    at,
                );
            }
            // A streaming `par for` (unit body) runs its items in order: the body may not fail
            // (E712) nor take `inout` access outside its iteration, so no result depends on order.
            K::Par {
                limit,
                body:
                    j::ParBody::For {
                        target,
                        iter,
                        contracts,
                        body,
                    },
                ..
            } => {
                // The limit only bounds concurrency; the in-order run already respects it.
                if let Some(l) = limit {
                    let (_, lt) = self.atom(l, Some(&Ty::Int))?;
                    self.expect(&lt, &Ty::Int, l.span);
                }
                if let Some(sp) = first_failure(body) {
                    self.err("E712", sp, yan_diag::message("E712", &[]));
                }
                let s = j::Stmt {
                    kind: K::For {
                        label: None,
                        target: target.clone(),
                        iter: iter.clone(),
                        contracts: contracts.clone(),
                        body: body.clone(),
                    },
                    span: at,
                };
                self.stmt(&s)?;
            }
            K::Par { .. } => return unsupported(yan_diag::message("E017.par_limit_par", &[])),
            K::Select(arms) => {
                if !self.sig.caps.iter().any(|c| c == "nondet") {
                    self.err(
                        "E709",
                        at,
                        yan_diag::message("E709.select_depends_other", &[]),
                    );
                }
                let mut bad = false;
                for a in arms {
                    if !select_op(&a.op) {
                        bad = true;
                        self.err("E711", a.op.span, yan_diag::message("E711", &[]));
                    }
                }
                if !bad && self.sig.caps.iter().any(|c| c == "nondet") {
                    for s in self.select_stmts(arms, at) {
                        self.stmt(&s)?;
                    }
                }
            }
            // `with g = m.lock()` binds a guard for the block and no longer (R1036): the block
            // starts at the binding, so drop elaboration unlocks at its end.
            K::With {
                kind: j::WithKind::Bind(name, h),
                body,
            } if j::is_lock_call(h) => {
                let bind = j::Stmt {
                    kind: K::Bind {
                        // A guard written through (`g.value += 1`) is mutable.
                        mutable: self.mutable.contains(name),
                        target: name.clone(),
                        target_span: h.span,
                        ty: None,
                        value: h.clone(),
                    },
                    span: at,
                };
                let stmts: Vec<_> = std::iter::once(bind)
                    .chain(body.stmts.iter().cloned())
                    .collect();
                let b = self.block(&stmts)?;
                self.emit(StmtKind::Unsafe(b), at);
            }
            K::With {
                kind: j::WithKind::Bind(name, h),
                body,
            } => {
                // No backend routes allocation through a bound handler yet (#2324).
                if name == "alloc" {
                    return unsupported(yan_diag::message("E017.alloc_handler", &[]));
                }
                // A host handler is the platform's, or an attenuation of the held handle of
                // the same capability (R672).
                if let j::ExprKind::Call(f, _) = &h.kind
                    && let j::ExprKind::Attr(b, op, _) = &f.kind
                    && let j::ExprKind::Name(held) = &b.kind
                    && matches!(op.as_str(), "only" | "sub")
                    && held != name
                    && crate::stdlib::decl(&format!("std.{held}.{op}")).is_some_and(|d| d.cap)
                {
                    self.err(
                        "E326",
                        h.span,
                        yan_diag::message("E326", &[("held", held), ("op", op), ("name", name)]),
                    );
                }
                for (cap, at) in super::replay::live_non_output(h, |c| {
                    self.g.is_output_only(&self.sig.cap_trait(c))
                }) {
                    self.err("E316", at, yan_diag::message("E316", &[("cap", &cap)]));
                }
                let never = matches!(&h.kind, j::ExprKind::Call(f, args)
                    if args.is_empty() && matches!(&f.kind, j::ExprKind::Name(n) if n == "never"));
                if name == "fault" && self.cx.release && !never {
                    self.err("E317", h.span, yan_diag::message("E317", &[]));
                }
                let tr = self.sig.cap_trait(name);
                let want = Ty::Data(tr.clone());
                let (a, ht) = self.atom(h, Some(&want))?;
                // These built-in operations use the opaque std handler representation. The
                // backends do not dispatch them through written implementations yet.
                if matches!(tr.as_str(), "Env" | "Proc") && !matches!(ht, Ty::Err | Ty::Never) {
                    if !self.implements(&ht, &tr) {
                        self.expect(&ht, &want, h.span);
                    } else if ht != want
                        || self.g.records.contains_key(&tr)
                        || self.g.sums.contains_key(&tr)
                    {
                        self.err(
                            "E017",
                            h.span,
                            crate::unsupported_message(&format!("a written `{tr}` handler")),
                        );
                    }
                } else if match &ht {
                    Ty::Data(g) => *g != tr && crate::stdlib::STD.caps.contains(g),
                    Ty::Err | Ty::Never | Ty::Param(_) => false,
                    _ => true,
                } {
                    self.expect(&ht, &want, h.span);
                }
                self.handlers.push(name.clone());
                if name == "time" && self.sched.pool && super::sched::is_call(h, "virtual") {
                    self.err("E710", h.span, yan_diag::message("E710", &[]));
                }
                let outer = self.sched;
                if name == "sched" {
                    self.sched = self.sched_of(h, &ht);
                }
                let b = self.block(&body.stmts);
                self.sched = outer;
                self.handlers.pop();
                self.emit(
                    StmtKind::With {
                        name: name.clone(),
                        dyn_: false,
                        handler: a,
                        body: b?,
                    },
                    at,
                );
            }
            K::With {
                kind: j::WithKind::Supervisor(spec),
                body,
            } => self.with_supervisor(spec, body, at)?,
            // `timeout(d)` is a deadline `d` from now (9.4).
            K::With {
                kind:
                    kind @ (j::WithKind::Deadline(e) | j::WithKind::Timeout(e) | j::WithKind::Shield(e)),
                body,
            } => {
                let at_expr = if matches!(kind, j::WithKind::Timeout(_) | j::WithKind::Shield(_)) {
                    let ex = |kind| j::Expr {
                        kind,
                        span: e.span,
                        paren: false,
                    };
                    let now = ex(j::ExprKind::Call(
                        Box::new(ex(j::ExprKind::Attr(
                            Box::new(ex(j::ExprKind::Name("time".into()))),
                            "monotonic".into(),
                            e.span,
                        ))),
                        Vec::new(),
                    ));
                    ex(j::ExprKind::Binary("+", Box::new(now), Box::new(e.clone())))
                } else {
                    e.clone()
                };
                let shield = matches!(kind, j::WithKind::Shield(_));
                if shield && !self.sig.caps.iter().any(|c| c == "shield") {
                    self.err(
                        "E301",
                        at,
                        yan_diag::message("E301.opens_shield_declare", &[("item", &self.item)]),
                    );
                }
                let name = if shield { "ShieldTimeout" } else { "Timeout" };
                let timeout = Ty::Data(name.into());
                let lists = match &self.sig.fail {
                    Some(Ty::Union(ms)) => ms.contains(&timeout),
                    f => f.as_ref() == Some(&timeout),
                };
                if !lists && self.inferring() {
                    // The scope's expiry is a failure of a function whose `fail` is inferred.
                    self.raise(&timeout, at);
                } else if !lists {
                    self.err(
                        "E310",
                        at,
                        yan_diag::message(
                            "E310.opens_cancel_scope",
                            &[("item", &self.item), ("name", name)],
                        ),
                    );
                }
                if shield && literal_seconds(e).is_some_and(|d| d >= DEFAULT_CANCEL_GRACE) {
                    let item = self.item.clone();
                    self.cx
                        .warn("W856", e.span, &item, yan_diag::message("W856", &[]));
                }
                let (a, _) = self.atom(&at_expr, None)?;
                let outer = mem::replace(&mut self.blocking_seen, false);
                let b = self.block(&body.stmts);
                let blocks = self.blocking_seen;
                self.blocking_seen = outer || blocks;
                let b = b?;
                if shield && !blocks {
                    let item = self.item.clone();
                    self.cx
                        .warn("W855", at, &item, yan_diag::message("W855", &[]));
                }
                self.emit(
                    StmtKind::Deadline {
                        at: a,
                        body: b,
                        shield,
                    },
                    at,
                );
            }
            K::Unsafe(body) => {
                if !self.cx.ffi {
                    self.err(
                        "E901",
                        at,
                        yan_diag::message("E901.unsafe_belongs_ffi", &[]),
                    );
                }
                let outer = mem::replace(&mut self.in_unsafe, true);
                let b = self.block(body);
                self.in_unsafe = outer;
                self.emit(StmtKind::Unsafe(b?), at);
            }
            K::Asm { template, args } => self.asm(template, args, at)?,
            K::StageIf { cond, then, els } => {
                let Some(Sv::Bool(c)) = fold(cond, &self.stage) else {
                    return unsupported(yan_diag::message("E017.if_condition_stage", &[]));
                };
                match (c, els) {
                    (true, _) => self.stmts(then)?,
                    (false, Some(b)) => self.stmts(b)?,
                    (false, None) => {}
                }
            }
            K::StageFor { target, iter, body }
                if self
                    .cx
                    .reflected
                    .contains_key(&(iter.span, self.cx.site.clone())) =>
            {
                let key = (iter.span, self.cx.site.clone());
                if !self.cx.unroll.charge(self.cx.reflected[&key].len()) {
                    return crate::stage0::expansion_limit("loop expansion");
                }
                let mut rounds = Vec::new();
                for field in self.cx.reflected[&(iter.span, self.cx.site.clone())].clone() {
                    let start = self.cx.diags.len();
                    self.reflect.push((target.clone(), field.clone()));
                    self.cx.unroll_depth += 1;
                    let r = self.stmts(body);
                    self.cx.unroll_depth -= 1;
                    self.reflect.pop();
                    rounds.push((field.ty_span, start..self.cx.diags.len()));
                    r?;
                }
                crate::derived::at_fields(&rounds, self.cx);
            }
            K::StageFor { target, iter, body }
                if self
                    .cx
                    .sequences
                    .contains_key(&(iter.span, self.cx.site.clone())) =>
            {
                let key = (iter.span, self.cx.site.clone());
                for i in 0..self.cx.sequences[&key].len() {
                    if !self.cx.unroll.charge(1) {
                        return crate::stage0::expansion_limit("loop expansion");
                    }
                    let n = self.cx.sequences[&key][i];
                    self.stage.push((target.clone(), Sv::Int(n)));
                    let r = self.unrolled(body);
                    self.stage.pop();
                    if r? {
                        break;
                    }
                }
            }
            K::StageFor { target, iter, body } => {
                let j::ExprKind::List(xs) = &iter.kind else {
                    return unsupported(yan_diag::message("E017.over_sequence_known", &[]));
                };
                for x in xs {
                    if !self.cx.unroll.charge(1) {
                        return crate::stage0::expansion_limit("loop expansion");
                    }
                    let Some(v) = fold(x, &self.stage) else {
                        return unsupported(yan_diag::message("E017.element_stage_constant", &[]));
                    };
                    self.stage.push((target.clone(), v));
                    let r = self.unrolled(body);
                    self.stage.pop();
                    if r? {
                        break;
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn stmts(&mut self, stmts: &[j::Stmt]) -> R<()> {
        for (k, s) in stmts.iter().enumerate() {
            if self.cx.unroll_depth > 0 && !self.cx.unroll.charge(1) {
                return crate::stage0::expansion_limit("loop expansion");
            }
            if k > 0
                && let Some(v) = guard_after_binding(&stmts[k - 1], s)
                && matches!(
                    self.locals.get(v),
                    Some(Local {
                        ty: Ty::Option(_),
                        ..
                    })
                )
            {
                let item = self.item.clone();
                self.cx.warn(
                    "W824",
                    s.span,
                    &item,
                    yan_diag::message("W824", &[("v", v)]),
                );
            }
            self.hoist(s)?;
            let start = self.writeback.len();
            self.stmt(s)?;
            if self.stage_jump.is_some() {
                return Ok(());
            }
            // Each lent place is stored back by the call that took it (`copyback`); one left
            // is a call no statement made, as a tail call (`become`).
            if self.writeback.len() > start {
                return unsupported(yan_diag::message("E017.field_element_statement", &[]));
            }
        }
        Ok(())
    }

    /// One copy of a `#for` body; true when it reached `break` (RFC 0117 D4).
    fn unrolled(&mut self, body: &[j::Stmt]) -> R<bool> {
        self.stage_loops.push((self.loops.len(), self.scopes.len()));
        self.cx.unroll_depth += 1;
        let r = self.stmts(body);
        self.cx.unroll_depth -= 1;
        self.stage_loops.pop();
        r?;
        Ok(self.stage_jump.take() == Some(true))
    }

    pub(super) fn if_(
        &mut self,
        arms: &[(j::Expr, j::Block)],
        els: Option<&j::Block>,
        at: Span,
    ) -> R<()> {
        let (cond, body) = &arms[0];
        let c = self.cond(cond)?;
        let yes = self.narrowings(cond, true);
        let no = self.narrowings(cond, false);
        // Each arm starts from the loans before the `if`; after it a binding borrows what it
        // borrows on any arm that reaches the join (#3361).
        let before = self.borrows.clone();
        let then = self.block_with(|l| {
            for (x, inner) in yes.clone() {
                l.narrow_to(&x, inner, cond.span);
            }
            l.stmts(&body.stmts)
        })?;
        let after_then = mem::replace(&mut self.borrows, before);
        let then_loans = reaches_end(&body.stmts, &self.stage).then_some(after_then);
        let narrow_else = |l: &mut Self| {
            for (x, inner) in no.clone() {
                l.narrow_to(&x, inner, cond.span);
            }
        };
        let (els, els_exits) = if arms.len() > 1 {
            let b = self.block_with(|l| {
                narrow_else(l);
                l.if_(&arms[1..], els, at)
            })?;
            (Some(b), false)
        } else {
            match els {
                Some(e) => {
                    let b = self.block_with(|l| {
                        narrow_else(l);
                        l.stmts(&e.stmts)
                    })?;
                    (Some(b), !reaches_end(&e.stmts, &self.stage))
                }
                None => (None, false),
            }
        };
        if els_exits {
            self.borrows.clear();
        }
        match then_loans {
            Some(t) if els_exits => self.borrows = t,
            Some(t) => super::borrows::join_loans(&mut self.borrows, &t),
            None => {}
        }
        // A branch that exits narrows the rest of the block by the other branch's test, except
        // a name the branch that falls through assigns on a path that reaches its end: it may hold
        // `None` again. A `let` there binds a new name, which the branch's end unbinds.
        let variants = self.variant_names();
        let kept = |v: Vec<(String, Ty)>, b: Option<&y::Block>| {
            let mut w = HashSet::new();
            if let Some(b) = b {
                crate::cost_proof::written_reaching(&b.stmts, &variants, &mut w);
            }
            v.into_iter()
                .filter(|(x, _)| !w.contains(x))
                .collect::<Vec<_>>()
        };
        let after = if ends(&body.stmts) && arms.len() == 1 {
            kept(no, els.as_ref())
        } else if els_exits {
            kept(yes, Some(&then))
        } else {
            Vec::new()
        };
        self.emit(StmtKind::If { cond: c, then, els }, at);
        for (x, inner) in after {
            self.narrow_to(&x, inner, cond.span);
        }
        Ok(())
    }

    /// A hole body never returns, so its `post` lines would go unchecked until the body is
    /// written, after the spec is frozen. Check them against `out` in a block that is dropped.
    pub(super) fn check_posts_of_hole(&mut self, at: Span) -> R<()> {
        if self.posts.is_empty() {
            return Ok(());
        }
        let ty = self.sig.ret.clone();
        let posts = self.posts.clone();
        self.block_with(|l| {
            let out = l.fresh("out");
            l.bind(
                &out,
                false,
                &ty,
                Rhs::Atom(Atom::Lit(Literal::Unit, at)),
                at,
                at,
            );
            let depth = l.scopes.len();
            l.narrow
                .push(("out".into(), out.clone(), depth, l.binding("out")));
            for p in &posts {
                l.cond(p)?;
            }
            l.narrow.retain(|m| m.1 != out || m.0 != "out");
            Ok(())
        })?;
        Ok(())
    }

    /// Return `a`, after checking each `post` with `out` naming it.
    pub(super) fn ret(&mut self, a: Atom, at: Span) -> R<()> {
        if self.posts.is_empty() {
            self.emit(StmtKind::Ret(a), at);
            return Ok(());
        }
        let ty = self.sig.ret.clone();
        let out = match &a {
            Atom::Name(n, _) if self.locals.contains_key(n) => n.clone(),
            _ => {
                let n = self.fresh("out");
                self.bind(&n, false, &ty, Rhs::Atom(a), at, at);
                n
            }
        };
        let depth = self.scopes.len();
        self.narrow
            .push(("out".into(), out.clone(), depth, self.binding("out")));
        for p in self.posts.clone() {
            let c = self.cond(&p)?;
            self.cx.marks.push(crate::marks::Pending {
                span: p.span,
                kind: crate::marks::Kind::Assert,
                call: None,
                mark: yan_surface::Mark::FromPost,
            });
            self.emit(StmtKind::Assert(y::Expr::Atom(c)), p.span);
        }
        self.narrow.retain(|m| m.1 != out || m.0 != "out");
        self.emit(StmtKind::Ret(Atom::Name(out, at)), at);
        Ok(())
    }
}

/// `select` (15.3) over `std.chan.select_wait`, which returns the first ready arm in source
/// order; the chosen arm's own operation then runs and cannot block. Timer arms read the clock
/// once, on entry.
impl Lower<'_, '_, '_> {
    fn select_stmts(&mut self, arms: &[j::SelectArm], at: Span) -> Vec<j::Stmt> {
        use j::StmtKind as K;
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        let name = |n: &str| ex(j::ExprKind::Name(n.to_owned()));
        let attr = |e: j::Expr, m: &str| ex(j::ExprKind::Attr(Box::new(e), m.to_owned(), at));
        let call = |f: j::Expr, args: Vec<j::Expr>| {
            let args = args
                .into_iter()
                .map(|e| j::Arg {
                    name: None,
                    span: at,
                    kind: j::ArgKind::Expr(e),
                })
                .collect();
            ex(j::ExprKind::Call(Box::new(f), args))
        };
        let st = |kind| j::Stmt { kind, span: at };
        let base = self.fresh("selbase");
        let idx = self.fresh("sel");
        let (mut keys, mut ats, mut ops) = (Vec::new(), Vec::new(), Vec::new());
        for a in arms {
            let j::ExprKind::Call(f, args) = &a.op.kind else {
                unreachable!("checked by `select_op`")
            };
            let recv_kind = a.pat.as_ref().map_or(0, recv_pat_kind);
            match &f.kind {
                j::ExprKind::Attr(r, m, _) => {
                    let key = call(attr((**r).clone(), "select_key"), Vec::new());
                    keys.push(if m == "recv" && recv_kind > 0 {
                        let k = ex(j::ExprKind::Lit(j::Lit::Int(recv_kind.to_string())));
                        ex(j::ExprKind::Binary("+", Box::new(key), Box::new(k)))
                    } else {
                        key
                    });
                }
                j::ExprKind::Name(n) => {
                    keys.push(ex(j::ExprKind::Unary(
                        "-",
                        Box::new(ex(j::ExprKind::Lit(j::Lit::Int("1".into())))),
                    )));
                    let arg = args[0].clone();
                    let j::ArgKind::Expr(arg) = arg.kind else {
                        unreachable!("checked by `select_op`")
                    };
                    ats.push(if n == "after" {
                        ex(j::ExprKind::Binary(
                            "+",
                            Box::new(name(&base)),
                            Box::new(arg),
                        ))
                    } else {
                        arg
                    });
                }
                _ => unreachable!("checked by `select_op`"),
            }
            let mut body = a.body.stmts.clone();
            let is_chan = matches!(&f.kind, j::ExprKind::Attr(..));
            if is_chan {
                let op = ex(j::ExprKind::Try(Box::new(a.op.clone())));
                body = match &a.pat {
                    // `is None` waits for the close, so the received value is the `None`.
                    Some(_) if recv_kind == 3 => {
                        std::iter::once(st(K::Expr(op))).chain(body).collect()
                    }
                    Some(pat) => {
                        let mut cases = vec![j::Case {
                            pat: pat.clone(),
                            span: a.span,
                            guard: None,
                            body: j::Block {
                                inline: false,
                                stmts: body,
                            }
                            .into(),
                        }];
                        // `is Some(..)` waits for a message, so the `None` case cannot happen.
                        if recv_kind == 2 {
                            cases.push(j::Case {
                                pat: j::Pat::Path {
                                    path: vec!["None".to_owned()],
                                    args: None,
                                },
                                span: a.span,
                                guard: None,
                                body: j::Block {
                                    inline: false,
                                    stmts: vec![st(K::Unreachable)],
                                }
                                .into(),
                            });
                        }
                        vec![st(K::Match {
                            scrutinee: op,
                            cases,
                        })]
                    }
                    None => std::iter::once(st(K::Expr(op))).chain(body).collect(),
                };
            }
            ops.push(j::Block {
                inline: false,
                stmts: body,
            });
        }
        let mut out = Vec::new();
        if !ats.is_empty() {
            out.push(st(K::Bind {
                mutable: false,
                target: base.clone(),
                target_span: at,
                ty: None,
                value: call(attr(name("time"), "monotonic"), Vec::new()),
            }));
        }
        let wait = name("select_wait");
        out.push(st(K::Bind {
            mutable: false,
            target: idx.clone(),
            target_span: at,
            ty: None,
            value: ex(j::ExprKind::Try(Box::new(call(
                wait,
                vec![ex(j::ExprKind::List(keys)), ex(j::ExprKind::List(ats))],
            )))),
        }));
        let last = ops.pop().expect("a `select` has an arm");
        let only = ops.is_empty();
        let mut arms: Vec<(j::Expr, j::Block)> = ops
            .into_iter()
            .enumerate()
            .map(|(i, b)| {
                let n = ex(j::ExprKind::Lit(j::Lit::Int(i.to_string())));
                (
                    ex(j::ExprKind::Compare(
                        "==",
                        Box::new(name(&idx)),
                        Box::new(n),
                    )),
                    b,
                )
            })
            .collect();
        // A one-arm `select` has no `else` to fall into: its only arm is index 0.
        let els = if only {
            let zero = ex(j::ExprKind::Lit(j::Lit::Int("0".into())));
            let cond = ex(j::ExprKind::Compare(
                "==",
                Box::new(name(&idx)),
                Box::new(zero),
            ));
            arms.push((cond, last));
            None
        } else {
            Some(last)
        };
        out.push(st(K::If { arms, els }));
        out
    }
}

/// The `select_wait` kind of a receive arm's pattern: 3 for `None` (the close), 2 for `Some(..)`
/// (a message), 0 for a pattern that takes either.
fn recv_pat_kind(p: &j::Pat) -> i32 {
    match p {
        j::Pat::Lit(e) if matches!(e.kind, j::ExprKind::Lit(j::Lit::None)) => 3,
        j::Pat::Path { path, args } if path.len() == 1 && path[0] == "None" && args.is_none() => 3,
        j::Pat::Path {
            path,
            args: Some(_),
        } if path.len() == 1 && path[0] == "Some" => 2,
        j::Pat::As(p, _) => recv_pat_kind(p),
        _ => 0,
    }
}

/// An arm operation of `select` (15.3): `ch.recv()`, `ch.send(v)`, `after(d)` or `deadline(t)`.
fn select_op(e: &j::Expr) -> bool {
    let j::ExprKind::Call(f, args) = &e.kind else {
        return false;
    };
    match &f.kind {
        j::ExprKind::Attr(_, m, _) => match m.as_str() {
            "recv" => args.is_empty(),
            "send" => args.len() == 1,
            _ => false,
        },
        j::ExprKind::Name(n) => matches!(n.as_str(), "after" | "deadline") && args.len() == 1,
        _ => false,
    }
}

/// Whether two place expressions name the same place: names, fields and indexes by a name or a
/// literal, as `x`, `p.f` or `xs[i]`.
fn same_place(a: &j::Expr, b: &j::Expr) -> bool {
    use j::ExprKind as K;
    match (&a.kind, &b.kind) {
        (K::Name(x), K::Name(y)) => x == y,
        (K::Attr(x, f, _), K::Attr(y, g, _)) => f == g && same_place(x, y),
        (K::Index(x, i), K::Index(y, k)) => same_place(x, y) && same_place(i, k),
        (K::Lit(x), K::Lit(y)) => x == y,
        _ => false,
    }
}
