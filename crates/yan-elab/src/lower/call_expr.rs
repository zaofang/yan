use super::subscript::Head;
use super::*;
use yan_core::auto_traits::auto_traits;
use yan_hir::raise::lenient::{FIND_ALL, FIND_ALL_TEXT};

impl Lower<'_, '_, '_> {
    /// Notes that the call at `at` builds newtype `n`, for the solver.
    pub(super) fn where_site(&mut self, n: &str, at: Span) {
        if !self.g.wheres.contains_key(n) {
            return;
        }
        let site = match self.g.decidable(n) {
            Some(pred) => crate::bounds::Site::Where(pred.clone()),
            None => crate::bounds::Site::Unread,
        };
        self.sites.insert(at, site);
    }

    /// Whether a lambda captures a reassigned local.
    pub(super) fn captures_mutable(&self, ps: &[String], body: &j::Expr) -> bool {
        let mut found = false;
        super::subexprs::free_names(ps, body, &mut |m, _| found |= self.mutable.contains(m));
        found
    }

    /// Lower a call. Returns the right-hand side, its success type and its failure type.
    pub(super) fn call_expr(
        &mut self,
        f: &j::Expr,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        if self.has_subs() && matches!(f.kind, j::ExprKind::Attr(..)) {
            let e = j::Expr {
                kind: j::ExprKind::Call(Box::new(f.clone()), args.to_vec()),
                span: at,
                paren: false,
            };
            match self.head_sub(&e)? {
                Some(Head::Place(e, sub)) => {
                    return self.under(sub, |l| match &e.kind {
                        j::ExprKind::Call(f, args) => l.call_expr(f, args, at, want),
                        _ => l.rhs_inner(&e, want).map(|(r, t)| (r, t, None)),
                    });
                }
                Some(Head::Endless) => {
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                }
                None => {}
            }
        }
        self.unhandled();
        let r = self.call_expr_inner(f, args, at, want)?;
        // A call among the arguments was not handled either.
        self.unhandled();
        if let Rhs::Call(c) = &r.0 {
            // A lazy adapter runs none of the failing closures it takes: the iterator it returns
            // holds them all, and the call that pulls it is the fallible one (R1173).
            let lazy = yan_core::failing::lazy(&c.path, &r.1.core());
            let mut passes = None;
            for a in &c.args {
                if let y::Arg::Value(_, Atom::Name(n, _), _) = a
                    && let Some(f) = self.failing.get_mut(n)
                {
                    f.passed = true;
                    passes.get_or_insert_with(|| f.clone());
                    if !lazy {
                        break;
                    }
                }
            }
            self.passes_failing = passes.filter(|_| !lazy);
        }
        // A call that can fail `Cancelled` waits, so it is a blocking operation (R1111).
        if r.2
            .as_ref()
            .is_some_and(|e| self.g.fails_std(e, "Cancelled"))
        {
            self.blocking_seen = true;
        }
        Ok(r)
    }

    /// The last call lowered took a failing closure and nothing handled it, so the closure's
    /// failure is this function's: E310 in one without `fail`, at the closure's first raise.
    pub(super) fn unhandled(&mut self) {
        if let Some(f) = self.passes_failing.take() {
            self.raise_closure(f);
        }
    }

    /// The failing closure `f`'s failure passes up: E310 at its first raise in a function
    /// without `fail`, or, when that function's `fail` is inferred, all of its failure (R1200).
    fn raise_closure(&mut self, f: FailingClosure) {
        if let Some((e, at)) = f.raise
            && !self.infer_raise(&f.fail)
        {
            self.raise(&e, at);
        }
    }

    /// `e` is raised at `at` in a function without `fail`: the failure of the lambda being
    /// lowered, or E310.
    pub(super) fn raise(&mut self, e: &Ty, at: Span) {
        // Inside a lambda bound at a callable type with `fail`, the closure's written failure
        // takes it, as the Yan Core checker checks (E310, R1339).
        if self.lambda_fail.is_some() {
            return;
        }
        if let Some(raised) = &mut self.raised {
            raised.push((e.clone(), at));
            return;
        }
        if self.infer_raise(e) {
            return;
        }
        // A user call that returns an iterator holding the closure may run it at the call and
        // when the iterator is pulled: one raise, one error.
        if self
            .cx
            .diags
            .iter()
            .any(|d| d.code == "E310" && d.span == at)
        {
            return;
        }
        self.err(
            "E310",
            at,
            yan_diag::message(
                "E310",
                &[("e", &e.to_string()), ("item", &self.item.to_string())],
            ),
        );
    }

    /// Reports the closures of a function without `fail` that fail and were passed to no call.
    pub(super) fn unpassed(&mut self) {
        self.unhandled();
        let mut left: Vec<FailingClosure> = self
            .failing
            .drain()
            .map(|(_, f)| f)
            .filter(|f| !f.passed && f.raise.is_some())
            .collect();
        left.sort_by_key(|f| f.raise.as_ref().map(|(_, at)| (at.line, at.col)));
        for f in left {
            self.raise_closure(f);
        }
    }

    /// The failing closure a local of type `ty` bound to `rhs` holds (4.6): a closure that fails
    /// or propagates, or the failing closures of its sources ([`yan_core::failing::sources`]):
    /// a copy's, one carried unchanged in an `Option`, as a std function's `key=` takes it, or
    /// those an iterator holds that a call returns (R1173, R1199). A source is passed into the
    /// value that carries it.
    pub(super) fn failing_bound(&mut self, rhs: &Rhs, ty: &y::Type) -> Option<FailingClosure> {
        match (rhs, self.own_fail.take(), &self.sig.fail) {
            (Rhs::Closure(c), Some((fail, raise)), _) if c.fail.is_some() => Some(FailingClosure {
                fail,
                raise: Some(raise),
                passed: false,
            }),
            (Rhs::Closure(c), _, Some(fail))
                if c.fail.is_none() && yan_core::failing::raises(&c.body) =>
            {
                Some(FailingClosure {
                    fail: fail.clone(),
                    raise: None,
                    passed: false,
                })
            }
            _ => self.failing_from(rhs, ty),
        }
    }

    /// The failure `else` or `try` sees on the call just lowered, whose own failure is `fail`:
    /// a failing closure's failure is the call's too (4.6).
    pub(super) fn handled_fail(&mut self, fail: Option<Ty>) -> Option<Ty> {
        let members = |t: &Ty| match t {
            Ty::Union(ms) => ms.clone(),
            t => vec![t.clone()],
        };
        let Some(f) = self.passes_failing.take() else {
            return fail;
        };
        let own = members(&f.fail);
        let mut ms =
            yan_core::failing::call_fail(&fail.as_ref().map(members).unwrap_or_default(), &own);
        Some(if ms.len() == 1 {
            ms.remove(0)
        } else {
            Ty::Union(ms)
        })
    }

    pub(super) fn call_expr_inner(
        &mut self,
        f: &j::Expr,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        self.want_ret = want.map(|w| (w.clone(), at));
        if let Some(r) = self.channel_near_miss(f, at) {
            return Ok(r);
        }
        let session = |e: &j::Expr| matches!(&e.kind, j::ExprKind::Name(s) if s == "session" && !self.value_bound(s));
        match &f.kind {
            j::ExprKind::Name(n) if n == crate::desugar::ABORT => self.abort_handler(args, at),
            // `mem.allocate(..)`: a std function written in Yan, copied in as `mem.allocate`.
            j::ExprKind::Attr(..) if let Some(named) = self.std_copy(f) => {
                self.call_expr_inner(&named, args, at, want)
            }
            // `gen.any[T]()`.
            j::ExprKind::Index(b, k) if let Some(named) = self.std_copy(b) => {
                let f = j::Expr {
                    kind: j::ExprKind::Index(Box::new(named), k.clone()),
                    span: f.span,
                    paren: false,
                };
                self.call_expr_inner(&f, args, at, want)
            }
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Name(c) = &b.kind
                    && matches!(
                        c.as_str(),
                        "wrap_as" | "sat_as" | "checked_as" | "trunc_as" | "try_as"
                    )
                    && !self.value_bound(c)
                    && !self.g.fns.contains_key(c) =>
            {
                self.conv_call(c, k, args, at)
            }
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Attr(m, op, _) = &b.kind
                    && op == "connect"
                    && session(m) =>
            {
                self.session_connect(k, args, at)
            }
            j::ExprKind::Attr(m, op, _)
                if matches!(op.as_str(), "send" | "recv" | "close") && session(m) =>
            {
                self.session_op(op, args, at)
            }
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Attr(m, op, _) = &b.kind
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "cli" && !self.value_bound(c))
                    && matches!(op.as_str(), "parse" | "parse_args") =>
            {
                self.cli_call(op, k, args, at, None)
            }
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Attr(m, op, _) = &b.kind
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "json" && !self.value_bound(c))
                    && matches!(op.as_str(), "parse" | "dump") =>
            {
                self.json_call(op, Some(k), args, at)
            }
            j::ExprKind::Attr(m, op, _)
                if op == "dump"
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "json" && !self.value_bound(c)) =>
            {
                self.json_call(op, None, args, at)
            }
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Attr(m, op, _) = &b.kind
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "csv" && !self.value_bound(c))
                    && matches!(op.as_str(), "parse" | "dump") =>
            {
                self.csv_call(op, Some(k), args, at)
            }
            j::ExprKind::Attr(m, op, _)
                if op == "dump"
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "csv" && !self.value_bound(c)) =>
            {
                self.csv_call(op, None, args, at)
            }
            // The schema written out: `cli.parse_args(xs, "{..}")`, what raise prints with no marks.
            j::ExprKind::Attr(m, op, _)
                if op == "parse_args"
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "cli" && !self.value_bound(c))
                    && let [xs, schema] = args
                    && let j::ArgKind::Expr(j::Expr {
                        kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                        ..
                    }) = &schema.kind
                    && let Some(i) = value.rfind("\"name\":\"")
                    && let Some(n) = value[i + 8..].split('"').next()
                    && self.g.records.contains_key(n) =>
            {
                let t = j::Expr {
                    kind: j::ExprKind::Name(n.to_owned()),
                    span: f.span,
                    paren: false,
                };
                self.cli_call("parse_args", &t, std::slice::from_ref(xs), at, Some(value))
            }
            j::ExprKind::Attr(m, op, _)
                if op == "launch"
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "gpu" && !self.value_bound(c)) =>
            {
                self.launch(args, at)
            }
            j::ExprKind::Attr(m, op, _) if matches!(&m.kind, j::ExprKind::Name(c) if c == "simd" && !self.value_bound(c)) => {
                self.simd_call(op, args, at, want)
            }
            j::ExprKind::Name(n)
                if !self.in_launch
                    && (n == "TileOrigin" || self.g.kernels.contains_key(n))
                    && !self.value_bound(n) =>
            {
                crate::refuse(
                    crate::kernel::MISUSE,
                    yan_diag::message(
                        if n == "TileOrigin" {
                            "E286.gpu_launch_builds"
                        } else {
                            "E286.kernel_function_called"
                        },
                        &[],
                    ),
                )
            }
            j::ExprKind::Attr(m, op, _)
                if op == "spawn"
                    && matches!(&m.kind, j::ExprKind::Name(a) if a == "actor" && !self.value_bound(a)) =>
            {
                self.spawn_call(args, at, want)
            }
            j::ExprKind::Attr(m, op, _)
                if op == "monitor"
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "cluster")
                    && self.sig.caps.iter().any(|c| c == "cluster") =>
            {
                self.cluster_monitor(args, at)
            }
            j::ExprKind::Attr(m, op, _)
                if op == "group"
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "cluster")
                    && self.sig.caps.iter().any(|c| c == "cluster") =>
            {
                self.cluster_group(args, at, want)
            }
            j::ExprKind::Attr(m, op, _)
                if op == "send_only"
                    && matches!(&m.kind, j::ExprKind::Name(a) if a == "actor" && !self.value_bound(a)) =>
            {
                self.send_only_call(args, at)
            }
            j::ExprKind::Attr(m, op, _)
                if op == "spawn"
                    && matches!(&m.kind, j::ExprKind::Name(c) if c == "cluster")
                    && self.sig.caps.iter().any(|c| c == "cluster") =>
            {
                self.cluster_spawn(m, args, at)
            }
            j::ExprKind::Attr(m, op, _)
                if op == "start"
                    && matches!(&m.kind, j::ExprKind::Name(a) if a == "actor" && !self.value_bound(a)) =>
            {
                self.start_call(args, at, want)
            }
            j::ExprKind::Attr(m, op, _)
                if op == "of"
                    && matches!(&m.kind, j::ExprKind::Name(p) if p == "Ptr" && !self.value_bound(p)) =>
            {
                self.ptr_of(args, at)
            }
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Attr(m, op, _) = &b.kind
                    && op == "cast" =>
            {
                self.ptr_cast(m, k, args, at)
            }
            j::ExprKind::Attr(m, op, _)
                if (self.cx.ffi || ptr::exposes(op))
                    && matches!(&m.kind, j::ExprKind::Name(p) if p == "ptr" && !self.value_bound(p)) =>
            {
                self.ptr_call(op, None, args, at, want)
            }
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Attr(m, op, _) = &b.kind
                    && (self.cx.ffi || ptr::exposes(op))
                    && matches!(&m.kind, j::ExprKind::Name(p) if p == "ptr" && !self.value_bound(p)) =>
            {
                self.ptr_call(op, Some(k), args, at, want)
            }
            j::ExprKind::Name(n) if self.names_storage(n) => self.storage(n, None, args, at, want),
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Name(n) = &b.kind
                    && self.names_storage(n) =>
            {
                self.storage(n, Some(k), args, at, want)
            }
            j::ExprKind::Index(b, k) if matches!(&b.kind, j::ExprKind::Name(n) if n == "Channel" && !self.value_bound(n)) =>
            {
                let j::ExprKind::Name(tn) = &k.kind else {
                    return unsupported(yan_diag::message("E017.channel_type_name", &[]));
                };
                let tn = yan_names::type_name(tn, yan_names::Surface::Yag, yan_names::Surface::Yir)
                    .unwrap_or(tn);
                let named = j::Type::Named {
                    path: vec![tn.to_owned()],
                    args: Vec::new(),
                };
                let t = self.g.ty(&named, self.cx, k.span)?;
                let Some(xs) = self.positional(args, 1, "Channel", at)? else {
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                };
                let (cap, ct) = self.atom(xs[0], Some(&Ty::Int))?;
                self.expect(&ct, &Ty::Int, xs[0].span);
                let ret = Ty::Tuple(vec![
                    Ty::Coll("Sender", vec![t.clone()]),
                    Ty::Coll("Receiver", vec![t.clone()]),
                ]);
                let c = call("std.chan.Channel", vec![t.targ()], vec![let_arg(cap)], at);
                Ok((Rhs::Call(c), ret, None))
            }
            j::ExprKind::Index(b, k) if matches!(&b.kind, j::ExprKind::Name(n) if n == "Atomic" && !self.value_bound(n)) =>
            {
                let j::ExprKind::Name(tn) = &k.kind else {
                    return unsupported(yan_diag::message("E017.atomic_type_name", &[]));
                };
                let tn = yan_names::type_name(tn, yan_names::Surface::Yag, yan_names::Surface::Yir)
                    .unwrap_or(tn);
                let named = j::Type::Named {
                    path: vec![tn.to_owned()],
                    args: Vec::new(),
                };
                let t = self.g.ty(&named, self.cx, k.span)?;
                let Some(xs) = self.positional(args, 1, "Atomic", at)? else {
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                };
                let (v, vt) = self.atom(xs[0], Some(&t))?;
                self.expect(&vt, &t, xs[0].span);
                let c = call(
                    "std.sync.atomic.Atomic",
                    vec![t.targ()],
                    vec![sink_arg(v)],
                    at,
                );
                Ok((Rhs::Call(c), Ty::Coll("Atomic", vec![t]), None))
            }
            j::ExprKind::Index(b, k) if matches!(&b.kind, j::ExprKind::Name(n) if (n == "Once" || n == "Lazy") && !self.value_bound(n)) =>
            {
                let j::ExprKind::Name(cn) = &b.kind else {
                    unreachable!("matched")
                };
                let (cn, once) = (if cn == "Once" { "Once" } else { "Lazy" }, cn == "Once");
                let Some(named) = self.type_expr(k) else {
                    return unsupported(yan_diag::message("E017.once_lazy_type", &[]));
                };
                let t = self.g.ty(&named, self.cx, k.span)?;
                let Some(xs) = self.positional(args, usize::from(!once), cn, at)? else {
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                };
                let (path, vals) = if once {
                    ("std.sync.once.Once", Vec::new())
                } else {
                    // `Lazy` calls its initializer at most once (R816).
                    let want = Ty::Fn(
                        crate::ty::FnKind {
                            par: false,
                            once: true,
                        },
                        Vec::new(),
                        Box::new(t.clone()),
                        None,
                        None,
                    );
                    let (f, ft) = self.atom(xs[0], Some(&want))?;
                    self.expect(&ft, &want, xs[0].span);
                    ("std.sync.lazy.Lazy", vec![sink_arg(f)])
                };
                let c = call(path, vec![t.targ()], vals, at);
                Ok((Rhs::Call(c), Ty::Coll(cn, vec![t]), None))
            }
            j::ExprKind::Index(b, k) if matches!(&b.kind, j::ExprKind::Name(n) if n == "Mutex" && !self.value_bound(n)) =>
            {
                let Some(named) = self.type_expr(k) else {
                    return unsupported(yan_diag::message("E017.mutex_type_type", &[]));
                };
                let t = self.g.ty(&named, self.cx, k.span)?;
                let Some(xs) = self.positional(args, 1, "Mutex", at)? else {
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                };
                let (v, vt) = self.atom(xs[0], Some(&t))?;
                self.expect(&vt, &t, xs[0].span);
                let c = call(
                    "std.sync.mutex.Mutex",
                    vec![t.targ()],
                    vec![sink_arg(v)],
                    at,
                );
                Ok((Rhs::Call(c), Ty::Coll("Mutex", vec![t]), None))
            }
            j::ExprKind::Index(b, k) if matches!(&b.kind, j::ExprKind::Name(n) if self.g.templates.contains_key(n)) =>
            {
                let j::ExprKind::Name(n) = &b.kind else {
                    unreachable!("matched")
                };
                let failed = || Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                let Some(known) = self.evaluated(k) else {
                    return failed();
                };
                let Some(v) = fold(&known, &self.stage) else {
                    return unsupported(yan_diag::message("E017.stage_argument_constant", &[]));
                };
                if !self.takes_nat(n, v, k.span) {
                    return failed();
                }
                let Some((name, sig)) = self.instance(n, v, at)? else {
                    return failed();
                };
                self.call_sig(&name, &sig, None, args, at)
            }
            // `(lambda x: ...)(a)`: the arguments give the parameter types, as at the first call
            // of a pending lambda. They run before the closure is made, so nothing it captures
            // may be reassigned.
            j::ExprKind::Lambda(ps, body) if !self.captures_mutable(ps, body) => {
                let mut vals = Vec::new();
                let mut tys = Vec::new();
                for a in args {
                    let (j::ArgKind::Expr(e), None) = (&a.kind, &a.name) else {
                        return unsupported(yan_diag::message(
                            "E017.keyword_become_arguments",
                            &[],
                        ));
                    };
                    let (x, t) = self.atom(e, None)?;
                    vals.push(let_arg(x));
                    tys.push(t);
                }
                let want = Ty::Fn(
                    crate::ty::FnKind::default(),
                    tys,
                    Box::new(Ty::Param(String::new())),
                    None,
                    None,
                );
                let (r, t) = self.rhs(f, Some(&want))?;
                let Ty::Fn(_, _, ret, ..) = t.clone() else {
                    unreachable!("a lambda")
                };
                let tmp = self.fresh("t");
                self.bind(&tmp, false, &t, r, f.span, f.span);
                Ok((Rhs::Call(call(&tmp, vec![], vals, at)), *ret, None))
            }
            // `ident[int](7)`.
            j::ExprKind::Index(b, k)
                if let j::ExprKind::Name(n) = &b.kind
                    && !self.value_bound(n)
                    && (self.g.fns.get(n)).is_some_and(|s| !s.tparams.is_empty()) =>
            {
                self.call_at(n, k, args, at)
            }
            j::ExprKind::Name(n) if !self.value_bound(n) && self.pending.contains_key(n) => {
                let mut vals = Vec::new();
                let mut tys = Vec::new();
                for a in args {
                    let (j::ArgKind::Expr(e), None) = (&a.kind, &a.name) else {
                        return unsupported(yan_diag::message(
                            "E017.keyword_become_arguments",
                            &[],
                        ));
                    };
                    let (x, t) = self.atom(e, None)?;
                    vals.push(let_arg(x));
                    tys.push(t);
                }
                let (target, value) = self.take_pending(n)?;
                // An unbound parameter as the return type: the lambda's body decides it.
                let want = Ty::Fn(
                    crate::ty::FnKind::default(),
                    tys,
                    Box::new(Ty::Param(String::new())),
                    None,
                    None,
                );
                let (r, t) = self.rhs(&value, Some(&want))?;
                let Ty::Fn(_, _, ret, ..) = t.clone() else {
                    unreachable!("a lambda")
                };
                self.store(&target, None, r, t, value.span)?;
                self.fn_calls.push((n.clone(), f.span));
                Ok((Rhs::Call(call(n, vec![], vals, at)), *ret, None))
            }
            // A std function a desugaring names by its full path (`select`'s `select_wait`): no
            // written name has a dot, so no local or module function can take it (#4026).
            j::ExprKind::Name(n) if n.starts_with("std.") => {
                let Some(p) = crate::stdlib::decl(n).and_then(|d| d.plain(&self.g.std_shadow))
                else {
                    return unsupported(yan_diag::message("E017.message", &[("name", n)]));
                };
                let what = n.rsplit('.').next().unwrap_or(n);
                self.std_call(n, p, Vec::new(), args, what, at)
            }
            j::ExprKind::Name(n)
                if matches!(self.locals.get(n), Some(Local { ty: Ty::Fn(..), .. })) =>
            {
                let t = self.locals[n].ty.clone();
                self.call_local(n, t, f.span, args, at)
            }
            j::ExprKind::Name(n) if !self.value_bound(n) => {
                let prelude = !self.g.fns.contains_key(n) || self.g.std_fns.contains(n);
                if prelude && let Some((r, t)) = self.py_ctor(n, args, at, want)? {
                    return Ok((r, t, None));
                }
                if prelude
                    && matches!(n.as_str(), "min" | "max")
                    && args.iter().filter(|a| a.name.is_none()).count() == 1
                {
                    return self.extreme(n, args, at, want);
                }
                if prelude
                    && !self.cx.strict
                    && matches!(n.as_str(), "map" | "filter")
                    && let [func, xs] = args
                    && func.name.is_none()
                    && xs.name.is_none()
                    && let j::ArgKind::Expr(recv) = &xs.kind
                {
                    let item = self.item.clone();
                    self.cx
                        .note("N33", at, &item, yan_diag::message("N33", &[("n", n)]));
                    return self.method(recv, n, f.span, &args[..1], at);
                }
                if self.g.extern_statics.contains(n) {
                    let msg = yan_diag::message("E201.call_extern_static", &[("n", n)]);
                    self.err("E201", at, msg);
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                }
                if self.g.fns.contains_key(n) {
                    return self.user_call(n, None, args, at);
                }
                if self.g.records.contains_key(n) && self.g.type_params.contains_key(n) {
                    let (r, t) = self.generic_ctor(n, n, args, at, want)?;
                    return Ok((r, t, None));
                }
                if let Some(fs) = self.g.records.get(n) {
                    let pos = self.g.record_positional.get(n).copied().unwrap_or(0);
                    let ps = field_params(fs, pos, at);
                    let r = self.ctor(None, n, &ps, args, at)?;
                    self.where_site(n, at);
                    return Ok((r, Ty::Data(n.clone()), None));
                }
                if let Some(s) = self.g.variant_of.get(n).cloned() {
                    if self.g.shared_variants.contains(n) {
                        self.err(
                            "E200",
                            f.span,
                            yan_diag::message("E200.variant_several_sums", &[("n", n)]),
                        );
                        return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                    }
                    return self.variant_call(n, &s, args, at, want);
                }
                let path = format!("std.prelude.{n}");
                if let Some(p) =
                    crate::stdlib::decl(&path).and_then(|d| d.plain(&self.g.std_shadow))
                    && p.fail.is_some()
                {
                    return self.std_call(&path, p, Vec::new(), args, n, at);
                }
                if matches!(n.as_str(), "fence" | "compiler_fence") {
                    let path = format!("std.sync.atomic.{n}");
                    if let Some(p) =
                        crate::stdlib::decl(&path).and_then(|d| d.plain(&self.g.std_shadow))
                    {
                        return self.std_call(&path, p, Vec::new(), args, n, at);
                    }
                }
                let (r, t) = self.builtin(n, args, at, want)?;
                Ok((r, t, None))
            }
            j::ExprKind::Attr(b, m, name_at) => {
                if let Some(f) = self.lenient_format(b, m, args, at) {
                    let (r, t) = self.rhs(&f, want)?;
                    return Ok((r, t, None));
                }
                if let j::ExprKind::Name(module) = &b.kind
                    && self.lenient_sys_call(module, m, *name_at)
                {
                    let unit = Rhs::Atom(Atom::Lit(Literal::Unit, at));
                    return Ok((unit, Ty::Err, None));
                }
                if let j::ExprKind::Name(c) = &b.kind
                    && !self.value_bound(c)
                    && (self.sig.caps.contains(c) || self.handlers.contains(c) || c == "io")
                    // `log.InfoLevel()` is the variant also where `log` is a capability, which has no such operation.
                    && self.std_variant(c, m).is_none()
                {
                    return self.cap_call(c, m, *name_at, args, at);
                }
                if let j::ExprKind::Name(t) = &b.kind
                    && !self.value_bound(t)
                    && let Some(s) = self.g.qualified_variant(t, m).map(str::to_owned)
                {
                    let r = self.variant_call(m, &s, args, at, want)?;
                    crate::sum_marks::value(at, &r.0, &mut self.cx.marks);
                    return Ok(r);
                }
                if let j::ExprKind::Name(module) = &b.kind
                    && let Some((r, t)) =
                        self.lenient_module_call(module, m, args, at, *name_at, want)?
                {
                    return Ok((r, t, None));
                }
                if let j::ExprKind::Name(module) = &b.kind
                    && !self.value_bound(module)
                    && let Some(s) = self.std_variant(module, m)
                {
                    // A variant whose bare name the module's own sum takes (#4125).
                    if self.g.variant_path(m, &s).len() > 1 {
                        return self.variant_call(m, &s, args, at, want);
                    }
                    let f = j::Expr {
                        kind: j::ExprKind::Name(m.clone()),
                        span: *name_at,
                        paren: false,
                    };
                    return self.call_expr(&f, args, at, want);
                }
                if let j::ExprKind::Name(module) = &b.kind
                    && module == "math"
                    && !self.value_bound(module)
                    && !self.cx.strict
                    && matches!(m.as_str(), "floor" | "ceil" | "trunc")
                    && want == Some(&Ty::Int)
                {
                    // Python's `floor`, `ceil` and `trunc` return an `int`.
                    let (r, t, fail) = self.call_expr(f, args, at, Some(&Ty::Float))?;
                    if t != Ty::Float || fail.is_some() {
                        return Ok((r, t, fail));
                    }
                    self.lenient(
                        "N39",
                        at,
                        &yan_diag::message("N39", &[("m", &m.to_string())]),
                    );
                    let a = self.tmp(&Ty::Float, r, at);
                    // The conversion has its own span so the mark joins it, not the inner call.
                    let c = call("std.prelude.int", vec![], vec![let_arg(a)], *name_at);
                    self.mark_call(*name_at, yan_surface::Mark::Lenient("N39".into()));
                    return Ok((Rhs::Call(c), Ty::Int, None));
                }
                if let j::ExprKind::Name(module) = &b.kind
                    && module == "math"
                    && !self.value_bound(module)
                    && !self.cx.strict
                    && let Some((e, to)) = math_alias(m, b, *name_at, args, at)
                {
                    self.lenient(
                        "N39",
                        at,
                        &yan_diag::message(
                            "N39.math_normalized",
                            &[("m", &m.to_string()), ("to", &to.to_string())],
                        ),
                    );
                    self.mark_call(at, yan_surface::Mark::Lenient("N39".into()));
                    return match &e.kind {
                        j::ExprKind::Call(f, args) => self.call_expr(f, args, at, want),
                        _ => {
                            let (r, t) = self.rhs(&e, want)?;
                            Ok((r, t, None))
                        }
                    };
                }
                let flagged;
                let mut flag_mark = None;
                let args = if let j::ExprKind::Name(module) = &b.kind
                    && module == "re"
                    && !self.value_bound(module)
                    && !self.cx.strict
                    && let Some((a, keyword)) = self.re_flags(m, args)
                {
                    flag_mark = Some(if keyword {
                        yan_surface::Mark::FlagsKeyword
                    } else {
                        yan_surface::Mark::FlagsPositional
                    });
                    flagged = a;
                    &flagged[..]
                } else {
                    args
                };
                // Python's `re.search(pattern, s)`: compile the pattern, then call the method.
                if let j::ExprKind::Name(module) = &b.kind
                    && module == "re"
                    && !self.value_bound(module)
                    && !self.cx.strict
                    && let Some(meth) = match m.as_str() {
                        "match" | "search" | "fullmatch" | "split" | "sub" => Some(m.as_str()),
                        f if FIND_ALL.contains(&f) => Some("find_all"),
                        FIND_ALL_TEXT => Some("find_all_text"),
                        _ => None,
                    }
                    && let [pat, rest @ ..] = args
                    && pat.name.is_none()
                    && !rest.is_empty()
                {
                    if let j::ArgKind::Expr(p) = &pat.kind
                        && self
                            .ty_of_local(p)
                            .is_some_and(|t| self.g.is_std(&t, "Regex"))
                    {
                        self.lenient(
                            "N40",
                            at,
                            &yan_diag::message("N40", &[("m", &m.to_string()), ("meth", meth)]),
                        );
                        self.mark_call(at, yan_surface::Mark::Lenient("N40".into()));
                        if meth == "find_all" {
                            self.mark_call(at, yan_surface::Mark::Alias(m.clone()));
                        }
                        return self.method(p, meth, *name_at, rest, at);
                    }
                    let item = self.item.clone();
                    self.cx.note(
                        "N35",
                        at,
                        &item,
                        yan_diag::message("N35", &[("m", m), ("meth", meth)]),
                    );
                    let name = |n: &str| j::Expr {
                        kind: j::ExprKind::Name(n.to_owned()),
                        span: b.span,
                        paren: false,
                    };
                    let compile = j::Expr {
                        kind: j::ExprKind::Attr(
                            Box::new(name("regex")),
                            "compile".to_owned(),
                            *name_at,
                        ),
                        span: b.span,
                        paren: false,
                    };
                    let compiled = j::Expr {
                        kind: j::ExprKind::Call(Box::new(compile), vec![pat.clone()]),
                        span: b.span,
                        paren: false,
                    };
                    self.mark_call(at, yan_surface::Mark::Lenient("N35".into()));
                    if meth == "find_all" {
                        self.mark_call(at, yan_surface::Mark::Alias(m.clone()));
                    }
                    if let Some(m) = flag_mark {
                        self.mark_call(at, m);
                    }
                    return self.method(&compiled, meth, *name_at, rest, at);
                }
                if matches!(&b.kind, j::ExprKind::Name(n) if n == "gen")
                    && m == "choice"
                    && self.in_std()
                {
                    return self.gen_choice(args, at);
                }
                // `bytes.from_list` and `bytearray.from_bytes` name their type's declaring module.
                if let j::ExprKind::Name(module) = &b.kind
                    && !self.value_bound(module)
                    && let module = match module.as_str() {
                        "re" => "regex",
                        m => yan_hir::raise::TYPE_STATICS
                            .iter()
                            .find(|(t, _)| *t == m)
                            .map_or(m, |(_, m)| *m),
                    }
                    && let Some(d) = crate::stdlib::decl(&format!("std.{module}.{m}"))
                    && !d.cap
                {
                    return self.module_call(module, m, args, at);
                }
                if let (j::ExprKind::Call(f, fargs), "context") = (&b.kind, m.as_str()) {
                    return self.context(f, fargs, b.span, args, at);
                }
                if let j::ExprKind::Name(module) = &b.kind
                    && let Some(r) = self.missing_std_member(module, m, args, at, *name_at)?
                {
                    return Ok(r);
                }
                let r = self.method(b, m, *name_at, args, at)?;
                if let (Rhs::Call(c), _, _) = &r
                    && yan_core::nondet::op(c).is_some()
                    && !self.sig.caps.iter().any(|c| c == "nondet")
                {
                    self.err(
                        "E709",
                        at,
                        yan_diag::message("E709.depends_other_tasks", &[("m", m)]),
                    );
                }
                if let (Rhs::Call(c), _, _) = &r
                    && c.path.join(".") == "std.actor.share"
                    && let Some(Ty::Coll("Actor", ts)) = self.ty_of_local(b)
                {
                    self.wire_handlers(&ts[0], at);
                }
                if let (Rhs::Call(c), _, _) = &r
                    && matches!(
                        c.path.join(".").as_str(),
                        "std.chan.sender.send" | "std.chan.sender.try_send"
                    )
                    && c.targs.iter().any(|t| {
                        matches!(t, y::TArg::Type(t) if !auto_traits(&|n| self.g.decl(n), t).send)
                    })
                    && let Some(a) = args.first()
                {
                    self.err(
                        "E415",
                        a.span,
                        yan_diag::message("E415.not_send", &[]),
                    );
                }
                Ok(r)
            }
            _ => {
                let (a, t) = self.atom(f, None)?;
                match (a, &t) {
                    (Atom::Name(n, _), Ty::Fn(..)) => {
                        self.call_local(&n, t.clone(), f.span, args, at)
                    }
                    _ => unsupported(yan_diag::message("E017.calling_value", &[])),
                }
            }
        }
    }
}
