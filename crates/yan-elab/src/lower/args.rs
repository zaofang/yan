use super::*;

impl Lower<'_, '_, '_> {
    /// Match arguments to parameters (14.1 Calls) and lower them in parameter order.
    /// `None` when an arity error was reported. `std` says the callee is a std function, and
    /// `held` names the parameters its result holds (its `from` clause).
    /// A call that is not made stores nothing back, so its arguments' copy-backs are dropped.
    pub(super) fn args(
        &mut self,
        ps: &[crate::P],
        recv: Option<&j::Expr>,
        args: &[j::Arg],
        std: bool,
        held: &[String],
        at: Span,
    ) -> R<Option<Vec<Arg>>> {
        let lent = self.writeback.len();
        let r = self.match_args(ps, recv, args, std, held, at);
        if !matches!(r, Ok(Some(_))) {
            self.writeback.truncate(lent);
        }
        r
    }

    fn match_args(
        &mut self,
        ps: &[crate::P],
        recv: Option<&j::Expr>,
        args: &[j::Arg],
        std: bool,
        held: &[String],
        at: Span,
    ) -> R<Option<Vec<Arg>>> {
        let mut slots: Vec<Option<Given>> = (0..ps.len()).map(|_| None).collect();
        // Where each slot's argument stands in the source: the receiver first, a default after
        // every written argument.
        let mut written_at: Vec<usize> = vec![usize::MAX; ps.len()];
        let mut next = 0;
        if let Some(r) = recv {
            if ps.is_empty() {
                self.err("E202", at, yan_diag::message("E202", &[]));
                return Ok(None);
            }
            slots[0] = Some(Given::Recv(r));
            written_at[0] = 0;
            next = 1;
        }
        for (i, a) in args.iter().enumerate() {
            let (e, is_ref) = match &a.kind {
                j::ArgKind::Expr(e) => (e, false),
                j::ArgKind::Ref(e) => (e, true),
                j::ArgKind::Become(_) => {
                    return unsupported(yan_diag::message("E017.become_arguments", &[]));
                }
            };
            let k = match &a.name {
                None => {
                    if next >= ps.len() {
                        self.err(
                            "E202",
                            a.span,
                            yan_diag::message(
                                "E202.expected_arguments",
                                &[("ps", &ps.len().to_string())],
                            ),
                        );
                        return Ok(None);
                    }
                    next += 1;
                    next - 1
                }
                Some(n) => match ps.iter().position(|p| p.name == *n) {
                    Some(k) if slots[k].is_none() && !ps[k].positional => k,
                    _ => {
                        self.err(
                            "E202",
                            at,
                            yan_diag::message("E202.unexpected_argument", &[("n", n)]),
                        );
                        return Ok(None);
                    }
                },
            };
            let sp = arg_span(a, e, is_ref);
            if is_ref {
                self.packed_borrow(e, e.span);
            }
            slots[k] = Some(Given::Expr(e, is_ref, sp, a.name.is_some()));
            written_at[k] = i + 1;
        }
        // E210: parameters that share a type take keyword arguments, in a callee with three or
        // more parameters (R800). The lenient reader takes them by position and reads them as
        // keywords (N49).
        let mut unkeyed: Vec<usize> = Vec::new();
        for (k, slot) in slots.iter().enumerate().filter(|_| ps.len() > 2) {
            let Some(Given::Expr(e, _, _, keyword)) = slot else {
                continue;
            };
            let p = &ps[k];
            let shared = ps.iter().enumerate().any(|(i, q)| {
                i != k && q.ty == p.ty && !q.positional && !(recv.is_some() && i == 0)
            });
            let exempt = matches!(&e.kind, j::ExprKind::Lit(_))
                || matches!(&e.kind, j::ExprKind::Unary("-", x) if matches!(x.kind, j::ExprKind::Lit(_)))
                || matches!(&e.kind, j::ExprKind::Name(n) if *n == p.name);
            if shared && !*keyword && !exempt && !p.positional && !self.in_become {
                unkeyed.push(k);
            }
        }
        if let Some(&first) = unkeyed.first() {
            let sp = match &slots[first] {
                Some(Given::Expr(_, _, sp, _)) => *sp,
                _ => at,
            };
            if self.cx.strict || self.cx.yn {
                self.err(
                    "E210",
                    sp,
                    yan_diag::message(
                        "E210",
                        &[
                            ("name", &ps[first].name.to_string()),
                            ("ty", &ps[first].ty.to_string()),
                        ],
                    ),
                );
            } else {
                // The arguments keep the `Positional` marks of how they were written, so
                // raise prints them back by position (R839).
                self.lenient("N49", sp, &yan_diag::message("N49", &[]));
            }
        }
        let mut elems: Vec<(String, Atom)> = Vec::new();
        let mut checks: Vec<(Atom, Atom, Span)> = Vec::new();
        let mut reads: Vec<y::Stmt> = Vec::new();
        let mut inouts: Vec<(String, Vec<String>, bool)> = Vec::new();
        // Arguments run in source order, keyword ones as written (RFC 0191 D2). One that runs
        // nothing when made and takes its type from its parameter (a lambda, `[]`, `{}`, `None`)
        // goes last, so that type can come from the others: `f(xs=[], seed=1)`.
        let inert = |s: &Option<Given>| match s {
            Some(Given::Expr(e, ..)) => {
                self.fn_value(e)
                    || matches!(&e.kind, j::ExprKind::List(xs) | j::ExprKind::Set(xs) if xs.is_empty())
                    || matches!(&e.kind, j::ExprKind::Dict(xs) if xs.is_empty())
                    || matches!(&e.kind, j::ExprKind::Lit(j::Lit::None))
            }
            _ => false,
        };
        let mut order: Vec<usize> = (0..ps.len()).collect();
        order.sort_by_key(|&k| (inert(&slots[k]), written_at[k], k));
        let mut done: Vec<Option<Arg>> = (0..ps.len()).map(|_| None).collect();
        // The sources of the `MutView` arguments, for E402, and the locals the arguments may
        // change, which no slice bound may name to prove two slices apart.
        let mut views: Vec<(String, Option<super::borrows::Cut>)> = Vec::new();
        let mut written = self.may_write(args.iter().map(|a| match &a.kind {
            j::ArgKind::Expr(x) | j::ArgKind::Ref(x) | j::ArgKind::Become(x) => x,
        }));
        written.extend(super::borrows::args_written(args));
        written.extend(recv.and_then(super::borrows::root_name).map(|(n, _)| n));
        let mut view_args: Vec<usize> = Vec::new();
        let mut lent: Vec<(String, Atom)> = Vec::new();
        let mut deferred: Vec<(usize, Place, Ty, Span)> = Vec::new();
        for k in order {
            let (p, slot) = (&ps[k], slots[k].take());
            let out = &mut done[k];
            let (e, is_ref, sp) = match slot {
                Some(Given::Expr(e, r, sp, keyword)) => {
                    if self.qualified_variant(e) {
                        self.cx.marks.push(crate::marks::Pending {
                            span: sp,
                            kind: crate::marks::Kind::Arg,
                            call: Some(at),
                            mark: yan_surface::Mark::Qualified,
                        });
                    }
                    if keyword || !p.positional {
                        self.cx.marks.push(crate::marks::Pending {
                            span: sp,
                            kind: crate::marks::Kind::Arg,
                            call: Some(at),
                            mark: if keyword {
                                yan_surface::Mark::Keyword
                            } else {
                                yan_surface::Mark::Positional
                            },
                        });
                    }
                    (e, r, sp)
                }
                Some(Given::Recv(e)) => (e, p.conv == Conv::Inout, e.span),
                None => match &p.default {
                    Some(d) => {
                        let (a, t) = self.atom(&d.clone(), Some(&p.ty))?;
                        self.expect(&t, &p.ty, at);
                        // A default typed at its parameter's own type (`key=None`) says nothing
                        // about the parameters it mentions.
                        if t != p.ty {
                            self.arg_tys.push((p.ty.clone(), t.clone(), at));
                        }
                        *out = Some(Arg::Value(p.conv, a, at));
                        continue;
                    }
                    None => {
                        self.err(
                            "E202",
                            at,
                            yan_diag::message("E202.missing_argument", &[("name", &p.name)]),
                        );
                        return Ok(None);
                    }
                },
            };
            match (p.conv, is_ref) {
                (Conv::Inout, true) => {
                    if root(e).is_none() {
                        self.err("E403", sp, temporary_receiver("this call"));
                    }
                    if let Some((r, rs)) = super::borrows::root_name(e) {
                        self.source_exclusive(&r, rs, at, super::borrows::Access::Write);
                    }
                    let marks = (self.out.len(), self.dict_places.len());
                    let (pl, mut t) = self.place(e)?;
                    if let Some(read) = self.hold_dict_read(&pl, marks, &written, sp) {
                        reads.push(read);
                    }
                    let mut pl = self.pin_indexes(pl, &written, sp);
                    if let Some((root, wide)) = self.lend_optional(e, &pl, &t, &p.ty) {
                        pl.root = root;
                        t = wide;
                    }
                    self.expect_lent(&t, &p.ty, sp);
                    self.arg_tys.push((p.ty.clone(), t.clone(), sp));
                    // E402: `&q` and `&q.a` overlap, since one place is a prefix of the other.
                    let fields: Vec<&str> = pl
                        .projs
                        .iter()
                        .map_while(|p| match p {
                            Proj::Field(f, _) => Some(f.as_str()),
                            _ => None,
                        })
                        .collect();
                    let key: Vec<String> = fields.iter().map(|f| f.to_string()).collect();
                    let whole = fields.len() == pl.projs.len();
                    let overlaps = inouts.iter().any(|(r, fs, w)| {
                        *r == pl.root
                            && ((*w && key.starts_with(fs)) || (whole && fs.starts_with(&key)))
                    });
                    if overlaps {
                        self.err(
                            "E402",
                            sp,
                            yan_diag::message("E402.place_overlaps_another", &[("root", &pl.root)]),
                        );
                    }
                    inouts.push((pl.root.clone(), key, whole));
                    if pl.projs.is_empty() {
                        self.write_narrowed_back(e, &pl.root, &t, sp);
                        *out = Some(Arg::Value(
                            Conv::Inout,
                            Atom::Name(pl.root, pl.root_span),
                            sp,
                        ));
                        continue;
                    }
                    // Two elements of one list may alias: the inserted check panics if they do,
                    // once every argument has run (RFC 0191 D2).
                    if let [Proj::Index(i)] = pl.projs.as_slice() {
                        for (root, j) in &elems {
                            if *root == pl.root {
                                checks.push((j.clone(), i.clone(), sp));
                            }
                        }
                        elems.push((pl.root.clone(), i.clone()));
                    }
                    // The place's indexes ran above, in source order, pinned; its read waits
                    // for the call (RFC 0191 D2), so another argument's write to it reaches the
                    // callee.
                    deferred.push((k, pl, t, sp));
                }
                (_, true) if matches!(p.ty, Ty::MutView(_)) => {
                    if let Some((r, rs)) = super::borrows::root_name(e) {
                        self.source_exclusive(&r, rs, at, super::borrows::Access::Write);
                    }
                    let mark = self.out.len();
                    let (a, t, src) = self.mut_view_arg(e, &p.ty, &mut lent, sp)?;
                    // A whole list's view is made once every argument has run (RFC 0191 D2), as
                    // an `&` place is read; a slice's bounds run here, in source order.
                    if !matches!(e.kind, j::ExprKind::Slice(..)) {
                        reads.extend(self.out.drain(mark..));
                    }
                    self.expect(&t, &p.ty, sp);
                    self.arg_tys.push((p.ty.clone(), t.clone(), sp));
                    if let Some(src) = src {
                        let cut = super::borrows::cut(e)
                            .map(|c| c.settle(&written, |n| self.int_bound(n)));
                        self.mut_view_overlap(&mut views, src, cut, sp);
                    }
                    view_args.push(k);
                    *out = Some(Arg::Value(p.conv, a, sp));
                }
                (Conv::Inout, false) => {
                    self.err("E404", sp, yan_diag::message("E404", &[("name", &p.name)]));
                    let marked = format!("&{}", self.cx.text(sp));
                    self.cx.fix(
                        Applicability::Auto,
                        &yan_diag::message("E404.fix_pass", &[]),
                        sp,
                        &marked,
                    );
                }
                (_, true) => {
                    self.err("E405", sp, yan_diag::message("E405", &[("name", &p.name)]));
                    let amp = Span {
                        end_line: sp.line,
                        end_col: sp.col + 1,
                        ..sp
                    };
                    self.cx.fix(
                        Applicability::Auto,
                        &yan_diag::message("E405.fix_remove", &[]),
                        amp,
                        "",
                    );
                }
                (conv, false) => {
                    let mut map = Vec::new();
                    for (w, t, _) in &self.arg_tys {
                        w.unify(t, &mut map);
                    }
                    let w = p.ty.subst(&map);
                    // An unbound type parameter is no expectation: `first(["a"])` must bind `T`
                    // from the literal, not type the literal by `T`. Lambdas still need it.
                    let lambda = self.fn_value(e);
                    let w = (!matches!(w, Ty::Coll("iter", _))
                        && (lambda || !self.unbound_param(&w)))
                    .then_some(w);
                    let (a, t) = self.atom(e, w.as_ref())?;
                    // A list where a `MutView` is expected is lent with `&` (4.5).
                    if let (Ty::MutView(_), Ty::List(_)) = (&p.ty, &t) {
                        let msg = yan_diag::message("E404.mut_view", &[("name", &p.name)]);
                        self.err("E404", sp, msg);
                        let marked = format!("&{}", self.cx.text(sp));
                        self.cx.fix(
                            Applicability::Auto,
                            &yan_diag::message("E404.fix_pass", &[]),
                            sp,
                            &marked,
                        );
                        continue;
                    }
                    if let (Ty::MutView(_), Some(src)) = (&t, root(e)) {
                        self.mut_view_overlap(&mut views, src.to_owned(), None, sp);
                        view_args.push(k);
                    }
                    let (a, t) = if std {
                        let (a, t) = self.mut_as_view(&p.ty, a, t, sp);
                        self.str_of_view(&p.ty, a, t, sp)
                    } else {
                        (a, t)
                    };
                    let (a, t) = self.as_iter(&p.ty, a, t, sp)?;
                    let (a, t) = if std {
                        self.view_as_list(&p.ty, a, t, sp)
                    } else {
                        (a, t)
                    };
                    let (r, t) = self.widen(Rhs::Atom(a), t, Some(&p.ty), sp)?;
                    let a = self.tmp(&t, r, sp);
                    // A copied name that this call's arguments or the call itself may change is
                    // read where it stands (RFC 0191 D2): `h(x, bump(&x))`, `g(&x, x)`.
                    let a = self.pin_name(a, &t, &written, sp);
                    self.expect(&t, &p.ty, sp);
                    self.guard_escape(&t, sp);
                    self.arg_tys.push((p.ty.clone(), t.clone(), sp));
                    if conv == Conv::Sink {
                        self.implicit_copy(&a, &t, sp);
                        // A parameter the result holds (`from`) does not escape: the result
                        // carries what the argument borrows (`it.map(f)`, R1335).
                        if !held.contains(&p.name) {
                            self.sink_escape(e, &t, sp);
                        }
                    }
                    *out = Some(Arg::Value(conv, a, sp));
                }
            }
        }
        for read in reads {
            self.out.push(read);
        }
        for (j, i, sp) in checks {
            let c = call("exclusive_check", vec![], vec![let_arg(j), let_arg(i)], sp);
            self.emit(StmtKind::Rhs(Rhs::Call(c)), sp);
        }
        for (k, pl, t, sp) in deferred {
            let w = self.lend_place(pl, &t, sp);
            done[k] = Some(Arg::Value(Conv::Inout, w, sp));
        }
        // E402: a `MutView`'s source passed again in the call (4.5, 4.3).
        for (k, a) in done.iter().enumerate() {
            if let Some(Arg::Value(_, Atom::Name(n, sp), _)) = a
                && views.iter().any(|(s, _)| s == n)
                && !view_args.contains(&k)
            {
                let msg = yan_diag::message("E402.passed_mutation_accessed", &[("nj", n)]);
                self.err("E402", *sp, msg);
            }
        }
        Ok(Some(done.into_iter().flatten().collect()))
    }

    /// E402: two `MutView` arguments of one call borrowing one source (4.5), unless both are
    /// slices of one place that cannot meet; else `src` joins `views`.
    fn mut_view_overlap(
        &mut self,
        views: &mut Vec<(String, Option<super::borrows::Cut>)>,
        src: String,
        cut: Option<super::borrows::Cut>,
        sp: Span,
    ) {
        let overlaps = views
            .iter()
            .any(|(s, c)| *s == src && !matches!((c, &cut), (Some(a), Some(b)) if a.apart(b)));
        if overlaps {
            let msg = yan_diag::message("E402.place_overlaps_another", &[("root", &src)]);
            self.err("E402", sp, msg);
        }
        views.push((src, cut));
    }

    /// `guard_escape` for a bound value: a guard name, or one held directly by a list, set,
    /// tuple or dict literal (R1037).
    pub(super) fn guard_escape_expr(&mut self, e: &j::Expr) {
        match &e.kind {
            j::ExprKind::Name(_) => {
                if let Some(t) = self.ty_of_local(e) {
                    self.guard_escape(&t, e.span);
                }
            }
            j::ExprKind::List(xs) | j::ExprKind::Set(xs) | j::ExprKind::Tuple(xs) => {
                xs.iter().for_each(|x| self.guard_escape_expr(x));
            }
            j::ExprKind::Dict(kvs) => kvs.iter().for_each(|(_, v)| self.guard_escape_expr(v)),
            _ => {}
        }
    }

    /// E414: a `MutexGuard` is second-class (6.3, 4.5): it is used through its own methods, and
    /// never passed on, returned or stored.
    pub(super) fn guard_escape(&mut self, t: &Ty, at: Span) {
        let held = |t: &Ty| matches!(t, Ty::Coll("MutexGuard", _));
        if held(t) || matches!(t, Ty::Option(i) if held(i)) {
            self.err(
                "E414",
                at,
                yan_diag::message("E414.mutexguard_passed_returned", &[]),
            );
        }
    }

    /// E414: the option `try_lock` returns is only a `match` scrutinee (R1038).
    pub(super) fn try_lock_named(&mut self, value: &j::Expr) {
        if j::is_try_lock_call(value) {
            self.err("E414", value.span, yan_diag::message("E414", &[]));
        }
    }

    /// Whether `t` mentions a type parameter of the callee that is not yet bound; the caller's
    /// own type parameters are fixed types here.
    pub(super) fn unbound_param(&self, t: &Ty) -> bool {
        fn free(t: &Ty, scope: &[String]) -> bool {
            match t {
                Ty::Param(n) => !scope.contains(n),
                Ty::List(t) | Ty::Set(t) | Ty::Option(t) => free(t, scope),
                Ty::Dict(a, b) | Ty::Result(a, b) => free(a, scope) || free(b, scope),
                Ty::Tuple(ts) | Ty::Coll(_, ts) | Ty::Inst(_, ts) => {
                    ts.iter().any(|t| free(t, scope))
                }
                Ty::Fn(_, ps, r) => free(r, scope) || ps.iter().any(|t| free(t, scope)),
                _ => false,
            }
        }
        free(t, &self.g.scope.borrow())
    }

    /// A collection passed where `iter[T]` is wanted is passed as its `.iter()` (R511).
    pub(super) fn as_iter(&mut self, want: &Ty, a: Atom, t: Ty, sp: Span) -> R<(Atom, Ty)> {
        let iterable = matches!(
            t,
            Ty::Str | Ty::List(_) | Ty::View(_) | Ty::Set(_) | Ty::Dict(..)
        ) || matches!(t, Ty::Coll(c, _) if c != "iter" && c != "heap");
        let (Ty::Coll("iter", _), true, Atom::Name(n, _)) = (want, iterable, &a) else {
            return Ok((a, t));
        };
        let name = j::Expr {
            kind: j::ExprKind::Name(n.clone()),
            span: sp,
            paren: false,
        };
        let f = j::Expr {
            kind: j::ExprKind::Attr(Box::new(name), "iter".into(), sp),
            span: sp,
            paren: false,
        };
        // The call's span is one column past the argument's, so the origin joins this call and not
        // the argument's own construction, which shares the argument's span.
        let at = Span {
            end_col: sp.end_col + 1,
            ..sp
        };
        let call = j::Expr {
            kind: j::ExprKind::Call(Box::new(f), vec![]),
            span: at,
            paren: false,
        };
        self.cx
            .origins
            .push((at, yan_surface::Inserted::Conversion));
        self.atom(&call, None)
    }

    /// A closure passed to a `sink` parameter escapes (4.6): a lambda that captures a view, a
    /// guard or a `var` binding is E406, and so is a value that holds a closure, directly or in a
    /// container, record or sum, and borrows (#3333). A conditional value escapes as each of its
    /// arms does, so an arm that is a parameter itself borrows nothing here, as `keep(f)` does.
    fn sink_escape(&mut self, e: &j::Expr, t: &Ty, sp: Span) {
        match &e.kind {
            j::ExprKind::Lambda(..) => self.lambda_escape(e, false),
            j::ExprKind::Cond { then, els, .. } => {
                self.sink_escape(then, t, then.span);
                self.sink_escape(els, t, els.span);
            }
            j::ExprKind::Fallback(x, fb) => {
                self.sink_escape(x, t, x.span);
                if let j::Fallback::Value(v) | j::Fallback::Bind(_, v) = &**fb {
                    self.sink_escape(v, t, v.span);
                }
            }
            _ => self.held_closure_escape(e, t, sp),
        }
    }

    /// E406 when a value of type `t` that holds a closure borrows.
    fn held_closure_escape(&mut self, e: &j::Expr, t: &Ty, sp: Span) {
        if self.g.views.carries_fn(t)
            && let Some(n) = self
                .sources(e)
                .and_then(|s| self.root_of(&s).or(s.into_iter().next()))
        {
            self.err("E406", sp, yan_diag::message("E406.borrows", &[("n", &n)]));
        }
    }

    /// `pl` with each copied index name that the call may change read now: `&xs[i]` names the
    /// element `i` held when the argument ran, though its read waits for the call.
    fn pin_indexes(&mut self, mut pl: Place, written: &HashSet<String>, at: Span) -> Place {
        for p in &mut pl.projs {
            if let Proj::Index(Atom::Name(n, _)) = p
                && self.may_change(written, n)
                && let Some(t) = self.locals.get(n.as_str()).map(|l| l.ty.clone())
                && t.is_copy()
            {
                let c = self.fresh("t");
                let a = std::mem::replace(p, Proj::Index(Atom::Name(c.clone(), at)));
                let Proj::Index(a) = a else { unreachable!() };
                self.bind(&c, false, &t, Rhs::Atom(a), at, at);
            }
        }
        pl
    }

    /// The read of `&d[k]`'s value, which `place` emitted after `marks`, taken out to run once
    /// every argument has (RFC 0191 D2): its key ran in source order and is pinned if the call
    /// may change it, so `read(a=&d["a"], b=put(&d))` passes what `put` stored.
    fn hold_dict_read(
        &mut self,
        pl: &Place,
        (out, dicts): (usize, usize),
        written: &HashSet<String>,
        at: Span,
    ) -> Option<y::Stmt> {
        if !pl.projs.is_empty() || self.dict_places.len() <= dicts {
            return None;
        }
        let d = self.dict_places.last().filter(|d| d.value == pl.root)?;
        let (key, map) = (d.key.clone(), d.map.clone());
        let k = out
            + self.out[out..].iter().position(
                |s| matches!(&s.kind, StmtKind::Let { pat: y::Pat::Bind(n), .. } if *n == pl.root),
            )?;
        let mut read = self.out.remove(k);
        if let Atom::Name(n, _) = &key
            && self.may_change(written, n)
            && let Some((kt, _)) = map_kv(&map)
            && kt.is_copy()
        {
            let c = self.fresh("t");
            self.bind(&c, false, &kt, Rhs::Atom(key.clone()), at, at);
            let pinned = Atom::Name(c, at);
            if let StmtKind::Let {
                rhs: Rhs::Call(call),
                ..
            } = &mut read.kind
                && let Some(Arg::Value(_, a, _)) = call.args.get_mut(1)
            {
                *a = pinned.clone();
            }
            self.dict_places.last_mut().expect("held above").key = pinned;
        }
        Some(read)
    }

    /// `a` read now if it is a copied local that `written` may change (RFC 0191 D2).
    fn pin_name(&mut self, a: Atom, t: &Ty, written: &HashSet<String>, at: Span) -> Atom {
        match &a {
            Atom::Name(n, _) if t.is_copy() && self.may_change(written, n) => {
                let c = self.fresh("t");
                self.bind(&c, false, t, Rhs::Atom(a), at, at);
                Atom::Name(c, at)
            }
            _ => a,
        }
    }

    /// `a`, an operand that runs before `later`, read now if `later` may change it (RFC 0191
    /// D2): `[x, bump(&x)]` and `x + bump(&x)` hold the `x` from before the bump.
    pub(super) fn read_before<'e>(
        &mut self,
        a: Atom,
        t: &Ty,
        later: impl IntoIterator<Item = &'e j::Expr>,
        at: Span,
    ) -> Atom {
        if !matches!(a, Atom::Name(..)) {
            return a;
        }
        let written = self.may_write(later);
        self.pin_name(a, t, &written, at)
    }

    /// Whether the call may change the local `n`: a name `written` holds, or the local a written
    /// name is narrowed to.
    fn may_change(&self, written: &HashSet<String>, n: &str) -> bool {
        written.contains(n) || written.iter().any(|w| self.narrowed(w) == Some(n))
    }

    /// A lambda, a pending lambda's name, or a builtin named as a value (`key=len`): its type
    /// comes from the parameter.
    pub(super) fn fn_value(&self, e: &j::Expr) -> bool {
        match &e.kind {
            j::ExprKind::Lambda(..) => true,
            // A lambda bound by `let` and not called yet takes its types where it is passed.
            j::ExprKind::Name(n) if self.pending.contains_key(n) && !self.value_bound(n) => true,
            j::ExprKind::Name(n) => {
                BUILTINS.contains(&n.as_str())
                    && !self.locals.contains_key(n)
                    && !self.g.fns.contains_key(n)
            }
            _ => false,
        }
    }

    /// `max(xs, key=None, default=...)` over one iterable (R658): the iterator's `max`, with
    /// `default` when it is empty, and a `value` panic when it is empty with no `default`.
    pub(super) fn extreme(
        &mut self,
        n: &str,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        let (mut xs, mut key, mut default) = (None, None, None);
        for a in args {
            let j::ArgKind::Expr(e) = &a.kind else {
                return unsupported(yan_diag::message("E017.reference_argument", &[("n", n)]));
            };
            match a.name.as_deref() {
                None => xs = Some(e),
                Some("key") => key = Some(a.clone()),
                Some("default") => default = Some(e.clone()),
                Some(k) => {
                    self.err(
                        "E202",
                        a.span,
                        yan_diag::message("E202.parameter", &[("n", n), ("k", k)]),
                    );
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                }
            }
        }
        let xs = xs.expect("one positional argument");
        let (a, t) = self.atom(xs, None)?;
        if t == Ty::Err {
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        }
        let Atom::Name(v, _) = a else {
            return unsupported(yan_diag::message("E017.literal_2", &[("n", n)]));
        };
        let recv = j::Expr {
            kind: j::ExprKind::Name(v),
            span: xs.span,
            paren: false,
        };
        let it = match t {
            Ty::Coll("iter", _) => recv,
            _ => ex(j::ExprKind::Call(
                Box::new(ex(j::ExprKind::Attr(Box::new(recv), "iter".into(), at))),
                Vec::new(),
            )),
        };
        let m = if default.is_some() {
            n.to_owned()
        } else {
            format!("{n}_nonempty")
        };
        let f = ex(j::ExprKind::Attr(Box::new(it), m.clone(), at));
        let key: Vec<j::Arg> = key.into_iter().collect();
        let Some(d) = default else {
            // This call is the iterator's, so a failing `key=` is its failure (R1173).
            return self.call_expr_inner(&f, &key, at, want);
        };
        let (r, t, _) = self.call_expr(&f, &key, at, None)?;
        if self.passes_failing.is_some()
            && let Rhs::Call(c) = r
        {
            return self.extreme_defaulted(c, t, &m, d, at);
        }
        // `default` stands in for an empty iterable only, never for a failing `key=`'s failure.
        self.unhandled();
        let Atom::Name(o, _) = self.tmp(&t, r, at) else {
            unreachable!("a call is bound to a local")
        };
        let e = ex(j::ExprKind::Fallback(
            Box::new(ex(j::ExprKind::Name(o))),
            Box::new(j::Fallback::Value(d)),
        ));
        let (r, t) = self.rhs(&e, want)?;
        Ok((r, t, None))
    }

    /// `min(xs, key=k, default=d)` whose `key=` fails, lowered as the call `w(it, key)` of
    /// `w = lambda i, k: i.min(k) else d`: a call that takes the failing closure, so `else`,
    /// `try` and a `Result` binding written on it see the key's failure (R1173, #2662 item 1),
    /// and `default` still stands in for an empty iterable only. `c` is the iterator's call
    /// `it.<m>(key)`, already lowered, and `t` its optional type.
    fn extreme_defaulted(
        &mut self,
        c: y::Call,
        t: Ty,
        m: &str,
        d: j::Expr,
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        self.passes_failing = None;
        let Ty::Option(elem) = t else {
            unreachable!("`{m}` returns an optional")
        };
        let mut ps = Vec::new();
        for a in &c.args {
            let Arg::Value(_, Atom::Name(n, _), _) = a else {
                unreachable!("the receiver and `key=` are locals")
            };
            ps.push(self.locals[n].ty.clone());
        }
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        let names: Vec<String> = ps.iter().map(|_| self.fresh("p")).collect();
        let mut pulled = names.iter().map(|n| ex(j::ExprKind::Name(n.clone())));
        let recv = pulled.next().expect("a receiver");
        let args = pulled
            .map(|e| j::Arg {
                name: None,
                kind: j::ArgKind::Expr(e),
                span: at,
            })
            .collect();
        let body = ex(j::ExprKind::Fallback(
            Box::new(ex(j::ExprKind::Call(
                Box::new(ex(j::ExprKind::Attr(Box::new(recv), m.to_owned(), at))),
                args,
            ))),
            Box::new(j::Fallback::Value(d)),
        ));
        let want = Ty::Fn(false, ps, elem.clone());
        let (f, ft) = self.lambda(&names, &body, Some(&want))?;
        // A named local, not a temporary: the call takes it by name.
        let w = self.fresh(&format!("{m}_default_"));
        self.bind(&w, false, &ft, f, at, at);
        Ok((Rhs::Call(call(&w, Vec::new(), c.args, at)), *elem, None))
    }

    pub(super) fn positional<'e>(
        &mut self,
        args: &'e [j::Arg],
        n: usize,
        what: &str,
        at: Span,
    ) -> R<Option<Vec<&'e j::Expr>>> {
        let mut out = Vec::new();
        for a in args {
            match (&a.name, &a.kind) {
                (None, j::ArgKind::Expr(e)) => out.push(e),
                _ => {
                    return unsupported(yan_diag::message(
                        "E017.keyword_reference_arguments",
                        &[("what", what)],
                    ));
                }
            }
        }
        if out.len() != n {
            self.err(
                "E202",
                at,
                yan_diag::message(
                    "E202.takes_argument",
                    &[
                        ("what", what),
                        ("n", &n.to_string()),
                        ("else", (if n == 1 { "" } else { "s" })),
                    ],
                ),
            );
            return Ok(None);
        }
        Ok(Some(out))
    }

    /// `deque(xs, maxlen=n)`, `heap(xs)`, `sorted_dict(d)`, `sorted_set(xs)`, each argument optional (R488).
    pub(super) fn collection(
        &mut self,
        n: &str,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty)> {
        let (name, arity) = crate::ty::collection(n).expect("a collection name");
        let (mut src, mut maxlen) = (None, None);
        for a in args {
            match (a.name.as_deref(), &a.kind) {
                (None, j::ArgKind::Expr(e)) if src.is_none() => src = Some(e),
                (Some("maxlen"), j::ArgKind::Expr(e)) | (None, j::ArgKind::Expr(e))
                    if name == "deque" && maxlen.is_none() =>
                {
                    maxlen = Some(e)
                }
                _ => {
                    self.err(
                        "E202",
                        a.span,
                        yan_diag::message("E202.unexpected_argument_2", &[("n", n)]),
                    );
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err));
                }
            }
        }
        let wanted = match want {
            Some(Ty::Coll(m, ts)) if *m == name => Some(ts.clone()),
            _ => None,
        };
        let src_ty = |ts: &[Ty]| match ts {
            [k, v] => Ty::Dict(Box::new(k.clone()), Box::new(v.clone())),
            [t] => Ty::List(Box::new(t.clone())),
            _ => Ty::Err,
        };
        let mut out = Vec::new();
        let ts = match src {
            Some(e) => {
                let (a, t) = self.atom(e, wanted.as_deref().map(src_ty).as_ref())?;
                let ts = match (&t, arity) {
                    (Ty::Dict(k, v), 2) => vec![(**k).clone(), (**v).clone()],
                    (Ty::List(x), 1) => vec![(**x).clone()],
                    (Ty::Err, _) => return Ok((Rhs::Atom(a), Ty::Err)),
                    _ => {
                        self.err(
                            "E201",
                            e.span,
                            yan_diag::message(
                                "E201.does_take",
                                &[("n", n), ("t", &self.ty_text(&t).to_string())],
                            ),
                        );
                        return Ok((Rhs::Atom(a), Ty::Err));
                    }
                };
                out.push(sink_arg(a));
                ts
            }
            None => match wanted {
                Some(ts) => ts,
                None => {
                    self.err("E241", at, yan_diag::message("E241", &[("n", n)]));
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err));
                }
            },
        };
        if let Some(e) = maxlen {
            if out.is_empty() {
                let new = call("std.list.new", vec![ts[0].targ()], vec![], at);
                let xs = self.tmp(&src_ty(&ts), Rhs::Call(new), at);
                out.push(sink_arg(xs));
            }
            let (a, t) = self.atom(e, Some(&Ty::Int))?;
            self.expect(&t, &Ty::Int, e.span);
            out.push(let_arg(a));
        }
        let path = format!("std.prelude.{name}");
        let targs = ts.iter().map(Ty::targ).collect();
        Ok((Rhs::Call(call(&path, targs, out, at)), Ty::Coll(name, ts)))
    }

    /// `e` as an expression that can be lowered twice: a name or a literal as written, anything
    /// else bound to a temporary first. A call that lowers to a literal is bound too, so it is
    /// not run again.
    pub(super) fn reusable(&mut self, e: &j::Expr) -> R<j::Expr> {
        self.reusable_as(e, None)
    }

    /// `reusable` with `e` lowered at `want`.
    pub(super) fn reusable_as(&mut self, e: &j::Expr, want: Option<&Ty>) -> R<j::Expr> {
        if matches!(&e.kind, j::ExprKind::Name(_) | j::ExprKind::Lit(_))
            || matches!(&e.kind, j::ExprKind::Unary("-", x) if matches!(x.kind, j::ExprKind::Lit(_)))
        {
            return Ok(e.clone());
        }
        let (a, t) = self.atom(e, want)?;
        let a = match a {
            Atom::Lit(..) if !super::borrows::has_call(e) => return Ok(e.clone()),
            Atom::Lit(..) => {
                let n = self.fresh("t");
                self.bind(&n, false, &t, Rhs::Atom(a), e.span, e.span);
                Atom::Name(n, e.span)
            }
            a => a,
        };
        let Atom::Name(n, span) = a else {
            unreachable!("a temporary is a name")
        };
        Ok(j::Expr {
            kind: j::ExprKind::Name(n),
            span,
            paren: false,
        })
    }

    /// Records how the source spelled the call at `at`: `x.f()` or `f(x)` (RFC 0034 step 4).
    pub(super) fn mark_call(&mut self, at: Span, mark: yan_surface::Mark) {
        self.cx.marks.push(crate::marks::Pending {
            span: at,
            kind: crate::marks::Kind::Call,
            call: None,
            mark,
        });
    }
}

/// Where argument `a`, whose value is `e`, is reported: a keyword argument at its value, with
/// the `&` that sits just before a lent place.
pub(super) fn arg_span(a: &j::Arg, e: &j::Expr, is_ref: bool) -> Span {
    match (&a.name, is_ref) {
        (None, _) => a.span,
        (Some(_), false) => e.span,
        (Some(_), true) => Span {
            col: e.span.col.saturating_sub(1),
            ..e.span
        },
    }
}
