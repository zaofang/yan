use super::*;

/// The local that holds a `try_lock` option for the length of its `match`.
pub(super) const TRY_LOCK_TMP: &str = "try_lock";

impl Lower<'_, '_, '_> {
    pub(super) fn match_(&mut self, scrutinee: &j::Expr, cases: &[j::Case], at: Span) -> R<()> {
        // A `try_lock` option is matched in place (R1038): it is bound in a block of its own that
        // ends with the match, so drop elaboration unlocks there on every path out, as for `with`.
        if j::is_try_lock_call(scrutinee) {
            let tmp_name = self.fresh(TRY_LOCK_TMP);
            let tmp = j::Expr {
                kind: j::ExprKind::Name(tmp_name.clone()),
                span: scrutinee.span,
                paren: false,
            };
            let bind = j::Stmt {
                kind: j::StmtKind::Bind {
                    mutable: false,
                    target: tmp_name,
                    target_span: scrutinee.span,
                    ty: None,
                    value: scrutinee.clone(),
                },
                span: at,
            };
            let m = j::Stmt {
                kind: j::StmtKind::Match {
                    scrutinee: tmp,
                    cases: cases.to_vec(),
                },
                span: at,
            };
            let b = self.block(&[bind, m])?;
            self.emit(StmtKind::Unsafe(b), at);
            return Ok(());
        }
        let (a, t) = self.atom(scrutinee, None)?;
        let g = self.g;
        let catch_all = |p: &j::Pat| catches_all(g, p);
        let open = matches!(&t, Ty::Data(d) if self.g.std_sums.contains(d) && crate::stdlib::non_exhaustive(d));
        if let Ty::Data(d) = &t
            && self.g.sums.contains_key(d)
            && !open
            && !g.is_c_enum(d)
            && let Some(c) = cases
                .iter()
                .find(|c| matches!(c.pat, j::Pat::Wild) && c.span != at)
        {
            if self.cx.yn {
                let item = self.item.clone();
                self.cx.warn(
                    "W811",
                    c.span,
                    &item,
                    yan_diag::message("W811", &[("d", d)]),
                );
            } else {
                self.err("E502", c.span, yan_diag::message("E502", &[("d", d)]));
            }
        }
        // A guarded case covers nothing: its guard may fail, and an unmatched value would leave
        // the `match` (#3424).
        let bools = |b: bool| {
            cases.iter().any(|c| {
                c.guard.is_none()
                    && matches!(&c.pat, j::Pat::Lit(e) if matches!(e.kind, j::ExprKind::Lit(j::Lit::Bool(x)) if x == b))
            })
        };
        let variant = |n: &str| self.g.variant_of.contains_key(n);
        let (int_cov, short) = match &t {
            Ty::Int => (crate::coverage::int_match(scrutinee, cases, variant), None),
            t if crate::covering::by_length(t) => {
                match crate::coverage::len_match(scrutinee, cases, variant) {
                    Some((dead, short)) => (Some((dead, short.is_none())), short),
                    None => (None, None),
                }
            }
            _ => (None, None),
        };
        let covered = cases.iter().any(|c| c.guard.is_none() && catch_all(&c.pat))
            || (matches!(t, Ty::Bool) && bools(true) && bools(false))
            || int_cov.as_ref().is_some_and(|(_, all)| *all);
        // Yan Core decides a sum, tuple or record (RFC 0223 D1); elaboration decides the rest.
        let core = crate::covering::by_core(self.g, &t) && !open;
        if !core && !covered {
            let message = crate::covering::uncovered(&self.ty_text(&t).to_string(), short);
            self.err("E503", at, message);
        }
        let mut seen_variants: Vec<&str> = Vec::new();
        let mut closed = false;
        for (i, c) in cases.iter().enumerate() {
            let dup = matches!(&c.pat, j::Pat::Path { path, args: None }
                if path.len() == 1 && seen_variants.contains(&path[0].as_str()));
            let empty = int_cov.as_ref().is_some_and(|(dead, _)| dead[i]);
            if closed || dup || empty {
                let item = self.item.clone();
                self.cx
                    .warn("W853", c.span, &item, yan_diag::message("W853", &[]));
                self.cx.fix_remove_block(
                    yan_diag::Applicability::Auto,
                    &yan_diag::message("W853.fix_remove_arm", &[]),
                    c.span.line,
                );
            }
            if self.n25(&c.pat)
                && let j::Pat::Path { path, .. } = &c.pat
            {
                self.lenient(
                    "N25",
                    c.span,
                    &yan_diag::message("N25", &[("n", &path[0].to_string())]),
                );
            }
            if c.guard.is_none() {
                closed |= catch_all(split_as(&c.pat).0);
                if let j::Pat::Path { path, args: None } = &c.pat
                    && path.len() == 1
                    && self.g.variant_of.contains_key(&path[0])
                {
                    seen_variants.push(path[0].as_str());
                }
            }
        }
        if cases.iter().any(|c| c.guard.is_some()) {
            // Every value matches a case that leaves the block: Yan Core checks the covering
            // match of a sum, tuple or record, and elaboration the rest (RFC 0220 D3, 0223 D2).
            let exhaustive = core || closed || covered;
            return self.guarded_match(a, &t, cases, core && !closed, exhaustive, at);
        }
        // A binder of a pattern on a list element is a view of the element, so moving it is E413.
        let view = matches!(&a, Atom::Name(n, _) if self.element_view(n).is_some());
        let mut arms = Vec::new();
        for (i, c) in cases.iter().enumerate() {
            let mut pat = y::Pat::Wild;
            let b = self.block_with(|l| {
                let (inner, alias) = split_as(&c.pat);
                let (mut p, mut binds) = l.pat(inner, &t, at)?;
                l.no_capability_names(binds.iter().map(|(n, _)| n.as_str()), c.span);
                let renamed = l.mutable_binders(&mut p, &mut binds);
                let n25 = l.n25(inner);
                crate::pat_marks::arm(at, cases.len(), i, inner, &p, n25, &mut l.cx.marks);
                let g = l.g;
                let sum = |t: &str, v: &str| g.qualified_variant(t, v).is_some();
                crate::sum_marks::arm(at, cases.len(), i, inner, &p, &sum, &mut l.cx.marks);
                pat = p;
                for (n, ty) in binds {
                    let copy = ty.is_copy();
                    l.declare(&n, ty);
                    if view && !copy {
                        l.mark_element_view(&n, at);
                    }
                }
                if let Some(n) = alias {
                    l.no_capability_names([n], c.span);
                    let rhs = l.capture_rhs(&a, &t, false, c.span);
                    let m = l.mutable_alias(n);
                    l.bind(n, m, &t, rhs, c.span, at);
                    if view && !t.is_copy() {
                        l.mark_element_view(n, at);
                    }
                    crate::pat_marks::captured(at, cases.len(), i, &mut l.cx.marks);
                }
                l.rebind_mutable(renamed, c.span);
                l.stmts(&c.body.stmts)
            })?;
            arms.push((pat, b));
        }
        self.emit(StmtKind::Match { scrutinee: a, arms }, at);
        Ok(())
    }

    /// Yan's `match` has no guards, so a guarded one is a block that tries each case in turn:
    /// a one-case match per case whose arm runs the body when the guard holds and leaves.
    /// A guarded case covers nothing (R606), so when no case is a catch-all the block ends with
    /// a match of the unguarded cases' patterns, binders erased, that no value reaches: Yan
    /// Core's coverage check on it is the check of the whole match (#3413, #3947). The block
    /// ends with a `break` a value that matches no case takes, or with `unreachable` when the
    /// match is `exhaustive`, so no path falls out of it past its cases (RFC 0220 D3).
    pub(super) fn guarded_match(
        &mut self,
        a: Atom,
        t: &Ty,
        cases: &[j::Case],
        cover: bool,
        exhaustive: bool,
        at: Span,
    ) -> R<()> {
        let view = matches!(&a, Atom::Name(n, _) if self.element_view(n).is_some());
        let mut covering: Vec<y::Pat> = Vec::new();
        let done = self.label();
        let leave = |at| y::Stmt {
            kind: StmtKind::Break {
                label: done.clone(),
                value: None,
            },
            span: at,
        };
        let b = self.block_with(|l| {
            for c in cases {
                let mut pat = y::Pat::Wild;
                let arm = l.block_with(|l| {
                    let (inner, alias) = split_as(&c.pat);
                    let (mut p, mut binds) = l.pat(inner, t, at)?;
                    l.no_capability_names(binds.iter().map(|(n, _)| n.as_str()), c.span);
                    let renamed = l.mutable_binders(&mut p, &mut binds);
                    // Each case is a match of its own, with the wildcard arm after it.
                    let n25 = l.n25(inner);
                    crate::pat_marks::arm(c.span, 2, 0, inner, &p, n25, &mut l.cx.marks);
                    let g = l.g;
                    let sum = |t: &str, v: &str| g.qualified_variant(t, v).is_some();
                    crate::sum_marks::arm(c.span, 2, 0, inner, &p, &sum, &mut l.cx.marks);
                    if c.guard.is_none() {
                        let names: Vec<&str> = binds.iter().map(|(n, _)| n.as_str()).collect();
                        covering.push(unbound(&p, &names));
                    }
                    pat = p;
                    for (n, ty) in binds {
                        let copy = ty.is_copy();
                        l.declare(&n, ty);
                        if view && !copy {
                            l.mark_element_view(&n, at);
                        }
                    }
                    if let Some(n) = alias {
                        l.no_capability_names([n], c.span);
                        let rhs = l.capture_rhs(&a, t, c.guard.is_some(), c.span);
                        let m = l.mutable_alias(n);
                        l.bind(n, m, t, rhs, c.span, at);
                        if view && !t.is_copy() {
                            l.mark_element_view(n, at);
                        }
                        crate::pat_marks::captured(c.span, 2, 0, &mut l.cx.marks);
                    }
                    l.rebind_mutable(renamed, c.span);
                    let cond = match &c.guard {
                        None => None,
                        Some(g) => {
                            let (cond, gt) = l.atom(g, Some(&Ty::Bool))?;
                            l.expect(&gt, &Ty::Bool, g.span);
                            Some(cond)
                        }
                    };
                    let body = l.block_with(|l| {
                        l.stmts(&c.body.stmts)?;
                        if !ends(&c.body.stmts) {
                            l.out.push(leave(c.span));
                        }
                        Ok(())
                    })?;
                    match cond {
                        None => l.out.extend(body.into_stmts()),
                        Some(cond) => l.emit(
                            StmtKind::If {
                                cond,
                                then: body,
                                els: None,
                            },
                            c.span,
                        ),
                    }
                    Ok(())
                })?;
                let rest = y::Block { stmts: Vec::new() };
                l.emit(
                    StmtKind::Match {
                        scrutinee: a.clone(),
                        arms: vec![(pat, arm), (y::Pat::Wild, rest)],
                    },
                    c.span,
                );
            }
            if cover {
                let empty = || y::Block { stmts: Vec::new() };
                l.emit(
                    StmtKind::Match {
                        scrutinee: a.clone(),
                        arms: covering.drain(..).map(|p| (p, empty())).collect(),
                    },
                    at,
                );
            }
            l.out.push(match exhaustive {
                true => y::Stmt {
                    kind: StmtKind::Unreachable,
                    span: at,
                },
                false => leave(at),
            });
            Ok(())
        })?;
        self.emit(
            StmtKind::Loop {
                label: done.clone(),
                invariants: Vec::new(),
                decreases: Vec::new(),
                body: b,
            },
            at,
        );
        Ok(())
    }

    /// The right side of the binding that starts the arm of `case P as n` (R1370): the
    /// scrutinee `a`, or `copy a` where `a` is not `Copy` and is read again after the binding
    /// on some path, so the binding is not its last use (R769). A guarded case's binding never
    /// is: when the guard fails, the next case, or the covering `match`, reads the scrutinee
    /// again (R1368, #2862). Otherwise the last-use analysis decides, as for any binding of a
    /// local; a temporary is read by its `match` alone. The copy is elaboration's, so raise
    /// leaves it out (R565). A borrowed parameter left as `a` is copied by `copy_out` (R769).
    fn capture_rhs(&mut self, a: &Atom, t: &Ty, guarded: bool, at: Span) -> Rhs {
        let Atom::Name(n, sp) = a else {
            return Rhs::Atom(a.clone());
        };
        if t.is_copy() || !(guarded || self.next_use(n, *sp).is_some()) {
            return Rhs::Atom(a.clone());
        }
        self.cx.origins.push((at, yan_surface::Inserted::Copy));
        Rhs::Copy(Place {
            root: n.clone(),
            root_span: *sp,
            projs: Vec::new(),
        })
    }

    /// Whether `n` is the name of the record `ty`, whose fields a pattern `n(...)` names.
    fn record_named(&self, ty: &Ty, n: &str) -> bool {
        matches!(ty, Ty::Data(r) | Ty::Inst(r, _) if r == n && self.g.records.contains_key(r))
    }

    /// Whether `p` is a variant written without parentheses, `case A:`, which the lenient
    /// reader takes as `case A():` (N25).
    fn n25(&self, p: &j::Pat) -> bool {
        !self.cx.yn
            && matches!(p, j::Pat::Path { path, args: None }
                if path.len() == 1 && self.g.variant_of.contains_key(&path[0]))
    }

    /// The names case pattern `p` binds in its arm when it meets a value of type `ty`, as
    /// `match_` lowers it with `pat`: a bare name binds unless it names a constructor of `ty`
    /// with no fields (R347), and an `as` name binds. `None` when `p` cannot match `ty`. The
    /// lowering is undone (#3491).
    pub(super) fn case_binders(&mut self, p: &j::Pat, ty: &Ty, at: Span) -> Option<Vec<String>> {
        let (inner, alias) = split_as(p);
        let mut names = None;
        let ok = self.passes(|l| {
            let (_, binds) = l.pat(inner, ty, at)?;
            let mut n: Vec<String> = binds.into_iter().map(|(n, _)| n).collect();
            n.extend(alias.map(str::to_owned));
            names = Some(n);
            Ok(())
        });
        names.filter(|_| ok)
    }

    pub(super) fn pat(&mut self, p: &j::Pat, ty: &Ty, at: Span) -> R<(y::Pat, Vec<(String, Ty)>)> {
        Ok(match p {
            j::Pat::Wild => (y::Pat::Wild, Vec::new()),
            // `None` against an option is the variant, not a unit literal.
            j::Pat::Lit(e)
                if matches!(e.kind, j::ExprKind::Lit(j::Lit::None))
                    && matches!(ty, Ty::Option(_)) =>
            {
                let none = j::Pat::Path {
                    path: vec!["None".to_owned()],
                    args: None,
                };
                return self.pat(&none, ty, at);
            }
            j::Pat::Lit(e) => {
                let (l, lt) = match &e.kind {
                    j::ExprKind::Lit(l) => (literal(l)?, lit_ty(l)),
                    j::ExprKind::Unary("-", x) => match &x.kind {
                        j::ExprKind::Lit(j::Lit::Int(s)) => {
                            (Literal::Int(format!("-{}", int_text(s)?)), Ty::Int)
                        }
                        _ => return unsupported(yan_diag::message("E017.literal_pattern", &[])),
                    },
                    _ => return unsupported(yan_diag::message("E017.literal_pattern", &[])),
                };
                // An integer literal pattern takes a fixed-width scrutinee's type, as an integer
                // literal does wherever that type is expected: out of the type's range it is the
                // literal's E201 (3.4, #2937).
                let lt = match (&l, ty) {
                    (Literal::Int(text), Ty::Fixed(n)) if !n.starts_with('f') => {
                        self.int_lit_ty(text, Some(ty), e.span)
                    }
                    _ => lt,
                };
                if lt != Ty::Err {
                    self.expect(&lt, ty, e.span);
                }
                (y::Pat::Lit(l), Vec::new())
            }
            j::Pat::Path { path, args }
                if path.len() == 1
                    || (path.len() == 2
                        && (self.g.qualified_variant(&path[0], &path[1]).is_some()
                            || self.module_variant(&path[0], &path[1]))) =>
            {
                // A std variant named through its module, as `math.PositiveZero`, is the bare
                // variant, as it is in an expression (R852, #2913).
                let qualified = (path.len() == 2 && !self.module_variant(&path[0], &path[1]))
                    .then(|| path[0].clone());
                let path = &path[path.len() - 1..];
                // A choice's result sum names its variants by label (R634).
                let labelled = match ty {
                    Ty::Data(s) if args.is_some() => {
                        let v = format!("{s}_{}", path[0]);
                        self.g
                            .variant_of
                            .get(&v)
                            .is_some_and(|o| o == s)
                            .then_some(v)
                    }
                    _ => None,
                };
                let n = labelled.as_ref().unwrap_or(&path[0]);
                let fields: Option<Vec<(String, Ty)>> = match (ty, n.as_str()) {
                    (Ty::Option(_), "None") if args.is_none() => Some(Vec::new()),
                    (Ty::Option(t), "Some") => Some(vec![("value".into(), (**t).clone())]),
                    (Ty::Result(t, _), "Ok") => Some(vec![("value".into(), (**t).clone())]),
                    (Ty::Result(_, e), "Err") => Some(vec![("error".into(), (**e).clone())]),
                    (Ty::Inst(r, targs), _) if r == n && self.g.records.contains_key(r) => {
                        let map: Vec<_> = self.g.type_params[r]
                            .iter()
                            .cloned()
                            .zip(targs.iter().cloned())
                            .collect();
                        Some(
                            self.g.records[r]
                                .iter()
                                .map(|f| (f.name.clone(), f.ty.subst(&map)))
                                .collect(),
                        )
                    }
                    (Ty::Inst(s, targs), _) if self.g.qualified_variant(s, n).is_some() => {
                        let map: Vec<_> = self.g.type_params[s]
                            .iter()
                            .cloned()
                            .zip(targs.iter().cloned())
                            .collect();
                        self.g.sums[s].iter().find(|(v, _)| v == n).map(|(_, fs)| {
                            fs.iter()
                                .map(|f| (f.name.clone(), f.ty.subst(&map)))
                                .collect()
                        })
                    }
                    (Ty::Data(s), _) if self.g.qualified_variant(s, n).is_some() => self.g.sums[s]
                        .iter()
                        .find(|(v, _)| v == n)
                        .map(|(_, fs)| fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect()),
                    (Ty::Data(r), _) if r == n && self.g.bits(r).is_some() => {
                        return unsupported(yan_diag::message(
                            "E017.pattern_layout_bits",
                            &[("r", &r.to_string())],
                        ));
                    }
                    (Ty::Data(r), _) if r == n && self.g.records.contains_key(r) => Some(
                        self.g.records[r]
                            .iter()
                            .map(|f| (f.name.clone(), f.ty.clone()))
                            .collect(),
                    ),
                    _ => None,
                };
                let fields = match (&qualified, ty) {
                    (Some(q), Ty::Data(s) | Ty::Inst(s, _)) if q != s => None,
                    (Some(_), _) if fields.is_none() => None,
                    _ => fields,
                };
                // Core names a shared variant by its sum, since a bare name is ambiguous.
                let shared = self.g.shared_variants.contains(n.as_str());
                let (sum_path, n_path) = match ty {
                    Ty::Data(s) | Ty::Inst(s, _) if shared => (vec![s.clone(), n.clone()], true),
                    _ => (vec![n.clone()], false),
                };
                match (args, fields) {
                    (_, Some(fs))
                        if fs.is_empty()
                            && n_path
                            && args.as_ref().is_none_or(|a| a.is_empty()) =>
                    {
                        (
                            y::Pat::Ctor {
                                path: sum_path,
                                fields: Some((Vec::new(), false)),
                            },
                            Vec::new(),
                        )
                    }
                    (None, Some(fs)) if fs.is_empty() => (y::Pat::Bind(n.clone()), Vec::new()),
                    // A bare variant with fields of the type it meets tests for that variant and
                    // binds nothing, as `case B():` does: the variants N25 reads so and coverage
                    // and W853 take for a test (R1558, #4526). A record's name stays a binder.
                    (None, Some(_))
                        if self.g.variant_of.contains_key(n.as_str())
                            && !self.record_named(ty, n) =>
                    {
                        (
                            y::Pat::Ctor {
                                path: sum_path,
                                fields: Some((Vec::new(), true)),
                            },
                            Vec::new(),
                        )
                    }
                    (None, _) => (y::Pat::Bind(n.clone()), vec![(n.clone(), ty.clone())]),
                    (Some(_), None) if matches!(ty, Ty::Err) => (y::Pat::Wild, Vec::new()),
                    (Some(_), None) => {
                        self.err(
                            "E201",
                            at,
                            yan_diag::message(
                                "E201.pattern_match",
                                &[("n", n), ("ty", &self.ty_text(ty).to_string())],
                            ),
                        );
                        (y::Pat::Wild, Vec::new())
                    }
                    (Some(ps), Some(fs)) if fs.is_empty() && ps.is_empty() => {
                        (y::Pat::Bind(n.clone()), Vec::new())
                    }
                    (Some(ps), Some(fs)) => {
                        let mut pairs = Vec::new();
                        let mut binds = Vec::new();
                        for (k, (name, sub)) in ps.iter().enumerate() {
                            let f = match name {
                                Some(name) => fs.iter().find(|(f, _)| f == name),
                                None => fs.get(k),
                            };
                            let Some((fname, fty)) = f else {
                                self.err(
                                    "E203",
                                    at,
                                    yan_diag::message("E203.field_pattern", &[("n", n)]),
                                );
                                continue;
                            };
                            if let Ty::Data(r) | Ty::Inst(r, _) = ty
                                && r == n
                            {
                                self.name_field(r, fname, at);
                            }
                            let (sp, mut b) = self.pat(sub, fty, at)?;
                            pairs.push((fname.clone(), sp));
                            binds.append(&mut b);
                        }
                        let rest = pairs.len() < fs.len();
                        (
                            y::Pat::Ctor {
                                path: sum_path,
                                fields: Some((pairs, rest)),
                            },
                            binds,
                        )
                    }
                }
            }
            j::Pat::Tuple(ps) => {
                let Ty::Tuple(ts) = ty else {
                    self.err(
                        "E201",
                        at,
                        yan_diag::message(
                            "E201.tuple_pattern_match",
                            &[("ty", &self.ty_text(ty).to_string())],
                        ),
                    );
                    return Ok((y::Pat::Wild, Vec::new()));
                };
                if ts.len() != ps.len() {
                    self.err(
                        "E201",
                        at,
                        yan_diag::message(
                            "E201.tuple_pattern_match_2",
                            &[
                                ("ps", &ps.len().to_string()),
                                ("ty", &self.ty_text(ty).to_string()),
                            ],
                        ),
                    );
                    return Ok((y::Pat::Wild, Vec::new()));
                }
                let mut out = Vec::new();
                let mut binds = Vec::new();
                for (p, t) in ps.iter().zip(ts) {
                    let (sp, mut b) = self.pat(p, t, at)?;
                    out.push(sp);
                    binds.append(&mut b);
                }
                (y::Pat::Tuple(out), binds)
            }
            _ => return unsupported(yan_diag::message("E017.qualified_patterns", &[])),
        })
    }
}

/// `p` with the binders `names` read as wildcards, for a match that binds nothing.
fn unbound(p: &y::Pat, names: &[&str]) -> y::Pat {
    let go = |p: &y::Pat| unbound(p, names);
    match p {
        y::Pat::Bind(n) if names.contains(&n.as_str()) => y::Pat::Wild,
        y::Pat::Ctor { path, fields } => y::Pat::Ctor {
            path: path.clone(),
            fields: (fields.as_ref())
                .map(|(fs, rest)| (fs.iter().map(|(n, p)| (n.clone(), go(p))).collect(), *rest)),
        },
        y::Pat::Tuple(ps) => y::Pat::Tuple(ps.iter().map(go).collect()),
        y::Pat::Or(ps) => y::Pat::Or(ps.iter().map(go).collect()),
        y::Pat::Slice { elems, rest } => y::Pat::Slice {
            elems: elems.iter().map(go).collect(),
            rest: rest.as_ref().map(|_| None),
        },
        p => p.clone(),
    }
}

/// Whether every value of the scrutinee's type matches `p`, which has that type: a wildcard, a
/// binder, or a record or tuple pattern of such patterns (RFC 0220 D3).
fn catches_all(g: &Globals, p: &j::Pat) -> bool {
    match p {
        j::Pat::Wild => true,
        j::Pat::As(p, _) => catches_all(g, p),
        j::Pat::Tuple(ps) => ps.iter().all(|p| catches_all(g, p)),
        j::Pat::Path { path, args } => {
            let [n] = path.as_slice() else {
                return false;
            };
            !g.variant_of.contains_key(n)
                && args.as_ref().is_none_or(|fs| {
                    g.records.contains_key(n) && fs.iter().all(|(_, p)| catches_all(g, p))
                })
        }
        j::Pat::Lit(_) => false,
    }
}
