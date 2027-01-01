use super::subscript::Head;
use super::*;

impl Lower<'_, '_, '_> {
    pub(super) fn rhs(&mut self, e: &j::Expr, want: Option<&Ty>) -> R<(Rhs, Ty)> {
        self.rhs_inner(e, want).map_err(|u| u.at(e.span))
    }

    pub(super) fn rhs_inner(&mut self, e: &j::Expr, want: Option<&Ty>) -> R<(Rhs, Ty)> {
        use j::ExprKind as K;
        let at = e.span;
        match self.head_sub(e)? {
            Some(Head::Place(e, sub)) => return self.under(sub, |l| l.rhs_inner(&e, want)),
            Some(Head::Endless) => return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)),
            None => {}
        }
        if let Some(a) = self.get_mut_alias(e) {
            return self.rhs_inner(&a, want);
        }
        if let Some(a) = self.unreflect(e) {
            return self.rhs_inner(&a, want);
        }
        if let Some((f, _)) = self
            .reflect
            .iter()
            .rev()
            .find(|(f, _)| crate::reflect::read_of(e, f) == Some("ty"))
        {
            return unsupported(yan_diag::message(
                "E017.ty_body_reflecting",
                &[("f", &f.to_string())],
            ));
        }
        Ok(match &e.kind {
            K::Name(n) if self.stage.iter().any(|(m, _)| m == n) => {
                let v = self
                    .stage
                    .iter()
                    .rev()
                    .find(|(m, _)| m == n)
                    .expect("checked")
                    .1;
                let (a, t) = v.atom(at);
                (Rhs::Atom(a), t)
            }
            K::Reflect(_, f) => {
                self.last_use.mark_read(f);
                self.err("E291", at, yan_diag::message("E291", &[("f", f)]));
                (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)
            }
            K::Stage(x) => match fold(x, &self.stage) {
                Some(v) => {
                    let (a, t) = v.atom(at);
                    (Rhs::Atom(a), t)
                }
                None => {
                    return unsupported(yan_diag::message("E017.stage_expressions_function", &[]));
                }
            },
            K::Name(n) if self.narrowed(n).is_some() => {
                let m = self.narrowed(n).expect("checked").to_owned();
                self.last_use.mark_read(n);
                let t = self.locals[&m].ty.clone();
                (Rhs::Atom(Atom::Name(m, at)), t)
            }
            K::Name(n) => {
                if let Some(l) = self.locals.get(n) {
                    (Rhs::Atom(Atom::Name(n.clone(), at)), l.ty.clone())
                } else if let Some(t) = self.g.consts.get(n) {
                    self.lazy_as_value(n)?;
                    (Rhs::Atom(Atom::Name(n.clone(), at)), t.clone())
                } else if self.g.extern_statics.contains(n) {
                    // Reading an extern static is a call without arguments (12.1).
                    let (r, t, _) = self.user_call(n, None, &[], at)?;
                    (r, t)
                } else if self.g.fns.get(n).is_some_and(|s| s.is_unsafe) {
                    self.err("E912", at, yan_diag::message("E912", &[("n", n)]));
                    (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)
                } else if let Some(s) = self.g.variant_of.get(n).cloned() {
                    if self.g.shared_variants.contains(n) {
                        self.err(
                            "E200",
                            at,
                            yan_diag::message("E200.variant_several_sums", &[("n", n)]),
                        );
                        (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)
                    } else {
                        let (r, t, _) = self.variant_call(n, &s, &[], at, want)?;
                        (r, t)
                    }
                } else if self.pending.contains_key(n) {
                    // A pending lambda used as a value before any call takes its types from the
                    // callable type expected here, and is created here (its captures are stable).
                    let known = match want {
                        Some(Ty::Option(f)) => Some(&**f),
                        w => w,
                    };
                    let Some(w @ Ty::Fn(_, ps, ..)) = known else {
                        return unsupported(yan_diag::message("E017.lambda_expected_type", &[]));
                    };
                    if ps.iter().any(has_param) {
                        return unsupported(yan_diag::message("E017.lambda_expected_type", &[]));
                    }
                    let w = w.clone();
                    let (target, value) = self.take_pending(n)?;
                    let (r, t) = self.rhs(&value, Some(&w))?;
                    self.store(&target, None, r, t, value.span)?;
                    return self.rhs_inner(e, want);
                } else if let Some(sig) = self.g.fns.get(n)
                    && sig.tparams.is_empty()
                    && (sig.fail.is_none() || matches!(want, Some(Ty::Fn(_, _, _, Some(_), _))))
                    && sig.params.iter().all(|p| p.conv == Conv::Let)
                {
                    // A function used as a value is the lambda that calls it; one with `fail`,
                    // where a callable type with `fail` is expected, passes its failure up (R1339),
                    // and one with `uses` passes its capabilities, so the lambda captures them
                    // (7.2, R1025).
                    let names: Vec<String> =
                        (0..sig.params.len()).map(|k| format!("_{n}_{k}")).collect();
                    let name = |x: &str| j::Expr {
                        kind: K::Name(x.to_owned()),
                        span: at,
                        paren: false,
                    };
                    let args = names
                        .iter()
                        .zip(&sig.params)
                        .map(|(x, p)| j::Arg {
                            name: (!p.positional).then(|| p.name.clone()),
                            kind: j::ArgKind::Expr(name(x)),
                            span: at,
                        })
                        .collect();
                    let mut body = j::Expr {
                        kind: K::Call(Box::new(name(n)), args),
                        span: at,
                        paren: false,
                    };
                    if sig.fail.is_some() {
                        body = j::Expr {
                            kind: K::Try(Box::new(body)),
                            span: at,
                            paren: false,
                        };
                    }
                    let ty = Ty::Fn(
                        crate::ty::FnKind::default(),
                        sig.params.iter().map(|p| p.ty.clone()).collect(),
                        Box::new(sig.ret.clone()),
                        sig.fail.clone().map(Box::new),
                        None,
                    );
                    let (r, _) = self.lambda(&names, &body, Some(&ty))?;
                    (r, ty)
                } else if BUILTINS.contains(&n.as_str())
                    && let Some(f @ Ty::Fn(_, ps, ..)) = match want {
                        Some(Ty::Option(t)) => Some(&**t),
                        w => w,
                    }
                    && ps.len() == 1
                {
                    // A one-argument builtin as a value, as `key=len` (R659).
                    let x = format!("_{n}_0");
                    let name = |x: &str| j::Expr {
                        kind: K::Name(x.to_owned()),
                        span: at,
                        paren: false,
                    };
                    let arg = j::Arg {
                        name: None,
                        kind: j::ArgKind::Expr(name(&x)),
                        span: at,
                    };
                    let body = j::Expr {
                        kind: K::Call(Box::new(name(n)), vec![arg]),
                        span: at,
                        paren: false,
                    };
                    let f = f.clone();
                    self.lambda(&[x], &body, Some(&f))?
                } else if self.sig.caps.contains(n) || self.handlers.contains(n) {
                    // A capability as a value; the checker rejects returning or storing it (E306).
                    (
                        Rhs::Atom(Atom::Name(n.clone(), at)),
                        Ty::Data(self.sig.cap_trait(n)),
                    )
                } else if let Some(r) = self.par_item_name(n, at) {
                    r
                } else if let Some(t) = self.gone.get(n) {
                    if zero(t).is_some() {
                        self.hoists
                            .borrow_mut()
                            .entry(n.clone())
                            .or_insert(t.clone());
                    }
                    return unsupported(yan_diag::message("E017.binding_used_after", &[]));
                } else if self.ghosts.contains(n) {
                    self.err("E604", at, yan_diag::message("E604", &[("n", n)]));
                    (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)
                } else {
                    let names = self.names_in_scope();
                    let names = names.iter().map(String::as_str);
                    self.err_near(
                        "E200",
                        at,
                        yan_diag::message("E200.find_2", &[("n", &n.to_string())]),
                        n,
                        names,
                    );
                    (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)
                }
            }
            K::Lit(j::Lit::None) => match want {
                Some(t @ Ty::Option(_)) => (Rhs::Atom(Atom::Name("None".into(), at)), t.clone()),
                _ => (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Unit),
            },
            // `b"ab"` is `bytes.from_list([97, 98])`; each char of `value` is one byte. The
            // `ByteString` mark lets raise print the literal again (R1353).
            K::Lit(j::Lit::Str { prefix, value }) if prefix == "b" => {
                let ex = |kind| j::Expr {
                    kind,
                    span: e.span,
                    paren: false,
                };
                let items = value
                    .chars()
                    .map(|b| ex(j::ExprKind::Lit(j::Lit::Int(u32::from(b).to_string()))))
                    .collect();
                let from_list = ex(j::ExprKind::Attr(
                    Box::new(ex(j::ExprKind::Name("bytes".into()))),
                    "from_list".into(),
                    e.span,
                ));
                let list = ex(j::ExprKind::List(items));
                let arg = j::Arg {
                    name: None,
                    kind: j::ArgKind::Expr(list),
                    span: e.span,
                };
                let call = ex(j::ExprKind::Call(Box::new(from_list), vec![arg]));
                self.mark_call(e.span, yan_surface::Mark::ByteString);
                return self.rhs_inner(&call, want);
            }
            K::Lit(l) => {
                if let j::Lit::Int(s) = l
                    && int_text(s).is_ok_and(|d| d != *s)
                {
                    self.cx.lits.push((at, s.clone()));
                }
                // A raw or C string keeps its prefix as literal spelling (R855).
                if let j::Lit::Str { prefix, value } = l
                    && (prefix == "r" || prefix == "c")
                {
                    self.cx.lits.push((at, format!("{prefix}{value}")));
                }
                if let j::Lit::Str { value, .. } = l
                    && !unicode_normalization::is_nfc(value)
                {
                    let item = self.item.clone();
                    self.cx
                        .warn("W840", at, &item, yan_diag::message("W840", &[]));
                }
                if let (j::Lit::Str { prefix, value }, Some(Ty::Char)) = (l, want)
                    && (prefix.is_empty() || prefix == "r")
                    && let mut cs = value.chars()
                    && let (Some(c), None) = (cs.next(), cs.next())
                {
                    // The written `str` spelling, so raise prints `"0"`, not `c'0'` (R855).
                    if prefix.is_empty() {
                        self.cx.lits.push((at, format!("\"{value}\"")));
                    }
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Char(c), at)), Ty::Char));
                }
                if let (j::Lit::Int(s), Some(Ty::BigInt)) = (l, want) {
                    return Ok((self.bigint_lit(&int_text(s)?, at), Ty::BigInt));
                }
                if let (j::Lit::Int(s), Some(w)) = (l, want)
                    && let Some(r) = float_lit(&int_text(s)?, w, at)
                {
                    return Ok((r, w.clone()));
                }
                let t = match (l, want) {
                    (j::Lit::Int(s), _) => self.int_lit_ty(&int_text(s)?, want, at),
                    (j::Lit::Float(_), Some(w @ Ty::Fixed(n))) if n.starts_with('f') => w.clone(),
                    _ => lit_ty(l),
                };
                (Rhs::Atom(Atom::Lit(literal(l)?, at)), t)
            }
            K::FStr {
                template: false,
                pieces,
            } => self.fstr(pieces, at)?,
            K::Tuple(xs) => {
                let wants: Vec<Option<Ty>> = match want {
                    Some(Ty::Tuple(ts)) if ts.len() == xs.len() => {
                        ts.iter().cloned().map(Some).collect()
                    }
                    _ => vec![None; xs.len()],
                };
                let mut atoms = Vec::new();
                let mut tys = Vec::new();
                for (i, (x, w)) in xs.iter().zip(wants).enumerate() {
                    let (a, t) = self.atom(x, w.as_ref())?;
                    let a = self.read_before(a, &t, &xs[i + 1..], x.span);
                    self.moved_into(&a, &t, x.span);
                    atoms.push(a);
                    tys.push(t);
                }
                (Rhs::Ctor(y::Ctor::Tuple(atoms)), Ty::Tuple(tys))
            }
            K::List(xs) if let Some(w @ Ty::Array(..)) = unoption(want) => {
                self.array_literal(xs, &w.clone(), at)?
            }
            K::List(xs) if let Some(w @ Ty::Coll("Vec", _)) = unoption(want) => {
                self.vector_literal(xs, &w.clone(), at)?
            }
            K::List(xs) => {
                let mut et = match unoption(want) {
                    Some(Ty::List(t)) => Some((**t).clone()),
                    _ => None,
                };
                let mut atoms = Vec::new();
                for (i, x) in xs.iter().enumerate() {
                    let (a, t) = self.atom(x, et.as_ref())?;
                    let a = self.read_before(a, &t, &xs[i + 1..], x.span);
                    match &et {
                        Some(w) => self.expect(&t, w, x.span),
                        None => et = Some(t.clone()),
                    }
                    self.moved_into(&a, &t, x.span);
                    atoms.push(a);
                }
                let Some(et) = et else {
                    if !matches!(want, Some(Ty::Err)) {
                        self.err(
                            "E241",
                            at,
                            yan_diag::message("E241.annotate_type_empty_2", &[]),
                        );
                    }
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err));
                };
                let lt = Ty::List(Box::new(et.clone()));
                let l = self.fresh("t");
                let new = call("std.list.new", vec![et.targ()], vec![], at);
                self.bind(&l, true, &lt, Rhs::Call(new), at, at);
                for a in atoms {
                    let sp = a.span();
                    let push = call(
                        "std.list.append",
                        vec![et.targ()],
                        vec![
                            Arg::Value(Conv::Inout, Atom::Name(l.clone(), at), at),
                            Arg::Value(Conv::Sink, a, sp),
                        ],
                        sp,
                    );
                    self.emit(StmtKind::Rhs(Rhs::Call(push)), sp);
                }
                (Rhs::Atom(Atom::Name(l, at)), lt)
            }
            K::Set(xs) => {
                // `{a, b}` adds its elements to a new set left to right (13.2), as a set
                // comprehension does.
                let mut et = match unoption(want) {
                    Some(Ty::Set(t)) => Some((**t).clone()),
                    _ => None,
                };
                let mut atoms = Vec::new();
                for (i, x) in xs.iter().enumerate() {
                    let (a, t) = self.atom(x, et.as_ref())?;
                    let a = self.read_before(a, &t, &xs[i + 1..], x.span);
                    match &et {
                        Some(w) => self.expect(&t, w, x.span),
                        None => et = Some(t.clone()),
                    }
                    self.moved_into(&a, &t, x.span);
                    atoms.push(a);
                }
                let Some(et) = et else {
                    self.err(
                        "E241",
                        at,
                        yan_diag::message("E241.annotate_type_empty_2", &[]),
                    );
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err));
                };
                let st = Ty::Set(Box::new(et.clone()));
                self.float_keys(&st, at);
                let s = self.fresh("t");
                let new = call("std.set.new", vec![et.targ()], vec![], at);
                self.bind(&s, true, &st, Rhs::Call(new), at, at);
                for a in atoms {
                    let sp = a.span();
                    let add = call(
                        "std.set.add",
                        vec![et.targ()],
                        vec![
                            Arg::Value(Conv::Inout, Atom::Name(s.clone(), at), at),
                            Arg::Value(Conv::Sink, a, sp),
                        ],
                        sp,
                    );
                    self.emit(StmtKind::Rhs(Rhs::Call(add)), sp);
                }
                (Rhs::Atom(Atom::Name(s, at)), st)
            }
            K::Dict(kvs) => {
                let (mut kt, mut vt) = match unoption(want) {
                    Some(Ty::Dict(k, v)) => (Some((**k).clone()), Some((**v).clone())),
                    _ => (None, None),
                };
                let mut atoms = Vec::new();
                for (i, (k, v)) in kvs.iter().enumerate() {
                    let rest = kvs[i + 1..].iter().flat_map(|(k, v)| [k, v]);
                    let (ka, t) = self.atom(k, kt.as_ref())?;
                    let ka =
                        self.read_before(ka, &t, std::iter::once(v).chain(rest.clone()), k.span);
                    match &kt {
                        Some(w) => self.expect(&t, w, k.span),
                        None => kt = Some(t),
                    }
                    let (va, t) = self.atom(v, vt.as_ref())?;
                    let va = self.read_before(va, &t, rest, v.span);
                    match &vt {
                        Some(w) => self.expect(&t, w, v.span),
                        None => vt = Some(t),
                    }
                    atoms.push((ka, va));
                }
                let (Some(kt), Some(vt)) = (kt, vt) else {
                    if !matches!(want, Some(Ty::Err)) {
                        self.err(
                            "E241",
                            at,
                            yan_diag::message("E241.annotate_type_empty_3", &[]),
                        );
                    }
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err));
                };
                let dt = Ty::Dict(Box::new(kt.clone()), Box::new(vt.clone()));
                self.float_keys(&dt, at);
                let d = self.fresh("t");
                let targs = vec![kt.targ(), vt.targ()];
                let new = call("std.dict.new", targs.clone(), vec![], at);
                self.bind(&d, true, &dt, Rhs::Call(new), at, at);
                for (k, v) in atoms {
                    let sp = k.span();
                    let ins = call(
                        "std.dict.insert",
                        targs.clone(),
                        vec![
                            Arg::Value(Conv::Inout, Atom::Name(d.clone(), at), at),
                            Arg::Value(Conv::Sink, k, sp),
                            Arg::Value(Conv::Sink, v, sp),
                        ],
                        sp,
                    );
                    self.emit(StmtKind::Rhs(Rhs::Call(ins)), sp);
                }
                (Rhs::Atom(Atom::Name(d, at)), dt)
            }
            K::Attr(b, m, _)
                if let K::Name(module) = &b.kind
                    && !self.locals.contains_key(module)
                    && let Some(v) = crate::stdlib::konst(&format!("std.{module}.{m}")) =>
            {
                let (r, t) = self.rhs(v, want)?;
                let (span, kind) = match &r {
                    Rhs::Atom(Atom::Lit(_, sp)) => (*sp, crate::marks::Kind::Lit),
                    Rhs::Call(c) => (c.span, crate::marks::Kind::Call),
                    _ => (at, crate::marks::Kind::Stmt),
                };
                self.cx.marks.push(crate::marks::Pending {
                    span,
                    kind,
                    call: None,
                    mark: yan_surface::Mark::Const,
                });
                (r, t)
            }
            K::Attr(b, m, _)
                if let K::Name(module) = &b.kind
                    && !self.locals.contains_key(module)
                    && let Some(s) = self.std_variant(module, m) =>
            {
                if self.g.variant_path(m, &s).len() > 1 {
                    // A variant whose bare name the module's own sum takes (#4125).
                    let (r, t, _) = self.variant_call(m, &s, &[], at, want)?;
                    (r, t)
                } else {
                    (Rhs::Atom(Atom::Name(m.clone(), at)), Ty::Data(s))
                }
            }
            K::Attr(b, m, _)
                if let K::Name(t) = &b.kind
                    && !self.locals.contains_key(t)
                    && let Some(s) = self.g.qualified_variant(t, m).map(str::to_owned) =>
            {
                let (r, t, _) = self.variant_call(m, &s, &[], at, want)?;
                crate::sum_marks::value(at, &r, &mut self.cx.marks);
                (r, t)
            }
            K::Attr(b, m, fsp)
                if let K::Name(module) = &b.kind
                    && !self.locals.contains_key(module)
                    && let Some(r) = self.missing_std_attr(module, m, e.span, *fsp) =>
            {
                r
            }
            // A lattice value's `.value` is its read (A8).
            K::Attr(b, f, _)
                if f == "value" && matches!(self.ty_of_local(b), Some(Ty::Coll("Max", _))) =>
            {
                let c = j::Expr {
                    kind: K::Call(Box::new(e.clone()), Vec::new()),
                    span: e.span,
                    paren: false,
                };
                self.rhs(&c, want)?
            }
            K::Attr(b, f, fsp) => {
                let bp = self.place(b).map_err(|u| u.at(e.span))?;
                match self.bits_record(&bp.1) {
                    Some(r) => self.bits_read(bp.0, &r, f, *fsp, at)?,
                    None => {
                        let (p, t) = self
                            .attr_place(bp, (b, f, *fsp), e.span)
                            .map_err(|u| u.at(e.span))?;
                        (Rhs::Proj(p), t)
                    }
                }
            }
            K::Index(b, k) => {
                let (p, t) = self.place(b)?;
                match map_kv(&t) {
                    Some((kt, vt)) => {
                        self.sites.insert(e.span, Site::Dict);
                        let d = self.tmp(&t, Rhs::Proj(p), b.span);
                        let (ka, kty) = self.atom(k, Some(&kt))?;
                        self.expect(&kty, &kt, k.span);
                        let path = format!("std.{}.index", t.module().expect("a map"));
                        let c = call(
                            &path,
                            vec![kt.targ(), vt.targ()],
                            vec![let_arg(d), let_arg(ka)],
                            at,
                        );
                        (Rhs::Call(c), vt)
                    }
                    // A literal `-k` on a tuple of one type is the field `n - k`, read once
                    // (R1437); past the first element it is out of range like any literal.
                    None if tuple_seq::one_type(&t).is_some()
                        && matches!(&k.kind, j::ExprKind::Lit(j::Lit::Int(s)) if s.starts_with('-')) =>
                    {
                        let Ty::Tuple(ts) = &t else {
                            unreachable!("a tuple")
                        };
                        let j::ExprKind::Lit(j::Lit::Int(s)) = &k.kind else {
                            unreachable!("a literal")
                        };
                        let from_end = s[1..]
                            .parse::<usize>()
                            .ok()
                            .and_then(|m| ts.len().checked_sub(m));
                        let lit = j::Expr {
                            kind: j::ExprKind::Lit(j::Lit::Int(
                                from_end.map_or_else(|| s.clone(), |f| f.to_string()),
                            )),
                            span: k.span,
                            paren: false,
                        };
                        let (p, t) = self.index_place(e, b, &lit, (p, t))?;
                        (Rhs::Proj(p), t)
                    }
                    // A tuple of one type indexed by anything but a literal `k >= 0` reads the
                    // list of its elements (R1437); a literal index stays a field.
                    None if tuple_seq::one_type(&t).is_some()
                        && !matches!(&k.kind, j::ExprKind::Lit(j::Lit::Int(s)) if !s.starts_with('-')) =>
                    {
                        let tup = self.tmp(&t, Rhs::Proj(p), b.span);
                        let (l, lt) = self.tuple_as_list(tup, t, b.span);
                        let Atom::Name(root, root_span) = l else {
                            unreachable!("a list is bound")
                        };
                        let lp = Place {
                            root,
                            root_span,
                            projs: Vec::new(),
                        };
                        let (p, t) = self.index_place(e, b, k, (lp, lt))?;
                        (Rhs::Proj(p), t)
                    }
                    None if t == Ty::Str => {
                        let s = self.tmp(&t, Rhs::Proj(p), b.span);
                        return self.str_char(s, b, k, at);
                    }
                    // A view's char reads its copy, whose byte offsets are the view's.
                    None if t == Ty::StrView => {
                        let s = self.tmp(&t, Rhs::Proj(p), b.span);
                        let (s, _) = self.str_of_view(&Ty::Str, s, t, b.span);
                        return self.str_char(s, b, k, at);
                    }
                    _ => {
                        let (p, t) = self.index_place(e, b, k, (p, t))?;
                        (Rhs::Proj(p), t)
                    }
                }
            }
            K::Call(f, args) => {
                let (r, t, fail) = self.call_expr(f, args, at, want)?;
                let fail = match want {
                    Some(Ty::Result(..)) => self.handled_fail(fail),
                    _ => fail,
                };
                match (fail, r) {
                    (None, Rhs::Call(c)) if self.replay_hook(&c) => (
                        Rhs::Propagate {
                            call: c,
                            via: None,
                            drops: Vec::new(),
                        },
                        t,
                    ),
                    (None, r) => (r, t),
                    (Some(fl), Rhs::Call(c)) => match want {
                        Some(w @ Ty::Result(..)) => {
                            let got = Ty::Result(Box::new(t), Box::new(fl));
                            if got.fits(w) {
                                (Rhs::Try(c), got)
                            } else {
                                // reported once here, not again where the value is stored (#2631)
                                self.expect(&got, w, at);
                                (Rhs::Try(c), Ty::Err)
                            }
                        }
                        _ => {
                            self.err("E315", at, yan_diag::message("E315", &[]));
                            let whole = crate::accuracy::whole_call(self.cx.src, at);
                            if let (Some(whole), true) = (whole, self.fail_target().is_some()) {
                                let fixed = format!("{}?", self.cx.text(whole));
                                self.cx.fix(
                                    Applicability::Auto,
                                    &yan_diag::message("E315.fix_propagate", &[]),
                                    whole,
                                    &fixed,
                                );
                            } else if let Some(whole) = whole {
                                let fixed = format!("{} else ...", self.cx.text(whole));
                                self.cx.fix(
                                    Applicability::Template,
                                    &yan_diag::message("E315.fix_handle_failure_default", &[]),
                                    whole,
                                    &fixed,
                                );
                            }
                            (Rhs::Call(c), t)
                        }
                    },
                    (Some(_), r) => (r, t),
                }
            }
            K::Try(x) => {
                let j::ExprKind::Call(f, args) = &x.kind else {
                    return self.propagate_value(x, at);
                };
                let (r, t, fail) = self.call_expr(f, args, x.span, None)?;
                match (fail, r) {
                    (Some(e), Rhs::Call(c)) => {
                        let counts = self.infer_counts(f);
                        let via = self.infer_skipping(!counts, |l| l.fail_conversion(&e, at));
                        if via.is_none() && c.path.first().is_some_and(|m| m == "std") {
                            self.std_failure_injects(&e, at);
                        }
                        // A lent temporary is stored back on the failing edge too (R765).
                        if self.lends(&c) {
                            if via.is_none() && c.path.first().is_none_or(|m| m != "std") {
                                self.fail_injects(&e, at);
                            }
                            let got = Ty::Result(Box::new(t.clone()), Box::new(e.clone()));
                            let r = self.tmp(&got, Rhs::Try(c), at);
                            return self.propagate_result(r, t, e, via, at);
                        }
                        (
                            Rhs::Propagate {
                                call: c,
                                via,
                                drops: Vec::new(),
                            },
                            t,
                        )
                    }
                    // The call was reported; what it fails with is unknown.
                    (Some(Ty::Err), r) => (r, t),
                    (None, r) if t == Ty::Err => (r, t),
                    // Inference has not found the callee's failure yet (15.3): it raises nothing.
                    (None, r) if self.inferring() => (r, t),
                    _ => return unsupported(yan_diag::message("E017.optional_call_fail", &[])),
                }
            }
            K::Unary(op, x) => match (*op, &x.kind) {
                ("-", K::Lit(j::Lit::Int(s))) if want == Some(&Ty::BigInt) => (
                    self.bigint_lit(&format!("-{}", int_text(s)?), at),
                    Ty::BigInt,
                ),
                ("-", K::Lit(j::Lit::Int(s)))
                    if let Some(w) = want
                        && let Some(r) = float_lit(&format!("-{}", int_text(s)?), w, at) =>
                {
                    (r, w.clone())
                }
                ("-", K::Lit(j::Lit::Int(s))) => {
                    let text = format!("-{}", int_text(s)?);
                    let t = self.int_lit_ty(&text, want, at);
                    (Rhs::Atom(Atom::Lit(Literal::Int(text), at)), t)
                }
                ("-", K::Lit(j::Lit::Float(s))) => (
                    Rhs::Atom(Atom::Lit(
                        Literal::Float(format!("-{}", s.replace('_', ""))),
                        at,
                    )),
                    Ty::Float,
                ),
                ("+", _) => {
                    // As for a binary operator, an expected `T | None` is a hint for `T`.
                    let hint = want.map(|w| match w {
                        Ty::Option(i) => &**i,
                        w => w,
                    });
                    let (r, t) = self.rhs(x, hint)?;
                    if self.implements(&t, "Num") || matches!(t, Ty::Coll("Duration", _)) {
                        (r, t)
                    } else {
                        let shown = self.ty_text(&t).to_string();
                        let m = if matches!(t, Ty::Option(_)) {
                            yan_diag::message("E201.which_may_none", &[("op", "+"), ("t", &shown)])
                        } else {
                            yan_diag::message("E201.unary_plus", &[("t", &shown)])
                        };
                        self.err("E201", x.span, m);
                        self.str_index_int_note(&t, &Ty::Int);
                        (r, Ty::Err)
                    }
                }
                ("-", _) => {
                    let (a, t) = self.atom(x, want)?;
                    if let Some(r) = self.vector_unary("-", &a, &t, at) {
                        return r;
                    }
                    let c = match t {
                        // `0 - x`, checked: the minimum of a signed type has no negation and
                        // panics with kind `overflow` (3.4, #2935).
                        Ty::Int | Ty::Fixed(_) if is_signed_int(&t) => {
                            self.mark_call(at, yan_surface::Mark::Negated);
                            let ty = t.scalar().expect("an integer type");
                            call(
                                &format!("sub_checked_{ty}"),
                                vec![],
                                vec![let_arg(Atom::Lit(Literal::Int("0".into()), at)), let_arg(a)],
                                at,
                            )
                        }
                        Ty::Float => Self::float_negate("f64", a, at),
                        Ty::Fixed("f32") => Self::float_negate("f32", a, at),
                        Ty::BigInt => {
                            let z = self.bigint_lit("0", at);
                            let z = self.tmp(&Ty::BigInt, z, at);
                            call("sub_bigint", vec![], vec![let_arg(z), let_arg(a)], at)
                        }
                        Ty::Coll("Duration", _) => {
                            call("std.time.duration.neg", vec![], vec![let_arg(a)], at)
                        }
                        Ty::Err => return Ok((Rhs::Atom(a), Ty::Err)),
                        t => {
                            self.err(
                                "E201",
                                x.span,
                                yan_diag::message(
                                    "E201.negate",
                                    &[("t", &self.ty_text(&t).to_string())],
                                ),
                            );
                            self.str_index_int_note(&t, &Ty::Int);
                            return Ok((Rhs::Atom(a), Ty::Err));
                        }
                    };
                    (Rhs::Call(c), t)
                }
                ("~", _) => {
                    let (a, t) = self.atom(x, want)?;
                    if let Some(r) = self.vector_unary("~", &a, &t, at) {
                        return r;
                    }
                    match t {
                        Ty::Int | Ty::BigInt => {}
                        Ty::Fixed(n) if !n.starts_with('f') => {}
                        Ty::Err => return Ok((Rhs::Atom(a), Ty::Err)),
                        t => {
                            self.err(
                                "E201",
                                x.span,
                                yan_diag::message("E201.message_2", &[("t", &t.to_string())]),
                            );
                            self.str_index_int_note(&t, &Ty::Int);
                            return Ok((Rhs::Atom(a), Ty::Err));
                        }
                    }
                    let p = format!("not_{}", t.scalar().expect("an integer"));
                    (Rhs::Call(call(&p, vec![], vec![let_arg(a)], at)), t)
                }
                _ => {
                    return unsupported(yan_diag::message("E017.unary", &[("op", op)]));
                }
            },
            K::Not(x) => {
                let a = self.cond(x)?;
                (
                    Rhs::Call(call("not_bool", vec![], vec![let_arg(a)], at)),
                    Ty::Bool,
                )
            }
            K::Binary(op @ ("and" | "or"), a, b) => {
                let x = self.cond(a)?;
                let op = *op;
                let narrow = self.narrowings(a, op == "and");
                let (v, t) = self.join(at, |l, k| {
                    let rest = l.block_with(|l| {
                        for (n, inner) in narrow {
                            l.narrow_to(&n, inner, a.span);
                        }
                        let c = l.cond(b)?;
                        l.jump(k, c, b.span);
                        Ok(())
                    })?;
                    let short = y::Block {
                        stmts: vec![y::Stmt {
                            kind: StmtKind::Jump {
                                name: k.to_owned(),
                                args: vec![Atom::Lit(Literal::Bool(op == "or"), at)],
                            },
                            span: at,
                        }],
                    };
                    let (then, els) = if op == "and" {
                        (rest, short)
                    } else {
                        (short, rest)
                    };
                    Ok((
                        y::Stmt {
                            kind: StmtKind::If {
                                cond: x,
                                then,
                                els: Some(els),
                            },
                            span: at,
                        },
                        Ty::Bool,
                    ))
                })?;
                (Rhs::Atom(v), t)
            }
            K::Binary("%", a, b) if let Some(f) = self.lenient_percent(a, b, at) => {
                self.rhs(&f, want)?
            }
            K::Binary(op, a, b) => {
                let r = self.arith(op, a, b, at, want)?;
                // Only a call `**` or a `str` `+` lowers to takes the mark; an `int` `+` is a
                // checked add, which raises as `+` with no mark (#2836).
                if matches!(*op, "**" | "+")
                    && matches!(&r.0, Rhs::Call(c) if crate::marks::is_pow(&c.path.join(".")))
                {
                    self.mark_call(at, yan_surface::Mark::Operator);
                }
                r
            }
            K::Compare(op, a, b) => self.compare(op, a, b, at)?,
            K::Cond { then, cond, els } => {
                let c = self.cond(cond)?;
                let (yes, no) = (self.narrowings(cond, true), self.narrowings(cond, false));
                let arms = Arms {
                    at,
                    then,
                    els,
                    yes,
                    no,
                    by: cond.span,
                };
                let (v, t) = match want {
                    None if !arms.yes.is_empty() => self.cond_join(c, &arms)?,
                    _ => self.cond_arms(c, &arms, want)?,
                };
                (Rhs::Atom(v), t)
            }
            K::Fallback(x, fb) => self.fallback(x, fb, at, want)?,
            K::FStr { .. } => return unsupported(yan_diag::message("E017.t_strings", &[])),
            K::Hole => return unsupported(yan_diag::message("E017.typed_holes", &[])),
            K::Comp { .. } => self.comprehension(e, want)?,
            K::Slice(b, bounds, _) => {
                let (xs, t) = self.atom(b, None)?;
                if t == Ty::Str {
                    return self.str_slice(xs, b, bounds, want, at);
                }
                if let Some(r) = self.slice_as_view(&xs, &t, bounds, want, at)? {
                    return Ok(r);
                }
                let et = match &t {
                    Ty::List(e) => (**e).clone(),
                    Ty::View(e) => return self.view_slice(xs, e, false, bounds, at),
                    Ty::MutView(e) => return self.view_slice(xs, e, true, bounds, at),
                    Ty::StrView => return self.str_view_slice(xs, b, bounds, want, at),
                    Ty::Err => return Ok((Rhs::Atom(xs), Ty::Err)),
                    t => {
                        self.err(
                            "E201",
                            b.span,
                            yan_diag::message("E201.slice", &[("t", &self.ty_text(t).to_string())]),
                        );
                        return Ok((Rhs::Atom(xs), Ty::Err));
                    }
                };
                let opt = Ty::Option(Box::new(Ty::Int));
                let mut args = vec![let_arg(xs)];
                for x in bounds {
                    let a = match x {
                        Some(x) => {
                            let (a, xt) = self.atom(x, Some(&opt))?;
                            self.expect(&xt, &opt, x.span);
                            a
                        }
                        None => Atom::Name("None".into(), at),
                    };
                    args.push(let_arg(a));
                }
                let c = call("std.list.slice_clamped", vec![et.targ()], args, at);
                (Rhs::Call(c), t)
            }
            K::Lambda(ps, body) => self.lambda(ps, body, want)?,
            K::Cast(x, j::Type::Named { path, args })
                if args.is_empty()
                    && matches!(path.as_slice(), [n] if n == "i64" || n == "int" || n == "f64")
                    && !self.fixed_local(x) =>
            {
                let conv = if path[0] != "f64" { "int" } else { "float" };
                let arg = j::Arg {
                    name: None,
                    kind: j::ArgKind::Expr((**x).clone()),
                    span: x.span,
                };
                return self.builtin(conv, &[arg], at, want);
            }
            K::Cast(x, j::Type::Named { path, args }) if args.is_empty() && path.len() == 1 => {
                return self
                    .int_conv("checked_as", &path[0], x, at)
                    .map(|(r, t, _)| (r, t));
            }
            // `x as dyn Trait` boxes `x`, moved at its last use and copied otherwise (RFC 0127 D1).
            K::Cast(x, t @ j::Type::Dyn { .. }) => {
                let target = self.g.ty(t, self.cx, at)?;
                let (a, xt) = self.atom(x, None)?;
                let Ty::Dyn(tr, _) = &target else {
                    return Ok((Rhs::Atom(a), Ty::Err));
                };
                if !self.implements(&xt, tr) {
                    let msg = yan_diag::message(
                        "E221",
                        &[("t", &self.ty_text(&xt).to_string()), ("b", tr)],
                    );
                    self.err("E221", x.span, msg);
                    return Ok((Rhs::Atom(a), Ty::Err));
                }
                if let Some((code, msg)) = crate::std_traits::dyn_target(self.g, &xt, tr) {
                    self.err(code, at, msg);
                    return Ok((Rhs::Atom(a), Ty::Err));
                }
                let a = match a {
                    Atom::Name(..) => a,
                    a => {
                        let n = self.fresh("t");
                        self.bind(&n, false, &xt, Rhs::Atom(a), x.span, x.span);
                        Atom::Name(n, x.span)
                    }
                };
                let r = match self.consume(Rhs::Atom(a.clone()), &xt, x.span) {
                    Rhs::Move(place) => Rhs::Dyn { copy: false, place },
                    Rhs::Copy(place) => Rhs::Dyn { copy: true, place },
                    _ => {
                        let Atom::Name(root, root_span) = a else {
                            unreachable!()
                        };
                        let place = Place {
                            root,
                            root_span,
                            projs: Vec::new(),
                        };
                        Rhs::Dyn { copy: true, place }
                    }
                };
                (r, target)
            }
            K::Cast(..) => return unsupported(yan_diag::message("E017.fixed_width_type", &[])),
            // Yan's `try f(x)`: the call's failure as a `Result` value, as Yan Agent reifies a failing
            // call bound at a `Result` type.
            K::Reify(x) => {
                let j::ExprKind::Call(f, args) = &x.kind else {
                    return unsupported(yan_diag::message("E017.try_anything_but", &[]));
                };
                let want = match want {
                    Some(Ty::Result(ok, _)) => Some(ok.as_ref().clone()),
                    _ => None,
                };
                let (r, t, fail) = self.call_expr(f, args, x.span, want.as_ref())?;
                match (r, t, self.handled_fail(fail)) {
                    (Rhs::Call(c), t, Some(fl)) => {
                        (Rhs::Try(c), Ty::Result(Box::new(t), Box::new(fl)))
                    }
                    (r, t, None) => {
                        self.err(
                            "E201",
                            at,
                            yan_diag::message(
                                "E201.try_call_fail",
                                &[("t", &self.ty_text(&t).to_string())],
                            ),
                        );
                        (r, t)
                    }
                    _ => return unsupported(yan_diag::message("E017.try_call", &[])),
                }
            }
            K::Wild => return unsupported(yan_diag::message("E017.value", &[])),
        })
    }

    /// A conditional with no expected type whose condition narrows a name in its first arm:
    /// lowered with that arm's narrowed type, or, when the other arm does not fit it, with the
    /// first arm's type without the narrowing, so `p if p is not None else None` stays
    /// `int | None` while `s[i] if i is not None else '?'` keeps its narrowed type (#3168). The
    /// arms are lowered again only when the first try reports an error, so a conditional nested
    /// in an arm is not lowered once per probe of its parent.
    fn cond_join(&mut self, c: Atom, arms: &Arms) -> R<(Atom, Ty)> {
        // A probe, or the lowering that reports a failed join's errors, repeats the choice the
        // conditional made when tried; replaying, it lowers once with that choice.
        // A choice holds only under the narrowing it was made under: a parent's probe lowers
        // the conditional without the narrowing its own arm gives. Only the names its arms
        // read can change it, so a parent's narrowing of another name does not split the key
        // and nested conditionals stay linear.
        let mut read = HashSet::new();
        for e in [arms.then, arms.els] {
            walk(e, &mut |x| {
                if let j::ExprKind::Name(n) = &x.kind {
                    read.insert(n.as_str());
                }
            });
        }
        let key = (
            arms.at,
            self.narrow
                .iter()
                .filter(|n| read.contains(n.0.as_str()))
                .map(|n| (n.0.clone(), n.3))
                .collect(),
        );
        // Unseen under this narrowing, it is tried, its own conditionals still replaying.
        if self.cx.cond_replay
            && let Some(want) = self.cx.cond_tries.get(&key).cloned()
        {
            return self.cond_arms(c, arms, want.as_ref());
        }
        self.cond_try(c, arms, key)
    }

    /// `cond_join` trying each choice, which it records under `key`.
    fn cond_try(&mut self, c: Atom, arms: &Arms, key: crate::CondKey) -> R<(Atom, Ty)> {
        if let Some(r) = self.attempt(|l| l.cond_arms(c.clone(), arms, None)) {
            self.cx.cond_tries.insert(key, None);
            return Ok(r);
        }
        if let Some(plain) = self.replaying(|l| l.probe(arms.then))
            && let Some(r) = self.attempt(|l| l.cond_arms(c.clone(), arms, Some(&plain)))
        {
            self.cx.cond_tries.insert(key, Some(plain));
            return Ok(r);
        }
        self.cx.cond_tries.insert(key, None);
        self.replaying(|l| l.cond_arms(c, arms, None))
    }

    /// `f` with each conditional join in it replaying the choice it made when tried.
    fn replaying<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let was = std::mem::replace(&mut self.cx.cond_replay, true);
        let r = f(self);
        self.cx.cond_replay = was;
        r
    }

    /// The conditional `arms` on the condition `c`, each arm expected to have type `want` or,
    /// with none, the else arm the first arm's type.
    fn cond_arms(&mut self, c: Atom, arms: &Arms, want: Option<&Ty>) -> R<(Atom, Ty)> {
        self.join(arms.at, |l, k| {
            let (tb, tt) = l.arm(k, arms.then, want, arms.yes.clone(), arms.by)?;
            let (eb, _) = l.arm(
                k,
                arms.els,
                Some(want.unwrap_or(&tt)),
                arms.no.clone(),
                arms.by,
            )?;
            Ok((
                y::Stmt {
                    kind: StmtKind::If {
                        cond: c,
                        then: tb,
                        els: Some(eb),
                    },
                    span: arms.at,
                },
                want.cloned().unwrap_or(tt),
            ))
        })
    }

    /// A branch block that computes `e` and jumps to `k` with it, with the names its condition
    /// (at `at`) proves present narrowed in it, as in a statement `if`.
    fn arm(
        &mut self,
        k: &str,
        e: &j::Expr,
        want: Option<&Ty>,
        narrow: Vec<(String, Ty)>,
        at: Span,
    ) -> R<(y::Block, Ty)> {
        let mut ty = Ty::Err;
        let b = self.block_with(|l| {
            for (n, inner) in narrow {
                l.narrow_to(&n, inner, at);
            }
            let (a, t) = l.atom(e, want)?;
            if let Some(w) = want {
                l.expect(&t, w, e.span);
            }
            l.moved_into(&a, &t, e.span);
            ty = t;
            l.jump(k, a, e.span);
            Ok(())
        })?;
        Ok((b, ty))
    }
}

/// Whether `t` is a signed integer type of fixed width, `int` included.
fn is_signed_int(t: &Ty) -> bool {
    match t {
        Ty::Int => true,
        Ty::Fixed(n) => n.starts_with('i'),
        _ => false,
    }
}

/// A conditional expression's arms, with the names its condition (at `by`) narrows in each.
struct Arms<'e> {
    at: Span,
    then: &'e j::Expr,
    els: &'e j::Expr,
    yes: Vec<(String, Ty)>,
    no: Vec<(String, Ty)>,
    by: Span,
}
