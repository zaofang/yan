use super::*;

impl Lower<'_, '_, '_> {
    pub(super) fn user_call(
        &mut self,
        name: &str,
        recv: Option<&j::Expr>,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        if self.g.deprecated.contains(name) {
            let item = self.item.clone();
            self.cx.warn(
                "W815",
                at,
                &item,
                yan_diag::message("W815", &[("name", name)]),
            );
        }
        let Some(sig) = self.g.fns.get(name) else {
            return unsupported(yan_diag::message("E017.message", &[("name", name)]));
        };
        if self.g.stage0_fn(name) && sig.params.iter().all(|p| p.ty != Ty::Type) {
            crate::reify::stage0_only(self.g, &self.item, name, at, self.cx);
        }
        if let Some(&(safe, variadic)) = self.g.externs.get(name) {
            if !safe && !self.in_unsafe {
                self.err("E903", at, yan_diag::message("E903", &[("name", name)]));
            }
            if variadic {
                return self.variadic_call(name, sig, args, at);
            }
            if let Some((sp, msg)) = crate::ffi::count_written(self.g, name, args, recv.is_some()) {
                self.err("E922", sp, msg);
                return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
            }
        }
        // A prelude intrinsic typed here is still called by its std path.
        let path = format!("std.prelude.{name}");
        let name = match crate::stdlib::decl(&path) {
            Some(d) if d.intrinsic => &path,
            _ => name,
        };
        self.call_sig(name, sig, recv, args, at)
    }

    /// E542: a literal `strftime` or `strptime` pattern may only use the directives its civil
    /// type has fields for (14.2).
    pub(super) fn pattern_check(&mut self, ty: &str, fmt: Option<&j::Arg>) {
        let has = match ty {
            "PlainDate" => DATE,
            "PlainTime" => TIME,
            "PlainDateTime" => DATE | TIME,
            _ => return,
        };
        let Some(j::Arg {
            kind: j::ArgKind::Expr(e),
            ..
        }) = fmt
        else {
            return;
        };
        let j::ExprKind::Lit(j::Lit::Str { prefix, value }) = &e.kind else {
            return;
        };
        if !matches!(prefix.as_str(), "" | "r") {
            return;
        }
        let msg = match directives(value) {
            Err(d) => yan_diag::message("calls.format_directive", &[("d", &d.to_string())]),
            Ok(ds) => match ds.into_iter().find(|(_, need)| need & !has != 0) {
                Some((d, _)) => {
                    yan_diag::message("calls.does_apply", &[("d", &d.to_string()), ("ty", ty)])
                }
                None => return,
            },
        };
        self.err("E542", e.span, msg);
    }

    /// E540: `PlainDate` and `PlainTime` called with integer literals only must name a real
    /// date or time (14.2).
    pub(super) fn civil_literal(&mut self, name: &str, args: &[j::Arg], at: Span) {
        let (params, mut vals): (&[&str], Vec<Option<i128>>) = match name {
            "PlainDate" => (&["y", "m", "d"], vec![None; 3]),
            "PlainTime" => (&["h", "mi", "s", "ns"], vec![None, None, Some(0), Some(0)]),
            _ => return,
        };
        for (i, a) in args.iter().enumerate() {
            let j::ArgKind::Expr(e) = &a.kind else { return };
            let j::ExprKind::Lit(j::Lit::Int(t)) = &e.kind else {
                return;
            };
            let Some(v) = int_text(t).ok().and_then(|s| s.parse().ok()) else {
                return;
            };
            let k = match &a.name {
                None => i,
                Some(n) => match params.iter().position(|p| p == n) {
                    Some(k) => k,
                    None => return,
                },
            };
            let Some(slot) = vals.get_mut(k) else { return };
            *slot = Some(v);
        }
        let Some(v) = vals.into_iter().collect::<Option<Vec<i128>>>() else {
            return;
        };
        let ok = match name {
            "PlainDate" => {
                let leap = v[0] % 4 == 0 && (v[0] % 100 != 0 || v[0] % 400 == 0);
                let dim = match v[1] {
                    2 if leap => 29,
                    2 => 28,
                    4 | 6 | 9 | 11 => 30,
                    _ => 31,
                };
                (-9999..=9999).contains(&v[0])
                    && (1..=12).contains(&v[1])
                    && (1..=dim).contains(&v[2])
            }
            _ => {
                (0..24).contains(&v[0])
                    && (0..60).contains(&v[1])
                    && (0..60).contains(&v[2])
                    && (0..1_000_000_000).contains(&v[3])
            }
        };
        if !ok {
            let shown: Vec<String> = v.iter().map(i128::to_string).collect();
            let what = if name == "PlainDate" { "date" } else { "time" };
            self.err(
                "E540",
                at,
                yan_diag::message(
                    "E540.valid",
                    &[
                        ("name", name),
                        ("shown", &shown.join(", ").to_string()),
                        ("what", what),
                    ],
                ),
            );
        }
    }

    /// The instance of template `n` for stage-0 argument `v`, lowered on first use (10.4).
    /// Its errors are E272, noted with the instantiation site.
    pub(super) fn instance(&mut self, n: &str, v: Sv, at: Span) -> R<Option<(String, Sig)>> {
        let shown = match v {
            Sv::Int(i) => i.to_string(),
            Sv::Bool(b) => b.to_string(),
        };
        let name = format!("{n}__{}", shown.replace('-', "m"));
        if let Some(s) = self.g.instances.borrow().get(&name) {
            return Ok(Some((name, s.clone())));
        }
        let (def, param) = self.g.templates[n].clone();
        let mut f = def.clone();
        f.name = name.clone();
        f.tparams.retain(|t| !matches!(t, j::TParam::Value { .. }));
        let prev = self.g.nat_binding.replace(match v {
            Sv::Int(i) if i >= 0 => Some((param.clone(), i.to_string())),
            _ => None,
        });
        if let Some(owner) = self.cx.links.homes.get(n).cloned() {
            self.cx.links.homes.insert(name.clone(), owner);
        }
        let sig = crate::sig(self.g, &f, self.cx);
        let sig = match sig {
            Ok(s) => s,
            Err(e) => {
                self.g.nat_binding.replace(prev);
                return Err(e);
            }
        };
        self.g
            .instances
            .borrow_mut()
            .insert(name.clone(), sig.clone());
        self.g.instance_order.borrow_mut().push(name.clone());
        let start = self.cx.diags.len();
        let fd = function_body(self.g, &f, &sig, false, vec![(param, v)], self.cx);
        self.g.nat_binding.replace(prev);
        let site = yan_diag::message(
            "calls.instantiated",
            &[
                ("n", n),
                ("shown", &shown.to_string()),
                ("line", &at.line.to_string()),
                ("col", &at.col.to_string()),
            ],
        );
        let quote = self.cx.text(at).to_owned();
        let mut invalid = false;
        for d in &mut self.cx.diags[start..] {
            if d.severity == yan_diag::Severity::Error {
                invalid = true;
                if d.span.is_pulled() && !at.is_pulled() {
                    let original = d.span.line - crate::package::PULLED;
                    d.notes
                        .push(format!("{n}:{}:{}: {}", original, d.span.col, d.code));
                    d.span = at;
                    d.quote.clone_from(&quote);
                    d.fixes.clear();
                }
                if !matches!(d.code.as_str(), "E270" | "E264") {
                    d.code = "E272".into();
                }
            }
            d.item = n.to_owned();
            d.notes.push(site.clone());
        }
        if invalid || fd.is_err() {
            self.g.instances.borrow_mut().remove(&name);
        }
        let fd = fd.map_err(|u| u.at(at))?;
        if invalid {
            return Ok(None);
        }
        self.g.generated.borrow_mut().push(y::Item {
            attrs: Vec::new(),
            kind: y::ItemKind::Fn(fd),
            span: f.name_span,
        });
        Ok(Some((name, sig)))
    }

    /// A call of a C variadic: the arguments past the declared ones get the default argument
    /// promotions, so none may be a type that promotes (12.3, E905).
    pub(super) fn variadic_call(
        &mut self,
        name: &str,
        sig: &Sig,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let n = sig.params.len().min(args.len());
        if sig
            .caps
            .iter()
            .any(|c| self.cap_for(&sig.cap_trait(c), c).is_none())
        {
            // Diagnose a known unpromoted argument before checking whether the call
            // can be emitted at all.
            for a in &args[n..] {
                if let j::ArgKind::Expr(e) = &a.kind
                    && let Some(t) = self.probe(e)
                    && self.variadic_promotion(&t, e.span)
                {
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                }
            }
        }
        let (rhs, t, fail) = self.call_sig(name, sig, None, &args[..n], at)?;
        let Rhs::Call(mut c) = rhs else {
            return Ok((rhs, t, fail));
        };
        for a in &args[n..] {
            let j::ArgKind::Expr(e) = &a.kind else {
                return unsupported(yan_diag::message("E017.arguments_c_variadic", &[]));
            };
            let (v, vt) = self.atom(e, None)?;
            self.variadic_promotion(&vt, e.span);
            c.args.push(let_arg(v));
        }
        Ok((Rhs::Call(c), t, fail))
    }

    fn variadic_promotion(&mut self, ty: &Ty, at: Span) -> bool {
        let to = match ty {
            Ty::Fixed("f32") => "f64",
            Ty::Fixed("i8" | "i16" | "u8" | "u16") | Ty::Bool => "c_int",
            _ => return false,
        };
        self.err(
            "E905",
            at,
            yan_diag::message("E905", &[("vt", &self.ty_text(ty).to_string()), ("to", to)]),
        );
        true
    }

    /// `asm(...)` (12.9): operands are scalars or `Vec` (E910) in registers of the target (E911).
    pub(super) fn asm(&mut self, template: &str, args: &[j::AsmArg], at: Span) -> R<()> {
        let mut operands = Vec::new();
        for a in args {
            operands.push(match a {
                j::AsmArg::Operand { dir, reg, value } => {
                    let reg = match reg {
                        j::AsmReg::Class(n) => {
                            if !ffi::register_ok(true, n) {
                                self.err(
                                    "E911",
                                    value.span,
                                    yan_diag::message("E911", &[("n", n)]),
                                );
                            }
                            y::AsmReg::Class(n.clone())
                        }
                        j::AsmReg::Explicit(n, sp) => {
                            if !ffi::register_ok(false, n) {
                                self.err(
                                    "E911",
                                    *sp,
                                    yan_diag::message("E911.register_target", &[("n", n)]),
                                );
                            }
                            y::AsmReg::Explicit(n.clone())
                        }
                    };
                    let (v, t) = self.atom(value, None)?;
                    let vec = matches!(&t, Ty::Coll(..)) && t.to_string().starts_with("Vec");
                    if !(t.scalar().is_some_and(|s| s != "bigint")
                        || matches!(t, Ty::Char | Ty::Err)
                        || vec)
                    {
                        self.err(
                            "E910",
                            value.span,
                            yan_diag::message("E910", &[("t", &self.ty_text(&t).to_string())]),
                        );
                    }
                    let dir = match dir.as_str() {
                        "in" => y::AsmDir::In,
                        "out" => y::AsmDir::Out,
                        "inout" => y::AsmDir::Inout,
                        "lateout" => y::AsmDir::Lateout,
                        d => {
                            return unsupported(yan_diag::message(
                                "E017.asm_operand_direction",
                                &[("d", d)],
                            ));
                        }
                    };
                    y::AsmOperand::Reg { dir, reg, value: v }
                }
                j::AsmArg::Typed { .. } => {
                    return unsupported(yan_diag::message("E017.typed_asm_outputs", &[]));
                }
                j::AsmArg::ClobberAbi(s) => y::AsmOperand::ClobberAbi(s.clone()),
                j::AsmArg::Option(n) => y::AsmOperand::Options(vec![n.clone()]),
            });
        }
        self.emit(
            StmtKind::Asm {
                template: template.to_owned(),
                operands,
            },
            at,
        );
        Ok(())
    }

    /// The caller's binding of capability trait `t`, which the callee binds as `callee`.
    fn cap_for(&self, t: &str, callee: &str) -> Option<String> {
        let matches = |c: &String| self.sig.cap_trait(c) == t;
        self.handlers
            .iter()
            .rev()
            .chain(&self.sig.caps)
            .filter(|c| matches(c))
            .find(|c| c.as_str() == callee)
            .or_else(|| {
                self.handlers
                    .iter()
                    .rev()
                    .chain(&self.sig.caps)
                    .find(|c| matches(c))
            })
            .cloned()
    }

    /// A call of `path` with signature `sig`. A generic callee's type arguments are inferred
    /// from the argument types, and each must implement its bounds (E221).
    pub(super) fn call_sig(
        &mut self,
        path: &str,
        sig: &Sig,
        recv: Option<&j::Expr>,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        if sig.is_unsafe && !self.in_unsafe {
            let key = if recv.is_some() {
                "E903.unsafe_method_call"
            } else {
                "E903.unsafe_fn_call"
            };
            self.err("E903", at, yan_diag::message(key, &[("path", path)]));
        }
        let mut out = Vec::new();
        for c in &sig.caps {
            let Some(binding) = self.cap_for(&sig.cap_trait(c), c) else {
                if !self.g.stage0_fn(&self.item) || !self.cx.diags.iter().any(|d| d.code == "E268")
                {
                    self.err(
                        "E301",
                        at,
                        yan_diag::message("E301.capability_scope", &[("n", c)]),
                    );
                }
                return Ok((
                    Rhs::Atom(Atom::Lit(Literal::Unit, at)),
                    Ty::Err,
                    sig.fail.as_ref().map(|_| Ty::Err),
                ));
            };
            out.push(Arg::Cap(binding, at));
        }
        let want = self.want_ret.take().filter(|(_, sp)| *sp == at);
        let outer = mem::take(&mut self.arg_tys);
        // Arguments for ghost parameters are erased with them.
        let kept: Vec<j::Arg>;
        let args = if sig.ghosts.is_empty() {
            args
        } else {
            let first = usize::from(recv.is_some());
            kept = args
                .iter()
                .enumerate()
                .filter(|(k, a)| match &a.name {
                    Some(n) => !sig.ghosts.iter().any(|(_, g)| g == n),
                    None => !sig.ghosts.iter().any(|(i, _)| *i == k + first),
                })
                .map(|(_, a)| a.clone())
                .collect();
            &kept[..]
        };
        let std = path.starts_with("std.") || self.g.std_fns.contains(path);
        let vals = self.args(&sig.params, recv, args, std, &sig.from, at);
        // After the arguments, whose own effects come first: `f(&hs, reset(&xs), g(xs))`.
        if !std {
            self.note_call_store(sig, recv, args);
        }
        let got = mem::replace(&mut self.arg_tys, outer);
        let Some(vals) = vals? else {
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        out.extend(vals);
        let mut map = Vec::new();
        for (w, t, _) in &got {
            w.unify(t, &mut map);
        }
        if let Some((w, _)) = &want {
            sig.ret.unify(w, &mut map);
        }
        // An omitted `key: Callable[[T], K] | None` is the identity: `K` is `T` (R514).
        for p in &sig.params {
            let Ty::Option(f) = &p.ty else { continue };
            let Ty::Fn(_, ps, r) = &**f else { continue };
            let ([Ty::Param(t)], Ty::Param(k)) = (ps.as_slice(), &**r) else {
                continue;
            };
            if got.iter().any(|(w, _, _)| w == &p.ty) {
                continue;
            }
            let Some(tv) = map.iter().find(|(n, _)| n == t).map(|(_, v)| v.clone()) else {
                continue;
            };
            match map.iter().find(|(n, _)| n == k) {
                None => map.push((k.clone(), tv)),
                Some((_, kv)) if *kv != tv && !matches!(kv, Ty::Err) && !matches!(tv, Ty::Err) => {
                    let msg = yan_diag::message(
                        "calls.expected_found",
                        &[
                            ("tv", &self.ty_text(&tv).to_string()),
                            ("kv", &self.ty_text(kv).to_string()),
                        ],
                    );
                    self.err("E201", at, msg);
                }
                Some(_) => {}
            }
        }
        // A parameter only a bound's arguments name is what the type's impl gives there (RFC 0126 D3).
        for (n, bounds) in &sig.tparams {
            let Some(t) = map.iter().find(|(m, _)| m == n).map(|(_, t)| t.clone()) else {
                continue;
            };
            for b in bounds.iter().filter(|b| !b.args.is_empty()) {
                if let Some(given) = self.g.bound_args(&t, &b.tr, &self.sig.tparams) {
                    for (w, a) in b.args.iter().zip(&given) {
                        w.unify(a, &mut map);
                    }
                }
            }
        }
        let mut unmet = false;
        for (n, bounds) in &sig.tparams {
            let Some((_, t)) = map.iter().find(|(m, _)| m == n) else {
                continue;
            };
            for b in bounds.iter().map(|b| b.subst(&map)) {
                if !self.g.holds(t, &b, &self.sig.tparams) {
                    unmet = true;
                    // A float meets `TotalOrd`, not `Ord` (RFC 0169 D2).
                    let total =
                        b.tr == "Ord" && self.g.implements(t, "TotalOrd", &self.sig.tparams);
                    let b = b.text(self.cx.yn);
                    let sp = got
                        .iter()
                        .find(|(w, _, _)| w.mentions(n))
                        .map_or(at, |(_, _, sp)| *sp);
                    self.err(
                        "E221",
                        sp,
                        yan_diag::message(
                            "E221",
                            &[("t", &self.ty_text(t).to_string()), ("b", &b)],
                        ),
                    );
                    if total && let Some(d) = self.cx.diags.last_mut() {
                        d.notes.push(yan_diag::message("E221.note_total_cmp", &[]));
                    }
                }
            }
        }
        // A type argument can bring a float into a `dict` key or `set` element the signature
        // names through a parameter (7.7, R344); a broken `Hash` bound already said so.
        if !unmet
            && !sig.tparams.is_empty()
            && crate::float_keys::offenders(self.g, &sig.ret).is_empty()
        {
            self.float_keys(&sig.ret.subst(&map), at);
        }
        let targs = sig
            .tparams
            .iter()
            .map(|(n, _)| {
                map.iter()
                    .find(|(m, _)| m == n)
                    .map_or(Ty::Err, |(_, t)| t.clone())
                    .targ()
            })
            .collect();
        let targs = if sig.tparams.is_empty() {
            vec![]
        } else {
            targs
        };
        // The interpreter cannot see element types, so a float `sum` is its own function: an
        // empty one is `+0.0` (RFC 0172 D11), not an int `0`.
        let float_sum = (path == "std.iter.ops.sum"
            || path == "sum" && self.g.std_fns.contains(path))
            && matches!(map.first(), Some((_, Ty::Float)));
        // The interpreter gives an `f32` and a `bigint` `std.iter.ops.sum` a typed zero (#2918,
        // #3566); `sum(xs)` of either is that sum of `xs.iter()`, as `sum`'s own body is.
        if path == "sum"
            && self.g.std_fns.contains(path)
            && let Some((_, f @ (Ty::Fixed("f32") | Ty::BigInt))) = map.first()
        {
            let f = f.clone();
            let ret = sig.ret.subst(&map);
            let it = Rhs::Call(call("std.list.iter", vec![f.targ()], out, at));
            let it = self.tmp(&Ty::Coll("iter", vec![f.clone()]), it, at);
            let c = call("std.iter.ops.sum", vec![f.targ()], vec![let_arg(it)], at);
            self.mark_call(at, yan_surface::Mark::Prelude);
            return Ok((Rhs::Call(c), ret, None));
        }
        let (path, targs) = if float_sum {
            let float = if path == "sum" {
                "std.prelude.sum_float".to_owned()
            } else {
                format!("{path}_float")
            };
            (float, vec![])
        } else {
            (path.to_owned(), targs)
        };
        Ok((
            Rhs::Call(call(&path, targs, out, at)),
            sig.ret.subst(&map),
            sig.fail.as_ref().map(|f| f.subst(&map)),
        ))
    }

    /// The signature of method `m` on `t` from an `impl`, or from a bound of a type parameter.
    pub(super) fn trait_method(&self, t: &Ty, m: &str) -> Option<Sig> {
        if let Some(s) = self.g.methods.get(&(t.to_string(), m.to_owned())) {
            return Some(s.clone());
        }
        match t {
            Ty::Param(_) | Ty::Dyn(..) => self.bound_method(t, m).map(|(_, s)| s),
            _ => self.g.generic_method(t, m),
        }
    }

    /// The trait that declares method `m` of type parameter or `dyn` type `t`, through a bound
    /// or its supertraits, and the method's signature there at `t`: the call names that trait
    /// in Yan Core, `Same.same(let x, let y)` (#2679).
    pub(super) fn bound_method(&self, t: &Ty, m: &str) -> Option<(String, Sig)> {
        let bounds = match t {
            Ty::Param(p) => &self.sig.tparams.iter().find(|(n, _)| n == p)?.1,
            // A method of `dyn Trait` is one of the trait or its supertraits (RFC 0127 D2).
            Ty::Dyn(tr, _) => &vec![crate::tybounds::Bound::plain(tr.clone())],
            _ => return None,
        };
        let mut bounds = bounds.iter().flat_map(|b| self.g.with_supers(b, t));
        bounds.find_map(|b| {
            let (_, s) = self.g.trait_sigs(&b.tr)?.iter().find(|(n, _)| n == m)?;
            let mut map = vec![("Self".to_owned(), t.clone())];
            let ps = self.g.trait_params.get(&b.tr).into_iter().flatten();
            map.extend(ps.cloned().zip(b.args.iter().cloned()));
            let mut s = s.clone();
            let scope: Vec<&str> = self.sig.tparams.iter().map(|(n, _)| n.as_str()).collect();
            s.rename_own_tparams(&map, &scope);
            for (_, bs) in &mut s.tparams {
                bs.iter_mut().for_each(|x| *x = x.subst(&map));
            }
            for q in &mut s.params {
                q.ty = q.ty.subst(&map);
            }
            s.ret = s.ret.subst(&map);
            s.fail = s.fail.map(|f| f.subst(&map));
            Some((b.tr.clone(), s))
        })
    }

    /// `t` implements trait `b`: an `impl`, or a type parameter bounded by it.
    pub(super) fn implements(&self, t: &Ty, b: &str) -> bool {
        self.g.implements(t, b, &self.sig.tparams)
    }

    pub(super) fn ctor(
        &mut self,
        sum: Option<&str>,
        name: &str,
        ps: &[crate::P],
        args: &[j::Arg],
        at: Span,
    ) -> R<Rhs> {
        if sum.is_none_or(|s| s == name) {
            self.name_all_fields(name, at);
        }
        let before = self.cx.marks.len();
        let Some(vals) = self.args(ps, None, args, false, &[], at)? else {
            return Ok(Rhs::Atom(Atom::Lit(Literal::Unit, at)));
        };
        // A constructor has no argument nodes: the marks of its own arguments go on its fields,
        // joined by atom span. Marks inside an argument, as on a call or a byte string, stay.
        let inner = self.cx.marks.split_off(before);
        self.cx.marks.extend(
            inner
                .into_iter()
                .filter(|m| m.kind != crate::marks::Kind::Arg || m.call != Some(at)),
        );
        let mut next = 0;
        for a in args {
            let k = match &a.name {
                None => {
                    next += 1;
                    next - 1
                }
                Some(n) => ps.iter().position(|p| p.name == *n).unwrap_or(0),
            };
            let keyword = a.name.is_some();
            if let Some(Arg::Value(_, Atom::Name(_, sp) | Atom::Lit(_, sp), _)) = vals.get(k)
                && (keyword || !ps[k].positional)
            {
                self.cx.marks.push(crate::marks::Pending {
                    span: *sp,
                    kind: crate::marks::Kind::Field(k),
                    call: None,
                    mark: if keyword {
                        yan_surface::Mark::Keyword
                    } else {
                        yan_surface::Mark::Positional
                    },
                });
            }
        }
        let fields: Vec<(String, Atom)> = ps
            .iter()
            .zip(vals)
            .map(|(p, a)| match a {
                Arg::Value(_, a, _) => (p.name.clone(), a),
                Arg::Cap(..) => unreachable!("constructors take no capabilities"),
            })
            .collect();
        if self.g.bits(name).is_some() {
            return self.bits_ctor(name, fields.into_iter().map(|(_, a)| a).collect(), at);
        }
        let path = match sum {
            Some(s) if self.g.shared_variants.contains(name) => vec![s.to_owned(), name.to_owned()],
            _ => vec![name.to_owned()],
        };
        Ok(Rhs::Ctor(y::Ctor::Named {
            path,
            targs: Vec::new(),
            fields,
        }))
    }

    /// A returned closure may capture a view only when everything the view borrows is a
    /// parameter the `from` clause names, else E406; a returned value that holds a view must
    /// borrow from parameters only, not a local (E414, 4.5).
    pub(super) fn view_escape(&mut self, e: &j::Expr) {
        if let j::ExprKind::Lambda(..) = &e.kind {
            self.lambda_escape(e, true);
            return;
        }
        if holds_fn(&self.sig.ret) {
            self.closure_escape(e);
        }
        if !self.returns_view {
            return;
        }
        // What the value lends at the written return type: a tuple, list or `Some` display
        // lends what each element does at its own type (#2454). An owned local returned as a
        // view lends itself.
        let ret = self.sig.ret.clone();
        let mut sources = self.lent_at(e, &ret);
        if let (true, j::ExprKind::Name(x)) = (sources.is_empty(), &e.kind) {
            sources.push(x.clone());
        }
        if let Some(root) = self.root_of(&sources) {
            match super::borrows::temporary_at(&root) {
                Some(t) => self.err("E414", t, yan_diag::message("E414.returns_temporary", &[])),
                None => self.err(
                    "E414",
                    e.span,
                    yan_diag::message("E414.value_borrows_from", &[("root", &root)]),
                ),
            }
        }
    }

    /// E406 at the first name the escaping lambda `e` captures that it may not: a view, a
    /// guard or a `var` binding (4.6). A returned lambda may capture a view whose sources are
    /// all parameters the `from` clause names (`from_ok`, R1416); one passed to a `sink`
    /// parameter may not (#3333).
    pub(super) fn lambda_escape(&mut self, e: &j::Expr, from_ok: bool) {
        let j::ExprKind::Lambda(ps, body) = &e.kind else {
            return;
        };
        let mut hit = None;
        walk(body, &mut |x| {
            if let j::ExprKind::Name(n) = &x.kind
                && hit.is_none()
                && ((self.views.contains(n)
                    || self.borrows.contains_key(n)
                    || self
                        .ty_of_local(x)
                        .is_some_and(|t| self.g.views.holds_ty(&t)))
                    && !(from_ok && self.lent_from(n))
                    || self.mutable.contains(n) && self.locals.contains_key(n)
                    || matches!(self.ty_of_local(x), Some(Ty::Coll("MutexGuard", _))))
                && !ps.contains(n)
            {
                hit = Some((n.clone(), x.span));
            }
        });
        if let Some((n, sp)) = hit {
            self.err("E406", sp, yan_diag::message("E406", &[("n", &n)]));
        }
    }

    /// [`Self::view_escape`] again once the returned value `e` has run, when the first check
    /// found nothing: a call inside it can store a borrower where a later part reads it,
    /// `return pick(put(&hs, adder(s)), hs[0])` (R1415, #3368).
    pub(super) fn escape_after_call(&mut self, e: &j::Expr, checked: bool) {
        if !checked && !matches!(e.kind, j::ExprKind::Lambda(..)) && super::borrows::has_call(e) {
            self.view_escape(e);
        }
    }

    /// A returned closure that a `from` function made keeps the views it captured, so it
    /// borrows that call's `from` arguments (4.6), and an iterator borrows what its `from`
    /// adapters hold (R1335): each must be a parameter the `from` clause names, not a local
    /// (E414).
    fn closure_escape(&mut self, e: &j::Expr) {
        let Some(sources) = self.sources(e) else {
            return;
        };
        // A function that returns a view reports a local source below, with its other values.
        if !self.returns_view
            && let Some(root) = self.root_of(&sources)
        {
            match super::borrows::temporary_at(&root) {
                Some(t) => self.err("E414", t, yan_diag::message("E414.returns_temporary", &[])),
                None => self.err(
                    "E414",
                    e.span,
                    yan_diag::message("E414.value_borrows_from", &[("root", &root)]),
                ),
            }
            return;
        }
        let unnamed = sources
            .iter()
            .find(|s| self.is_param(s) && !self.is_from(s))
            .map(|s| super::borrows::plain(s).to_owned());
        if let Some(n) = unnamed {
            let key = match self.sig.ret {
                Ty::Coll("iter", _) => "E414.iter_unnamed_source",
                _ => "E414.closure_unnamed_source",
            };
            self.err("E414", e.span, yan_diag::message(key, &[("n", &n)]));
        }
    }

    /// `return C(..., become f(x))` (R456): `become` is legal as the last argument of a constructor
    /// in return position, nesting; anywhere else in a constructor it is E143. The call lowers as
    /// an ordinary call that fills the field, so it does not yet run in constant stack.
    pub(super) fn become_in_ctor(&mut self, e: &j::Expr, last: bool) -> j::Expr {
        let j::ExprKind::Call(f, args) = &e.kind else {
            return e.clone();
        };
        let is_ctor = matches!(&f.kind, j::ExprKind::Name(n)
            if self.g.records.contains_key(n) || self.g.variant_of.contains_key(n));
        if !is_ctor {
            return e.clone();
        }
        let n = args.len();
        // The arguments of a constructor holding a `become` are matched by position (E210 exempt).
        let fields: Vec<String> = match &f.kind {
            j::ExprKind::Name(c)
                if args.iter().any(|a| matches!(a.kind, j::ArgKind::Become(_))) =>
            {
                let fs = self.g.records.get(c).or_else(|| {
                    let s = self.g.sums.get(self.g.variant_of.get(c)?)?;
                    s.iter().find(|(v, _)| v == c).map(|(_, fs)| fs)
                });
                fs.map(|fs| fs.iter().map(|f| f.name.clone()).collect())
                    .unwrap_or_default()
            }
            _ => Vec::new(),
        };
        let args = args
            .iter()
            .enumerate()
            .map(|(k, a)| {
                let name = a.name.clone().or_else(|| fields.get(k).cloned());
                let tail = last && k + 1 == n;
                let kind = match &a.kind {
                    j::ArgKind::Become(x) => {
                        self.become_with_ensures(a.span);
                        if !tail {
                            self.err(
                                "E143",
                                a.span,
                                yan_diag::message("E143.become_constructor_last", &[]),
                            );
                        }
                        j::ArgKind::Expr(x.clone())
                    }
                    j::ArgKind::Expr(x) => j::ArgKind::Expr(self.become_in_ctor(x, tail)),
                    k => k.clone(),
                };
                j::Arg {
                    name,
                    kind,
                    span: a.span,
                }
            })
            .collect();
        j::Expr {
            kind: j::ExprKind::Call(f.clone(), args),
            ..e.clone()
        }
    }
}

/// Whether a value of type `t` is or holds a closure: an iterator holds what its adapters take
/// (R1335).
pub(super) fn holds_fn(t: &Ty) -> bool {
    match t {
        Ty::Fn(..) | Ty::Coll("iter", _) => true,
        Ty::Option(x) | Ty::List(x) | Ty::Set(x) => holds_fn(x),
        Ty::Dict(a, b) | Ty::Result(a, b) => holds_fn(a) || holds_fn(b),
        Ty::Tuple(ts) => ts.iter().any(holds_fn),
        _ => false,
    }
}
