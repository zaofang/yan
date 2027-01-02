use super::consume::method_path;
use super::*;
use crate::package::Declared;
use yan_hir::raise::lenient::{FIND_ALL, FIND_ALL_TEXT};

impl Lower<'_, '_, '_> {
    /// `module.v` names variant `v` of a std sum type declared in `module`, as `math.Up`.
    /// Whether `e` writes a std variant with its module: `math.Up()` or `math.Up`.
    pub(super) fn qualified_variant(&self, e: &j::Expr) -> bool {
        let callee = match &e.kind {
            j::ExprKind::Call(f, args) if args.is_empty() => &f.kind,
            k => k,
        };
        matches!(callee, j::ExprKind::Attr(b, m, _)
            if matches!(&b.kind, j::ExprKind::Name(module) if self.module_variant(module, m)))
    }

    /// Whether `module.v` names std variant `v` through the module that declares its sum, with
    /// no local or const hiding the module (R852).
    pub(super) fn module_variant(&self, module: &str, v: &str) -> bool {
        !self.value_bound(module) && self.std_variant(module, v).is_some()
    }

    /// Whether `n` names a local or a module-level const, either of which hides a std module.
    pub(super) fn value_bound(&self, n: &str) -> bool {
        self.locals.contains_key(n) || self.g.consts.contains_key(n)
    }

    /// E230 for each written name in `names` that is a capability or handler the function uses:
    /// the binding would hide it, from the code written after and from the clock `select` and
    /// `with timeout` read (no shadowing, R519; #4026). A loop target may rebind a local (R962),
    /// not a capability.
    pub(super) fn no_capability_names<'n>(
        &mut self,
        names: impl IntoIterator<Item = &'n str>,
        at: Span,
    ) {
        for n in names {
            if self.sig.caps.iter().any(|c| c == n) || self.handlers.iter().any(|c| c == n) {
                self.err(
                    "E230",
                    at,
                    yan_diag::message("E230.capability", &[("target", n)]),
                );
            }
        }
    }

    /// The capturing groups of the pattern when `x` is the std module's `regex.compile` (or
    /// `re.compile`) of a string literal, with no local or const hiding the module.
    fn literal_groups(&self, x: &j::Expr) -> Option<usize> {
        let j::ExprKind::Call(f, args) = &x.kind else {
            return None;
        };
        let j::ExprKind::Attr(m, c, _) = &f.kind else {
            return None;
        };
        let ([a], true) = (args.as_slice(), c == "compile") else {
            return None;
        };
        let j::ExprKind::Name(n) = &m.kind else {
            return None;
        };
        if !matches!(n.as_str(), "regex" | "re") || self.value_bound(n) || a.name.is_some() {
            return None;
        }
        match &a.kind {
            j::ArgKind::Expr(j::Expr {
                kind: j::ExprKind::Lit(j::Lit::Str { prefix, value }),
                ..
            }) if matches!(prefix.as_str(), "" | "r") => yan_std::regex::build(value)
                .ok()
                .map(|r| yan_std::regex::groups(&r)),
            _ => None,
        }
    }

    /// Construct variant `n` of sum `s`, written bare or as `S.n` (R799).
    pub(super) fn variant_call(
        &mut self,
        n: &str,
        s: &str,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        if self.g.type_params.contains_key(s) {
            let (r, t) = self.generic_ctor(n, s, args, at, want)?;
            return Ok((r, t, None));
        }
        let fs = &self.g.sums[s]
            .iter()
            .find(|(v, _)| v == n)
            .expect("declared")
            .1;
        let ps = field_params(fs, 0, at);
        if ps.is_empty() && args.is_empty() && self.g.variant_path(n, s).len() == 1 {
            return Ok((
                Rhs::Atom(Atom::Name(n.to_owned(), at)),
                Ty::Data(s.to_owned()),
                None,
            ));
        }
        let r = self.ctor(Some(s), n, &ps, args, at)?;
        Ok((r, Ty::Data(s.to_owned()), None))
    }

    /// The std sum whose variant `module.v` names ([`Globals::std_variant_sum`]).
    pub(super) fn std_variant(&self, module: &str, v: &str) -> Option<String> {
        self.g.std_variant_sum(module, v).map(str::to_owned)
    }

    /// The arguments of a std call matched to `names`: positional, then by keyword, then the
    /// declared defaults. `None` after reporting a mismatch.
    pub(super) fn bind_std<'e>(
        &mut self,
        args: &'e [j::Arg],
        names: &[(&str, Option<&'e j::Expr>)],
        positional: usize,
        what: &str,
        at: Span,
    ) -> R<Option<Vec<&'e j::Expr>>> {
        let mut out: Vec<Option<&j::Expr>> = vec![None; names.len()];
        let mut next = 0;
        for a in args {
            let j::ArgKind::Expr(e) = &a.kind else {
                return unsupported(yan_diag::message(
                    "E017.reference_arguments",
                    &[("what", what)],
                ));
            };
            let i = match &a.name {
                None => next,
                Some(n) => match names.iter().position(|(p, _)| p == n) {
                    Some(i) if i < positional => {
                        self.err(
                            "E202",
                            a.span,
                            yan_diag::message("E202.takes_position", &[("what", what), ("n", n)]),
                        );
                        return Ok(None);
                    }
                    Some(i) => i,
                    None => {
                        self.err(
                            "E202",
                            a.span,
                            yan_diag::message("E202.parameter_2", &[("what", what), ("n", n)]),
                        );
                        return Ok(None);
                    }
                },
            };
            if i >= names.len() || out[i].is_some() {
                self.err(
                    "E202",
                    a.span,
                    yan_diag::message("E202.too_many_arguments", &[("what", what)]),
                );
                return Ok(None);
            }
            if self.qualified_variant(e) {
                self.cx.marks.push(crate::marks::Pending {
                    span: e.span,
                    kind: crate::marks::Kind::Arg,
                    call: Some(at),
                    mark: yan_surface::Mark::Qualified,
                });
            }
            if a.name.is_some() || i >= positional {
                self.cx.marks.push(crate::marks::Pending {
                    span: e.span,
                    kind: crate::marks::Kind::Arg,
                    call: Some(at),
                    mark: if a.name.is_some() {
                        yan_surface::Mark::Keyword
                    } else {
                        yan_surface::Mark::Positional
                    },
                });
            }
            out[i] = Some(e);
            next = i + 1;
        }
        let mut xs = Vec::new();
        for (x, (n, default)) in out.into_iter().zip(names) {
            match x.or(*default) {
                Some(e) => xs.push(e),
                None => {
                    self.err(
                        "E202",
                        at,
                        yan_diag::message("E202.argument", &[("what", what), ("n", n)]),
                    );
                    return Ok(None);
                }
            }
        }
        Ok(Some(xs))
    }

    /// A call of a non-generic std function; `lead` are the arguments before the written ones.
    pub(super) fn std_call(
        &mut self,
        path: &str,
        p: crate::stdlib::Plain,
        mut lead: Vec<Arg>,
        args: &[j::Arg],
        what: &str,
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let Some(xs) = self.bind_std(args, &p.names, p.positional, what, at)? else {
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        for ((x, (_, default)), (take, pt)) in xs.into_iter().zip(&p.names).zip(&p.params) {
            let (a, t) = if default.is_some_and(|d| std::ptr::eq(d, x)) {
                self.std_written(x, pt)?
            } else {
                self.atom(x, Some(pt))?
            };
            self.expect(&t, pt, x.span);
            lead.push(Arg::Value(
                if *take { Conv::Sink } else { Conv::Let },
                a,
                x.span,
            ));
        }
        Ok((Rhs::Call(call(path, vec![], lead, at)), p.ret, p.fail))
    }

    /// The receiver is a local whose type has a trait method `m`.
    fn has_trait_method(&self, b: &j::Expr, m: &str) -> bool {
        self.ty_of_local(b)
            .is_some_and(|t| !self.methods_of(&t, m).is_empty())
    }

    /// The receiver is a local of a type parameter bounded by a std trait that declares `m` but
    /// gives it no signature here (`Drop`'s `drop`): the call is E017 (#2668), not a call of a
    /// function of this module named `m`.
    fn std_bound_method(&self, b: &j::Expr, m: &str) -> bool {
        self.ty_of_local(b)
            .is_some_and(|t| self.g.std_bound(&t, m, &self.sig.tparams).is_some())
    }

    /// The function `m` that the std source of the type `t`, one written in Yan, declares for it.
    fn std_method(&self, t: &Ty, m: &str) -> Option<String> {
        let (Ty::Data(n) | Ty::Inst(n, _)) = t else {
            return None;
        };
        crate::stdsrc::method(&self.cx.links.homes, n, m)
    }

    /// The place `p` of type `t` as an atom: its root, or a temporary of its projection.
    fn place_atom(&mut self, p: Place, t: &Ty, at: Span) -> Atom {
        if p.projs.is_empty() {
            Atom::Name(p.root, p.root_span)
        } else {
            self.tmp(t, Rhs::Proj(p), at)
        }
    }

    /// `f` as the name of the std function written in Yan it names, `mem.allocate`, which the
    /// module holds a copy of (`stdsrc`).
    pub(super) fn std_copy(&self, f: &j::Expr) -> Option<j::Expr> {
        let j::ExprKind::Attr(b, m, _) = &f.kind else {
            return None;
        };
        let j::ExprKind::Name(module) = &b.kind else {
            return None;
        };
        let name = format!("{module}.{m}");
        let copied = self.cx.links.homes.get(&name)?.home.package == "std";
        (copied && !self.value_bound(module)).then_some(j::Expr {
            kind: j::ExprKind::Name(name),
            span: f.span,
            paren: false,
        })
    }

    /// The copied function `b.m(..)` calls: one of the std module that declares `b`'s type, which
    /// is searched before this module (17.2, R1028).
    fn std_copy_method(&mut self, b: &j::Expr, m: &str) -> Option<String> {
        let homes = &self.cx.links.homes;
        let of: Vec<&str> = crate::stdsrc::modules()
            .filter(|module| {
                let f = homes.get(&format!("{module}.{m}"));
                f.is_some_and(|d| d.home.package == "std")
            })
            .collect();
        if of.is_empty() {
            return None;
        }
        let Ty::Inst(n, _) = self.ty_of_local(b).or_else(|| self.probe(b))? else {
            return None;
        };
        let home = &self.cx.links.homes.get(&n)?.home;
        (home.package == "std" && of.contains(&home.module.as_str()))
            .then(|| format!("{}.{m}", home.module))
    }

    /// `copy v` of a `StrView` is the `str` of its chars (4.2), and a `str` method reads that
    /// copy, whatever expression the view `a` came from.
    #[allow(clippy::too_many_arguments)]
    fn view_text_method(
        &mut self,
        a: Atom,
        t: Ty,
        span: Span,
        m: &str,
        name_at: Span,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let (a, t) = self.str_of_view(&Ty::Str, a, t, span);
        if m == "copy" && args.is_empty() {
            return Ok((Rhs::Atom(a), t, None));
        }
        let n = self.fresh("t");
        self.bind(&n, false, &t, Rhs::Atom(a), span, span);
        let recv = j::Expr {
            kind: j::ExprKind::Name(n),
            span,
            paren: false,
        };
        self.method(&recv, m, name_at, args, at)
    }
    pub(super) fn method(
        &mut self,
        b: &j::Expr,
        m: &str,
        name_at: Span,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        if let Some(r) = self.lazy_force(b, m, args, at)? {
            return Ok(r);
        }
        if let Some(r) = self.vector_method(b, m, args, at)? {
            return Ok(r);
        }
        if let Some(Ty::MutView(_)) = self.ty_of_local(b)
            && crate::stdlib::decl(&format!("std.mut_slices.{m}")).is_none()
            && (m == "copy" || crate::stdlib::decl(&format!("std.slices.{m}")).is_some())
        {
            // A `MutView` reads as the `View` of its run (`std.slices`).
            let (a, t) = self.atom(b, None)?;
            let (a, t) = self.mut_as_view(&Ty::Err, a, t, b.span);
            let n = self.fresh("t");
            self.bind(&n, false, &t, Rhs::Atom(a), b.span, b.span);
            let recv = j::Expr {
                kind: j::ExprKind::Name(n),
                span: b.span,
                paren: false,
            };
            return self.method(&recv, m, name_at, args, at);
        }
        if let Some(Ty::StrView) = self.ty_of_local(b)
            && crate::stdlib::decl(&format!("std.str_slices.{m}")).is_none()
            && (m == "copy" || crate::stdlib::decl(&format!("std.text.{m}")).is_some())
        {
            let (a, t) = self.atom(b, None)?;
            return self.view_text_method(a, t, b.span, m, name_at, args, at);
        }
        if m == "copy" && args.is_empty() {
            let (p, t) = self.place(b)?;
            if let Ty::View(e) = &t {
                let (r, t) = self.copy_view(p, e, at);
                return Ok((r, t, None));
            }
            if t == Ty::StrView {
                let a = self.place_atom(p, &t, b.span);
                return self.view_text_method(a, t, b.span, m, name_at, args, at);
            }
            return Ok((Rhs::Copy(p), t, None));
        }
        if m == "get"
            && args.is_empty()
            && let Some(Ty::Coll("MutexGuard", ts)) = self.ty_of_local(b)
            && !ts[0].is_copy()
        {
            self.err("E425", at, yan_diag::message("E425", &[]));
        }
        // A prelude function that shares its name with an iter method (`zip`, `max`): the
        // receiver's type picks. Both take the receiver by `let`, so a temporary is enough.
        if self.g.fns.contains_key(m)
            && crate::stdlib::decl(&format!("std.prelude.{m}")).is_some()
            && crate::stdlib::decl(&format!("std.iter.ops.{m}")).is_some()
            && !self.has_trait_method(b, m)
        {
            let (a, t) = self.atom(b, None)?;
            let Atom::Name(n, _) = a else {
                return unsupported(yan_diag::message("E017.literal_3", &[("m", m)]));
            };
            let recv = j::Expr {
                kind: j::ExprKind::Name(n),
                span: b.span,
                paren: false,
            };
            let path = match t {
                Ty::Coll("iter", _) => format!("std.iter.ops.{m}"),
                _ => m.to_owned(),
            };
            return self.user_call(&path, Some(&recv), args, at);
        }
        if let Some(r) = self.handler_call(b, m, args, at)? {
            return Ok(r);
        }
        if let Some(path) = self.std_copy_method(b, m) {
            return self.user_call(&path, Some(b), args, at);
        }
        // A call or slice receiver has no type until lowered; bind it so a function of this
        // module or the prelude (`set`) does not hide the receiver's own method. A slice is a
        // new value or a view, never a place a method writes back to: a method that writes to
        // its receiver is E403 on it, and any other is looked up again as a local's.
        if self.g.fns.contains_key(m)
            && matches!(b.kind, j::ExprKind::Slice(..))
            && let (Atom::Name(n, _), t) = self.atom(b, None)?
        {
            let writes = t
                .module()
                .and_then(|module| crate::stdlib::decl(&format!("std.{module}.{m}")))
                .and_then(|d| d.method(&t, &self.g.std_shadow))
                .is_some_and(|d| d.inout);
            if writes {
                self.err("E403", b.span, temporary_receiver(&format!("`{m}`")));
                return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
            }
            let recv = j::Expr {
                kind: j::ExprKind::Name(n),
                span: b.span,
                paren: false,
            };
            return self.method(&recv, m, name_at, args, at);
        }
        let bound;
        let b = if self.g.fns.contains_key(m)
            && matches!(b.kind, j::ExprKind::Call(..))
            && let (Atom::Name(n, _), _) = self.atom(b, None)?
        {
            bound = j::Expr {
                kind: j::ExprKind::Name(n),
                span: b.span,
                paren: false,
            };
            &bound
        } else {
            b
        };
        // Any other receiver with no type of its own yet (a literal, a conditional, a field of a
        // call) is typed by a lowering that is undone, since a function of this module takes it as
        // written: `[1].mean()` may be a `List[float]` there.
        let recv_ty = self.ty_of_local(b);
        let recv_ty = match self.g.fns.contains_key(m) {
            true => recv_ty.or_else(|| self.probe(b)),
            false => recv_ty,
        };
        let recv_decl = (recv_ty.as_ref().and_then(Ty::module))
            .filter(|module| crate::stdlib::decl(&format!("std.{module}.{m}")).is_some());
        // A method of the receiver's type, from an impl or from a bound of a type parameter, is
        // found at the type's step, before a function of this module or the prelude (17.2,
        // R1028, #2679); one a std bound cannot type is E017 below, not this module's function.
        let own_method = recv_ty.as_ref().is_some_and(|t| {
            !self.methods_of(t, m).is_empty() || self.g.std_bound(t, m, &self.sig.tparams).is_some()
        });
        if let Some(f) = recv_ty.as_ref().and_then(|t| self.std_method(t, m)) {
            return self.user_call(&f, Some(b), args, at);
        }
        // The module that declares the receiver's type is searched before this module (17.2, R1028).
        if self.g.fns.contains_key(m) && recv_decl.is_none() && !own_method {
            return self.user_call(m, Some(b), args, at);
        }
        if own_method && self.g.fns.contains_key(m) && !self.g.std_fns.contains(m) {
            let t = recv_ty.map(|t| self.ty_text(&t).to_string());
            let msg = yan_diag::message("W819.method", &[("m", m), ("t", &t.unwrap_or_default())]);
            self.cx.warn("W819", at, &self.item.clone(), msg);
        }
        if let Some(module) = recv_decl
            && self.g.fns.contains_key(m)
            && !self.g.std_fns.contains(m)
        {
            self.cx.warn(
                "W819",
                at,
                &self.item.clone(),
                yan_diag::message("W819", &[("module", module), ("m", m)]),
            );
        }
        let (p, t) = self.place(b)?;
        // The receiver is the element that its index named before an argument changes it.
        let mut written = self.may_write(args.iter().map(|a| match &a.kind {
            j::ArgKind::Expr(x) | j::ArgKind::Ref(x) | j::ArgKind::Become(x) => x,
        }));
        written.extend(super::written::args_written(args));
        let p = self.pin_indexes(p, &written, b.span);
        if let Some(f) = self.std_method(&t, m) {
            let a = self.place_atom(p, &t, b.span);
            let Atom::Name(n, _) = a else {
                unreachable!("a record is no literal");
            };
            let recv = j::Expr {
                kind: j::ExprKind::Name(n),
                span: b.span,
                paren: false,
            };
            return self.user_call(&f, Some(&recv), args, at);
        }
        let of = self.methods_of(&t, m);
        if let [(a, _), (b, _), ..] = of.as_slice() {
            let ty = self.ty_text(&t).to_string();
            let msg = yan_diag::message("E250.method", &[("t", &ty), ("m", m), ("a", a), ("b", b)]);
            self.err("E250", name_at, msg);
            return Ok((Rhs::Proj(p), Ty::Err, None));
        }
        if let Some((tr, sig)) = of.into_iter().next() {
            if let Some(name) = self.g.deprecated_method(&t, m) {
                let item = self.item.clone();
                let msg = yan_diag::message("W815", &[("name", &name)]);
                self.cx.warn("W815", at, &item, msg);
            }
            for (a, b) in self.g.generic_unmet(&t, m, &self.sig.tparams) {
                let msg = yan_diag::message(
                    "method.does_implement",
                    &[
                        ("a", &self.ty_text(&a).to_string()),
                        ("b", &b.text(self.cx.yn)),
                    ],
                );
                self.err("E221", at, msg);
            }
            let path = method_path(&t, &tr, m);
            // `place` already lowered a non-place receiver into a temporary; pass that, not `b`.
            let bound;
            let recv = if !matches!(
                b.kind,
                j::ExprKind::Name(_) | j::ExprKind::Attr(..) | j::ExprKind::Index(..)
            ) && p.projs.is_empty()
            {
                bound = j::Expr {
                    kind: j::ExprKind::Name(p.root.clone()),
                    span: b.span,
                    paren: false,
                };
                &bound
            } else {
                b
            };
            // Written `x.m(..)`, which raise prints as written rather than as `T.m(x, ..)` (R420).
            self.mark_call(at, yan_surface::Mark::Method);
            return self.call_sig(&path, &sig, Some(recv), args, at);
        }
        let e = || Ty::Err;
        if t == Ty::Err {
            return Ok((Rhs::Proj(p), e(), None));
        }
        // The operations that report exhaustion are Yan functions of `core.mem` (R1286).
        if matches!(&t, Ty::List(_)) && matches!(m, "try_append" | "try_insert" | "try_reserve") {
            // The function's one name: a local `mem` does not hide it.
            let f = j::Expr {
                kind: j::ExprKind::Name(format!("mem.{m}")),
                span: at,
                paren: false,
            };
            let recv = j::Arg {
                name: None,
                kind: j::ArgKind::Ref(b.clone()),
                span: b.span,
            };
            let args: Vec<_> = std::iter::once(recv).chain(args.iter().cloned()).collect();
            return self.call_expr(&f, &args, at, None);
        }
        let canon = match (&t, m) {
            (Ty::Char, "isdigit") => "is_digit",
            (Ty::Char, "isalpha") => "is_alpha",
            (Ty::Char, "isalnum") => "is_alnum",
            (Ty::Char, "isupper") => "is_upper",
            (Ty::Char, "islower") => "is_lower",
            (Ty::Char, "isspace") => "is_space",
            (Ty::Str, "is_digit") => "isdigit",
            (Ty::Str, "is_alpha") => "isalpha",
            (Ty::Str, "is_alnum") => "isalnum",
            (Ty::Str, "is_upper") => "isupper",
            (Ty::Str, "is_lower") => "islower",
            (Ty::Str, "is_space") => "isspace",
            (t, m) if self.g.is_std(t, "Regex") && m == FIND_ALL[0] => "find_all",
            (t, FIND_ALL_TEXT) if self.g.is_std(t, "Regex") => "find_all_text",
            (Ty::List(_), "pop") if args.len() == 1 => "remove_at",
            (Ty::Dict(..), "pop") if args.len() == 1 => "remove",
            _ => m,
        };
        if canon != m && !self.cx.strict {
            let item = self.item.clone();
            self.cx.note(
                "N34",
                at,
                &item,
                yan_diag::message(
                    "N34",
                    &[
                        ("m", m),
                        ("t", &self.ty_text(&t).to_string()),
                        ("canon", canon),
                    ],
                ),
            );
        }
        if matches!(canon, "find_all" | "find_all_text") && canon != m && !self.cx.strict {
            // Raise prints the Python name back (R853).
            self.mark_call(at, yan_surface::Mark::Lenient("N34".into()));
        }
        let m = if self.cx.strict { m } else { canon };
        // `find_all_text`'s `pre`, refuted at check time for a literal pattern (RFC 0196 D1).
        if self.g.is_std(&t, "Regex")
            && m == "find_all_text"
            && let Some(n) = self.literal_groups(b)
            && n > 1
        {
            let msg = yan_diag::message("E501.find_all_text_groups", &[("n", &n.to_string())]);
            self.err("E501", at, msg);
        }
        let m = if t == Ty::Str && m == "len" {
            if self.cx.strict {
                let s = self.cx.text(crate::accuracy::extent(b, self.cx));
                self.err(
                    "E504",
                    at,
                    yan_diag::message("E504.len_str_use", &[("s", s)]),
                );
                return Ok((Rhs::Proj(p), e(), None));
            }
            self.lenient("N53", at, &yan_diag::message("N53", &[]));
            self.mark_call(at, yan_surface::Mark::Lenient("N53".into()));
            "char_count"
        } else {
            m
        };
        let zero = [j::Arg {
            name: None,
            kind: j::ArgKind::Expr(j::Expr {
                kind: j::ExprKind::Lit(j::Lit::Int("0".into())),
                span: at,
                paren: false,
            }),
            span: at,
        }];
        let args = match &t {
            t if self.g.is_std(t, "Match")
                && m == "group"
                && args.is_empty()
                && !self.cx.strict =>
            {
                let item = self.item.clone();
                self.cx.note(
                    "N34",
                    at,
                    &item,
                    yan_diag::message("N34.group_normalized_group", &[]),
                );
                &zero[..]
            }
            _ => args,
        };
        // N53: `x.to_str()` on anything but a `char`, and `x.to_string()` and `x.__str__()`, are
        // `str(x)`.
        if !self.cx.strict
            && args.is_empty()
            && (matches!(m, "to_string" | "__str__") || m == "to_str" && t != Ty::Char)
            && !self.has_trait_method(b, m)
            && !self.std_bound_method(b, m)
        {
            let x = if p.projs.is_empty() {
                Atom::Name(p.root, p.root_span)
            } else {
                self.tmp(&t, Rhs::Proj(p), b.span)
            };
            let msg = yan_diag::message("N53.str_method", &[("m", m)]);
            self.lenient("N53", at, &msg);
            self.mark_call(at, yan_surface::Mark::Lenient("N53".into()));
            self.mark_call(at, yan_surface::Mark::Alias(m.to_owned()));
            return Ok((Rhs::Atom(self.show(x, &t, at)), Ty::Str, None));
        }
        // `std.text` declares these on `str` only; a `char` goes through its text.
        if t == Ty::Char
            && matches!(m, "upper" | "lower" | "parse_int" | "parse_float")
            && args.is_empty()
        {
            let c = if p.projs.is_empty() {
                Atom::Name(p.root, p.root_span)
            } else {
                self.tmp(&t, Rhs::Proj(p), b.span)
            };
            let text = call("std.fmt.show", vec![t.targ()], vec![let_arg(c)], b.span);
            let s = self.tmp(&Ty::Str, Rhs::Call(text), b.span);
            let c = call(&format!("std.text.{m}"), vec![], vec![let_arg(s)], at);
            let ret = match m {
                "parse_int" => Ty::Option(Box::new(Ty::Int)),
                "parse_float" => Ty::Option(Box::new(Ty::Float)),
                _ => Ty::Str,
            };
            return Ok((Rhs::Call(c), ret, None));
        }
        // `t.len()` of a tuple of one type is its arity, as `len(t)` is (R1437).
        if let Ty::Tuple(ts) = &t
            && m == "len"
            && args.is_empty()
            && tuple_seq::one_type(&t).is_some()
        {
            // A projected receiver (`xs[i].len()`) is still read, so its bounds check runs.
            if !p.projs.is_empty() {
                self.tmp(&t, Rhs::Proj(p.clone()), b.span);
            }
            let n = Literal::Int(ts.len().to_string());
            return Ok((Rhs::Atom(Atom::Lit(n, at)), Ty::Int, None));
        }
        let std_class = match &t {
            Ty::Data(n) if self.g.std_records.contains(n) => crate::stdlib::class_module(n),
            Ty::Data(n) if self.g.std_sums.contains(n) => crate::stdlib::sum_module(n),
            _ => None,
        };
        let list_ptr = matches!((&t, m), (Ty::List(_), "as_ptr"));
        // An operation on the atomic word a `Ptr[Atomic[T]]` names.
        let word = match &t {
            Ty::Foreign("Ptr", ts)
                if matches!(ts[0], Ty::Coll("Atomic", _))
                    && yan_std::registry::takes_atomic_word(&format!("std.sync.atomic.{m}")) =>
            {
                Some(ts[0].clone())
            }
            _ => None,
        };
        let special = match (list_ptr, &word) {
            (true, _) => Some("ptr"),
            (_, Some(_)) => Some("sync.atomic"),
            _ => None,
        };
        let Some(module) = special.or(t.module()).or(std_class) else {
            let ty = self.ty_text(&t).to_string();
            if let Some(tr) = self.g.std_bound(&t, m, &self.sig.tparams) {
                let msg = yan_diag::message(
                    "E017.std_trait_function_bound",
                    &[("m", m), ("tr", &tr), ("t", &ty)],
                );
                self.err("E017", at, msg);
            } else {
                let msg = yan_diag::message("E200.function_takes_first", &[("m", m), ("t", &ty)]);
                self.err("E200", at, msg);
                self.cx.miss_may_be_unread();
            }
            return Ok((Rhs::Proj(p), e(), None));
        };
        if m == "strftime"
            && let Ty::Coll(n, _) = &t
        {
            self.pattern_check(n, args.first());
        }
        let path = format!("std.{module}.{m}");
        if (word.is_some() || yan_std::registry::dereferences_ptr(&path)) && !self.in_unsafe {
            self.err(
                "E903",
                at,
                yan_diag::message("E903.dereferences_ptr_call", &[("m", m)]),
            );
        }
        if yan_std::registry::reads_uninit(&path) && !self.in_unsafe {
            self.err("E903", at, yan_diag::message("E903.uninit", &[("m", m)]));
        }
        let Some(d) = crate::stdlib::decl(&path) else {
            if t == Ty::StrView
                && (m == "copy" || crate::stdlib::decl(&format!("std.text.{m}")).is_some())
            {
                let a = self.place_atom(p, &t, b.span);
                return self.view_text_method(a, t, b.span, m, name_at, args, at);
            }
            let names = crate::stdlib::members(module);
            if matches!(t, Ty::Coll("iter", _)) && m == "len" {
                self.err(
                    "E203",
                    name_at,
                    yan_diag::message("E203.iter_len_single", &[]),
                );
                return Ok((Rhs::Proj(p), e(), None));
            }
            // `s.chars().sort()`: a list method on an `iter`, as Python's `list(s)` would allow
            // (#3201). Only a `std.list` operation that takes the list as its receiver is one;
            // `new` takes none (#3408).
            if matches!(t, Ty::Coll("iter", _))
                && crate::stdlib::decl(&format!("std.list.{m}")).is_some_and(|d| {
                    matches!(d.def.params.first(), Some(j::Param::Value { name, .. }) if name == "self")
                })
            {
                self.err(
                    "E203",
                    name_at,
                    yan_diag::message("E203.iter_list_method", &[("m", m)]),
                );
                return Ok((Rhs::Proj(p), e(), None));
            }
            self.err_near(
                "E203",
                name_at,
                yan_diag::message(
                    "E203.method",
                    &[("t", &self.ty_text(&t).to_string()), ("m", m)],
                ),
                m,
                names,
            );
            self.cx.miss_may_be_unread();
            return Ok((Rhs::Proj(p), e(), None));
        };
        if m == "len"
            || matches!(
                path.as_str(),
                "std.dict.index"
                    | "std.collections.sorted_dict.index"
                    | "std.list.concat"
                    // Its Core is a slice's, `xs[a:b:c]` or `v[a:b]` (#2835).
                    | "std.list.slice_clamped"
                    | "std.slices.slice_clamped"
                    | "std.mut_slices.slice_clamped"
                    // Its Core is a store's, `m[k] = v` (RFC 0200 D2).
                    | "std.dict.insert"
                    | "std.collections.sorted_dict.insert"
            )
        {
            self.mark_call(at, yan_surface::Mark::Method);
        }
        let mut slash = None;
        let mut names = Vec::new();
        for p in &d.def.params {
            match p {
                j::Param::Value { name, default, .. } => {
                    names.push((name.as_str(), default.as_ref()))
                }
                j::Param::Slash => slash = Some(names.len()),
                _ => {}
            }
        }
        // A std function with no parameter takes no receiver (`xs.new()`), so it is no method.
        if names.is_empty() {
            self.err(
                "E203",
                name_at,
                yan_diag::message(
                    "E203.method",
                    &[("t", &self.ty_text(&t).to_string()), ("m", m)],
                ),
            );
            return Ok((Rhs::Proj(p), e(), None));
        }
        names.remove(0);
        if !d.intrinsic || d.typed_at_call() {
            // A receiver that is not a place was lowered into `p.root` above; naming it keeps
            // `user_call` from lowering it a second time.
            if p.projs.is_empty()
                && !matches!(
                    b.kind,
                    j::ExprKind::Name(_) | j::ExprKind::Attr(..) | j::ExprKind::Index(..)
                )
            {
                let recv = j::Expr {
                    kind: j::ExprKind::Name(p.root),
                    span: b.span,
                    paren: false,
                };
                return self.user_call(&path, Some(&recv), args, at);
            }
            return self.user_call(&path, Some(b), args, at);
        }
        // A fallible method (`b.decode_utf8()`) is typed as its plain signature, which carries
        // the failure type.
        if d.def.ret.as_ref().is_some_and(|r| !r.fail.is_empty())
            && let Some(mut plain) = d.plain(&self.g.std_shadow)
        {
            let (_, self_ty) = plain.params.remove(0);
            plain.names.remove(0);
            self.expect(&t, &self_ty, b.span);
            // A `var self` (`l.accept()?`) is passed `inout`, as the infallible branch below
            // passes it (4.1, R1478).
            let var_self = matches!(
                d.def.params.first(),
                Some(j::Param::Value {
                    conv: Some(j::Conv::Var),
                    ..
                })
            );
            let recv = if var_self {
                if self.view_write(b) {
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                }
                if root(b).is_none() {
                    self.err("E403", b.span, temporary_receiver(&format!("`{m}`")));
                }
                if !p.projs.is_empty() {
                    return unsupported(yan_diag::message(
                        "E017.fallible_field_element",
                        &[("m", m)],
                    ));
                }
                Arg::Value(Conv::Inout, Atom::Name(p.root, p.root_span), b.span)
            } else if p.projs.is_empty() {
                let_arg(Atom::Name(p.root, p.root_span))
            } else {
                let_arg(self.tmp(&t, Rhs::Proj(p), b.span))
            };
            return self.std_call(&path, plain, vec![recv], args, m, at);
        }
        let Some(crate::stdlib::Method {
            inout,
            take,
            params,
            ret,
            targs,
            fail,
        }) = d.method(word.as_ref().unwrap_or(&t), &self.g.std_shadow)
        else {
            return unsupported(yan_diag::message(
                "E017.message_7",
                &[
                    ("path", &path.to_string()),
                    ("t", &self.ty_text(&t).to_string()),
                ],
            ));
        };
        let targs: Vec<_> = targs.iter().map(Ty::targ).collect();
        let mut lent = false;
        let recv = if inout {
            if self.view_write(b) {
                return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
            }
            if root(b).is_none() {
                self.err("E403", b.span, temporary_receiver(&format!("`{m}`")));
            }
            if p.projs.is_empty() {
                Arg::Value(Conv::Inout, Atom::Name(p.root, p.root_span), b.span)
            } else {
                // The method runs on a temporary its statement stores back (`copyback`).
                lent = true;
                let w = self.lend_place(p, &t, b.span);
                Arg::Value(Conv::Inout, w, b.span)
            }
        } else if take {
            if !p.projs.is_empty() {
                return unsupported(yan_diag::message(
                    "E017.consuming_place_inside",
                    &[("m", m)],
                ));
            }
            Arg::Value(Conv::Sink, Atom::Name(p.root, p.root_span), b.span)
        } else {
            let a = if p.projs.is_empty() {
                Atom::Name(p.root, p.root_span)
            } else {
                self.tmp(&t, Rhs::Proj(p), b.span)
            };
            let_arg(a)
        };
        // Arguments bind by position or by the declared name, as a non-intrinsic std method's
        // do; a parameter with a default may be left out (`s.split()`, `sc.drain()`).
        let positional = slash.map_or(0, |s| s.saturating_sub(1));
        let Some(xs) = self.bind_std(args, &names, positional, m, at)? else {
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), e(), None));
        };
        let mut out = vec![recv];
        for ((x, (_, default)), (take, pt)) in xs.into_iter().zip(&names).zip(&params) {
            if default.is_some_and(|d| std::ptr::eq(d, x)) {
                let (a, _) = self.std_written(x, pt)?;
                out.push(let_arg(a));
                continue;
            }
            let (a, xt) = self.atom(x, Some(pt))?;
            let (a, xt) = self.str_of_view(pt, a, xt, x.span);
            self.expect(&xt, pt, x.span);
            let conv = if *take { Conv::Sink } else { Conv::Let };
            if *take {
                self.implicit_copy(&a, &xt, x.span);
            }
            out.push(Arg::Value(conv, a, x.span));
        }
        let rhs = Rhs::Call(call(&path, targs, out, at));
        if lent && fail.is_some() {
            return unsupported(yan_diag::message(
                "E017.fallible_field_element",
                &[("m", m)],
            ));
        }
        Ok((rhs, ret, fail))
    }

    /// A contract expression that is one operation on names and literals, as Yan Core requires.
    pub(super) fn pure(&mut self, e: &j::Expr) -> R<Option<y::Expr>> {
        if let Some((a, _)) = self.pure_atom(e) {
            return Ok(Some(y::Expr::Atom(a)));
        }
        let (op, a, b) = match &e.kind {
            j::ExprKind::Compare(op, a, b) | j::ExprKind::Binary(op, a, b) => (*op, a, b),
            _ => return Ok(None),
        };
        let (Some((x, tx)), Some((y_, ty))) = (self.pure_atom(a), self.pure_atom(b)) else {
            return Ok(None);
        };
        // An integer literal takes the other operand's integer type, as a comparison's does.
        let tx = self.pure_lit(&x, tx, &ty);
        let ty = self.pure_lit(&y_, ty, &tx);
        if tx != ty {
            return Ok(None);
        }
        let path = match (cmp_name(op), &tx) {
            (Some(c), t) if t.scalar().is_some() => format!("{c}_{}", t.scalar().expect("scalar")),
            (None, Ty::Int) => match int_op(op) {
                Some((p, _)) => p.to_owned(),
                None => return Ok(None),
            },
            (None, Ty::Float) => match float_op(op) {
                Some(p) => p.to_owned(),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(y::Expr::Call(call(
            &path,
            vec![],
            vec![let_arg(x), let_arg(y_)],
            e.span,
        ))))
    }

    /// A `cost` bound (R610) as one Yan Core expression: itself when it is one operation, else a
    /// call of a generated `__cost_<f>_<which>` over `f`'s value parameters that returns it.
    pub(super) fn cost_bound(&mut self, f: &j::FuncDef, which: &str, e: &j::Expr) -> R<y::Expr> {
        let name = format!("__cost_{}_{which}", f.name);
        self.operation(f, e, name, "i64", false)
    }

    /// A `pre` or `post` as one Yan Core `requires` or `ensures`, so a violation panics with kind
    /// `contract` naming its clause on every backend (8.5, R882): itself when it is one
    /// operation, else a call of a generated helper that returns it, over the value parameters
    /// it reads and, for a `post`, `out` and each `old_p` it reads (`word` is `pre` or `post`).
    pub(super) fn clause(
        &mut self,
        f: &j::FuncDef,
        word: &str,
        k: usize,
        e: &j::Expr,
    ) -> R<y::Expr> {
        let mut read = Vec::new();
        super::walk(e, &mut |x| {
            if let j::ExprKind::Name(n) = &x.kind {
                read.push(n.clone());
            }
        });
        // The clause reads these, though the body may not.
        for n in &read {
            self.last_use.mark_read(n);
        }
        let mut e = e.clone();
        // The helper is a function of its own, so the instance's stage-0 values go in as
        // literals (10.1).
        let stage: HashMap<String, j::Expr> = self
            .stage
            .iter()
            .map(|(n, v)| (n.clone(), stage_lit(*v, e.span)))
            .collect();
        super::subscript::subst(&mut e, &stage);
        let mut extra: Vec<(String, j::Type, Ty)> = Vec::new();
        if word == "post" {
            for p in super::olds(std::slice::from_ref(&e)) {
                let ty = f.params.iter().find_map(|q| match q {
                    j::Param::Value { name, ty, .. } if *name == p => Some(ty.clone()),
                    _ => None,
                });
                let core = self.sig.params.iter().find(|q| q.name == p);
                if let (Some(ty), Some(q)) = (ty, core) {
                    extra.push((format!("old_{p}"), ty, q.ty.clone()));
                }
            }
            unold(&mut e);
            if read.iter().any(|n| n == "out") {
                // No annotation is `Unit`, written `None` (6.1).
                let ty = f.ret.as_ref().and_then(|r| r.ty.clone());
                let ty = ty.unwrap_or(j::Type::None);
                extra.insert(0, ("out".into(), ty, self.sig.ret.clone()));
            }
        }
        self.clause_names = extra
            .iter()
            .map(|(n, _, t)| (n.clone(), t.clone()))
            .collect();
        // Only a `bool` is a clause as it stands; the helper takes any other through the
        // condition rule (N15, or E201 under `--strict`).
        let boolean = matches!(e.kind, j::ExprKind::Compare(..))
            || self.pure_atom(&e).is_some_and(|(_, t)| t == Ty::Bool);
        let pure = if boolean { self.pure(&e) } else { Ok(None) };
        self.clause_names.clear();
        if let Some(x) = pure? {
            return Ok(x);
        }
        let extra = extra.into_iter().map(|(n, t, _)| (n, t)).collect();
        self.helper(
            f,
            &e,
            &format!("__{word}_{}_{k}", f.name),
            "bool",
            true,
            extra,
        )
    }

    /// Whether contract `e` reads a ghost value, so it is a proof obligation only (8.7).
    pub(super) fn ghostly(&self, e: &j::Expr) -> bool {
        let mut hit = false;
        super::walk(e, &mut |x| {
            hit |= matches!(&x.kind, j::ExprKind::Name(n)
                if self.ghosts.contains(n) && !self.locals.contains_key(n))
        });
        hit
    }

    /// What a `post` gives meaning to (13.1, R1461): `out` is the result and `old_p` the entry
    /// value of `p` for each `old(p)` it reads, so a parameter or a name the `post` binds with
    /// one of those names is E230. A `post` on values that are not ghost is an `ensures`, which
    /// checks the result after the body, so no call is in tail position (E273 at each `become`).
    pub(super) fn post_names(&mut self, body: &j::Body, sig: &Sig) {
        let posts: Vec<j::Expr> = body
            .contracts
            .iter()
            .filter_map(|c| match c {
                j::Contract::Post(e) => Some(e.clone()),
                _ => None,
            })
            .collect();
        if posts.is_empty() {
            return;
        }
        let item = self.item.clone();
        if let Some(p) = sig.params.iter().find(|p| p.name == "out") {
            self.cx
                .err("E230", p.span, &item, yan_diag::message("E230", &[]));
        }
        for p in super::olds(&posts) {
            let old = format!("old_{p}");
            let message = || yan_diag::message("E230.old_name", &[("name", &old), ("p", &p)]);
            if let Some(q) = sig.params.iter().find(|q| q.name == old) {
                self.cx.err("E230", q.span, &item, message());
            }
            for e in &posts {
                super::walk(e, &mut |x| {
                    let binds = match &x.kind {
                        j::ExprKind::Comp { target, .. } => target.contains(&old),
                        j::ExprKind::Lambda(params, _) => params.contains(&old),
                        j::ExprKind::Fallback(_, fb) => {
                            matches!(&**fb, j::Fallback::Bind(n, _) if *n == old)
                        }
                        _ => false,
                    };
                    if binds {
                        self.cx.err("E230", x.span, &item, message());
                    }
                });
            }
        }
        // A `post` on ghost values is a proof obligation only (8.7), with no `ensures`.
        self.ensures = posts.iter().any(|e| !self.ghostly(e));
    }

    /// E273 for a `become` at `at` in a function whose `ensures` checks the result after it
    /// (R1461); lowering reaches only the taken branch of a stage-0 `if` (10.1).
    pub(super) fn become_with_ensures(&mut self, at: Span) {
        if self.ensures {
            self.err("E273", at, yan_diag::message("E273.become_with_post", &[]));
        }
    }

    fn operation(
        &mut self,
        f: &j::FuncDef,
        e: &j::Expr,
        name: String,
        ret: &str,
        only_read: bool,
    ) -> R<y::Expr> {
        if let Some(x) = self.pure(e)? {
            return Ok(x);
        }
        self.helper(f, e, &name, ret, only_read, Vec::new())
    }

    /// A generated function returning `e` over `f`'s value parameters (those `e` reads when
    /// `only_read`) and then `extra`, and its call. A clause's helper (`only_read`) is named
    /// `prefix` plus its content hash, so two of one name are one function.
    fn helper(
        &mut self,
        f: &j::FuncDef,
        e: &j::Expr,
        prefix: &str,
        ret: &str,
        only_read: bool,
        extra: Vec<(String, j::Type)>,
    ) -> R<y::Expr> {
        let mut read = HashSet::new();
        if only_read {
            super::walk(e, &mut |x| {
                if let j::ExprKind::Name(n) = &x.kind {
                    read.insert(n.clone());
                }
            });
        }
        let params: Vec<j::Param> = f
            .params
            .iter()
            .filter_map(|p| match p {
                j::Param::Value { name, span, ty, .. } if !only_read || read.contains(name) => {
                    Some(j::Param::Value {
                        conv: None,
                        name: name.clone(),
                        span: *span,
                        ty: ty.clone(),
                        default: None,
                    })
                }
                _ => None,
            })
            .chain(extra.into_iter().map(|(name, ty)| j::Param::Value {
                conv: None,
                name,
                span: e.span,
                ty,
                default: None,
            }))
            .collect();
        let args = params
            .iter()
            .filter_map(|p| match p {
                j::Param::Value { name, span, .. } => {
                    Some(let_arg(Atom::Name(name.clone(), *span)))
                }
                _ => None,
            })
            .collect();
        // It is code of the module that wrote `e`, so it may read what that module may.
        let home = self.code_home(e.span);
        (self.cx.links.homes).insert(prefix.to_owned(), Declared::private(home));
        let h = j::FuncDef {
            unsafe_at: None,
            name: prefix.to_owned(),
            name_span: e.span,
            tparams: f.tparams.clone(),
            params,
            ret: Some(j::RetType {
                ty: Some(j::Type::Named {
                    path: vec![ret.into()],
                    args: Vec::new(),
                }),
                fail: Vec::new(),
                from: Vec::new(),
            }),
            uses: None,
            body: Some(j::Body {
                doc: None,
                contracts: Vec::new(),
                stmts: vec![j::Stmt {
                    kind: j::StmtKind::Return(Some(e.clone())),
                    span: e.span,
                }],
            }),
            infer_fail: false,
        };
        // The helper has no source of its own, so it leaves no spelling marks.
        let kept = self.cx.spelling();
        let mut sig = crate::sig(self.g, &h, self.cx)?;
        sig.cond_ret = ret == "bool";
        // Those of the enclosing one with their bounds: `Self` too in a trait's method.
        sig.tparams.clone_from(&self.sig.tparams);
        // The helper takes the enclosing function's type parameters, and the call passes them on.
        let targs = sig
            .tparams
            .iter()
            .map(|(n, _)| Ty::Param(n.clone()).targ())
            .collect();
        let seen = self.cx.diags.len();
        let fd = function(self.g, &h, &sig, false, self.cx);
        // What the helper reports is about its clause, in the enclosing function.
        for d in &mut self.cx.diags[seen..] {
            d.item = self.item.clone();
        }
        self.cx.restore_spelling(kept);
        let mut fd = fd?;
        let name = if only_read {
            content_name(prefix, &fd)
        } else {
            prefix.to_owned()
        };
        fd.path = vec![name.clone()];
        let mut generated = self.g.generated.borrow_mut();
        if !generated
            .iter()
            .any(|it| matches!(&it.kind, y::ItemKind::Fn(d) if d.path == [name.as_str()]))
        {
            generated.push(y::Item {
                attrs: Vec::new(),
                kind: y::ItemKind::Fn(fd),
                span: e.span,
            });
        }
        Ok(y::Expr::Call(call(&name, targs, args, e.span)))
    }

    fn pure_lit(&mut self, a: &Atom, t: Ty, other: &Ty) -> Ty {
        match (a, other) {
            (Atom::Lit(Literal::Int(s), at), Ty::Fixed(_)) if t == Ty::Int && !other.is_float() => {
                self.int_lit_ty(s, Some(other), *at)
            }
            _ => t,
        }
    }

    pub(super) fn pure_atom(&self, e: &j::Expr) -> Option<(Atom, Ty)> {
        match &e.kind {
            j::ExprKind::Name(n) => self
                .clause_names
                .iter()
                .find(|(c, _)| c == n)
                .map(|(_, t)| t.clone())
                .or_else(|| self.locals.get(n).map(|l| l.ty.clone()))
                .map(|t| (Atom::Name(n.clone(), e.span), t)),
            j::ExprKind::Lit(l) if !matches!(l, j::Lit::None) => {
                Some((Atom::Lit(literal(l).ok()?, e.span), lit_ty(l)))
            }
            j::ExprKind::Unary("-", x) => match &x.kind {
                j::ExprKind::Lit(j::Lit::Int(s)) => Some((
                    Atom::Lit(Literal::Int(format!("-{}", int_text(s).ok()?)), e.span),
                    Ty::Int,
                )),
                _ => None,
            },
            _ => None,
        }
    }
}

/// `old(p)` in a `post` as the name `old_p`, the entry value `ensures` reads (R882).
/// Stage-0 value `v` as a literal expression at `at`.
fn stage_lit(v: super::Sv, at: Span) -> j::Expr {
    let lit = |l| j::Expr {
        kind: j::ExprKind::Lit(l),
        span: at,
        paren: false,
    };
    match v {
        super::Sv::Bool(b) => lit(j::Lit::Bool(b)),
        super::Sv::Int(n) if n < 0 => j::Expr {
            kind: j::ExprKind::Unary(
                "-",
                Box::new(lit(j::Lit::Int(n.unsigned_abs().to_string()))),
            ),
            span: at,
            paren: false,
        },
        super::Sv::Int(n) => lit(j::Lit::Int(n.to_string())),
    }
}

fn unold(e: &mut j::Expr) {
    if let j::ExprKind::Call(f, args) = &e.kind
        && matches!(&f.kind, j::ExprKind::Name(o) if o == "old")
        && let [
            j::Arg {
                kind: j::ArgKind::Expr(x),
                ..
            },
        ] = args.as_slice()
        && let j::ExprKind::Name(p) = &x.kind
    {
        e.kind = j::ExprKind::Name(format!("old_{p}"));
        return;
    }
    j::children_mut(e, &mut unold);
}

/// `prefix` and the first 8 hex digits of the hash of helper `fd`, so a name fixes its body.
pub(crate) fn content_name(prefix: &str, fd: &y::FnDef) -> String {
    let m = y::Module {
        header: Vec::new(),
        path: Default::default(),
        items: vec![y::Item {
            attrs: Vec::new(),
            kind: y::ItemKind::Fn(fd.clone()),
            span: Default::default(),
        }],
    };
    let h = yan_core::hash::hash_module(&m)
        .ok()
        .and_then(|h| h.into_iter().next())
        .map(|h| h.identity.to_string())
        .unwrap_or_default();
    format!("{prefix}_{}", &h[..h.len().min(8)])
}
