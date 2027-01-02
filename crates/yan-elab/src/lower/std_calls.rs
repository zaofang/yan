use super::*;

#[path = "schema_access.rs"]
mod schema_access;

impl Lower<'_, '_, '_> {
    /// A call of the callable bound to the local `n`, of type `t`.
    pub(super) fn call_local(
        &mut self,
        n: &str,
        t: Ty,
        f_span: Span,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let Ty::Fn(par, ps, ret, typed, _) = t else {
            unreachable!("a callable")
        };
        if args.len() != ps.len() || args.iter().any(|a| a.name.is_some()) {
            self.err(
                "E202",
                at,
                yan_diag::message(
                    "E202.takes_positional_arguments",
                    &[("n", n), ("ps", &ps.len().to_string())],
                ),
            );
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        }
        let mut out = Vec::new();
        for (a, p) in args.iter().zip(&ps) {
            let j::ArgKind::Expr(e) = &a.kind else {
                return unsupported(yan_diag::message("E017.become_arguments_callable", &[]));
            };
            let (x, t) = self.atom(e, Some(p))?;
            self.expect(&t, p, a.span);
            out.push(let_arg(x));
        }
        if !par.par {
            self.fn_calls.push((n.to_owned(), f_span));
        }
        // A direct call of a failing closure fails with the closure's own failure (4.6, RFC 0109),
        // and a call of a value whose type writes `fail` with that failure (R1339).
        let fail = self.failing.get_mut(n).map(|f| {
            f.passed = true;
            f.fail.clone()
        });
        let fail = typed.map(|e| *e).or(fail);
        Ok((Rhs::Call(call(n, vec![], out, at)), *ret, fail))
    }

    /// `f(...).context(msg)`: the call's failure as an `Error` with `msg` added (R432).
    pub(super) fn context(
        &mut self,
        f: &j::Expr,
        fargs: &[j::Arg],
        fat: Span,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let (r, t, fail) = self.call_expr(f, fargs, fat, None)?;
        // The call was reported (`fs.reed(p)`): what it fails with is unknown (#3408).
        if t == Ty::Err && fail.is_none() {
            return Ok((r, t, Some(Ty::Err)));
        }
        let (Some(e), Rhs::Call(c)) = (fail, r) else {
            return unsupported(yan_diag::message("E017.context_call_fail", &[]));
        };
        if !self.g.std_records.contains("Error") {
            return unsupported(yan_diag::message("E017.context_where_module", &[]));
        }
        let Some(xs) = self.positional(args, 1, "context", at)? else {
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        let (msg, mt) = self.atom(xs[0], Some(&Ty::Str))?;
        self.expect(&mt, &Ty::Str, xs[0].span);
        let rt = Ty::Result(Box::new(t.clone()), Box::new(e.clone()));
        let tried = self.tmp(&rt, Rhs::Try(c), fat);
        let c = call(
            "std.error.context",
            vec![t.targ(), e.targ()],
            vec![sink_arg(tried), let_arg(msg)],
            at,
        );
        Ok((Rhs::Call(c), t, Some(self.g.std_ty("Error"))))
    }

    /// `bits.f(x, ...)` as the typed `<f>_<type>` operation for `x`'s integer type.
    pub(super) fn bits_call(
        &mut self,
        f: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let n = if matches!(f, "rotate_left" | "rotate_right" | "wrapping_shl") {
            2
        } else {
            1
        };
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        let Some(xs) = self.positional(args, n, f, at)? else {
            return Ok(err);
        };
        let (x, t) = self.atom(xs[0], None)?;
        if t == Ty::Err {
            return Ok(err);
        }
        let big_ok = matches!(f, "count_ones" | "bit_width");
        if !is_integer(&t) || (t == Ty::BigInt && !big_ok) {
            self.err(
                "E201",
                xs[0].span,
                yan_diag::message("E201.bits_does_take", &[("f", f), ("t", &t.to_string())]),
            );
            return Ok(err);
        }
        let mut out = vec![let_arg(x)];
        if let Some(e) = xs.get(1) {
            let (a, nt) = self.atom(e, Some(&Ty::Int))?;
            if !is_integer(&nt) || nt == Ty::BigInt {
                if nt != Ty::Err {
                    self.err(
                        "E201",
                        e.span,
                        yan_diag::message(
                            "E201.bits_integer_amount",
                            &[("f", f), ("nt", &nt.to_string())],
                        ),
                    );
                }
                return Ok(err);
            }
            out.push(let_arg(a));
        }
        let rt = match f {
            "is_power_of_two" => Ty::Bool,
            "count_ones" | "count_zeros" | "leading_zeros" | "trailing_zeros" | "bit_width" => {
                Ty::Int
            }
            _ => t.clone(),
        };
        let p = format!("{f}_{}", t.scalar().expect("an integer"));
        Ok((Rhs::Call(call(&p, vec![], out, at)), rt, None))
    }

    /// `module.f(...)` where `module` names a std module, not a value, and the module has no
    /// `f`: E200 naming the member, with the module's close names (#2908). `None` otherwise.
    pub(super) fn missing_std_member(
        &mut self,
        module: &str,
        f: &str,
        args: &[j::Arg],
        at: Span,
        name_at: Span,
    ) -> R<Option<(Rhs, Ty, Option<Ty>)>> {
        if crate::stdlib::decl(&format!("std.{module}.{f}")).is_some() {
            return Ok(None);
        }
        let Some(names) = self.std_module_names(module) else {
            return Ok(None);
        };
        self.err_std_member(module, f, at, name_at, names);
        for a in args {
            if let j::ArgKind::Expr(e) | j::ArgKind::Ref(e) = &a.kind {
                self.atom(e, None)?;
            }
        }
        Ok(Some((
            Rhs::Atom(Atom::Lit(Literal::Unit, at)),
            Ty::Err,
            None,
        )))
    }

    /// E200 at `at`, the start of `module.m`, with a fix replacing the member at `name_at` by
    /// each close name of the module.
    fn err_std_member(&mut self, module: &str, m: &str, at: Span, name_at: Span, names: Vec<&str>) {
        self.err(
            "E200",
            at,
            yan_diag::message("E200.std", &[("module", module), ("m", m)]),
        );
        for n in yan_diag::near(m, names) {
            self.cx.fix(
                Applicability::Choice,
                &yan_diag::message("E200.fix_use", &[("n", n)]),
                name_at,
                n,
            );
        }
    }

    /// The functions and constants of std module `module`, when `module` names one and is not
    /// a value here.
    pub(super) fn std_module_names(&self, module: &str) -> Option<Vec<&'static str>> {
        if self.value_bound(module) {
            return None;
        }
        let mut names = crate::stdlib::members(module);
        names.extend(crate::stdlib::const_members(module));
        names.extend(crate::stdsrc::members(module));
        (!names.is_empty()).then_some(names)
    }

    /// `module.c` where `module` names a std module, not a value, and the module has no
    /// function, constant or variant `c`: E200 naming the member (#2908). `None` otherwise.
    pub(super) fn missing_std_attr(
        &mut self,
        module: &str,
        c: &str,
        at: Span,
        name_at: Span,
    ) -> Option<(Rhs, Ty)> {
        if crate::stdlib::decl(&format!("std.{module}.{c}")).is_some() {
            return None;
        }
        let names = self.std_module_names(module)?;
        self.err_std_member(module, c, at, name_at, names);
        Some((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err))
    }

    /// `module.f(...)`, a free std function called by its module's name, as `math.sqrt(x)`.
    pub(super) fn module_call(
        &mut self,
        module: &str,
        f: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        if module == "bits" {
            return self.bits_call(f, args, at);
        }
        if module == "mem"
            && let Some(r) = self.mem_call(f, args, at)?
        {
            return Ok(r);
        }
        let path = format!("std.{module}.{f}");
        if let Some(name) = crate::stdlib::decl(&path).and_then(|d| d.preview.as_ref())
            && !self.cx.previews.contains(name)
        {
            self.err(
                "E001",
                at,
                yan_diag::message("E001", &[("module", module), ("f", f), ("name", name)]),
            );
        }
        if crate::stdlib::decl(&path).is_some_and(|d| d.typed_at_call()) {
            return self.user_call(&path, None, args, at);
        }
        let Some(mut p) = crate::stdlib::decl(&path).and_then(|d| d.plain(&self.g.std_shadow))
        else {
            return unsupported(yan_diag::message(
                "E017.message_6",
                &[("path", &path.to_string())],
            ));
        };
        if f == "strptime"
            && let Some(n) = match module {
                "time.date" => Some("PlainDate"),
                "time.plain_time" => Some("PlainTime"),
                "time.plain_date_time" => Some("PlainDateTime"),
                _ => None,
            }
        {
            self.pattern_check(n, args.get(1));
        }
        // A literal pattern is checked here, so the call cannot fail (R484).
        if path == "std.regex.compile"
            && let [
                j::Arg {
                    name: None,
                    kind: j::ArgKind::Expr(e),
                    ..
                },
            ] = args
            && let j::ExprKind::Lit(j::Lit::Str { prefix, value }) = &e.kind
            && matches!(prefix.as_str(), "" | "r")
        {
            if let Err(reason) = yan_std::regex::build(value) {
                self.err(
                    "E545",
                    e.span,
                    yan_diag::message("E545", &[("reason", &reason)]),
                );
            }
            p.fail = None;
        }
        if path == "std.i18n.Locale"
            && let [
                j::Arg {
                    name: None,
                    kind: j::ArgKind::Expr(e),
                    ..
                },
            ] = args
            && let j::ExprKind::Lit(j::Lit::Str { value, .. }) = &e.kind
        {
            if let Err(reason) = yan_std::locale::canonical(value) {
                self.err(
                    "E550",
                    e.span,
                    yan_diag::message("E550", &[("reason", &reason)]),
                );
            }
            p.fail = None;
        }
        self.std_call(&path, p, Vec::new(), args, f, at)
    }

    /// An operation of a std capability (`io.print(s)`, `fs.read(p)`), declared in its module.
    pub(super) fn cap_call(
        &mut self,
        cap: &str,
        op: &str,
        op_at: Span,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        if matches!(op, "read_all" | "read_line")
            && self.sig.cap_trait(cap) == "Io"
            && !self.sig.caps.iter().any(|c| c == cap)
            && !self.handlers.iter().any(|c| c == cap)
        {
            self.err(
                "E301",
                at,
                yan_diag::message("E301.capability_scope", &[("n", cap)]),
            );
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        }
        // A capability trait of this module: its method takes the binding as `self`.
        let t = self.sig.cap_trait(cap);
        let declared =
            yan_core::sharing::declared_by(std::slice::from_ref(&t), self.g.traits.keys());
        if let Some(tr) = declared {
            let ms = &self.g.traits[tr];
            let Some((_, s)) = ms.iter().find(|(n, _)| n == op) else {
                self.err(
                    "E203",
                    at,
                    yan_diag::message("E203.operation", &[("t", &t), ("op", op)]),
                );
                return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
            };
            let map = [("Self".to_owned(), Ty::Data(t.clone()))];
            let mut s = s.clone();
            for q in &mut s.params {
                q.ty = q.ty.subst(&map);
            }
            s.ret = s.ret.subst(&map);
            let recv = j::Expr {
                kind: j::ExprKind::Name(cap.to_owned()),
                span: at,
                paren: false,
            };
            // A copy's trait is no name of this module, so its operation is called through it.
            let path = match *tr == t {
                true => op.to_owned(),
                false => format!("{tr}.{op}"),
            };
            return self.call_sig(&path, &s, Some(&recv), args, at);
        }
        let Some((module, _)) =
            crate::stdlib::std_trait(&t).filter(|_| crate::stdlib::STD.caps.contains(&t))
        else {
            return unsupported(yan_diag::message(
                "E017.capability_operation",
                &[("cap", cap), ("op", op)],
            ));
        };
        if module == "fs" && op == "read_text" && !self.cx.strict {
            self.lenient("N57", at, &yan_diag::message("N57", &[]));
            self.mark_call(at, yan_surface::Mark::Lenient("N57".into()));
            return self.cap_call(cap, "read", op_at, args, at);
        }
        let path = format!("std.{module}.{op}");
        if path == "std.rand.choice" || path == "std.rand.shuffle" {
            return self.rand_list_op(cap, op, args, at);
        }
        if path == "std.crypto_rand.fill_bytes" {
            return self.fill_bytes_call(cap, args, at);
        }
        if module == "log" && matches!(op, "debug" | "info" | "warn" | "error" | "span") {
            return self.log_call(cap, op, args, at);
        }
        // `print` takes any `Show` value and prints `show(x)` (R655).
        if (path == "std.io.print" || path == "std.io.eprint")
            && let [
                j::Arg {
                    name: None,
                    kind: j::ArgKind::Expr(e),
                    ..
                },
            ] = args
        {
            let (a, t) = self.atom(e, None)?;
            if t == Ty::Err {
                return Ok((Rhs::Atom(a), Ty::Err, None));
            }
            // The `show` is a conversion elaboration inserts, so raise prints the value alone.
            if t != Ty::Str {
                self.cx
                    .origins
                    .push((e.span, yan_surface::Inserted::Conversion));
            }
            let s = self.show(a, &t, e.span);
            let c = call(
                &path,
                vec![],
                vec![Arg::Cap(cap.to_owned(), at), let_arg(s)],
                at,
            );
            return Ok((Rhs::Call(c), Ty::Unit, None));
        }
        let Some(d) = crate::stdlib::decl(&path) else {
            // An operation the capability does not have is an unknown name, with the nearest
            // operations as fixes (R298, R651): `io.println` is `io.print`. `log`'s level
            // shorthands are operations too, though no std declaration names them (#3408).
            let mut ops: Vec<&str> = crate::stdlib::members(module)
                .into_iter()
                .filter(|n| {
                    crate::stdlib::decl(&format!("std.{module}.{n}")).is_some_and(|d| d.cap)
                })
                .collect();
            if module == "log" {
                for n in ["debug", "info", "warn", "error", "span"] {
                    if !ops.contains(&n) {
                        ops.push(n);
                    }
                }
            }
            self.err_near(
                "E203",
                op_at,
                yan_diag::message("E203.operation", &[("t", &t), ("op", op)]),
                op,
                ops,
            );
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        let Some(p) = Some(d)
            .filter(|d| d.cap)
            .and_then(|d| d.plain(&self.g.std_shadow))
        else {
            return unsupported(yan_diag::message(
                "E017.capability_operation",
                &[("cap", cap), ("op", op)],
            ));
        };
        self.std_call(&path, p, vec![Arg::Cap(cap.to_owned(), at)], args, op, at)
    }

    /// `e`, an argument written in std (a parameter's omitted default) or made for a std call, at
    /// std parameter type `pt`. Its names resolve in std (17.2, R1498): a bare variant `V` or
    /// `V(...)` of `pt`'s std sum is that sum's variant, also where the module's own sum takes
    /// the bare name (`NearestEven()` for `math.floor_div` beside a module's own `Round`, #4125).
    pub(super) fn std_written(&mut self, e: &j::Expr, pt: &Ty) -> R<(Atom, Ty)> {
        let (v, args) = match &e.kind {
            j::ExprKind::Name(v) => (v, &[][..]),
            j::ExprKind::Call(f, args) => match &f.kind {
                j::ExprKind::Name(v) => (v, args.as_slice()),
                _ => return self.atom(e, Some(pt)),
            },
            _ => return self.atom(e, Some(pt)),
        };
        match pt {
            Ty::Data(s)
                if self.g.std_sums.contains(s)
                    && self.g.qualified_variant(s, v).is_some()
                    && self.g.variant_path(v, s).len() > 1 =>
            {
                let s = s.clone();
                let (r, t, _) = self.variant_call(v, &s, args, e.span, Some(pt))?;
                self.atom_of(r, t, Some(pt), e.span)
            }
            _ => self.atom(e, Some(pt)),
        }
    }

    /// `log.info(msg, key=value, ...)` as `log.event(InfoLevel(), msg, [("key", show(value))])`,
    /// and `log.span(name, key=value)` as `log.span(name, [...])`.
    fn log_call(
        &mut self,
        cap: &str,
        op: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        let mut msg = None;
        let mut fields = Vec::new();
        for a in args {
            let j::ArgKind::Expr(e) = &a.kind else {
                return unsupported(yan_diag::message(
                    "E017.reference_argument_log",
                    &[("op", op)],
                ));
            };
            match &a.name {
                None if msg.is_none() => msg = Some(self.log_message(e)),
                None => {
                    self.err(
                        "E202",
                        a.span,
                        yan_diag::message("E202.log_fields_keyword", &[("op", op)]),
                    );
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                }
                Some(n) => fields.push(ex(j::ExprKind::Tuple(vec![
                    ex(j::ExprKind::Lit(j::Lit::Str {
                        prefix: String::new(),
                        value: n.clone(),
                    })),
                    // At the value's place, which is where the field reads it.
                    j::Expr {
                        span: e.span,
                        ..ex(j::ExprKind::FStr {
                            template: false,
                            pieces: vec![j::FPiece::Expr(e.clone(), None)],
                        })
                    },
                ]))),
            }
        }
        let Some(msg) = msg else {
            self.err(
                "E202",
                at,
                yan_diag::message("E202.log_message", &[("op", op)]),
            );
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        let arg = |e| j::Arg {
            name: None,
            kind: j::ArgKind::Expr(e),
            span: at,
        };
        let f = if op == "span" { "span" } else { "event" };
        let path = format!("std.log.{f}");
        let mut p = crate::stdlib::decl(&path)
            .and_then(|d| d.plain(&self.g.std_shadow))
            .expect("std.log declares the operation");
        let mut lead = vec![Arg::Cap(cap.to_owned(), at)];
        // The level is std's `Level`, a copy beside a module's own `Level` (R1498, #4125).
        if f == "event" {
            let level = format!("{}{}Level", op[..1].to_uppercase(), &op[1..]);
            let level = ex(j::ExprKind::Call(
                Box::new(ex(j::ExprKind::Name(level))),
                Vec::new(),
            ));
            p.names.remove(0);
            let (_, pt) = p.params.remove(0);
            let (a, _) = self.std_written(&level, &pt)?;
            lead.push(Arg::Value(Conv::Let, a, at));
        }
        let synth = vec![arg(msg), arg(ex(j::ExprKind::List(fields)))];
        let before = self.cx.marks.len();
        let r = self.std_call(&path, p, lead, &synth, op, at);
        crate::log_marks::unwritten(args, &mut self.cx.marks, before);
        r
    }

    /// A log message is a `Template` (R452): an interpolating f-string is E233, and a t-string
    /// interpolating an exposed `Secret` is W803. The template is logged as its rendered text.
    pub(super) fn log_message(&mut self, e: &j::Expr) -> j::Expr {
        let j::ExprKind::FStr { template, pieces } = &e.kind else {
            return e.clone();
        };
        let interpolates = pieces.iter().any(|p| matches!(p, j::FPiece::Expr(..)));
        if !template && interpolates {
            self.err("E233", e.span, yan_diag::message("E233", &[]));
        }
        for p in pieces {
            if let j::FPiece::Expr(x, _) = p
                && let j::ExprKind::Call(f, _) = &x.kind
                && matches!(&f.kind, j::ExprKind::Attr(_, m, _) if m == "expose")
            {
                let item = self.item.clone();
                self.cx
                    .warn("W803", x.span, &item, yan_diag::message("W803", &[]));
            }
        }
        j::Expr {
            kind: j::ExprKind::FStr {
                template: false,
                pieces: pieces.clone(),
            },
            ..e.clone()
        }
    }

    /// A type written as an argument to `json.parse[T]`: a name, or `list`, `set`, `dict`,
    /// `Option` and `tuple` of those.
    pub(super) fn written_ty(&self, e: &j::Expr) -> Option<Ty> {
        Some(match &e.kind {
            j::ExprKind::Name(n) => match n.as_str() {
                "bool" => Ty::Bool,
                "int" => Ty::Int,
                "float" => Ty::Float,
                "str" => Ty::Str,
                "char" => Ty::Char,
                n => Ty::Data(n.to_owned()),
            },
            j::ExprKind::Index(b, k) if let j::ExprKind::Name(c) = &b.kind => {
                let ks: Vec<&j::Expr> = match &k.kind {
                    j::ExprKind::Tuple(xs) => xs.iter().collect(),
                    _ => vec![k],
                };
                let mut ts = ks
                    .iter()
                    .map(|x| self.written_ty(x))
                    .collect::<Option<Vec<_>>>()?;
                match (c.as_str(), ts.len()) {
                    ("list", 1) => Ty::List(Box::new(ts.remove(0))),
                    ("set", 1) => Ty::Set(Box::new(ts.remove(0))),
                    ("Option", 1) => Ty::Option(Box::new(ts.remove(0))),
                    ("dict", 2) => {
                        let v = ts.remove(1);
                        Ty::Dict(Box::new(ts.remove(0)), Box::new(v))
                    }
                    _ => return None,
                }
            }
            _ => return None,
        })
    }

    /// `json.parse[T](s)` and `json.dump[T](x)` over `derive(Wire)` types (R874 to R877).
    pub(super) fn json_call(
        &mut self,
        op: &str,
        t: Option<&j::Expr>,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        // The schema written out, `json.parse[T](s, "{..}")`, is what raise prints unmarked.
        let (args, written) = match crate::wire_schema::split(args, 1).filter(|_| t.is_some()) {
            Some((rest, w)) => (rest, Some(w)),
            None => (args, None),
        };
        let Some(xs) = self.positional(args, 1, op, at)? else {
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        };
        let want = if op == "parse" { Some(Ty::Str) } else { None };
        let (a, ta) = self.atom(xs[0], want.as_ref())?;
        let rt = match (op, t) {
            ("parse", None) => {
                return unsupported(yan_diag::message("E017.json_parse_without", &[]));
            }
            ("parse", Some(t)) => self.written_ty(t),
            (_, Some(t)) => self.written_ty(t),
            _ => Some(ta.clone()),
        };
        let Some(rt) = rt else {
            return unsupported(yan_diag::message("E017.type_name_collection", &[]));
        };
        if op == "parse" {
            self.expect(&ta, &Ty::Str, xs[0].span);
        } else {
            self.expect(&ta, &rt, xs[0].span);
        }
        let validated = if let Some(w) = written {
            if !self.codec_fields_visible(&rt, at, true) {
                return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
            }
            match crate::wire_schema::check_json(self.g, &rt, w) {
                Ok(schema) => Some(schema),
                Err(m) => {
                    self.err("E201", at, m);
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
                }
            }
        } else if let Ty::Data(n) = &rt
            && !self.g.wires.contains(n)
        {
            self.err(
                "E201",
                at,
                yan_diag::message("E201.does_derive_wire", &[("n", n)]),
            );
            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None));
        } else {
            None
        };
        let schema = match validated {
            Some(schema) => schema,
            None => match crate::jsonwire::schema(self.g, &rt) {
                Some(s) => s,
                None => {
                    return unsupported(yan_diag::message(
                        "E017.json",
                        &[("op", op), ("rt", &rt.to_string())],
                    ));
                }
            },
        };
        if written.is_none() {
            self.wire_call_mark(t.is_some(), false, at);
        }
        let c = call(
            &format!("std.json.{op}"),
            vec![rt.targ()],
            vec![let_arg(a), let_arg(Atom::Lit(Literal::Str(schema), at))],
            at,
        );
        if op == "parse" {
            Ok((Rhs::Call(c), rt, Some(self.g.std_ty("JsonError"))))
        } else {
            Ok((Rhs::Call(c), Ty::Str, None))
        }
    }

    /// `csv.parse[T](s, delimiter=",")` and `csv.dump[T](rows, delimiter=",")` over `derive(Wire)`
    /// row types (R878 to R880).
    pub(super) fn csv_call(
        &mut self,
        op: &str,
        t: Option<&j::Expr>,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let unit = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        // `csv.parse[T](s, ",", "{..}")`: the schema written out, as raise prints it unmarked.
        let (args, written) = match crate::wire_schema::split(args, 2).filter(|_| t.is_some()) {
            Some((rest, w)) => (rest, Some(w)),
            None => (args, None),
        };
        let n = if args.len() == 2 { 2 } else { 1 };
        let Some(xs) = self.positional(args, n, op, at)? else {
            return Ok(unit);
        };
        let first = (op == "parse").then_some(Ty::Str);
        let (a, ta) = self.atom(xs[0], first.as_ref())?;
        let delim = match xs.get(1) {
            Some(d) => {
                let (d, td) = self.atom(d, Some(&Ty::Str))?;
                self.expect(&td, &Ty::Str, xs[1].span);
                d
            }
            None => Atom::Lit(Literal::Str(",".into()), at),
        };
        let rt = match (t, &ta) {
            (Some(t), _) => self.written_ty(t),
            (None, Ty::List(e)) if op == "dump" => Some((**e).clone()),
            _ => return unsupported(yan_diag::message("E017.csv_parse_without", &[])),
        };
        let Some(rt) = rt else {
            return unsupported(yan_diag::message("E017.type_name", &[]));
        };
        if op == "parse" {
            self.expect(&ta, &Ty::Str, xs[0].span);
        } else {
            self.expect(&ta, &Ty::List(Box::new(rt.clone())), xs[0].span);
        }
        let validated = if let Some(w) = written {
            if !self.codec_fields_visible(&rt, at, true) {
                return Ok(unit);
            }
            match crate::wire_schema::check_csv(self.g, &rt, w) {
                Ok(schema) => Some(schema),
                Err(m) => {
                    self.err("E201", at, m);
                    return Ok(unit);
                }
            }
        } else if let Ty::Data(n) = &rt
            && !self.g.wires.contains(n)
        {
            self.err(
                "E201",
                at,
                yan_diag::message("E201.does_derive_wire", &[("n", n)]),
            );
            return Ok(unit);
        } else {
            None
        };
        if written.is_none() {
            self.wire_call_mark(t.is_some(), xs.len() == 2, at);
        }
        let schema = match validated {
            Some(schema) => Ok(schema),
            None => crate::csvwire::schema(self.g, &rt),
        };
        let schema = match schema {
            Ok(s) => s,
            Err(m) => {
                self.err("E330", at, m);
                return Ok(unit);
            }
        };
        let c = call(
            &format!("std.csv.{op}"),
            vec![rt.targ()],
            vec![
                let_arg(a),
                let_arg(delim),
                let_arg(Atom::Lit(Literal::Str(schema), at)),
            ],
            at,
        );
        if op == "parse" {
            Ok((
                Rhs::Call(c),
                Ty::List(Box::new(rt)),
                Some(self.g.std_ty("CsvError")),
            ))
        } else {
            Ok((Rhs::Call(c), Ty::Str, None))
        }
    }

    /// The `WireCall` mark of a codec call written in its typed form.
    fn wire_call_mark(&mut self, typed: bool, delimiter: bool, at: Span) {
        self.cx.marks.push(crate::marks::Pending {
            span: at,
            kind: crate::marks::Kind::Call,
            call: None,
            mark: yan_surface::Mark::WireCall { typed, delimiter },
        });
    }

    /// `cli.parse_args[T](args)` with `T`'s schema, and `cli.parse[T]()` over `env.args()`.
    pub(super) fn cli_call(
        &mut self,
        op: &str,
        t: &j::Expr,
        args: &[j::Arg],
        at: Span,
        written: Option<&str>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        let j::ExprKind::Name(n) = &t.kind else {
            return unsupported(yan_diag::message("E017.cli_type_name", &[("op", op)]));
        };
        // After an error the call is still lowered, so what follows it checks.
        let schema = if let Some(w) = written {
            let approved =
                self.g.clis.contains_key(n) && crate::cli::schema(self.g, n).is_ok_and(|s| s == w);
            if !approved && !self.codec_fields_visible(&Ty::Data(n.clone()), at, false) {
                return Ok(err);
            }
            w.to_owned()
        } else if self.g.clis.contains_key(n) {
            // An error here was reported at the derive.
            crate::cli::schema(self.g, n).unwrap_or_default()
        } else {
            self.err(
                "E201",
                t.span,
                yan_diag::message("E201.does_derive_cli", &[("n", n)]),
            );
            String::new()
        };
        let xs = if op == "parse" {
            if !args.is_empty() {
                self.err("E202", at, yan_diag::message("E202.cli_parse_takes", &[]));
                return Ok(err);
            }
            let (r, t, _) = self.cap_call("env", "args", at, &[], at)?;
            self.tmp(&t, r, at)
        } else {
            let Some(xs) = self.positional(args, 1, "parse_args", at)? else {
                return Ok(err);
            };
            let want = Ty::List(Box::new(Ty::Str));
            let (a, t) = self.atom(xs[0], Some(&want))?;
            self.expect(&t, &want, xs[0].span);
            a
        };
        let rt = Ty::Data(n.clone());
        self.cx.marks.push(crate::marks::Pending {
            span: at,
            kind: crate::marks::Kind::Call,
            call: None,
            mark: yan_surface::Mark::Schema(n.clone()),
        });
        let c = call(
            "std.cli.parse_args",
            vec![rt.targ()],
            vec![let_arg(xs), let_arg(Atom::Lit(Literal::Str(schema), at))],
            at,
        );
        Ok((Rhs::Call(c), rt, Some(self.g.std_ty("CliError"))))
    }

    /// `rand.choice(xs)` and `rand.shuffle(&xs)`, the generic operations of `Rand`.
    pub(super) fn rand_list_op(
        &mut self,
        cap: &str,
        op: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        let [a] = args else {
            self.err(
                "E202",
                at,
                yan_diag::message("E202.rand_takes_one", &[("op", op)]),
            );
            return Ok(err);
        };
        let path = format!("std.rand.{op}");
        let mut out = vec![Arg::Cap(cap.to_owned(), at)];
        let (t, ret) = match (op, &a.kind) {
            ("choice", j::ArgKind::Expr(e)) => {
                let (x, t) = self.atom(e, None)?;
                out.push(let_arg(x));
                let el = match &t {
                    Ty::List(el) => (**el).clone(),
                    _ => Ty::Err,
                };
                (t, el)
            }
            ("shuffle", j::ArgKind::Ref(e)) => {
                let (pl, t) = self.place(e)?;
                if !pl.projs.is_empty() {
                    return unsupported(yan_diag::message("E017.rand_shuffle_projection", &[]));
                }
                out.push(Arg::Value(
                    Conv::Inout,
                    Atom::Name(pl.root, pl.root_span),
                    a.span,
                ));
                (t, Ty::Unit)
            }
            ("shuffle", _) => {
                self.err(
                    "E404",
                    a.span,
                    yan_diag::message("E404.rand_shuffle_takes", &[]),
                );
                return Ok(err);
            }
            _ => {
                self.err(
                    "E405",
                    a.span,
                    yan_diag::message("E405.rand_choice_takes", &[]),
                );
                return Ok(err);
            }
        };
        let Ty::List(el) = &t else {
            if t != Ty::Err {
                self.err(
                    "E201",
                    a.span,
                    yan_diag::message("E201.rand_takes_list", &[("op", op), ("t", &t.to_string())]),
                );
            }
            return Ok(err);
        };
        let targs = vec![el.targ()];
        Ok((Rhs::Call(call(&path, targs, out, at)), ret, None))
    }

    /// `crypto_rand.fill_bytes(&buf)`: fills the whole `bytearray` in place.
    pub(super) fn fill_bytes_call(
        &mut self,
        cap: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        let [
            j::Arg {
                kind: j::ArgKind::Ref(e),
                span,
                ..
            },
        ] = args
        else {
            self.err("E404", at, yan_diag::message("E404.crypto_rand_fill", &[]));
            return Ok(err);
        };
        let (pl, t) = self.place(e)?;
        if !pl.projs.is_empty() {
            return unsupported(yan_diag::message("E017.crypto_rand_fill", &[]));
        }
        if t != Ty::Coll("bytearray", vec![]) {
            if t != Ty::Err {
                self.err(
                    "E201",
                    *span,
                    yan_diag::message("E201.crypto_rand_fill", &[("t", &t.to_string())]),
                );
            }
            return Ok(err);
        }
        let out = vec![
            Arg::Cap(cap.to_owned(), at),
            Arg::Value(Conv::Inout, Atom::Name(pl.root, pl.root_span), *span),
        ];
        let c = call("std.crypto_rand.fill_bytes", vec![], out, at);
        Ok((Rhs::Call(c), Ty::Unit, None))
    }
}
