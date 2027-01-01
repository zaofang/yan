use super::*;

impl Lower<'_, '_, '_> {
    pub(super) fn builtin(
        &mut self,
        n: &str,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err);
        match n {
            "widen" => self.widen_call(args, at, want),
            "len" | "sorted" | "int" | "float" | "round" | "abs" | "str" | "bigint" | "list" => {
                let Some(xs) = self.positional(args, 1, n, at)? else {
                    return Ok(err);
                };
                if n == "len" {
                    self.mark_call(at, yan_surface::Mark::Function);
                }
                let (a, t) = self.atom(xs[0], None)?;
                // `list(v)` and `sorted(v)` of a view are of the view's copy (#2989).
                let (a, t) = match n {
                    "list" | "sorted" => {
                        let (a, t) = self.mut_as_view(&Ty::Err, a, t, at);
                        self.view_as_list(&Ty::List(Box::new(Ty::Err)), a, t, at)
                    }
                    _ => (a, t),
                };
                let (path, targs, ret) = match (n, &t) {
                    (_, Ty::Err) => return Ok((Rhs::Atom(a), Ty::Err)),
                    ("len", Ty::List(e)) => ("std.list.len", vec![e.targ()], Ty::Int),
                    // The length of a tuple of one type is its arity (R1437).
                    ("len", Ty::Tuple(ts)) if tuple_seq::one_type(&t).is_some() => {
                        let n = Literal::Int(ts.len().to_string());
                        return Ok((Rhs::Atom(Atom::Lit(n, at)), Ty::Int));
                    }
                    ("len", Ty::View(e)) => ("std.slices.len", vec![e.targ()], Ty::Int),
                    ("len", Ty::MutView(e)) => ("std.mut_slices.len", vec![e.targ()], Ty::Int),
                    ("len", Ty::Set(e)) => ("std.set.len", vec![e.targ()], Ty::Int),
                    ("len", Ty::Dict(k, v)) => ("std.dict.len", vec![k.targ(), v.targ()], Ty::Int),
                    // As `it.len()`: an `iter` is single-pass (R510, #3644).
                    ("len", Ty::Coll("iter", _)) => {
                        self.err("E203", at, yan_diag::message("E203.iter_len_single", &[]));
                        return Ok(err);
                    }
                    ("len", Ty::Coll(..)) => {
                        let path = format!("std.{}.len", t.module().expect("a collection"));
                        let c = call(&path, coll_targs(&t), vec![let_arg(a)], at);
                        return Ok((Rhs::Call(c), Ty::Int));
                    }
                    ("len", Ty::Str | Ty::StrView) if self.cx.strict => {
                        let s = self.cx.text(crate::accuracy::extent(xs[0], self.cx));
                        self.err(
                            "E504",
                            at,
                            yan_diag::message("E504.len_str_use", &[("s", s)]),
                        );
                        return Ok(err);
                    }
                    ("len", Ty::Str | Ty::StrView) => {
                        let item = self.item.clone();
                        self.cx
                            .note("N21", at, &item, yan_diag::message("N21", &[]));
                        let path = match t {
                            Ty::Str => "std.text.char_count",
                            _ => "std.str_slices.char_count",
                        };
                        (path, vec![], Ty::Int)
                    }
                    ("sorted", Ty::List(e)) => ("std.prelude.sorted", vec![e.targ()], t.clone()),
                    ("list", Ty::List(e)) => {
                        let c = call("std.prelude.list", vec![e.targ()], vec![sink_arg(a)], at);
                        return Ok((Rhs::Call(c), t.clone()));
                    }
                    ("list", Ty::Coll("iter", _)) => {
                        let (r, ty) = self.method_on(a, &t, "collect", at)?;
                        self.lenient(
                            "N37",
                            at,
                            &yan_diag::message("N37.list_normalized_collect", &[]),
                        );
                        return Ok((r, ty));
                    }
                    ("bigint", Ty::Int) => ("std.prelude.bigint", vec![], Ty::BigInt),
                    ("bigint", Ty::BigInt) => return Ok((Rhs::Atom(a), t)),
                    ("bigint", Ty::Float) => {
                        self.err(
                            "E201",
                            xs[0].span,
                            yan_diag::message("E201.bigint_of_float", &[]),
                        );
                        return Ok(err);
                    }
                    ("int", Ty::Int) | ("float", Ty::Float) => return Ok((Rhs::Atom(a), t)),
                    ("int", Ty::Fixed(f)) if is_integer(&t) => {
                        return Ok((
                            Rhs::Call(call(
                                &format!("checked_as_{f}_i64"),
                                vec![],
                                vec![let_arg(a)],
                                at,
                            )),
                            Ty::Int,
                        ));
                    }
                    ("int", Ty::Float) => ("std.prelude.int", vec![], Ty::Int),
                    // The value when it fits `int`, else a panic with kind `overflow` (R1445).
                    ("int", Ty::BigInt) => ("to_i64_bigint", vec![], Ty::Int),
                    ("int", Ty::Str) if !self.cx.strict => {
                        self.lenient("N51", at, &yan_diag::message("N51", &[]));
                        self.mark_call(at, yan_surface::Mark::Lenient("N51".into()));
                        ("std.text.int_of", vec![], Ty::Int)
                    }
                    ("float", Ty::Str) if !self.cx.strict => {
                        self.lenient("N51", at, &yan_diag::message("N51.float_s_normalized", &[]));
                        self.mark_call(at, yan_surface::Mark::Lenient("N51".into()));
                        ("std.text.float_of", vec![], Ty::Float)
                    }
                    ("float", Ty::Int) => ("std.prelude.float", vec![Ty::Int.targ()], Ty::Float),
                    ("float", Ty::Fixed(_) | Ty::BigInt) if is_integer(&t) => {
                        return self.float_of_int(a, &t, at);
                    }
                    ("round", Ty::Float) => ("std.prelude.round", vec![], Ty::Int),
                    ("abs", Ty::Int | Ty::Float) => ("std.prelude.abs", vec![t.targ()], t.clone()),
                    // Exact, so it never panics (R1445).
                    ("abs", Ty::BigInt) => ("std.prelude.bigint_abs", vec![], Ty::BigInt),
                    ("abs", Ty::Fixed(f)) if f.starts_with('i') => {
                        return self.abs_fixed(a, &t, at);
                    }
                    // An unsigned value is its own absolute value: `abs[T: Num]` admits every
                    // unsigned type (17.2), and `abs(x)` of one is `x`, as in Julia, Haskell's
                    // `Word` and NumPy (#2946).
                    ("abs", Ty::Fixed(f)) if f.starts_with('u') => return Ok((Rhs::Atom(a), t)),
                    ("str", _) => {
                        // Written as a call, not as the f-string that lowers to the same `show`.
                        if !matches!(t, Ty::Str) {
                            self.mark_call(at, yan_surface::Mark::Function);
                        }
                        return Ok((Rhs::Atom(self.show(a, &t, at)), Ty::Str));
                    }
                    _ => {
                        self.err(
                            "E201",
                            xs[0].span,
                            yan_diag::message(
                                "E201.does_take",
                                &[("n", n), ("t", &self.ty_text(&t).to_string())],
                            ),
                        );
                        if matches!(n, "int" | "bigint" | "float" | "abs") {
                            self.str_index_int_note(&t, &Ty::Int);
                        }
                        return Ok(err);
                    }
                };
                Ok((Rhs::Call(call(path, targs, vec![let_arg(a)], at)), ret))
            }
            "min" | "max" => {
                let Some(xs) = self.positional(args, 2, n, at)? else {
                    return Ok(err);
                };
                let (a, t) = self.atom(xs[0], None)?;
                let (b, u) = self.atom(xs[1], Some(&t))?;
                self.expect(&u, &t, xs[1].span);
                let path = format!("std.prelude.{n}");
                Ok((
                    Rhs::Call(call(
                        &path,
                        vec![t.targ()],
                        vec![let_arg(a), let_arg(b)],
                        at,
                    )),
                    t,
                ))
            }
            // The total order of `TotalOrd` (7.7, RFC 0169 D3): -1, 0 or 1.
            "total_cmp" => {
                let Some(xs) = self.positional(args, 2, n, at)? else {
                    return Ok(err);
                };
                let (a, t) = self.atom(xs[0], None)?;
                let (b, u) = self.atom(xs[1], Some(&t))?;
                self.expect(&u, &t, xs[1].span);
                if !self.implements(&t, "TotalOrd") {
                    self.err(
                        "E221",
                        at,
                        yan_diag::message(
                            "E221",
                            &[("t", &self.ty_text(&t).to_string()), ("b", "TotalOrd")],
                        ),
                    );
                    return Ok(err);
                }
                let c = call(
                    "std.prelude.total_cmp",
                    vec![t.targ()],
                    vec![let_arg(a), let_arg(b)],
                    at,
                );
                Ok((Rhs::Call(c), Ty::Int))
            }
            "pow" => {
                let Some(xs) = self.positional(args, 2, n, at)? else {
                    return Ok(err);
                };
                let r = self.arith("**", xs[0], xs[1], at, want)?;
                if matches!(r.0, Rhs::Call(_)) {
                    self.mark_call(at, yan_surface::Mark::Prelude);
                }
                Ok(r)
            }
            // `(a // b, a % b)`, each operand evaluated once (R801).
            "divmod" => {
                let Some(xs) = self.positional(args, 2, n, at)? else {
                    return Ok(err);
                };
                let a = self.reusable(xs[0])?;
                let b = self.reusable(xs[1])?;
                if let Some(r) = self.floored_divmod(&a, &b, at)? {
                    return Ok(r);
                }
                let ex = |kind| j::Expr {
                    kind,
                    span: at,
                    paren: false,
                };
                let op = |o| {
                    ex(j::ExprKind::Binary(
                        o,
                        Box::new(a.clone()),
                        Box::new(b.clone()),
                    ))
                };
                self.cx.marks.push(crate::marks::Pending {
                    span: at,
                    kind: crate::marks::Kind::Stmt,
                    call: None,
                    mark: yan_surface::Mark::Prelude,
                });
                self.rhs(&ex(j::ExprKind::Tuple(vec![op("//"), op("%")])), want)
            }
            // The free form of `io.print` and `io.eprint` (R655), which prints as written (R420).
            "print" | "eprint" => {
                let (r, t, _) = self.cap_call("io", n, at, args, at)?;
                self.mark_call(at, yan_surface::Mark::Function);
                Ok((r, t))
            }
            "evolve" => {
                let Some(first) = args.first().filter(|a| a.name.is_none()) else {
                    self.err(
                        "E202",
                        at,
                        yan_diag::message("E202.evolve_takes_record", &[]),
                    );
                    return Ok(err);
                };
                let j::ArgKind::Expr(c) = &first.kind else {
                    return unsupported(yan_diag::message("E017.evolve_reference", &[]));
                };
                let (p, t) = self.place(c)?;
                let Ty::Data(r) = &t else {
                    self.err(
                        "E201",
                        c.span,
                        yan_diag::message(
                            "E201.evolve_takes_record",
                            &[("t", &self.ty_text(&t).to_string())],
                        ),
                    );
                    return Ok(err);
                };
                let Some(fs) = self.g.records.get(r) else {
                    self.err(
                        "E201",
                        c.span,
                        yan_diag::message(
                            "E201.evolve_takes_record",
                            &[("t", &self.ty_text(&t).to_string())],
                        ),
                    );
                    return Ok(err);
                };
                let fs: Vec<(String, Ty)> =
                    fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
                let v = self.fresh("t");
                self.bind(&v, true, &t, Rhs::Copy(p), at, at);
                for a in &args[1..] {
                    let (Some(name), j::ArgKind::Expr(e)) = (&a.name, &a.kind) else {
                        self.err(
                            "E202",
                            a.span,
                            yan_diag::message("E202.evolve_takes_fields", &[]),
                        );
                        continue;
                    };
                    let Some((_, ft)) = fs.iter().find(|(f, _)| f == name) else {
                        let names = fs.iter().map(|(f, _)| f.as_str());
                        let msg = yan_diag::message(
                            "builtin.field",
                            &[("r", &r.to_string()), ("name", &name.to_string())],
                        );
                        self.err_near("E203", a.span, msg, name, names);
                        continue;
                    };
                    self.name_field(r, name, a.span);
                    let (x, xt) = self.atom(e, Some(ft))?;
                    if self.bits_record(&t).is_some() {
                        let place = Place {
                            root: v.clone(),
                            root_span: at,
                            projs: Vec::new(),
                        };
                        self.bits_write((place, r), (name, a.span), (Rhs::Atom(x), &xt), e.span)?;
                        continue;
                    }
                    self.expect(&xt, ft, e.span);
                    self.implicit_copy(&x, &xt, e.span);
                    self.emit(
                        StmtKind::Assign {
                            moved: Vec::new(),
                            place: Place {
                                root: v.clone(),
                                root_span: at,
                                projs: vec![Proj::Field(name.clone(), a.span)],
                            },
                            rhs: Rhs::Atom(x),
                            rhs_span: e.span,
                        },
                        a.span,
                    );
                }
                Ok((Rhs::Atom(Atom::Name(v, at)), t))
            }
            "Ok" | "Err" | "Some" => {
                let Some(xs) = self.positional(args, 1, n, at)? else {
                    return Ok(err);
                };
                // No expectation (a generic parameter's `Option[T]` is none): the argument says.
                if n == "Some" && want.is_none() {
                    let (a, t) = self.atom(xs[0], None)?;
                    self.moved_into(&a, &t, xs[0].span);
                    return Ok((
                        Rhs::Ctor(y::Ctor::Named {
                            path: vec![n.to_owned()],
                            targs: Vec::new(),
                            fields: vec![("value".to_owned(), a)],
                        }),
                        Ty::Option(Box::new(t)),
                    ));
                }
                let (field, inner) = match (n, want) {
                    ("Ok", Some(Ty::Result(t, _))) => ("value", (**t).clone()),
                    ("Err", Some(Ty::Result(_, e))) => ("error", (**e).clone()),
                    ("Some", Some(Ty::Option(t))) => ("value", (**t).clone()),
                    _ => {
                        return unsupported(yan_diag::message(
                            "E017.without_expected_type",
                            &[("n", n)],
                        ));
                    }
                };
                let (a, t) = self.atom(xs[0], Some(&inner))?;
                self.expect(&t, &inner, xs[0].span);
                self.moved_into(&a, &t, xs[0].span);
                Ok((
                    Rhs::Ctor(y::Ctor::Named {
                        path: vec![n.to_owned()],
                        targs: Vec::new(),
                        fields: vec![(field.to_owned(), a)],
                    }),
                    want.cloned().expect("matched above"),
                ))
            }
            "range" => {
                let n = args.len();
                if !(1..=2).contains(&n) {
                    self.err(
                        "E202",
                        at,
                        yan_diag::message("E202.range_takes_arguments", &[("n", &n.to_string())]),
                    );
                    return Ok(err);
                }
                let Some(xs) = self.positional(args, n, "range", at)? else {
                    return Ok(err);
                };
                // `range(start, stop: int | None = None)`: a `stop` given is `Some` of it, as
                // the declaration types it (#3966).
                let mut out = Vec::new();
                for (i, x) in xs.into_iter().enumerate() {
                    let (a, t) = self.atom(x, Some(&Ty::Int))?;
                    self.expect(&t, &Ty::Int, x.span);
                    let a = if i == 1 {
                        self.atom_of(
                            Rhs::Atom(a),
                            t,
                            Some(&Ty::Option(Box::new(Ty::Int))),
                            x.span,
                        )?
                        .0
                    } else {
                        a
                    };
                    out.push(let_arg(a));
                }
                let c = call("std.prelude.range", vec![], out, at);
                Ok((Rhs::Call(c), Ty::List(Box::new(Ty::Int))))
            }
            "deque" | "heap" | "sorted_dict" | "sorted_set" => self.collection(n, args, at, want),
            "Max" => {
                let Some(xs) = self.positional(args, 1, n, at)? else {
                    return Ok(err);
                };
                let (a, t) = self.atom(xs[0], None)?;
                // `Max[T]` joins by `Ord` (9.3); a float has only `TotalOrd` (RFC 0169 D8).
                if !self.implements(&t, "Ord") {
                    self.err(
                        "E221",
                        at,
                        yan_diag::message(
                            "E221",
                            &[("t", &self.ty_text(&t).to_string()), ("b", "Ord")],
                        ),
                    );
                    return Ok(err);
                }
                let c = call("std.lattice.max_of", vec![t.targ()], vec![sink_arg(a)], at);
                Ok((Rhs::Call(c), Ty::Coll("Max", vec![t])))
            }
            "Arena" => {
                if self.positional(args, 0, n, at)?.is_none() {
                    return Ok(err);
                }
                let c = call("std.arena.Arena", vec![], Vec::new(), at);
                Ok((Rhs::Call(c), Ty::Coll("Arena", Vec::new())))
            }
            "Secret" => {
                let Some(xs) = self.positional(args, 1, n, at)? else {
                    return Ok(err);
                };
                let inner = match want {
                    Some(Ty::Coll("Secret", ts)) => ts.first().cloned(),
                    _ => None,
                };
                let (a, t) = self.atom(xs[0], inner.as_ref())?;
                let c = call("std.prelude.Secret", vec![t.targ()], vec![sink_arg(a)], at);
                Ok((Rhs::Call(c), Ty::Coll("Secret", vec![t])))
            }
            "dict" | "set" | "enumerate" | "zip" | "reversed" | "hash" | "repr" | "atan2"
            | "hypot" => unsupported(yan_diag::message("E017.message_5", &[("n", n)])),
            // `seeded(state)` restores a `RandState` (R823); `seeded(seed, ...)` is below.
            "seeded"
                if let [
                    j::Arg {
                        name: None,
                        kind: j::ArgKind::Expr(e),
                        ..
                    },
                ] = args
                    && self
                        .probe(e)
                        .is_some_and(|t| self.g.is_std(&t, "RandState")) =>
            {
                let path = "std.test.seeded_state";
                let p = crate::stdlib::decl(path)
                    .and_then(|d| d.plain(&self.g.std_shadow))
                    .expect("std.test declares `seeded_state`");
                let (r, t, _) = self.std_call(path, p, Vec::new(), args, n, at)?;
                Ok((r, t))
            }
            // std.test is in scope without an import (assumption A7).
            _ if crate::stdlib::decl(&format!("std.test.{n}"))
                .is_some_and(|d| d.typed_at_call()) =>
            {
                let (r, t, _) = self.user_call(&format!("std.test.{n}"), None, args, at)?;
                Ok((r, t))
            }
            // A handler constructor is chosen by the capability it is bound to, so `sim` in
            // `with cluster = sim(n, seed)` is `std.sim.sim`, not the fault handler (R417).
            _ if let Some((path, mut p)) = ["prelude", "test", "sim", "sched"]
                .iter()
                .filter_map(|m| {
                    let path = format!("std.{m}.{n}");
                    let p = crate::stdlib::decl(&path)?.plain(&self.g.std_shadow)?;
                    Some((path, p))
                })
                .filter(|(path, p)| {
                    !path.starts_with("std.sim.") || want.is_some_and(|w| *w == p.ret)
                })
                .min_by_key(|(_, p)| want.is_none_or(|w| *w != p.ret)) =>
            {
                if p.fail.is_some() {
                    return unsupported(yan_diag::message(
                        "E017.std_function_fail",
                        &[("path", &path.to_string())],
                    ));
                }
                // `replay` returns the handler of the capability its `with` binds (7.6).
                if path == "std.test.replay"
                    && let Some(Ty::Data(g)) = want
                    && crate::stdlib::STD.caps.contains(g)
                {
                    p.ret = Ty::Data(g.clone());
                }
                self.civil_literal(n, args, at);
                let named;
                let mut handles = Vec::new();
                let args = if let Some((which, key)) = match path.as_str() {
                    "std.test.replay" => {
                        Some((super::replay::Handles::Live, "E201.live_takes_capability"))
                    }
                    "std.test.record" => Some((
                        super::replay::Handles::Record,
                        "E201.record_takes_capability",
                    )),
                    _ => None,
                } {
                    let bad;
                    (named, bad) = super::replay::handles_as_names(args, which, |n| {
                        let c = self.capability_named(n, which);
                        if let (Some(c), super::replay::Handles::Record) = (&c, which) {
                            handles.push((n.to_owned(), c.clone()));
                        }
                        c
                    });
                    for at in bad {
                        self.err("E201", at, yan_diag::message(key, &[]));
                    }
                    &named[..]
                } else {
                    args
                };
                // A method of a std.test type written free, `trace(r)`, prints as written (R420).
                if path.starts_with("std.test.")
                    && crate::stdlib::decl(&path).is_some_and(|d| {
                        matches!(d.def.params.first(), Some(j::Param::Value { name, .. }) if name == "self")
                    })
                {
                    self.mark_call(at, yan_surface::Mark::Function);
                }
                let (r, t, _) = self.std_call(&path, p, Vec::new(), args, n, at)?;
                if handles.is_empty() {
                    return Ok((r, t));
                }
                let rec = self.tmp(&t, r, at);
                self.record_through(&rec, &handles, at)?;
                Ok((Rhs::Atom(rec), t))
            }
            _ if let Some(r) = self.lenient_free(n, args, at, want)? => Ok(r),
            _ if let Some(r) = self.lenient_py(n, args, at, want)? => Ok(r),
            _ => {
                let mut names: Vec<&str> = self.g.fns.keys().map(String::as_str).collect();
                names.extend(BUILTINS);
                names.extend(crate::stdlib::members("prelude"));
                names.extend(crate::stdlib::members("test"));
                self.err_near(
                    "E200",
                    at,
                    yan_diag::message("E200.find_function_2", &[("n", n)]),
                    n,
                    names,
                );
                for a in args {
                    if let j::ArgKind::Expr(e) | j::ArgKind::Ref(e) = &a.kind {
                        self.atom(e, None)?;
                    }
                }
                Ok(err)
            }
        }
    }
}
