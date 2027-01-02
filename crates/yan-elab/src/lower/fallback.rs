use super::*;

impl Lower<'_, '_, '_> {
    /// A lambda becomes a closure; its parameter types come from the expected callable type.
    /// Locals capture by copy, `var` parameters by reference and capabilities by name (4.6).
    pub(super) fn lambda(
        &mut self,
        names: &[String],
        body: &j::Expr,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty)> {
        // An optional callable parameter (`key: ... | None`) takes a lambda as its callable.
        let want = match want {
            Some(Ty::Option(f)) => Some(&**f),
            w => w,
        };
        let (par, ps, ret, typed) = match want {
            Some(Ty::Fn(par, ps, ret, typed, _))
                if ps.len() == names.len() && !ps.iter().any(has_param) =>
            {
                // A lambda is never `once` unless marked (R816): a plain one fits a `once` slot.
                let par = crate::ty::FnKind {
                    once: false,
                    ..*par
                };
                let ret = (!has_param(ret)).then(|| (**ret).clone());
                (par, ps.clone(), ret, typed.as_deref().cloned())
            }
            _ => return unsupported(yan_diag::message("E017.lambda_without_known", &[])),
        };
        let captures = self.captures_of(vec![(names, body)]);
        let mut rt = Ty::Err;
        let (block, fail) = self.closure_block(typed.as_ref(), |l| {
            for (n, t) in names.iter().zip(&ps) {
                l.declare(n, t.clone());
            }
            // A parameter hides a captured `var` parameter of the same name, which a call may
            // write.
            let captured = l.inout_captured.clone();
            l.inout_captured.retain(|n| !names.contains(n));
            let lowered = l.atom(body, ret.as_ref());
            l.inout_captured = captured;
            let (a, t) = lowered?;
            l.typed_lambdas.insert(body.span);
            if let Some(r) = &ret {
                l.expect(&t, r, body.span);
            }
            // Parameters and captures are borrowed, so returning one hands back a copy.
            let a = match &a {
                Atom::Name(x, sp)
                    if !t.is_copy()
                        && (names.contains(x) || captures.iter().any(|(_, m, _)| m == x)) =>
                {
                    let place = Place {
                        root: x.clone(),
                        root_span: *sp,
                        projs: Vec::new(),
                    };
                    // Elaboration's copy, not the author's: raise removes it (R565).
                    l.cx.origins.push((body.span, yan_surface::Inserted::Copy));
                    l.tmp(&t, Rhs::Copy(place), body.span)
                }
                _ => a,
            };
            rt = ret.clone().unwrap_or(t);
            l.emit(StmtKind::Ret(a), body.span);
            l.unhandled();
            Ok(())
        })?;
        let params = names
            .iter()
            .zip(&ps)
            .map(|(n, t)| y::Param::Value {
                comptime: false,
                conv: Conv::Let,
                name: n.clone(),
                ty: t.core(),
            })
            .collect();
        let clo = y::Closure {
            once: false,
            captures,
            params,
            ret: rt.core(),
            // A closure that runs a task-dependent operation carries `nondet`, so the callee it is
            // given to must declare it (R1025).
            uses: yan_core::nondet::runs(&block, yan_core::nondet::Marker::Nondet)
                .then(|| y::CapSet::Names(vec!["nondet".to_owned()])),
            fail: fail.as_ref().map(Ty::core),
            body: block,
        };
        // A closure literal's own `uses` is what it captures, checked where it goes (R1555).
        let ty = Ty::Fn(par, ps, Box::new(rt), typed.map(Box::new), None);
        Ok((Rhs::Closure(Box::new(clo)), ty))
    }

    /// Whether a closure captures `n` by reference: a `var` or an `inout` parameter (R1587).
    pub(super) fn by_reference(&self, n: &str) -> bool {
        let param = |p: &crate::P| p.name == n && p.conv == Conv::Inout;
        self.sig.params.iter().any(param) || self.mutable.contains(n) && self.locals.contains_key(n)
    }

    /// What a closure whose body is `bodies` captures, each body with the names it binds: a
    /// name by reference or by copy, and capabilities by name (4.6). The one scan of a closure's
    /// captures (#3482).
    pub(super) fn captures_of(
        &self,
        bodies: Vec<(&[String], &j::Expr)>,
    ) -> Vec<(Conv, String, Span)> {
        let mut captures: Vec<(Conv, String, Span)> = Vec::new();
        // A pending lambda the body names is made inside this closure, so what it captures is
        // captured here too (#3932).
        let mut bodies = bodies;
        let mut made: Vec<&str> = Vec::new();
        while let Some((bound, body)) = bodies.pop() {
            super::subexprs::free_names(bound, body, &mut |n, e| {
                if captures.iter().any(|(_, m, _)| m == n) {
                    return;
                }
                if !self.value_bound(n)
                    && let Some(super::pending::Pending { value: v, .. }) = self.pending.get(n)
                    && let j::ExprKind::Lambda(ps, b) = &v.kind
                {
                    if !made.contains(&n) {
                        made.push(n);
                        bodies.push((ps, b));
                    }
                    return;
                }
                if self.by_reference(n) {
                    captures.push((Conv::Inout, n.to_owned(), e.span));
                } else if self.locals.contains_key(n)
                    || self.sig.caps.iter().any(|c| c == n)
                    || self.handlers.iter().any(|h| h == n)
                {
                    captures.push((Conv::Let, n.to_owned(), e.span));
                }
            });
        }
        captures
    }

    /// The body of a closure, lowered by `body`, and the failure it raises (4.6): bound at a
    /// callable type with `fail` (`typed`), that type's (R1339); else, in a body that cannot
    /// fail, the members its `?` and `fail` raise; else none, as it is fail-transparent.
    pub(super) fn closure_block(
        &mut self,
        typed: Option<&Ty>,
        body: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<(y::Block, Option<Ty>)> {
        // A lambda bound at a callable type with `fail` fails with that type's failure, so it is
        // not fail-transparent: its `?` passes up into it (4.6, R1339).
        let outer_typed = match typed {
            Some(t) => Some((self.lambda_fail.replace(t.clone()), self.raised.take())),
            None => None,
        };
        let outer = (outer_typed.is_none() && self.fail_target().is_none())
            .then(|| self.raised.replace(Vec::new()));
        let block = self.block_with(body);
        let raised = match outer {
            Some(outer) => std::mem::replace(&mut self.raised, outer).unwrap_or_default(),
            None => Vec::new(),
        };
        if let Some((lambda_fail, raised)) = outer_typed {
            self.lambda_fail = lambda_fail;
            self.raised = raised;
        }
        let block = block?;
        let mut members: Vec<Ty> = Vec::new();
        for (e, _) in &raised {
            let ms = match e {
                Ty::Union(ms) => ms.as_slice(),
                e => std::slice::from_ref(e),
            };
            for m in ms {
                if !members.contains(m) {
                    members.push(m.clone());
                }
            }
        }
        let fail = match members.len() {
            0 => None,
            1 => members.pop(),
            _ => Some(Ty::Union(members)),
        };
        self.own_fail = fail.clone().zip(raised.into_iter().next());
        Ok((block, typed.cloned().or(fail)))
    }

    pub(super) fn fstr(&mut self, pieces: &[j::FPiece], at: Span) -> R<(Rhs, Ty)> {
        let lent = std::mem::take(&mut self.fstr_lent);
        // Each piece joins the accumulator as it is shown, the order of the `+` chain it equals.
        let mut acc: Option<Atom> = None;
        // The atom of a `str` value shown as it is, which `show` leaves unchanged.
        let mut shown_str = None;
        for p in pieces {
            let part = match p {
                j::FPiece::Lit(s) if s.is_empty() => continue,
                j::FPiece::Lit(s) => Atom::Lit(Literal::Str(s.clone()), at),
                j::FPiece::Expr(e, Some(spec)) => {
                    let (a, t) = self.atom(e, None)?;
                    let spec = fmtspec::Spec::parse(spec, &t)?;
                    self.spec_text(a, &t, &spec, e.span)
                }
                j::FPiece::Expr(e, None) => {
                    let (a, t) = self.atom(e, None)?;
                    if matches!(t, Ty::Str) {
                        shown_str = Some(a.span());
                    }
                    self.show(a, &t, e.span)
                }
            };
            acc = Some(match acc {
                None => part,
                Some(prev) => {
                    let c = call(
                        "std.text.concat",
                        vec![],
                        vec![let_arg(prev), let_arg(part)],
                        at,
                    );
                    self.tmp(&Ty::Str, Rhs::Call(c), at)
                }
            });
        }
        // `f"{s}"` of one `str` value lowers to the value itself; the mark keeps the f-string.
        if let ([j::FPiece::Expr(_, None)], Some(span)) = (pieces, shown_str) {
            self.cx.marks.push(crate::marks::Pending {
                span,
                kind: crate::marks::Kind::Value,
                call: None,
                mark: yan_surface::Mark::Interpolated,
            });
        }
        let acc = acc.unwrap_or(Atom::Lit(Literal::Str(String::new()), at));
        if !lent && shown_str.is_some() && pieces.len() == 1 {
            return Ok((self.shown_value(acc), Ty::Str));
        }
        Ok((Rhs::Atom(acc), Ty::Str))
    }

    /// `f"{s}"` reads `s` (R478), so where the f-string is kept and `s` is read again, or belongs
    /// to a list, it is a copy. At its last use it is `s` itself.
    fn shown_value(&mut self, s: Atom) -> Rhs {
        let Atom::Name(n, sp) = &s else {
            return Rhs::Atom(s);
        };
        let borrowed = (self.sig.params.iter()).any(|p| p.name == *n && p.conv != Conv::Sink);
        let kept = self.locals.contains_key(n)
            && !borrowed
            && (self.element_view(n).is_some()
                || !n.starts_with('_') && self.next_use(n, *sp).is_some());
        if !kept {
            return Rhs::Atom(s);
        }
        Rhs::Copy(Place {
            root: n.clone(),
            root_span: *sp,
            projs: Vec::new(),
        })
    }

    pub(super) fn show(&mut self, a: Atom, t: &Ty, at: Span) -> Atom {
        if matches!(t, Ty::Str) {
            return a;
        }
        // A `StrView` shows as the `str` of its chars.
        if matches!(t, Ty::StrView) {
            return self.str_of_view(&Ty::Str, a, Ty::StrView, at).0;
        }
        // A `MutView` shows as the `View` of its run.
        let (a, t) = self.mut_as_view(&Ty::Err, a, t.clone(), at);
        let c = call("std.fmt.show", vec![t.targ()], vec![let_arg(a)], at);
        self.tmp(&Ty::Str, Rhs::Call(c), at)
    }

    pub(super) fn fallback(
        &mut self,
        x: &j::Expr,
        fb: &j::Fallback,
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty)> {
        self.fallback_by(x, fb, at, |_| want.cloned())
    }

    /// `fallback`, its type chosen by `want` from the subject's success type, so a caller that
    /// types the fallback by its subject lowers the subject once.
    pub(super) fn fallback_by(
        &mut self,
        x: &j::Expr,
        fb: &j::Fallback,
        at: Span,
        want: impl FnOnce(&Ty) -> Option<Ty>,
    ) -> R<(Rhs, Ty)> {
        // The scrutinee, the success type, and the failure type (`None` for an optional).
        let (s, ok_ty, err_ty) = match &x.kind {
            j::ExprKind::Call(f, args) => {
                let (r, t, fail) = self.call_expr(f, args, x.span, None)?;
                match (self.handled_fail(fail), r) {
                    (Some(e), Rhs::Call(c)) => {
                        let rt = Ty::Result(Box::new(t.clone()), Box::new(e.clone()));
                        (self.tmp(&rt, Rhs::Try(c), x.span), t, Some(e))
                    }
                    (_, r) => match t {
                        Ty::Option(inner) => (
                            self.tmp(&Ty::Option(inner.clone()), r, x.span),
                            *inner,
                            None,
                        ),
                        t if self.g.is_std(&t, "Regex") && !self.cx.strict => {
                            self.lenient(
                                "N40",
                                at,
                                &yan_diag::message("N40.else_regex_compile", &[]),
                            );
                            return Ok((r, t));
                        }
                        Ty::Err => return Ok((r, Ty::Err)),
                        t => {
                            self.err(
                                "E201",
                                x.span,
                                yan_diag::message(
                                    "E201.else_optional_fallible",
                                    &[("t", &self.ty_text(&t).to_string())],
                                ),
                            );
                            return Ok((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err));
                        }
                    },
                }
            }
            _ => {
                let (a, t) = self.atom(x, None)?;
                match t {
                    Ty::Option(inner) => (a, *inner, None),
                    Ty::Err => return Ok((Rhs::Atom(a), Ty::Err)),
                    t => {
                        self.err(
                            "E201",
                            x.span,
                            yan_diag::message(
                                "E201.else_optional_fallible",
                                &[("t", &self.ty_text(&t).to_string())],
                            ),
                        );
                        return Ok((Rhs::Atom(a), Ty::Err));
                    }
                }
            }
        };
        if err_ty
            .as_ref()
            .is_some_and(|e| self.g.fails_std(e, "Cancelled"))
            && !matches!(
                fb,
                j::Fallback::Fail(_) | j::Fallback::Bind(..) | j::Fallback::Block(Some(_), _)
            )
        {
            self.discards_cancelled(x.span);
        }
        let want = want(&ok_ty).unwrap_or_else(|| ok_ty.clone());
        let fb = fb.clone();
        let (v, t) = self.join(at, |l, k| {
            let ok = l.fresh("o");
            let ok_pat = y::Pat::Ctor {
                path: vec![if err_ty.is_some() { "Ok" } else { "Some" }.into()],
                fields: Some((vec![("value".into(), y::Pat::Bind(ok.clone()))], false)),
            };
            let ok_block = l.block_with(|l| {
                l.declare(&ok, ok_ty.clone());
                let (r, t) = l.inject(
                    Rhs::Atom(Atom::Name(ok.clone(), at)),
                    ok_ty.clone(),
                    Some(&want),
                    at,
                );
                l.expect(&t, &want, x.span);
                let a = l.tmp(&t, r, at);
                l.jump(k, a, at);
                Ok(())
            })?;
            let (err_name, err_pat) = match (&fb, &err_ty) {
                (j::Fallback::Bind(n, _) | j::Fallback::Block(Some(n), _), Some(_)) => (
                    Some(n.clone()),
                    y::Pat::Ctor {
                        path: vec!["Err".into()],
                        fields: Some((vec![("error".into(), y::Pat::Bind(n.clone()))], false)),
                    },
                ),
                (_, Some(_)) => (
                    None,
                    y::Pat::Ctor {
                        path: vec!["Err".into()],
                        fields: Some((vec![("error".into(), y::Pat::Wild)], false)),
                    },
                ),
                (_, None) => (None, y::Pat::Bind("None".into())),
            };
            let err_block = l.block_with(|l| {
                if let (Some(n), Some(e)) = (&err_name, &err_ty) {
                    l.declare(n, e.clone());
                }
                match &fb {
                    j::Fallback::Value(h) | j::Fallback::Bind(_, h) => {
                        let (a, t) = l.atom(h, Some(&want))?;
                        l.expect(&t, &want, h.span);
                        l.moved_into(&a, &t, h.span);
                        l.jump(k, a, h.span);
                    }
                    j::Fallback::Return(e) => l.stmt(&j::Stmt {
                        kind: j::StmtKind::Return(e.clone()),
                        span: at,
                    })?,
                    j::Fallback::Fail(e) => l.stmt(&j::Stmt {
                        kind: j::StmtKind::Fail(e.clone()),
                        span: at,
                    })?,
                    j::Fallback::Break => l.stmt(&j::Stmt {
                        kind: j::StmtKind::Break,
                        span: at,
                    })?,
                    j::Fallback::Continue => l.stmt(&j::Stmt {
                        kind: j::StmtKind::Continue,
                        span: at,
                    })?,
                    j::Fallback::Block(_, stmts) => {
                        let exits = matches!(
                            stmts.last().map(|s| &s.kind),
                            Some(
                                j::StmtKind::Return(_)
                                    | j::StmtKind::Fail(_)
                                    | j::StmtKind::Become(_)
                                    | j::StmtKind::Unreachable
                                    | j::StmtKind::Break
                                    | j::StmtKind::Continue
                                    | j::StmtKind::BreakTo(_)
                                    | j::StmtKind::ContinueTo(_)
                            )
                        );
                        if !exits {
                            return unsupported(yan_diag::message("E017.fallback_block_does", &[]));
                        }
                        l.stmts(stmts)?;
                    }
                }
                Ok(())
            })?;
            Ok((
                y::Stmt {
                    kind: StmtKind::Match {
                        scrutinee: s,
                        arms: vec![(ok_pat, ok_block), (err_pat, err_block)],
                    },
                    span: at,
                },
                want.clone(),
            ))
        })?;
        Ok((Rhs::Atom(v), t))
    }
}
