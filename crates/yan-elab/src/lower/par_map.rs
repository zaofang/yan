//! A `par` comprehension is a call on the bound `sched` handler (3, 9.1, 9.3; RFC 0145 D3): its
//! body becomes a `par` closure passed to `std.sched.par_map`, or `par_map_concurrent` under
//! `par concurrent`, so Yan Core sees each item as a task and the one check of a `par` argument
//! applies to the body (R1292): a capture that is not Sync is E417, and so is a capture the body
//! writes, which 9.3 forbids. With a condition the closure returns an `Option` and the `None`
//! results are dropped in order; a set or dict comprehension is built from the list in order.

use super::*;

impl Lower<'_, '_, '_> {
    /// `par [elem for target in iter if cond]`, and its set and dict forms.
    pub(super) fn par_comprehension(&mut self, e: &j::Expr, want: Option<&Ty>) -> R<(Rhs, Ty)> {
        let j::ExprKind::Comp {
            kind,
            par: Some(concurrent),
            elem,
            value,
            target,
            iter,
            cond,
        } = &e.kind
        else {
            unreachable!("called on a `par` comprehension")
        };
        let (kind, at) = (*kind, e.span);
        if *concurrent && self.sched.not_concurrent {
            self.err("E708", at, yan_diag::message("E708", &[]));
        }
        let Some((xs, item)) = self.par_items(iter, at)? else {
            return Ok((Rhs::Atom(Atom::Name("None".into(), at)), Ty::Err));
        };
        let elem_want = match (kind, want) {
            (j::CompKind::List, Some(Ty::List(t))) | (j::CompKind::Set, Some(Ty::Set(t))) => {
                (**t).clone()
            }
            _ => Ty::Err,
        };
        let (f, ret) = self.par_body(
            target,
            &item,
            elem,
            value.as_deref(),
            cond.as_deref(),
            &elem_want,
            at,
        )?;
        let path = yan_core::std_call::PAR_FOR[usize::from(*concurrent)];
        let c = call(
            path,
            vec![item.targ(), ret.targ()],
            vec![let_arg(xs), let_arg(Atom::Name(f.clone(), at))],
            at,
        );
        // The closure's failure is this call's, and passes up (R1173).
        if let Some(fc) = self.failing.get_mut(&f) {
            fc.passed = true;
            self.passes_failing = Some(fc.clone());
        }
        let ys = self.tmp(&Ty::List(Box::new(ret.clone())), Rhs::Call(c), at);
        self.unhandled();
        let (ys, yt) = match (cond, &ret) {
            (Some(_), Ty::Option(u)) => {
                let u = (**u).clone();
                let keep = yan_core::std_call::PAR_FOR_KEEP;
                let keep = call(keep, vec![u.targ()], vec![sink_arg(ys)], at);
                let lt = Ty::List(Box::new(u));
                (self.tmp(&lt, Rhs::Call(keep), at), lt)
            }
            _ => (ys, Ty::List(Box::new(ret))),
        };
        if kind == j::CompKind::List {
            return Ok((Rhs::Atom(ys), yt));
        }
        // A set or dict is built from the results in input order.
        let Atom::Name(ys, _) = ys else {
            unreachable!("a call's result is bound")
        };
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        let (k, v) = (self.fresh("k"), self.fresh("v"));
        let (elem, value, target) = match kind {
            j::CompKind::Dict => (
                ex(j::ExprKind::Name(k.clone())),
                Some(Box::new(ex(j::ExprKind::Name(v.clone())))),
                vec![k, v],
            ),
            _ => (ex(j::ExprKind::Name(k.clone())), None, vec![k]),
        };
        let build = ex(j::ExprKind::Comp {
            kind,
            par: None,
            elem: Box::new(elem),
            value,
            target,
            iter: Box::new(ex(j::ExprKind::Name(ys))),
            cond: None,
        });
        self.unwritten(|l| l.comprehension(&build, want))
    }

    /// The items of a `par` comprehension as a `List` and their type: the iterable itself when
    /// it is one, else collected into one in iteration order (RFC 0145 D3). `None` after an
    /// error was reported.
    pub(super) fn par_items(&mut self, iter: &j::Expr, at: Span) -> R<Option<(Atom, Ty)>> {
        if self.is_range(iter) {
            return self.collected(iter.clone(), at);
        }
        let (xs, t) = self.atom(iter, None)?;
        self.items_of(xs, t, at)
    }

    /// The value `xs` of type `t` as a `List` and its element type: itself when it is one, else
    /// collected into one in iteration order, as a `for` iterates it. `None` after an error was
    /// reported.
    pub(super) fn items_of(&mut self, xs: Atom, t: Ty, at: Span) -> R<Option<(Atom, Ty)>> {
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        let src = match (t, xs) {
            (Ty::List(e), xs) => return Ok(Some((xs, *e))),
            (Ty::Err, _) => return Ok(None),
            // A name is iterated in place, as a `for` iterates it.
            (_, Atom::Name(n, _)) => ex(j::ExprKind::Name(n)),
            (t, xs) => {
                let n = self.fresh("xs");
                self.bind(&n, false, &t, Rhs::Atom(xs), at, at);
                ex(j::ExprKind::Name(n))
            }
        };
        self.collected(src, at)
    }

    /// The list of what `src` iterates, in iteration order.
    fn collected(&mut self, src: j::Expr, at: Span) -> R<Option<(Atom, Ty)>> {
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        let x = self.fresh("x");
        let collect = ex(j::ExprKind::Comp {
            kind: j::CompKind::List,
            par: None,
            elem: Box::new(ex(j::ExprKind::Name(x.clone()))),
            value: None,
            target: vec![x],
            iter: Box::new(src),
            cond: None,
        });
        let (r, t) = self.unwritten(|l| l.comprehension(&collect, None))?;
        let Ty::List(e) = t else {
            return Ok(None);
        };
        Ok(Some((self.tmp(&Ty::List(e.clone()), r, at), *e)))
    }

    /// Lower `body` without the comprehension marks it adds: the comprehensions it lowers are
    /// elaboration's, not written ones, so raise does not print them as such.
    fn unwritten<T>(&mut self, body: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let before = self.cx.marks.len();
        let out = body(self);
        let mut k = 0;
        self.cx.marks.retain(|m| {
            k += 1;
            k <= before
                || !(m.kind == crate::marks::Kind::Stmt
                    && m.mark == yan_surface::Mark::Comprehension)
        });
        out
    }

    /// The body of a `par` comprehension as a `par` closure of one item of type `item`, bound to
    /// a fresh local, and the closure's result type: the element, a `(key, value)` tuple for a
    /// dict, and an `Option` of either under a condition. A non-`par` callable it calls is E716
    /// (R436).
    #[allow(clippy::too_many_arguments)]
    fn par_body(
        &mut self,
        target: &[String],
        item: &Ty,
        elem: &j::Expr,
        value: Option<&j::Expr>,
        cond: Option<&j::Expr>,
        elem_want: &Ty,
        at: Span,
    ) -> R<(String, Ty)> {
        let param = match target {
            [n] => n.clone(),
            _ => self.fresh("p"),
        };
        let bound: Vec<String> = target.iter().cloned().chain([param.clone()]).collect();
        let bodies: Vec<(&[String], &j::Expr)> = [Some(elem), value, cond]
            .into_iter()
            .flatten()
            .map(|e| (bound.as_slice(), e))
            .collect();
        let captures = self.captures_of(bodies);
        let calls = self.fn_calls.len();
        let mut rt = Ty::Err;
        let (block, fail) = self.closure_block(None, |l| {
            l.declare(&param, item.clone());
            if target.len() != 1 {
                let p = Rhs::Atom(Atom::Name(param.clone(), at));
                l.bind_target(target, item, p, at, at);
            }
            let result = |l: &mut Self| -> R<(Atom, Ty)> {
                let (x, xt) = l.atom(elem, None)?;
                let (x, xt) = l.widen_atom(x, xt, elem_want, elem.span)?;
                let Some(v) = value else {
                    return Ok((x, xt));
                };
                let (va, vt) = l.atom(v, None)?;
                let tt = Ty::Tuple(vec![xt, vt]);
                let pair = Rhs::Ctor(y::Ctor::Tuple(vec![x, va]));
                Ok((l.tmp(&tt, pair, at), tt))
            };
            match cond {
                None => {
                    let (x, xt) = result(l)?;
                    rt = xt;
                    l.emit(StmtKind::Ret(x), elem.span);
                }
                Some(c) => {
                    let (ca, ct) = l.atom(c, Some(&Ty::Bool))?;
                    l.expect(&ct, &Ty::Bool, c.span);
                    let mut found = Ty::Err;
                    let then = l.block_with(|l| {
                        let (x, xt) = result(l)?;
                        let ot = Ty::Option(Box::new(xt.clone()));
                        let some = y::Ctor::Named {
                            path: vec!["Some".into()],
                            targs: Vec::new(),
                            fields: vec![("value".into(), x)],
                        };
                        let s = l.tmp(&ot, Rhs::Ctor(some), at);
                        l.emit(StmtKind::Ret(s), elem.span);
                        found = xt;
                        Ok(())
                    })?;
                    l.emit(
                        StmtKind::If {
                            cond: ca,
                            then,
                            els: None,
                        },
                        at,
                    );
                    l.emit(StmtKind::Ret(Atom::Name("None".into(), at)), at);
                    rt = Ty::Option(Box::new(found));
                }
            }
            l.unhandled();
            Ok(())
        })?;
        let f = self.par_closure(
            param,
            item,
            (block, rt.clone(), fail),
            captures,
            calls,
            elem.span,
            at,
        );
        Ok((f, rt))
    }

    /// The `par` closure of one item `param` of type `item` whose lowered body, result and
    /// failure are `body`, bound to a fresh local, which it returns: the end of both `par for`
    /// bodies, collecting and streaming (RFC 0145 D3, D4). Each call of a non-`par` callable the
    /// body made since `calls` is E716, and a capture the body writes is taken by reference.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn par_closure(
        &mut self,
        param: String,
        item: &Ty,
        (block, rt, fail): (y::Block, Ty, Option<Ty>),
        mut captures: Vec<(Conv, String, Span)>,
        calls: usize,
        span: Span,
        at: Span,
    ) -> String {
        // Items may run at once, so the body may call only `par` callables (R436).
        let made: Vec<(String, Span)> = self.fn_calls[calls..].to_vec();
        for (n, sp) in made {
            self.err(
                "E716",
                sp,
                yan_diag::message("E716.par_for_body", &[("n", &n)]),
            );
        }
        // A capture the body writes is taken by reference: no item may write outside its own
        // iteration (9.3), so the closure is neither Send nor Sync (R436, E417).
        let written = written_roots(&block);
        for (conv, n, _) in &mut captures {
            if written.contains(n) {
                *conv = Conv::Inout;
            }
        }
        let clo = y::Closure {
            once: false,
            captures,
            params: vec![y::Param::Value {
                comptime: false,
                conv: Conv::Let,
                name: param,
                ty: item.core(),
            }],
            ret: rt.core(),
            // A body that runs a task-dependent operation carries `nondet` (R1025).
            uses: yan_core::nondet::runs(&block, yan_core::nondet::Marker::Nondet)
                .then(|| y::CapSet::Names(vec!["nondet".to_owned()])),
            fail: fail.as_ref().map(Ty::core),
            body: block,
        };
        let ft = Ty::Fn(
            crate::ty::FnKind::PAR,
            vec![item.clone()],
            Box::new(rt),
            None,
            None,
        );
        let f = self.fresh("f");
        self.bind(&f, false, &ft, Rhs::Closure(Box::new(clo)), span, at);
        f
    }
}

/// The names `b` writes: assigned, or passed `inout` whole or by a part, closures in it included.
fn written_roots(b: &y::Block) -> HashSet<String> {
    let item = y::Item {
        attrs: Vec::new(),
        kind: y::ItemKind::Test(y::Test {
            path: Vec::new(),
            body: b.clone(),
        }),
        span: Span::default(),
    };
    let mut out = HashSet::new();
    yan_core::path::walk(&item, &mut |_, n| match n {
        yan_core::path::Node::Stmt(y::Stmt {
            kind: StmtKind::Assign { place, .. },
            ..
        })
        | yan_core::path::Node::Arg(y::Arg::Place(place, _)) => {
            out.insert(place.root.clone());
        }
        yan_core::path::Node::Arg(y::Arg::Value(Conv::Inout, Atom::Name(n, _), _)) => {
            out.insert(n.clone());
        }
        _ => {}
    });
    out
}
