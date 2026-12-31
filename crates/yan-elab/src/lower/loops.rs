use super::*;

/// A loop's `invariant` and `decreases` clauses, as Yan Core checks them at its head (R1454,
/// R1455).
pub(super) type Clauses = (Vec<y::Expr>, Vec<y::Expr>);

impl Lower<'_, '_, '_> {
    /// The clauses of `cs`, read where the loop starts, before any `target` of a `for` is bound.
    /// An `invariant` on ghost values is a proof obligation only (8.7).
    pub(super) fn loop_clauses(&mut self, cs: &[j::LoopContract], target: &[String]) -> R<Clauses> {
        let mut clauses = Clauses::default();
        for c in cs {
            let (j::LoopContract::Invariant(e) | j::LoopContract::Decreases(e)) = c;
            let mut reads_target = false;
            super::walk(e, &mut |x| {
                reads_target |= matches!(&x.kind, j::ExprKind::Name(n) if target.contains(n))
            });
            if reads_target {
                return unsupported(yan_diag::message("E017.loop_contract_reads_target", &[]));
            }
            match c {
                j::LoopContract::Invariant(_) if self.ghostly(e) => {}
                j::LoopContract::Invariant(_) => {
                    let boolean = matches!(e.kind, j::ExprKind::Compare(..))
                        || self.pure_atom(e).is_some_and(|(_, t)| t == Ty::Bool);
                    match self.pure(e)? {
                        Some(x) if boolean => clauses.0.push(x),
                        _ => return unsupported(yan_diag::message("E017.loop_invariant_one", &[])),
                    }
                }
                j::LoopContract::Decreases(_) => match self.pure(e)? {
                    Some(x) => clauses.1.push(x),
                    None => {
                        return unsupported(yan_diag::message("E017.decreases_measure_one", &[]));
                    }
                },
            }
        }
        Ok(clauses)
    }

    /// `for` over an `iter[T]`: pull until it is done (R515).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn for_iter(
        &mut self,
        label: String,
        name: Option<&str>,
        target: &[String],
        it: Atom,
        e: Ty,
        span: Span,
        at: Span,
        clauses: Clauses,
        body: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<()> {
        // The loop pulls `it` by `done`, a call that takes the failing closures it holds; no
        // handler can be written on it, so their failure passes up (R1173).
        if let Atom::Name(n, _) = &it
            && let Some(f) = self.failing.get_mut(n)
        {
            f.passed = true;
            self.passes_failing = Some(f.clone());
            self.unhandled();
        }
        self.loops.push((label.clone(), name.map(str::to_owned)));
        let b = self.block_with(|l| {
            let done = call(
                "std.iter.ops.done",
                vec![e.targ()],
                vec![let_arg(it.clone())],
                at,
            );
            let done = l.tmp(&Ty::Bool, Rhs::Call(done), at);
            let brk = y::Stmt {
                kind: StmtKind::Break {
                    label: label.clone(),
                    value: None,
                },
                span: at,
            };
            l.emit(
                StmtKind::If {
                    cond: done,
                    then: y::Block { stmts: vec![brk] },
                    els: None,
                },
                at,
            );
            let cur = call(
                "std.iter.ops.current",
                vec![e.targ()],
                vec![let_arg(it)],
                at,
            );
            l.bind_target(target, &e, Rhs::Call(cur), at, span);
            body(l)
        });
        self.loops.pop();
        let body = b?;
        self.emit(
            StmtKind::Loop {
                label,
                invariants: clauses.0,
                decreases: clauses.1,
                body,
            },
            at,
        );
        Ok(())
    }

    pub(super) fn for_(
        &mut self,
        name: Option<&str>,
        target: &[String],
        iter: &j::Expr,
        at: Span,
        clauses: Clauses,
        body: impl FnOnce(&mut Self) -> R<()>,
    ) -> R<()> {
        let label = self.label();
        let i = self.fresh("i");
        let one = Atom::Lit(Literal::Int("1".into()), at);
        let is_range = matches!(&iter.kind, j::ExprKind::Call(f, _)
            if matches!(&f.kind, j::ExprKind::Name(n) if n == "range" && !self.locals.contains_key(n)));
        // `src` is the list and its element type; `None` iterates the counter itself.
        let mut descending = false;
        let (src, stop, step) = if is_range {
            let j::ExprKind::Call(_, args) = &iter.kind else {
                unreachable!("matched above")
            };
            let mut xs = Vec::new();
            for a in args {
                let (j::ArgKind::Expr(e), None) = (&a.kind, &a.name) else {
                    return unsupported(yan_diag::message("E017.range_keyword_reference", &[]));
                };
                let (x, t) = self.atom(e, Some(&Ty::Int))?;
                self.expect(&t, &Ty::Int, e.span);
                xs.push(x);
            }
            let zero = Atom::Lit(Literal::Int("0".into()), at);
            let (start, stop, step) = match xs.len() {
                1 => (zero, xs.remove(0), one.clone()),
                2 => {
                    let stop = xs.remove(1);
                    (xs.remove(0), stop, one.clone())
                }
                3 if matches!(&xs[2], Atom::Lit(Literal::Int(s), _) if s != "0") => {
                    descending =
                        matches!(&xs[2], Atom::Lit(Literal::Int(s), _) if s.starts_with('-'));
                    let step = xs.remove(2);
                    let stop = xs.remove(1);
                    (xs.remove(0), stop, step)
                }
                3 => return unsupported(yan_diag::message("E017.range_step_nonzero", &[])),
                _ => {
                    self.err(
                        "E202",
                        iter.span,
                        yan_diag::message("E202.range_takes_arguments_2", &[]),
                    );
                    return Ok(());
                }
            };
            // A written `0` start gets its own span, which the `Explicit` mark joins.
            let written = match (&start, args.len()) {
                (Atom::Lit(Literal::Int(z), sp), 2) if z == "0" => Some(*sp),
                _ => None,
            };
            if let Some(sp) = written {
                self.cx.marks.push(crate::marks::Pending {
                    span: sp,
                    kind: crate::marks::Kind::Stmt,
                    call: None,
                    mark: yan_surface::Mark::Explicit,
                });
            }
            self.bind(
                &i,
                true,
                &Ty::Int,
                Rhs::Atom(start),
                written.unwrap_or(at),
                at,
            );
            (None, stop, step)
        } else {
            let (xs, t) = self.atom(iter, None)?;
            // A `StrView` iterates the chars of its `str`.
            let (mut xs, t) = self.str_of_view(&Ty::Str, xs, t, iter.span);
            if let Ty::Coll("iter", ts) = &t {
                let e = ts[0].clone();
                return self.for_iter(label, name, target, xs, e, iter.span, at, clauses, body);
            }
            let mut len_path = "std.list.len".to_owned();
            let e = match &t {
                Ty::List(e) => (**e).clone(),
                // A view iterates its elements in place, by index (4.5).
                Ty::View(e) => {
                    len_path = "std.slices.len".to_owned();
                    (**e).clone()
                }
                Ty::MutView(e) => {
                    len_path = "std.mut_slices.len".to_owned();
                    (**e).clone()
                }
                Ty::Coll("heap", _) => {
                    self.err(
                        "E201",
                        iter.span,
                        yan_diag::message("E201.heap_iterable_use", &[]),
                    );
                    return Ok(());
                }
                // Keys in ascending order, as a list.
                Ty::Coll("sorted_dict", ts) => {
                    let keys = call(
                        "std.collections.sorted_dict.keys",
                        coll_targs(&t),
                        vec![let_arg(xs)],
                        at,
                    );
                    xs = self.tmp(&Ty::List(Box::new(ts[0].clone())), Rhs::Call(keys), at);
                    ts[0].clone()
                }
                Ty::Coll("bytes" | "bytearray", _) => {
                    len_path = format!("std.{}.len", t.module().expect("a collection"));
                    Ty::Fixed("u8")
                }
                Ty::Coll(_, ts) => {
                    len_path = format!("std.{}.len", t.module().expect("a collection"));
                    ts[0].clone()
                }
                Ty::Str if self.cx.strict => {
                    let s = self.cx.text(crate::accuracy::extent(iter, self.cx));
                    self.err(
                        "E504",
                        iter.span,
                        yan_diag::message("E504.str_iterable_use", &[("s", s)]),
                    );
                    return Ok(());
                }
                Ty::Str => {
                    let item = self.item.clone();
                    self.cx.note(
                        "N21",
                        iter.span,
                        &item,
                        yan_diag::message("N21.c_s_normalized", &[]),
                    );
                    let chars = call("std.text.chars", vec![], vec![let_arg(xs)], at);
                    let it = Ty::Coll("iter", vec![Ty::Char]);
                    let it = self.tmp(&it, Rhs::Call(chars), at);
                    return self.for_iter(
                        label,
                        name,
                        target,
                        it,
                        Ty::Char,
                        iter.span,
                        at,
                        clauses,
                        body,
                    );
                }
                // A set iterates in insertion order (17.3).
                Ty::Set(e) => {
                    let e = (**e).clone();
                    let get = call("std.set.iter", vec![e.targ()], vec![let_arg(xs)], at);
                    // The `.iter()` is elaboration's, so raise prints `for x in s` (R565).
                    self.cx
                        .origins
                        .push((at, yan_surface::Inserted::Conversion));
                    let it = self.tmp(&Ty::Coll("iter", vec![e.clone()]), Rhs::Call(get), at);
                    return self.for_iter(label, name, target, it, e, iter.span, at, clauses, body);
                }
                // A tuple of one type iterates as a list of its elements (R810).
                Ty::Tuple(ts) if tuple_seq::one_type(&t).is_some() => {
                    let et = ts[0].clone();
                    xs = self.tuple_list(xs, ts.len(), &et, at);
                    et
                }
                Ty::Tuple(_) => {
                    self.err(
                        "E201",
                        iter.span,
                        yan_diag::message(
                            "E201.elements_different_types",
                            &[("t", &self.ty_text(&t).to_string())],
                        ),
                    );
                    return Ok(());
                }
                Ty::Err => return Ok(()),
                t => {
                    return unsupported(yan_diag::message(
                        "E017.iterating",
                        &[("t", &self.ty_text(t).to_string())],
                    ));
                }
            };
            let zero = Atom::Lit(Literal::Int("0".into()), at);
            self.bind(&i, true, &Ty::Int, Rhs::Atom(zero), at, at);
            let len_targs = if matches!(t, Ty::Coll("bytes" | "bytearray", _)) {
                Vec::new()
            } else {
                vec![e.targ()]
            };
            let len = call(&len_path, len_targs, vec![let_arg(xs.clone())], at);
            let n = self.tmp(&Ty::Int, Rhs::Call(len), at);
            (Some((xs, e)), n, one)
        };
        self.loops.push((label.clone(), name.map(str::to_owned)));
        let b = self.block_with(|l| {
            let ge = call(
                if descending { "le_i64" } else { "ge_i64" },
                vec![],
                vec![let_arg(Atom::Name(i.clone(), at)), let_arg(stop)],
                at,
            );
            let done = l.tmp(&Ty::Bool, Rhs::Call(ge), at);
            let brk = y::Stmt {
                kind: StmtKind::Break {
                    label: label.clone(),
                    value: None,
                },
                span: at,
            };
            l.emit(
                StmtKind::If {
                    cond: done,
                    then: y::Block { stmts: vec![brk] },
                    els: None,
                },
                at,
            );
            let (cur, ty) = match src {
                None => (Rhs::Atom(Atom::Name(i.clone(), at)), Ty::Int),
                Some((Atom::Name(xs, sp), e)) => (
                    Rhs::Proj(Place {
                        root: xs,
                        root_span: sp,
                        projs: vec![Proj::Index(Atom::Name(i.clone(), at))],
                    }),
                    e,
                ),
                Some(_) => return unsupported(yan_diag::message("E017.iterating_literal", &[])),
            };
            l.bind_target(target, &ty, cur, at, iter.span);
            let next = call(
                "add_checked_i64",
                vec![],
                vec![let_arg(Atom::Name(i.clone(), at)), let_arg(step)],
                at,
            );
            l.emit(
                StmtKind::Assign {
                    moved: Vec::new(),
                    place: Place {
                        root: i.clone(),
                        root_span: at,
                        projs: Vec::new(),
                    },
                    rhs: Rhs::Call(next),
                    rhs_span: at,
                },
                at,
            );
            body(l)
        });
        self.loops.pop();
        let body = b?;
        self.emit(
            StmtKind::Loop {
                label,
                invariants: clauses.0,
                decreases: clauses.1,
                body,
            },
            at,
        );
        Ok(())
    }

    /// A comprehension over `target` takes `a`, the value of `e`, as `append(e)` in a loop does
    /// (4.2 rule 3). Each round binds the target anew, so its name is used again only where it
    /// views an element that the list keeps. One of several names that share an element is a part
    /// of it, and taking that is E401 at the list's next read (R1086).
    fn taken_by_comp(&mut self, a: &Atom, t: &Ty, e: &j::Expr, target: &[String]) {
        let own = match a {
            Atom::Name(n, _) => {
                target.contains(n) && (target.len() > 1 || self.element_view(n).is_none())
            }
            _ => false,
        };
        if !own {
            self.implicit_copy(a, t, e.span);
        }
        self.sink_escape(e);
    }

    /// A loop that fills a fresh collection. Its element type is known only once the element
    /// is lowered inside the loop, so the collection's `let` is patched afterwards.
    /// A `par` comprehension is a call on the `sched` handler instead (`par_map.rs`).
    pub(super) fn comprehension(&mut self, e: &j::Expr, want: Option<&Ty>) -> R<(Rhs, Ty)> {
        if let j::ExprKind::Comp { par: Some(_), .. } = &e.kind {
            return self.par_comprehension(e, want);
        }
        let j::ExprKind::Comp {
            kind,
            elem,
            value,
            target,
            iter,
            cond,
            ..
        } = &e.kind
        else {
            unreachable!("called on a comprehension")
        };
        let (kind, value, cond, at) = (*kind, value.as_deref(), cond.as_deref(), e.span);
        let elem_want = match (kind, want) {
            (j::CompKind::List, Some(Ty::List(t))) | (j::CompKind::Set, Some(Ty::Set(t))) => {
                (**t).clone()
            }
            _ => Ty::Err,
        };
        let acc = self.fresh("c");
        let new = match kind {
            j::CompKind::List => "std.list.new",
            j::CompKind::Set => "std.set.new",
            j::CompKind::Dict => "std.dict.new",
        };
        self.bind(
            &acc,
            true,
            &Ty::Err,
            Rhs::Call(call(new, vec![], vec![], at)),
            at,
            at,
        );
        let slot = self.out.len() - 1;
        self.cx.marks.push(crate::marks::Pending {
            span: at,
            kind: crate::marks::Kind::Stmt,
            call: None,
            mark: yan_surface::Mark::Comprehension,
        });
        let mut found: Option<(Ty, Option<Ty>)> = None;
        let acc_arg = Arg::Value(Conv::Inout, Atom::Name(acc.clone(), at), at);
        self.for_(None, target, iter, at, Clauses::default(), |l| {
            let mut push = |l: &mut Self| -> R<()> {
                let (x, xt) = l.atom(elem, None)?;
                let (x, xt) = l.widen_atom(x, xt, &elem_want, elem.span)?;
                let (path, mut args, mut targs) = match kind {
                    j::CompKind::List => {
                        ("std.list.append", vec![acc_arg.clone()], vec![xt.targ()])
                    }
                    j::CompKind::Set => ("std.set.add", vec![acc_arg.clone()], vec![xt.targ()]),
                    j::CompKind::Dict => {
                        ("std.dict.insert", vec![acc_arg.clone()], vec![xt.targ()])
                    }
                };
                let vt = match (kind, value) {
                    (j::CompKind::Dict, Some(v)) => {
                        let x = l.owned_key(elem, x, &xt, elem.span);
                        let (va, vt) = l.atom(v, None)?;
                        l.taken_by_comp(&va, &vt, v, target);
                        targs.push(vt.targ());
                        args.push(sink_arg(x));
                        args.push(sink_arg(va));
                        Some(vt)
                    }
                    _ => {
                        l.taken_by_comp(&x, &xt, elem, target);
                        args.push(sink_arg(x));
                        None
                    }
                };
                found = Some((xt, vt));
                l.emit(StmtKind::Rhs(Rhs::Call(call(path, targs, args, at))), at);
                Ok(())
            };
            match cond {
                None => push(l),
                Some(c) => {
                    let (ca, ct) = l.atom(c, Some(&Ty::Bool))?;
                    l.expect(&ct, &Ty::Bool, c.span);
                    let then = l.block_with(push)?;
                    l.emit(
                        StmtKind::If {
                            cond: ca,
                            then,
                            els: None,
                        },
                        at,
                    );
                    Ok(())
                }
            }
        })?;
        let ty = match (kind, found) {
            (_, None) => Ty::Err,
            (j::CompKind::List, Some((x, _))) => Ty::List(Box::new(x)),
            (j::CompKind::Set, Some((x, _))) => Ty::Set(Box::new(x)),
            (j::CompKind::Dict, Some((k, v))) => {
                Ty::Dict(Box::new(k), Box::new(v.unwrap_or(Ty::Err)))
            }
        };
        self.float_keys(&ty, at);
        let targs = match &ty {
            Ty::List(x) | Ty::Set(x) => vec![x.targ()],
            Ty::Dict(k, v) => vec![k.targ(), v.targ()],
            _ => vec![],
        };
        if let StmtKind::Let {
            ty: t,
            rhs: Rhs::Call(c),
            ..
        } = &mut self.out[slot].kind
        {
            *t = ty.core();
            c.targs = targs;
        }
        self.declare(&acc, ty.clone());
        Ok((Rhs::Atom(Atom::Name(acc, at)), ty))
    }
}
