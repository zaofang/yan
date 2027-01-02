use super::subscript::Head;
use super::*;

/// A dict element a place reads out by key and stores back when the statement ends.
pub(super) struct DictPlace {
    pub(super) map: Ty,
    pub(super) root: String,
    pub(super) root_span: Span,
    pub(super) key: Atom,
    /// The type and span of a local key, which the store passes as it was read (R1449, #3838).
    pub(super) local: Option<(Ty, Span)>,
    pub(super) value: String,
}

impl Lower<'_, '_, '_> {
    pub(super) fn assign(
        &mut self,
        target: &j::Expr,
        ann: Option<&j::Type>,
        value: &j::Expr,
        at: Span,
    ) -> R<()> {
        let ann = ann.map(|t| self.g.ty(t, self.cx, at)).transpose()?;
        if let Some(t) = &ann {
            crate::tybounds::check(self.g, t, &self.sig.tparams, at, &self.item, self.cx);
        }
        let aliased = self.get_mut_alias(target);
        let target = aliased.as_ref().unwrap_or(target);
        // An annotated assignment to a bound local assigns it, as Python does: the annotation
        // names the binding's type, and another type needs a new name (14.1, R214; #3437).
        let ann = match (&target.kind, ann) {
            (j::ExprKind::Name(n), Some(a)) if self.locals.contains_key(n) => {
                let bound = self.locals[n].ty.clone();
                if a != bound && a != Ty::Err && bound != Ty::Err {
                    self.err(
                        "E201",
                        target.span,
                        yan_diag::message(
                            "E201.annotated_bound",
                            &[
                                ("n", n),
                                ("t", &self.ty_text(&bound).to_string()),
                                ("a", &self.ty_text(&a).to_string()),
                            ],
                        ),
                    );
                    return Ok(());
                }
                // The written annotation prints back (16.5 law 1).
                self.cx.marks.push(crate::marks::Pending {
                    span: target.span,
                    kind: crate::marks::Kind::Stmt,
                    call: None,
                    mark: yan_surface::Mark::Annotated,
                });
                None
            }
            (_, a) => a,
        };
        // A tuple target's group takes the mark at its head, beside `Parallel` (#2836).
        if value.paren
            && !matches!(target.kind, j::ExprKind::Tuple(_))
            && matches!(&value.kind, j::ExprKind::Tuple(vs) if vs.len() > 1)
        {
            // A tuple bound to a name or discarded is built by the statement itself; one stored
            // elsewhere (`d[k] = (a, b)`) by a statement with the tuple's span.
            let bound = matches!(&target.kind, j::ExprKind::Name(_) | j::ExprKind::Wild);
            self.cx.marks.push(crate::marks::Pending {
                span: if bound { at } else { value.span },
                kind: crate::marks::Kind::Stmt,
                call: None,
                mark: yan_surface::Mark::Parenthesized,
            });
        }
        match &target.kind {
            j::ExprKind::Tuple(ts) => {
                let mut vals = Vec::new();
                let first = self.out.len();
                match &value.kind {
                    j::ExprKind::Tuple(vs) if vs.len() == ts.len() => {
                        // R216: snapshot names too, so `a, b = b, a` swaps.
                        for (v, tg) in vs.iter().zip(ts) {
                            let (a, mut t) = self.atom(v, None)?;
                            // A name snapshotted for a view target is viewed, not moved (4.5).
                            let want = match &tg.kind {
                                j::ExprKind::Name(m) => self.locals.get(m).map(|l| l.ty.clone()),
                                j::ExprKind::Attr(..) | j::ExprKind::Index(..) => {
                                    self.ty_of_local(tg)
                                }
                                _ => None,
                            };
                            let a = match a {
                                // A discarded name is read, not snapshotted (4.2, #2694).
                                Atom::Name(..) if matches!(tg.kind, j::ExprKind::Wild) => a,
                                Atom::Name(ref x, sp) => {
                                    let n = self.fresh("t");
                                    // A name this statement assigns is overwritten, so it moves.
                                    let overwritten = !t.is_copy()
                                        && ts.iter().any(
                                            |e| matches!(&e.kind, j::ExprKind::Name(m) if m == x),
                                        );
                                    let (viewed, vt) = self.view_of(
                                        Rhs::Atom(a.clone()),
                                        t.clone(),
                                        want.as_ref(),
                                        sp,
                                    );
                                    let r = if vt != t {
                                        t = vt;
                                        viewed
                                    } else if overwritten {
                                        Rhs::Move(Place {
                                            root: x.clone(),
                                            root_span: sp,
                                            projs: Vec::new(),
                                        })
                                    } else {
                                        self.consume(Rhs::Atom(a), &t, v.span)
                                    };
                                    self.bind(&n, false, &t, r, v.span, v.span);
                                    Atom::Name(n, v.span)
                                }
                                lit => lit,
                            };
                            vals.push((a, t, v.span));
                        }
                    }
                    _ => {
                        let (a, t) = self.atom(value, None)?;
                        let Ty::Tuple(tys) = &t else {
                            if !matches!(t, Ty::Err) {
                                self.err(
                                    "E201",
                                    value.span,
                                    yan_diag::message(
                                        "E201.unpack_into_targets",
                                        &[
                                            ("t", &self.ty_text(&t).to_string()),
                                            ("ts", &ts.len().to_string()),
                                        ],
                                    ),
                                );
                            }
                            return Ok(());
                        };
                        if tys.len() != ts.len() {
                            self.err(
                                "E201",
                                value.span,
                                yan_diag::message(
                                    "E201.unpack_into_targets",
                                    &[
                                        ("t", &self.ty_text(&t).to_string()),
                                        ("ts", &ts.len().to_string()),
                                    ],
                                ),
                            );
                            return Ok(());
                        }
                        let Atom::Name(root, sp) = a else {
                            unreachable!("tuples are bound")
                        };
                        for (k, ty) in tys.iter().enumerate() {
                            let p = Rhs::Proj(Place {
                                root: root.clone(),
                                root_span: sp,
                                projs: vec![Proj::Field(format!("_{k}"), sp)],
                            });
                            let a = self.tmp(ty, p, value.span);
                            vals.push((a, ty.clone(), value.span));
                        }
                    }
                }
                let snapshots = self.out.len() > first;
                if ts.len() > 1 && matches!(value.kind, j::ExprKind::Tuple(_)) {
                    // The first statement and the last store: a group's ends (R860).
                    let head = if snapshots {
                        self.out[first].span
                    } else {
                        ts[0].span
                    };
                    for span in [head, ts[ts.len() - 1].span] {
                        self.cx.marks.push(crate::marks::Pending {
                            span,
                            kind: crate::marks::Kind::Stmt,
                            call: None,
                            mark: yan_surface::Mark::Parallel,
                        });
                    }
                    if value.paren {
                        self.cx.marks.push(crate::marks::Pending {
                            span: head,
                            kind: crate::marks::Kind::Stmt,
                            call: None,
                            mark: yan_surface::Mark::Parenthesized,
                        });
                    }
                }
                for (t, (a, ty, sp)) in ts.iter().zip(vals) {
                    self.store(t, None, Rhs::Atom(a), ty, sp)?;
                }
                Ok(())
            }
            j::ExprKind::Name(n) => {
                let mut want = ann
                    .clone()
                    .or_else(|| self.locals.get(n).map(|l| l.ty.clone()));
                if want.is_none() && is_empty_literal(value) {
                    let known = self.hints.borrow().get(&value.span).cloned();
                    if known.is_none() {
                        self.open.insert(n.clone(), value.span);
                    }
                    want = known;
                }
                // Captures are copied at creation, so creating the closure at its first call is
                // the same only when nothing it captures is reassigned.
                if let (None, j::ExprKind::Lambda(ps, body)) = (&want, &value.kind)
                    && !self.mutable.contains(n)
                    && !self.captures_mutable(ps, body)
                {
                    self.defer(n, target, value);
                    return Ok(());
                }
                let outer = self.target.replace(n.clone());
                let r = self.rhs(value, want.as_ref());
                self.target = outer;
                let (r, t) = r?;
                if let Some(a) = &ann
                    && *a == t
                    && !self.locals.contains_key(n)
                    && self.inferred_alone(value, &t)
                {
                    let sp = self.annotation_span(target.span);
                    let item = self.item.clone();
                    self.cx.warn(
                        "W823",
                        sp,
                        &item,
                        yan_diag::message(
                            "W823",
                            &[("n", n), ("t", &self.ty_text(&t).to_string())],
                        ),
                    );
                    let colon_to_type = Span {
                        col: target.span.end_col,
                        ..sp
                    };
                    self.cx.fix(
                        Applicability::Auto,
                        &yan_diag::message("W823.fix_remove_annotation", &[]),
                        colon_to_type,
                        "",
                    );
                }
                self.store(target, ann, r, t, value.span)
            }
            _ => {
                // An element's type types a literal stored into it: `ba[0] = 66` is a `uint8`;
                // an element's or a field's, so a slice stored where a view is held is a view
                // (R1410).
                let want = match &target.kind {
                    j::ExprKind::Index(b, _) => match self.ty_of_local(b) {
                        Some(Ty::List(x)) => Some(*x),
                        Some(Ty::Coll("bytearray", _)) => Some(Ty::Fixed("u8")),
                        _ => self.ty_of_local(target),
                    },
                    j::ExprKind::Attr(..) => self.ty_of_local(target),
                    _ => None,
                };
                let (r, t) = self.rhs(value, want.as_ref())?;
                self.store(target, ann, r, t, value.span)
            }
        }
    }

    pub(super) fn store(
        &mut self,
        target: &j::Expr,
        ann: Option<Ty>,
        r: Rhs,
        t: Ty,
        at: Span,
    ) -> R<()> {
        if let Some(a) = self.unreflect(target) {
            return self.store(&a, ann, r, t, at);
        }
        // A call that lends a place stores it back before its result is stored, so
        // `p = f(&p)` leaves `p` holding the result, the later write.
        // A `Try` moves only when it lends the destination: a generated temporary would take
        // the result's inspection obligation (E311) off the destination.
        // N37 never collects a name bound to another name (R831), even once `consume` has
        // made its last read a move, so the source's kind is read before any rewrite.
        let from_name = matches!(r, Rhs::Atom(Atom::Name(..)) | Rhs::Proj(_));
        let lent = match &r {
            Rhs::Call(c) | Rhs::Propagate { call: c, .. } => self.lends(c),
            Rhs::Try(c) => written::root_name(target).is_some_and(|(n, _)| self.lends_to(c, &n)),
            _ => false,
        };
        let r = if lent {
            Rhs::Atom(self.tmp(&t, r, at))
        } else {
            r
        };
        // A list stored where a view is expected is borrowed, not consumed (4.5).
        let declared = match &target.kind {
            j::ExprKind::Name(n) if ann.is_none() => self.locals.get(n).map(|l| l.ty.clone()),
            j::ExprKind::Name(_) => ann.clone(),
            j::ExprKind::Attr(..) | j::ExprKind::Index(..) => self.ty_of_local(target),
            _ => None,
        };
        let (r, t) = self.view_of(r, t, declared.as_ref(), at);
        let r = match &target.kind {
            j::ExprKind::Name(n) => {
                // Reassigning a local from a projection moves the projection out through a
                // temporary, as a store into a field does (#2161).
                let r = match r {
                    Rhs::Proj(p)
                        if !p.projs.is_empty()
                            && !t.is_copy()
                            && ann.is_none()
                            && self.locals.contains_key(n) =>
                    {
                        let a = self.tmp(&t, Rhs::Proj(p), at);
                        self.implicit_copy(&a, &t, at);
                        Rhs::Atom(a)
                    }
                    r => r,
                };
                self.consume(r, &t, at)
            }
            // `_ = place` reads the place and moves nothing (4.2, #2694).
            j::ExprKind::Wild if is_place(&r) => r,
            _ => {
                // A projection stored into a field, element or map entry leaves through a
                // temporary, as a constructor field does, so the source is moved out (with a
                // `rest` of its root) or is E413, never stored as an alias of its root (#2161).
                let r = match r {
                    Rhs::Proj(p)
                        if !p.projs.is_empty()
                            && !t.is_copy()
                            && !matches!(target.kind, j::ExprKind::Name(_)) =>
                    {
                        Rhs::Atom(self.tmp(&t, Rhs::Proj(p), at))
                    }
                    r => r,
                };
                if let Rhs::Atom(a) = &r {
                    self.implicit_copy(a, &t, at);
                }
                r
            }
        };
        match &target.kind {
            j::ExprKind::Name(n) if ann.is_none() && self.locals.contains_key(n) => {
                // Only this binding's narrowing ends: a shadowed one is another (R962).
                let b = self.binding(n);
                self.narrow.retain(|m| m.0 != *n || m.3 != b);
                let want = self.locals[n].ty.clone();
                let (r, t) = self.widen(r, t, Some(&want), at)?;
                let (r, t) = self.inject(r, t, Some(&want), at);
                self.expect(&t, &want, at);
                self.emit(
                    StmtKind::Assign {
                        moved: Vec::new(),
                        place: Place {
                            root: n.clone(),
                            root_span: target.span,
                            projs: Vec::new(),
                        },
                        rhs: r,
                        rhs_span: at,
                    },
                    target.span,
                );
            }
            j::ExprKind::Name(n) => {
                if ann.is_some() {
                    self.cx.marks.push(crate::marks::Pending {
                        span: target.span,
                        kind: crate::marks::Kind::Stmt,
                        call: None,
                        mark: yan_surface::Mark::Annotated,
                    });
                }
                let (r, ty) = match ann {
                    Some(a) => {
                        let (r, t) = self.widen(r, t, Some(&a), at)?;
                        let (r, t) = self.inject(r, t, Some(&a), at);
                        self.expect(&t, &a, at);
                        (r, a)
                    }
                    None if matches!(t, Ty::Coll("iter", _))
                        && !self.cx.strict
                        && self.can_collect()
                        && !from_name
                        && self.n37.listed.contains(n) =>
                    {
                        self.lenient("N37", at, &yan_diag::message("N37", &[]));
                        self.collect(r, &t, at)?
                    }
                    None => (r, t),
                };
                let m = self.binds_var(n, &r, &ty);
                let r = if m { self.own_part(r, &ty, at) } else { r };
                // An unread `try` result is E311 from the checker, not W812.
                let tried = matches!(r, Rhs::Try(_));
                self.bind(n, m, &ty, r, target.span, at);
                if !tried {
                    self.bound.push((n.clone(), target.span));
                }
            }
            j::ExprKind::Index(d, k) if self.ty_of_local(d).as_ref().and_then(map_kv).is_some() => {
                let r = self.value_first(target, r, &t, at);
                let dt = self.ty_of_local(d).expect("matched");
                let (kt, vt) = map_kv(&dt).expect("matched");
                // A map held in a field or element is updated in place, as `method` does for an
                // `inout` receiver that is not a plain local.
                let held = match &d.kind {
                    j::ExprKind::Name(_) => None,
                    _ => {
                        self.dict_places.clear();
                        Some(self.place(d)?.0)
                    }
                };
                let stores = mem::take(&mut self.dict_places);
                let (ka, kty) = self.atom(k, Some(&kt))?;
                self.expect(&kty, &kt, k.span);
                self.expect(&t, &vt, at);
                let ka = self.owned_key(k, ka, &kt, k.span);
                let v = self.tmp(&t, r, at);
                let recv = match held {
                    None => {
                        let j::ExprKind::Name(dn) = &d.kind else {
                            unreachable!("a local")
                        };
                        dn.clone()
                    }
                    Some(p) => match self.lend_place(p, &dt, d.span) {
                        Atom::Name(m, _) => m,
                        Atom::Lit(..) => unreachable!("a name"),
                    },
                };
                let c = call(
                    &format!("std.{}.insert", dt.module().expect("a map")),
                    vec![kt.targ(), vt.targ()],
                    vec![
                        Arg::Value(Conv::Inout, Atom::Name(recv.clone(), d.span), d.span),
                        Arg::Value(Conv::Sink, ka, k.span),
                        Arg::Value(Conv::Sink, v, at),
                    ],
                    target.span,
                );
                self.emit(StmtKind::Rhs(Rhs::Call(c)), target.span);
                self.store_dict_places(stores, at);
            }
            j::ExprKind::Attr(..) | j::ExprKind::Index(..) => {
                if let j::ExprKind::Index(b, _) = &target.kind
                    && let Some(Ty::Coll("bytes", _)) = self.ty_of_local(b)
                {
                    self.err(
                        "E201",
                        target.span,
                        yan_diag::message("E201.bytes_immutable_use", &[]),
                    );
                    return Ok(());
                }
                if self.view_write(target) {
                    return Ok(());
                }
                let r = self.value_first(target, r, &t, at);
                self.dict_places.clear();
                let (p, pt) = match &target.kind {
                    j::ExprKind::Attr(b, f, fsp) => {
                        let bp = self.place(b).map_err(|u| u.at(target.span))?;
                        if let Some(rec) = self.bits_record(&bp.1) {
                            return self.bits_write((bp.0, &rec), (f, *fsp), (r, &t), at);
                        }
                        self.attr_place(bp, (b, f, *fsp), target.span)
                            .map_err(|u| u.at(target.span))?
                    }
                    _ => self.place(target)?,
                };
                let stores = mem::take(&mut self.dict_places);
                self.expect(&t, &pt, at);
                self.emit(
                    StmtKind::Assign {
                        moved: Vec::new(),
                        place: p,
                        rhs: r,
                        rhs_span: at,
                    },
                    target.span,
                );
                self.store_dict_places(stores, target.span);
            }
            j::ExprKind::Wild => {
                // A discarded copy is reported at the copy expression (E416), in both surfaces.
                let sp = match &r {
                    Rhs::Copy(_) => at,
                    _ => target.span,
                };
                // A discarded place, a tuple component among them, is `let _ = place`: a read
                // that moves nothing, so its owner drops it where it would have (4.2, #2694). A
                // discarded literal takes the same form.
                if is_place(&r) || matches!(r, Rhs::Atom(Atom::Lit(..))) {
                    self.emit(
                        StmtKind::Let {
                            mutable: false,
                            pat: y::Pat::Wild,
                            pat_span: target.span,
                            ty: t.core(),
                            rhs: r,
                            rhs_span: at,
                        },
                        target.span,
                    );
                } else if !t.is_copy() && !matches!(r, Rhs::Atom(_) | Rhs::Proj(_)) {
                    // A fresh owned value needs a name so drop elaboration frees it.
                    let w = self.fresh("w");
                    self.bind(&w, false, &t, r, sp, sp);
                } else if matches!(r, Rhs::Atom(_) | Rhs::Copy(_) | Rhs::Try(_)) || !t.is_copy() {
                    self.emit(StmtKind::Rhs(r), sp);
                } else {
                    // A value discarded on purpose is `let _`, never a bare statement, which
                    // E312 refuses and raise would print without its `_ =` (8.1, R374, #2680).
                    self.emit(
                        StmtKind::Let {
                            mutable: false,
                            pat: y::Pat::Wild,
                            pat_span: target.span,
                            ty: t.core(),
                            rhs: r,
                            rhs_span: at,
                        },
                        target.span,
                    );
                }
            }
            _ => return unsupported(yan_diag::message("E017.assignment_target", &[])),
        }
        Ok(())
    }

    /// An assignment's value runs before its target (RFC 0191 D2): when the target does work
    /// that can run code or panic (a call, an operator, an inner index), the value goes into a
    /// temporary first, a copyable name's value included, since the target may change the name.
    fn value_first(&mut self, target: &j::Expr, r: Rhs, t: &Ty, at: Span) -> Rhs {
        let mut work = false;
        super::subexprs::walk(target, &mut |x| {
            work |= !std::ptr::eq(x, target)
                && !matches!(
                    x.kind,
                    j::ExprKind::Name(_) | j::ExprKind::Lit(_) | j::ExprKind::Attr(..)
                );
        });
        match r {
            _ if !work => r,
            Rhs::Atom(Atom::Lit(..)) => r,
            Rhs::Atom(a @ Atom::Name(..)) if t.is_copy() => {
                let n = self.fresh("t");
                self.bind(&n, false, t, Rhs::Atom(a), at, at);
                Rhs::Atom(Atom::Name(n, at))
            }
            Rhs::Atom(_) => r,
            r => Rhs::Atom(self.tmp(t, r, at)),
        }
    }

    /// `d[k] op= v` inserts the value type's default first when `k` is missing (R438, R911), as
    /// `if k not in d: d[k] = default` does. `vt` is what the map holds.
    pub(super) fn insert_default(
        &mut self,
        place: &j::Expr,
        d: &j::Expr,
        k: &j::Expr,
        vt: &Ty,
        at: Span,
    ) -> R<()> {
        let ex = |kind| j::Expr {
            kind,
            span: at,
            paren: false,
        };
        let default = match vt {
            Ty::List(_) => Some(j::ExprKind::List(Vec::new())),
            Ty::BigInt => zero(&Ty::Int),
            _ => zero(vt),
        };
        let Some(default) = default else {
            return unsupported(yan_diag::message(
                "E017.d_k_op_2",
                &[("vt", &self.ty_text(vt).to_string())],
            ));
        };
        let missing = j::ExprKind::Compare("not in", Box::new(k.clone()), Box::new(d.clone()));
        let insert = j::Stmt {
            kind: j::StmtKind::Assign {
                target: place.clone(),
                ty: None,
                value: ex(default),
            },
            span: at,
        };
        self.stmt(&j::Stmt {
            kind: j::StmtKind::If {
                arms: vec![(
                    ex(missing),
                    j::Block {
                        inline: false,
                        stmts: vec![insert],
                    },
                )],
                els: None,
            },
            span: at,
        })
    }

    pub(super) fn ty_of_local(&self, e: &j::Expr) -> Option<Ty> {
        match &e.kind {
            j::ExprKind::Name(n) => {
                let n = self.narrowed(n).unwrap_or(n);
                self.locals.get(n).map(|l| l.ty.clone())
            }
            j::ExprKind::Attr(b, f, _) => match self.ty_of_local(b)? {
                Ty::Coll("Mutex", ts) if f == "$value" || f == "get_mut" => Some(ts[0].clone()),
                Ty::Data(r) => self
                    .g
                    .records
                    .get(&r)?
                    .iter()
                    .find(|fd| fd.name == *f)
                    .map(|fd| fd.ty.clone()),
                Ty::Inst(r, targs) => {
                    let map: Vec<_> = self
                        .g
                        .type_params
                        .get(&r)?
                        .iter()
                        .cloned()
                        .zip(targs)
                        .collect();
                    self.g
                        .records
                        .get(&r)?
                        .iter()
                        .find(|fd| fd.name == *f)
                        .map(|fd| fd.ty.subst(&map))
                }
                Ty::Tuple(ts) => f.parse::<usize>().ok().and_then(|i| ts.get(i).cloned()),
                _ => None,
            },
            j::ExprKind::Index(b, _) => match self.ty_of_local(b)? {
                Ty::List(t) | Ty::View(t) | Ty::MutView(t) => Some(*t),
                Ty::Dict(_, v) => Some(*v),
                Ty::Coll("sorted_dict", mut ts) => ts.pop(),
                _ => None,
            },
            _ => None,
        }
    }

    /// `m.get_mut` on a `Mutex` is the protected value as a place, like `g.value` (R1039). It is
    /// spelled as a field no program can write, which `attr_place` resolves.
    pub(super) fn get_mut_alias(&self, e: &j::Expr) -> Option<j::Expr> {
        let j::ExprKind::Attr(b, m, sp) = &e.kind else {
            return None;
        };
        if m != "get_mut" {
            return None;
        }
        matches!(self.ty_of_local(b)?, Ty::Coll("Mutex", _)).then(|| j::Expr {
            kind: j::ExprKind::Attr(b.clone(), "$value".into(), *sp),
            span: e.span,
            paren: e.paren,
        })
    }

    pub(super) fn place(&mut self, e: &j::Expr) -> R<(Place, Ty)> {
        self.place_inner(e).map_err(|u| u.at(e.span))
    }

    pub(super) fn place_inner(&mut self, e: &j::Expr) -> R<(Place, Ty)> {
        if let Some(Head::Place(e, sub)) = self.head_sub(e)? {
            return self.under(sub, |l| l.place_inner(&e));
        }
        if let Some(a) = self.get_mut_alias(e) {
            return self.place_inner(&a);
        }
        if let Some(a) = self.unreflect(e) {
            return self.place_inner(&a);
        }
        match &e.kind {
            j::ExprKind::Name(n) if self.narrowed(n).is_some() => {
                let m = self.narrowed(n).expect("checked").to_owned();
                let t = self.locals[&m].ty.clone();
                Ok((
                    Place {
                        root: m,
                        root_span: e.span,
                        projs: Vec::new(),
                    },
                    t,
                ))
            }
            j::ExprKind::Name(n) if self.locals.contains_key(n) => Ok((
                Place {
                    root: n.clone(),
                    root_span: e.span,
                    projs: Vec::new(),
                },
                self.locals[n].ty.clone(),
            )),
            j::ExprKind::Attr(b, f, fsp) => {
                let bp = self.place(b)?;
                self.attr_place(bp, (b, f, *fsp), e.span)
            }
            j::ExprKind::Index(b, i) => {
                let pt = self.place(b)?;
                self.index_place(e, b, i, pt)
            }
            _ => {
                let (a, t) = self.atom(e, None)?;
                match a {
                    Atom::Name(n, sp) => Ok((
                        Place {
                            root: n,
                            root_span: sp,
                            projs: Vec::new(),
                        },
                        t,
                    )),
                    lit @ Atom::Lit(..) => {
                        let v = self.fresh("t");
                        self.bind(&v, true, &t, Rhs::Atom(lit), e.span, e.span);
                        let place = Place {
                            root: v,
                            root_span: e.span,
                            projs: Vec::new(),
                        };
                        Ok((place, t))
                    }
                }
            }
        }
    }

    /// `p.f` as a place, once the base is lowered to `p` of type `t`.
    pub(super) fn attr_place(
        &mut self,
        (mut p, t): (Place, Ty),
        (b, f, fsp): (&j::Expr, &str, Span),
        at: Span,
    ) -> R<(Place, Ty)> {
        if let Ty::Data(r) = &t
            && self.g.bits(r).is_some()
        {
            return unsupported(yan_diag::message("E017.place_inside_packed", &[]));
        }
        let ft = match &t {
            Ty::Err => Ty::Err,
            Ty::Inst(r, targs) if self.g.records.contains_key(r) => {
                let map: Vec<_> = self.g.type_params[r]
                    .iter()
                    .cloned()
                    .zip(targs.iter().cloned())
                    .collect();
                match self.g.records[r].iter().find(|fd| fd.name == *f) {
                    Some(fd) => {
                        let ft = fd.ty.subst(&map);
                        self.name_field(r, f, fsp);
                        ft
                    }
                    None => {
                        let names = self.g.records[r].iter().map(|fd| fd.name.as_str());
                        let msg =
                            yan_diag::message("assign.field", &[("r", &r.to_string()), ("f", f)]);
                        self.err_near("E203", fsp, msg, f, names);
                        Ty::Err
                    }
                }
            }
            Ty::Data(r) if self.g.records.contains_key(r) => {
                match self.g.records[r].iter().find(|fd| fd.name == *f) {
                    Some(fd) => {
                        let ft = fd.ty.clone();
                        self.name_field(r, f, fsp);
                        ft
                    }
                    None => {
                        let names = self.g.records[r].iter().map(|fd| fd.name.as_str());
                        let msg =
                            yan_diag::message("assign.field", &[("r", &r.to_string()), ("f", f)]);
                        self.err_near("E203", fsp, msg, f, names);
                        Ty::Err
                    }
                }
            }
            // A failed send's reason and arguments (R976).
            Ty::Coll("Undelivered", ts) if f == "reason" => ts[1].clone(),
            Ty::Coll("Undelivered", ts) if f == "args" => ts[0].clone(),
            // The protected value of a guard, as a place (R1035).
            Ty::Coll("MutexGuard", ts) if f == "value" => ts[0].clone(),
            // What an `Option` holds, as a place that a subscript of std yields.
            Ty::Option(v) if f == "value" && self.code_home(at).package == "std" => (**v).clone(),
            // `Mutex.get_mut` (R1039): the same word, reached through `inout` of the mutex.
            Ty::Coll("Mutex", ts) if f == "$value" => {
                p.projs.push(Proj::Field("value".into(), fsp));
                return Ok((p, ts[0].clone()));
            }
            Ty::Coll("Ref", _) => {
                self.ref_deref(b, at);
                Ty::Err
            }
            t => {
                self.err(
                    "E203",
                    fsp,
                    yan_diag::message("E203", &[("t", &self.ty_text(t).to_string()), ("f", f)]),
                );
                Ty::Err
            }
        };
        p.projs.push(Proj::Field(f.to_owned(), fsp));
        Ok((p, ft))
    }

    /// `b[i]` as a place, once `b` is lowered to `p` of type `t`.
    pub(super) fn index_place(
        &mut self,
        e: &j::Expr,
        b: &j::Expr,
        i: &j::Expr,
        (p, t): (Place, Ty),
    ) -> R<(Place, Ty)> {
        // N37: an `iter` that no name holds is collected before it is indexed.
        let (mut p, t) = match t {
            Ty::Coll("iter", _)
                if !self.cx.strict
                    && self.can_collect()
                    && !matches!(b.kind, j::ExprKind::Name(_)) =>
            {
                self.lenient(
                    "N37",
                    b.span,
                    &yan_diag::message("N37.indexed_iter_normalized", &[]),
                );
                let (r, lt) = self.collect(Rhs::Proj(p), &t, b.span)?;
                let Atom::Name(root, root_span) = self.tmp(&lt, r, b.span) else {
                    unreachable!("a call result is bound")
                };
                let p = Place {
                    root,
                    root_span,
                    projs: Vec::new(),
                };
                (p, lt)
            }
            t => (p, t),
        };
        let lanes = simd::stored(&t);
        match lanes.as_ref().unwrap_or(&t) {
            Ty::Array(..) => {
                if let Some(dims) = t.dims() {
                    self.sites.insert(e.span, Site::Array(dims));
                }
                self.array_place(i, p, &t)
            }
            Ty::List(_)
            | Ty::View(_)
            | Ty::MutView(_)
            | Ty::Coll("deque" | "bytes" | "bytearray", _) => {
                let et = match t {
                    Ty::Coll("bytes" | "bytearray", _) => Ty::Fixed("u8"),
                    _ => t.elem().cloned().expect("an element type"),
                };
                self.sites.insert(e.span, Site::List);
                // N16: the parser kept `xs[-k]`; it means `xs[len(xs) - k]`.
                let from_end;
                let i = match &i.kind {
                    j::ExprKind::Lit(j::Lit::Int(s)) if s.starts_with('-') => {
                        let x = |kind| j::Expr {
                            kind,
                            span: i.span,
                            paren: false,
                        };
                        let len = x(j::ExprKind::Call(
                            Box::new(x(j::ExprKind::Name("len".into()))),
                            vec![j::Arg {
                                name: None,
                                kind: j::ArgKind::Expr(b.clone()),
                                span: b.span,
                            }],
                        ));
                        from_end = x(j::ExprKind::Binary("+", Box::new(len), Box::new(i.clone())));
                        &from_end
                    }
                    _ => i,
                };
                let (ia, it) = self.atom(i, Some(&Ty::Int))?;
                self.expect(&it, &Ty::Int, i.span);
                p.projs.push(Proj::Index(ia));
                Ok((p, et))
            }
            Ty::Tuple(ts) => {
                let k = match &i.kind {
                    j::ExprKind::Lit(j::Lit::Int(s)) => s.parse::<usize>().ok(),
                    _ => None,
                };
                match k.and_then(|k| ts.get(k).map(|t| (k, t.clone()))) {
                    Some((k, t)) => {
                        p.projs.push(Proj::Field(format!("_{k}"), i.span));
                        Ok((p, t))
                    }
                    None => {
                        self.err(
                            "E201",
                            i.span,
                            yan_diag::message(
                                "E201.indexed_literal_below",
                                &[
                                    ("t", &self.ty_text(&t).to_string()),
                                    ("ts", &ts.len().to_string()),
                                ],
                            ),
                        );
                        Ok((p, Ty::Err))
                    }
                }
            }
            Ty::Str => {
                let s = self.cx.text(crate::accuracy::extent(e, self.cx));
                self.err("E504", e.span, yan_diag::message("E504", &[("s", s)]));
                Ok((p, Ty::Err))
            }
            Ty::Err => Ok((p, Ty::Err)),
            t if p.projs.is_empty() && map_kv(t).is_some() => {
                let (kt, vt) = map_kv(t).expect("matched");
                self.sites.insert(e.span, Site::Dict);
                let (ka, kty) = self.atom(i, Some(&kt))?;
                self.expect(&kty, &kt, i.span);
                let local = (matches!(i.kind, j::ExprKind::Name(_))
                    && matches!(ka, Atom::Name(..)))
                .then(|| (kt.clone(), i.span));
                let path = format!("std.{}.index", t.module().expect("a map"));
                let root = Atom::Name(p.root.clone(), p.root_span);
                let c = call(
                    &path,
                    vec![kt.targ(), vt.targ()],
                    vec![let_arg(root), let_arg(ka.clone())],
                    e.span,
                );
                let v = self.fresh("t");
                self.bind(&v, true, &vt, Rhs::Call(c), e.span, e.span);
                self.dict_places.push(DictPlace {
                    map: t.clone(),
                    root: p.root,
                    root_span: p.root_span,
                    key: ka,
                    local,
                    value: v.clone(),
                });
                let place = Place {
                    root: v,
                    root_span: e.span,
                    projs: Vec::new(),
                };
                Ok((place, vt))
            }
            Ty::Coll("Ref", _) => {
                self.ref_deref(b, e.span);
                Ok((p, Ty::Err))
            }
            Ty::Coll("iter", _) => {
                self.err(
                    "E201",
                    e.span,
                    yan_diag::message("E201.iter_single_pass", &[]),
                );
                Ok((p, Ty::Err))
            }
            t => unsupported(yan_diag::message(
                "E017.indexing_place",
                &[("t", &self.ty_text(t).to_string())],
            )),
        }
    }

    /// E201: a `Ref` is never dereferenced implicitly; `r.f` and `r[i]` read through `r.get()`
    /// (R1002).
    pub(super) fn ref_deref(&mut self, r: &j::Expr, at: Span) {
        let r = self.cx.text(crate::accuracy::extent(r, self.cx));
        self.err(
            "E201",
            at,
            yan_diag::message("E201.ref_dereferenced_implicitly", &[("r", r)]),
        );
    }

    /// A map key the map takes (`take key`, RFC 0200 D2): a store leaves a local key with the
    /// caller, so a non-copy one is passed as elaboration's copy, which raise removes (R565).
    pub(super) fn owned_key(&mut self, src: &j::Expr, k: Atom, t: &Ty, at: Span) -> Atom {
        if !t.is_copy() && matches!(src.kind, j::ExprKind::Name(_)) {
            self.copied_key(k, t, at)
        } else {
            k
        }
    }

    /// Elaboration's copy of a local key `k`, which raise removes (R565).
    pub(super) fn copied_key(&mut self, k: Atom, t: &Ty, at: Span) -> Atom {
        match k {
            Atom::Name(n, sp) => {
                let place = Place {
                    root: n,
                    root_span: sp,
                    projs: Vec::new(),
                };
                self.cx.origins.push((at, yan_surface::Inserted::Copy));
                self.tmp(t, Rhs::Copy(place), at)
            }
            k => k,
        }
    }

    /// Stores the dict elements `place` copied out back into their dicts.
    pub(super) fn store_dict_places(&mut self, places: Vec<DictPlace>, at: Span) {
        for d in places.into_iter().rev() {
            let (kt, vt) = map_kv(&d.map).expect("a map");
            let key = match d.local {
                Some((t, sp)) => self.store_key(d.key, &d.value, &t, sp),
                None => d.key,
            };
            let c = call(
                &format!("std.{}.insert", d.map.module().expect("a map")),
                vec![kt.targ(), vt.targ()],
                vec![
                    Arg::Value(Conv::Inout, Atom::Name(d.root, d.root_span), at),
                    Arg::Value(Conv::Sink, key, at),
                    Arg::Value(Conv::Sink, Atom::Name(d.value, at), at),
                ],
                at,
            );
            self.emit(StmtKind::Rhs(Rhs::Call(c)), at);
        }
    }

    /// The key a dict place read through `value` stores under: the local `key` as the lookup
    /// read it. A statement that writes `key` after the lookup, in this block or in a join it
    /// split into (`f(&k) if c else 1`), gets elaboration's copy of it, made just before the
    /// lookup (R1449, R565); any other passes `key` as before.
    fn store_key(&mut self, key: Atom, value: &str, t: &Ty, at: Span) -> Atom {
        let Atom::Name(n, _) = &key else { return key };
        let lookup = |s: &y::Stmt| matches!(&s.kind, StmtKind::Let { pat: y::Pat::Bind(b), .. } if b == value);
        let joins = self.joins.last().map_or(&[][..], Vec::as_slice);
        let mut written = HashSet::new();
        let mut walk = |s: &[y::Stmt]| crate::cost_proof::written(s, &HashSet::new(), &mut written);
        let found = match self.out.iter().position(lookup) {
            Some(i) => {
                walk(&self.out[i + 1..]);
                Some((None, i))
            }
            None => joins.iter().enumerate().rev().find_map(|(j, jn)| {
                let i = jn.before.iter().position(lookup)?;
                walk(&jn.before[i + 1..]);
                walk(std::slice::from_ref(&jn.branch));
                for later in &joins[j + 1..] {
                    walk(&later.before);
                    walk(std::slice::from_ref(&later.branch));
                }
                walk(&self.out);
                Some((Some(j), i))
            }),
        };
        let Some((j, i)) = found.filter(|_| written.contains(n)) else {
            return if t.is_copy() {
                key
            } else {
                self.copied_key(key, t, at)
            };
        };
        let read = self.copied_key(key.clone(), t, at);
        let made = self.out.pop().expect("the copy just bound");
        let stmts = match j {
            None => &mut self.out,
            Some(j) => &mut self.joins.last_mut().expect("found in a join")[j].before,
        };
        stmts.insert(i, made);
        if let StmtKind::Let {
            rhs: Rhs::Call(c), ..
        } = &mut stmts[i + 1].kind
            && let Some(Arg::Value(_, a, _)) = c.args.get_mut(1)
        {
            *a = read.clone();
        }
        read
    }
}

/// A value that names a place, a local or a projection of one, rather than computing one.
fn is_place(r: &Rhs) -> bool {
    matches!(r, Rhs::Atom(Atom::Name(..)) | Rhs::Proj(_))
}
