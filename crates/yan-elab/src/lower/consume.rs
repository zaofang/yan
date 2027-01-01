use super::*;

impl Lower<'_, '_, '_> {
    /// Lowering `value` with no expected type gives `t`: a literal of its default type, a local,
    /// or a call of a non-generic function of this module.
    pub(super) fn inferred_alone(&self, value: &j::Expr, t: &Ty) -> bool {
        match &value.kind {
            j::ExprKind::Lit(l) => !matches!(l, j::Lit::None) && lit_ty(l) == *t,
            j::ExprKind::Name(n) => self.locals.get(n).is_some_and(|l| l.ty == *t),
            j::ExprKind::Call(f, _) => matches!(&f.kind, j::ExprKind::Name(n)
                if self.g.fns.get(n).is_some_and(|s| s.tparams.is_empty() && s.ret == *t)),
            _ => false,
        }
    }

    /// W818: an `else` after `call` that neither binds nor re-fails its `Cancelled` (R341).
    pub(super) fn discards_cancelled(&mut self, call: Span) {
        let line = self
            .cx
            .src
            .lines()
            .nth(call.end_line as usize - 1)
            .unwrap_or("");
        let from = (call.end_col as usize).saturating_sub(1).min(line.len());
        let Some(k) = line[from..].find("else").map(|k| k + from) else {
            return;
        };
        let col = k as u32 + 1;
        let at = Span {
            line: call.end_line,
            col,
            end_line: call.end_line,
            end_col: col + 4,
        };
        let item = self.item.clone();
        self.cx
            .warn("W818", at, &item, yan_diag::message("W818", &[]));
    }

    /// The type after `name:` on the line of `name`.
    pub(super) fn annotation_span(&self, name: Span) -> Span {
        let line = self
            .cx
            .src
            .lines()
            .nth(name.line as usize - 1)
            .unwrap_or("");
        let from = (name.end_col as usize).saturating_sub(1).min(line.len());
        let rest = &line[from..];
        let skip = rest.find(':').map_or(0, |k| {
            k + 1 + rest[k + 1..].len() - rest[k + 1..].trim_start().len()
        });
        let col = (from + skip + 1) as u32;
        let end = line[from + skip..]
            .find(" =")
            .map_or(col, |k| col + k as u32);
        Span {
            col,
            end_col: end,
            end_line: name.line,
            ..name
        }
    }

    /// The one E413 (4.2 rule 3): an owned value is produced from `a` where it would need an
    /// implicit copy, because `a` names a list element or is read again later. Returns whether
    /// it fired; the fix inserts `.copy()`.
    pub(super) fn implicit_copy(&mut self, a: &Atom, t: &Ty, sp: Span) -> bool {
        let Atom::Name(n, _) = a else {
            return false;
        };
        if t.is_copy() {
            return false;
        }
        let later = if let Some(bound) = self.element_view(n) {
            self.err(
                "E413",
                sp,
                yan_diag::message("E413.element_list_moved", &[]),
            );
            self.cx.label(
                bound,
                &yan_diag::message("E413.label_bound_element_here", &[]),
            );
            None
        } else if self.locals.contains_key(n)
            && !n.starts_with('_')
            && let Some(later) = self.next_use(n, sp)
        {
            self.err("E413", sp, yan_diag::message("E413", &[("n", n)]));
            Some(later)
        } else {
            return false;
        };
        let copied = format!("{}.copy()", self.cx.text(sp));
        self.cx.fix(
            Applicability::Auto,
            &yan_diag::message("E413.fix_copy", &[]),
            sp,
            &copied,
        );
        if let Some(later) = later {
            self.cx
                .label(later, &yan_diag::message("E413.label_used_again", &[]));
        }
        true
    }

    /// E413 (RFC 0213 D3): the argument `e`, passed to a taking parameter, names a place that an
    /// earlier argument of the same call borrows (`lent`, each with its span). The borrow lasts
    /// the call, so this is not the place's last use: it needs a copy. Returns whether it fired.
    pub(super) fn lent_to_call(
        &mut self,
        lent: &[(Option<PlacePath>, Span)],
        e: &j::Expr,
        t: &Ty,
        sp: Span,
    ) -> bool {
        let Some((root, path)) = place_path(e) else {
            return false;
        };
        let borrowed_param =
            (self.sig.params.iter()).any(|p| p.name == root && p.conv != Conv::Sink);
        // A name the lowering made is its own to keep apart, as in `implicit_copy`.
        let made = root.starts_with('_');
        if t.is_copy() || made || !self.locals.contains_key(&root) || borrowed_param {
            return false;
        }
        let Some(&(_, at)) = lent.iter().find(|(p, _)| {
            p.as_ref()
                .is_some_and(|(r, q)| *r == root && (q.starts_with(&path) || path.starts_with(q)))
        }) else {
            return false;
        };
        let text = self.cx.text(sp).to_owned();
        self.err(
            "E413",
            sp,
            yan_diag::message("E413.lent_to_this_call", &[("n", &text)]),
        );
        self.cx.fix(
            Applicability::Auto,
            &yan_diag::message("E413.fix_copy", &[]),
            sp,
            &format!("{text}.copy()"),
        );
        self.cx
            .label(at, &yan_diag::message("E413.label_borrowed_here", &[]));
        true
    }

    /// `implicit_copy` for a value that leaves into a tuple, a list, a join or a fallback: a
    /// borrowed parameter is copied by `copy_out`, so only owned locals are checked.
    pub(super) fn moved_into(&mut self, a: &Atom, t: &Ty, sp: Span) {
        if let Atom::Name(n, _) = a
            && self
                .sig
                .params
                .iter()
                .any(|p| &p.name == n && p.conv != Conv::Sink)
        {
            return;
        }
        self.implicit_copy(a, t, sp);
    }

    /// The value of a `var`, which is its own: a part of another value leaves it, as one put in a
    /// tuple does (4.2), where a `let` of the part is only a name for it (R1669).
    pub(super) fn own_part(&mut self, r: Rhs, t: &Ty, at: Span) -> Rhs {
        if t.is_copy() || !matches!(&r, Rhs::Proj(p) if !p.projs.is_empty()) {
            return r;
        }
        let a = self.tmp(t, r, at);
        self.consume(Rhs::Atom(a), t, at)
    }

    /// R769: a non-copy local bound or assigned to a name leaves by `move` at its last use and
    /// by `copy` otherwise, or when it is a borrowed parameter. A copy that the source did not
    /// write is E413 (`implicit_copy`), except out of a borrowed parameter, which always copies.
    pub(super) fn consume(&mut self, r: Rhs, t: &Ty, at: Span) -> Rhs {
        let (x, sp) = match &r {
            Rhs::Atom(Atom::Name(x, sp)) => (x.clone(), *sp),
            Rhs::Proj(p) if p.projs.is_empty() => (p.root.clone(), p.root_span),
            _ => return r,
        };
        if t.is_copy() || !self.locals.contains_key(&x) {
            return r;
        }
        let place = Place {
            root: x.clone(),
            root_span: sp,
            projs: Vec::new(),
        };
        let borrowed = self
            .sig
            .params
            .iter()
            .any(|p| p.name == x && p.conv != Conv::Sink);
        let copied = self.implicit_copy(&Atom::Name(x.clone(), sp), t, at);
        if borrowed || copied || self.next_use(&x, at).is_some() {
            // The source wrote the name, so raise leaves the copy out (R565).
            self.cx.origins.push((at, yan_surface::Inserted::Copy));
            Rhs::Copy(place)
        } else {
            Rhs::Move(place)
        }
    }

    /// Inside a loop, `a` names a local that this statement does not reassign and that is read
    /// again, around the loop or after it.
    pub(super) fn not_last_use(&self, a: &j::Expr, at: Span) -> bool {
        let j::ExprKind::Name(n) = &a.kind else {
            return false;
        };
        !self.loops.is_empty()
            && self.locals.contains_key(n)
            && self.target.as_ref() != Some(n)
            && self.next_use(n, at).is_some()
    }

    /// The side of `f(x) == Ok(v)` that is not the constructor: a fallible call is its
    /// `Result`, so the constructor gets an expected type (R309 `ex` lines compare this way).
    pub(super) fn operand(&mut self, e: &j::Expr) -> R<(Atom, Ty)> {
        let j::ExprKind::Call(f, args) = &e.kind else {
            return self.atom(e, None);
        };
        let (r, t, fail) = self.call_expr(f, args, e.span, None)?;
        let (r, t) = match (self.handled_fail(fail), r) {
            (Some(fl), Rhs::Call(c)) => (Rhs::Try(c), Ty::Result(Box::new(t), Box::new(fl))),
            (_, r) => (r, t),
        };
        Ok((self.tmp(&t, r, e.span), t))
    }

    /// A call of a function of this module that can fail.
    pub(super) fn fallible_call(&self, e: &j::Expr) -> bool {
        matches!(&e.kind, j::ExprKind::Call(f, _)
            if matches!(&f.kind, j::ExprKind::Name(n)
                if !self.locals.contains_key(n)
                    && self.g.fns.get(n).is_some_and(|s| s.fail.is_some())))
    }

    pub(super) fn compare(&mut self, op: &str, a: &j::Expr, b: &j::Expr, at: Span) -> R<(Rhs, Ty)> {
        let none = |e: &j::Expr| matches!(e.kind, j::ExprKind::Lit(j::Lit::None));
        if matches!(op, "is" | "is not") {
            if !none(b) {
                return unsupported(yan_diag::message("E017.other_than_none", &[]));
            }
            let (x, t) = self.atom(a, None)?;
            let present = match t {
                Ty::Option(_) => self.is_some(x, at)?.0,
                Ty::Err => return Ok((Rhs::Atom(x), Ty::Bool)),
                Ty::Unit => {
                    self.err(
                        "E201",
                        a.span,
                        yan_diag::message("E201.always_none_annotate", &[]),
                    );
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Bool(false), at)), Ty::Bool));
                }
                t => {
                    self.err(
                        "E201",
                        a.span,
                        yan_diag::message(
                            "E201.never_none",
                            &[("t", &self.ty_text(&t).to_string())],
                        ),
                    );
                    return Ok((Rhs::Atom(Atom::Lit(Literal::Bool(false), at)), Ty::Bool));
                }
            };
            if op == "is not" {
                return Ok((Rhs::Atom(present), Ty::Bool));
            }
            let c = call("not_bool", vec![], vec![let_arg(present)], at);
            return Ok((Rhs::Call(c), Ty::Bool));
        }
        if matches!(op, "in" | "not in") {
            let a_lit = matches!(a.kind, j::ExprKind::Lit(j::Lit::Str { .. }));
            // A one-character literal on the left takes the element type, so the container goes
            // first. A tuple of one type is the list of its elements (R1437).
            let (x, xt, c, ct) = if a_lit {
                let (c, ct) = self.atom(b, None)?;
                let (c, ct) = self.tuple_as_list(c, ct, at);
                let (x, xt) = self.atom(a, view_or_in_elem(&ct).as_ref())?;
                (x, xt, c, ct)
            } else {
                let (x, xt) = self.atom(a, None)?;
                let (c, ct) = self.atom(b, None)?;
                let (c, ct) = self.tuple_as_list(c, ct, at);
                (x, xt, c, ct)
            };
            // `x in m` of a `MutView` reads the `View` of its run, and a `StrView` on either
            // side is its `str`.
            let (c, ct) = self.mut_as_view(&Ty::Err, c, ct, at);
            let (c, ct) = self.str_of_view(&Ty::Str, c, ct, at);
            let (x, xt) = self.str_of_view(&Ty::Str, x, xt, at);
            if let Some(e) = view_or_in_elem(&ct) {
                self.expect(&xt, &e, a.span);
            }
            // Membership compares by `Eq` as `==` does (10.3, RFC 0208 D1).
            if let Some((p, b)) = self.g.eq_unbounded_param(&xt, &self.sig.tparams) {
                let b = b.text(self.cx.yn);
                self.err(
                    "E221",
                    at,
                    yan_diag::message("E221", &[("t", &p), ("b", &b)]),
                );
                return Ok((Rhs::Atom(Atom::Lit(Literal::Bool(false), at)), Ty::Bool));
            }
            let (path, targs) = match &ct {
                Ty::List(e) => ("std.list.contains".to_owned(), vec![e.targ()]),
                Ty::View(e) => ("std.slices.contains".to_owned(), vec![e.targ()]),
                Ty::Set(e) => ("std.set.contains".to_owned(), vec![e.targ()]),
                Ty::Dict(k, v) => ("std.dict.contains_key".to_owned(), vec![k.targ(), v.targ()]),
                Ty::Coll(n, _) if *n != "heap" => {
                    let m = if *n == "sorted_dict" {
                        "contains_key"
                    } else {
                        "contains"
                    };
                    let module = ct.module().expect("a collection");
                    (format!("std.{module}.{m}"), coll_targs(&ct))
                }
                Ty::Str => ("std.text.contains".to_owned(), vec![]),
                Ty::Err => return Ok((Rhs::Atom(x), Ty::Err)),
                t => {
                    self.err(
                        "E201",
                        b.span,
                        yan_diag::message("E201.message", &[("t", &self.ty_text(t).to_string())]),
                    );
                    return Ok((Rhs::Atom(x), Ty::Err));
                }
            };
            let r = match &ct {
                Ty::View(_) => self.view_contains(c, x, &xt, at)?,
                _ => Rhs::Call(call(&path, targs, vec![let_arg(c), let_arg(x)], at)),
            };
            if op == "in" {
                return Ok((r, Ty::Bool));
            }
            let t = self.tmp(&Ty::Bool, r, at);
            return Ok((
                Rhs::Call(call("not_bool", vec![], vec![let_arg(t)], at)),
                Ty::Bool,
            ));
        }
        let Some(name) = cmp_name(op) else {
            return unsupported(yan_diag::message("E017.message_4", &[("op", op)]));
        };
        let (x, tx, y_, ty) = if (matches!(a.kind, j::ExprKind::Lit(j::Lit::Str { .. }))
            && !matches!(b.kind, j::ExprKind::Lit(_))
            && !is_outcome(b))
            || (is_empty_literal(a) && !is_empty_literal(b))
        {
            let (y_, ty) = self.atom(b, None)?;
            let (x, tx) = self.atom(a, Some(&ty))?;
            (x, tx, y_, ty)
        } else if is_outcome(a) && !is_outcome(b) {
            let (y_, ty) = self.operand(b)?;
            let (x, tx) = self.atom(a, Some(&ty))?;
            (x, tx, y_, ty)
        } else {
            let fallible = matches!(op, "==" | "!=") && self.fallible_call(a);
            let (x, tx) = if is_outcome(b) || fallible {
                self.operand(a)?
            } else {
                self.atom(a, None)?
            };
            if let Some(r) = self.found_test(op, &x, &tx, b, at)? {
                return Ok(r);
            }
            // `f(x) == v` means `f(x) == Ok(v)` when `v` is not itself an outcome.
            let ok_b;
            let mut b = b;
            if fallible
                && !is_outcome(b)
                && let Ty::Result(..) = tx
                && !self.probe(b).is_some_and(|t| t.fits(&tx))
            {
                ok_b = j::Expr {
                    kind: j::ExprKind::Call(
                        Box::new(j::Expr {
                            kind: j::ExprKind::Name("Ok".into()),
                            span: b.span,
                            paren: false,
                        }),
                        vec![j::Arg {
                            name: None,
                            kind: j::ArgKind::Expr(b.clone()),
                            span: b.span,
                        }],
                    ),
                    span: b.span,
                    paren: false,
                };
                b = &ok_b;
            }
            let (y_, ty) = self.atom(b, Some(&tx))?;
            (x, tx, y_, ty)
        };
        if matches!(tx, Ty::Err) || matches!(ty, Ty::Err) {
            return Ok((Rhs::Atom(x), Ty::Bool));
        }
        // A `StrView` compares as the `str` of its chars (3.3).
        let (x, tx) = self.str_of_view(&Ty::Str, x, tx, a.span);
        let (y_, ty) = self.str_of_view(&Ty::Str, y_, ty, b.span);
        // A multi-character literal never equals a `char`, so it stays E201 (R802).
        let lit = |e: &j::Expr| matches!(e.kind, j::ExprKind::Lit(_));
        let (x, tx) = if lit(b) {
            (x, tx)
        } else {
            self.widen_atom(x, tx, &ty, a.span)?
        };
        let (y_, ty) = if lit(a) {
            (y_, ty)
        } else {
            self.widen_atom(y_, ty, &tx, b.span)?
        };
        if let Some(r) = self.vector_equal(op, (&x, &tx), (&y_, &ty), at) {
            return r;
        }
        if !ty.fits(&tx) && !tx.fits(&ty) {
            self.err(
                "E201",
                b.span,
                yan_diag::message(
                    "E201.compare",
                    &[
                        ("tx", &self.ty_text(&tx).to_string()),
                        ("ty", &self.ty_text(&ty).to_string()),
                    ],
                ),
            );
            self.str_index_int_note(&tx, &ty);
            return Ok((Rhs::Atom(x), Ty::Bool));
        }
        // `<` on a float is the IEEE 754 5.11 predicate `lt_f64` (RFC 0169 D1); floats are not
        // `Ord` (D2), so a float inside a tuple, a list or a record has no `<`.
        if matches!(name, "lt" | "le" | "gt" | "ge")
            && !tx.is_float()
            && !self.implements(&tx, "Ord")
        {
            self.err(
                "E221",
                at,
                yan_diag::message(
                    "E221.does_implement_ord",
                    &[("tx", &self.ty_text(&tx).to_string())],
                ),
            );
            if self.implements(&tx, "TotalOrd")
                && let Some(d) = self.cx.diags.last_mut()
            {
                d.notes.push(yan_diag::message("E221.note_total_cmp", &[]));
            }
            return Ok((Rhs::Atom(Atom::Lit(Literal::Bool(false), at)), Ty::Bool));
        }
        // `==` and `!=` resolve to `Eq` (10.3): a type parameter they compare needs a bound
        // that reaches `Eq`, directly or through supertraits (R1212), as `<` needs `Ord`
        // (RFC 0208 D1).
        if matches!(name, "eq" | "ne")
            && let Some((p, b)) = self.g.eq_unbounded_param(&tx, &self.sig.tparams)
        {
            let b = b.text(self.cx.yn);
            self.err(
                "E221",
                at,
                yan_diag::message("E221", &[("t", &p), ("b", &b)]),
            );
            return Ok((Rhs::Atom(Atom::Lit(Literal::Bool(false), at)), Ty::Bool));
        }
        let args = vec![let_arg(x), let_arg(y_)];
        if matches!(name, "eq" | "ne") && self.writes_eq(&tx, &ty) {
            // Raise prints the marked calls as the operator, not as `a.eq(b)`.
            self.mark_call(at, yan_surface::Mark::Operator);
            let c = Rhs::Call(call(&method_path(&tx, "Eq", "eq"), vec![], args, at));
            if name == "eq" {
                return Ok((c, Ty::Bool));
            }
            self.mark_call(at, yan_surface::Mark::Operator);
            let t = self.tmp(&Ty::Bool, c, at);
            let not = call("not_bool", vec![], vec![let_arg(t)], at);
            return Ok((Rhs::Call(not), Ty::Bool));
        }
        let c = match tx.scalar() {
            Some("bool") if !matches!(name, "eq" | "ne") => {
                self.err("E201", at, yan_diag::message("E201.bool", &[("op", op)]));
                return Ok((Rhs::Atom(Atom::Lit(Literal::Bool(false), at)), Ty::Bool));
            }
            Some(s) => call(&format!("{name}_{s}"), vec![], args, at),
            None => call(&format!("std.cmp.{name}"), vec![tx.targ()], args, at),
        };
        Ok((Rhs::Call(c), Ty::Bool))
    }

    /// `t` has a written `impl Eq` whose `eq` compares it with `other`, which is what `==` on the
    /// two calls (10.3). A type parameter or a type that only holds one compares by `std.cmp.eq`
    /// (#4825).
    fn writes_eq(&self, t: &Ty, other: &Ty) -> bool {
        !matches!(t, Ty::Param(_) | Ty::Dyn(..))
            && self.methods_of(t, "eq").iter().any(|(tr, s)| {
                tr == "Eq"
                    && s.ret == Ty::Bool
                    && s.fail.is_none()
                    && matches!(&s.params[..], [_, o] if o.ty == *other)
            })
    }
}

/// Method `m` of trait `tr` at type `t` in Yan Core. Qualified by the receiver's type, which a sum
/// value does not carry at run time and a std function of the same name would otherwise hide
/// downstream; where Yan Core has no path for the type (a bound, a `dyn`, a generic instance, a
/// built-in type), by the trait that gives the method, which a function of this module of the same
/// name would otherwise hide (R1343, #2679).
pub(super) fn method_path(t: &Ty, tr: &str, m: &str) -> String {
    match t {
        Ty::Data(r) => format!("{r}.{m}"),
        _ => format!("{tr}.{m}"),
    }
}

/// The element type `x in c` compares with: a view's element, or `in_elem`'s.
fn view_or_in_elem(ct: &Ty) -> Option<Ty> {
    match ct {
        Ty::View(e) => Some((**e).clone()),
        t => in_elem(t),
    }
}

/// A root local and the steps below it (`place_path`).
pub(super) type PlacePath = (String, Vec<String>);

/// The place an argument names: its root local and the steps below it, fields and literal
/// indexes. A computed index stands for every element, so the path ends at what it indexes:
/// two elements of one list may be one (4.3), and two literal indexes are one only when equal.
pub(super) fn place_path(e: &j::Expr) -> Option<PlacePath> {
    let (root, path, _) = steps(e)?;
    Some((root, path))
}

/// `place_path`, and whether a computed index ended the path.
fn steps(e: &j::Expr) -> Option<(String, Vec<String>, bool)> {
    let step = |b: &j::Expr, s: String| {
        let (root, mut path, open) = steps(b)?;
        if !open {
            path.push(s);
        }
        Some((root, path, open))
    };
    match &e.kind {
        j::ExprKind::Name(n) => Some((n.clone(), Vec::new(), false)),
        j::ExprKind::Attr(b, f, _) => step(b, f.clone()),
        j::ExprKind::Index(b, k) => match &k.kind {
            j::ExprKind::Lit(j::Lit::Int(i)) => step(b, format!("[{i}]")),
            _ => steps(b).map(|(root, path, _)| (root, path, true)),
        },
        _ => None,
    }
}
