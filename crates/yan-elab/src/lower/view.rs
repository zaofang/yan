//! `View[T]` (4.5): a list where a view is expected, and slices of a view. A view is a borrow of
//! a contiguous run of a list's elements, so neither copies an element.

use super::*;

impl Lower<'_, '_, '_> {
    /// `r` of type `t` where `want` is expected: a `List[T]` where a `View[T]` (under any number of
    /// `Option` levels, which `inject` adds after) is expected becomes `std.list.view`, a view of
    /// every element (conformance assumption A2). Anything else is unchanged.
    pub(super) fn view_of(&mut self, r: Rhs, t: Ty, want: Option<&Ty>, at: Span) -> (Rhs, Ty) {
        let mut want = want;
        while let Some(Ty::Option(inner)) = want {
            want = Some(inner);
        }
        // A `str` where a `StrView` is expected is a view of all its chars.
        if let (Some(Ty::StrView), Ty::Str) = (want, &t) {
            let s = self.tmp(&t, r, at);
            let c = call("std.text.view", vec![], vec![let_arg(s)], at);
            return (Rhs::Call(c), Ty::StrView);
        }
        // A `bytes` where a `View[u8]` is expected is a view of all its bytes.
        if let (Some(Ty::View(we)), Ty::Coll("bytes", _)) = (want, &t)
            && Ty::Fixed("u8").fits(we)
        {
            let b = self.tmp(&t, r, at);
            let c = call("std.encoding.view", vec![], vec![let_arg(b)], at);
            return (Rhs::Call(c), Ty::View(Box::new(Ty::Fixed("u8"))));
        }
        let (Some(Ty::View(we)), Ty::List(e) | Ty::MutView(e)) = (want, &t) else {
            return (r, t);
        };
        if !e.fits(we) {
            return (r, t);
        }
        let path = match t {
            Ty::List(_) => "std.list.view",
            _ => "std.mut_slices.view",
        };
        let e = (**e).clone();
        let xs = self.tmp(&t, r, at);
        let c = call(path, vec![e.targ()], vec![let_arg(xs)], at);
        (Rhs::Call(c), Ty::View(Box::new(e)))
    }

    /// `xs[a:b]` of the list `xs` where a `View[T]` is expected, or of the `str` `xs` where a
    /// `StrView` is: the view of `xs`, sliced, so it borrows `xs` as the source analysis says
    /// (`borrows.rs`) and copies nothing (#3000). A slice with a step, or one where no view is
    /// expected, is a new list or `str` as before.
    pub(super) fn slice_as_view(
        &mut self,
        xs: &Atom,
        t: &Ty,
        bounds: &[Option<Box<j::Expr>>; 3],
        want: Option<&Ty>,
        at: Span,
    ) -> R<Option<(Rhs, Ty)>> {
        let mut want = want;
        while let Some(Ty::Option(inner)) = want {
            want = Some(inner);
        }
        if bounds[2].is_some() {
            return Ok(None);
        }
        match (want, t) {
            (Some(Ty::View(we)), Ty::Coll("bytes", _)) if Ty::Fixed("u8").fits(we) => {
                let u8 = Ty::Fixed("u8");
                let c = call("std.encoding.view", vec![], vec![let_arg(xs.clone())], at);
                let v = self.tmp(&Ty::View(Box::new(u8.clone())), Rhs::Call(c), at);
                self.view_slice(v, &u8, false, bounds, at).map(Some)
            }
            (Some(Ty::View(we)), Ty::List(e)) if e.fits(we) => {
                let vt = Ty::View(e.clone());
                let c = call(
                    "std.list.view",
                    vec![e.targ()],
                    vec![let_arg(xs.clone())],
                    at,
                );
                let v = self.tmp(&vt, Rhs::Call(c), at);
                self.view_slice(v, e, false, bounds, at).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// `xs[start:stop]` of the view `xs` with elements `et`, a `MutView` when `mutable`.
    pub(super) fn view_slice(
        &mut self,
        xs: Atom,
        et: &Ty,
        mutable: bool,
        bounds: &[Option<Box<j::Expr>>; 3],
        at: Span,
    ) -> R<(Rhs, Ty)> {
        let (t, path) = if mutable {
            let t = Ty::MutView(Box::new(et.clone()));
            (t, "std.mut_slices.slice_clamped")
        } else {
            (Ty::View(Box::new(et.clone())), "std.slices.slice_clamped")
        };
        let Some(args) = self.view_bounds(xs.clone(), bounds, at)? else {
            return Ok((Rhs::Atom(xs), Ty::Err));
        };
        let c = call(path, vec![et.targ()], args, at);
        Ok((Rhs::Call(c), t))
    }

    /// The arguments of a view's `slice_clamped`: the view `xs` and its bounds, each `int |
    /// None`. A view is contiguous (4.5), so a step is E201 and `None`: `copy` the view and
    /// slice that.
    fn view_bounds(
        &mut self,
        xs: Atom,
        bounds: &[Option<Box<j::Expr>>; 3],
        at: Span,
    ) -> R<Option<Vec<Arg>>> {
        if let Some(step) = &bounds[2] {
            self.err(
                "E201",
                step.span,
                yan_diag::message("E201.slice_view_step", &[]),
            );
            return Ok(None);
        }
        let ends = self.slice_ends(&bounds[..2])?;
        Ok(Some(self.int_end_args(xs, ends, at)))
    }

    /// The ends of a slice, each lowered where an `int | None` is expected but not yet checked
    /// against it, so a `StrIndex` end (RFC 0175 D3) can still be told from an `int` one.
    pub(super) fn slice_ends(
        &mut self,
        bounds: &[Option<Box<j::Expr>>],
    ) -> R<Vec<Option<(Atom, Ty, Span)>>> {
        let opt = Ty::Option(Box::new(Ty::Int));
        let mut ends = Vec::new();
        for x in bounds {
            ends.push(match x {
                Some(x) => {
                    let (a, xt) = self.atom(x, Some(&opt))?;
                    Some((a, xt, x.span))
                }
                None => None,
            });
        }
        Ok(ends)
    }

    /// The arguments of a `slice_clamped`: `xs`, then each end checked as an `int | None`.
    pub(super) fn int_end_args(
        &mut self,
        xs: Atom,
        ends: Vec<Option<(Atom, Ty, Span)>>,
        at: Span,
    ) -> Vec<Arg> {
        let opt = Ty::Option(Box::new(Ty::Int));
        let mut args = vec![let_arg(xs)];
        for end in ends {
            let a = match end {
                Some((a, xt, sp)) => {
                    self.expect(&xt, &opt, sp);
                    a
                }
                None => Atom::Name("None".into(), at),
            };
            args.push(let_arg(a));
        }
        args
    }

    /// A view `a` passed to a std function where a `list[T]` is expected (`sum`, `enumerate`,
    /// `zip`, `reversed`, `list`) is passed as `copy` of the view (#2989): the std function only
    /// reads the list or returns a new one, so it sees the same elements, as `.iter()` is
    /// passed where an `iter[T]` is expected (R511). A user function's `list[T]` still takes no
    /// view (#2986 D3).
    pub(super) fn view_as_list(&mut self, want: &Ty, a: Atom, t: Ty, at: Span) -> (Atom, Ty) {
        let (Ty::List(_), Ty::View(e)) = (want, &t) else {
            return (a, t);
        };
        let e = (**e).clone();
        let c = call("std.list.of_view", vec![e.targ()], vec![let_arg(a)], at);
        let lt = Ty::List(Box::new(e));
        (self.tmp(&lt, Rhs::Call(c), at), lt)
    }

    /// A `StrView` `a` where `want`, a type that is no `StrView` and no type parameter, is
    /// expected (a std function's `str`, `show`, `in`, `for`, a `str` method): its copy, a `str`
    /// of the same chars. A user function's `str` takes no view, as its `list[T]` takes none.
    pub(super) fn str_of_view(&mut self, want: &Ty, a: Atom, t: Ty, at: Span) -> (Atom, Ty) {
        if t != Ty::StrView || matches!(want, Ty::StrView | Ty::Param(_)) {
            return (a, t);
        }
        let c = call("std.text.of_view", vec![], vec![let_arg(a)], at);
        (self.tmp(&Ty::Str, Rhs::Call(c), at), Ty::Str)
    }

    /// A `MutView` `a` passed to a std function whose parameter `want` is no `MutView`: the
    /// read-only view of the same run (`std.mut_slices.view`), which `view_as_list` and `as_iter`
    /// then take as they take any view.
    pub(super) fn mut_as_view(&mut self, want: &Ty, a: Atom, t: Ty, at: Span) -> (Atom, Ty) {
        let (Ty::MutView(e), false) = (&t, matches!(want, Ty::MutView(_))) else {
            return (a, t);
        };
        let e = (**e).clone();
        let c = call("std.mut_slices.view", vec![e.targ()], vec![let_arg(a)], at);
        let vt = Ty::View(Box::new(e));
        (self.tmp(&vt, Rhs::Call(c), at), vt)
    }

    /// `&e` where the parameter type `want` is a `MutView[T]` (4.5): the list `xs` becomes
    /// `std.list.mut_view(inout xs)`, a view of every element that writes them in place, and
    /// `&xs[a:b]` that view's slice; a `bytearray` is viewed as its bytes (R585), and a `MutView`
    /// passes as itself. A list in a field or an element
    /// is viewed where it lies, its indexes read before the call can change them (`written`). A
    /// list already in `lent` is not lent again: each slice of one call's list takes the one view,
    /// so Yan Core sees one loan of the list, as for slices of a `MutView` parameter.
    pub(super) fn mut_view_arg(
        &mut self,
        e: &j::Expr,
        want: &Ty,
        lent: &mut Vec<(Place, Atom)>,
        written: &HashSet<String>,
        sp: Span,
    ) -> R<(Atom, Ty)> {
        let (base, bounds) = match &e.kind {
            j::ExprKind::Slice(b, bounds, _) => (&**b, Some(bounds)),
            _ => (e, None),
        };
        let (pl, t) = self.place(base)?;
        let (make, el) = match &t {
            Ty::List(el) => ("std.list.mut_view", (**el).clone()),
            _ => ("std.encoding.bytearray.mut_view", Ty::Fixed("u8")),
        };
        let (a, t) = match &t {
            Ty::MutView(_) => (self.tmp(&t, Rhs::Proj(pl), sp), t),
            Ty::List(_) | Ty::Coll("bytearray", _) => {
                let mt = Ty::MutView(Box::new(el.clone()));
                if let Some((_, a)) = lent.iter().find(|(p, _)| same_place(p, &pl)) {
                    (a.clone(), mt)
                } else {
                    let targs = match &t {
                        Ty::List(_) => vec![el.targ()],
                        _ => Vec::new(),
                    };
                    let pl = self.pin_indexes(pl, written, sp);
                    let xs = match pl.projs.is_empty() {
                        true => {
                            let xs = Atom::Name(pl.root.clone(), pl.root_span);
                            Arg::Value(Conv::Inout, xs, sp)
                        }
                        false => Arg::Place(pl.clone(), sp),
                    };
                    let c = call(make, targs, vec![xs], sp);
                    let a = self.tmp(&mt, Rhs::Call(c), sp);
                    lent.push((pl, a.clone()));
                    (a, mt)
                }
            }
            _ => {
                self.expect(&t, want, sp);
                return Ok((Atom::Lit(Literal::Unit, sp), Ty::Err));
            }
        };
        let Some(bounds) = bounds else {
            return Ok((a, t));
        };
        let el = t.elem().cloned().expect("a view has elements");
        let (r, t) = self.view_slice(a, &el, true, bounds, sp)?;
        Ok((self.tmp(&t, r, sp), t))
    }

    /// `x in v` of the view `v` (R494): the view's `contains`, a std body called as a method.
    pub(super) fn view_contains(&mut self, v: Atom, x: Atom, xt: &Ty, at: Span) -> R<Rhs> {
        let name = |me: &mut Self, a: Atom, t: &Ty| match a {
            Atom::Name(n, _) => n,
            a => {
                let n = me.fresh("t");
                me.bind(&n, false, t, Rhs::Atom(a), at, at);
                n
            }
        };
        let expr = |n: String| j::Expr {
            kind: j::ExprKind::Name(n),
            span: at,
            paren: false,
        };
        let Atom::Name(vn, _) = v else {
            unreachable!("a view is a name")
        };
        let xn = name(self, x, xt);
        let arg = j::Arg {
            name: None,
            kind: j::ArgKind::Expr(expr(xn)),
            span: at,
        };
        let (r, _, _) = self.method(&expr(vn), "contains", at, &[arg], at)?;
        Ok(r)
    }

    /// `copy v` of the view at `p` with elements `e` (4.2): the owned list of copies.
    pub(super) fn copy_view(&mut self, p: Place, e: &Ty, at: Span) -> (Rhs, Ty) {
        let v = self.tmp(&Ty::View(Box::new(e.clone())), Rhs::Proj(p), at);
        let c = call("std.list.of_view", vec![e.targ()], vec![let_arg(v)], at);
        (Rhs::Call(c), Ty::List(Box::new(e.clone())))
    }

    /// Whether the place `target` is written through a `View`, which is read-only (4.5): E403 at
    /// the view. Each base on the way to the root is checked, so a field of an element counts.
    pub(super) fn view_write(&mut self, target: &j::Expr) -> bool {
        let mut e = target;
        while let j::ExprKind::Index(b, _) | j::ExprKind::Attr(b, ..) = &e.kind {
            if let Some(Ty::View(_)) = self.ty_of_local(b) {
                let msg = yan_diag::message("E403.view_read_only", &[("v", self.cx.text(b.span))]);
                self.err("E403", b.span, msg);
                return true;
            }
            e = b;
        }
        false
    }
}

/// The variable an `&` argument writes: the root of its place, and of `xs` in `&xs[a:b]`, a
/// `MutView` of `xs` (4.5).
pub(super) fn ref_root(x: &j::Expr) -> Option<&str> {
    match &x.kind {
        j::ExprKind::Slice(b, ..) => root(b),
        _ => root(x),
    }
}

/// Whether `a` and `b` are written alike, their spans aside.
fn same_place(a: &Place, b: &Place) -> bool {
    a.root == b.root
        && a.projs.len() == b.projs.len()
        && a.projs.iter().zip(&b.projs).all(|p| match p {
            (Proj::Field(a, _), Proj::Field(b, _)) => a == b,
            (Proj::Index(Atom::Name(a, _)), Proj::Index(Atom::Name(b, _)))
            | (Proj::Entry(Atom::Name(a, _), _), Proj::Entry(Atom::Name(b, _), _)) => a == b,
            (Proj::Index(Atom::Lit(a, _)), Proj::Index(Atom::Lit(b, _)))
            | (Proj::Entry(Atom::Lit(a, _), _), Proj::Entry(Atom::Lit(b, _), _)) => a == b,
            _ => false,
        })
}
