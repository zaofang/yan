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
        let (Some(Ty::View(we)), Ty::List(e)) = (want, &t) else {
            return (r, t);
        };
        if !e.fits(we) {
            return (r, t);
        }
        let e = (**e).clone();
        let xs = self.tmp(&t, r, at);
        let c = call("std.list.view", vec![e.targ()], vec![let_arg(xs)], at);
        (Rhs::Call(c), Ty::View(Box::new(e)))
    }

    /// `xs[start:stop]` of the view `xs` with elements `et`. A view is contiguous (4.5), so a step
    /// is E201: `copy` the view to a list and slice that.
    pub(super) fn view_slice(
        &mut self,
        xs: Atom,
        et: &Ty,
        bounds: &[Option<Box<j::Expr>>; 3],
        at: Span,
    ) -> R<(Rhs, Ty)> {
        let t = Ty::View(Box::new(et.clone()));
        if let Some(step) = &bounds[2] {
            self.err(
                "E201",
                step.span,
                yan_diag::message("E201.slice_view_step", &[]),
            );
            return Ok((Rhs::Atom(xs), Ty::Err));
        }
        let opt = Ty::Option(Box::new(Ty::Int));
        let mut args = vec![let_arg(xs)];
        for x in bounds.iter().take(2) {
            let a = match x {
                Some(x) => {
                    let (a, xt) = self.atom(x, Some(&opt))?;
                    self.expect(&xt, &opt, x.span);
                    a
                }
                None => Atom::Name("None".into(), at),
            };
            args.push(let_arg(a));
        }
        let c = call("std.view.slice_clamped", vec![et.targ()], args, at);
        Ok((Rhs::Call(c), t))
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
