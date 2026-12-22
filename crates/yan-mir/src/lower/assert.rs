//! `assert` in native code (8.3, R885): a false bool panics with kind `assert`, the message of
//! `yan_rt::panic_text::assert` (the statement's line, and when the bool was bound by a comparison
//! both sides as `repr` shows them inside a container) and the operand fields of R796 and R883.
//! The sides are shown on the panic path only, as the interpreter shows them. A side whose type
//! `show` has no native lowering for (a channel end, an actor handle, ...) leaves the message
//! without sides, so an `assert` never refuses to compile over its message.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// `assert e` at source line `line`.
    pub(super) fn assert_stmt(&mut self, e: &y::Expr, line: u32) -> R<()> {
        let (sides, want) = match e {
            y::Expr::Atom(y::Atom::Name(n, _)) => match self.cmps.get(n).cloned() {
                Some((sides, want)) => (Some(sides), want),
                None => (None, None),
            },
            _ => (None, None),
        };
        let t = self.expr(e)?;
        let mut fields = Vec::new();
        for (name, a) in [("left", 0), ("right", 1)]
            .into_iter()
            .filter_map(|(n, i)| sides.as_ref().map(|s| (n, s[i].clone())))
        {
            if let Some(v) = self.scalar_field(&a) {
                fields.push((name.to_owned(), v));
            }
        }
        let mut seen = Vec::new();
        for a in sides.iter().flatten() {
            if let y::Atom::Name(n, _) = a
                && !seen.contains(n)
            {
                seen.push(n.clone());
                if let Some(v) = self.scalar_field(a) {
                    fields.push((n.clone(), v));
                }
            }
        }
        let fields = fields.into_iter().map(|(n, v)| (self.lit(&n), v)).collect();
        // Whether both sides can be shown is settled before any code is emitted: a side whose
        // type is unknown here or that `show` has no lowering for leaves the message without
        // sides, as before R885, and the comparison still compiles.
        let shown = sides.as_ref().and_then(|[l, r]| {
            let ls = self.side_shape(l, r, want.as_ref())?;
            let rs = self.side_shape(r, l, want.as_ref())?;
            (Self::showable(&ls) && Self::showable(&rs)).then_some([ls, rs])
        });
        let (ok, bad) = self.branch(t);
        self.cur = bad;
        let msg = match (&sides, shown) {
            (Some([l, r]), Some([ls, rs])) => {
                let (l, r) = (self.shown_side(l, &ls)?, self.shown_side(r, &rs)?);
                self.rt(
                    RtFn::AssertText,
                    Ty::Ptr,
                    vec![Operand::Int(i128::from(line)), l, r],
                )
            }
            _ => self.lit(&yan_rt::panic_text::assert(line, None)),
        };
        self.finish(Term::PanicFields {
            kind: "assert",
            fields,
            msg: Some(msg),
        });
        self.cur = ok;
        Ok(())
    }

    /// The type a comparison call names (`std.cmp.ne[T]`), if it names one. Only the `assert`
    /// message reads it, so a type argument that is not one shape is no type.
    pub(super) fn cmp_type(&self, call: &y::Call) -> Option<Shape> {
        self.targ(call).ok().flatten()
    }

    /// The type of side `a` of a comparison, found without emitting code, as `atom_pair` finds
    /// it: a local's or a literal's own; a name that is no local (a fieldless variant) takes the
    /// other side's, or the type the call names (`want`) when the other side is one too. `None`
    /// when that type has no such variant.
    fn side_shape(&self, a: &y::Atom, other: &y::Atom, want: Option<&Shape>) -> Option<Shape> {
        let own = |me: &Self, x: &y::Atom| match x {
            y::Atom::Name(n, _) => me.names.get(n).map(|v| v.shape.clone()),
            y::Atom::Lit(l, _) => Some(literal_shape(l)),
        };
        match a {
            y::Atom::Name(n, _) if !self.names.contains_key(n) => {
                let s = match other {
                    y::Atom::Name(m, _) if !self.names.contains_key(m) => want.cloned()?,
                    _ => own(self, other)?,
                };
                s.variant(n).is_some().then_some(s)
            }
            _ => own(self, a),
        }
    }

    /// Side `a` of a comparison, of type `s`, as `repr` shows it inside a container: a fresh
    /// `Str`. `s` is one `showable` is true of.
    fn shown_side(&mut self, a: &y::Atom, s: &Shape) -> R<Operand> {
        let v = match a {
            y::Atom::Name(n, _) if !self.names.contains_key(n) => self.atom(a, s)?,
            _ => self.atom_any(a)?.0,
        };
        self.show(&v, s, true)
    }

    /// A drop of `n` ends what an `assert` can show of the comparisons that read it, as in the
    /// interpreter: the sides would name a dropped value.
    pub(super) fn forget_sides(&mut self, n: &str) {
        self.cmps.retain(|_, (sides, _)| {
            !sides
                .iter()
                .any(|a| matches!(a, y::Atom::Name(m, _) if m == n))
        });
    }
}

/// The type of a literal, as `Fn::literal` gives it.
fn literal_shape(l: &y::Literal) -> Shape {
    match l {
        y::Literal::Int(_) => Shape::Scalar(I64),
        y::Literal::Float(_) => Shape::Scalar(Ty::F64),
        y::Literal::Bool(_) => Shape::Scalar(Ty::Bool),
        y::Literal::Unit => Shape::Scalar(Ty::Unit),
        y::Literal::Str(_) => Shape::Str,
        y::Literal::Char(_) => Shape::Char,
    }
}
