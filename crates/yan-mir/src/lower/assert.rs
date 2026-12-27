//! `assert` in native code (8.3, R885): a false bool panics with kind `assert`, the message of
//! `yan_rt::panic_text::assert` (the statement's line, and when the bool was bound by a
//! comparison both sides) and the operand fields of R796 and R883. Each side shows as
//! `yan_rt::panic_text::side_kind` says for its static type: a number as `repr` shows it inside a
//! container, text as its content, which the runtime cuts to an excerpt in a local debug run and
//! otherwise names by type, and anything else by its type name. The sides are built on the panic
//! path only, as the interpreter builds them. A side whose type is unknown here, or a number or
//! text `show` has no native lowering for, leaves the message without sides, so an `assert` never
//! refuses to compile over its message.

use super::*;
use yan_rt::panic_text::{Side, SideKind, side_kind};

/// How one side of an `assert` is passed to `yan_rt_assert_text`: its kind, its static type's
/// text and, for a number or text, its value's shape.
struct Plan {
    kind: SideKind,
    ty: String,
    shape: Option<Shape>,
}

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
        // How each side is shown is settled before any code is emitted, so a side that cannot be
        // shown leaves the message without sides and the comparison still compiles.
        let plans = sides
            .as_ref()
            .and_then(|[l, r]| Some([self.side_plan(l, r, want)?, self.side_plan(r, l, want)?]));
        let (ok, bad) = self.branch(t);
        self.cur = bad;
        let msg = match (&sides, plans) {
            (Some([l, r]), Some([lp, rp])) => {
                let codes = Side::code(lp.kind) | Side::code(rp.kind) << 8;
                let (l, r) = (self.shown_side(l, &lp)?, self.shown_side(r, &rp)?);
                self.rt(
                    RtFn::AssertText,
                    Ty::Ptr,
                    vec![
                        Operand::Int(i128::from(line)),
                        l,
                        r,
                        Operand::Int(codes.into()),
                    ],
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

    /// The type a comparison call names (`std.cmp.ne[T]`), the type of both its sides.
    pub(super) fn cmp_type(call: &y::Call) -> Option<&y::Type> {
        match call.targs.as_slice() {
            [y::TArg::Type(t)] => Some(t),
            _ => None,
        }
    }

    /// The static type of side `a` of a comparison whose other side is `other`, as the
    /// interpreter finds it: the type the call names; without one, a local's own or a literal's,
    /// and a name that is no local (a fieldless variant) takes the other side's.
    fn side_type(&self, a: &y::Atom, other: &y::Atom, want: Option<&y::Type>) -> Option<String> {
        if let Some(t) = want {
            return Some(yan_core::type_text(t));
        }
        let own = |me: &Self, x: &y::Atom| match x {
            y::Atom::Name(n, _) => me.tys.get(n).map(|t| yan_core::type_text(t)),
            y::Atom::Lit(l, _) => Some(l.type_text().to_owned()),
        };
        match a {
            y::Atom::Name(n, _) if !self.names.contains_key(n) => own(self, other),
            _ => own(self, a),
        }
    }

    /// How side `a` is shown, or `None` when it cannot be: its type is unknown, or it is a number
    /// or text whose shape `show` has no lowering for.
    fn side_plan(&self, a: &y::Atom, other: &y::Atom, want: Option<&y::Type>) -> Option<Plan> {
        let ty = self.side_type(a, other, want)?;
        let kind = side_kind(&ty);
        let shape = match kind {
            SideKind::Type => None,
            _ => {
                let want = want.map(|t| self.shape(t)).transpose().ok()?;
                let s = self.side_shape(a, other, want.as_ref())?;
                Some(s).filter(|s| self.showable(s))
            }
        };
        (kind == SideKind::Type || shape.is_some()).then_some(Plan { kind, ty, shape })
    }

    /// The shape of side `a` of a comparison, found without emitting code, as `atom_pair` finds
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

    /// Side `a` of a comparison as `plan` shows it: a fresh `Str` of a number's `repr` inside a
    /// container, of text's content, or the literal of the type name.
    fn shown_side(&mut self, a: &y::Atom, plan: &Plan) -> R<Operand> {
        let Some(s) = &plan.shape else {
            return Ok(self.lit(&plan.ty));
        };
        let v = match a {
            y::Atom::Name(n, _) if !self.names.contains_key(n) => self.atom(a, s)?,
            _ => self.atom_any(a)?.0,
        };
        self.show(&v, s, plan.kind == SideKind::Value)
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
