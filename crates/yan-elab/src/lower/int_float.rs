//! Conversions between `float` and the integer types (RFC 0172 D1, D2): `float(x)` of any
//! integer type and `trunc_as[T](x)` into any, each one `to_f64_<type>` or `trunc_f64_<type>`
//! intrinsic that converts directly with one rounding or one range check.

use super::*;

/// The 128-bit integer types, whose conversions wait for native 128-bit integers (see #2905).
fn wide_128(t: &Ty) -> bool {
    matches!(t, Ty::Fixed("i128" | "u128"))
}

impl Lower<'_, '_, '_> {
    /// `float(x)` of an integer `x` that is not an `int`: rounded once to `float`, ties to even;
    /// a `bigint` past binary64 gives an infinity (IEEE 754 clause 5.4.1).
    pub(super) fn float_of_int(&mut self, a: Atom, t: &Ty, at: Span) -> R<(Rhs, Ty)> {
        if wide_128(t) {
            let t = self.ty_text(t);
            return unsupported(yan_diag::message("E017.float_int128", &[("t", &t)]));
        }
        let ty = t.scalar().expect("an integer");
        let c = call(&format!("to_f64_{ty}"), vec![], vec![let_arg(a)], at);
        Ok((Rhs::Call(c), Ty::Float))
    }

    /// `trunc_as[T](x)`: the `float` `x` truncated toward zero into the integer type `T`, `bigint`
    /// included; NaN or a result outside `T` panics `overflow` (IEEE 754 clause 5.8, R1384).
    pub(super) fn trunc_as(
        &mut self,
        to: &j::Expr,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        let Some(xs) = self.positional(args, 1, "trunc_as", at)? else {
            return Ok(err);
        };
        let j::ExprKind::Name(tn) = &to.kind else {
            return unsupported(yan_diag::message("E017.conversion_target_integer", &[]));
        };
        let target = crate::ty::builtin(&core_type_name(tn), &[]);
        let Some(target) = target.filter(is_integer) else {
            return unsupported(yan_diag::message("E017.conversion_anything_but", &[]));
        };
        let (a, from) = self.atom(xs[0], None)?;
        if from == Ty::Err {
            return Ok(err);
        }
        if from != Ty::Float {
            self.err(
                "E201",
                xs[0].span,
                yan_diag::message("E201.trunc_converts_float", &[("from", &from.to_string())]),
            );
            return Ok(err);
        }
        if wide_128(&target) {
            let t = self.ty_text(&target);
            return unsupported(yan_diag::message("E017.float_int128", &[("t", &t)]));
        }
        let ty = target.scalar().expect("an integer");
        let c = call(&format!("trunc_f64_{ty}"), vec![], vec![let_arg(a)], at);
        Ok((Rhs::Call(c), target, None))
    }
}
