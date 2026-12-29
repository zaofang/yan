//! An integer literal where a call takes another type than `int` is a value of that type (3.4,
//! R656), as at a typed `let` (`Fn::atom`), a module constant (`consts`) and a declared
//! function's parameter (`user_args`). A scalar op's operands and a std function's parameters
//! have no shape the lowering of the call reads them at, so an arm that lowers a literal by
//! itself (`atom_any`, `scalar1`, the literal side of `atom_pair`) typed it `int`: a float op
//! read its integer bits (#4558) and `std.cmp.eq[i128](let 12, let a)` compared one word of `a`
//! with an `i64` (#4567). [`Fn::literal_call`] lowers each such literal at its parameter's shape
//! once, before any arm reads the call, and passes it as a binding of that shape, as a typed
//! `let` would: every operand of `<op>_f64` and `trunc_f64_<int>`, and every std parameter whose
//! declared type at the call's type arguments (`yan_core::std_call::params`) is `f64` or a
//! fixed-width integer type other than `int`, written so or over a type parameter the call
//! gives one (`std.cmp.eq[f64]`, `std.cmp.lt[u64]`, `std.prelude.abs[i128]`). [`int_at_f64`] is
//! the one conversion to `f64`; `Fn::atom` makes each value.

use super::*;

/// Integer literal `s` at `f64`: its value rounded once, ties to even, which is exact wherever
/// R656 types it; `-0` is `+0.0`, the integer zero's float.
pub(super) fn int_at_f64(s: &str) -> R<f64> {
    Ok(parse_int(s)? as f64)
}

impl Fn<'_, '_> {
    /// Lowers `c` with each integer literal it passes at another shape than `int`'s bound at that
    /// shape for the call, and true; false where it passes none, or calls a function the program
    /// declares, whose arguments take their parameters' shapes.
    pub(super) fn literal_call(&mut self, c: &y::Call, dst: &Option<Var>) -> R<bool> {
        let int =
            |a: &y::Arg| matches!(a, y::Arg::Value(_, y::Atom::Lit(y::Literal::Int(_), _), _));
        if !c.args.iter().any(int)
            || self
                .mono
                .borrow()
                .by_name
                .contains_key(&key(&c.path, &c.targs))
        {
            return Ok(false);
        }
        let at = self.param_shapes(c);
        let mut out = c.clone();
        let mut bound = Vec::new();
        for (a, want) in out.args.iter_mut().zip(at) {
            let (y::Arg::Value(_, atom @ y::Atom::Lit(y::Literal::Int(_), _), _), Some(want)) =
                (a, want)
            else {
                continue;
            };
            let v = self.atom(atom, &want)?;
            let var = self.var(want);
            self.copy_to(&var.locals.clone(), v);
            // No source name has a `%`, so the binding shadows none.
            let name = format!("%{}", var.locals[0]);
            let sp = match atom {
                y::Atom::Lit(_, sp) | y::Atom::Name(_, sp) => *sp,
            };
            *atom = y::Atom::Name(name.clone(), sp);
            bound.push((name.clone(), self.names.insert(name, var)));
        }
        if bound.is_empty() {
            return Ok(false);
        }
        let r = self.call(&out, dst.clone());
        for (name, outer) in bound.into_iter().rev() {
            match outer {
                Some(v) => self.names.insert(name, v),
                None => self.names.remove(&name),
            };
        }
        r.map(|()| true)
    }

    /// The shape each argument of `c` takes, in order, where an integer literal there is not an
    /// `int`: `f64`, or a fixed-width integer type of another width or sign. Empty for a call of
    /// anything but a std function or a float scalar op.
    fn param_shapes(&self, c: &y::Call) -> Vec<Option<Shape>> {
        let name = c.path.join(".");
        if scalar_operand_f64(&name) {
            return vec![Some(Shape::Scalar(Ty::F64)); c.args.len()];
        }
        let Some(id) = registry::id(&name) else {
            return Vec::new();
        };
        let not_int = |s: &Shape| match s {
            Shape::Scalar(Ty::F64) => true,
            Shape::Scalar(t @ Ty::Int(_)) => *t != I64,
            Shape::Rec(n, _) => matches!(n.as_str(), "i128" | "u128"),
            _ => false,
        };
        (yan_core::std_call::params(id, &c.targs).iter())
            .map(|t| {
                let s = self.shape(t.as_ref()?).ok()?;
                not_int(&s).then_some(s)
            })
            .collect()
    }
}

/// A scalar op whose operands are all `f64`: `<op>_f64` and `trunc_f64_<int>` (RFC 0172 D1).
/// `to_f64_<int>` takes its integer type, and `f32` has no native code (E017).
fn scalar_operand_f64(name: &str) -> bool {
    if name.contains('.') {
        return false;
    }
    if let Some(to) = name.strip_prefix("trunc_f64_") {
        return yan_std::intrinsics::is_int(to);
    }
    name.strip_suffix("_f64")
        .is_some_and(|op| !op.contains('_'))
        && yan_std::intrinsics::lookup(name).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [`int_at_f64`] rounds once, ties to even, bit for bit: an exact value, two rounded to even,
    /// a negative zero, a hex literal and the extremes of `i128`.
    #[test]
    fn an_int_literal_at_f64_rounds_once_ties_to_even() {
        let cases = [
            ("1", 1.0),
            ("-3", -3.0),
            ("-0", 0.0),
            ("0x10", 16.0),
            ("9007199254740993", 9007199254740992.0),
            ("9007199254740995", 9007199254740996.0),
            ("170141183460469231731687303715884105727", 2f64.powi(127)),
            (
                "-170141183460469231731687303715884105728",
                -(2f64.powi(127)),
            ),
        ];
        for (s, want) in cases {
            let x = int_at_f64(s).unwrap();
            assert_eq!(x.to_bits(), f64::to_bits(want), "{s}");
        }
    }
}
