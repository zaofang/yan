//! An integer literal where a call takes `f64` is that float (3.4, R656), as at a typed `let`
//! (`Fn::atom`), a module constant (`consts`) and a declared function's parameter (`user_args`).
//! A scalar op's operands and a std function's parameters have no shape the lowering of the call
//! reads them at, so [`Fn::literal_args`] gives each such literal its float before the call is
//! lowered (#4558): an `<op>_f64` operand, the operand of `trunc_f64_<int>`, a parameter a std
//! declaration writes `float`, and one over a type parameter the call gives `f64`
//! (`std.cmp.eq[f64]`). [`int_at_f64`] is the one conversion each of them uses.

use super::*;

/// Integer literal `s` at `f64`: its value rounded once, ties to even, which is exact wherever
/// R656 types it; `-0` is `+0.0`, the integer zero's float.
pub(super) fn int_at_f64(s: &str) -> R<f64> {
    Ok(parse_int(s)? as f64)
}

impl Fn<'_, '_> {
    /// `c` with each integer literal it passes where its callee takes `f64` written as the float
    /// literal of [`int_at_f64`]; `None` where it passes none, or calls a function the program
    /// declares, whose arguments take their parameters' shapes.
    pub(super) fn literal_args(&self, c: &y::Call) -> R<Option<y::Call>> {
        let int =
            |a: &y::Arg| matches!(a, y::Arg::Value(_, y::Atom::Lit(y::Literal::Int(_), _), _));
        if !c.args.iter().any(int) {
            return Ok(None);
        }
        let at = f64_params(c);
        let int_at = |k: usize| match c.args.get(k) {
            Some(y::Arg::Value(_, y::Atom::Lit(y::Literal::Int(s), sp), _)) => {
                at.get(k).copied().unwrap_or(false).then_some((s, *sp))
            }
            _ => None,
        };
        if !(0..c.args.len()).any(|k| int_at(k).is_some())
            || self
                .mono
                .borrow()
                .by_name
                .contains_key(&key(&c.path, &c.targs))
        {
            return Ok(None);
        }
        let mut out = c.clone();
        for (k, a) in out.args.iter_mut().enumerate() {
            if let (Some((s, sp)), y::Arg::Value(_, atom, _)) = (int_at(k), a) {
                // `{:?}` is the shortest text that reads back as the same `f64`.
                let x = int_at_f64(s)?;
                *atom = y::Atom::Lit(y::Literal::Float(format!("{x:?}")), sp);
            }
        }
        Ok(Some(out))
    }
}

/// Whether each argument of `c`, in order, is at `f64`. Empty for a call of anything else.
fn f64_params(c: &y::Call) -> Vec<bool> {
    let name = c.path.join(".");
    if scalar_operand_f64(&name) {
        return vec![true; c.args.len()];
    }
    let Some(id) = registry::id(&name) else {
        return Vec::new();
    };
    (yan_core::std_call::params(id, &c.targs).iter())
        .map(|t| t.as_ref().is_some_and(is_f64))
        .collect()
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

fn is_f64(t: &y::Type) -> bool {
    match t {
        y::Type::Named(n) => {
            n.args.is_empty() && matches!(n.path.as_slice(), [p] if p == "f64" || p == "float")
        }
        y::Type::Refined { ty, .. } => is_f64(ty),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The float literal [`Fn::literal_args`] writes reads back as [`int_at_f64`]'s value, bit
    /// for bit, which `Fn::literal` parses: an exact one, one rounded to even, a negative zero,
    /// a hex literal and the extremes of `i128`.
    #[test]
    fn the_written_float_reads_back_as_the_conversion() {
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
            let back: f64 = format!("{x:?}").parse().unwrap();
            assert_eq!(back.to_bits(), x.to_bits(), "{s}");
        }
    }
}
