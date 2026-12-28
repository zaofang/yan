//! What a literal pattern tests in a column of a given shape, and when two pattern heads are the
//! same test.
//!
//! A pattern over a type-parameter scrutinee takes any pattern (R1558), so after
//! monomorphization a literal can meet a column whose type it does not fit: `()` at `T = i64`,
//! `'c'` or `1.5` at `T = i64`, `true` at `T = i64`. Such a literal names no value of the column
//! and its test fails, as the interpreter's value comparison does (#4545). `()` at `Unit` names
//! the one value there is and always succeeds.

use super::*;

/// The outcome of the literal pattern `l` on every value of shape `s`, when it is known without
/// a comparison: `Some(false)` where the literal is of another type than any type of that shape
/// (a bound literal of its kind is E201 there, R1558), `Some(true)` for `()` against `Unit`.
/// `None` where the value has to be compared, or the literal fits the shape in a way the
/// comparison in `pat` decides (an integer against an `f64`, a string against a `Path`).
pub(super) fn decided(l: &y::Literal, s: &Shape) -> Option<bool> {
    use y::Literal as L;
    let fits = match s {
        Shape::Scalar(Ty::Unit) => return Some(matches!(l, L::Unit)),
        Shape::Scalar(Ty::Int(_)) => matches!(l, L::Int(_)),
        Shape::Scalar(Ty::F64) => matches!(l, L::Int(_) | L::Float(_)),
        Shape::Scalar(Ty::Bool) => matches!(l, L::Bool(_)),
        Shape::Str => matches!(l, L::Str(_)),
        Shape::Char => matches!(l, L::Char(_)),
        _ => return None,
    };
    (!fits).then_some(false)
}

/// Whether `p` succeeds exactly when the test `h` does (`Some(true)`), never does
/// (`Some(false)`), or neither is known (`None`, also for a wildcard). A head is the same test
/// as itself, so the rows of `test_column`'s yes branch always lose the head they branched on
/// and every branch has fewer refutable heads than its parent: the decision tree is finite.
pub(super) fn same_test(h: &y::Pat, p: &y::Pat) -> Option<bool> {
    use y::Literal as L;
    match (h, p) {
        (y::Pat::Lit(_) | y::Pat::Range(..), _) if h == p => Some(true),
        (y::Pat::Lit(a), y::Pat::Lit(b)) => match (a, b) {
            // By value as sign and magnitude, so a `uint128` past `i128` compares too (#2937).
            (L::Int(x), L::Int(y)) => Some(y::int_parts(x)? == y::int_parts(y)?),
            (L::Str(x), L::Str(y)) => Some(x == y),
            (L::Bool(x), L::Bool(y)) => Some(x == y),
            _ => None,
        },
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_head_is_its_own_test() {
        for l in [
            y::Literal::Unit,
            y::Literal::Char('c'),
            y::Literal::Float("1.5".into()),
            y::Literal::Int("1".repeat(60)),
        ] {
            let p = y::Pat::Lit(l);
            assert_eq!(same_test(&p, &p.clone()), Some(true), "{p:?}");
        }
    }

    #[test]
    fn a_literal_of_another_type_never_matches() {
        let i64_ = Shape::Scalar(I64);
        assert_eq!(decided(&y::Literal::Unit, &i64_), Some(false));
        assert_eq!(decided(&y::Literal::Char('c'), &i64_), Some(false));
        assert_eq!(decided(&y::Literal::Bool(true), &i64_), Some(false));
        assert_eq!(
            decided(&y::Literal::Int("0".into()), &Shape::Str),
            Some(false)
        );
        assert_eq!(
            decided(&y::Literal::Unit, &Shape::Scalar(Ty::Unit)),
            Some(true)
        );
        assert_eq!(decided(&y::Literal::Int("0".into()), &i64_), None);
        assert_eq!(
            decided(&y::Literal::Int("0".into()), &Shape::Scalar(Ty::F64)),
            None
        );
        assert_eq!(decided(&y::Literal::Str("a".into()), &Shape::Path), None);
    }
}
