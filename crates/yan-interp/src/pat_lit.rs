//! A literal of a `match` or `let` pattern, at the type of the value it meets. A pattern is of
//! its scrutinee's type, and a literal or range pattern's literals fit that type as a literal
//! bound at it does (R1558): an integer literal at a binary float type is that float where its
//! value is exact (R656), and a float literal at `f32` is its decimal value rounded once to
//! binary32, never through binary64. The interpreter erases types, so a scalar value's variant
//! is its type: each literal is converted once, when the pattern is compiled, to each type a
//! variant stands for, by [`crate::literal_at::value`], the conversion every literal written at
//! a type takes, and a value meets the literal at its own type (#4549, #4559).

use std::cmp::Ordering;

use yan_core::ast::{Literal, uint128_value};

use crate::Value;

/// A pattern's literal: its text's value, and its value at `f64`, `f32` and `uint128`.
#[derive(Debug)]
pub(crate) struct PatLit {
    /// The value of the literal's text, which a value of any other variant meets: an integer
    /// type's `Int` (a `U128` past `i128`, #2937), `bool`, `char`, `Str`, `Unit`.
    text: Option<Value>,
    /// The literal at `f64`, `f32` and `uint128`; `None` where it names no value of that type,
    /// such as an integer literal not exact at the float type, or a negative one at `uint128`.
    f64: Option<f64>,
    f32: Option<f32>,
    u128: Option<u128>,
}

impl PatLit {
    pub(crate) fn new(l: &Literal) -> PatLit {
        let text = crate::literal(l).ok().or_else(|| match l {
            Literal::Int(s) => uint128_value(s).map(Value::U128),
            _ => None,
        });
        let at = |ty: &str| match l {
            Literal::Int(s) if yan_core::lit_fit::int_lit_fits(s, ty) != Some(true) => None,
            Literal::Int(_) | Literal::Float(_) => {
                crate::literal_at::value(l, &crate::literal_at::named(ty)).or_else(|| text.clone())
            }
            _ => None,
        };
        PatLit {
            f64: match at("f64") {
                Some(Value::Float(x)) => Some(x),
                _ => None,
            },
            f32: match at("f32") {
                Some(Value::F32(x)) => Some(x),
                _ => None,
            },
            u128: match at("u128") {
                Some(Value::U128(x)) => Some(x),
                _ => None,
            },
            text,
        }
    }

    /// Whether the literal is `v` at `v`'s type, by IEEE 754 equality at a float type (clause
    /// 5.11): `0` and `0.0` are `-0.0`, and nothing is a NaN.
    pub(crate) fn is(&self, v: &Value) -> bool {
        match v {
            Value::Float(x) => self.f64 == Some(*x),
            Value::F32(x) => self.f32 == Some(*x),
            Value::U128(x) => self.u128 == Some(*x),
            _ => self.text.as_ref() == Some(v),
        }
    }

    /// How the literal orders against `v` at `v`'s type; `None` where `v` is a NaN, the literal
    /// names no value of that type, or the type has no order a range pattern reads.
    pub(crate) fn order(&self, v: &Value) -> Option<Ordering> {
        match (v, &self.text) {
            (Value::Float(x), _) => self.f64?.partial_cmp(x),
            (Value::F32(x), _) => self.f32?.partial_cmp(x),
            (Value::U128(x), _) => Some(self.u128?.cmp(x)),
            (Value::Int(x), Some(Value::Int(n))) => Some(n.cmp(x)),
            (Value::Char(x), Some(Value::Char(c))) => Some(c.cmp(x)),
            _ => None,
        }
    }

    /// Whether `v` lies in the range `lo..=hi` at `v`'s type: both bounds included, so `-0.0`
    /// is in a range from `0`, and a NaN is in none.
    pub(crate) fn in_range(lo: &PatLit, hi: &PatLit, v: &Value) -> bool {
        lo.order(v).is_some_and(Ordering::is_le) && hi.order(v).is_some_and(Ordering::is_ge)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(s: &str) -> PatLit {
        PatLit::new(&Literal::Int(s.into()))
    }

    fn float(s: &str) -> PatLit {
        PatLit::new(&Literal::Float(s.into()))
    }

    /// A float literal at `f32` is its decimal value rounded once to binary32: `0.1` and `1.5`
    /// are the `f32` an expression literal gives, and `1.0000000596046448`, just above the
    /// midpoint of `1.0` and the next `f32`, is that next `f32`, where through binary64 it
    /// rounds to the midpoint and then, ties to even, to `1.0` (double rounding).
    #[test]
    fn a_float_literal_at_f32_rounds_once() {
        let s = "1.0000000596046448";
        let once: f32 = s.parse().unwrap();
        let twice = s.parse::<f64>().unwrap() as f32;
        assert_ne!(once, twice, "the literal rounds twice through binary64");
        assert_eq!(once, 1.0 + f32::EPSILON);
        assert!(float(s).is(&Value::F32(once)));
        assert!(!float(s).is(&Value::F32(twice)));
        for (s, x) in [
            ("0.1", 0.1_f32),
            ("1.5", 1.5),
            ("-2.25", -2.25),
            ("1_0.5", 10.5),
        ] {
            assert!(float(s).is(&Value::F32(x)), "{s}");
            assert!(!float(s).is(&Value::F32(-x)), "{s}");
        }
        assert!(float("0.0").is(&Value::F32(-0.0)));
        assert!(!float("0.0").is(&Value::F32(f32::NAN)));
        // At `f64` the same text is the binary64 nearest it, as `0.1` at `f64` is not `0.1f32`.
        assert!(float("0.1").is(&Value::Float(0.1)));
        assert!(!float("0.1").is(&Value::Float(f64::from(0.1_f32))));
        assert!(!float("1.5").is(&Value::Int(1)));
    }

    /// An integer literal at `f32` is that float only where exact (R656), and at `uint128` its
    /// value, a negative one none; `vm`'s tests cover `f64`.
    #[test]
    fn an_integer_literal_meets_f32_and_uint128_by_exact_value() {
        assert!(int("-3").is(&Value::F32(-3.0)));
        assert!(int("16777216").is(&Value::F32(16_777_216.0)));
        assert!(!int("16777217").is(&Value::F32(16_777_216.0)));
        assert!(int("0").is(&Value::F32(-0.0)));
        assert!(!int("0").is(&Value::F32(f32::NAN)));
        assert!(int("5").is(&Value::U128(5)));
        assert!(int("0x10").is(&Value::U128(16)));
        assert!(!int("-1").is(&Value::U128(u128::MAX)));
        assert!(int("-1").is(&Value::Int(-1)));
    }

    /// A range pattern compares at the value's type, both bounds included: integer bounds at
    /// `f64` and `f32`, float bounds, `uint128` and `char`; `-0.0` is in a range from `0` and a
    /// NaN in none.
    #[test]
    fn a_range_compares_at_the_values_type() {
        let r = |lo: PatLit, hi: PatLit, v: Value| PatLit::in_range(&lo, &hi, &v);
        for v in [Value::Float(0.0), Value::Float(1.0), Value::Float(3.0)] {
            assert!(r(int("0"), int("3"), v.clone()), "{v:?}");
        }
        for v in [Value::F32(-0.0), Value::F32(2.5), Value::F32(3.0)] {
            assert!(r(int("0"), int("3"), v.clone()), "{v:?}");
        }
        assert!(r(int("0"), int("3"), Value::Float(-0.0)));
        for v in [
            Value::Float(f64::from_bits(3.0_f64.to_bits() + 1)),
            Value::Float(-1e-300),
            Value::Float(f64::NAN),
            Value::Float(f64::INFINITY),
            Value::F32(f32::NAN),
            Value::F32(f32::from_bits(3.0_f32.to_bits() + 1)),
        ] {
            assert!(!r(int("0"), int("3"), v.clone()), "{v:?}");
        }
        assert!(r(int("0"), int("3"), Value::Int(3)));
        assert!(!r(int("0"), int("3"), Value::Int(4)));
        assert!(r(float("0.5"), float("1.5"), Value::Float(1.5)));
        assert!(!r(float("0.5"), float("1.5"), Value::Float(0.25)));
        assert!(r(float("0.1"), float("0.2"), Value::F32(0.1)));
        assert!(!r(
            float("0.1"),
            float("0.2"),
            Value::F32(f32::from_bits(0.1_f32.to_bits() - 1))
        ));
        let big = "170141183460469231731687303715884105728";
        assert!(r(int("0"), int(big), Value::U128(5)));
        assert!(r(int("0"), int(big), Value::U128(1 << 127)));
        assert!(!r(int("0"), int(big), Value::U128((1 << 127) + 1)));
        let c = |c| PatLit::new(&Literal::Char(c));
        assert!(r(c('a'), c('z'), Value::Char('q')));
        assert!(!r(c('a'), c('z'), Value::Char('A')));
        // A bound not exact at the type names no value of it, so the range holds none.
        assert!(!r(int("0"), int("16777217"), Value::F32(1.0)));
    }
}
