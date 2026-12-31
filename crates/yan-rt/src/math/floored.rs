//! The floored quotient and remainder of two floats and the IEEE quotient of `remquo` (RFC 0171).
//!
//! `floor_div(x, y)` is the floor of the exact quotient x/y and `floor_mod(x, y)` the exact
//! x − y·floor(x/y), each rounded once in the requested mode. Neither is the floor of the rounded
//! `x / y`: `23.8 / -0.7` rounds to −34.0, but the exact quotient is just below −34, so its floor
//! is −35. The quotient comes from integer division of the significands, never from a float
//! division. A NaN result is always the canonical NaN (RFC 0170), built from its bits.

#[allow(unused_imports)]
use crate::os::prelude::*;
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

use super::{Mode, exact, parts, round};
use crate::nan;

/// The integer part and remainder of |x/y| for finite nonzero `x` and `y`: `(q, r, den)` with
/// |x/y| = q + r/den and 0 <= r < den.
fn quotient(x: f64, y: f64) -> (BigUint, BigUint, BigUint) {
    let ((_, mx, ex), (_, my, ey)) = (parts(x), parts(y));
    let d = ex - ey;
    let (num, den) = if d >= 0 {
        (BigUint::from(mx) << d as usize, BigUint::from(my))
    } else {
        (BigUint::from(mx), BigUint::from(my) << (-d) as usize)
    };
    let (q, r) = (&num / &den, &num % &den);
    (q, r, den)
}

/// A zero with the sign of `neg`.
fn zero(neg: bool) -> f64 {
    if neg { -0.0 } else { 0.0 }
}

/// An infinity with the sign of `neg`.
fn inf(neg: bool) -> f64 {
    if neg {
        f64::NEG_INFINITY
    } else {
        f64::INFINITY
    }
}

/// The floor of the exact quotient x/y, rounded once in `mode`.
pub fn floor_div(x: f64, y: f64, mode: Mode) -> f64 {
    let neg = x.is_sign_negative() != y.is_sign_negative();
    if x.is_nan() || y.is_nan() {
        return nan::F64;
    }
    if y == 0.0 {
        // `floor` of IEEE division's divideByZero result; 0/0 is invalid.
        return if x == 0.0 { nan::F64 } else { inf(neg) };
    }
    if x.is_infinite() {
        return if y.is_infinite() { nan::F64 } else { inf(neg) };
    }
    if x == 0.0 {
        return zero(neg);
    }
    if y.is_infinite() {
        // The exact quotient is an infinitesimal of the sign of x/y: its floor is 0 or −1.
        return if neg { -1.0 } else { 0.0 };
    }
    let (q, r, _) = quotient(x, y);
    // floor(−(q + f)) = −(q + 1) when the fraction f is not zero.
    let m = if neg && !r.is_zero() { q + 1u32 } else { q };
    if m.is_zero() {
        return zero(neg);
    }
    round(neg, &m, 0, false, mode)
}

/// The exact x − y·floor(x/y), rounded once in `mode`: zero or of the sign of y.
pub fn floor_mod(x: f64, y: f64, mode: Mode) -> f64 {
    if x.is_nan() || y.is_nan() || y == 0.0 || x.is_infinite() {
        return nan::F64;
    }
    let y_neg = y.is_sign_negative();
    if x == 0.0 {
        return zero(y_neg);
    }
    if y.is_infinite() {
        // x − ∞·floor(x/∞): x when the signs agree; when they differ floor is −1 and the exact
        // remainder is x + y, an infinity.
        return if x.is_sign_negative() == y_neg { x } else { y };
    }
    // `fmod` is exact (C23 F.10.7.1), so f has the sign of x and |f| < |y|.
    let f = x % y;
    if f == 0.0 {
        return zero(y_neg);
    }
    if f.is_sign_negative() == y_neg {
        return f;
    }
    // The signs differ: the floored remainder is f + y exactly, rounded once.
    exact(f + y, &[f, y], &[(f, 1.0), (y, 1.0)], mode)
}

/// The quotient part of `remquo(x, y)`: the sign of x/y and |n| mod 2^63, where n is the integer
/// nearest the exact x/y, ties to even; 0 where `remainder(x, y)` is NaN or n is 0.
pub fn remquo_q(x: f64, y: f64) -> i64 {
    if !x.is_finite() || y.is_nan() || y == 0.0 || x == 0.0 || y.is_infinite() {
        return 0;
    }
    let (q, r, den) = quotient(x, y);
    let twice = r << 1u32;
    let up = twice > den || (twice == den && q.bit(0));
    let n = if up { q + 1u32 } else { q };
    let low = (n & BigUint::from(u64::MAX >> 1))
        .to_i64()
        .expect("63 bits fit an i64");
    if x.is_sign_negative() != y.is_sign_negative() {
        -low
    } else {
        low
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const NEAREST: Mode = Mode::Nearest;

    fn bits(a: f64, b: f64) -> bool {
        a.to_bits() == b.to_bits()
    }

    /// Cases computed with Python's `fractions` (exact floor, then one rounding).
    #[test]
    fn floored_against_exact_values() {
        let cases: &[(f64, f64, f64, f64)] = &[
            (5.5, 2.0, 2.0, 1.5),
            (-5.5, 2.0, -3.0, 0.5),
            (5.5, -2.0, -3.0, -0.5),
            (-5.5, -2.0, 2.0, -1.5),
            (-0.1, 1.0, -1.0, 0.9),
            (-1e-300, 1.0, -1.0, 1.0),
            (23.8, -0.7, -35.0, -0.6999999999999977),
            (6.0, 0.1, 59.0, 0.09999999999999967),
            (11.0, 1.1, 9.0, 1.0999999999999992),
            (
                -8.132489113199344e-11,
                5.261119392326845e-27,
                -15457716327556242.0,
                2.4746687541897065e-27,
            ),
            (7.0, 2.0, 3.0, 1.0),
            (-7.0, 2.0, -4.0, 1.0),
            (1e308, 1e-308, f64::INFINITY, 3.498445546245627e-309),
        ];
        for &(x, y, q, r) in cases {
            assert!(bits(floor_div(x, y, NEAREST), q), "{x} // {y}");
            assert!(bits(floor_mod(x, y, NEAREST), r), "{x} % {y}");
        }
    }

    #[test]
    fn directed_modes_bracket_and_toward_zero_stays_below_y() {
        let r = floor_mod(-1e-300, 1.0, Mode::Zero);
        assert!(r < 1.0 && r == 1.0f64.next_down(), "{r}");
        assert!(bits(
            floor_mod(-1e-300, 1.0, Mode::Down),
            1.0f64.next_down()
        ));
        assert!(bits(floor_mod(-1e-300, 1.0, Mode::Up), 1.0));
        assert!(bits(
            floor_mod(1e-300, -1.0, Mode::Zero),
            -(1.0f64.next_down())
        ));
        // A quotient above 2^53 rounds in the mode.
        let q = floor_div(1e300, 3.0, Mode::Down);
        assert!(q <= floor_div(1e300, 3.0, Mode::Up));
    }

    #[test]
    fn special_values_and_zero_signs() {
        let (inf, nan) = (f64::INFINITY, f64::NAN);
        for (x, y, q, r) in [
            (nan, 1.0, nan::F64, nan::F64),
            (1.0, nan, nan::F64, nan::F64),
            (1.0, 0.0, inf, nan::F64),
            (-1.0, 0.0, -inf, nan::F64),
            (1.0, -0.0, -inf, nan::F64),
            (0.0, 0.0, nan::F64, nan::F64),
            (inf, 2.0, inf, nan::F64),
            (-inf, 2.0, -inf, nan::F64),
            (inf, inf, nan::F64, nan::F64),
            (0.0, 3.0, 0.0, 0.0),
            (-0.0, 3.0, -0.0, 0.0),
            (0.0, -3.0, -0.0, -0.0),
            (-0.0, -3.0, 0.0, -0.0),
            (0.0, -inf, -0.0, -0.0),
            (5.0, inf, 0.0, 5.0),
            (-5.0, -inf, 0.0, -5.0),
            (-5.0, inf, -1.0, inf),
            (5.0, -inf, -1.0, -inf),
            (4.0, 2.0, 2.0, 0.0),
            (-4.0, 2.0, -2.0, 0.0),
            (4.0, -2.0, -2.0, -0.0),
            (0.5, 2.0, 0.0, 0.5),
            (-0.5, -2.0, 0.0, -0.5),
        ] {
            assert!(bits(floor_div(x, y, NEAREST), q), "{x} // {y}");
            assert!(bits(floor_mod(x, y, NEAREST), r), "{x} % {y}");
        }
    }

    /// 400 random pairs (raw bit patterns, subnormals, wide exponents, short decimals) against
    /// Python `fractions`, every mode: `floored_cases.txt`.
    #[test]
    fn floored_against_fractions_in_every_mode() {
        let modes = [Mode::Nearest, Mode::Up, Mode::Down, Mode::Zero];
        let f = |s: &str| f64::from_bits(u64::from_str_radix(s, 16).expect("hex bits"));
        let mut n = 0;
        for line in include_str!("floored_cases.txt").lines() {
            if line.starts_with('#') {
                continue;
            }
            let w: Vec<&str> = line.split(' ').collect();
            let (x, y) = (f(w[0]), f(w[1]));
            for (i, &m) in modes.iter().enumerate() {
                let (q, r) = (f(w[2 + 2 * i]), f(w[3 + 2 * i]));
                assert!(bits(floor_div(x, y, m), q), "{x:e} // {y:e} {m:?}");
                assert!(bits(floor_mod(x, y, m), r), "{x:e} % {y:e} {m:?}");
            }
            assert_eq!(remquo_q(x, y).to_string(), w[10], "remquo {x:e} {y:e}");
            n += 1;
        }
        assert_eq!(n, 400);
    }

    #[test]
    fn remquo_quotient() {
        assert_eq!(remquo_q(5.0, 2.0), 2);
        assert_eq!(remquo_q(7.0, 2.0), 4);
        assert_eq!(remquo_q(-7.0, 2.0), -4);
        assert_eq!(remquo_q(8.625, 0.75), 12);
        assert_eq!(
            remquo_q(1e20, 3.0),
            33333333333333333333u128 as i64 & i64::MAX
        );
        assert_eq!(remquo_q(1.0, 0.0), 0);
        assert_eq!(remquo_q(f64::INFINITY, 1.0), 0);
        assert_eq!(remquo_q(5.0, f64::INFINITY), 0);
        assert_eq!(remquo_q(-0.0, 3.0), 0);
        assert_eq!(remquo_q(0.4, -1.0), 0);
    }
}
