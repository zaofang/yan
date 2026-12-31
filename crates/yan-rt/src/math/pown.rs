//! `pown(x, n)` for an exponent too large for binary64, correctly rounded to nearest (R657,
//! IEEE 754 clause 9.2).
//!
//! Below 2^53 in magnitude `n` converts to binary64 exactly and CORE-MATH's `pow` is correctly
//! rounded. Above it the conversion rounds `n`, so `pow(x, n as f64)` computes the wrong power
//! (#2892 item 6). Here `x^n` is evaluated as `2^q * exp(r)` with `r = n * ln(x) - q * ln(2)` in
//! fixed point with `p` fraction bits, with a running bound on the error in units of `2^-p`, and
//! rounded once when both ends of the error interval round to the same binary64 value (Ziv's
//! strategy). Otherwise `p` doubles. The loop ends: `x^n` for a finite `x` other than a power of
//! two and `|n| > 2^53` is `m^n * 2^(e*n)` with `m` odd and at least 3, so it has more than 54
//! significant bits and is neither a binary64 value nor a midpoint between two of them.

#[allow(unused_imports)]
use crate::os::prelude::*;
use num_bigint::{BigInt, Sign};
use num_traits::{One, Zero};

use super::{Mode, round};

/// `a^n` rounded to nearest, for a finite positive `a` other than 1 and `|n| > 2^53`.
pub(super) fn magnitude(a: f64, n: i128) -> f64 {
    debug_assert!(a.is_finite() && a > 0.0 && a != 1.0 && n.unsigned_abs() > 1 << 53);
    // log2(a^n) to a relative error below 2^-50: `log2` is correctly rounded, and the
    // conversion of `n` and the product each add at most 2^-53.
    let t = super::log2(a) * n as f64;
    if t > 1025.0 {
        return f64::INFINITY;
    }
    if t < -1076.0 {
        // Below 2^-1075, half the least subnormal, so it rounds to zero.
        return 0.0;
    }
    // Here |log2(a)| < 1077 / 2^53, so `a` is within 2^-42 of 1 and `a - 1` is exact (Sterbenz).
    let d = a - 1.0;
    let q = t.round() as i64;
    let mut p = 128 + 128 - n.unsigned_abs().leading_zeros() as usize;
    loop {
        if let Some(v) = attempt(d, n, q, p) {
            return v;
        }
        p *= 2;
    }
}

/// `x` as a fixed-point integer with `p` fraction bits, exactly.
fn fixed(x: f64, p: usize) -> BigInt {
    let (neg, m, e) = super::parts(x);
    let shift = p as i64 + e;
    assert!(shift >= 0, "{x} is not a multiple of 2^-{p}");
    let v = BigInt::from(m) << shift as usize;
    if neg { -v } else { v }
}

/// `ln(2)` with `p` fraction bits, and its error bound in units of `2^-p`.
fn ln2(p: usize) -> (BigInt, u64) {
    // ln 2 = sum over k >= 1 of 1 / (k * 2^k). Each term is truncated once (error below one
    // unit) and the terms after k = p add up to less than one unit.
    let one = BigInt::one() << p;
    let mut s = BigInt::zero();
    for k in 1..=p {
        s += (&one >> k) / k;
    }
    (s, p as u64 + 1)
}

/// `(1 + d)^n` from a working precision of `p` bits, or `None` when the error bound straddles a
/// rounding boundary.
fn attempt(d: f64, n: i128, q: i64, p: usize) -> Option<f64> {
    let dd = fixed(d, p);
    // ln(1 + d) = d - d^2/2 + d^3/3 - ..., |d| < 2^-42. The power `w` of step k carries an
    // error below k units (each product is truncated once and |d| < 1), its term below two,
    // and the tail after the last nonzero power is below twice the last power's bound.
    let mut ln = BigInt::zero();
    let mut w = dd.clone();
    let mut k: u64 = 1;
    while !w.is_zero() {
        let term = &w / k;
        if k % 2 == 1 {
            ln += term;
        } else {
            ln -= term;
        }
        k += 1;
        w = (&w * &dd) >> p;
    }
    let err_ln = 4 * k;
    // y = n ln(1 + d), its error scaled by |n|.
    let y = &ln * BigInt::from(n);
    let err_y = BigInt::from(n.unsigned_abs()) * err_ln;
    // r = y - q ln 2, |r| < 0.35 since q is within 2^-30 of y / ln 2 rounded.
    let (l2, err_l2) = ln2(p);
    let r = y - &l2 * q;
    let err_r = err_y + BigInt::from(q.unsigned_abs()) * err_l2;
    // exp(r) = sum of r^k / k!. Each term is truncated twice and |r| < 1/2, so its error stays
    // below two units; an error of err_r in r moves exp(r) by at most exp(1/2) err_r.
    let one = BigInt::one() << p;
    let mut e = one.clone();
    let mut term = one;
    let mut j: u64 = 1;
    loop {
        term = ((&term * &r) >> p) / j;
        if term.is_zero() {
            break;
        }
        e += &term;
        j += 1;
    }
    let err_e = err_r * 2u32 + BigInt::from(4 * j + 4);
    let (lo, hi) = (&e - &err_e, &e + &err_e);
    if lo.sign() != Sign::Plus {
        return None;
    }
    let at = |v: &BigInt| round(false, v.magnitude(), q - p as i64, false, Mode::Nearest);
    let (a, b) = (at(&lo), at(&hi));
    (a.to_bits() == b.to_bits()).then_some(a)
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::Signed;

    #[test]
    fn ln2_is_right_to_its_bound() {
        // ln 2 = 0.6931471805599453094172321214581765680755..., to 128 bits
        // 0xb17217f7d1cf79abc9e3b39803f2f6af.
        let (s, err) = ln2(128);
        let want = BigInt::parse_bytes(b"b17217f7d1cf79abc9e3b39803f2f6af", 16).unwrap();
        assert!((s - want).abs() <= BigInt::from(err + 1));
    }

    /// Every case of `pown_cases.txt`, computed independently at 140 decimal digits.
    #[test]
    fn matches_a_decimal_oracle() {
        let hex = |s: &str| f64::from_bits(u64::from_str_radix(&s[2..], 16).unwrap());
        let mut n_cases = 0;
        for line in include_str!("pown_cases.txt").lines() {
            if line.starts_with('#') || line.is_empty() {
                continue;
            }
            let f: Vec<&str> = line.split(' ').collect();
            let (a, n, want) = (hex(f[0]), f[1].parse::<i128>().unwrap(), hex(f[2]));
            let got = super::super::pown(a, n);
            assert_eq!(
                got.to_bits(),
                want.to_bits(),
                "pown({a:e}, {n}) = {got:e}, not {want:e}"
            );
            let neg = super::super::pown(-a, n);
            let odd = n % 2 != 0;
            assert_eq!(
                neg.to_bits(),
                if odd { -want } else { want }.to_bits(),
                "pown(-{a:e}, {n})"
            );
            n_cases += 1;
        }
        assert!(n_cases > 200);
    }

    #[test]
    fn the_audit_case_is_correctly_rounded() {
        // #2892 item 6: the exact value is 7.38905609893065022723..., not the 7.389056098930649
        // of pow(next_up(1.0), 2^53 + 2).
        let x = f64::from_bits(1.0f64.to_bits() + 1);
        assert_eq!(super::super::pown(x, (1 << 53) + 1), 7.38905609893065);
        assert_eq!(super::super::pown(x, 1 << 53), 7.389056098930649);
    }

    #[test]
    fn special_operands_keep_their_values() {
        let big = (1i128 << 53) + 1;
        let pown = super::super::pown;
        assert_eq!(pown(0.0, big), 0.0);
        assert!(pown(-0.0, big).is_sign_negative());
        assert_eq!(pown(-0.0, -big), f64::NEG_INFINITY);
        assert_eq!(pown(-0.0, -big - 1), f64::INFINITY);
        assert_eq!(pown(f64::NEG_INFINITY, big), f64::NEG_INFINITY);
        assert_eq!(pown(f64::NEG_INFINITY, -big), -0.0);
        assert!(pown(f64::NEG_INFINITY, -big).is_sign_negative());
        assert_eq!(pown(-1.0, big), -1.0);
        assert_eq!(pown(-1.0, big + 1), 1.0);
        assert!(pown(f64::NAN, big).is_nan());
        assert_eq!(pown(-2.0, -big), -0.0);
        assert!(pown(-2.0, -big).is_sign_negative());
        assert_eq!(pown(-0.5, -big), f64::NEG_INFINITY);
        assert_eq!(pown(3.0, i128::MAX), f64::INFINITY);
        assert_eq!(pown(3.0, i128::MIN), 0.0);
    }

    #[test]
    fn a_large_power_of_two_overflows_or_vanishes() {
        assert_eq!(magnitude(2.0, (1 << 53) + 1), f64::INFINITY);
        assert_eq!(magnitude(0.5, (1 << 53) + 1), 0.0);
        assert_eq!(magnitude(0.5, -(1 << 60)), f64::INFINITY);
    }
}
