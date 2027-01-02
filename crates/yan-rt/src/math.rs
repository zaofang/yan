//! std.math kernels (R500 onward). Transcendentals are CORE-MATH, correctly rounded to
//! nearest. The exact operations round in every mode by computing the exact value as a big
//! integer times a power of two and rounding it once.

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cmp::Ordering;

use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};

mod floored;
mod pown;

pub use floored::{floor_div, floor_mod, remquo_q};

use crate::nan::canon;

/// CORE-MATH kernels whose NaN results are the canonical NaN (RFC 0170 D2).
macro_rules! canonical {
    ($($f:ident),* ; $($g:ident),*) => {
        $(
            pub fn $f(x: f64) -> f64 {
                canon(core_math::$f(x))
            }
        )*
        $(
            pub fn $g(x: f64, y: f64) -> f64 {
                canon(core_math::$g(x, y))
            }
        )*
    };
}

canonical!(
    acos, acosh, acospi, asin, asinh, asinpi, atan, atanh, atanpi, cbrt, cos, cosh, cospi, erf,
    erfc, exp, exp2, exp2m1, exp10, exp10m1, expm1, lgamma, log, log1p, log2, log2p1, log10,
    log10p1, rsqrt, sin, sinh, sinpi, tan, tanh, tanpi, tgamma;
    atan2, atan2pi, hypot, pow
);

/// `x` as a mantissa in `[0.5, 1)` and an exponent; a NaN mantissa is canonical.
pub fn frexp(x: f64) -> (f64, i32) {
    const EXPONENT: u64 = 0x7ff << 52;
    // The exponent that a value in `[0.5, 1)` has.
    const HALF: i32 = 1022;
    // `libm::frexp` calls itself for a subnormal, and a stack bound has no figure for that.
    let (x, by) = if x.is_subnormal() {
        (x * f64::from_bits((1023 + 64) << 52), 64)
    } else {
        (x, 0)
    };
    if x == 0.0 || !x.is_finite() {
        return (canon(x), 0);
    }
    let bits = x.to_bits();
    let e = ((bits & EXPONENT) >> 52) as i32 - HALF - by;
    (f64::from_bits(bits & !EXPONENT | (HALF as u64) << 52), e)
}

/// IEEE `remainder`; a NaN result is canonical.
pub fn remainder(x: f64, y: f64) -> f64 {
    canon(libm::remainder(x, y))
}

/// `math.roundeven`: IEEE 754 roundToIntegralTiesToEven (clause 5.3.1), exact; a zero keeps the
/// operand's sign and a NaN result is canonical (RFC 0172 D3).
pub fn roundeven(x: f64) -> f64 {
    canon(x.round_ties_even())
}

/// `math.round`: IEEE 754 roundToIntegralTiesToAway (clause 5.3.1), exact; a zero keeps the
/// operand's sign and a NaN result is canonical (RFC 0172 D3).
pub fn round_away(x: f64) -> f64 {
    // The one of MinGW gives 1 for the float below a half.
    canon(if cfg!(windows) {
        libm::round(x)
    } else {
        x.round()
    })
}

/// `math.logb`: IEEE 754 logB with a floating-point result (clause 5.3.3), the exponent of `x`
/// as if normalized, read from the encoding: -inf at zero, +inf at an infinity, the canonical NaN
/// at a NaN (RFC 0172 D4).
pub fn logb(x: f64) -> f64 {
    let b = x.to_bits() & 0x7FFF_FFFF_FFFF_FFFF;
    let e = (b >> 52) as i32;
    if b == 0x7FF0_0000_0000_0000 {
        return f64::INFINITY;
    }
    if e == 0x7FF {
        return canon(x);
    }
    if b == 0 {
        return f64::NEG_INFINITY;
    }
    if e == 0 {
        // A subnormal is m * 2^-1074; its top set bit gives the exponent.
        return f64::from(63 - b.leading_zeros() as i32 - 1074);
    }
    f64::from(e - 1023)
}

/// `x * y + z` rounded once. The function of MinGW rounds twice, so without the instruction another does it.
fn fused(x: f64, y: f64, z: f64) -> f64 {
    if cfg!(all(windows, not(target_feature = "fma"))) {
        libm::fma(x, y, z)
    } else {
        x.mul_add(y, z)
    }
}

/// A rounding direction (R500).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Mode {
    Nearest,
    Up,
    Down,
    Zero,
}

/// A finite nonzero `x` as (negative, m, e) with `|x| = m * 2^e`.
fn parts(x: f64) -> (bool, u64, i64) {
    let b = x.to_bits();
    let exp = ((b >> 52) & 0x7ff) as i64;
    let frac = b & ((1 << 52) - 1);
    let (m, e) = if exp == 0 {
        (frac, -1074)
    } else {
        (frac | 1 << 52, exp - 1075)
    };
    (x.is_sign_negative(), m, e)
}

fn pow2(q: i64) -> f64 {
    if q >= -1022 {
        f64::from_bits(((q + 1023) as u64) << 52)
    } else {
        f64::from_bits(1 << (q + 1074))
    }
}

/// `m * 2^e`, plus something in `(0, 2^e)` when `sticky`, rounded to f64 in `mode`. Callers
/// with `sticky` pass at least 54 bits of `m`, so the sticky part is below half an ulp.
fn round(neg: bool, m: &BigUint, e: i64, sticky: bool, mode: Mode) -> f64 {
    let q = (e + m.bits() as i64 - 53).max(-1074);
    let (mut kept, half, inexact) = if q > e {
        let shift = (q - e) as usize;
        let kept = m >> shift;
        let rem = m - (&kept << shift);
        let half = rem.cmp(&(BigUint::one() << (shift - 1)));
        let half = if half.is_eq() && sticky {
            Ordering::Greater
        } else {
            half
        };
        (kept, half, sticky || !rem.is_zero())
    } else {
        (m << (e - q) as usize, Ordering::Less, false)
    };
    let away = match mode {
        Mode::Nearest => half.is_gt() || (half.is_eq() && kept.bit(0)),
        Mode::Up => inexact && !neg,
        Mode::Down => inexact && neg,
        Mode::Zero => false,
    };
    if away {
        kept += 1u32;
    }
    let sign = if neg { -1.0 } else { 1.0 };
    if kept.bits() as i64 + q > 1024 {
        let to_inf = match mode {
            Mode::Nearest => true,
            Mode::Up => !neg,
            Mode::Down => neg,
            Mode::Zero => false,
        };
        return sign * if to_inf { f64::INFINITY } else { f64::MAX };
    }
    sign * kept.to_f64().unwrap() * pow2(q)
}

/// Exact dot product of `xs` and `ys` (a plain sum of `xs` when `ys` is `None`); `None` when the
/// lengths differ.
pub fn dot_exact(xs: &[f64], ys: Option<&[f64]>, mode: i64) -> Option<f64> {
    let terms: Vec<(f64, f64)> = match ys {
        None => xs.iter().map(|&x| (x, 1.0)).collect(),
        Some(ys) if ys.len() == xs.len() => xs.iter().copied().zip(ys.iter().copied()).collect(),
        Some(_) => return None,
    };
    Some(dot(terms.into_iter(), mode_of(mode)))
}

/// `sum(x * y for x, y in terms)` exactly, rounded once, with the zero signs and special values
/// of IEEE 754 addition.
pub fn dot(terms: impl Iterator<Item = (f64, f64)>, mode: Mode) -> f64 {
    let (mut pos, mut neg) = (BigUint::zero(), BigUint::zero());
    let mut inf = 0.0f64;
    let (mut nan, mut nonzero, mut pos_zero, mut neg_zero) = (false, false, false, false);
    for (x, y) in terms {
        let p = x * y;
        if x.is_nan() || y.is_nan() {
            nan = true;
        } else if x.is_infinite() || y.is_infinite() {
            nan |= p.is_nan() || (inf != 0.0 && inf != p);
            inf = p;
        } else if p == 0.0 && (x == 0.0 || y == 0.0) {
            if p.is_sign_negative() {
                neg_zero = true
            } else {
                pos_zero = true
            }
        } else {
            nonzero = true;
            let ((nx, mx, ex), (ny, my, ey)) = (parts(x), parts(y));
            let t = (BigUint::from(mx) * my) << (ex + ey + 2148) as usize;
            if nx != ny { neg += t } else { pos += t }
        }
    }
    if nan {
        return crate::nan::F64;
    }
    if inf != 0.0 {
        return inf;
    }
    match pos.cmp(&neg) {
        Ordering::Greater => round(false, &(pos - neg), -2148, false, mode),
        Ordering::Less => round(true, &(neg - pos), -2148, false, mode),
        Ordering::Equal if !nonzero && neg_zero && !pos_zero => -0.0,
        Ordering::Equal if !nonzero && !neg_zero => 0.0,
        Ordering::Equal => {
            if mode == Mode::Down {
                -0.0
            } else {
                0.0
            }
        }
    }
}

pub fn div(a: f64, b: f64, mode: Mode) -> f64 {
    if mode == Mode::Nearest || a == 0.0 || b == 0.0 || !a.is_finite() || !b.is_finite() {
        canon(a / b)
    } else {
        div_slow(a, b, mode)
    }
}

/// `a / b` for finite nonzero operands.
fn div_slow(a: f64, b: f64, mode: Mode) -> f64 {
    let ((na, ma, ea), (nb, mb, eb)) = (parts(a), parts(b));
    let k: usize = 128;
    let num = BigUint::from(ma) << k;
    let mb = BigUint::from(mb);
    let (q, r) = (&num / &mb, &num % &mb);
    round(na != nb, &q, ea - eb - k as i64, !r.is_zero(), mode)
}

pub fn sqrt(x: f64, mode: Mode) -> f64 {
    if mode == Mode::Nearest || x <= 0.0 || !x.is_finite() {
        canon(x.sqrt())
    } else {
        sqrt_slow(x, mode)
    }
}

/// The square root of a finite positive `x`.
fn sqrt_slow(x: f64, mode: Mode) -> f64 {
    let (_, m, mut e) = parts(x);
    let mut m = BigUint::from(m);
    if e % 2 != 0 {
        m <<= 1;
        e -= 1;
    }
    let k: usize = 120;
    m <<= 2 * k;
    let s = m.sqrt();
    let exact = &s * &s == m;
    round(false, &s, e / 2 - k as i64, !exact, mode)
}

/// `hw` is the hardware result, correct for nearest and for any non-finite input.
pub fn exact(hw: f64, ins: &[f64], terms: &[(f64, f64)], mode: Mode) -> f64 {
    if mode == Mode::Nearest || ins.iter().any(|x| !x.is_finite()) {
        canon(hw)
    } else {
        dot(terms.iter().copied(), mode)
    }
}

/// The `Mode` of a `math.Round` tag.
pub fn mode_of(tag: i64) -> Mode {
    match tag {
        1 => Mode::Up,
        2 => Mode::Down,
        3 => Mode::Zero,
        _ => Mode::Nearest,
    }
}

/// The correctly rounded `add`, `sub`, `mul`, `div`, `fma`, `sqrt`, `floor_div` or `floor_mod`
/// (op 0 to 7) in the `math.Round` variant with tag `mode`. To nearest the hardware's result is the
/// answer, so where a release build knows `op` and `mode` the call becomes that one instruction.
#[inline]
pub fn rounded(op: i64, mode: i64, x: f64, y: f64, z: f64) -> f64 {
    match (mode_of(mode), op) {
        (Mode::Nearest, 0) => canon(x + y),
        (Mode::Nearest, 1) => canon(x - y),
        (Mode::Nearest, 2) => canon(x * y),
        (Mode::Nearest, 3) => canon(x / y),
        (Mode::Nearest, 4) => canon(fused(x, y, z)),
        (Mode::Nearest, 5) => canon(x.sqrt()),
        (mode, _) => in_mode(op, mode, x, y, z),
    }
}

/// [`rounded`] by exact arithmetic where the hardware does not round so.
#[inline(never)]
fn in_mode(op: i64, mode: Mode, x: f64, y: f64, z: f64) -> f64 {
    match op {
        0 => exact(x + y, &[x, y], &[(x, 1.0), (y, 1.0)], mode),
        1 => exact(x - y, &[x, y], &[(x, 1.0), (-y, 1.0)], mode),
        2 => exact(x * y, &[x, y], &[(x, y)], mode),
        3 => div(x, y, mode),
        4 => exact(fused(x, y, z), &[x, y, z], &[(x, y), (z, 1.0)], mode),
        6 => floor_div(x, y, mode),
        7 => floor_mod(x, y, mode),
        _ => sqrt(x, mode),
    }
}

/// `x^n` for an integer `n`, correctly rounded to nearest (C23 `pown`, R657). `n` converts to
/// binary64 exactly up to 2^53 in magnitude; past that only a finite `x` other than 0 and ±1
/// can give a result `pow` of the rounded `n` gets wrong, and [`pown::magnitude`] computes it.
pub fn pown(x: f64, n: i128) -> f64 {
    let a = x.abs();
    let r = if n.unsigned_abs() > 1 << 53 && a.is_finite() && a != 0.0 && a != 1.0 {
        pown::magnitude(a, n)
    } else {
        core_math::pow(a, n as f64)
    };
    canon(if x.is_sign_negative() && n % 2 != 0 {
        -r
    } else {
        r
    })
}

pub fn powr(x: f64, y: f64) -> f64 {
    let undefined = x.is_nan()
        || y.is_nan()
        || x < 0.0
        || (y == 0.0 && (x == 0.0 || x.is_infinite()))
        || (x == 1.0 && y.is_infinite());
    if undefined {
        crate::nan::F64
    } else {
        canon(core_math::pow(x.abs(), y))
    }
}

pub fn ldexp(x: f64, n: i128) -> f64 {
    canon(libm::scalbn(x, n.clamp(-10_000, 10_000) as i32))
}

/// Nearest-rounded unary kernels native code calls by index, in the order of `yan_mir`'s `MATH1`.
pub static MATH1: &[fn(f64) -> f64] = &[
    exp, exp2, exp10, expm1, exp2m1, exp10m1, log, log2, log10, log1p, log2p1, log10p1, cbrt,
    rsqrt, sin, cos, tan, sinpi, cospi, tanpi, asin, acos, atan, asinpi, acospi, atanpi, sinh,
    cosh, tanh, asinh, acosh, atanh, erf, erfc, lgamma, tgamma,
];

/// Nearest-rounded binary kernels native code calls by index, in the order of `yan_mir`'s `MATH2`.
pub static MATH2: &[fn(f64, f64) -> f64] =
    &[powr, hypot, atan2, atan2pi, remainder, crate::nan::div];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rounds_to_integers_and_reads_exponents() {
        let bits = |x: f64| x.to_bits();
        let canon_nan = crate::nan::canon(f64::NAN).to_bits();
        for (x, even, away) in [
            (0.5, 0.0, 1.0),
            (1.5, 2.0, 2.0),
            (2.5, 2.0, 3.0),
            (-2.5, -2.0, -3.0),
            (-0.5, -0.0, -1.0),
            (-0.4, -0.0, -0.0),
            (0.49999999999999994, 0.0, 0.0),
            (4503599627370495.5, 4503599627370496.0, 4503599627370496.0),
            (4503599627370497.0, 4503599627370497.0, 4503599627370497.0),
            (-0.0, -0.0, -0.0),
            (f64::INFINITY, f64::INFINITY, f64::INFINITY),
            (f64::NEG_INFINITY, f64::NEG_INFINITY, f64::NEG_INFINITY),
        ] {
            assert_eq!(bits(roundeven(x)), bits(even), "roundeven({x})");
            assert_eq!(bits(round_away(x)), bits(away), "round({x})");
        }
        let snan = f64::from_bits(0xFFF0_0000_0000_0001);
        for f in [roundeven, round_away, logb] {
            assert_eq!(bits(f(snan)), canon_nan);
            assert_eq!(bits(f(-f64::NAN)), canon_nan);
        }
        for (x, e) in [
            (1.0, 0.0),
            (-1.0, 0.0),
            (5.0, 2.0),
            (0.1, -4.0),
            (f64::MAX, 1023.0),
            (f64::MIN_POSITIVE, -1022.0),
            (2.225073858507201e-308, -1023.0),
            (5e-324, -1074.0),
            (-1e-323, -1073.0),
            (0.0, f64::NEG_INFINITY),
            (-0.0, f64::NEG_INFINITY),
            (f64::INFINITY, f64::INFINITY),
            (f64::NEG_INFINITY, f64::INFINITY),
        ] {
            assert_eq!(bits(logb(x)), bits(e), "logb({x})");
        }
        // logb agrees with frexp's exponent minus one on every finite nonzero value.
        for x in floats(4000)
            .into_iter()
            .filter(|x| x.is_finite() && *x != 0.0)
        {
            assert_eq!(logb(x), f64::from(frexp(x).1 - 1), "logb({x:e})");
        }
    }

    /// Floats from raw bits, so subnormals, extremes and ties all turn up.
    fn floats(n: usize) -> Vec<f64> {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut out = vec![
            1.0,
            -1.0,
            3.0,
            0.1,
            f64::MAX,
            f64::MIN_POSITIVE,
            5e-324,
            1e-310,
        ];
        while out.len() < n {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            let f = match x % 4 {
                0 => f64::from_bits(x),
                1 => f64::from_bits(x >> 12 | 0x3ff0_0000_0000_0000) - 1.0,
                2 => f64::from_bits(x & 0x800f_ffff_ffff_ffff),
                _ => (x % 1000) as f64 / 7.0,
            };
            if f.is_finite() && f != 0.0 {
                out.push(f);
            }
        }
        out
    }

    /// Nearest agrees with the hardware; down and up bracket it and are adjacent or equal.
    fn check(hw: f64, f: impl Fn(Mode) -> f64, what: &str) {
        if !hw.is_finite() {
            return;
        }
        let (n, d, u, z) = (f(Mode::Nearest), f(Mode::Down), f(Mode::Up), f(Mode::Zero));
        assert_eq!(n.to_bits(), hw.to_bits(), "{what}: nearest");
        assert!(d <= n && n <= u, "{what}: {d} {n} {u}");
        assert!(d == u || d.next_up() == u, "{what}: {d} {u} not adjacent");
        assert_eq!(z, if u > 0.0 { d } else { u }, "{what}: toward zero");
    }

    #[test]
    fn exact_ops_round_in_every_mode() {
        let xs = floats(400);
        for (i, &a) in xs.iter().enumerate() {
            let c = xs[(i * 7 + 3) % xs.len()];
            for &b in &xs[..60] {
                check(
                    a + b,
                    |m| dot([(a, 1.0), (b, 1.0)].into_iter(), m),
                    &format!("{a} + {b}"),
                );
                check(
                    a * b,
                    |m| dot([(a, b)].into_iter(), m),
                    &format!("{a} * {b}"),
                );
                check(a / b, |m| div_slow(a, b, m), &format!("{a} / {b}"));
                let f = fused(a, b, c);
                check(
                    f,
                    |m| dot([(a, b), (c, 1.0)].into_iter(), m),
                    &format!("fma {a} {b} {c}"),
                );
            }
            check(
                a.abs().sqrt(),
                |m| sqrt_slow(a.abs(), m),
                &format!("sqrt {a}"),
            );
        }
    }

    #[test]
    fn exact_sums() {
        let s = |xs: &[f64], m| dot(xs.iter().map(|x| (*x, 1.0)), m);
        assert_eq!(s(&[0.1; 10], Mode::Nearest), 1.0);
        assert_eq!(s(&[1e100, 1.0, -1e100], Mode::Nearest), 1.0);
        assert_eq!(s(&[1e308, 1e308, -1e308], Mode::Nearest), 1e308);
        assert_eq!(s(&[f64::MAX, f64::MAX], Mode::Zero), f64::MAX);
        assert_eq!(s(&[f64::MAX, f64::MAX], Mode::Nearest), f64::INFINITY);
        assert!(s(&[f64::INFINITY, f64::NEG_INFINITY], Mode::Nearest).is_nan());
        assert!(s(&[-0.0, -0.0], Mode::Nearest).is_sign_negative());
        assert!(s(&[], Mode::Down).is_sign_positive());
        assert!(s(&[1.0, -1.0], Mode::Down).is_sign_negative());
        assert!(s(&[1.0, -1.0], Mode::Up).is_sign_positive());
        assert_eq!(s(&[1.0, 1e-30], Mode::Up), 1.0f64.next_up());
    }
}
