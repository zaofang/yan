//! `bigint` blocks: a leaked `Vec<u8>` of the value's two's-complement bytes, little endian.
//! The encoding is canonical, so equal values have equal bytes.

use crate::abi::{leak, panic, str_block};
#[allow(unused_imports)]
use crate::os::prelude::*;
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

fn get(b: &[u8]) -> BigInt {
    BigInt::from_signed_bytes_le(b)
}

fn put(x: &BigInt) -> Vec<u8> {
    x.to_signed_bytes_le()
}

fn out(r: Result<Vec<u8>, &'static str>) -> *mut Vec<u8> {
    leak(r.unwrap_or_else(|kind| panic(kind)))
}

/// Operation codes shared with the lowering.
pub const ADD: i64 = 0;
pub const SUB: i64 = 1;
pub const MUL: i64 = 2;
pub const FLOORDIV: i64 = 3;
pub const MOD: i64 = 4;
pub const AND: i64 = 5;
pub const OR: i64 = 6;
pub const XOR: i64 = 7;

pub const EQ: i64 = 0;
pub const NE: i64 = 1;
pub const LT: i64 = 2;
pub const LE: i64 = 3;
pub const GT: i64 = 4;
pub const GE: i64 = 5;

pub fn from_int(x: i64) -> Vec<u8> {
    put(&BigInt::from(x))
}

/// `a op b`; the panic kind on failure.
pub fn bin(op: i64, a: &[u8], b: &[u8]) -> Result<Vec<u8>, &'static str> {
    let (a, b) = (get(a), get(b));
    let r = match op {
        ADD => a + b,
        SUB => a - b,
        MUL => a * b,
        FLOORDIV | MOD => {
            if b.is_zero() {
                return Err("div_zero");
            }
            let (q, r) = (&a / &b, &a % &b);
            let adjust = !r.is_zero() && (r.is_negative() != b.is_negative());
            match (op, adjust) {
                (FLOORDIV, true) => q - 1,
                (FLOORDIV, false) => q,
                (_, true) => r + b,
                (_, false) => r,
            }
        }
        AND => a & b,
        OR => a | b,
        XOR => a ^ b,
        _ => unreachable!("bigint op {op}"),
    };
    Ok(put(&r))
}

pub fn cmp(op: i64, a: &[u8], b: &[u8]) -> bool {
    let (a, b) = (get(a), get(b));
    match op {
        EQ => a == b,
        NE => a != b,
        LT => a < b,
        LE => a <= b,
        GT => a > b,
        GE => a >= b,
        _ => unreachable!("bigint comparison {op}"),
    }
}

/// `a << n` when `left` is 1, else `a >> n`; a negative count fails.
pub fn shift(left: i64, a: &[u8], n: i64) -> Result<Vec<u8>, &'static str> {
    let n = usize::try_from(n).map_err(|_| "overflow")?;
    let a = get(a);
    Ok(put(&if left == 1 { a << n } else { a >> n }))
}

pub fn pow(a: &[u8], n: i64) -> Result<Vec<u8>, &'static str> {
    let n = u32::try_from(n).map_err(|_| "overflow")?;
    Ok(put(&num_traits::pow::Pow::pow(get(a), n)))
}

pub fn not(a: &[u8]) -> Vec<u8> {
    put(&!get(a))
}

/// `count_ones` of the magnitude when `width` is 0, else `bit_width`.
pub fn bits(width: i64, a: &[u8]) -> i64 {
    let a = get(a);
    if width == 0 {
        a.magnitude().count_ones().to_i64().expect("fits")
    } else {
        a.magnitude().bits().to_i64().expect("fits")
    }
}

/// How the values `a` and `b` order, as `bigint`'s `Ord` does.
pub fn order(a: &[u8], b: &[u8]) -> core::cmp::Ordering {
    get(a).cmp(&get(b))
}

pub fn show(a: &[u8]) -> String {
    get(a).to_string()
}

/// `float(x)` of a `bigint` (IEEE 754 convertFromInt, clause 5.4.1; RFC 0172 D1): rounded once to
/// binary64, ties to even, so a magnitude from 2^1024 - 2^970 on is an infinity of `x`'s sign.
/// The top 64 bits keep the lower ones as a sticky last bit, below binary64's rounding position,
/// so the `u64` conversion rounds as the whole value would.
pub fn to_f64_of(x: &BigInt) -> f64 {
    let m = x.magnitude();
    let n = m.bits();
    let v = if n <= 64 {
        m.to_u64().expect("64 bits") as f64
    } else {
        let shift = n - 64;
        let top = (m >> shift).to_u64().expect("64 bits");
        let sticky = m.trailing_zeros().is_some_and(|z| z < shift);
        let t = (top | u64::from(sticky)) as f64;
        // t <= 2^64, so 2^shift past 2^1023 overflows; below it the product is exact or infinite.
        if shift > 1023 {
            f64::INFINITY
        } else {
            t * f64::from_bits((1023 + shift) << 52)
        }
    };
    if x.is_negative() { -v } else { v }
}

/// `trunc_as[bigint](f)` (IEEE 754 convertToIntegerTowardZero, clause 5.8; RFC 0172 D2): `f`
/// truncated toward zero, exactly; `None` for NaN and the infinities.
pub fn of_f64_trunc(f: f64) -> Option<BigInt> {
    if !f.is_finite() {
        return None;
    }
    let t = f.trunc();
    if t == 0.0 {
        return Some(BigInt::zero());
    }
    // a nonzero integer-valued float is normal: 1.m * 2^(e - 1075) with 53 significand bits
    let bits = t.to_bits();
    let e = ((bits >> 52) & 0x7ff) as i64 - 1075;
    let m = BigInt::from((bits & ((1 << 52) - 1)) | (1 << 52));
    let mag = if e >= 0 { m << e } else { m >> -e };
    Some(if t < 0.0 { -mag } else { mag })
}

/// [`to_f64_of`] of a block.
pub fn to_f64(a: &[u8]) -> f64 {
    to_f64_of(&get(a))
}

/// [`of_f64_trunc`] as a block; the panic site on NaN or an infinity.
/// `int(x)` of a `bigint`: the value when it fits `int`, else the panic kind `overflow`, as
/// `checked_as` has (R1445).
pub fn to_i64(a: &[u8]) -> Result<i64, &'static str> {
    get(a).to_i64().ok_or("overflow")
}

pub fn trunc_f64(f: f64) -> Result<Vec<u8>, &'static str> {
    of_f64_trunc(f)
        .map(|x| put(&x))
        .ok_or(crate::num::FLOAT_TO_INT)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_big_from_int(x: i64) -> *mut Vec<u8> {
    leak(from_int(x))
}

/// # Safety
/// `a`, `b` are `bigint` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_big_bin(
    op: i64,
    a: *const Vec<u8>,
    b: *const Vec<u8>,
) -> *mut Vec<u8> {
    // SAFETY: the caller's contract.
    out(bin(op, unsafe { &*a }, unsafe { &*b }))
}

/// # Safety
/// `a`, `b` are `bigint` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_big_cmp(op: i64, a: *const Vec<u8>, b: *const Vec<u8>) -> bool {
    // SAFETY: the caller's contract.
    cmp(op, unsafe { &*a }, unsafe { &*b })
}

/// # Safety
/// `a` is a `bigint` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_big_shift(
    left: i64,
    a: *const Vec<u8>,
    n: i64,
) -> *mut Vec<u8> {
    // SAFETY: the caller's contract.
    out(shift(left, unsafe { &*a }, n))
}

/// # Safety
/// `a` is a `bigint` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_big_pow(a: *const Vec<u8>, n: i64) -> *mut Vec<u8> {
    // SAFETY: the caller's contract.
    out(pow(unsafe { &*a }, n))
}

/// # Safety
/// `a` is a `bigint` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_big_not(a: *const Vec<u8>) -> *mut Vec<u8> {
    // SAFETY: the caller's contract.
    leak(not(unsafe { &*a }))
}

/// # Safety
/// `a` is a `bigint` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_big_bits(width: i64, a: *const Vec<u8>) -> i64 {
    // SAFETY: the caller's contract.
    bits(width, unsafe { &*a })
}

/// # Safety
/// `a` is a `bigint` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_big_to_f64(a: *const Vec<u8>) -> f64 {
    // SAFETY: the caller's contract.
    to_f64(unsafe { &*a })
}

/// # Safety
/// `a` is a `bigint` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_big_to_i64(a: *const Vec<u8>) -> i64 {
    // SAFETY: the caller's contract.
    to_i64(unsafe { &*a }).unwrap_or_else(|kind| panic(kind))
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_big_trunc_f64(f: f64) -> *mut Vec<u8> {
    out(trunc_f64(f))
}

/// # Safety
/// `a` is a `bigint` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_big_str(a: *const Vec<u8>) -> *mut String {
    // SAFETY: the caller's contract.
    str_block(&show(unsafe { &*a }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn big(s: &str) -> BigInt {
        s.parse().unwrap()
    }

    /// CPython's `float(n)` and `int(f)` (RFC 0172 D1, D2).
    #[test]
    fn bigints_round_once_and_floats_truncate_exactly() {
        let p = |e: u32| BigInt::from(2).pow(e);
        for (n, want) in [
            (p(53) + 1, 9007199254740992.0),
            (p(53) + 3, 9007199254740996.0),
            (p(64) + 1, 1.8446744073709552e19),
            // a tie broken by a bit far below the top 64: 2^100 + 2^47 + 1 rounds up
            (p(100) + p(47) + 1, 1.2676506002282297e30),
            (p(100) + p(47), 1.2676506002282294e30),
            (p(1024) - p(970) - 1, f64::MAX),
            (p(1024) - p(970), f64::INFINITY),
            (-p(1024), f64::NEG_INFINITY),
            (p(5000), f64::INFINITY),
            (big("-12345678901234567890123"), -1.2345678901234568e22),
            (BigInt::zero(), 0.0),
        ] {
            assert_eq!(to_f64_of(&n).to_bits(), f64::to_bits(want), "{n}");
        }
        for (f, want) in [
            (1e300, Some(BigInt::from(6724873095247260u64) << 944)),
            (-2.5, Some(big("-2"))),
            (-0.5, Some(BigInt::zero())),
            (1.8446744073709552e19, Some(p(64))),
            (f64::NAN, None),
            (f64::INFINITY, None),
        ] {
            assert_eq!(of_f64_trunc(f), want, "{f}");
        }
        let max = of_f64_trunc(f64::MAX).unwrap();
        assert_eq!(max, p(1024) - p(971));
        assert_eq!(to_f64_of(&max), f64::MAX);
        let tiny = of_f64_trunc(5e-324).unwrap();
        assert!(tiny.is_zero());
    }
}
