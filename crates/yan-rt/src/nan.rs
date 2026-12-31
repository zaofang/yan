//! The canonical NaN and the sign-bit operations (11.1, RFC 0170 D1, D2), the one definition the
//! interpreter, the checked machine, native code's runtime calls and every `std.math` kernel use.
//!
//! Every float operation that returns a NaN returns the canonical quiet NaN, positive with only
//! the quiet bit of the significand set; `negate`, `abs` and `copysign` (IEEE 754-2019 5.5.1)
//! change only the sign bit and keep everything else, NaNs included. Rust's own `f64::NAN` does
//! not promise a bit pattern, and hardware picks the sign of a NaN it generates (x86 sets it,
//! AArch64 and RISC-V do not), so results go through [`canon`] and the bits are built here.

#[allow(unused_imports)]
use crate::os::prelude::*;
/// The canonical binary64 NaN, `0x7FF8000000000000`.
pub const F64_BITS: u64 = 0x7FF8_0000_0000_0000;
/// The canonical binary32 NaN, `0x7FC00000`.
pub const F32_BITS: u32 = 0x7FC0_0000;
/// The canonical binary64 NaN.
pub const F64: f64 = f64::from_bits(F64_BITS);
/// The canonical binary32 NaN.
pub const F32: f32 = f32::from_bits(F32_BITS);

const SIGN64: u64 = 1 << 63;
const SIGN32: u32 = 1 << 31;

/// Whether the bits are a binary64 NaN: an all-ones exponent and a nonzero significand.
///
/// Tested on the integer, never with `is_nan` or a float compare: an optimizer treats every NaN
/// as interchangeable, so `if x.is_nan() { NAN } else { x }` may compile to `x` and keep the
/// hardware's NaN (a release build did, on x86). An integer test and select cannot be dropped.
#[inline]
const fn nan_bits(b: u64) -> bool {
    b & !SIGN64 > 0x7FF0_0000_0000_0000
}

/// `x`, or the canonical NaN when `x` is a NaN, decided and built on the bits.
#[inline]
pub fn canon(x: f64) -> f64 {
    let b = x.to_bits();
    f64::from_bits(if nan_bits(b) { F64_BITS } else { b })
}

/// `x`, or the canonical binary32 NaN when `x` is a NaN, decided and built on the bits.
#[inline]
pub fn canon32(x: f32) -> f32 {
    let b = x.to_bits();
    f32::from_bits(if b & !SIGN32 > 0x7F80_0000 {
        F32_BITS
    } else {
        b
    })
}

/// `x`, or the canonical NaN carrying `x`'s sign when `x` is a NaN: what a conversion from text
/// (`-nan`) and a `Wire` boundary keep (RFC 0170 D3).
#[inline]
pub fn canon_signed(x: f64) -> f64 {
    let b = x.to_bits();
    f64::from_bits(if nan_bits(b) {
        F64_BITS | (b & SIGN64)
    } else {
        b
    })
}

/// IEEE `negate`: the sign bit reversed, every other bit kept.
#[inline]
pub fn neg(x: f64) -> f64 {
    f64::from_bits(x.to_bits() ^ SIGN64)
}

/// IEEE `negate` on binary32.
#[inline]
pub fn neg32(x: f32) -> f32 {
    f32::from_bits(x.to_bits() ^ SIGN32)
}

/// IEEE `abs`: the sign bit cleared.
#[inline]
pub fn abs(x: f64) -> f64 {
    f64::from_bits(x.to_bits() & !SIGN64)
}

/// IEEE `copySign`: `x` with the sign bit of `y`.
#[inline]
pub fn copysign(x: f64, y: f64) -> f64 {
    f64::from_bits((x.to_bits() & !SIGN64) | (y.to_bits() & SIGN64))
}

/// `a op b` for the four binary64 operations, a NaN result canonical; `None` for another op.
#[inline]
pub fn arith(op: &str, a: f64, b: f64) -> Option<f64> {
    Some(canon(match op {
        "add" => a + b,
        "sub" => a - b,
        "mul" => a * b,
        "div" => a / b,
        _ => return None,
    }))
}

pub fn add(a: f64, b: f64) -> f64 {
    canon(a + b)
}

pub fn sub(a: f64, b: f64) -> f64 {
    canon(a - b)
}

pub fn mul(a: f64, b: f64) -> f64 {
    canon(a * b)
}

pub fn div(a: f64, b: f64) -> f64 {
    canon(a / b)
}

pub fn floor(x: f64) -> f64 {
    canon(x.floor())
}

pub fn ceil(x: f64) -> f64 {
    canon(x.ceil())
}

pub fn trunc(x: f64) -> f64 {
    canon(x.trunc())
}

pub fn fmod(x: f64, y: f64) -> f64 {
    canon(x % y)
}

pub fn next_up(x: f64) -> f64 {
    canon(x.next_up())
}

pub fn next_down(x: f64) -> f64 {
    canon(x.next_down())
}

#[cfg(test)]
mod tests {
    use super::*;

    const NEG_NAN: u64 = 0xFFF8_0000_0000_0000;

    fn specials() -> Vec<f64> {
        [
            0.0,
            -0.0,
            1.0,
            -1.0,
            5e-324,
            -5e-324,
            f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ]
        .into_iter()
        .chain(
            [
                F64_BITS,
                NEG_NAN,
                0x7FF0_0000_0000_0001,
                0xFFF4_0000_0000_00AB,
            ]
            .map(f64::from_bits),
        )
        .collect()
    }

    #[test]
    fn arithmetic_nan_results_are_canonical() {
        let xs = specials();
        for &a in &xs {
            for &b in &xs {
                for op in ["add", "sub", "mul", "div"] {
                    let r = arith(op, a, b).unwrap();
                    if r.is_nan() {
                        assert_eq!(r.to_bits(), F64_BITS, "{op} {a:?} {b:?}");
                    } else {
                        let hw = match op {
                            "add" => a + b,
                            "sub" => a - b,
                            "mul" => a * b,
                            _ => a / b,
                        };
                        assert_eq!(r.to_bits(), hw.to_bits(), "{op} {a:?} {b:?}");
                    }
                }
                assert!(!fmod(a, b).is_nan() || fmod(a, b).to_bits() == F64_BITS);
            }
            for f in [floor, ceil, trunc, next_up, next_down] {
                let r = f(a);
                assert!(!r.is_nan() || r.to_bits() == F64_BITS, "{a:?}");
            }
        }
        assert_eq!(canon32(f32::from_bits(0xFFC0_0000)).to_bits(), F32_BITS);
    }

    /// The check reads the bits, so an optimizer that treats every NaN alike cannot drop it: a
    /// release build once folded `canon(x.sqrt())` to the hardware's negative NaN on x86.
    #[test]
    fn canonical_after_hardware_nans() {
        use core::hint::black_box;
        let m = black_box(-1.0f64);
        let z = black_box(0.0f64);
        for x in [
            m.sqrt(),
            z / z,
            f64::INFINITY * z,
            crate::math::sqrt(m, crate::math::Mode::Nearest),
        ] {
            assert_eq!(canon(x).to_bits(), F64_BITS);
            assert_eq!(canon_signed(x).to_bits() & !SIGN64, F64_BITS);
        }
        let m32 = black_box(-1.0f32);
        assert_eq!(canon32(m32.sqrt()).to_bits(), F32_BITS);
    }

    #[test]
    fn sign_bit_operations_keep_the_payload() {
        for x in specials() {
            assert_eq!(neg(x).to_bits(), x.to_bits() ^ (1 << 63));
            assert_eq!(neg(neg(x)).to_bits(), x.to_bits());
            assert_eq!(neg(x).to_bits(), (-x).to_bits(), "Rust's `-` is bitwise");
            assert_eq!(abs(x).to_bits(), x.abs().to_bits());
            assert_eq!(copysign(x, -1.0).to_bits(), x.copysign(-1.0).to_bits());
            assert_eq!(copysign(x, f64::from_bits(NEG_NAN)).to_bits() >> 63, 1);
        }
        assert_eq!(neg32(f32::from_bits(F32_BITS)).to_bits(), 0xFFC0_0000);
        assert_eq!(
            canon_signed(f64::from_bits(0xFFF4_0000_0000_00AB)).to_bits(),
            NEG_NAN
        );
        assert_eq!(
            canon_signed(f64::from_bits(0x7FF0_0000_0000_0001)).to_bits(),
            F64_BITS
        );
        assert_eq!(canon_signed(-0.0).to_bits(), (-0.0f64).to_bits());
    }
}
