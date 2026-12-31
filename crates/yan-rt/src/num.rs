//! Scalar conversions.

#[allow(unused_imports)]
use crate::os::prelude::*;
/// The panic site of a float-to-integer conversion (`int(x)`, `round(x)`, `trunc_as[T](x)`) whose
/// operand is NaN or whose result is outside the integer type: kind `overflow` on every backend
/// (R1123; IEEE 754 clause 5.8 makes it one invalid operation, so it has one kind).
pub const FLOAT_TO_INT: &str = "overflow.float_to_int";

/// `f` truncated toward zero, if that is an i64.
pub fn trunc_i64(f: f64) -> Option<i64> {
    in_i64(f.trunc())
}

/// `f` rounded half to even, if that is an i64.
pub fn round_i64(f: f64) -> Option<i64> {
    in_i64(f.round_ties_even())
}

/// `a // b`, floored division (3.4): the quotient rounded toward negative infinity, for `b != 0`.
/// `None` when it lies outside `i128`, which is `i128::MIN // -1` alone (#2934). Every
/// interpreter path and the elaborator's folding call this one function.
pub fn floor_div(a: i128, b: i128) -> Option<i128> {
    let q = a.checked_div(b)?;
    // Truncation rounded up when the exact quotient is negative and not whole; `q - 1` is then
    // above `i128::MIN`, since `|q| < |a|`.
    Some(if a % b != 0 && (a < 0) != (b < 0) {
        q - 1
    } else {
        q
    })
}

/// `a % b` paired with [`floor_div`], for `b != 0`: the remainder with `b`'s sign, so that
/// `a == (a // b) * b + a % b`. Always in range: `i128::MIN % -1` is `0`.
pub fn floor_mod(a: i128, b: i128) -> i128 {
    let r = a.checked_rem(b).unwrap_or(0);
    if r != 0 && (r < 0) != (b < 0) {
        r + b
    } else {
        r
    }
}

/// `a / b` correctly rounded to f64 (3.4, SQ21). Converting both operands first rounds twice
/// once either exceeds 2^53.
pub fn div_i128(a: i128, b: i128) -> f64 {
    let (n, d) = (a.unsigned_abs(), b.unsigned_abs());
    if b == 0 || (n <= EXACT && d <= EXACT) {
        return crate::nan::canon(a as f64 / b as f64);
    }
    let q = quotient(n, d);
    if (a < 0) != (b < 0) { -q } else { q }
}

/// `a / b` of two `uint128` values as a float, rounded once like [`div_i128`] (#2923).
pub fn div_u128(a: u128, b: u128) -> f64 {
    if b == 0 || (a <= EXACT && b <= EXACT) {
        return crate::nan::canon(a as f64 / b as f64);
    }
    quotient(a, b)
}

/// Integers up to this magnitude are exact as `f64`.
const EXACT: u128 = 1 << 53;

/// `n / d` rounded once to the nearest `f64`, ties to even, for `d > 0`.
fn quotient(n: u128, d: u128) -> f64 {
    if n == 0 {
        // No significant bit to normalize: the loop below would shift zero forever (#4640).
        return 0.0;
    }
    // 66 significant bits of n / d, the last one sticky, so the conversion below rounds once.
    let (mut m, mut r) = (n / d, n % d);
    let mut e = 0i32;
    if m >= 1 << 66 {
        let s = 128 - m.leading_zeros() - 66;
        let lost = m & ((1 << s) - 1);
        m >>= s;
        e = s as i32;
        if lost != 0 || r != 0 {
            m |= 1;
        }
    } else {
        while m < 1 << 65 {
            // `2r >= d` without forming `2r`, which overflows once `d` passes 2^127.
            let bit = r >= d - r;
            r = if bit { r - (d - r) } else { r << 1 };
            m = (m << 1) | u128::from(bit);
            e -= 1;
        }
        if r != 0 {
            m |= 1;
        }
    }
    m as f64 * 2f64.powi(e)
}

/// The order `Ord` gives floats (7.7, R344), the one definition every backend uses: IEEE
/// totalOrder with `-0.0` and `0.0` identified and every NaN, whatever its sign and payload, after
/// every number and equal to every other NaN (#2882). `<`, `<=`, `>` and `>=` on floats are this
/// order wherever they are written (#2881); `==` stays IEEE.
pub fn float_cmp(a: f64, b: f64) -> core::cmp::Ordering {
    match (a.is_nan(), b.is_nan()) {
        (false, false) => a.partial_cmp(&b).expect("two numbers are ordered"),
        (x, y) => x.cmp(&y),
    }
}

/// `float(x)` of a fixed-width integer (IEEE 754 convertFromInt, clause 5.4.1; RFC 0172 D1): `x`
/// rounded once to binary64, ties to even, which Rust's `as` does for every integer width.
pub fn f64_of_int(x: i128) -> f64 {
    x as f64
}

/// The bounds of [`trunc_in`] as floats: `lo` and `hi + 1`, exact for every fixed-width integer
/// type (each is zero or a power of two in magnitude). Native code compares the truncated
/// operand with them: `min <= t < end`, both false on NaN.
pub fn trunc_bounds(lo: i128, hi: i128) -> (f64, f64) {
    let end = hi.checked_add(1).map_or(2f64.powi(127), |e| e as f64);
    let (min, end) = (lo as f64, end);
    debug_assert!(min as i128 == lo, "{lo} is not exact as a float");
    debug_assert!(
        end >= 2f64.powi(127) || end as i128 == hi + 1,
        "{hi} + 1 is not exact"
    );
    (min, end)
}

/// `trunc_as[T](f)` for the integer type `T` with range `lo..=hi` (IEEE 754
/// convertToIntegerTowardZero, clause 5.8; RFC 0172 D2): `f` truncated toward zero, or `None`
/// when `f` is NaN or the result is outside the range, which panics [`FLOAT_TO_INT`].
pub fn trunc_in(f: f64, lo: i128, hi: i128) -> Option<i128> {
    let (min, end) = trunc_bounds(lo, hi);
    let t = f.trunc();
    (t >= min && t < end).then_some(t as i128)
}

/// `float(x)` of a `uint128`: [`f64_of_int`] for the values above `2**127 - 1` that an `i128`
/// cannot hold (#2911).
pub fn f64_of_u128(x: u128) -> f64 {
    x as f64
}

/// `trunc_as[uint128](f)`: [`trunc_in`] for the range `0..2**128`, which an `i128` cannot bound
/// (#2911). A result of `-0.0` is `0`.
pub fn trunc_u128(f: f64) -> Option<u128> {
    let t = f.trunc();
    (t >= 0.0 && t < 2f64.powi(128)).then_some(t as u128)
}

fn in_i64(t: f64) -> Option<i64> {
    (!t.is_nan() && t >= i64::MIN as f64 && t < i64::MAX as f64).then_some(t as i64)
}

/// The sum of `xs` in the reduction order of 9.3 (R382): 64 lanes per 4096-element block, then a
/// fixed tree, so the result does not depend on the target. The lanes fold from the identity
/// `-0.0`, so `sum_f64(&[-0.0])` is `-0.0`; an empty sum is `+0.0`, as IEEE 754's `sum` (clause 9.4
/// through ISO/IEC TS 18661-4) and `math.sum_exact` give (RFC 0172 D11).
pub fn sum_f64(xs: &[f64]) -> f64 {
    crate::nan::canon(sum_in(xs, -0.0).unwrap_or(0.0))
}

/// The `f32` sum in the order of [`sum_f64`], each addition rounded to binary32 (#2892 item 2);
/// an empty sum is `+0.0`.
pub fn sum_f32(xs: &[f32]) -> f32 {
    crate::nan::canon32(sum_in(xs, -0.0).unwrap_or(0.0))
}

/// The R382 fold of `xs` from the identity `zero`, `None` when `xs` is empty.
fn sum_in<F: Copy + core::ops::Add<Output = F> + core::ops::AddAssign>(
    xs: &[F],
    zero: F,
) -> Option<F> {
    let blocks: Vec<F> = xs
        .chunks(4096)
        .map(|b| {
            let mut lanes = [zero; 64];
            for (i, x) in b.iter().enumerate() {
                lanes[i % 64] += *x;
            }
            tree(&lanes)
        })
        .collect();
    (!blocks.is_empty()).then(|| tree(&blocks))
}

/// The fixed tree: split at the largest power of two below the length.
fn tree<F: Copy + core::ops::Add<Output = F>>(xs: &[F]) -> F {
    match xs.len() {
        1 => xs[0],
        n => {
            let k = 1 << (usize::BITS - 1 - (n - 1).leading_zeros());
            tree(&xs[..k]) + tree(&xs[k..])
        }
    }
}

/// `a op b` on two `f32` operands, rounded once to binary32 (IEEE 754 clause 5.4.1): Rust's `f32`
/// arithmetic is the correctly rounded binary32 operation; a NaN result is the canonical binary32
/// NaN (RFC 0170 D2). `None` for an op that is not one.
pub fn f32_arith(op: &str, a: f32, b: f32) -> Option<f32> {
    Some(crate::nan::canon32(match op {
        "add" => a + b,
        "sub" => a - b,
        "mul" => a * b,
        "div" => a / b,
        _ => return None,
    }))
}

#[cfg(test)]
mod tests {
    use super::{
        div_i128, f32_arith, f64_of_int, float_cmp, floor_div, floor_mod, sum_f32, sum_f64,
        trunc_in,
    };
    use core::cmp::Ordering::{Equal, Greater, Less};

    /// Floored division matches Python's `//` and `%` and never overflows except at
    /// `i128::MIN // -1` (#2934).
    #[test]
    fn floor_div_and_mod_are_floored_and_checked() {
        let cases = [
            (7, 2, 3, 1),
            (-7, 2, -4, 1),
            (7, -2, -4, -1),
            (-7, -2, 3, -1),
            (6, -3, -2, 0),
        ];
        for (a, b, q, r) in cases {
            assert_eq!(
                (floor_div(a, b), floor_mod(a, b)),
                (Some(q), r),
                "{a} // {b}"
            );
        }
        assert_eq!(floor_div(i128::MIN, -1), None);
        assert_eq!(floor_mod(i128::MIN, -1), 0);
        assert_eq!(floor_div(i128::MIN, 1), Some(i128::MIN));
        assert_eq!(floor_div(i128::MIN, 2), Some(i128::MIN / 2));
        assert_eq!(floor_mod(i128::MIN, i128::MAX), i128::MAX - 1);
        assert_eq!(floor_div(i128::MAX, -1), Some(-i128::MAX));
        assert_eq!(floor_div(i128::MIN + 1, i128::MIN), Some(0));
        assert_eq!(floor_mod(i128::MIN + 1, i128::MIN), i128::MIN + 1);
    }

    #[test]
    fn float_order_is_total_with_one_nan_class() {
        let neg_nan = f64::from_bits(0xFFF8_0000_0000_0000);
        let payload = f64::from_bits(0x7FF0_0000_0000_0001);
        let nans = [f64::NAN, neg_nan, payload];
        let numbers = [
            f64::NEG_INFINITY,
            -1.5,
            -0.0,
            0.0,
            1e-300,
            2.5,
            f64::INFINITY,
        ];
        for n in nans {
            for x in numbers {
                assert_eq!(float_cmp(x, n), Less, "{x} before NaN");
                assert_eq!(float_cmp(n, x), Greater, "NaN after {x}");
            }
            for m in nans {
                assert_eq!(float_cmp(n, m), Equal, "NaNs are one class");
            }
        }
        assert_eq!(float_cmp(-0.0, 0.0), Equal, "zeros identified");
        for (i, x) in numbers.iter().enumerate() {
            for y in &numbers[i + 1..] {
                if !(*x == 0.0 && *y == 0.0) {
                    assert_eq!(float_cmp(*x, *y), Less, "{x} < {y}");
                }
            }
        }
    }

    #[test]
    fn int_division_rounds_once() {
        // expected values are CPython's int / int, which is correctly rounded
        let cases: [(i128, i128, f64); 15] = [
            (27021597764222979, 3, 9007199254740992.0),
            (9007199254740993, 1, 9007199254740992.0),
            (9007199254740995, 1, 9007199254740996.0),
            (-9223372036854775808, -1, 9.223372036854776e+18),
            (9223372036854775807, 9223372036854775806, 1.0),
            (-4611686018427387905, 3, -1.5372286728091292e+18),
            (1, 3458764513820540928, 2.8912057932946783e-19),
            (
                170141183460469231731687303715884105727,
                3,
                5.671372782015641e+37,
            ),
            (
                -170141183460469231731687303715884105728,
                18446744073709551617,
                -9.223372036854776e+18,
            ),
            (6278314744523580143, 58621899350, 107098453.2084012),
            (-6329975792576927173, -955497375907, 6624796.626540431),
            (1363974157860798087, 239363611425, 5698335.472717303),
            (-4067832256650242452, -838204117599, 4853033.015755607),
            (-7896465698630544553, -142278089831, 55500222.89454464),
            (6869710717905637721, -1057909077179, -6493668.374813719),
        ];
        for (a, b, want) in cases {
            assert_eq!(div_i128(a, b), want, "{a} / {b}");
        }
        assert_ne!(
            27021597764222979f64 / 3.0,
            9007199254740992.0,
            "the case rounds twice"
        );
        assert_eq!(div_i128(7, 2), 3.5);
        assert_eq!(div_i128(1, 0), f64::INFINITY);
    }

    /// A zero numerator over a divisor past 2^53 is a zero with the IEEE quotient's sign, as
    /// over a small divisor, and returns (#4640).
    #[test]
    fn zero_over_a_wide_divisor_is_a_signed_zero() {
        let big = [
            (1i128 << 53) + 1,
            i64::MAX.into(),
            i64::MIN.into(),
            i128::MAX,
            i128::MIN,
        ];
        for b in big {
            let q = div_i128(0, b);
            assert_eq!(q, 0.0, "0 / {b}");
            assert_eq!(q.is_sign_negative(), b < 0, "sign of 0 / {b}");
            assert_eq!(q.to_bits(), (0.0 / b as f64).to_bits(), "0 / {b} as IEEE");
        }
        for b in [(1u128 << 53) + 1, u64::MAX.into(), u128::MAX] {
            assert_eq!(super::div_u128(0, b).to_bits(), 0.0f64.to_bits(), "0 / {b}");
        }
    }

    /// `uint128` division rounds once over the whole range; the remainder never doubles past
    /// 2^128 (#2923). Expected values are Python's correctly rounded `int / int`.
    #[test]
    fn div_u128_is_correctly_rounded() {
        let m = u128::MAX;
        let cases: [(u128, u128, f64); 9] = [
            (m, 3, 1.1342745564031281e+38),
            (m, m - 1, 1.0),
            (
                170141183460469231731687303715884105729,
                18446744073709551617,
                9.223372036854776e+18,
            ),
            (1, m, 2.938735877055719e-39),
            (m, 1, 3.402823669209385e+38),
            (
                12345678901234567890123456789,
                98765432109876543210,
                124999998.8609375,
            ),
            (m - 12345, (1 << 127) + 7, 2.0),
            (9007199254740993, 1, 9007199254740992.0),
            (1 << 127, (1 << 127) + 1, 1.0),
        ];
        for (a, b, want) in cases {
            assert_eq!(super::div_u128(a, b), want, "{a} / {b}");
        }
        assert_eq!(super::div_u128(1, 0), f64::INFINITY);
        assert!(super::div_u128(0, 0).is_nan());
    }

    /// binary32 arithmetic is the binary64 result rounded once: exact for `+ - * /`, since
    /// binary64 has more than 2 * 24 + 2 bits (Figueroa 1995), so the interpreter's `f32` ops
    /// agree with any IEEE target (#2892 item 2).
    #[test]
    fn f32_arith_rounds_once_to_binary32() {
        assert_eq!(f32_arith("add", 0.1, 0.2), Some(0.3));
        assert_eq!(
            f64::from(f32_arith("add", 0.1, 0.2).unwrap()),
            0.30000001192092896
        );
        assert_eq!(f32_arith("add", 16777216.0, 1.0), Some(16777216.0));
        assert_eq!(f32_arith("mul", 3.4e38, 3.4e38), Some(f32::INFINITY));
        assert_eq!(f32_arith("pow", 1.0, 1.0), None);
        let mut x = 0x9e37_79b9_u32;
        for _ in 0..20000 {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            let a = f32::from_bits(x & 0x7fff_ffff);
            let b = f32::from_bits(x.rotate_left(11));
            if a.is_nan() || b.is_nan() {
                continue;
            }
            let (wa, wb) = (f64::from(a), f64::from(b));
            for (op, w) in [
                ("add", wa + wb),
                ("sub", wa - wb),
                ("mul", wa * wb),
                ("div", wa / wb),
            ] {
                let got = f32_arith(op, a, b).unwrap();
                assert!(
                    got.to_bits() == (w as f32).to_bits() || got.is_nan(),
                    "{op} {a:e} {b:e}"
                );
            }
        }
        assert_eq!(
            sum_f32(&[]).to_bits(),
            0.0f32.to_bits(),
            "empty sum is +0.0"
        );
        assert_eq!(sum_f32(&[-0.0]).to_bits(), (-0.0f32).to_bits());
        assert_eq!(sum_f32(&[0.1, 0.2]), 0.3);
        assert_eq!(sum_f32(&[16777216.0, 1.0, 1.0]), 16777216.0);
        assert_eq!(sum_f32(&[1.0, 1.0, 16777216.0]), 16777218.0);
    }

    /// The zero signs of a float sum (RFC 0172 D11): no operands give `+0.0`, as IEEE 754's `sum`
    /// and `math.sum_exact` do; operands that are all `-0.0` keep R382's `-0.0`, at any length.
    #[test]
    fn empty_sum_is_positive_zero() {
        let bits = |xs: &[f64]| sum_f64(xs).to_bits();
        assert_eq!(bits(&[]), 0.0f64.to_bits());
        assert_eq!(bits(&[0.0]), 0.0f64.to_bits());
        assert_eq!(bits(&[-0.0]), (-0.0f64).to_bits());
        assert_eq!(bits(&[-0.0, 0.0]), 0.0f64.to_bits());
        assert_eq!(bits(&[-0.0; 4097]), (-0.0f64).to_bits());
        assert_eq!(bits(&[1.0, -1.0]), 0.0f64.to_bits());
        assert_eq!(
            bits(&[]),
            crate::math::dot_exact(&[], None, 0).unwrap().to_bits(),
            "agrees with sum_exact"
        );
    }

    /// CPython's `float(n)`, which rounds once to nearest, ties to even (RFC 0172 D1).
    #[test]
    fn integers_round_once_to_floats() {
        for (n, want) in [
            (2i128.pow(53) + 1, 9007199254740992.0),
            (2i128.pow(53) + 3, 9007199254740996.0),
            (u64::MAX.into(), 1.8446744073709552e19),
            (2i128.pow(63) + 1024, 9.223372036854776e18),
            (2i128.pow(63) + 1025, 9.223372036854778e18),
            (2i128.pow(64) - 1025, 1.844674407370955e19),
            (i64::MIN.into(), -9.223372036854776e18),
        ] {
            assert_eq!(f64_of_int(n).to_bits(), f64::to_bits(want), "{n}");
        }
    }

    /// `trunc_as` keeps exactly the floats whose truncation is in the range (RFC 0172 D2).
    #[test]
    fn floats_truncate_into_each_range() {
        let u8r = (0, 255);
        let i8r = (-128, 127);
        let u64r = (0, i128::from(u64::MAX));
        let i64r = (i128::from(i64::MIN), i128::from(i64::MAX));
        let i7r = (-64, 63);
        let below_2_64 = 2f64.powi(64) - 2048.0;
        for ((lo, hi), f, want) in [
            (u8r, 255.9, Some(255)),
            (u8r, 256.0, None),
            (u8r, -0.9, Some(0)),
            (u8r, -1.0, None),
            (u8r, f64::NAN, None),
            (u8r, f64::INFINITY, None),
            (i8r, -128.9, Some(-128)),
            (i8r, -129.0, None),
            (i8r, 127.99, Some(127)),
            (u64r, below_2_64, Some(18446744073709549568)),
            (u64r, 2f64.powi(64), None),
            (u64r, 2f64.powi(63), Some(1 << 63)),
            (i64r, -(2f64.powi(63)), Some(i128::from(i64::MIN))),
            (i64r, 2f64.powi(63), None),
            (i64r, f64::NEG_INFINITY, None),
            (i7r, -64.5, Some(-64)),
            (i7r, 63.9, Some(63)),
            (i7r, 64.0, None),
        ] {
            assert_eq!(trunc_in(f, lo, hi), want, "{f} into {lo}..={hi}");
        }
    }
}
