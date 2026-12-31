//! `int128` and `uint128` operators for native code (#2935 item 3). A 128-bit value is two
//! words, `hi` then `lo`, as `yan_rt::timeabi` holds a time value; every operator is one call
//! of [`yan_rt_wide`], which panics as the interpreter does: `overflow` and `div_zero` with
//! their operands (R796), a shift amount outside `0..128` with kind `overflow`.

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cell::Cell;

use crate::abi::{PanicOperand, panic_with, set_panic_fields};
use crate::panic_text::{Arith, div_zero, generic, overflow};
use crate::timeabi::join_u128;

/// What an operation returns: a 128-bit value, an `int` count, or a `bool`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Out {
    Wide,
    Count,
    Bool,
}

/// The `<op>` of each `<op>_i128` and `<op>_u128` intrinsic native code runs, in code order.
const OPS: &[(&str, Out)] = &[
    ("add_checked", Out::Wide),
    ("sub_checked", Out::Wide),
    ("mul_checked", Out::Wide),
    ("floordiv", Out::Wide),
    ("mod", Out::Wide),
    ("and", Out::Wide),
    ("or", Out::Wide),
    ("xor", Out::Wide),
    ("not", Out::Wide),
    ("shl", Out::Wide),
    ("shr", Out::Wide),
    ("wrapping_shl", Out::Wide),
    ("rotate_left", Out::Wide),
    ("rotate_right", Out::Wide),
    ("swap_bytes", Out::Wide),
    ("reverse_bits", Out::Wide),
    ("count_ones", Out::Count),
    ("count_zeros", Out::Count),
    ("leading_zeros", Out::Count),
    ("trailing_zeros", Out::Count),
    ("bit_width", Out::Count),
    ("is_power_of_two", Out::Bool),
    ("eq", Out::Bool),
    ("ne", Out::Bool),
    ("lt", Out::Bool),
    ("le", Out::Bool),
    ("gt", Out::Bool),
    ("ge", Out::Bool),
    // `std.prelude.abs[int128]` (#4571), which no intrinsic names: [`ABS_I128`], never `op_of`.
    ("abs", Out::Wide),
];

/// The code of `abs` on an `int128`: its magnitude, or `overflow` at the minimum (3.4).
pub const ABS_I128: i64 = OPS.len() as i64 - 1;

/// Set in an operation code when the operands are `uint128`.
const UNSIGNED: i64 = 1 << 8;

/// The operation code and result of intrinsic `name`, `<op>_i128` or `<op>_u128`; `None` for
/// any other name, and for an operation native code does not run on 128 bits.
pub fn op_of(name: &str) -> Option<(i64, Out)> {
    let (op, ty) = name.rsplit_once('_')?;
    let unsigned = match ty {
        "i128" => 0,
        "u128" => UNSIGNED,
        _ => return None,
    };
    let (code, (_, out)) =
        (OPS.iter().enumerate()).find(|(i, (n, _))| *n == op && *i as i64 != ABS_I128)?;
    Some((code as i64 | unsigned, *out))
}

/// Why an operation panics: its kind, message and operand fields (R796).
#[derive(Debug, PartialEq)]
pub struct Fail {
    pub kind: &'static str,
    pub message: String,
    pub fields: Vec<(&'static str, PanicOperand)>,
}

impl Fail {
    /// Kind `overflow` with no operands, as in the interpreter: a shift amount outside `0..128`,
    /// or `abs` of the `int128` minimum.
    fn bare() -> Fail {
        Fail {
            kind: "overflow",
            message: generic("overflow").to_owned(),
            fields: Vec::new(),
        }
    }
}

/// Operation `code` on the 128-bit patterns `a` and `b`: the result's pattern, a count, or `0`
/// or `1` for a `bool`. A shift's amount `b` is the pattern of any integer value, sign-extended.
pub fn op(code: i64, a: u128, b: u128) -> Result<u128, Fail> {
    let unsigned = code & UNSIGNED != 0;
    let (name, _) = OPS[(code & !UNSIGNED) as usize];
    let ty = if unsigned { "u128" } else { "i128" };
    let field = |n: u128| {
        if unsigned {
            PanicOperand::Uint(n)
        } else {
            PanicOperand::Int(n as i128)
        }
    };
    let show = |n: u128| {
        if unsigned {
            n.to_string()
        } else {
            (n as i128).to_string()
        }
    };
    let over = |arith| Fail {
        kind: "overflow",
        message: overflow(arith, show(a), show(b), ty),
        fields: vec![
            ("type", PanicOperand::Type(ty.into())),
            ("left", field(a)),
            ("right", field(b)),
        ],
    };
    let by_zero = |arith| Fail {
        kind: "div_zero",
        message: div_zero(arith, show(a)),
        fields: vec![("dividend", field(a)), ("divisor", field(0))],
    };
    let checked = |r: Option<u128>, arith| r.ok_or_else(|| over(arith));
    let (sa, sb) = (a as i128, b as i128);
    let less = if unsigned { a < b } else { sa < sb };
    // A shift amount below 128; a negative amount's pattern is far above it.
    let amount = || {
        u32::try_from(b)
            .ok()
            .filter(|n| *n < 128)
            .ok_or_else(Fail::bare)
    };
    let count = |n: u32| Ok(u128::from(n));
    let truth = |t: bool| Ok(u128::from(t));
    match name {
        "add_checked" if unsigned => checked(a.checked_add(b), Arith::Add),
        "add_checked" => checked(sa.checked_add(sb).map(|r| r as u128), Arith::Add),
        "sub_checked" if unsigned => checked(a.checked_sub(b), Arith::Sub),
        "sub_checked" => checked(sa.checked_sub(sb).map(|r| r as u128), Arith::Sub),
        "mul_checked" if unsigned => checked(a.checked_mul(b), Arith::Mul),
        "mul_checked" => checked(sa.checked_mul(sb).map(|r| r as u128), Arith::Mul),
        "floordiv" if b == 0 => Err(by_zero(Arith::FloorDiv)),
        "mod" if b == 0 => Err(by_zero(Arith::Mod)),
        // Unsigned floor division is truncation.
        "floordiv" if unsigned => Ok(a / b),
        "mod" if unsigned => Ok(a % b),
        "floordiv" => checked(
            crate::num::floor_div(sa, sb).map(|r| r as u128),
            Arith::FloorDiv,
        ),
        "mod" => Ok(crate::num::floor_mod(sa, sb) as u128),
        "and" => Ok(a & b),
        "or" => Ok(a | b),
        "xor" => Ok(a ^ b),
        "not" => Ok(!a),
        // A shift that drops a bit differing from the result's sign bit overflows (3.4).
        "shl" => {
            let n = amount()?;
            let r = a << n;
            let back = if unsigned {
                r >> n
            } else {
                ((r as i128) >> n) as u128
            };
            if back == a { Ok(r) } else { Err(Fail::bare()) }
        }
        "shr" if unsigned => Ok(a >> amount()?),
        "shr" => Ok((sa >> amount()?) as u128),
        "wrapping_shl" => Ok(a << amount()?),
        // A rotation amount is taken modulo 128, which the pattern of a negative amount keeps.
        "rotate_left" => Ok(a.rotate_left((b % 128) as u32)),
        "rotate_right" => Ok(a.rotate_right((b % 128) as u32)),
        "swap_bytes" => Ok(a.swap_bytes()),
        "reverse_bits" => Ok(a.reverse_bits()),
        "count_ones" => count(a.count_ones()),
        "count_zeros" => count(a.count_zeros()),
        "leading_zeros" => count(a.leading_zeros()),
        "trailing_zeros" => count(a.trailing_zeros()),
        "bit_width" => count(128 - a.leading_zeros()),
        "is_power_of_two" if unsigned => truth(a.is_power_of_two()),
        "is_power_of_two" => truth(sa > 0 && sa & (sa - 1) == 0),
        "eq" => truth(a == b),
        "ne" => truth(a != b),
        "lt" => truth(less),
        "le" => truth(less || a == b),
        "gt" => truth(!less && a != b),
        "ge" => truth(!less),
        "abs" => (sa.checked_abs().map(|m| m as u128)).ok_or_else(Fail::bare),
        _ => unreachable!("128-bit operation {name}"),
    }
}

/// `float(x)` of an `int128` (`unsigned` false) or `uint128` with pattern `a`: rounded once to
/// binary64, ties to even (IEEE 754 convertFromInt, R1396).
pub fn to_f64(unsigned: bool, a: u128) -> f64 {
    if unsigned {
        crate::num::f64_of_u128(a)
    } else {
        crate::num::f64_of_int(a as i128)
    }
}

/// `trunc_as[int128]` (`unsigned` false) or `trunc_as[uint128]` of `f` as a pattern; `None` when
/// `f` is NaN or the result is outside the type (IEEE 754 convertToIntegerTowardZero, R1397).
pub fn trunc_f64(unsigned: bool, f: f64) -> Option<u128> {
    if unsigned {
        crate::num::trunc_u128(f)
    } else {
        crate::num::trunc_in(f, i128::MIN, i128::MAX).map(|t| t as u128)
    }
}

/// The code of a `wrap_as`, `sat_as` or `checked_as` conversion with a 128-bit source or target
/// (#2940 item 1): `kind` (`0` wrap, `1` sat, `2` checked) in bits 0 and 1, bit 2 set when the
/// source is a `uint128`, bit 3 set when the target is signed, and the target's width in bits 8
/// and up. `None` for any other name.
pub fn conv_of(name: &str) -> Option<i64> {
    let (kind, from, to) = conversion_parts(name)?;
    if !matches!(from, "i128" | "u128") && !matches!(to, "i128" | "u128") {
        return None;
    }
    let kind = match kind {
        "wrap_as" => 0,
        "sat_as" => 1,
        _ => 2,
    };
    let (signed, bits) = int_width(to)?;
    let from_u128 = i64::from(from == "u128");
    Some(kind | from_u128 << 2 | i64::from(signed) << 3 | i64::from(bits) << 8)
}

/// A conversion's kind, source and target type names, from `<kind>_<from>_<to>`.
fn conversion_parts(name: &str) -> Option<(&str, &str, &str)> {
    let kind = ["wrap_as", "sat_as", "checked_as"]
        .into_iter()
        .find(|k| name.starts_with(k) && name.as_bytes().get(k.len()) == Some(&b'_'))?;
    let (from, to) = name[kind.len() + 1..].split_once('_')?;
    int_width(from)?;
    Some((kind, from, to))
}

/// Whether integer type `ty` is signed, and its width in bits.
fn int_width(ty: &str) -> Option<(bool, u32)> {
    let (sign, bits) = ty.split_at_checked(1)?;
    let signed = match sign {
        "i" => true,
        "u" => false,
        _ => return None,
    };
    let bits: u32 = bits.parse().ok()?;
    (1..=128).contains(&bits).then_some((signed, bits))
}

/// Conversion `code` ([`conv_of`]) of the value whose 128-bit pattern is `a`, read unsigned when
/// the source is a `uint128` and signed otherwise: the result's pattern, sign-extended from the
/// target's width, as the interpreter computes it (`bits.rs` `conversion`). A checked conversion
/// of a value outside the target panics with kind `overflow`.
pub fn conv(code: i64, a: u128) -> Result<u128, Fail> {
    let kind = code & 3;
    let from_u128 = code & 4 != 0;
    let signed = code & 8 != 0;
    let bits = (code >> 8) as u32;
    // Only a signed source can be negative.
    let neg = !from_u128 && (a as i128) < 0;
    // The target's range as patterns: `lo` signed, `hi` unsigned.
    let (lo, hi): (i128, u128) = if signed {
        let m = 1u128 << (bits - 1);
        ((m as i128).wrapping_neg(), m - 1)
    } else if bits == 128 {
        (0, u128::MAX)
    } else {
        (0, (1u128 << bits) - 1)
    };
    let below = neg && (a as i128) < lo;
    let above = !neg && a > hi;
    match kind {
        0 => {
            let shift = 128 - bits;
            Ok(if signed {
                (((a << shift) as i128) >> shift) as u128
            } else {
                (a << shift) >> shift
            })
        }
        1 if below => Ok(lo as u128),
        1 if above => Ok(hi),
        _ if below || above => Err(Fail {
            kind: "overflow",
            message: generic("overflow").to_owned(),
            fields: Vec::new(),
        }),
        _ => Ok(a),
    }
}

crate::os::per_thread! {
    static OUT: Cell<[i64; 2]> = const { Cell::new([0; 2]) };
}

/// The words `[hi, lo]` of a result pattern.
pub fn words(r: u128) -> [i64; 2] {
    [(r >> 64) as i64, r as i64]
}

/// [`op`] on the words of `a` and `b`; returns `[hi, lo]`, valid until the next call, or panics.
///
/// # Safety
/// Safe to call with any arguments; `unsafe` only for the C ABI.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_wide(
    code: i64,
    ahi: i64,
    alo: i64,
    bhi: i64,
    blo: i64,
) -> *const i64 {
    match op(code, join_u128(ahi, alo), join_u128(bhi, blo)) {
        Ok(r) => OUT.with(|c| {
            c.set(words(r));
            c.as_ptr().cast::<i64>().cast_const()
        }),
        Err(f) => {
            set_panic_fields(f.fields);
            panic_with(f.kind, &f.message)
        }
    }
}

/// [`conv`] on the words of `a`; returns `[hi, lo]`, valid until the next call, or panics.
///
/// # Safety
/// Safe to call with any arguments; `unsafe` only for the C ABI.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_wide_conv(code: i64, hi: i64, lo: i64) -> *const i64 {
    match conv(code, join_u128(hi, lo)) {
        Ok(r) => OUT.with(|c| {
            c.set(words(r));
            c.as_ptr().cast::<i64>().cast_const()
        }),
        Err(f) => {
            set_panic_fields(f.fields);
            panic_with(f.kind, &f.message)
        }
    }
}

/// [`to_f64`] of the words `hi`, `lo`.
///
/// # Safety
/// Safe to call with any arguments; `unsafe` only for the C ABI.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_wide_to_f64(unsigned: i64, hi: i64, lo: i64) -> f64 {
    to_f64(unsigned != 0, join_u128(hi, lo))
}

/// [`trunc_f64`]; returns `[hi, lo]`, valid until the next call, or panics with kind `overflow`.
///
/// # Safety
/// Safe to call with any arguments; `unsafe` only for the C ABI.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_wide_trunc_f64(unsigned: i64, f: f64) -> *const i64 {
    match trunc_f64(unsigned != 0, f) {
        Some(r) => OUT.with(|c| {
            c.set(words(r));
            c.as_ptr().cast::<i64>().cast_const()
        }),
        None => crate::abi::panic(crate::num::FLOAT_TO_INT),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(name: &str, a: u128, b: u128) -> Result<u128, Fail> {
        op(op_of(name).expect("a 128-bit operation").0, a, b)
    }

    fn i(n: i128) -> u128 {
        n as u128
    }

    fn message(r: Result<u128, Fail>) -> String {
        let f = r.expect_err("a panic");
        format!("panic({}): {}", f.kind, f.message)
    }

    #[test]
    fn signed_arithmetic_is_checked_and_floored() {
        assert_eq!(run("add_checked_i128", i(-5), i(3)).ok(), Some(i(-2)));
        assert_eq!(run("floordiv_i128", i(7), i(-2)).ok(), Some(i(-4)));
        assert_eq!(run("mod_i128", i(7), i(-2)).ok(), Some(i(-1)));
        assert_eq!(run("mod_i128", i(i128::MIN), i(-1)).ok(), Some(0));
        assert_eq!(
            message(run("add_checked_i128", i(i128::MAX), 1)),
            "panic(overflow): 170141183460469231731687303715884105727 + 1 overflows i128"
        );
        assert_eq!(
            message(run("floordiv_i128", i(i128::MIN), i(-1))),
            "panic(overflow): floor division of -170141183460469231731687303715884105728 by -1 overflows i128"
        );
        assert_eq!(
            message(run("mod_i128", 7, 0)),
            "panic(div_zero): 7 modulo zero"
        );
    }

    /// `abs[int128]` takes the whole range and panics only at the minimum; no intrinsic names
    /// it (#4571).
    #[test]
    fn abs_of_an_int128_is_its_magnitude() {
        let abs = |n: i128| op(ABS_I128, i(n), 0);
        assert_eq!(OPS[ABS_I128 as usize].0, "abs");
        assert_eq!(op_of("abs_i128"), None);
        assert_eq!(abs(-(1 << 100)).ok(), Some(1 << 100));
        assert_eq!(abs(i128::MIN + 1).ok(), Some(i(i128::MAX)));
        assert_eq!(abs(7).ok(), Some(7));
        assert_eq!(message(abs(i128::MIN)), "panic(overflow): integer overflow");
    }

    #[test]
    fn unsigned_arithmetic_covers_the_whole_range() {
        assert_eq!(
            run("add_checked_u128", 1 << 127, (1 << 127) - 1).ok(),
            Some(u128::MAX)
        );
        assert_eq!(run("floordiv_u128", u128::MAX, 1 << 127).ok(), Some(1));
        assert_eq!(
            message(run("sub_checked_u128", 0, 1)),
            "panic(overflow): 0 - 1 overflows u128"
        );
        let f = run("add_checked_u128", u128::MAX, 1).expect_err("a panic");
        assert_eq!(f.fields[1], ("left", PanicOperand::Uint(u128::MAX)));
    }

    #[test]
    fn shifts_rotations_and_comparisons_read_the_signedness() {
        assert_eq!(
            message(run("shl_i128", 1, 127)),
            "panic(overflow): integer overflow"
        );
        assert_eq!(run("shl_u128", 1, 127).ok(), Some(1 << 127));
        assert_eq!(run("shr_i128", i(-8), 1).ok(), Some(i(-4)));
        assert_eq!(run("shr_u128", 1 << 127, 127).ok(), Some(1));
        assert!(run("shr_i128", 1, i(-1)).is_err());
        assert!(run("shr_u128", 1, 128).is_err());
        assert_eq!(run("rotate_right_u128", 1, i(-1)).ok(), Some(2));
        assert_eq!(run("lt_i128", i(-1), 0).ok(), Some(1));
        assert_eq!(run("lt_u128", u128::MAX, 0).ok(), Some(0));
        assert_eq!(run("bit_width_i128", i(-1), 0).ok(), Some(128));
        assert_eq!(run("is_power_of_two_i128", i(i128::MIN), 0).ok(), Some(0));
        assert_eq!(run("is_power_of_two_u128", 1 << 127, 0).ok(), Some(1));
    }

    #[test]
    fn float_conversions_round_once_and_check_the_range() {
        assert_eq!(to_f64(true, u128::MAX), 2f64.powi(128));
        assert_eq!(to_f64(false, i(i128::MIN)), -(2f64.powi(127)));
        // 2**64 + 1 rounds to 2**64, ties to even at 2**53 granularity.
        assert_eq!(to_f64(true, (1 << 64) + 1), 2f64.powi(64));
        assert_eq!(trunc_f64(true, 2f64.powi(128)), None);
        assert_eq!(trunc_f64(true, 2f64.powi(127)), Some(1 << 127));
        assert_eq!(trunc_f64(true, -0.9), Some(0));
        assert_eq!(trunc_f64(true, -1.0), None);
        assert_eq!(trunc_f64(false, -(2f64.powi(127))), Some(i(i128::MIN)));
        assert_eq!(trunc_f64(false, 2f64.powi(127)), None);
        assert_eq!(trunc_f64(false, f64::NAN), None);
    }

    #[test]
    fn only_128_bit_operations_have_codes() {
        assert_eq!(op_of("ge_u128").map(|(_, o)| o), Some(Out::Bool));
        assert_eq!(op_of("add_checked_i64"), None);
        assert_eq!(op_of("div_i128"), None);
    }

    fn conv_named(name: &str, a: u128) -> Result<u128, Fail> {
        conv(conv_of(name).expect("a 128-bit conversion"), a)
    }

    #[test]
    fn conversions_follow_the_interpreter() {
        // #2940 item 1: the values `bits.rs` `conversion` gives.
        let min = i(i128::MIN);
        assert_eq!(conv_named("wrap_as_i128_i64", min), Ok(0));
        assert_eq!(conv_named("wrap_as_u128_u8", u128::MAX), Ok(255));
        assert_eq!(conv_named("sat_as_i128_i64", min), Ok(i(i64::MIN.into())));
        assert_eq!(
            conv_named("sat_as_u128_u64", u128::MAX),
            Ok(u64::MAX.into())
        );
        assert_eq!(conv_named("checked_as_i128_i16", 300), Ok(300));
        assert_eq!(conv_named("wrap_as_i128_u128", min), Ok(1 << 127));
        assert_eq!(conv_named("wrap_as_u128_i128", u128::MAX), Ok(i(-1)));
        assert_eq!(conv_named("sat_as_i128_u128", min), Ok(0));
        assert_eq!(conv_named("sat_as_u128_i128", u128::MAX), Ok(i(i128::MAX)));
        assert_eq!(conv_named("wrap_as_i64_u128", i(-5)), Ok(u128::MAX - 4));
        assert_eq!(conv_named("sat_as_i64_u128", i(-5)), Ok(0));
        assert_eq!(
            conv_named("checked_as_u64_i128", u64::MAX.into()),
            Ok(u64::MAX.into())
        );
        assert_eq!(conv_named("wrap_as_u128_i8", 200), Ok(i(-56)));
        assert!(conv_named("checked_as_i128_i8", 300).is_err());
        assert!(conv_named("checked_as_i128_u128", i(-1)).is_err());
        assert!(conv_named("checked_as_u128_i128", 1 << 127).is_err());
        assert_eq!(conv_of("wrap_as_i64_u8"), None);
        assert_eq!(conv_of("add_checked_i128"), None);
    }
}
