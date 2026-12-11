//! Bit operators and the `std.bits` functions on fixed-width integers and `bigint`, as
//! `<op>_<type>` intrinsics. Fixed-width values are their two's-complement pattern.

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

use crate::{R, Value, int_range, panic};

fn width(ty: &str) -> Option<u32> {
    Some(match ty {
        "i8" | "u8" => 8,
        "i16" | "u16" => 16,
        "i32" | "u32" => 32,
        "i64" | "u64" | "Addr" => 64,
        "i128" | "u128" => 128,
        _ => return yan_std::intrinsics::wide(ty).map(|(_, w)| w.into()),
    })
}

fn mask(w: u32) -> u128 {
    u128::MAX >> (128 - w)
}

fn pattern(a: i128, w: u32) -> u128 {
    a as u128 & mask(w)
}

fn from_pattern(p: u128, w: u32, signed: bool) -> i128 {
    if signed && w < 128 && (p >> (w - 1)) & 1 == 1 {
        (p | !mask(w)) as i128
    } else {
        p as i128
    }
}

/// A shift amount in `0..w`, or an `overflow` panic.
fn amount(n: i128, w: u32) -> R<u32> {
    match u32::try_from(n) {
        Ok(n) if n < w => Ok(n),
        _ => panic("overflow"),
    }
}

/// `op` on fixed-width integer type `ty`; `None` when `op` is not a bit operation.
pub(crate) fn int(op: &str, ty: &str, args: &[Value]) -> Option<R<Value>> {
    let w = width(ty)?;
    let signed = ty.starts_with('i');
    let int = |p: u128| Ok(Value::Int(from_pattern(p, w, signed)));
    let count = |n: u32| Ok(Value::Int(n.into()));
    Some(match (op, args) {
        ("shl", [Value::Int(a), Value::Int(n)]) => amount(*n, w).and_then(|n| {
            let r = a.wrapping_shl(n);
            let (lo, hi) = int_range(ty).expect("an integer type");
            if r >> n != *a || r < lo || r > hi {
                panic("overflow")
            } else {
                Ok(Value::Int(r))
            }
        }),
        ("shr", [Value::Int(a), Value::Int(n)]) => amount(*n, w).map(|n| Value::Int(a >> n)),
        ("wrapping_shl", [Value::Int(a), Value::Int(n)]) => {
            amount(*n, w).and_then(|n| int(pattern(*a, w) << n & mask(w)))
        }
        ("rotate_left" | "rotate_right", [Value::Int(a), Value::Int(n)]) => {
            let n = n.rem_euclid(w.into()) as u32;
            let n = if op == "rotate_left" { n } else { (w - n) % w };
            let p = pattern(*a, w);
            int(if n == 0 {
                p
            } else {
                (p << n | p >> (w - n)) & mask(w)
            })
        }
        ("not", [Value::Int(a)]) => int(!pattern(*a, w) & mask(w)),
        ("swap_bytes", [Value::Int(a)]) if w % 8 == 0 => {
            int(pattern(*a, w).swap_bytes() >> (128 - w))
        }
        ("swap_bytes", _) => crate::unsupported(format!("`swap_bytes` on `{ty}`, not whole bytes")),
        ("reverse_bits", [Value::Int(a)]) => int(pattern(*a, w).reverse_bits() >> (128 - w)),
        ("count_ones", [Value::Int(a)]) => count(pattern(*a, w).count_ones()),
        ("count_zeros", [Value::Int(a)]) => count(w - pattern(*a, w).count_ones()),
        ("leading_zeros", [Value::Int(a)]) => count(pattern(*a, w).leading_zeros() - (128 - w)),
        ("trailing_zeros", [Value::Int(a)]) => count(pattern(*a, w).trailing_zeros().min(w)),
        ("bit_width", [Value::Int(a)]) => count(128 - pattern(*a, w).leading_zeros()),
        ("is_power_of_two", [Value::Int(a)]) => Ok(Value::Bool(*a > 0 && a & (a - 1) == 0)),
        _ => return None,
    })
}

/// `v` wrapped to the fixed-width integer type `ty`; unchanged for any other name.
pub(crate) fn wrap_to(ty: &str, v: i128) -> i128 {
    match width(ty) {
        Some(w) if w < 128 => from_pattern(pattern(v, w), w, ty.starts_with('i')),
        _ => v,
    }
}

/// `wrap_as`, `sat_as` and `checked_as` between fixed-width integer types, `uint128` (a
/// [`Value::U128`]) included (#2923).
pub(crate) fn conversion(name: &str, args: &[Value]) -> Option<R<Value>> {
    let (kind, from, to) = yan_std::intrinsics::conversion(name)?;
    // The source as its two's-complement pattern, and whether it is negative.
    let (p, neg) = match args {
        [Value::U128(a)] if from == "u128" => (*a, false),
        [Value::Int(a)] if from != "u128" => (*a as u128, *a < 0),
        _ => {
            return Some(crate::unsupported(format!(
                "`{name}` on an operand that is not a `{from}` value"
            )));
        }
    };
    let (lo, hi) = match to {
        "u128" => (0, u128::MAX),
        _ => int_range(to).map(|(lo, hi)| (lo, hi as u128))?,
    };
    // `p` read at `to`, for a source value inside `to`'s range.
    let at = |p: u128| match to {
        "u128" => Value::U128(p),
        _ => Value::Int(p as i128),
    };
    Some(match kind {
        "wrap_as" => {
            let w = width(to)?;
            let p = pattern(p as i128, w);
            Ok(match to {
                "u128" => Value::U128(p),
                _ => Value::Int(from_pattern(p, w, to.starts_with('i'))),
            })
        }
        "sat_as" if neg && (p as i128) < lo => Ok(at(lo as u128)),
        "sat_as" if !neg && p > hi => Ok(at(hi)),
        "sat_as" => Ok(at(p)),
        _ if (neg && p as i128 >= lo) || (!neg && p <= hi) => Ok(at(p)),
        _ => panic("overflow"),
    })
}

/// `to_f64_<type>` and `trunc_f64_<type>`: `float(x)` and `trunc_as[T](x)` between `float` and an
/// integer type, `bigint` included (RFC 0172 D1, D2), with yan-rt's rounding and range check.
pub(crate) fn int_float(name: &str, args: &[Value]) -> Option<R<Value>> {
    let (op, ty) = name.rsplit_once('_')?;
    Some(match (op, args) {
        ("to_f64", [Value::BigInt(a)]) => Ok(Value::Float(yan_rt::bigint::to_f64_of(a))),
        // `int(x)` of a `bigint` (R1443): the value when it fits `int`.
        ("to_i64", [Value::BigInt(a)]) => match i64::try_from(a) {
            Ok(i) => Ok(Value::Int(i.into())),
            Err(_) => panic("overflow"),
        },
        ("to_f64", [Value::U128(a)]) if ty == "u128" => {
            Ok(Value::Float(yan_rt::num::f64_of_u128(*a)))
        }
        ("to_f64", [Value::Int(a)]) => {
            int_range(ty)?;
            Ok(Value::Float(yan_rt::num::f64_of_int(*a)))
        }
        ("trunc_f64", [Value::Float(f)]) if ty == "bigint" => {
            match yan_rt::bigint::of_f64_trunc(*f) {
                Some(b) => Ok(Value::BigInt(b)),
                None => panic(yan_rt::num::FLOAT_TO_INT),
            }
        }
        ("trunc_f64", [Value::Float(f)]) if ty == "u128" => match yan_rt::num::trunc_u128(*f) {
            Some(u) => Ok(Value::U128(u)),
            None => panic(yan_rt::num::FLOAT_TO_INT),
        },
        ("trunc_f64", [Value::Float(f)]) => {
            let (lo, hi) = int_range(ty)?;
            match yan_rt::num::trunc_in(*f, lo, hi) {
                Some(i) => Ok(Value::Int(i)),
                None => panic(yan_rt::num::FLOAT_TO_INT),
            }
        }
        _ => return None,
    })
}

/// `op` on `bigint`, as Python's infinite two's complement.
pub(crate) fn bigint(op: &str, args: &[Value], heap: usize) -> Option<R<Value>> {
    let shift = |n: &i128| match usize::try_from(*n) {
        Ok(n) => Ok(n),
        Err(_) => panic("overflow"),
    };
    let big = |b: BigInt| Ok(Value::BigInt(b));
    Some(match (op, args) {
        ("and", [Value::BigInt(a), Value::BigInt(b)]) => big(a & b),
        ("or", [Value::BigInt(a), Value::BigInt(b)]) => big(a | b),
        ("xor", [Value::BigInt(a), Value::BigInt(b)]) => big(a ^ b),
        ("shl", [Value::BigInt(a), Value::Int(n)]) => shift(n).and_then(|n| {
            if a.is_zero() {
                return big(BigInt::ZERO);
            }
            let input = usize::try_from(a.bits()).map_err(|_| crate::Stop::Limit("heap"))?;
            let bits = input.checked_add(n).ok_or(crate::Stop::Limit("heap"))?;
            let limb = usize::BITS as usize;
            let storage = if n >= limb {
                // Whole-limb shifts reserve space for the original magnitude plus a carry.
                n / limb + input.div_ceil(limb) + 1
            } else if bits <= limb {
                0 // The magnitude stays in its inline digit.
            } else if input <= limb {
                2 // The inline magnitude grows to two heap digits.
            } else if bits.div_ceil(limb) > input.div_ceil(limb) {
                // A partial-limb shift clones the original digits, then may grow the Vec.
                (2 * input.div_ceil(limb)).max(4)
            } else {
                input.div_ceil(limb)
            };
            crate::allocation(storage, limb / 8, heap)?;
            big(a << n)
        }),
        ("shr", [Value::BigInt(a), Value::Int(n)]) => shift(n).and_then(|n| big(a >> n)),
        ("not", [Value::BigInt(a)]) => big(!a),
        ("count_ones", [Value::BigInt(a)]) => Ok(Value::Int(a.magnitude().count_ones().into())),
        ("bit_width", [Value::BigInt(a)]) => Ok(Value::Int(if a.is_zero() {
            0
        } else {
            a.abs().bits().to_i128().expect("fits")
        })),
        _ => return None,
    })
}

/// The generic `std.bits` declarations. The elaborator lowers every call to the typed
/// `<f>_<type>` operation, so these run only for a call it could not type.
pub(crate) static BINDS: &[(yan_std::registry::Id, crate::bind::Bind)] = {
    use crate::bind::Bind;
    use yan_std::registry::id::*;
    const UNTYPED: Bind = Bind::Plain(|_| crate::unsupported("a `bits` call without a known type"));
    &[
        (STD_BITS_COUNT_ONES, UNTYPED),
        (STD_BITS_COUNT_ZEROS, UNTYPED),
        (STD_BITS_LEADING_ZEROS, UNTYPED),
        (STD_BITS_TRAILING_ZEROS, UNTYPED),
        (STD_BITS_BIT_WIDTH, UNTYPED),
        (STD_BITS_ROTATE_LEFT, UNTYPED),
        (STD_BITS_ROTATE_RIGHT, UNTYPED),
        (STD_BITS_SWAP_BYTES, UNTYPED),
        (STD_BITS_REVERSE_BITS, UNTYPED),
        (STD_BITS_IS_POWER_OF_TWO, UNTYPED),
        (STD_BITS_WRAPPING_SHL, UNTYPED),
    ]
};

#[cfg(test)]
#[test]
fn bigint_shift_checks_result_storage() {
    let args = [Value::BigInt(BigInt::from(3)), Value::Int(128)];
    assert!(matches!(
        bigint("shl", &args, 8),
        Some(Err(crate::Stop::Limit("heap")))
    ));
    assert_eq!(
        bigint("shl", &args, 64).unwrap().unwrap(),
        Value::BigInt(BigInt::from(3) << 128usize)
    );
}
