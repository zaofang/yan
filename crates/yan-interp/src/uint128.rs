//! `uint128` (#2923): every value is a [`Value::U128`], `0` to `2**128 - 1`, so printing,
//! ordering, hashing and equality read the type from the value as they do for every other
//! scalar. The `<op>_u128` intrinsics are here; an operand of another representation is refused
//! (practice 13), never reinterpreted.

use yan_rt::panic_text::{Arith, div_zero, overflow};

use crate::{Operand, R, Value, panic, panic_fields, unsupported};

const W: u32 = 128;

const SHIFTS: &[&str] = &["shl", "shr", "wrapping_shl", "rotate_left", "rotate_right"];

/// `op` on `uint128`; `None` when `op` is not a `uint128` operation.
pub(crate) fn op(op: &str, args: &[Value]) -> Option<R<Value>> {
    use Value::{Bool, Int, U128};
    let count = |n: u32| Ok(Int(n.into()));
    Some(match (op, args) {
        ("add_checked", [U128(a), U128(b)]) => checked(Arith::Add, a.checked_add(*b), *a, *b),
        ("sub_checked", [U128(a), U128(b)]) => checked(Arith::Sub, a.checked_sub(*b), *a, *b),
        ("mul_checked", [U128(a), U128(b)]) => checked(Arith::Mul, a.checked_mul(*b), *a, *b),
        ("floordiv" | "mod", [U128(a), U128(0)]) => {
            let arith = if op == "mod" {
                Arith::Mod
            } else {
                Arith::FloorDiv
            };
            panic_fields(
                "div_zero",
                div_zero(arith, a),
                vec![
                    ("dividend", Operand::Uint(*a)),
                    ("divisor", Operand::Uint(0)),
                ],
            )
        }
        // Unsigned floor division is truncation.
        ("floordiv", [U128(a), U128(b)]) => Ok(U128(a / b)),
        ("mod", [U128(a), U128(b)]) => Ok(U128(a % b)),
        ("div", [U128(a), U128(b)]) => Ok(Value::Float(yan_rt::num::div_u128(*a, *b))),
        ("and", [U128(a), U128(b)]) => Ok(U128(a & b)),
        ("or", [U128(a), U128(b)]) => Ok(U128(a | b)),
        ("xor", [U128(a), U128(b)]) => Ok(U128(a ^ b)),
        ("eq", [U128(a), U128(b)]) => Ok(Bool(a == b)),
        ("ne", [U128(a), U128(b)]) => Ok(Bool(a != b)),
        ("lt", [U128(a), U128(b)]) => Ok(Bool(a < b)),
        ("le", [U128(a), U128(b)]) => Ok(Bool(a <= b)),
        ("gt", [U128(a), U128(b)]) => Ok(Bool(a > b)),
        ("ge", [U128(a), U128(b)]) => Ok(Bool(a >= b)),
        // A shift that drops a set bit overflows, as on every other integer type.
        // A shift or rotation amount is an `int`, or a `uint128` where the elaborator typed a
        // literal amount by the left operand.
        (_, [U128(a), U128(n)]) if SHIFTS.contains(&op) => {
            let n = if op.starts_with("rotate") {
                (*n % u128::from(W)) as i128
            } else {
                i128::try_from(*n).unwrap_or(i128::MAX)
            };
            return self::op(op, &[U128(*a), Int(n)]);
        }
        ("shl", [U128(a), Int(n)]) => amount(*n).and_then(|n| {
            let r = a << n;
            if r >> n == *a {
                Ok(U128(r))
            } else {
                panic("overflow")
            }
        }),
        ("shr", [U128(a), Int(n)]) => amount(*n).map(|n| U128(a >> n)),
        ("wrapping_shl", [U128(a), Int(n)]) => amount(*n).map(|n| U128(a << n)),
        ("rotate_left", [U128(a), Int(n)]) => Ok(U128(a.rotate_left(turn(*n)))),
        ("rotate_right", [U128(a), Int(n)]) => Ok(U128(a.rotate_right(turn(*n)))),
        ("not", [U128(a)]) => Ok(U128(!a)),
        ("swap_bytes", [U128(a)]) => Ok(U128(a.swap_bytes())),
        ("reverse_bits", [U128(a)]) => Ok(U128(a.reverse_bits())),
        ("count_ones", [U128(a)]) => count(a.count_ones()),
        ("count_zeros", [U128(a)]) => count(a.count_zeros()),
        ("leading_zeros", [U128(a)]) => count(a.leading_zeros()),
        ("trailing_zeros", [U128(a)]) => count(a.trailing_zeros()),
        ("bit_width", [U128(a)]) => count(W - a.leading_zeros()),
        ("is_power_of_two", [U128(a)]) => Ok(Bool(a.is_power_of_two())),
        _ if yan_std::intrinsics::lookup(&format!("{op}_u128")).is_some() => {
            return Some(unsupported(format!(
                "`{op}_u128` on an operand that is not a `uint128` value"
            )));
        }
        _ => return None,
    })
}

fn checked(op: Arith, v: Option<u128>, a: u128, b: u128) -> R<Value> {
    match v {
        Some(v) => Ok(Value::U128(v)),
        None => panic_fields(
            "overflow",
            overflow(op, a, b, "u128"),
            vec![
                ("type", Operand::Type("u128".into())),
                ("left", Operand::Uint(a)),
                ("right", Operand::Uint(b)),
            ],
        ),
    }
}

/// A shift amount in `0..128`, or an `overflow` panic.
fn amount(n: i128) -> R<u32> {
    match u32::try_from(n) {
        Ok(n) if n < W => Ok(n),
        _ => panic("overflow"),
    }
}

/// A rotation amount, taken modulo 128 as on every other width.
fn turn(n: i128) -> u32 {
    n.rem_euclid(W.into()) as u32
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Stop;

    const MAX: u128 = u128::MAX;
    const HALF: u128 = 1 << 127;

    fn run(name: &str, args: &[Value]) -> R<Value> {
        crate::intrinsic(name, args).expect("an intrinsic")
    }

    fn kind(r: R<Value>) -> String {
        match r {
            Err(Stop::Panic(p)) => p.kind,
            r => panic!("not a panic: {r:?}"),
        }
    }

    #[test]
    fn arithmetic_covers_the_whole_range() {
        use Value::U128;
        assert_eq!(
            run("add_checked_u128", &[U128(HALF), U128(HALF - 1)]).ok(),
            Some(U128(MAX))
        );
        assert_eq!(
            run("sub_checked_u128", &[U128(MAX), U128(HALF)]).ok(),
            Some(U128(HALF - 1))
        );
        assert_eq!(
            run("mul_checked_u128", &[U128(HALF - 1), U128(2)]).ok(),
            Some(U128(MAX - 1))
        );
        assert_eq!(
            run("floordiv_u128", &[U128(MAX), U128(HALF)]).ok(),
            Some(U128(1))
        );
        assert_eq!(
            run("mod_u128", &[U128(MAX), U128(HALF)]).ok(),
            Some(U128(HALF - 1))
        );
        assert_eq!(
            run("gt_u128", &[U128(HALF), U128(HALF - 1)]).ok(),
            Some(Value::Bool(true))
        );
    }

    #[test]
    fn overflow_and_zero_divisors_panic() {
        use Value::U128;
        assert_eq!(
            kind(run("add_checked_u128", &[U128(MAX), U128(1)])),
            "overflow"
        );
        assert_eq!(
            kind(run("sub_checked_u128", &[U128(0), U128(1)])),
            "overflow"
        );
        assert_eq!(
            kind(run("mul_checked_u128", &[U128(HALF), U128(2)])),
            "overflow"
        );
        assert_eq!(kind(run("floordiv_u128", &[U128(1), U128(0)])), "div_zero");
        assert_eq!(kind(run("mod_u128", &[U128(1), U128(0)])), "div_zero");
        assert_eq!(
            kind(run("shl_u128", &[U128(HALF), Value::Int(1)])),
            "overflow"
        );
        assert_eq!(
            kind(run("shr_u128", &[U128(1), Value::Int(128)])),
            "overflow"
        );
    }

    #[test]
    fn bit_operations_use_all_128_bits() {
        use Value::{Int, U128};
        assert_eq!(run("not_u128", &[U128(0)]).ok(), Some(U128(MAX)));
        assert_eq!(
            run("shr_u128", &[U128(MAX), U128(64)]).ok(),
            Some(U128(u64::MAX.into()))
        );
        assert_eq!(
            run("rotate_left_u128", &[U128(HALF), Int(1)]).ok(),
            Some(U128(1))
        );
        assert_eq!(
            run("rotate_right_u128", &[U128(1), Int(-1)]).ok(),
            Some(U128(2))
        );
        assert_eq!(
            run("rotate_left_u128", &[U128(1), U128(MAX)]).ok(),
            Some(U128(HALF))
        );
        assert_eq!(run("leading_zeros_u128", &[U128(HALF)]).ok(), Some(Int(0)));
        assert_eq!(run("bit_width_u128", &[U128(MAX)]).ok(), Some(Int(128)));
        assert_eq!(
            run("is_power_of_two_u128", &[U128(HALF)]).ok(),
            Some(Value::Bool(true))
        );
        assert_eq!(
            run("swap_bytes_u128", &[U128(0xff)]).ok(),
            Some(U128(0xff << 120))
        );
    }

    #[test]
    fn conversions_read_the_source_by_its_type() {
        use Value::{Int, U128};
        assert_eq!(run("wrap_as_i64_u128", &[Int(-1)]).ok(), Some(U128(MAX)));
        assert_eq!(run("wrap_as_u128_i128", &[U128(MAX)]).ok(), Some(Int(-1)));
        assert_eq!(
            run("wrap_as_u128_u8", &[U128(MAX - 1)]).ok(),
            Some(Int(254))
        );
        assert_eq!(run("sat_as_i64_u128", &[Int(-5)]).ok(), Some(U128(0)));
        assert_eq!(
            run("sat_as_u128_i128", &[U128(MAX)]).ok(),
            Some(Int(i128::MAX))
        );
        assert_eq!(
            run("checked_as_i128_u128", &[Int(i128::MAX)]).ok(),
            Some(U128(HALF - 1))
        );
        assert_eq!(kind(run("checked_as_u128_i64", &[U128(HALF)])), "overflow");
        assert_eq!(kind(run("checked_as_i128_u128", &[Int(-1)])), "overflow");
    }

    /// A `uint128` operation never reads an `int` value as a `uint128` (practice 13).
    #[test]
    fn another_representation_is_refused() {
        let r = run("add_checked_u128", &[Value::Int(1), Value::U128(1)]);
        assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");
        let r = run("checked_as_u128_i64", &[Value::Int(1)]);
        assert!(matches!(r, Err(Stop::Unsupported(_))), "{r:?}");
    }
}
