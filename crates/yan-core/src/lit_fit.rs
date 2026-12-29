//! Whether an integer literal can have a scalar type (R656): the one decision the Core checker
//! (`yan-check`) and the surfaces' elaborator (`yan-elab`) share, so a literal one refuses the
//! other refuses too (#4560).

use crate::ast::{int_parts, int_value, uint128_value};

/// The significand precision in bits of the IEEE 754 binary float type `ty` and its greatest
/// finite integer where that is below `2**127` (binary16's 65504), so a value of at most that
/// many significant bits, and not above the greatest, is exact; `None` for any other type.
fn binary_float(ty: &str) -> Option<(u32, Option<u128>)> {
    Some(match ty {
        "f16" => (11, Some(65504)),
        "bf16" => (8, None),
        "f32" => (24, None),
        "f64" => (53, None),
        "f128" => (113, None),
        _ => return None,
    })
}

/// Whether `ty` is an IEEE 754 binary float type: `f16`, `bf16`, `f32`, `f64` or `f128`.
pub fn is_binary_float(ty: &str) -> bool {
    binary_float(ty).is_some()
}

/// Whether the integer literal `text` (an optional `-`, then decimal, `0x`, `0o` or `0b` digits
/// with underscores) can have the scalar type `ty`: an integer type whose range holds its value,
/// or a binary float type in which its value is exactly representable, without rounding or
/// overflow (R656, 3.4); its sign does not matter there, so `2**127` is exact at `f64`. A
/// literal whose magnitude passes 128 bits, which no backend reads, fits no type. `None` where
/// `ty` is neither an integer nor a binary float type.
pub fn int_lit_fits(text: &str, ty: &str) -> Option<bool> {
    if let Some((precision, max)) = binary_float(ty) {
        let Some((_, v)) = int_parts(text) else {
            return Some(false);
        };
        let odd = v.checked_shr(v.trailing_zeros()).unwrap_or(0);
        let bits = u128::BITS - odd.leading_zeros();
        return Some(bits <= precision && max.is_none_or(|m| v <= m));
    }
    if ty == "u128" {
        return Some(uint128_value(text).is_some());
    }
    let (lo, hi) = yan_std::intrinsics::int_range(ty)?;
    Some(int_value(text).is_some_and(|v| (lo..=hi).contains(&v)))
}

#[cfg(test)]
mod tests {
    use super::int_lit_fits as fits;

    #[test]
    fn integer_ranges() {
        assert_eq!(fits("255", "u8"), Some(true));
        assert_eq!(fits("256", "u8"), Some(false));
        assert_eq!(fits("-1", "u8"), Some(false));
        assert_eq!(fits("-0", "u8"), Some(true));
        assert_eq!(fits("0xff", "u8"), Some(true));
        assert_eq!(fits("0x1_00", "u8"), Some(false));
        assert_eq!(fits("-128", "i8"), Some(true));
        assert_eq!(fits("-129", "i8"), Some(false));
        assert_eq!(fits("127", "i8"), Some(true));
        assert_eq!(fits("128", "i8"), Some(false));
        assert_eq!(fits("7", "u3"), Some(true));
        assert_eq!(fits("8", "u3"), Some(false));
        assert_eq!(fits("18446744073709551615", "u64"), Some(true));
        assert_eq!(fits("18446744073709551616", "Addr"), Some(false));
        assert_eq!(fits("9223372036854775807", "i64"), Some(true));
        assert_eq!(fits("9223372036854775808", "i64"), Some(false));
        let i128_min = "-170141183460469231731687303715884105728";
        assert_eq!(fits(i128_min, "i128"), Some(true));
        assert_eq!(
            fits("-170141183460469231731687303715884105729", "i128"),
            Some(false)
        );
        assert_eq!(
            fits("170141183460469231731687303715884105728", "i128"),
            Some(false)
        );
        let u128_max = "340282366920938463463374607431768211455";
        assert_eq!(fits(u128_max, "u128"), Some(true));
        assert_eq!(
            fits("340282366920938463463374607431768211456", "u128"),
            Some(false)
        );
        assert_eq!(fits("-1", "u128"), Some(false));
        assert_eq!(fits("1", "Str"), None);
        assert_eq!(fits("1", "dec128"), None);
    }

    #[test]
    fn binary_floats_take_exact_values() {
        assert_eq!(fits("9007199254740992", "f64"), Some(true));
        assert_eq!(fits("9007199254740993", "f64"), Some(false));
        assert_eq!(fits("-9007199254740993", "f64"), Some(false));
        assert_eq!(fits("18014398509481984", "f64"), Some(true));
        assert_eq!(fits("16777216", "f32"), Some(true));
        assert_eq!(fits("16777217", "f32"), Some(false));
        assert_eq!(fits("0x1000001", "f32"), Some(false));
        assert_eq!(fits("65504", "f16"), Some(true));
        assert_eq!(fits("65536", "f16"), Some(false));
        assert_eq!(fits("2049", "f16"), Some(false));
        assert_eq!(fits("256", "bf16"), Some(true));
        assert_eq!(fits("257", "bf16"), Some(false));
        assert_eq!(fits("0", "f64"), Some(true));
        assert_eq!(fits("-0", "f64"), Some(true));
        assert_eq!(
            fits("170141183460469231731687303715884105728", "f64"),
            Some(true)
        );
        assert_eq!(
            fits("-170141183460469231731687303715884105729", "f64"),
            Some(false)
        );
        let u128_max = "340282366920938463463374607431768211455";
        assert_eq!(fits(u128_max, "f64"), Some(false));
        assert_eq!(fits(u128_max, "f128"), Some(false));
        assert_eq!(
            fits("340282366920938463463374607431768211456", "f64"),
            Some(false)
        );
        assert_eq!(
            fits("0xff00_0000_0000_0000_0000_0000_0000_0000", "bf16"),
            Some(true)
        );
    }
}
