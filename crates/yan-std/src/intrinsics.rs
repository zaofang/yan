//! Intrinsic signatures, spelled `<op>_<scalar>` (assumption Y4), generated from
//! `intrinsics.toml`: [`INTS`], [`FLOATS`], [`BITS`] and the per-family op table.

include!(concat!(env!("OUT_DIR"), "/intrinsics.rs"));

/// The widest arbitrary-width integer the backends carry in one machine word.
pub const MAX_WIDE: u8 = 63;

/// `(signed, bits)` of an arbitrary-width integer type (`u3`, `i12`); the table's own widths
/// (8, 16, 32) are in [`INTS`].
pub fn wide(ty: &str) -> Option<(bool, u8)> {
    let (sign, bits) = ty.split_at_checked(1)?;
    let signed = match sign {
        "u" => false,
        "i" => true,
        _ => return None,
    };
    if bits.starts_with('0') || !bits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let n: u8 = bits.parse().ok()?;
    ((1..=MAX_WIDE).contains(&n) && !matches!(n, 8 | 16 | 32)).then_some((signed, n))
}

/// The value range of an arbitrary-width integer type.
pub fn wide_range(ty: &str) -> Option<(i128, i128)> {
    let (signed, w) = wide(ty)?;
    Some(if signed {
        (-(1i128 << (w - 1)), (1i128 << (w - 1)) - 1)
    } else {
        (0, (1i128 << w) - 1)
    })
}

/// The value range of an integer type whose values the interpreter holds as `i128`: every type
/// of [`INTS`] but `u128`, and the arbitrary-width ones.
pub fn int_range(ty: &str) -> Option<(i128, i128)> {
    Some(match ty {
        "i8" => (i8::MIN.into(), i8::MAX.into()),
        "i16" => (i16::MIN.into(), i16::MAX.into()),
        "i32" => (i32::MIN.into(), i32::MAX.into()),
        "i64" => (i64::MIN.into(), i64::MAX.into()),
        "i128" => (i128::MIN, i128::MAX),
        "u8" => (0, u8::MAX.into()),
        "u16" => (0, u16::MAX.into()),
        "u32" => (0, u32::MAX.into()),
        "u64" => (0, u64::MAX.into()),
        "Addr" => (0, u64::MAX.into()),
        _ => return wide_range(ty),
    })
}

/// Whether `ty` is a fixed-width integer type the intrinsics cover.
pub fn is_int(ty: &str) -> bool {
    INTS.contains(&ty) || wide(ty).is_some()
}

pub struct Sig {
    pub arity: usize,
    pub ret: String,
}

fn sig(arity: usize, ret: &str) -> Option<Sig> {
    Some(Sig {
        arity,
        ret: ret.to_owned(),
    })
}

/// `wrap_as_<from>_<to>`, `sat_as_<from>_<to>` and `checked_as_<from>_<to>` between integer
/// types, as `(kind, from, to)`.
pub fn conversion(name: &str) -> Option<(&str, &str, &str)> {
    let (kind, rest) = CONVERSIONS
        .iter()
        .find_map(|k| Some((*k, name.strip_prefix(k)?.strip_prefix('_')?)))?;
    let (from, to) = rest.split_once('_')?;
    (is_int(from) && is_int(to)).then_some((kind, from, to))
}

pub fn lookup(name: &str) -> Option<Sig> {
    if let Some((arity, ret)) = special(name) {
        return sig(arity, ret);
    }
    if let Some((_, _, to)) = conversion(name) {
        return sig(1, to);
    }
    let (op, ty) = name.rsplit_once('_')?;
    let family = if is_int(ty) { "int" } else { family(ty)? };
    let (arity, ret) = family_op(family, op)?;
    sig(arity, if ret == "self" { ty } else { ret })
}
