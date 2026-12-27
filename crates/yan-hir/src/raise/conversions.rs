//! The numeric conversions elaboration lowers to one intrinsic per pair of types, raised to the
//! spelling Yan Agent writes (#2911): `wrap_as_<f>_<t>(x)`, `sat_as_<f>_<t>(x)` and
//! `checked_as_<f>_<t>(x)` as `wrap_as[T](x)`, `sat_as[T](x)` and `checked_as[T](x)` (R1112),
//! `to_f64_<f>(x)` as `float(x)` (R1396) and `trunc_f64_<t>(x)` as `trunc_as[T](x)` (R1397).
//! `int(x)` of a sized integer lowers to `checked_as_<f>_i64` and raises as `checked_as[int](x)`,
//! the conversion it is, since nothing records which of the two was written; `int(x)` of a
//! `bigint` lowers to `to_i64_bigint` and raises as `int(x)` (R1445).

use super::*;

/// The Yan type an intrinsic name's scalar part stands for: `i64` is `int`, `iN` is `intN`,
/// `uN` is `uintN` and `bigint` is itself.
fn type_name(s: &str) -> Option<String> {
    let digits = |b: &str| !b.is_empty() && b.bytes().all(|c| c.is_ascii_digit());
    match s {
        "i64" => Some("int".into()),
        "bigint" => Some("bigint".into()),
        _ => match (s.strip_prefix('i'), s.strip_prefix('u')) {
            (Some(b), _) if digits(b) => Some(format!("int{b}")),
            (_, Some(b)) if digits(b) => Some(format!("uint{b}")),
            _ => None,
        },
    }
}

/// The source form of the conversion intrinsic `p` applied to `x`, if `p` is one.
fn source_form(p: &str, x: Expr) -> Option<Expr> {
    let generic = |f: &str, t: &str| {
        let f = e(ExprKind::Index(Box::new(name(f)), Box::new(name(t))));
        call(f, vec![arg(x.clone())])
    };
    if let Some(from) = p.strip_prefix("to_f64_") {
        type_name(from)?;
        return Some(call(name("float"), vec![arg(x)]));
    }
    // Only `int(x)` of a `bigint` lowers to it (R1445).
    if p == "to_i64_bigint" {
        return Some(call(name("int"), vec![arg(x)]));
    }
    if let Some(to) = p.strip_prefix("trunc_f64_") {
        return Some(generic("trunc_as", &type_name(to)?));
    }
    let (kind, types) = ["wrap_as", "sat_as", "checked_as"]
        .into_iter()
        .find_map(|k| Some((k, p.strip_prefix(k)?.strip_prefix('_')?)))?;
    let (from, to) = types.split_once('_')?;
    type_name(from)?;
    let to = type_name(to).filter(|t| t != "bigint")?;
    Some(generic(kind, &to))
}

impl Fold<'_> {
    /// A conversion intrinsic's call as Yan Agent writes it; None for any other call, and for a
    /// function of the module that happens to carry such a name.
    pub(super) fn conversion(&mut self, c: &y::Call) -> R<Option<Expr>> {
        let [p] = c.path.as_slice() else {
            return Ok(None);
        };
        let vals = self.values(c);
        let ([x], false) = (vals.as_slice(), self.marks.fns.contains_key(p)) else {
            return Ok(None);
        };
        if source_form(p, name("_")).is_none() {
            return Ok(None);
        }
        let x = self.atom(x)?;
        Ok(source_form(p, x))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shown(p: &str) -> Option<String> {
        source_form(p, name("x")).map(|x| format!("{x:?}"))
    }

    #[test]
    fn intrinsic_names_take_their_source_spelling() {
        assert_eq!(type_name("i64").as_deref(), Some("int"));
        assert_eq!(type_name("u128").as_deref(), Some("uint128"));
        assert_eq!(type_name("i24").as_deref(), Some("int24"));
        assert_eq!(type_name("f64"), None);
        assert!(shown("to_f64_i128").is_some_and(|s| s.contains("\"float\"")));
        assert!(shown("to_i64_bigint").is_some_and(|s| s.contains("\"int\"")));
        assert_eq!(shown("to_i64_u8"), None);
        assert!(
            shown("trunc_f64_u8")
                .is_some_and(|s| s.contains("\"trunc_as\"") && s.contains("\"uint8\""))
        );
        assert!(
            shown("checked_as_u8_i64")
                .is_some_and(|s| s.contains("\"checked_as\"") && s.contains("\"int\""))
        );
        assert!(shown("wrap_as_i32_u8").is_some_and(|s| s.contains("\"wrap_as\"")));
        assert_eq!(shown("wrap_as_f64_u8"), None);
        assert_eq!(shown("to_f64_str"), None);
        assert_eq!(shown("sat_as"), None);
    }
}
