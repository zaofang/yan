//! The shape of a name (13.1), checked by one function per kind wherever a name enters a
//! program: the readers of both surfaces and the reifiers of std.meta (RFC 0176 D4).

/// A value name (a variable, function, field, module or capability): lowercase words joined by
/// single underscores, `[a-z][a-z0-9]*(_[a-z0-9]+)*`, so no leading, trailing or doubled
/// underscore (E110).
pub fn is_value_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_lowercase())
        && !s.ends_with('_')
        && !s.contains("__")
        && s.bytes()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
}

/// Two capitals in a row, which a type name may not have: `HTTPError` has no word split (E112).
pub fn has_consecutive_capitals(s: &str) -> bool {
    s.as_bytes()
        .windows(2)
        .any(|w| w[0].is_ascii_uppercase() && w[1].is_ascii_uppercase())
}

/// A type name: PascalCase, `[A-Z][a-z0-9]*([A-Z][a-z0-9]*)*`, with no two consecutive capitals
/// (E112), so every type name is a well-defined word list (16.1).
pub fn is_type_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_uppercase())
        && s.bytes().all(|c| c.is_ascii_alphanumeric())
        && !has_consecutive_capitals(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn value_names() {
        for ok in ["x", "user_id", "a1_b2", "v2"] {
            assert!(is_value_name(ok), "{ok}");
        }
        for bad in [
            "", "_x", "x_", "a__b", "userId", "User", "1x", "x-y", "x y", "é", "class.x",
        ] {
            assert!(!is_value_name(bad), "{bad}");
        }
    }

    #[test]
    fn type_names() {
        for ok in ["Point", "HttpError", "Vec3", "A", "AbC"] {
            assert!(is_type_name(ok), "{ok}");
        }
        for bad in [
            "",
            "point",
            "HTTPError",
            "CStr",
            "My_Type",
            "Bad Name",
            "Ünicode",
            "X-Y",
            "Ok\n",
        ] {
            assert!(!is_type_name(bad), "{bad}");
        }
    }
}
