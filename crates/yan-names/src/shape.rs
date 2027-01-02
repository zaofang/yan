//! The shape of a name (13.1), checked by one function per kind wherever a name enters a
//! program: the readers of both surfaces and the reifiers of std.meta (RFC 0176 D4).

/// A value name (a variable, function, field, module or capability): lowercase words joined by
/// single underscores, `[a-z][a-z0-9]*(_[a-z0-9]+)*`, so no leading, trailing or doubled
/// underscore (E110).
pub fn is_value_name(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_lowercase())
        && !s.ends_with('_')
        && !s.as_bytes().windows(2).any(|w| w == b"__")
        && s.bytes()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
}

/// Two capitals in a row, which a type name may not have: `HTTPError` has no word split (E112).
pub fn has_consecutive_capitals(s: &str) -> bool {
    s.as_bytes()
        .windows(2)
        .any(|w| w[0].is_ascii_uppercase() && w[1].is_ascii_uppercase())
}

/// The type names std spells with two capitals in a row, which N07 leaves as they are: `CStr`
/// (12.1) is a built-in type word, so a module that writes it means std's.
pub const STD_SPELLED: [&str; 2] = ["CStr", "CString"];

/// Whether N07 renames `n`, a name with consecutive capitals (14.4, 16.1): a type-shaped name,
/// letters and digits only, with a lowercase letter (`HTTPError`). A name of capitals alone, such
/// as a constant `LIMIT` or `MAX_SIZE`, is left as written.
pub fn n07_renames(n: &str) -> bool {
    n.bytes().all(|c| c.is_ascii_alphanumeric())
        && n.bytes().any(|c| c.is_ascii_lowercase())
        && !STD_SPELLED.contains(&n)
}

/// `n`, a type name with consecutive capitals, as N07 normalizes it (14.4): a run of capitals is
/// one word, its first letter kept and the rest lowered (`GetHTTP` is `GetHttp`, `HTTP2Client`
/// is `Http2Client`, `CStr` is `Cstr`), except that a run of three or more followed by a
/// lowercase letter ends where its last capital starts the next word (`HTTPError` is
/// `HttpError`, `IOError` is `IoError`). The result has no two capitals in a row, and as many
/// characters as `n`, so a rename keeps every span.
pub fn normalized_type_name(n: &str) -> String {
    let b = n.as_bytes();
    let mut out = String::with_capacity(n.len());
    let mut i = 0;
    while i < b.len() {
        if !b[i].is_ascii_uppercase() {
            out.push(b[i] as char);
            i += 1;
            continue;
        }
        let mut k = i;
        while k < b.len() && b[k].is_ascii_uppercase() {
            k += 1;
        }
        let run = k - i;
        let split = run >= 3 && k < b.len() && b[k].is_ascii_lowercase();
        let word_end = if split { k - 1 } else { k };
        out.push(b[i] as char);
        out.extend(
            b[i + 1..word_end]
                .iter()
                .map(|c| c.to_ascii_lowercase() as char),
        );
        if split {
            out.push(b[k - 1] as char);
        }
        i = k;
    }
    out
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
    fn consecutive_capitals_normalize_to_one_word_list() {
        for (from, to) in [
            ("HTTPError", "HttpError"),
            ("HTTPClient", "HttpClient"),
            ("IOError", "IoError"),
            ("GetHTTP", "GetHttp"),
            ("HTTP2Client", "Http2Client"),
            ("CStr", "Cstr"),
            ("XAxis", "Xaxis"),
            ("JSONValue", "JsonValue"),
            ("HttpError", "HttpError"),
        ] {
            let got = normalized_type_name(from);
            assert_eq!(got, to, "{from}");
            assert!(is_type_name(&got), "{got}");
            assert_eq!(got.len(), from.len());
        }
    }

    #[test]
    fn n07_renames_mixed_case_type_names_only() {
        for (n, renames) in [
            ("HTTPError", true),
            ("XAxis", true),
            ("LIMIT", false),
            ("MAX_SIZE", false),
            ("CStr", false),
        ] {
            assert_eq!(n07_renames(n), renames, "{n}");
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
