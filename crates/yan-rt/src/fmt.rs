//! CPython-compatible text forms (SQ20).

/// CPython `repr` of a str.
pub fn repr(s: &str) -> String {
    let q = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::from(q);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == q => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push(q);
    out
}

/// CPython float `repr`: shortest round-trip digits, exponent form outside [1e-4, 1e16).
pub fn float_repr(f: f64) -> String {
    if f.is_nan() {
        return "nan".into();
    }
    if f.is_infinite() {
        return if f > 0.0 { "inf" } else { "-inf" }.into();
    }
    let a = f.abs();
    if a != 0.0 && !(1e-4..1e16).contains(&a) {
        let e = shortest_exp(f);
        let (m, x) = e.split_once('e').expect("exponent form");
        let (sign, digits) = match x.strip_prefix('-') {
            Some(d) => ('-', d),
            None => ('+', x),
        };
        return format!("{m}e{sign}{digits:0>2}");
    }
    let e = shortest_exp(f);
    let (m, x) = e.split_once('e').expect("exponent form");
    let x: i32 = x.parse().expect("exponent");
    let digits = m.replace(['-', '.'], "").len() as i32;
    let s = format!("{f:.*}", (digits - 1 - x).max(0) as usize);
    if s.contains('.') { s } else { format!("{s}.0") }
}

/// The shortest round-trip digits in exponent form, a tie between two such strings going to the
/// even one as CPython's `repr` does (Rust picks the upper): the correctly rounded string of
/// that many digits when it reads back as `f`, else Rust's shortest digits, which always do. The
/// rounded string can miss where the rounding interval is lopsided, at a power of two (#2468).
fn shortest_exp(f: f64) -> String {
    let e = format!("{f:e}");
    let (m, _) = e.split_once('e').expect("exponent form");
    let rounded = format!("{f:.*e}", m.replace(['-', '.'], "").len() - 1);
    if rounded.parse::<f64>() == Ok(f) {
        rounded
    } else {
        e
    }
}

/// CPython `format(f, ".{prec}f")`: the exact value rounded half to even at `prec` digits.
pub fn float_fixed(f: f64, prec: usize) -> String {
    if f.is_nan() {
        return "nan".into();
    }
    format!("{f:.prec$}")
}

/// CPython `format(f, spec)` for a float presentation type `ty`: `e E f F g G %`, or `r` for none.
/// `prec` is `None` only for `r`, which is then `repr`. `alt` is the `#` option and `zero` the `z`
/// one. Digits are the exact binary value rounded half to even; a NaN shows no sign.
pub fn float_spec(f: f64, prec: Option<usize>, ty: char, alt: bool, zero: bool) -> String {
    let f = if ty == '%' { f * 100.0 } else { f };
    let mut s = if f.is_nan() {
        "nan".to_owned()
    } else if f.is_infinite() {
        if f > 0.0 { "inf" } else { "-inf" }.to_owned()
    } else {
        match (ty.to_ascii_lowercase(), prec) {
            ('e', Some(p)) => exponent(f, p, alt),
            ('f' | '%', Some(p)) => fixed(f, p, alt),
            ('g', Some(p)) => general(f, p, alt, false),
            (_, Some(p)) => general(f, p, alt, true),
            (_, None) => {
                let r = float_repr(f);
                match r.split_once('e') {
                    Some((m, x)) if alt && !m.contains('.') => format!("{m}.e{x}"),
                    _ => r,
                }
            }
        }
    };
    let mantissa = s.split('e').next().unwrap_or_default();
    if zero && s.starts_with('-') && mantissa[1..].chars().all(|c| c == '0' || c == '.') {
        s.remove(0);
    }
    if ty == '%' {
        s.push('%');
    }
    if ty.is_ascii_uppercase() {
        s.make_ascii_uppercase();
    }
    s
}

/// `float_spec` with the type and flags packed in `form` (a code point, 0 for no type, plus 256
/// for `#` and 512 for `z`) and a negative `prec` for none: the `std.fmt.show_float` intrinsic.
pub fn float_form(f: f64, prec: i64, form: i64) -> String {
    let ty = char::from_u32((form & 0xff) as u32)
        .filter(|c| *c != '\0')
        .unwrap_or('r');
    float_spec(
        f,
        usize::try_from(prec).ok(),
        ty,
        form & 256 != 0,
        form & 512 != 0,
    )
}

fn fixed(f: f64, prec: usize, alt: bool) -> String {
    let s = format!("{f:.prec$}");
    if alt && prec == 0 { s + "." } else { s }
}

/// `d.ddde+XX`: Rust's digits, CPython's exponent of a sign and at least two digits.
fn exponent(f: f64, prec: usize, alt: bool) -> String {
    let s = format!("{f:.prec$e}");
    let (m, x) = s.split_once('e').expect("exponent form");
    let x: i32 = x.parse().expect("exponent");
    let dot = if alt && prec == 0 { "." } else { "" };
    let sign = if x < 0 { '-' } else { '+' };
    format!("{m}{dot}e{sign}{:02}", x.unsigned_abs())
}

/// CPython's `g` with `prec` significant digits; `dot0` is the no-type form, which switches to
/// the exponent one digit earlier and keeps a `.0` on a whole number.
fn general(f: f64, prec: usize, alt: bool, dot0: bool) -> String {
    let p = prec.max(1);
    let e = format!("{f:.*e}", p - 1);
    let x: i64 = e
        .split_once('e')
        .expect("exponent form")
        .1
        .parse()
        .expect("exponent");
    let decpt = x + 1;
    let limit = p as i64 - i64::from(dot0);
    let s = if decpt <= -4 || decpt > limit {
        exponent(f, p - 1, alt)
    } else {
        fixed(f, (p as i64 - decpt) as usize, alt)
    };
    if alt {
        return s;
    }
    let (m, x) = match s.split_once('e') {
        Some((m, x)) => (m, Some(x)),
        None => (s.as_str(), None),
    };
    let m = if m.contains('.') {
        m.trim_end_matches('0').trim_end_matches('.')
    } else {
        m
    };
    match x {
        Some(x) => format!("{m}e{x}"),
        None if dot0 && !m.contains('.') => format!("{m}.0"),
        None => m.to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Expected values are CPython 3.13 `format(x, spec)`.
    #[test]
    fn float_spec_matches_cpython() {
        let cases: &[(f64, usize, char, bool, bool, &str)] = &[
            (1234.5, 6, 'e', false, false, "1.234500e+03"),
            (1234.5, 2, 'E', false, false, "1.23E+03"),
            (1234.5, 6, 'g', false, false, "1234.5"),
            (1e-05, 6, 'g', false, false, "1e-05"),
            (1234567.0, 6, 'g', false, false, "1.23457e+06"),
            (100.0, 3, 'r', false, false, "1e+02"),
            (1.0, 3, 'r', false, false, "1.0"),
            (9.9999, 3, 'r', false, false, "10.0"),
            (1e+16, 17, 'r', false, false, "1e+16"),
            (0.125, 2, '%', false, false, "12.50%"),
            (1.0, 0, '%', true, false, "100.%"),
            (1.0, 0, 'e', true, false, "1.e+00"),
            (5.0, 0, 'g', true, false, "5."),
            (1e-05, 6, 'g', true, false, "1.00000e-05"),
            (-0.0, 6, 'g', false, false, "-0"),
            (-0.0001, 2, 'f', false, true, "0.00"),
            (-0.0001, 1, 'e', false, true, "-1.0e-04"),
            (f64::INFINITY, 6, 'E', false, false, "INF"),
            (-f64::NAN, 6, 'F', false, false, "NAN"),
            (1.7976931348623157e+308, 0, '%', true, false, "inf%"),
            (2.675, 2, 'f', false, false, "2.67"),
        ];
        for &(x, p, ty, alt, zero, want) in cases {
            assert_eq!(
                float_spec(x, Some(p), ty, alt, zero),
                want,
                "{x} {p} {ty} {alt} {zero}"
            );
        }
        assert_eq!(float_spec(1e16, None, 'r', true, false), "1.e+16");
        assert_eq!(float_form(1.5, -1, 0), "1.5");
        assert_eq!(float_form(-0.0, 2, 'f' as i64 + 512), "0.00");
    }

    /// `repr` reads back as the float it shows, at every power of two (#2468), where the
    /// rounding interval is lopsided, and the tie of #2379 still goes to the even digits.
    #[test]
    fn float_repr_round_trips_at_powers_of_two() {
        for k in -1074..=1023 {
            let x = 2f64.powi(k);
            assert_eq!(float_repr(x).parse::<f64>(), Ok(x), "2 ** {k}");
            assert_eq!(float_repr(-x).parse::<f64>(), Ok(-x), "-2 ** {k}");
        }
        assert_eq!(float_repr(2f64.powi(-24)), "5.960464477539063e-08");
        assert_eq!(float_repr(-577486135484599.2), "-577486135484599.2");
    }
}
