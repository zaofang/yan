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
/// that many digits, which round-trips whenever any string of that length does.
fn shortest_exp(f: f64) -> String {
    let e = format!("{f:e}");
    let (m, _) = e.split_once('e').expect("exponent form");
    format!("{f:.*e}", m.replace(['-', '.'], "").len() - 1)
}

/// CPython `format(f, ".{prec}f")`: the exact value rounded half to even at `prec` digits.
pub fn float_fixed(f: f64, prec: usize) -> String {
    if f.is_nan() {
        return "nan".into();
    }
    format!("{f:.prec$}")
}
