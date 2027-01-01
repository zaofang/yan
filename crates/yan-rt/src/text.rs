//! std.text kernels.

#[allow(unused_imports)]
use crate::os::prelude::*;
use unicode_segmentation::UnicodeSegmentation;

/// Extended grapheme clusters in `s`.
pub fn grapheme_count(s: &str) -> usize {
    s.graphemes(true).count()
}

/// `s` split at the first `sep`: before, the separator, after; `(s, "", "")` when absent.
pub fn partition<'a>(s: &'a str, sep: &'a str) -> (&'a str, &'a str, &'a str) {
    match s.split_once(sep) {
        Some((a, b)) => (a, sep, b),
        None => (s, "", ""),
    }
}

/// Python's `str.split()` with no separator: runs of `str.isspace` characters, no empty parts.
pub fn split_whitespace(s: &str) -> impl Iterator<Item = &str> {
    s.split(|c: char| c.is_whitespace() || ('\x1c'..='\x1f').contains(&c))
        .filter(|p| !p.is_empty())
}

/// The place of the first character that ends a line, or the end of `s`.
fn line_end(s: &str) -> usize {
    let b = s.as_bytes();
    // The first byte of each such character, and of others, which are told apart below.
    let may = |b: u8| b < 0x20 || b == 0xC2 || b == 0xE2;
    let mut at = 0;
    loop {
        // A block at a time, which the compiler makes one comparison of.
        while (b.get(at..at + 32)).is_some_and(|b| !b.iter().fold(false, |any, &b| any | may(b))) {
            at += 32;
        }
        match b[at..].iter().position(|&b| may(b)) {
            None => return s.len(),
            Some(n) => at += n,
        }
        if matches!(
            b[at..],
            [0x0A..=0x0D | 0x1C..=0x1E, ..] | [0xC2, 0x85, ..] | [0xE2, 0x80, 0xA8 | 0xA9, ..]
        ) {
            return at;
        }
        at += 1;
    }
}

/// Python's `str.splitlines()` boundaries, with no empty last line.
pub fn splitlines(s: &str) -> impl Iterator<Item = &str> {
    let mut rest = s;
    core::iter::from_fn(move || {
        if rest.is_empty() {
            return None;
        }
        let end = line_end(rest);
        let line = &rest[..end];
        let skip = match rest[end..].chars().next() {
            None => 0,
            Some('\r') if rest[end + 1..].starts_with('\n') => 2,
            Some(c) => c.len_utf8(),
        };
        rest = &rest[end + skip..];
        Some(line)
    })
}

/// An optional sign then ASCII digits, within `int` (i64).
pub fn parse_int(s: &str) -> Option<i128> {
    let digits = s.strip_prefix(['+', '-']).unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse::<i64>().ok().map(i128::from)
}

pub fn parse_float(s: &str) -> Option<f64> {
    let body = s.strip_prefix(['+', '-']).unwrap_or(s);
    let named = ["inf", "infinity", "nan"].contains(&body.to_ascii_lowercase().as_str());
    if !named
        && !body
            .bytes()
            .all(|b| b.is_ascii_digit() || b"._eE+-".contains(&b))
    {
        return None;
    }
    s.parse().ok().map(crate::nan::canon_signed)
}

/// `s.parse_hex_float()` (RFC 0172 D10): `[+|-](0x|0X)H[.H][(p|P)[+|-]D]` with at least one hex
/// digit, or the specials `parse_float` reads; no space and no `_`. The value is rounded once,
/// ties to even (IEEE 754 clause 5.12.3), to an infinity past binary64 and to a zero or a
/// subnormal below it; `-nan` is the negative canonical NaN.
pub fn parse_hex_float(s: &str) -> Option<f64> {
    let (neg, body) = match s.as_bytes().first() {
        Some(b'-') => (true, &s[1..]),
        Some(b'+') => (false, &s[1..]),
        _ => (false, s),
    };
    if ["inf", "infinity", "nan"].contains(&body.to_ascii_lowercase().as_str()) {
        return parse_float(s);
    }
    let rest = body
        .strip_prefix("0x")
        .or_else(|| body.strip_prefix("0X"))?
        .as_bytes();
    let hex_len = |b: &[u8]| b.iter().take_while(|c| c.is_ascii_hexdigit()).count();
    let int_len = hex_len(rest);
    let (int, mut rest) = rest.split_at(int_len);
    let mut frac: &[u8] = &[];
    if let Some(r) = rest.strip_prefix(b".") {
        let n = hex_len(r);
        (frac, rest) = r.split_at(n);
    }
    if int.is_empty() && frac.is_empty() {
        return None;
    }
    // The binary exponent, saturated far past where any value overflows or underflows.
    let mut exp: i64 = 0;
    if let Some(r) = rest.strip_prefix(b"p").or_else(|| rest.strip_prefix(b"P")) {
        let (eneg, r) = match r.first() {
            Some(b'-') => (true, &r[1..]),
            Some(b'+') => (false, &r[1..]),
            _ => (false, r),
        };
        let n = r.iter().take_while(|c| c.is_ascii_digit()).count();
        if n == 0 {
            return None;
        }
        for &d in &r[..n] {
            exp = (exp * 10 + i64::from(d - b'0')).min(1 << 40);
        }
        if eneg {
            exp = -exp;
        }
        rest = &r[n..];
    }
    if !rest.is_empty() {
        return None;
    }
    // The significand's digits after its leading zeros: the first 30 (120 bits) go in `m`, and
    // any nonzero digit after them is a sticky amount below `m`'s last bit.
    let mut m: u128 = 0;
    let mut kept = 0;
    let mut dropped: i64 = 0;
    let mut sticky = false;
    for &d in int.iter().chain(frac).skip_while(|&&d| d == b'0') {
        let v = u128::from((d as char).to_digit(16).expect("a hex digit"));
        if kept < 30 {
            m = m << 4 | v;
            kept += 1;
        } else {
            dropped += 1;
            sticky |= v != 0;
        }
    }
    let e = exp - 4 * frac.len() as i64 + 4 * dropped;
    let v = round_binary64(m, sticky, e);
    Some(if neg { -v } else { v })
}

/// `(m + s) * 2^e` rounded once to binary64, ties to even, where `s` is an amount strictly
/// between 0 and 1 when `sticky` is set and 0 otherwise; `m` has at most 120 bits.
fn round_binary64(m: u128, sticky: bool, e: i64) -> f64 {
    if m == 0 {
        // No significant digit at all: a sticky digit always follows a kept one.
        return 0.0;
    }
    let top = e + 127 - i64::from(m.leading_zeros());
    if top > 1023 {
        return f64::INFINITY;
    }
    // The exponent of the result's last significand bit: 52 below the top, or the subnormal floor.
    let q = (top - 52).max(-1074);
    let shift = q - e;
    let keep = if shift <= 0 {
        // At most 53 significant bits, so exact.
        m << (-shift)
    } else if shift > 120 {
        // `m + s` < 2^120 <= half of 2^shift: rounds to zero.
        0
    } else {
        let keep = m >> shift;
        let rem = m & ((1u128 << shift) - 1);
        let half = 1u128 << (shift - 1);
        let up = rem > half || (rem == half && (sticky || keep & 1 == 1));
        keep + u128::from(up)
    };
    // keep <= 2^53 and -1074 <= q <= 971: keep * 2^q is exact, or infinite when rounding carried
    // past the largest finite value.
    let scale = if q >= -1022 {
        f64::from_bits(((q + 1023) as u64) << 52)
    } else {
        f64::from_bits(1u64 << (q + 1074))
    };
    keep as f64 * scale
}

#[cfg(test)]
mod selftest {
    use super::*;

    #[test]
    fn kernels() {
        assert_eq!(
            splitlines("a\r\nb\x0bc\n").collect::<Vec<_>>(),
            ["a", "b", "c"]
        );
        assert_eq!(partition("k=v=w", "="), ("k", "=", "v=w"));
        assert_eq!(partition("kv", "="), ("kv", "", ""));
        assert_eq!(parse_int("-12"), Some(-12));
        assert_eq!(parse_int("1_0"), None);
        assert_eq!(parse_int("9223372036854775808"), None);
        assert_eq!(parse_float("1e3"), Some(1000.0));
        assert_eq!(parse_float("0x1"), None);
    }

    #[test]
    fn a_line_ends_at_the_characters_that_end_one_alone() {
        let long = "x".repeat(40);
        for end in [
            "\n", "\r", "\x0b", "\x0c", "\x1c", "\x1d", "\x1e", "\u{85}", "\u{2028}", "\u{2029}",
        ] {
            let s = format!("{long}{end}b");
            assert_eq!(splitlines(&s).collect::<Vec<_>>(), [&long, "b"], "{end:?}");
        }
        for other in ["\t", "\x1f", "\u{86}", "é", "\u{2027}", "\u{2030}", "€"] {
            let s = format!("{other}{long}{other}b");
            assert_eq!(splitlines(&s).collect::<Vec<_>>(), [&s], "{other:?}");
        }
    }

    /// `float.hex` and `float.fromhex` agree with CPython 3 on the vectors in `hex_cases.txt`,
    /// made by CPython from bit patterns, round trips and random strings with rounding (RFC 0172
    /// D10); CPython's `OverflowError` cases are left out and checked below.
    #[test]
    fn hex_floats_match_cpython() {
        let mut n = 0;
        for line in include_str!("hex_cases.txt").lines() {
            let mut w = line.split(' ');
            match (w.next(), w.next(), w.next()) {
                (Some("hex"), Some(bits), Some(want)) => {
                    let x = f64::from_bits(u64::from_str_radix(bits, 16).unwrap());
                    assert_eq!(crate::fmt::float_hex(x), want, "{bits}");
                }
                (Some("parse"), Some(src), Some(bits)) => {
                    let got = parse_hex_float(src).map(f64::to_bits);
                    assert_eq!(got, Some(u64::from_str_radix(bits, 16).unwrap()), "{src}");
                }
                _ => panic!("bad line {line}"),
            }
            n += 1;
        }
        assert!(n > 2000);
        for (src, want) in [
            ("0x1p1024", f64::INFINITY),
            ("-0x1p1024", f64::NEG_INFINITY),
            ("0x1.fffffffffffff8p1023", f64::INFINITY),
            (
                "0x1.fffffffffffff7ffffffffffffffffffffffffffp1023",
                f64::MAX,
            ),
            ("0x1p99999999999999999999", f64::INFINITY),
            ("0x1p-99999999999999999999", 0.0),
            ("-0x1p-1076", -0.0),
            ("inf", f64::INFINITY),
            ("-Infinity", f64::NEG_INFINITY),
        ] {
            assert_eq!(
                parse_hex_float(src).map(f64::to_bits),
                Some(want.to_bits()),
                "{src}"
            );
        }
        assert_eq!(
            parse_hex_float("nan").map(f64::to_bits),
            Some(0x7FF8_0000_0000_0000)
        );
        assert_eq!(
            parse_hex_float("-nan").map(f64::to_bits),
            Some(0xFFF8_0000_0000_0000)
        );
        for bad in [
            "",
            "0x",
            "0x.",
            "0xp1",
            "1.8p1",
            "0x1p",
            "0x1p+",
            " 0x1",
            "0x1 ",
            "0x1_0",
            "0x1.8q1",
            "0x1g",
            "--0x1",
            "0x-1",
            "0x1.8p1.5",
            "0b1",
            "x1",
        ] {
            assert_eq!(parse_hex_float(bad), None, "{bad:?}");
        }
    }
}
