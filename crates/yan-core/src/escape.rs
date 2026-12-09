//! The escapes of a non-raw string, f-string, template or char literal in Yan Agent and Yan
//! (13.1, 15.1, RFC 0162). Both lexers, the Yan Agent constrained decoder, the debugger's
//! expressions and the readers of Yan Core text and MIR text (which take Yan's set) decode an
//! escape here and nowhere else.
//!
//! Both surfaces take `\n`, `\r`, `\t`, `\\`, `\"`, `\'`, `\0` (not followed by a digit), `\xHH`
//! (U+0000 to U+00FF) and `\u{H}` (one to six hex digits, a Unicode scalar value). Yan Agent also
//! takes Python's `\uHHHH` and `\UHHHHHHHH` and a backslash before a line end, which continues the
//! line. Every other escape is E100: none means something other than it means in Python.
//!
//! The characters that 13.1's lexical safety rule forbids outside a literal (E105), and that a
//! printer writes as `\u{H}` inside one, are `forbidden` here, for both surfaces.

/// Whose escapes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Surface {
    Agent,
    Yan,
}

/// What one escape stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Escaped {
    Char(char),
    /// A backslash before a line end (Yan Agent): the two stand for nothing.
    Continuation,
}

/// Why an escape is not taken.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BadEscape {
    /// The text ends inside an escape that more text could still complete; only an open text,
    /// such as a literal being decoded, gets this.
    Truncated,
    /// E100. `len` is how much of the text after the backslash the escape covers, `key` the
    /// message, whose arguments are `what` (the escape as written) and `fix`.
    Refused {
        len: usize,
        key: &'static str,
        fix: String,
    },
}

impl BadEscape {
    /// The E100 message for this refusal, where `rest` is the text after the backslash it was
    /// found in. Empty for `Truncated`.
    pub fn message(&self, rest: &str) -> String {
        match self {
            BadEscape::Truncated => String::new(),
            BadEscape::Refused { len, key, fix } => {
                let what = shown(&format!("\\{}", &rest[..*len]));
                yan_diag::message(key, &[("what", &what), ("fix", fix)])
            }
        }
    }
}

/// `s` with control characters written as escapes, for a message.
fn shown(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_control() {
                c.escape_default().to_string()
            } else {
                c.to_string()
            }
        })
        .collect()
}

fn refused(len: usize, key: &'static str, fix: impl Into<String>) -> BadEscape {
    BadEscape::Refused {
        len,
        key,
        fix: fix.into(),
    }
}

/// The escape that writes the scalar `v` in both surfaces: `\xHH` up to U+00FF, else `\u{H}`.
fn written(v: u32) -> String {
    if v <= 0xff {
        format!("\\x{v:02x}")
    } else {
        format!("\\u{{{v:x}}}")
    }
}

/// The escape at the start of `rest`, the text after a backslash, and how many bytes of `rest` it
/// covers. `open` says that more text may follow `rest`, so an escape cut short by its end is
/// `Truncated` rather than refused, as long as some completion of it is a Unicode scalar value.
pub fn escape(rest: &str, surface: Surface, open: bool) -> Result<(Escaped, usize), BadEscape> {
    let mut cs = rest.chars();
    let Some(c) = cs.next() else {
        return if open {
            Err(BadEscape::Truncated)
        } else {
            Err(refused(0, "E100.escape", ""))
        };
    };
    let one = |e: char| Ok((Escaped::Char(e), 1));
    match c {
        'n' => one('\n'),
        'r' => one('\r'),
        't' => one('\t'),
        '\\' | '"' | '\'' => one(c),
        '\n' if surface == Surface::Agent => Ok((Escaped::Continuation, 1)),
        '\n' => Err(refused(1, "E100.escape_newline", "")),
        '0'..='7' => octal(rest, open),
        'x' => fixed_hex(rest, 2, open, "E100.escape_hex"),
        'u' if rest[1..].starts_with('{') => braced(rest, open),
        'u' | 'U' if surface == Surface::Agent => {
            fixed_hex(rest, if c == 'u' { 4 } else { 8 }, open, "E100.unicode_yag")
        }
        'u' | 'U' => {
            let hex = rest[1..]
                .bytes()
                .take(8)
                .take_while(u8::is_ascii_hexdigit)
                .count();
            Err(refused(1 + hex, "E100.unicode_yn", ""))
        }
        'N' => {
            let len = match rest[1..].strip_prefix('{') {
                Some(r) => r
                    .find(['}', '"', '\'', '\n'])
                    .map_or(rest.len(), |e| 2 + e + usize::from(r[e..].starts_with('}'))),
                None => 1,
            };
            Err(refused(len, "E100.escape_name", ""))
        }
        'a' | 'b' | 'f' | 'v' => {
            let v = match c {
                'a' => 7,
                'b' => 8,
                'f' => 12,
                _ => 11,
            };
            Err(refused(1, "E100.escape_control", written(v)))
        }
        c => Err(refused(c.len_utf8(), "E100.escape", "")),
    }
}

/// `\0` alone is NUL. A digit after it, or an escape that starts with another octal digit, reads
/// as an octal escape in Python, which neither surface has: E100 with the `\x` or `\u{}` form of
/// Python's value as the fix.
fn octal(rest: &str, open: bool) -> Result<(Escaped, usize), BadEscape> {
    let b = rest.as_bytes();
    if b[0] == b'0' && !b.get(1).is_some_and(u8::is_ascii_digit) {
        if open && b.len() == 1 {
            return Err(BadEscape::Truncated);
        }
        return Ok((Escaped::Char('\0'), 1));
    }
    let len = b
        .iter()
        .take(3)
        .take_while(|d| (b'0'..=b'7').contains(d))
        .count();
    let v = u32::from_str_radix(&rest[..len], 8).expect("octal digits");
    // `\08` and `\09`: NUL then a digit in Python, refused here for the reader's sake.
    let (len, fix) = if b[0] == b'0' && len == 1 {
        (2, format!("\\x00{}", b[1] as char))
    } else {
        (len, written(v))
    };
    Err(refused(len, "E100.escape_octal", fix))
}

/// `\x` with exactly two hex digits, `\u` with four or `\U` with eight (Yan Agent), each a Unicode
/// scalar value.
fn fixed_hex(
    rest: &str,
    digits: usize,
    open: bool,
    key: &'static str,
) -> Result<(Escaped, usize), BadEscape> {
    let hex = rest[1..]
        .bytes()
        .take(digits)
        .take_while(u8::is_ascii_hexdigit)
        .count();
    if hex < digits {
        return Err(if open && hex == rest.len() - 1 {
            let shift = 4 * (digits - hex);
            let lo = u64::from_str_radix(&rest[1..=hex], 16).unwrap_or(0) << shift;
            let hi = lo | ((1 << shift) - 1);
            if lo > 0x10FFFF || ((0xD800..=0xDFFF).contains(&lo) && hi <= 0xDFFF) {
                refused(1 + hex, "E100.escape_scalar", "")
            } else {
                BadEscape::Truncated
            }
        } else {
            refused(1 + hex, key, "")
        });
    }
    let text = &rest[1..=digits];
    let v = u32::from_str_radix(text, 16).expect("hex digits");
    match char::from_u32(v) {
        Some(c) => Ok((Escaped::Char(c), 1 + digits)),
        None => Err(refused(1 + digits, "E100.escape_scalar", "")),
    }
}

/// `\u{H}`: one to six hex digits and a Unicode scalar value.
fn braced(rest: &str, open: bool) -> Result<(Escaped, usize), BadEscape> {
    let body = &rest[2..];
    let hex = body.bytes().take_while(u8::is_ascii_hexdigit).count();
    if hex > 6 {
        let len = 2 + hex + usize::from(body[hex..].starts_with('}'));
        return Err(refused(len, "E100.unicode_brace", ""));
    }
    match body[hex..].chars().next() {
        None if open => {
            let v = u32::from_str_radix(&body[..hex], 16).unwrap_or(0);
            return Err(
                if char::from_u32(v).is_some() || (hex < 6 && v <= 0x10FFFF >> 4) {
                    BadEscape::Truncated
                } else {
                    refused(2 + hex, "E100.escape_scalar", "")
                },
            );
        }
        Some('}') => {}
        _ => return Err(refused(2 + hex, "E100.unicode_brace", "")),
    }
    let len = 3 + hex;
    if hex == 0 {
        return Err(refused(len, "E100.unicode_brace", ""));
    }
    let v = u32::from_str_radix(&body[..hex], 16).expect("hex digits");
    match char::from_u32(v) {
        Some(c) => Ok((Escaped::Char(c), len)),
        None => Err(refused(len, "E100.escape_scalar", "")),
    }
}

/// The E105 characters of both surfaces (13.1, 15.1): Unicode's `Bidi_Control` characters (U+061C,
/// U+200E, U+200F, U+202A to U+202E, U+2066 to U+2069), the zero-width characters (U+200B to
/// U+200D, U+2060, U+FEFF) and the tag characters (U+E0000 to U+E007F). Each can make the text a
/// reader sees differ from the text the compiler reads ("Trojan Source").
pub fn forbidden(c: char) -> bool {
    matches!(c,
        '\u{061C}' | '\u{200E}' | '\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}'
        | '\u{200B}'..='\u{200D}' | '\u{2060}' | '\u{FEFF}'
        | '\u{E0000}'..='\u{E007F}')
}

/// Whether a raw spelling with a one-character delimiter reads back unchanged with this delimiter.
pub fn fits_raw(value: &str, quote: char, surface: Surface) -> bool {
    if value.chars().any(|c| c.is_control() || forbidden(c)) {
        return false;
    }
    let mut chars = value.chars();
    while let Some(c) = chars.next() {
        if c == quote {
            return false;
        }
        // Agent skips the next character while scanning for the close, even in raw strings.
        if c == '\\' && surface == Surface::Agent && chars.next().is_none() {
            return false;
        }
    }
    true
}

/// The source form of `c` inside a non-raw literal quoted by `quote`, shared by both surfaces'
/// printers: `\n`, `\r`, `\t`, `\\` and the quote escaped; NUL as `\0`, or `\u{0}` when `next`
/// is a digit, so that the two do not read as an octal escape; any other control character and
/// every `forbidden` character as `\u{H}`; everything else as itself.
pub fn printed(c: char, quote: char, next: Option<char>) -> String {
    match c {
        '\n' => "\\n".to_owned(),
        '\r' => "\\r".to_owned(),
        '\t' => "\\t".to_owned(),
        '\\' => "\\\\".to_owned(),
        '\0' if next.is_some_and(|n| n.is_ascii_digit()) => "\\u{0}".to_owned(),
        '\0' => "\\0".to_owned(),
        c if c == quote => format!("\\{c}"),
        c if c.is_control() || forbidden(c) => format!("\\u{{{:x}}}", u32::from(c)),
        c => c.to_string(),
    }
}

/// An open literal's text so far (`body`, after its opening quote) decoded, and whether its end
/// cuts an escape short; `None` when an escape in it is refused (E100), so no more text completes
/// the literal.
pub fn open_text(body: &str, surface: Surface) -> Option<(String, bool)> {
    let mut out = String::with_capacity(body.len());
    let mut k = 0;
    while let Some(i) = body[k..].find('\\') {
        out.push_str(&body[k..k + i]);
        let at = k + i + 1;
        match escape(&body[at..], surface, true) {
            Ok((Escaped::Char(c), len)) => {
                out.push(c);
                k = at + len;
            }
            Ok((Escaped::Continuation, len)) => k = at + len,
            Err(BadEscape::Truncated) => return Some((out, true)),
            Err(BadEscape::Refused { .. }) => return None,
        }
    }
    out.push_str(&body[k..]);
    Some((out, false))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `@` stands for a backslash, so the tests read without doubled escapes.
    fn at(s: &str) -> String {
        s.replace('@', "\\")
    }

    fn decode(s: &str, surface: Surface) -> Result<String, String> {
        let s = at(s);
        let mut out = String::new();
        let mut k = 0;
        while let Some(i) = s[k..].find('\\') {
            out.push_str(&s[k..k + i]);
            let rest = &s[k + i + 1..];
            match escape(rest, surface, false) {
                Ok((Escaped::Char(c), n)) => {
                    out.push(c);
                    k = k + i + 1 + n;
                }
                Ok((Escaped::Continuation, n)) => k = k + i + 1 + n,
                Err(BadEscape::Refused { len, .. }) => {
                    return Err(format!("\\{}", &rest[..len]));
                }
                Err(BadEscape::Truncated) => unreachable!("closed text"),
            }
        }
        out.push_str(&s[k..]);
        Ok(out)
    }

    #[test]
    fn shared_set() {
        for s in [Surface::Agent, Surface::Yan] {
            assert_eq!(
                decode(r#"a@n@r@t@@@"@'@0@x41@xe9@u{1F600}@08"#, s),
                Err("\\08".to_owned())
            );
            assert_eq!(
                decode(r#"a@n@r@t@@@"@'@0@x41@xe9@u{1F600}"#, s).unwrap(),
                "a\n\r\t\\\"'\0A\u{e9}\u{1F600}"
            );
            for bad in [
                "@q",
                "@d",
                "@{",
                "@x4",
                "@xg1",
                "@u{}",
                "@u{1234567}",
                "@u{d800}",
                "@u{110000}",
                "@u{41",
                "@N{BULLET}",
                "@a",
                "@b",
                "@f",
                "@v",
                "@012",
                "@1",
                "@777",
                "@8",
                "@é",
            ] {
                assert!(decode(bad, s).is_err(), "{bad} in {s:?}");
            }
        }
    }

    #[test]
    fn agent_only() {
        let a = Surface::Agent;
        assert_eq!(
            decode("@u00e9@U0001F600x@\ny", a).unwrap(),
            "\u{e9}\u{1F600}xy"
        );
        for bad in ["@u12", "@ud800", "@U00110000", "@U0001F60"] {
            assert!(decode(bad, a).is_err(), "{bad}");
        }
        for bad in ["@u00e9", "@U0001F600", "@\n"] {
            assert!(decode(bad, Surface::Yan).is_err(), "{bad}");
        }
    }

    #[test]
    fn lengths_and_fixes() {
        let fix = |s: &str| match escape(&at(s)[1..], Surface::Agent, false) {
            Err(BadEscape::Refused { len, fix, .. }) => (len, fix),
            other => panic!("{s}: {other:?}"),
        };
        assert_eq!(fix("@033[0m"), (3, "\\x1b".to_owned()));
        assert_eq!(fix("@01"), (2, "\\x01".to_owned()));
        assert_eq!(fix("@08"), (2, "\\x008".to_owned()));
        assert_eq!(fix("@777"), (3, "\\u{1ff}".to_owned()));
        assert_eq!(fix("@b"), (1, "\\x08".to_owned()));
        assert_eq!(fix("@N{BULLET} x").0, 9);
        assert_eq!(fix("@N{BULLET").0, 8);
        assert_eq!(fix("@x4\"").0, 2);
    }

    /// An open escape is `Truncated` only while some completion is a scalar value, so a decoder
    /// that masks by `escape` never offers a prefix no character can finish (#2622).
    #[test]
    fn an_open_escape_is_truncated_only_while_it_can_finish() {
        let open = |s: &str| escape(&at(s)[1..], Surface::Agent, true);
        for s in [
            "@U",
            "@U0010",
            "@U0010FFF",
            "@U0000D7F",
            "@uD",
            "@uD7",
            "@uE",
            "@u{",
            "@u{10FFF",
            "@u{D800",
            "@u{11000",
            "@x",
        ] {
            assert_eq!(open(s), Err(BadEscape::Truncated), "{s}");
        }
        for s in [
            "@Ua",
            "@U0011",
            "@Uab342b3",
            "@U0000D8",
            "@uD8",
            "@uDFF",
            "@u{110000",
            "@u{FFFFFF",
        ] {
            assert!(
                matches!(
                    open(s),
                    Err(BadEscape::Refused {
                        key: "E100.escape_scalar",
                        ..
                    })
                ),
                "{s}: {:?}",
                open(s)
            );
        }
        // The rule, checked against every completion of every one- and two-digit `\U00` prefix.
        for a in 0..16u32 {
            for b in 0..16u32 {
                let p = format!("@U00{a:X}{b:X}");
                let can = (0..0x10000).any(|r| char::from_u32((a << 20) | (b << 16) | r).is_some());
                assert_eq!(open(&p) == Err(BadEscape::Truncated), can, "{p}");
            }
        }
    }

    #[test]
    fn open_texts() {
        for s in ["a@", "@x4", "@u{1F", "@u00", "@U0001", "@0"] {
            assert!(
                open_text(&at(s), Surface::Agent).is_some_and(|t| t.1),
                "{s}"
            );
        }
        assert_eq!(
            open_text(&at("a@x41@0"), Surface::Agent),
            Some(("aA".to_owned(), true))
        );
        assert_eq!(
            open_text(&at("a@x41@0x"), Surface::Agent),
            Some(("aA\0x".to_owned(), false))
        );
        for s in ["@q", "@x4g", "@u{1F600x", "@012", "@a"] {
            assert_eq!(open_text(&at(s), Surface::Agent), None, "{s}");
        }
        assert_eq!(open_text(&at("@u00"), Surface::Yan), None);
    }

    /// The E105 set is Unicode's `Bidi_Control` property, the zero-width characters and the tag
    /// block, and nothing next to them (#2536: Yan Agent lacked U+061C).
    #[test]
    fn forbidden_set() {
        let bidi_control = ['\u{061C}', '\u{200E}', '\u{200F}']
            .into_iter()
            .chain('\u{202A}'..='\u{202E}')
            .chain('\u{2066}'..='\u{2069}');
        let zero_width = ['\u{200B}', '\u{200C}', '\u{200D}', '\u{2060}', '\u{FEFF}'];
        let set: Vec<char> = bidi_control
            .chain(zero_width)
            .chain('\u{E0000}'..='\u{E007F}')
            .collect();
        for &c in &set {
            assert!(forbidden(c), "U+{:04X}", u32::from(c));
        }
        let all = (0..=0x10FFFF).filter_map(char::from_u32);
        assert_eq!(all.filter(|&c| forbidden(c)).count(), set.len());
    }

    #[test]
    fn printing_reads_back() {
        let value = "a\u{0}1\u{1}\0x\u{1b}\u{7f}\u{85}\"\\\n\u{e9}\u{61c}\u{200b}\u{e0041}";
        let text: String = value
            .chars()
            .zip(value.chars().skip(1).map(Some).chain([None]))
            .map(|(c, n)| printed(c, '"', n))
            .collect();
        assert_eq!(
            text,
            "a\\u{0}1\\u{1}\\0x\\u{1b}\\u{7f}\\u{85}\\\"\\\\\\n\u{e9}\\u{61c}\\u{200b}\\u{e0041}"
        );
        for s in [Surface::Agent, Surface::Yan] {
            assert_eq!(decode(&text.replace('\\', "@"), s).unwrap(), value);
        }
    }
}
