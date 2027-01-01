//! The JSON kernel behind `std.json` (17.4, R569 to R575): a strict RFC 8259 parser and a
//! deterministic writer over [`Json`], which is the std `Value` without the interpreter.

#[allow(unused_imports)]
use crate::os::prelude::*;
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    /// Always finite (R570).
    Float(f64),
    Str(String),
    Array(Vec<Json>),
    /// In document order, keys unique.
    Object(Vec<(String, Json)>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Reason {
    Syntax(String),
    Depth,
    Duplicate(String),
    Range,
    /// Typed decoding (R877): `path` is `$` then `.name` and `[i]` steps.
    Mismatch {
        path: String,
        expected: String,
        found: String,
    },
    Missing {
        path: String,
        field: String,
    },
    Unknown {
        path: String,
        field: String,
    },
    Invalid {
        path: String,
        msg: String,
    },
}

/// Where each value of a parsed document starts (a byte offset), shaped like the value.
#[derive(Clone, Debug, Default)]
pub struct Pos {
    pub at: usize,
    pub kids: Vec<Pos>,
}

/// `line` and `col` start at 1 and `col` counts chars (R573).
#[derive(Clone, Debug, PartialEq)]
pub struct JsonError {
    pub line: usize,
    pub col: usize,
    pub reason: Reason,
}

struct P<'a> {
    s: &'a str,
    at: usize,
    max_depth: usize,
    last: Pos,
}

type R<T> = Result<T, (usize, Reason)>;

fn syntax<T>(at: usize, msg: &str) -> R<T> {
    Err((at, Reason::Syntax(msg.to_owned())))
}

impl P<'_> {
    fn peek(&self) -> Option<char> {
        self.s[self.at..].chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.at += c.len_utf8();
        Some(c)
    }

    fn ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
            self.at += 1;
        }
    }

    fn expect(&mut self, lit: &str) -> R<()> {
        if self.s[self.at..].starts_with(lit) {
            self.at += lit.len();
            Ok(())
        } else {
            syntax(self.at, &format!("expected `{lit}`"))
        }
    }

    fn value(&mut self, depth: usize) -> R<Json> {
        self.ws();
        let at = self.at;
        let v = self.value_at(depth)?;
        if !matches!(v, Json::Array(_) | Json::Object(_)) {
            self.last = Pos { at, kids: vec![] };
        }
        Ok(v)
    }

    fn value_at(&mut self, depth: usize) -> R<Json> {
        match self.peek() {
            None => syntax(self.at, "unexpected end of input"),
            Some('n') => self.expect("null").map(|()| Json::Null),
            Some('t') => self.expect("true").map(|()| Json::Bool(true)),
            Some('f') => self.expect("false").map(|()| Json::Bool(false)),
            Some('"') => self.string().map(Json::Str),
            Some('[') => self.array(depth + 1),
            Some('{') => self.object(depth + 1),
            Some('-' | '0'..='9') => self.number(),
            Some(_) => syntax(self.at, "unexpected character"),
        }
    }

    fn array(&mut self, depth: usize) -> R<Json> {
        if depth > self.max_depth {
            return Err((self.at, Reason::Depth));
        }
        let start = self.at;
        self.at += 1;
        let mut xs = Vec::new();
        let mut kids = Vec::new();
        self.ws();
        if self.peek() == Some(']') {
            self.at += 1;
            self.last = Pos { at: start, kids };
            return Ok(Json::Array(xs));
        }
        loop {
            xs.push(self.value(depth)?);
            kids.push(core::mem::take(&mut self.last));
            self.ws();
            match self.peek() {
                Some(',') => self.at += 1,
                Some(']') => {
                    self.at += 1;
                    self.last = Pos { at: start, kids };
                    return Ok(Json::Array(xs));
                }
                _ => return syntax(self.at, "expected `,` or `]`"),
            }
        }
    }

    fn object(&mut self, depth: usize) -> R<Json> {
        if depth > self.max_depth {
            return Err((self.at, Reason::Depth));
        }
        let start = self.at;
        self.at += 1;
        let mut fs = Vec::new();
        let mut seen = crate::os::HashSet::new();
        let mut kids = Vec::new();
        self.ws();
        if self.peek() == Some('}') {
            self.at += 1;
            self.last = Pos { at: start, kids };
            return Ok(Json::Object(fs));
        }
        loop {
            self.ws();
            let key_at = self.at;
            if self.peek() != Some('"') {
                return syntax(self.at, "expected a string key");
            }
            let k = self.string()?;
            if !seen.insert(k.clone()) {
                return Err((key_at, Reason::Duplicate(k)));
            }
            self.ws();
            if self.peek() != Some(':') {
                return syntax(self.at, "expected `:`");
            }
            self.at += 1;
            fs.push((k, self.value(depth)?));
            kids.push(core::mem::take(&mut self.last));
            self.ws();
            match self.peek() {
                Some(',') => self.at += 1,
                Some('}') => {
                    self.at += 1;
                    self.last = Pos { at: start, kids };
                    return Ok(Json::Object(fs));
                }
                _ => return syntax(self.at, "expected `,` or `}`"),
            }
        }
    }

    fn hex4(&mut self) -> R<u32> {
        let mut n = 0;
        for _ in 0..4 {
            let Some(d) = self.peek().and_then(|c| c.to_digit(16)) else {
                return syntax(self.at, "expected four hex digits");
            };
            n = n * 16 + d;
            self.at += 1;
        }
        Ok(n)
    }

    fn string(&mut self) -> R<String> {
        self.at += 1;
        let mut out = String::new();
        loop {
            let at = self.at;
            match self.bump() {
                None => return syntax(at, "unterminated string"),
                Some('"') => return Ok(out),
                Some('\\') => {
                    let e = self.at;
                    match self.bump() {
                        Some('"') => out.push('"'),
                        Some('\\') => out.push('\\'),
                        Some('/') => out.push('/'),
                        Some('b') => out.push('\u{8}'),
                        Some('f') => out.push('\u{c}'),
                        Some('n') => out.push('\n'),
                        Some('r') => out.push('\r'),
                        Some('t') => out.push('\t'),
                        Some('u') => {
                            let hi = self.hex4()?;
                            let cp = match hi {
                                0xD800..=0xDBFF => {
                                    if !self.s[self.at..].starts_with("\\u") {
                                        return syntax(e, "unpaired surrogate escape");
                                    }
                                    self.at += 2;
                                    let lo = self.hex4()?;
                                    if !(0xDC00..=0xDFFF).contains(&lo) {
                                        return syntax(e, "unpaired surrogate escape");
                                    }
                                    0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                                }
                                0xDC00..=0xDFFF => return syntax(e, "unpaired surrogate escape"),
                                _ => hi,
                            };
                            out.push(char::from_u32(cp).expect("a scalar value"));
                        }
                        _ => return syntax(e, "invalid escape"),
                    }
                }
                Some(c) if c < '\u{20}' => return syntax(at, "control character in string"),
                Some(c) => out.push(c),
            }
        }
    }

    fn digits(&mut self) -> usize {
        let from = self.at;
        while self.peek().is_some_and(|c| c.is_ascii_digit()) {
            self.at += 1;
        }
        self.at - from
    }

    fn number(&mut self) -> R<Json> {
        let from = self.at;
        if self.peek() == Some('-') {
            self.at += 1;
        }
        match self.peek() {
            Some('0') => {
                self.at += 1;
                if self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    return syntax(self.at, "leading zero");
                }
            }
            Some('1'..='9') => {
                self.digits();
            }
            _ => return syntax(self.at, "expected a digit"),
        }
        let mut integral = true;
        if self.peek() == Some('.') {
            integral = false;
            self.at += 1;
            if self.digits() == 0 {
                return syntax(self.at, "expected a digit after `.`");
            }
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            integral = false;
            self.at += 1;
            if matches!(self.peek(), Some('+' | '-')) {
                self.at += 1;
            }
            if self.digits() == 0 {
                return syntax(self.at, "expected an exponent");
            }
        }
        let text = &self.s[from..self.at];
        if integral {
            return text
                .parse::<i64>()
                .map(Json::Int)
                .map_err(|_| (from, Reason::Range));
        }
        match text.parse::<f64>() {
            Ok(x) if x.is_finite() => Ok(Json::Float(x)),
            _ => Err((from, Reason::Range)),
        }
    }
}

fn locate(s: &str, at: usize, reason: Reason) -> JsonError {
    let before = &s[..at];
    JsonError {
        line: before.matches('\n').count() + 1,
        col: before.rsplit('\n').next().map_or(0, |l| l.chars().count()) + 1,
        reason,
    }
}

fn run<T>(s: &str, max_depth: usize, f: impl FnOnce(&mut P) -> R<T>) -> Result<T, JsonError> {
    let mut p = P {
        s,
        at: 0,
        max_depth,
        last: Pos::default(),
    };
    let v = f(&mut p).and_then(|v| {
        p.ws();
        if p.at < s.len() {
            syntax(p.at, "trailing content")
        } else {
            Ok(v)
        }
    });
    v.map_err(|(at, r)| locate(s, at, r))
}

/// `line` and `col` of byte offset `at` in `s`.
pub fn line_col(s: &str, at: usize) -> (usize, usize) {
    let e = locate(s, at, Reason::Range);
    (e.line, e.col)
}

/// [`parse`] with the start of every value, for typed decoding (R877).
pub fn parse_pos(s: &str, max_depth: usize) -> Result<(Json, Pos), JsonError> {
    let mut pos = Pos::default();
    let v = run(s, max_depth, |p| {
        let v = p.value(0)?;
        pos = core::mem::take(&mut p.last);
        Ok(v)
    })?;
    Ok((v, pos))
}

/// Where the value at `path`, `$` with the `.name` and `[i]` steps of R877, starts in `s`: at the
/// start of the document when it has none.
pub fn position(s: &str, path: &str) -> (usize, usize) {
    line_col(s, offset(s, path))
}

/// [`position`] as a byte offset.
pub fn offset(s: &str, path: &str) -> usize {
    fn at(j: &Json, p: &Pos, path: &str) -> Option<usize> {
        if path.is_empty() {
            return Some(p.at);
        }
        let step = |(i, name): (usize, String), j: &Json| {
            at(j, p.kids.get(i)?, path.strip_prefix(name.as_str())?)
        };
        match j {
            Json::Array(xs) => {
                (xs.iter().enumerate()).find_map(|(i, x)| step((i, format!("[{i}]")), x))
            }
            Json::Object(fs) => {
                (fs.iter().enumerate()).find_map(|(i, (k, x))| step((i, format!(".{k}")), x))
            }
            _ => None,
        }
    }
    let found = parse_pos(s, 128).ok().and_then(|(j, p)| {
        let root = p.at;
        path.strip_prefix('$')
            .and_then(|path| at(&j, &p, path))
            .or(Some(root))
    });
    found.unwrap_or(0)
}

/// `parse_value(s, max_depth)` (R571).
pub fn parse(s: &str, max_depth: usize) -> Result<Json, JsonError> {
    run(s, max_depth, |p| p.value(0))
}

/// `parse_float(s)`: a document that is exactly one number (R575). An integer widens exactly or
/// fails with `Range`.
pub fn parse_float(s: &str, max_depth: usize) -> Result<f64, JsonError> {
    let n = run(s, max_depth, |p| {
        p.ws();
        match p.peek() {
            Some('-' | '0'..='9') => p.number(),
            None => syntax(p.at, "unexpected end of input"),
            Some(_) => syntax(p.at, "expected a number"),
        }
    })?;
    match n {
        Json::Float(x) => Ok(x),
        Json::Int(i) if (i as f64) as i128 == i128::from(i) && i.unsigned_abs() <= 1 << 53 => {
            Ok(i as f64)
        }
        _ => Err(JsonError {
            line: 1,
            col: 1,
            reason: Reason::Range,
        }),
    }
}

/// Failures of the JSON writer.
#[derive(Debug, PartialEq)]
pub enum DumpError {
    /// The caller panics with `value` (R570).
    NonFinite,
    /// The output exceeds the heap allowance or cannot be allocated.
    Limit,
}

struct Writer {
    out: String,
    max: usize,
}

impl Writer {
    fn reserve(&mut self, count: usize, width: usize) -> Result<usize, DumpError> {
        let len = self.out.len();
        let remaining = self.max.saturating_sub(len);
        let bytes = crate::heap::checked_size(count, width, remaining).ok_or(DumpError::Limit)?;
        let needed = len.checked_add(bytes).ok_or(DumpError::Limit)?;
        if needed > self.out.capacity() {
            let capacity = needed.max(self.out.capacity().saturating_mul(2).min(self.max));
            crate::bound::may_fail(|| self.out.try_reserve_exact(capacity - len))
                .map_err(|_| DumpError::Limit)?;
        }
        Ok(bytes)
    }

    fn push(&mut self, s: &str) -> Result<(), DumpError> {
        self.reserve(s.len(), 1)?;
        self.out.push_str(s);
        Ok(())
    }

    fn escape(&mut self, s: &str) -> Result<(), DumpError> {
        self.push(&quoted(s))
    }

    fn newline(&mut self, indent: Option<usize>, level: usize) -> Result<(), DumpError> {
        if let Some(n) = indent {
            self.push("\n")?;
            let spaces = self.reserve(n, level)?;
            self.out.extend(core::iter::repeat_n(' ', spaces));
        }
        Ok(())
    }

    fn value(&mut self, v: &Json, indent: Option<usize>, level: usize) -> Result<(), DumpError> {
        match v {
            Json::Null => self.push("null"),
            Json::Bool(b) => self.push(if *b { "true" } else { "false" }),
            Json::Int(i) => self.push(&i.to_string()),
            Json::Float(x) if !x.is_finite() => Err(DumpError::NonFinite),
            Json::Float(x) => {
                let mut s = String::new();
                write_float(*x, &mut s);
                self.push(&s)
            }
            Json::Str(s) => self.escape(s),
            Json::Array(xs) if xs.is_empty() => self.push("[]"),
            Json::Array(xs) => {
                self.push("[")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        self.push(",")?;
                    }
                    self.newline(indent, level + 1)?;
                    self.value(x, indent, level + 1)?;
                }
                self.newline(indent, level)?;
                self.push("]")
            }
            Json::Object(fs) if fs.is_empty() => self.push("{}"),
            Json::Object(fs) => {
                self.push("{")?;
                for (i, (k, x)) in fs.iter().enumerate() {
                    if i > 0 {
                        self.push(",")?;
                    }
                    self.newline(indent, level + 1)?;
                    self.escape(k)?;
                    self.push(if indent.is_some() { ": " } else { ":" })?;
                    self.value(x, indent, level + 1)?;
                }
                self.newline(indent, level)?;
                self.push("}")
            }
        }
    }
}

/// `s` as a json string.
pub(crate) fn quoted(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    write_str(s, &mut out);
    out
}

/// Writes `s` as a json string.
pub(crate) fn write_str(s: &str, out: &mut String) {
    out.push('"');
    let mut from = 0;
    for (at, c) in s.bytes().enumerate() {
        if c >= 0x20 && c != b'"' && c != b'\\' {
            continue;
        }
        out.push_str(&s[from..at]);
        from = at + 1;
        match c {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            0x8 => out.push_str("\\b"),
            0xc => out.push_str("\\f"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            c => out.push_str(&format!("\\u{c:04x}")),
        }
    }
    out.push_str(&s[from..]);
    out.push('"');
}

/// Writes the finite `x`: the shortest text that reads back as it, which always has a `.` or an exponent.
pub(crate) fn write_float(x: f64, out: &mut String) {
    out.push_str(&format!("{x:?}"));
}

pub(crate) fn write_int(x: i64, out: &mut String) {
    let mut digits = [0; 20];
    let mut at = digits.len();
    let mut n = x.unsigned_abs();
    loop {
        at -= 1;
        digits[at] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    if x < 0 {
        out.push('-');
    }
    out.push_str(core::str::from_utf8(&digits[at..]).expect("digits"));
}

/// The json string that starts at byte `at` of `s`, and where it ends.
pub(crate) fn string_at(s: &str, at: usize) -> Option<(String, usize)> {
    let (max_depth, last) = (0, Pos::default());
    let mut p = P {
        s,
        at,
        max_depth,
        last,
    };
    let text = p.string().ok()?;
    Some((text, p.at))
}

/// `dump_value(v, indent)` (R572): compact when `indent` is `None`, else one member per line.
pub fn dump(v: &Json, indent: Option<usize>) -> Result<String, DumpError> {
    dump_bounded(v, indent, usize::MAX)
}

/// Dump JSON, checking indentation against the caller's remaining allocation budget.
pub fn dump_bounded(v: &Json, indent: Option<usize>, max: usize) -> Result<String, DumpError> {
    let mut writer = Writer {
        out: String::new(),
        max: max.min(isize::MAX as usize),
    };
    writer.value(v, indent, 0)?;
    Ok(writer.out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use Json::*;

    fn ok(s: &str) -> Json {
        parse(s, 128).unwrap_or_else(|e| panic!("{s:?}: {e:?}"))
    }

    fn err(s: &str) -> JsonError {
        parse(s, 128).expect_err(s)
    }

    fn syntax_at(s: &str, line: usize, col: usize) {
        let e = err(s);
        assert!(
            matches!(e.reason, Reason::Syntax(_)) && (e.line, e.col) == (line, col),
            "{s:?}: {e:?}"
        );
    }

    #[test]
    fn valid_documents() {
        for (s, v) in [
            ("null", Null),
            ("true", Bool(true)),
            ("false", Bool(false)),
            ("0", Int(0)),
            ("-0", Int(0)),
            ("42", Int(42)),
            ("-17", Int(-17)),
            ("1.5", Float(1.5)),
            ("-1.5e2", Float(-150.0)),
            ("1E2", Float(100.0)),
            ("1e+2", Float(100.0)),
            ("1.0", Float(1.0)),
            ("0.1", Float(0.1)),
            ("-0.0", Float(-0.0)),
            ("\"\"", Str(String::new())),
            ("\"abc\"", Str("abc".into())),
            ("[]", Array(vec![])),
            ("{}", Object(vec![])),
            ("[1,2]", Array(vec![Int(1), Int(2)])),
            (" \t\r\n[ 1 , 2 ]\n", Array(vec![Int(1), Int(2)])),
            (
                "{\"a\":1,\"b\":[true,null]}",
                Object(vec![
                    ("a".into(), Int(1)),
                    ("b".into(), Array(vec![Bool(true), Null])),
                ]),
            ),
            ("[[[]]]", Array(vec![Array(vec![Array(vec![])])])),
        ] {
            assert_eq!(ok(s), v, "{s:?}");
        }
    }

    #[test]
    fn key_order_is_document_order() {
        assert_eq!(
            ok("{\"b\":1,\"a\":2,\"c\":3}"),
            Object(vec![
                ("b".into(), Int(1)),
                ("a".into(), Int(2)),
                ("c".into(), Int(3))
            ])
        );
    }

    #[test]
    fn string_escapes() {
        for (s, want) in [
            (r#""\"\\\/\b\f\n\r\t""#, "\"\\/\u{8}\u{c}\n\r\t"),
            (r#""\u0041""#, "A"),
            (r#""\u00e9""#, "é"),
            (r#""\u20AC""#, "€"),
            (r#""\ud83d\ude00""#, "😀"),
            (r#""\u0000""#, "\0"),
            ("\"héllo 語 😀\"", "héllo 語 😀"),
            ("\"\u{7f}\"", "\u{7f}"),
        ] {
            assert_eq!(ok(s), Str(want.into()), "{s:?}");
        }
    }

    #[test]
    fn number_edge_cases() {
        assert_eq!(ok("9223372036854775807"), Int(i64::MAX));
        assert_eq!(ok("-9223372036854775808"), Int(i64::MIN));
        assert_eq!(err("9223372036854775808").reason, Reason::Range);
        assert_eq!(err("-9223372036854775809").reason, Reason::Range);
        assert_eq!(err("123456789012345678901234567890").reason, Reason::Range);
        assert_eq!(ok("1e2"), Float(100.0));
        assert_eq!(ok("5e-324"), Float(5e-324));
        assert_eq!(ok("1.7976931348623157e308"), Float(f64::MAX));
        assert_eq!(ok("0.30000000000000004"), Float(0.1 + 0.2));
        assert_eq!(ok("9007199254740993.0"), Float(9007199254740992.0));
        assert_eq!(ok("100000000000000000000.0"), Float(1e20));
        assert_eq!(err("1e999").reason, Reason::Range);
        assert_eq!(err("-1e999").reason, Reason::Range);
        assert_eq!(ok("1e-999"), Float(0.0));
    }

    #[test]
    fn invalid_numbers() {
        for s in [
            "01",
            "-01",
            "00",
            "+1",
            ".5",
            "5.",
            "1.e2",
            "1e",
            "1e+",
            "-",
            "--1",
            "0x10",
            "1_000",
            "NaN",
            "Infinity",
            "-Infinity",
            "1 2",
            "0.0.0",
        ] {
            assert!(
                matches!(err(s).reason, Reason::Syntax(_)),
                "{s:?}: {:?}",
                err(s)
            );
        }
    }

    #[test]
    fn invalid_documents() {
        for s in [
            "",
            "   ",
            "[",
            "]",
            "[1,]",
            "[,1]",
            "[1 2]",
            "{",
            "{\"a\"}",
            "{\"a\":}",
            "{\"a\":1,}",
            "{a:1}",
            "{'a':1}",
            "'a'",
            "\"abc",
            "tru",
            "nul",
            "True",
            "[1]]",
            "{} {}",
            "1 // c",
            "/* c */ 1",
            "[1, /* c */ 2]",
            "{\"a\":1}x",
            "\u{feff}1",
            "\u{a0}1",
            "\u{b}1",
            "\u{c}1",
            "\"a\nb\"",
            "\"a\tb\"",
            "\"\u{1f}\"",
        ] {
            assert!(matches!(err(s).reason, Reason::Syntax(_)), "{s:?}");
        }
    }

    #[test]
    fn invalid_escapes() {
        for s in [
            r#""\x""#,
            r#""\'""#,
            r#""\u12""#,
            r#""\u12G4""#,
            r#""\ud83d""#,
            r#""\ud83dx""#,
            r#""\ud83d\u0041""#,
            r#""\ude00""#,
            r#""\ude00\ud83d""#,
            "\"\\",
        ] {
            assert!(matches!(err(s).reason, Reason::Syntax(_)), "{s:?}");
        }
    }

    #[test]
    fn a_wide_object_keeps_order_and_detects_an_escaped_duplicate() {
        let fields = (0..4096)
            .map(|i| format!(r#""k{i}":{i}"#))
            .collect::<Vec<_>>()
            .join(",");
        let Json::Object(entries) = ok(&format!("{{{fields}}}")) else {
            panic!("object")
        };
        assert_eq!(entries.last(), Some(&("k4095".into(), Json::Int(4095))));
        assert_eq!(
            err(&format!(r#"{{{fields},"k0":0}}"#)).reason,
            Reason::Duplicate("k0".into())
        );
    }

    #[test]
    fn duplicate_keys() {
        let e = err("{\"a\":1,\"b\":2,\"a\":3}");
        assert_eq!(e.reason, Reason::Duplicate("a".into()));
        assert_eq!((e.line, e.col), (1, 14));
        assert_eq!(
            err("{\"a\":{\"x\":1,\"x\":2}}").reason,
            Reason::Duplicate("x".into())
        );
        // the same key at different levels is fine
        assert!(parse("{\"a\":{\"a\":1}}", 128).is_ok());
        // keys that differ after unescaping are the same key
        assert_eq!(
            err(r#"{"a":1,"\u0061":2}"#).reason,
            Reason::Duplicate("a".into())
        );
    }

    #[test]
    fn depth_limit() {
        let nest = |n: usize| format!("{}{}", "[".repeat(n), "]".repeat(n));
        assert!(parse(&nest(128), 128).is_ok());
        assert_eq!(parse(&nest(129), 128).unwrap_err().reason, Reason::Depth);
        assert!(parse(&nest(3), 3).is_ok());
        assert_eq!(parse(&nest(4), 3).unwrap_err().reason, Reason::Depth);
        assert_eq!(parse("1", 0).unwrap(), Int(1));
        assert_eq!(parse("[]", 0).unwrap_err().reason, Reason::Depth);
        assert_eq!(
            parse(&"{\"a\":".repeat(5), 4).unwrap_err().reason,
            Reason::Depth
        );
        // a deep document is refused without exhausting the stack
        assert_eq!(
            parse(&nest(100_000), 128).unwrap_err().reason,
            Reason::Depth
        );
    }

    #[test]
    fn error_positions() {
        syntax_at("", 1, 1);
        syntax_at("[1,]", 1, 4);
        syntax_at("[1\n,\n]", 3, 1);
        syntax_at("{\n  \"a\": x\n}", 2, 8);
        syntax_at("1 2", 1, 3);
        syntax_at("\"é\" x", 1, 5);
        syntax_at("\"😀\n\"", 1, 3);
        syntax_at("\n\n  ?", 3, 3);
        syntax_at("01", 1, 2);
    }

    #[test]
    fn writer_compact() {
        assert_eq!(
            dump(&ok("{ \"a\" : [ 1 , 2.5 , null ] }"), None).unwrap(),
            "{\"a\":[1,2.5,null]}"
        );
        assert_eq!(dump(&Array(vec![]), None).unwrap(), "[]");
        assert_eq!(dump(&Object(vec![]), None).unwrap(), "{}");
        assert_eq!(dump(&Null, None).unwrap(), "null");
    }

    #[test]
    fn indentation_is_checked_against_the_remaining_output_budget() {
        let v = Array(vec![Array(vec![Null])]);
        let expected = dump(&v, Some(4)).unwrap();
        assert_eq!(
            dump_bounded(&v, Some(4), expected.len()),
            Ok(expected.clone())
        );
        assert_eq!(
            dump_bounded(&v, Some(4), expected.len() - 1),
            Err(DumpError::Limit)
        );
        assert_eq!(dump_bounded(&v, Some(16), 8), Err(DumpError::Limit));
        assert_eq!(
            dump_bounded(&v, Some(usize::MAX), usize::MAX),
            Err(DumpError::Limit)
        );
    }

    #[test]
    fn writer_indented() {
        let v = ok("{\"a\":[1,{\"b\":true}],\"c\":{},\"d\":[]}");
        assert_eq!(
            dump(&v, Some(2)).unwrap(),
            "{\n  \"a\": [\n    1,\n    {\n      \"b\": true\n    }\n  ],\n  \"c\": {},\n  \"d\": []\n}"
        );
        assert_eq!(dump(&Array(vec![Int(1)]), Some(0)).unwrap(), "[\n1\n]");
        assert_eq!(dump(&Int(5), Some(4)).unwrap(), "5");
    }

    #[test]
    fn writer_floats() {
        for (x, s) in [
            (1.0, "1.0"),
            (-0.0, "-0.0"),
            (0.5, "0.5"),
            (0.1, "0.1"),
            (1e21, "1e21"),
            (1.5e300, "1.5e300"),
            (1e-7, "1e-7"),
            (123456.789, "123456.789"),
            (f64::MAX, "1.7976931348623157e308"),
            (5e-324, "5e-324"),
        ] {
            assert_eq!(dump(&Float(x), None).unwrap(), s);
            assert_eq!(ok(s), Float(x));
        }
        for x in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert_eq!(dump(&Float(x), None), Err(DumpError::NonFinite));
            assert_eq!(
                dump(&Array(vec![Float(x)]), None),
                Err(DumpError::NonFinite)
            );
        }
    }

    #[test]
    fn writer_strings() {
        assert_eq!(
            dump(
                &Str("a\"b\\c\n\r\t\u{8}\u{c}\u{1}\u{1f}/é語😀\u{7f}".into()),
                None
            )
            .unwrap(),
            "\"a\\\"b\\\\c\\n\\r\\t\\b\\f\\u0001\\u001f/é語😀\u{7f}\""
        );
        assert_eq!(dump(&Int(i64::MIN), None).unwrap(), "-9223372036854775808");
    }

    #[test]
    fn round_trips() {
        for s in [
            "null",
            "[1,2.5,\"x\",null,true,false]",
            "{\"k\":{\"z\":1,\"a\":[]},\"é\":\"\\u0001\"}",
            "[[],[[]],{}]",
            "-9223372036854775808",
        ] {
            assert_eq!(dump(&ok(s), None).unwrap(), s);
        }
        // pretty output parses back to the same value
        let v = ok("{\"a\":[1,2,{\"b\":null}],\"c\":\"d\"}");
        assert_eq!(ok(&dump(&v, Some(3)).unwrap()), v);
    }

    #[test]
    fn parse_float_documents() {
        let pf = |s: &str| parse_float(s, 128);
        assert_eq!(pf("1.5"), Ok(1.5));
        assert_eq!(pf(" 2 "), Ok(2.0));
        assert_eq!(pf("-0"), Ok(0.0));
        assert_eq!(pf("1e3"), Ok(1000.0));
        assert_eq!(pf("9007199254740992"), Ok(9007199254740992.0));
        assert_eq!(pf("9007199254740993").unwrap_err().reason, Reason::Range);
        assert_eq!(
            pf("99999999999999999999").unwrap_err().reason,
            Reason::Range
        );
        assert_eq!(pf("1e999").unwrap_err().reason, Reason::Range);
        for s in ["", "[1]", "\"1\"", "true", "1 2", "1,", "NaN", "+1", ".5"] {
            assert!(
                matches!(pf(s).unwrap_err().reason, Reason::Syntax(_)),
                "{s:?}"
            );
        }
    }
}

#[cfg(test)]
#[test]
fn dump_checks_indentation_before_writing_spaces() {
    let value = Json::Array(vec![Json::Int(1)]);
    assert_eq!(dump_bounded(&value, Some(2), 7).unwrap(), "[\n  1\n]");
    assert_eq!(dump_bounded(&value, Some(2), 3), Err(DumpError::Limit));
}
