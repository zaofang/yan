//! Tokens of the Yan Core text format (spec 3.5).

use yan_diag::Span;

use crate::escape::{BadEscape, Escaped, Surface};

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Name(String),
    Int(String),
    Float(String),
    Str(String),
    Char(char),
    Label(String),
    Punct(&'static str),
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
    pub start: usize,
    pub end: usize,
}

#[derive(Debug)]
pub struct LexError {
    pub code: &'static str,
    pub span: Span,
    pub start: usize,
    pub end: usize,
    pub message: String,
}

pub struct Lexed {
    /// Comment lines before the first token, kept verbatim: they carry conformance headers.
    pub header: Vec<String>,
    pub tokens: Vec<Token>,
}

// Longest first, so that "..=" wins over ".." and "." and "->" over "-".
const PUNCTS: [&str; 20] = [
    "...", "..=", "..", "->", "=>", "<=", "(", ")", "[", "]", "{", "}", ",", ":", ".", "=", "?",
    "@", "|", "+",
];

struct Cursor<'a> {
    src: &'a str,
    pos: usize,
    line: u32,
    col: u32,
}

impl Cursor<'_> {
    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn peek2(&self) -> Option<char> {
        self.src[self.pos..].chars().nth(1)
    }

    fn bump(&mut self) -> Option<char> {
        let c = self.peek()?;
        self.pos += c.len_utf8();
        if c == '\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += c.len_utf8() as u32;
        }
        Some(c)
    }

    fn eat_while(&mut self, f: impl Fn(char) -> bool) {
        while self.peek().is_some_and(&f) {
            self.bump();
        }
    }
}

fn is_name_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

pub fn lex(src: &str) -> Result<Lexed, LexError> {
    let mut cur = Cursor {
        src,
        pos: 0,
        line: 1,
        col: 1,
    };
    let mut header = Vec::new();
    let mut tokens: Vec<Token> = Vec::new();
    loop {
        cur.eat_while(char::is_whitespace);
        let (start, line, col) = (cur.pos, cur.line, cur.col);
        let span_to = |cur: &Cursor| Span {
            line,
            col,
            end_line: cur.line,
            end_col: cur.col,
        };
        let Some(c) = cur.peek() else {
            tokens.push(Token {
                tok: Tok::Eof,
                span: span_to(&cur),
                start,
                end: start,
            });
            return Ok(Lexed { header, tokens });
        };
        let err = |cur: &Cursor, code: &'static str, message: String| LexError {
            code,
            span: span_to(cur),
            start,
            end: cur.pos.max(start + c.len_utf8()),
            message,
        };
        let tok = if c == '-' && cur.peek2() == Some('-') {
            cur.eat_while(|c| c != '\n');
            if tokens.is_empty() {
                header.push(src[start..cur.pos].trim_end().to_owned());
            }
            continue;
        } else if is_name_start(c) {
            cur.eat_while(is_name_char);
            Tok::Name(src[start..cur.pos].to_owned())
        } else if c.is_ascii_digit()
            || (c == '-' && cur.peek2().is_some_and(|d| d.is_ascii_digit()))
        {
            number(&mut cur)
        } else if c == '"' {
            cur.bump();
            let mut s = String::new();
            loop {
                match cur.bump() {
                    None | Some('\n') => {
                        return Err(err(&cur, "E102", yan_diag::message("E102.string", &[])));
                    }
                    Some('"') => break,
                    Some('\\') => s.push(escape(&mut cur).map_err(|m| err(&cur, "E100", m))?),
                    Some(ch) => s.push(ch),
                }
            }
            Tok::Str(s)
        } else if c == '\'' {
            cur.bump();
            match (cur.peek(), cur.peek2()) {
                (Some('\\'), _) => {
                    cur.bump();
                    let ch = escape(&mut cur).map_err(|m| err(&cur, "E100", m))?;
                    if cur.bump() != Some('\'') {
                        return Err(err(&cur, "E102", yan_diag::message("E102.char_core", &[])));
                    }
                    Tok::Char(ch)
                }
                (Some(ch), Some('\'')) => {
                    cur.bump();
                    cur.bump();
                    Tok::Char(ch)
                }
                (Some(ch), _) if is_name_start(ch) => {
                    let s = cur.pos;
                    cur.eat_while(is_name_char);
                    Tok::Label(src[s..cur.pos].to_owned())
                }
                _ => {
                    return Err(err(&cur, "E100", yan_diag::message("E100.label", &[])));
                }
            }
        } else if let Some(p) = PUNCTS.iter().find(|p| src[start..].starts_with(**p)) {
            for _ in 0..p.len() {
                cur.bump();
            }
            Tok::Punct(p)
        } else {
            cur.bump();
            return Err(err(
                &cur,
                "E100",
                yan_diag::message("E100.unexpected_char", &[("char", &c.to_string())]),
            ));
        };
        tokens.push(Token {
            tok,
            span: span_to(&cur),
            start,
            end: cur.pos,
        });
    }
}

fn number(cur: &mut Cursor) -> Tok {
    let start = cur.pos;
    if cur.peek() == Some('-') {
        cur.bump();
    }
    if cur.peek() == Some('0') && matches!(cur.peek2(), Some('x' | 'o' | 'b')) {
        cur.bump();
        cur.bump();
        cur.eat_while(|c| c.is_ascii_hexdigit() || c == '_');
        return Tok::Int(cur.src[start..cur.pos].to_owned());
    }
    let digits = |c: char| c.is_ascii_digit() || c == '_';
    cur.eat_while(digits);
    let mut float = false;
    if cur.peek() == Some('.') && cur.peek2().is_some_and(|c| c.is_ascii_digit()) {
        float = true;
        cur.bump();
        cur.eat_while(digits);
    }
    if matches!(cur.peek(), Some('e' | 'E')) {
        let rest = &cur.src[cur.pos + 1..];
        let signed = rest.starts_with(['+', '-']);
        if rest[usize::from(signed)..].starts_with(|c: char| c.is_ascii_digit()) {
            float = true;
            cur.bump();
            if signed {
                cur.bump();
            }
            cur.eat_while(digits);
        }
    }
    let text = cur.src[start..cur.pos].to_owned();
    if float {
        Tok::Float(text)
    } else {
        Tok::Int(text)
    }
}

/// The escape after the backslash the cursor has just passed, which the cursor then passes. Yan
/// Core text takes Yan's escapes (15.1, RFC 0162), decoded by `crate::escape` as both surfaces'
/// are; a refused one is E100 with the surfaces' message.
fn escape(cur: &mut Cursor) -> Result<char, String> {
    let rest = &cur.src[cur.pos..];
    if rest.is_empty() {
        return Err(yan_diag::message("E100.unclosed_escape", &[]));
    }
    let (got, len) = match crate::escape::escape(rest, Surface::Yan, false) {
        Ok((Escaped::Char(c), len)) => (Ok(c), len),
        Ok((Escaped::Continuation, _)) => unreachable!("Yan has no line continuation"),
        Err(e) => {
            let len = match e {
                BadEscape::Refused { len, .. } => len,
                BadEscape::Truncated => unreachable!("a closed text is never truncated"),
            };
            (Err(e.message(rest)), len)
        }
    };
    let to = cur.pos + len;
    while cur.pos < to {
        cur.bump();
    }
    got
}

#[cfg(test)]
mod selftest {
    use super::*;

    fn toks(src: &str) -> Vec<Tok> {
        lex(src)
            .unwrap()
            .tokens
            .into_iter()
            .map(|t| t.tok)
            .collect()
    }

    #[test]
    fn punctuation_is_longest_match() {
        let p = |s| Tok::Punct(s);
        assert_eq!(
            toks("1..=2 -> =>"),
            [
                Tok::Int("1".into()),
                p("..="),
                Tok::Int("2".into()),
                p("->"),
                p("=>"),
                Tok::Eof
            ]
        );
    }

    #[test]
    fn numbers() {
        assert_eq!(
            toks("-5 0xff_ff 1.5e-3 2e8 x.0")[..4],
            [
                Tok::Int("-5".into()),
                Tok::Int("0xff_ff".into()),
                Tok::Float("1.5e-3".into()),
                Tok::Float("2e8".into()),
            ]
        );
    }

    #[test]
    fn chars_labels_and_strings() {
        assert_eq!(
            toks(r#"'a' '\n' 'outer "a\"\u{1F600}""#)[..4],
            [
                Tok::Char('a'),
                Tok::Char('\n'),
                Tok::Label("outer".into()),
                Tok::Str("a\"\u{1F600}".into()),
            ]
        );
    }

    /// Strings and chars take Yan's escapes, decoded by `crate::escape` (#2535): `\xHH` too, and
    /// neither an octal escape (`\0` before a digit) nor `\u{..}` with more than six digits.
    #[test]
    fn escapes_are_yans() {
        assert_eq!(
            toks(r#"'\x41' "\x41\0\u{10ffff}" '\0'"#)[..3],
            [
                Tok::Char('A'),
                Tok::Str("A\0\u{10ffff}".into()),
                Tok::Char('\0'),
            ]
        );
        for (src, end) in [(r#""\01""#, 4), (r#""\u{0000041}""#, 12), (r#""a\q""#, 4)] {
            let e = lex(src).err().unwrap();
            assert_eq!((e.code, e.end), ("E100", end), "{src}: {}", e.message);
        }
    }

    #[test]
    fn header_comments_are_kept() {
        let l = lex("-- expect: E100 at 2:1\n--\nmodule m -- trailing\n").unwrap();
        assert_eq!(l.header, ["-- expect: E100 at 2:1", "--"]);
        assert_eq!(l.tokens.len(), 3);
    }

    #[test]
    fn unclosed_string() {
        let e = lex("\"abc").err().unwrap();
        assert_eq!((e.code, e.span.line, e.span.col), ("E102", 1, 1));
    }

    #[test]
    fn spans_are_one_based_bytes() {
        let t = &lex("module\n  ab").unwrap().tokens[1];
        assert_eq!((t.span.line, t.span.col, t.span.end_col), (2, 3, 5));
    }
}
