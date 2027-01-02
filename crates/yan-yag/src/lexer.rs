//! Yan Agent tokens and the layout rules of 13.1: INDENT and DEDENT at line starts outside brackets,
//! newlines joined inside brackets.

use yan_core::escape::{BadEscape, Escaped, Surface, escape, forbidden};
use yan_diag::{Severity, Span};

#[derive(Clone, Debug, PartialEq)]
pub enum FPart {
    Lit(String),
    /// An interpolation: its source text, where that text starts, the format spec, and whether its
    /// `}` came before the string ended.
    Expr {
        src: String,
        line: u32,
        col: u32,
        fmt: Option<String>,
        closed: bool,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Name(String),
    Int(String),
    Float(String),
    /// `prefix` is the lowercase prefix letters (`r`, `b`, `c`, or none).
    Str {
        prefix: String,
        value: String,
        single_quoted: bool,
    },
    FStr {
        template: bool,
        parts: Vec<FPart>,
    },
    Char(char),
    Op(&'static str),
    Newline,
    Indent,
    Dedent,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
    /// First token on its physical line.
    pub line_start: bool,
}

pub struct Issue {
    pub code: &'static str,
    pub severity: Severity,
    pub span: Span,
    pub message: String,
    pub fix: Option<Rename>,
}

/// A rename of every occurrence of `from` to `to`, offered as the fix of a naming issue.
#[derive(Clone, Debug)]
pub struct Rename {
    pub spans: Vec<Span>,
    pub from: String,
    pub to: String,
    pub auto: bool,
}

pub(crate) const OPS: [&str; 49] = [
    "**=", "//=", "<<=", ">>=", "...", "->", "**", "//", "<<", ">>", "<=", ">=", "==", "!=", "+=",
    "-=", "*=", "/=", "%=", "&=", "|=", "^=", "@@", "+", "-", "*", "/", "%", "@", "&", "|", "^",
    "~", "<", ">", "=", ".", ",", ":", "(", ")", "[", "]", "{", "}", "?", "!", ";", "\\",
];

/// For each byte, the operators that start with it, as bits by their place in [`OPS`].
const STARTS: [u64; 128] = {
    let mut of = [0; 128];
    let mut i = 0;
    while i < OPS.len() {
        of[OPS[i].as_bytes()[0] as usize] |= 1 << i;
        i += 1;
    }
    of
};

/// The operator that `rest` starts with.
fn op_at(rest: &[u8]) -> Option<&'static str> {
    let mut left = *STARTS.get(*rest.first()? as usize)?;
    while left != 0 {
        let op = OPS[left.trailing_zeros() as usize];
        if rest.starts_with(op.as_bytes()) {
            return Some(op);
        }
        left &= left - 1;
    }
    None
}

struct Lexer<'a> {
    src: &'a str,
    i: usize,
    line: u32,
    line_start: usize,
    toks: Vec<Token>,
    issues: Vec<Issue>,
    brackets: Vec<(u8, Span)>,
    indents: Vec<u32>,
    at_line_start: bool,
    fresh_line: bool,
    comments: Vec<(usize, usize)>,
    /// What stands in for the previous token when `toks` is empty.
    after_newline: bool,
    marks: Option<Vec<Mark>>,
    open_str: Option<OpenStr>,
    open_width: Option<u32>,
    last_end: usize,
    loose: bool,
    single: bool,
}

/// Lexer state at a token boundary: enough to lex the rest of a source on its own.
#[derive(Clone, Debug)]
pub struct Resume {
    indents: Vec<u32>,
    brackets: Vec<(u8, Span)>,
    at_line_start: bool,
    after_newline: bool,
}

impl Default for Resume {
    fn default() -> Resume {
        Resume {
            indents: vec![0],
            brackets: Vec::new(),
            at_line_start: true,
            after_newline: true,
        }
    }
}

impl Resume {
    /// Inside the braces of an f-string interpolation, which are a bracket: line breaks in its
    /// expression are joined (13.1), as in a replacement field of Python 3.12 (PEP 701).
    pub fn interpolation() -> Resume {
        Resume {
            brackets: vec![(b'{', Span::default())],
            at_line_start: false,
            ..Resume::default()
        }
    }
}

/// Where a step that produced tokens began.
pub struct Mark {
    pub at: usize,
    /// Tokens produced before it.
    pub tokens: usize,
    pub resume: Resume,
}

/// A string literal the input ends inside.
pub struct OpenStr {
    pub start: usize,
    pub prefix: String,
    pub quote: char,
    pub triple: bool,
}

/// How a source prefix ends.
pub enum Tail {
    /// At the start of a logical line, after this much indentation.
    Line(u32),
    Comment,
    Str(OpenStr),
    /// The last token touches the end, so more input may extend it.
    Token,
    Gap,
}

/// The tokens of a source prefix, with no closing NEWLINE or DEDENT.
pub struct Prefix {
    pub tokens: Vec<Token>,
    pub marks: Vec<Mark>,
    pub error: bool,
    pub tail: Tail,
    pub indents: Vec<u32>,
    /// Open brackets.
    pub depth: usize,
    pub after_newline: bool,
    /// Something canonical layout never has: a tab, a carriage return, an indent step other than four
    /// spaces, or a space before a line break.
    pub loose: bool,
    /// A single-quoted string other than a char: not canonical, except inside an interpolation of a
    /// double-quoted f-string, where `yan fmt` writes them.
    pub single: bool,
}

/// Lexes a prefix of a source from a token boundary. A string still open at the end is the tail,
/// not an error.
pub fn lex_prefix(src: &str, from: &Resume, marks: bool) -> Prefix {
    let mut lx = Lexer::resumed(src, from);
    lx.marks = marks.then(Vec::new);
    let _ = lx.scan();
    let mut marks = lx.marks.take().unwrap_or_default();
    if marks.last().is_some_and(|m| m.tokens == lx.toks.len()) {
        marks.pop();
    }
    let errors = lx.issues.iter().filter(|i| i.severity == Severity::Error);
    let error = errors.count() > usize::from(lx.open_str.is_some());
    let after_newline = lx.after_newline();
    let tail = if let Some(s) = lx.open_str.take() {
        Tail::Str(s)
    } else if lx.comments.last().is_some_and(|c| c.1 == src.len()) {
        Tail::Comment
    } else if let Some(w) = lx.open_width {
        Tail::Line(w)
    } else if lx.last_end == src.len() {
        Tail::Token
    } else {
        Tail::Gap
    };
    Prefix {
        tokens: lx.toks,
        marks,
        error,
        tail,
        depth: lx.brackets.len(),
        indents: lx.indents,
        after_newline,
        loose: lx.loose,
        single: lx.single,
    }
}

pub struct Lexed {
    pub tokens: Vec<Token>,
    pub issues: Vec<Issue>,
    /// A fatal error: the token stream stops before it.
    pub fatal: bool,
    /// Comments as byte ranges.
    pub comments: Vec<(usize, usize)>,
}

pub fn lex(src: &str) -> Lexed {
    let mut lx = Lexer::new(src);
    // About what a module has: a token for every four bytes.
    lx.toks.reserve(src.len() / 4);
    let fatal = lx.run().is_err();
    let at = lx.here();
    if !fatal {
        if !matches!(lx.toks.last().map(|t| &t.tok), None | Some(Tok::Newline)) {
            lx.push_at(Tok::Newline, at);
        }
        while lx.indents.len() > 1 {
            lx.indents.pop();
            lx.push_at(Tok::Dedent, at);
        }
    }
    lx.push_at(Tok::Eof, at);
    Lexed {
        comments: lx.comments,
        tokens: lx.toks,
        issues: lx.issues,
        fatal,
    }
}

/// Lexes the expression of an f-string interpolation, inside its braces (`Resume::interpolation`):
/// no NEWLINE, INDENT or DEDENT, and a bracket it opens and does not close is E102.
pub fn lex_interpolation(src: &str) -> Lexed {
    let mut lx = Lexer::resumed(src, &Resume::interpolation());
    let fatal = lx.scan().is_err() || lx.closed(1).is_err();
    let at = lx.here();
    lx.push_at(Tok::Eof, at);
    Lexed {
        comments: lx.comments,
        tokens: lx.toks,
        issues: lx.issues,
        fatal,
    }
}

impl<'a> Lexer<'a> {
    fn resumed(src: &'a str, from: &Resume) -> Lexer<'a> {
        let mut lx = Lexer::new(src);
        lx.indents.clone_from(&from.indents);
        lx.brackets.clone_from(&from.brackets);
        lx.at_line_start = from.at_line_start;
        lx.after_newline = from.after_newline;
        lx
    }

    fn new(src: &'a str) -> Lexer<'a> {
        Lexer {
            src,
            i: 0,
            line: 1,
            line_start: 0,
            toks: Vec::new(),
            issues: Vec::new(),
            brackets: Vec::new(),
            indents: vec![0],
            at_line_start: true,
            fresh_line: true,
            comments: Vec::new(),
            after_newline: true,
            marks: None,
            open_str: None,
            open_width: None,
            last_end: usize::MAX,
            loose: false,
            single: false,
        }
    }

    fn after_newline(&self) -> bool {
        match self.toks.last() {
            Some(t) => t.tok == Tok::Newline,
            None => self.after_newline,
        }
    }

    /// Records where this step begins, replacing the mark of a step that produced no token.
    fn mark(&mut self) {
        let resume = Resume {
            indents: self.indents.clone(),
            brackets: self.brackets.clone(),
            at_line_start: self.at_line_start,
            after_newline: self.after_newline(),
        };
        let (at, tokens) = (self.i, self.toks.len());
        let Some(marks) = &mut self.marks else { return };
        if marks.last().is_some_and(|m| m.tokens == tokens) {
            marks.pop();
        }
        marks.push(Mark { at, tokens, resume });
    }

    fn col(&self, at: usize) -> u32 {
        (at - self.line_start) as u32 + 1
    }

    fn here(&self) -> Span {
        let c = self.col(self.i);
        Span {
            line: self.line,
            col: c,
            end_line: self.line,
            end_col: c,
        }
    }

    fn span_from(&self, start: usize, line: u32, line_start: usize) -> Span {
        Span {
            line,
            col: (start - line_start) as u32 + 1,
            end_line: self.line,
            end_col: self.col(self.i),
        }
    }

    fn issue(
        &mut self,
        code: &'static str,
        severity: Severity,
        span: Span,
        message: impl Into<String>,
    ) {
        self.issues.push(Issue {
            code,
            severity,
            span,
            message: message.into(),
            fix: None,
        });
    }

    fn push_at(&mut self, tok: Tok, span: Span) {
        let line_start = self.fresh_line;
        self.fresh_line = false;
        self.toks.push(Token {
            tok,
            span,
            line_start,
        });
        self.last_end = self.i;
    }

    fn peek(&self) -> Option<char> {
        self.src[self.i..].chars().next()
    }

    fn peek_at(&self, n: usize) -> Option<char> {
        self.src[self.i..].chars().nth(n)
    }

    fn newline(&mut self) {
        self.i += 1;
        self.line += 1;
        self.line_start = self.i;
        self.fresh_line = true;
    }

    fn run(&mut self) -> Result<(), ()> {
        self.scan()?;
        self.closed(0)
    }

    /// E102 at the first bracket still open after the `outer` ones the lexing started inside.
    fn closed(&mut self, outer: usize) -> Result<(), ()> {
        if let Some((_, sp)) = self.brackets.get(outer).copied() {
            self.issue(
                "E102",
                Severity::Error,
                sp,
                yan_diag::message("E102.bracket_yag", &[]),
            );
            return Err(());
        }
        Ok(())
    }

    fn scan(&mut self) -> Result<(), ()> {
        loop {
            if self.marks.is_some() {
                self.mark();
            }
            if self.at_line_start && self.brackets.is_empty() {
                self.layout();
                self.at_line_start = false;
            }
            let Some(c) = self.peek() else { break };
            let start = self.i;
            let (line, ls) = (self.line, self.line_start);
            match c {
                ' ' | '\t' | '\r' => {
                    self.loose |= c != ' ' || self.src[self.i + 1..].starts_with('\n');
                    self.i += 1;
                }
                '\n' => {
                    if self.brackets.is_empty() && !self.after_newline() {
                        let at = self.here();
                        self.toks.push(Token {
                            tok: Tok::Newline,
                            span: at,
                            line_start: false,
                        });
                    }
                    self.newline();
                    self.at_line_start = self.brackets.is_empty();
                }
                '#' => self.comment(),
                '0'..='9' => self.number(),
                '.' if self.peek_at(1).is_some_and(|d| d.is_ascii_digit()) => self.number(),
                c if c.is_ascii_alphabetic() || c == '_' => {
                    let rest = &self.src.as_bytes()[start..];
                    let ends = |b: &u8| !(b.is_ascii_alphanumeric() || *b == b'_');
                    let len = rest.iter().position(ends).unwrap_or(rest.len());
                    self.i += len;
                    let word = &self.src[start..self.i];
                    let letters = |b: u8| b"rbcft".contains(&b.to_ascii_lowercase());
                    let prefix_ok = len <= 2
                        && matches!(rest.get(len), Some(b'"' | b'\''))
                        && word.bytes().all(letters);
                    if prefix_ok {
                        self.string(start, &word.to_ascii_lowercase())?;
                    } else {
                        let tok = Tok::Name(word.to_owned());
                        let sp = self.span_from(start, line, ls);
                        self.push_at(tok, sp);
                    }
                }
                '"' | '\'' => self.string(start, "")?,
                c if forbidden(c) => {
                    let sp = self.here();
                    self.issue(
                        "E105",
                        Severity::Error,
                        sp,
                        yan_diag::message(
                            "E105.outside",
                            &[("code", &format!("{:04X}", c as u32))],
                        ),
                    );
                    self.i += c.len_utf8();
                }
                _ => {
                    let Some(op) = op_at(&self.src.as_bytes()[self.i..]) else {
                        let sp = self.here();
                        self.issue(
                            "E100",
                            Severity::Error,
                            sp,
                            yan_diag::message("E100.unexpected_char", &[("char", &c.to_string())]),
                        );
                        self.i += c.len_utf8();
                        continue;
                    };
                    self.i += op.len();
                    let sp = self.span_from(start, line, ls);
                    match op {
                        "\\" => {
                            self.issue(
                                "E103",
                                Severity::Error,
                                sp,
                                yan_diag::message("E103.backslash", &[]),
                            );
                            if self.src[self.i..].starts_with('\n') {
                                self.newline();
                            }
                            continue;
                        }
                        ";" => {
                            self.issue(
                                "E103",
                                Severity::Error,
                                sp,
                                yan_diag::message("E103.semicolon", &[]),
                            );
                            if self.brackets.is_empty() {
                                self.toks.push(Token {
                                    tok: Tok::Newline,
                                    span: sp,
                                    line_start: false,
                                });
                                self.fresh_line = true;
                            }
                            continue;
                        }
                        "(" | "[" | "{" => self.brackets.push((op.as_bytes()[0], sp)),
                        ")" | "]" | "}" => {
                            self.brackets.pop();
                        }
                        _ => {}
                    }
                    self.push_at(Tok::Op(op), sp);
                }
            }
        }
        Ok(())
    }

    /// At the start of a logical line: skip blank and comment lines, then emit INDENT or DEDENT.
    fn layout(&mut self) {
        loop {
            let mut width = 0;
            let mut j = self.i;
            while let Some(c) = self.src[j..].chars().next() {
                match c {
                    ' ' => width += 1,
                    '\t' => {
                        self.loose = true;
                        width = (width / 8 + 1) * 8;
                    }
                    _ => break,
                }
                j += 1;
            }
            match self.src[j..].chars().next() {
                None => {
                    self.i = j;
                    self.open_width = Some(width);
                    return;
                }
                Some('\n') | Some('\r') => {
                    self.loose |= width > 0;
                    self.i = j;
                    while self.peek() == Some('\r') {
                        self.i += 1;
                    }
                    if self.peek() == Some('\n') {
                        self.newline();
                    }
                }
                Some('#') => {
                    self.i = j;
                    self.comment();
                    if self.peek() == Some('\n') {
                        self.newline();
                    }
                }
                Some(_) => {
                    self.i = j;
                    let at = self.here();
                    let top = *self.indents.last().expect("indent stack is never empty");
                    if width > top {
                        self.loose |= width != top + 4;
                        self.indents.push(width);
                        self.toks.push(Token {
                            tok: Tok::Indent,
                            span: at,
                            line_start: false,
                        });
                    } else {
                        let mut inner = top;
                        while width < *self.indents.last().expect("never empty") {
                            inner = self.indents.pop().expect("checked above");
                            self.toks.push(Token {
                                tok: Tok::Dedent,
                                span: at,
                                line_start: false,
                            });
                        }
                        let outer = *self.indents.last().expect("never empty");
                        if width != outer {
                            self.issue(
                                "E100",
                                Severity::Error,
                                at,
                                yan_diag::message(
                                    "E100.unindent",
                                    &[
                                        ("width", &width.to_string()),
                                        ("outer", &outer.to_string()),
                                        ("inner", &inner.to_string()),
                                    ],
                                ),
                            );
                            self.indents.push(width);
                        }
                    }
                    self.fresh_line = true;
                    return;
                }
            }
        }
    }

    fn comment(&mut self) {
        let start = self.i;
        self.comment_body();
        self.comments.push((start, self.i));
    }

    fn comment_body(&mut self) {
        loop {
            // No ASCII character is forbidden.
            let plain = |b: &u8| b.is_ascii() && *b != b'\n';
            let rest = &self.src.as_bytes()[self.i..];
            self.i += rest.iter().position(|b| !plain(b)).unwrap_or(rest.len());
            let Some(c) = self.peek().filter(|c| *c != '\n') else {
                break;
            };
            if forbidden(c) {
                let sp = self.here();
                self.issue(
                    "E105",
                    Severity::Error,
                    sp,
                    yan_diag::message("E105.comment", &[("code", &format!("{:04X}", c as u32))]),
                );
            }
            self.i += c.len_utf8();
        }
    }

    fn number(&mut self) {
        let (start, line, ls) = (self.i, self.line, self.line_start);
        let radix = self.src[self.i..].get(..2).map(|p| p.to_ascii_lowercase());
        let mut float = false;
        if matches!(radix.as_deref(), Some("0x" | "0o" | "0b")) {
            self.i += 2;
            while self
                .peek()
                .is_some_and(|c| c.is_ascii_hexdigit() || c == '_')
            {
                self.i += 1;
            }
        } else {
            let digits = |lx: &mut Self| {
                while lx.peek().is_some_and(|c| c.is_ascii_digit() || c == '_') {
                    lx.i += 1;
                }
            };
            digits(self);
            if self.peek() == Some('.')
                && self
                    .peek_at(1)
                    .is_none_or(|c| c.is_ascii_digit() || !c.is_ascii_alphabetic() && c != '.')
            {
                float = true;
                self.i += 1;
                digits(self);
            }
            if matches!(self.peek(), Some('e' | 'E'))
                && (self.peek_at(1).is_some_and(|c| c.is_ascii_digit())
                    || matches!(self.peek_at(1), Some('+' | '-'))
                        && self.peek_at(2).is_some_and(|c| c.is_ascii_digit()))
            {
                float = true;
                self.i += 2;
                digits(self);
            }
        }
        let text = self.src[start..self.i].to_owned();
        let sp = self.span_from(start, line, ls);
        self.push_at(
            if float {
                Tok::Float(text)
            } else {
                Tok::Int(text)
            },
            sp,
        );
    }

    fn string(&mut self, start: usize, prefix: &str) -> Result<(), ()> {
        let (line, ls) = (self.line, self.line_start);
        let quote = self.peek().expect("caller saw a quote");
        let closing = [quote as u8; 3];
        let triple = self.src.as_bytes()[self.i..].starts_with(&closing);
        self.i += if triple { 3 } else { 1 };
        let raw = prefix.contains('r');
        let interp = prefix.contains('f') || prefix.contains('t');
        let body_start = self.i;
        let (body_line, body_ls) = (self.line, self.line_start);
        loop {
            let rest = &self.src.as_bytes()[self.i..];
            let plain = |b: &u8| b.is_ascii() && !matches!(b, b'\n' | b'\\') && *b != closing[0];
            self.i += rest.iter().position(|b| !plain(b)).unwrap_or(rest.len());
            match self.peek() {
                None => {
                    self.open_str = Some(OpenStr {
                        start,
                        prefix: prefix.to_owned(),
                        quote,
                        triple,
                    });
                    return self.unclosed(start, line, ls);
                }
                Some('\n') if !triple => return self.unclosed(start, line, ls),
                Some('\n') => self.newline(),
                Some('\\') => {
                    self.i += 1;
                    if let Some(c) = self.peek() {
                        if c == '\n' {
                            self.newline();
                        } else {
                            self.i += c.len_utf8();
                        }
                    }
                }
                Some(c) if c == quote => {
                    let closes = !triple || self.src.as_bytes()[self.i..].starts_with(&closing);
                    if closes {
                        break;
                    }
                    self.i += 1;
                }
                Some(c) => self.i += c.len_utf8(),
            }
        }
        let body = &self.src[body_start..self.i];
        self.i += if triple { 3 } else { 1 };
        let sp = self.span_from(start, line, ls);
        let single_quoted = quote == '\'';
        self.single |= single_quoted && prefix != "c";
        let anchor = (body_start, body_line, body_ls);
        if prefix == "c" && single_quoted {
            let v = self.decode(body, anchor);
            let mut cs = v.chars();
            return match (cs.next(), cs.next()) {
                (Some(c), None) => {
                    self.push_at(Tok::Char(c), sp);
                    Ok(())
                }
                _ => {
                    self.issue(
                        "E100",
                        Severity::Error,
                        sp,
                        yan_diag::message("E100.char_len", &[]),
                    );
                    self.push_at(Tok::Char('\0'), sp);
                    Ok(())
                }
            };
        }
        let tok = if interp {
            Tok::FStr {
                template: prefix.contains('t'),
                parts: self.fparts(body, anchor, raw),
            }
        } else {
            let value = if prefix.contains('b') {
                self.byte_string(body, raw, sp)
            } else if raw {
                body.to_owned()
            } else {
                self.decode(body, anchor)
            };
            if prefix.contains('c') && value.contains('\0') {
                self.issue(
                    "E140",
                    Severity::Error,
                    sp,
                    yan_diag::message("E140.yag", &[]),
                );
            }
            Tok::Str {
                prefix: prefix.replace(['f', 't'], ""),
                value,
                single_quoted,
            }
        };
        if single_quoted && !interp {
            self.issue("N03", Severity::Note, sp, yan_diag::message("N03", &[]));
        }
        self.push_at(tok, sp);
        Ok(())
    }

    /// The bytes of a `b` literal, one char each (R1245); E100 at the first character or escape
    /// that is not allowed.
    fn byte_string(&mut self, body: &str, raw: bool, sp: Span) -> String {
        let decoded = if raw {
            match body.chars().find(|c| !(' '..='~').contains(c)) {
                Some(c) => Err(c.to_string()),
                None => Ok(body.to_owned()),
            }
        } else {
            yan_hir::byte_string(body)
        };
        decoded.unwrap_or_else(|what| {
            let what: String = what
                .chars()
                .map(|c| {
                    if c.is_control() {
                        c.escape_default().to_string()
                    } else {
                        c.to_string()
                    }
                })
                .collect();
            self.issue(
                "E100",
                Severity::Error,
                sp,
                yan_diag::message("E100.bytes", &[("what", &what)]),
            );
            String::new()
        })
    }

    /// The value of the non-raw literal text `text`, which starts at `anchor` (its byte offset in
    /// the source, line and line start); E100 at each escape not taken (13.1, RFC 0162).
    fn decode(&mut self, text: &str, anchor: (usize, u32, usize)) -> String {
        let mut out = String::with_capacity(text.len());
        let mut k = 0;
        while let Some(i) = text[k..].find('\\') {
            out.push_str(&text[k..k + i]);
            k = self.decode_one(text, k + i, anchor, &mut out);
        }
        out.push_str(&text[k..]);
        out
    }

    /// Decodes the escape at the backslash at `k` of `text` onto `out`, or reports it (E100), and
    /// returns where the text goes on.
    fn decode_one(
        &mut self,
        text: &str,
        k: usize,
        anchor: (usize, u32, usize),
        out: &mut String,
    ) -> usize {
        let rest = &text[k + 1..];
        let len = match escape(rest, Surface::Agent, false) {
            Ok((Escaped::Char(c), len)) => {
                out.push(c);
                len
            }
            Ok((Escaped::Continuation, len)) => len,
            Err(e) => {
                let len = match e {
                    BadEscape::Refused { len, .. } => len,
                    BadEscape::Truncated => rest.len(),
                };
                let at = anchor.0 + k;
                let (line, col) = self.position(anchor, at);
                let (end_line, end_col) = self.position(anchor, at + 1 + len);
                let sp = Span {
                    line,
                    col,
                    end_line,
                    end_col,
                };
                let message = e.message(rest);
                self.issue("E100", Severity::Error, sp, message);
                len
            }
        };
        k + 1 + len
    }

    /// The line and column of byte `at` of the source, counted from `anchor`.
    fn position(&self, anchor: (usize, u32, usize), at: usize) -> (u32, u32) {
        let (from, mut line, mut ls) = anchor;
        for (j, c) in self.src[from..at].char_indices() {
            if c == '\n' {
                line += 1;
                ls = from + j + 1;
            }
        }
        (line, (at - ls) as u32 + 1)
    }

    fn unclosed(&mut self, start: usize, line: u32, ls: usize) -> Result<(), ()> {
        let c = (start - ls) as u32 + 1;
        let sp = Span {
            line,
            col: c,
            end_line: line,
            end_col: c,
        };
        self.issue(
            "E102",
            Severity::Error,
            sp,
            yan_diag::message("E102.string_yag", &[]),
        );
        Err(())
    }

    /// Split an f-string body at `{...}` interpolations; `{{` and `}}` are literal braces. Outside a
    /// raw string an escape is decoded whole, so the brace of `\u{...}` or `\N{...}` opens nothing.
    /// Each interpolation's position is that of its text, on whatever line of a triple-quoted body
    /// it stands.
    fn fparts(&mut self, body: &str, anchor: (usize, u32, usize), raw: bool) -> Vec<FPart> {
        let mut parts = Vec::new();
        let mut lit = String::new();
        let b = body.as_bytes();
        let mut k = 0;
        while k < b.len() {
            match b[k] {
                b'\\' if !raw => k = self.decode_one(body, k, anchor, &mut lit),
                b'{' if b.get(k + 1) == Some(&b'{') => {
                    lit.push('{');
                    k += 2;
                }
                b'}' if b.get(k + 1) == Some(&b'}') => {
                    lit.push('}');
                    k += 2;
                }
                b'{' => {
                    if !lit.is_empty() {
                        parts.push(FPart::Lit(mem_take(&mut lit)));
                    }
                    let open = k;
                    let colon;
                    (k, colon) = interpolation_end(b, k + 1);
                    let end = colon.unwrap_or(k);
                    let (line, col) = self.position(anchor, anchor.0 + open + 1);
                    parts.push(FPart::Expr {
                        src: body[open + 1..end].to_owned(),
                        line,
                        col,
                        fmt: colon.map(|c| body[c + 1..k.min(body.len())].to_owned()),
                        closed: k < body.len(),
                    });
                    k += 1;
                }
                _ => {
                    let ch = body[k..].chars().next().expect("in bounds");
                    lit.push(ch);
                    k += ch.len_utf8();
                }
            }
        }
        if !lit.is_empty() {
            parts.push(FPart::Lit(lit));
        }
        parts
    }
}

/// Where the interpolation whose text starts at `k` ends: the index of its `}`, or the length of
/// `b` when the body ends first, and the index of the `:` that starts its format spec.
pub fn interpolation_end(b: &[u8], mut k: usize) -> (usize, Option<usize>) {
    let (mut depth, mut colon, mut quote) = (0, None, None);
    while k < b.len() {
        let c = b[k];
        match quote {
            Some(q) if c == q => quote = None,
            Some(_) => {}
            None => match c {
                b'"' | b'\'' => quote = Some(c),
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' => depth -= 1,
                b'}' if depth == 0 => break,
                b'}' => depth -= 1,
                b':' if depth == 0 && colon.is_none() => colon = Some(k),
                _ => {}
            },
        }
        k += 1;
    }
    (k, colon)
}

fn mem_take(s: &mut String) -> String {
    std::mem::take(s)
}
