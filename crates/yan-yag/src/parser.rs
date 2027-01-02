//! Recursive-descent parser for the factored Yan Agent grammar of 13.2, with the lenient-reader
//! normalizations that are purely syntactic (14.4). Errors recover at item boundaries (22.3).

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use yan_cst::{Builder, Cst, Kind, LineIndex};
use yan_diag::{Severity, Span};
use yan_names::{Surface, TYPES, type_row};

use crate::ast::*;
use crate::lexer::{FPart, Issue, Rename, Tok, Token, lex, lex_interpolation};

const REJECTED_E120: [&str; 4] = ["try", "except", "finally", "raise"];
const REJECTED_E121: [&str; 6] = ["global", "nonlocal", "del", "yield", "async", "await"];

/// The reserved words of 13.1.
fn is_reserved(word: &str) -> bool {
    matches!(
        word,
        "def"
            | "class"
            | "return"
            | "if"
            | "elif"
            | "else"
            | "for"
            | "while"
            | "in"
            | "not"
            | "and"
            | "or"
            | "is"
            | "break"
            | "continue"
            | "pass"
            | "lambda"
            | "assert"
            | "True"
            | "False"
            | "None"
            | "as"
            | "from"
            | "with"
            | "pub"
            | "fail"
            | "par"
            | "become"
            | "unreachable"
            | "try"
            | "except"
            | "finally"
            | "raise"
            | "yield"
    )
}

/// Whether Yan Agent cannot spell the value name `word`: a reserved word, or one of E121's (13.1).
/// `True`, `False` and `None` are literals, which every surface spells alike.
pub(crate) fn reserved(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_lowercase())
        && (is_reserved(word) || REJECTED_E121.contains(&word))
}
pub(crate) const AUGOPS: [&str; 12] = [
    "+=", "-=", "*=", "/=", "//=", "%=", "**=", "&=", "|=", "^=", "<<=", ">>=",
];
const CONTRACT_WORDS: [&str; 5] = ["pre", "post", "ex", "decreases", "cost"];
const BITWISE: [&str; 5] = ["|", "^", "&", "<<", ">>"];
const ARITH: [&str; 7] = ["+", "-", "*", "/", "//", "%", "@"];

struct PErr {
    code: &'static str,
    span: Span,
    message: String,
}

type P<T> = Result<T, PErr>;

struct Parser {
    toks: Vec<Token>,
    pos: usize,
    strict: bool,
    pub issues: Vec<Issue>,
    /// N09: methods lifted out of the class being read, emitted after it.
    lifted: Vec<Item>,
    /// N09: the type an unannotated `self` parameter takes.
    self_ty: Option<Type>,
    /// Syntax nodes as token index ranges, for the lossless tree (R995).
    nodes: Vec<(Kind, usize, usize)>,
    /// N45: statements a simple statement's multi-`for` comprehensions were rewritten to, which
    /// run before it.
    hoisted: Vec<Stmt>,
    /// Reading a simple statement, where a multi-`for` comprehension can be hoisted.
    in_simple: bool,
    /// N29: the parameter names a clause-form body (`case` arms) matches on.
    clause_params: Vec<String>,
    comps: usize,
    nesting: usize,
    deadline: Option<Instant>,
    /// Token ranges of the top-level constructs the module loop read, failed ones included (18.5).
    tops: Vec<(usize, usize)>,
}

/// The file's leading comment lines, which the printer keeps on their own (R376). A `#:` doc
/// line documents the item below it (R1313), so it ends the header.
pub(crate) fn header(src: &str) -> impl Iterator<Item = &str> {
    src.lines()
        .take_while(|l| l.starts_with('#') && !l.starts_with("#:"))
}

/// Parse a `.yag` file. The module is `None` only when the lexer stopped early.
pub fn parse(src: &str, strict: bool) -> (Option<Module>, Vec<Issue>) {
    let (m, p, _) = read(src, strict, None);
    (m, p.issues)
}

/// `parse` and the lossless tree over `src` (R995), built even when lexing stops early.
pub fn parse_with_syntax(src: &str, strict: bool) -> (Option<Module>, Vec<Issue>, Cst) {
    parse_with_deadline(src, strict, None)
}

pub(crate) fn parse_with_deadline(
    src: &str,
    strict: bool,
    deadline: Option<Instant>,
) -> (Option<Module>, Vec<Issue>, Cst) {
    let (m, p, comments) = read(src, strict, deadline);
    let cst = syntax(src, &p.toks, &comments, &p.nodes);
    (m, p.issues, cst)
}

/// The lenient `parse` and the line range of each top-level construct it read, an item that
/// failed to parse included (18.5).
pub fn parse_tops(src: &str) -> (Option<Module>, Vec<Issue>, Vec<(u32, u32)>) {
    let (m, p, _) = read(src, false, None);
    let code = |t: &&Token| !matches!(t.tok, Tok::Newline | Tok::Indent | Tok::Dedent | Tok::Eof);
    let lines = |&(from, to): &(usize, usize)| {
        let toks = p.toks[from..to].iter().filter(code);
        let first = toks.clone().map(|t| t.span.line).min()?;
        Some((first, toks.map(|t| t.span.end_line).max()?))
    };
    let tops = p.tops.iter().filter_map(lines).collect();
    (m, p.issues, tops)
}

/// The module, what its parser holds at the end, and where the comments are.
type Read = (Option<Module>, Parser, Vec<(usize, usize)>);

fn read(src: &str, strict: bool, deadline: Option<Instant>) -> Read {
    let lexed = lex(src);
    let mut p = Parser {
        toks: lexed.tokens,
        pos: 0,
        strict,
        issues: lexed.issues,
        lifted: Vec::new(),
        self_ty: None,
        nodes: Vec::new(),
        hoisted: Vec::new(),
        in_simple: false,
        clause_params: Vec::new(),
        comps: 0,
        nesting: 0,
        deadline,
        tops: Vec::new(),
    };
    let m = (!lexed.fatal).then(|| {
        p.check_names();
        if !strict {
            let notes = crate::nested::lift(&mut p.toks);
            p.issues.extend(notes);
        }
        let header = header(src).map(str::to_owned).collect();
        p.module(header)
    });
    (m, p, lexed.comments)
}

fn syntax(
    src: &str,
    toks: &[Token],
    comments: &[(usize, usize)],
    nodes: &[(Kind, usize, usize)],
) -> Cst {
    let lines = LineIndex::new(src);
    let range = |t: &Token| {
        (
            lines.offset(t.span.line, t.span.col),
            lines.offset(t.span.end_line, t.span.end_col),
        )
    };
    let code = |t: &&Token| !matches!(t.tok, Tok::Newline | Tok::Indent | Tok::Dedent | Tok::Eof);
    let mut b = Builder::new(src);
    // Lenient normalization may move tokens out of source order. A range tree keeps the
    // min and max semantics for those tokens without walking the range for every node.
    let n = toks.len().next_power_of_two();
    let empty = (usize::MAX, 0);
    let mut bounds = vec![empty; 2 * n];
    let merge = |(lo, hi): (usize, usize), (l, h): (usize, usize)| (lo.min(l), hi.max(h));
    for (i, t) in toks.iter().enumerate().filter(|(_, t)| code(t)) {
        let (lo, hi) = range(t);
        bounds[n + i] = (lo, hi);
        b.token(lo, hi);
    }
    for i in (1..n).rev() {
        bounds[i] = merge(bounds[2 * i], bounds[2 * i + 1]);
    }
    for &(lo, hi) in comments {
        b.comment(lo, hi, false);
    }
    for &(kind, from, to) in nodes {
        let (mut left, mut right) = (n + from, n + to);
        let mut span = empty;
        while left < right {
            if left % 2 == 1 {
                span = merge(span, bounds[left]);
                left += 1;
            }
            if right % 2 == 1 {
                right -= 1;
                span = merge(span, bounds[right]);
            }
            left /= 2;
            right /= 2;
        }
        if span != empty {
            b.node(kind, span.0, span.1);
        }
    }
    b.finish()
}

/// The doc record of a docstring whose literal starts at `at`: line 0 of its value follows the
/// opening quotes, and every later line is the source line as written.
fn written_doc(value: String, at: Span) -> yan_hir::doc::Doc {
    let one_line = at.end_line == at.line;
    let triple = !one_line || (at.end_col - at.col) as usize >= value.len() + 6;
    let open = if triple { 3 } else { 1 };
    let origin = (0..value.lines().count().max(1) as u32)
        .map(|k| (at.line + k, if k == 0 { at.col + open } else { 1 }))
        .collect();
    yan_hir::doc::Doc::written(value, origin)
}

/// `myValue` as `my_value`; `None` when that is not a valid name or changes nothing.
fn snake_case(n: &str) -> Option<String> {
    let mut out = String::new();
    let mut prev: Option<char> = None;
    for c in n.chars() {
        if c.is_ascii_uppercase() {
            if prev.is_some_and(|p| p.is_ascii_lowercase() || p.is_ascii_digit()) {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else if c == '_' && out.ends_with('_') {
            continue;
        } else {
            out.push(c);
        }
        prev = Some(c);
    }
    let out = out.trim_end_matches('_').to_owned();
    let ok = out.starts_with(|c: char| c.is_ascii_lowercase())
        && out
            .chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
    (ok && out != n).then_some(out)
}

/// `src` with each whole-word `from` replaced by `to`.
fn rename_word(src: &str, from: &str, to: &str) -> String {
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut out = String::with_capacity(src.len());
    let mut rest = src;
    while let Some(k) = rest.find(from) {
        let before = if k > 0 {
            rest[..k].chars().next_back()
        } else {
            out.chars().next_back()
        };
        let after = rest[k + from.len()..].chars().next();
        out.push_str(&rest[..k]);
        if before.is_some_and(word) || after.is_some_and(word) {
            out.push_str(from);
        } else {
            out.push_str(to);
        }
        rest = &rest[k + from.len()..];
    }
    out.push_str(rest);
    out
}

fn is_type_name(n: &str) -> bool {
    n.starts_with(|c: char| c.is_ascii_uppercase())
}

fn bin(op: &'static str, l: Expr, r: Expr) -> Expr {
    let span = l.span;
    Expr {
        kind: ExprKind::Binary(op, Box::new(l), Box::new(r)),
        span,
        paren: false,
    }
}

fn op_of(e: &Expr) -> Option<&'static str> {
    match &e.kind {
        ExprKind::Binary(op, ..) if !e.paren => Some(op),
        _ => None,
    }
}

/// Brackets and blocks a parse may open before it stops with [`nesting_limit`].
pub(crate) const MAX_NESTING: usize = 32;

/// The message of a parse stopped by its host's deadline.
pub(crate) const CANCELLED: &str = "Agent syntax parsing cancelled";

/// The message of a parse stopped at [`MAX_NESTING`].
pub(crate) fn nesting_limit() -> String {
    format!("Agent syntax nesting exceeds the limit of {MAX_NESTING}")
}

impl Parser {
    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> P<T>) -> P<T> {
        let message = if self
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            Some(CANCELLED.to_owned())
        } else if self.nesting >= MAX_NESTING {
            Some(nesting_limit())
        } else {
            None
        };
        if let Some(message) = message {
            return Err(PErr {
                code: "E100",
                span: self.span(),
                message,
            });
        }
        self.nesting += 1;
        let result = parse(self);
        self.nesting -= 1;
        result
    }

    fn node<T>(&mut self, kind: Kind, f: impl FnOnce(&mut Self) -> P<T>) -> P<T> {
        let from = self.pos;
        let r = f(self);
        if r.is_ok() {
            self.nodes.push((kind, from, self.pos));
        }
        r
    }

    // ---- tokens ----

    fn tok(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn tok_at(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].tok
    }

    fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn bump(&mut self) {
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
    }

    fn take(&mut self) -> Tok {
        let t = self.tok().clone();
        self.bump();
        t
    }

    fn is_op(&self, op: &str) -> bool {
        matches!(self.tok(), Tok::Op(o) if *o == op)
    }

    fn is_op_at(&self, n: usize, op: &str) -> bool {
        matches!(self.tok_at(n), Tok::Op(o) if *o == op)
    }

    /// The `(` at offset `n` closes right before a `:`, so `match (a, b):` is a statement, not a call.
    fn paren_then_colon(&self, n: usize) -> bool {
        let mut depth = 0usize;
        for i in n.. {
            match self.tok_at(i) {
                Tok::Op("(") => depth += 1,
                Tok::Op(")") => {
                    depth -= 1;
                    if depth == 0 {
                        return self.is_op_at(i + 1, ":");
                    }
                }
                Tok::Eof => return false,
                _ => {}
            }
        }
        false
    }

    fn eat_op(&mut self, op: &str) -> bool {
        let yes = self.is_op(op);
        if yes {
            self.bump();
        }
        yes
    }

    fn is_kw(&self, kw: &str) -> bool {
        matches!(self.tok(), Tok::Name(n) if n == kw)
    }

    fn is_kw_at(&self, n: usize, kw: &str) -> bool {
        matches!(self.tok_at(n), Tok::Name(x) if x == kw)
    }

    fn eat_kw(&mut self, kw: &str) -> bool {
        let yes = self.is_kw(kw);
        if yes {
            self.bump();
        }
        yes
    }

    /// R462: a soft keyword is the keyword unless the next token is `=` or an augmented assignment.
    fn soft(&self, kw: &str) -> bool {
        self.is_kw(kw) && !self.is_op_at(1, "=") && !AUGOPS.iter().any(|a| self.is_op_at(1, a))
    }

    fn err<T>(&self, code: &'static str, message: impl Into<String>) -> P<T> {
        Err(PErr {
            code,
            span: self.span(),
            message: message.into(),
        })
    }

    fn unexpected<T>(&self, wanted: &str) -> P<T> {
        let found = match self.tok() {
            Tok::Name(n) => yan_diag::message("parse.quoted", &[("text", n)]),
            Tok::Int(s) | Tok::Float(s) => yan_diag::message("parse.quoted", &[("text", s)]),
            Tok::Str { .. } | Tok::FStr { .. } => yan_diag::message("parse.string", &[]),
            Tok::Char(_) => yan_diag::message("parse.char", &[]),
            Tok::Op(o) => yan_diag::message("parse.quoted", &[("text", o)]),
            Tok::Newline => yan_diag::message("parse.end_of_line", &[]),
            Tok::Indent => yan_diag::message("parse.indented_block", &[]),
            Tok::Dedent => yan_diag::message("parse.end_of_the_block", &[]),
            Tok::Eof => yan_diag::message("parse.end_of_file", &[]),
        };
        self.err(
            "E100",
            yan_diag::message("E100.unexpected", &[("found", &found), ("wanted", wanted)]),
        )
    }

    fn expect_op(&mut self, op: &str) -> P<()> {
        if self.eat_op(op) {
            Ok(())
        } else {
            self.unexpected(&yan_diag::message("parse.quoted", &[("text", op)]))
        }
    }

    fn expect_kw(&mut self, kw: &str) -> P<()> {
        if self.eat_kw(kw) {
            Ok(())
        } else {
            self.unexpected(&yan_diag::message("parse.quoted", &[("text", kw)]))
        }
    }

    fn expect_newline(&mut self) -> P<()> {
        if matches!(self.tok(), Tok::Newline) {
            self.bump();
            Ok(())
        } else if matches!(self.tok(), Tok::Dedent | Tok::Eof) {
            Ok(())
        } else {
            self.unexpected(&yan_diag::message("parse.end_of_line", &[]))
        }
    }

    fn name(&mut self) -> P<Name> {
        match self.tok() {
            Tok::Name(n) if !is_reserved(n) => {
                let n = n.clone();
                self.bump();
                Ok(n)
            }
            _ => self.unexpected(&yan_diag::message("parse.name", &[])),
        }
    }

    fn path(&mut self) -> P<Path> {
        let mut p = vec![self.name()?];
        while self.is_op(".") && matches!(self.tok_at(1), Tok::Name(_)) {
            self.bump();
            p.push(self.name()?);
        }
        Ok(p)
    }

    fn note(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.issues.push(Issue {
            code,
            severity: Severity::Note,
            span,
            message: message.into(),
            fix: None,
        });
    }

    fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.issues.push(Issue {
            code,
            severity: Severity::Error,
            span,
            message: message.into(),
            fix: None,
        });
    }

    /// E101 in strict mode, N06 under the lenient reader (which inserts the parentheses).
    fn mix(&mut self, span: Span, what: &str) {
        if self.strict {
            self.error(
                "E101",
                span,
                yan_diag::message("E101.mix", &[("what", what)]),
            );
        } else {
            self.note("N06", span, yan_diag::message("N06", &[("what", what)]));
        }
    }

    /// 13.1 naming rules, once per distinct name at its first occurrence.
    fn check_names(&mut self) {
        let mut found = Vec::new();
        for t in &self.toks {
            let Tok::Name(n) = &t.tok else { continue };
            if n == "_" || (n.starts_with("__") && n.ends_with("__")) {
                continue;
            }
            if is_type_name(n) {
                if yan_names::has_consecutive_capitals(n)
                    && !yan_names::STD_SPELLED.contains(&n.as_str())
                {
                    found.push(("E112", t.span, n.clone()));
                }
                continue;
            }
            if !yan_names::is_value_name(n) {
                found.push(("E110", t.span, n.clone()));
            } else if n.len() > 32 {
                found.push(("W111", t.span, n.clone()));
            }
        }
        if found.is_empty() {
            return;
        }
        let mut seen = HashSet::new();
        found.retain(|(_, _, n)| seen.insert(n.clone()));
        let mut at: HashMap<&str, Vec<(Span, bool)>> = HashMap::new();
        for (i, t) in self.toks.iter().enumerate() {
            if let Tok::Name(n) = &t.tok {
                let attr = i > 0 && matches!(self.toks[i - 1].tok, Tok::Op("."));
                at.entry(n).or_default().push((t.span, attr));
            }
        }
        // The spellings that N07 gives to other names of the module.
        let mut made = HashSet::new();
        for (code, _, n) in &mut found {
            if *code == "E112" {
                let taken = yan_names::n07_renames(n) && {
                    let to = yan_names::normalized_type_name(n);
                    at.contains_key(to.as_str()) || !made.insert(to)
                };
                *code = match (self.strict, taken) {
                    (true, _) => "E112",
                    (false, true) => "E112.taken",
                    (false, false) => "N07",
                };
            }
        }
        let mut renamed = Vec::new();
        for (code, span, n) in found {
            let (sev, msg) = match code {
                "E110" => (
                    Severity::Error,
                    yan_diag::message("E110.not_snake", &[("n", &n)]),
                ),
                "W111" => (Severity::Warning, yan_diag::message("W111", &[("n", &n)])),
                "E112" => (
                    Severity::Error,
                    yan_diag::message("E112.name", &[("n", &n)]),
                ),
                "E112.taken" => (
                    Severity::Error,
                    yan_diag::message(
                        "E112.normalized_taken",
                        &[("n", &n), ("to", &yan_names::normalized_type_name(&n))],
                    ),
                ),
                _ => (Severity::Note, yan_diag::message("N07", &[("n", &n)])),
            };
            let code = if code == "E112.taken" { "E112" } else { code };
            // A rename is offered when the snake_case spelling is free; it is automatic unless
            // the name is also written as an attribute, which may belong to another module.
            let fix = (code == "E110")
                .then(|| snake_case(&n))
                .flatten()
                .filter(|s| !at.contains_key(s.as_str()))
                .map(|to| {
                    let uses = &at[n.as_str()];
                    let mut spans: Vec<Span> = uses.iter().map(|(s, _)| *s).collect();
                    let (inner, ambiguous) = self.interpolated_uses(&n);
                    spans.extend(inner);
                    Rename {
                        spans,
                        from: n.clone(),
                        to,
                        auto: !ambiguous && !uses.iter().any(|(_, attr)| *attr),
                    }
                });
            self.issues.push(Issue {
                code,
                severity: sev,
                span,
                message: msg,
                fix,
            });
            if code == "N07" && yan_names::n07_renames(&n) {
                renamed.push(n);
            }
        }
        for n in renamed {
            self.rename_type(&n);
        }
    }

    /// N07: the type name `n` renamed throughout the module to its normalized spelling (14.4),
    /// in every token and every interpolation, so the module declares and names only the word
    /// list of the normalized name: `@capability trait HTTPClient` binds `uses http_client`
    /// (16.1). The spelling keeps its length, so every span stays.
    fn rename_type(&mut self, n: &str) {
        let to = yan_names::normalized_type_name(n);
        for t in &mut self.toks {
            match &mut t.tok {
                Tok::Name(name) if name == n => name.clone_from(&to),
                Tok::FStr { parts, .. } => {
                    for part in parts {
                        if let FPart::Expr { src, .. } = part {
                            *src = rename_word(src, n, &to);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// Spans of `name` inside f-string interpolations, and whether any use there is not a plain
    /// single-line, non-attribute word (so the rename is not safe to apply by itself).
    fn interpolated_uses(&self, name: &str) -> (Vec<Span>, bool) {
        let (mut spans, mut ambiguous) = (Vec::new(), false);
        for t in &self.toks {
            let Tok::FStr { parts, .. } = &t.tok else {
                continue;
            };
            for part in parts {
                let FPart::Expr { src, line, col, .. } = part else {
                    continue;
                };
                let b = src.as_bytes();
                let word = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
                for (i, _) in src.match_indices(name) {
                    let end = i + name.len();
                    if (i > 0 && word(b[i - 1])) || b.get(end).is_some_and(|c| word(*c)) {
                        continue;
                    }
                    if src.contains('\n')
                        || src.contains(['\'', '"'])
                        || (i > 0 && b[i - 1] == b'.')
                    {
                        ambiguous = true;
                        continue;
                    }
                    let at = col + i as u32;
                    spans.push(Span {
                        line: *line,
                        col: at,
                        end_line: *line,
                        end_col: at + name.len() as u32,
                    });
                }
            }
        }
        (spans, ambiguous)
    }

    // ---- module and items ----

    fn module(&mut self, header: Vec<String>) -> Module {
        let mut m = Module {
            header,
            attrs: Vec::new(),
            doc: None,
            items: Vec::new(),
            reexports: Vec::new(),
        };
        while self.is_op("@@") {
            let at = self.span();
            self.bump();
            match self.decorator_rest(at) {
                Ok(d) => m.attrs.push(d),
                Err(e) => self.recover(e),
            }
        }
        if let Tok::Str { value, .. } = self.tok()
            && matches!(self.tok_at(1), Tok::Newline)
        {
            m.doc = Some(written_doc(value.clone(), self.span()));
            self.bump();
            self.bump();
        }
        while !matches!(self.tok(), Tok::Eof) {
            if matches!(self.tok(), Tok::Newline | Tok::Dedent | Tok::Indent) {
                self.bump();
                continue;
            }
            let from = self.pos;
            self.top(&mut m);
            self.tops.push((from, self.pos));
        }
        if !self.strict {
            self.sums_from_aliases(&mut m);
        }
        m
    }

    /// One top-level construct of the module loop.
    fn top(&mut self, m: &mut Module) {
        if self.is_kw("import") || (self.is_kw("from") && self.toks[self.pos].line_start) {
            let sp = self.span();
            self.note("N01", sp, yan_diag::message("N01", &[]));
            self.skip_line();
            return;
        }
        if !self.strict
            && self.at_loose_ex()
            && let Some(ItemKind::Func(FuncDef {
                body: Some(body), ..
            })) = m.items.last_mut().map(|it| &mut it.kind)
        {
            let sp = self.span();
            match self.contract() {
                Ok(c) => {
                    self.note("N32", sp, yan_diag::message("N32", &[]));
                    body.contracts.push(c);
                }
                Err(e) => self.recover(e),
            }
            return;
        }
        if self.is_kw("pub") && matches!(self.tok_at(1), Tok::Name(n) if n == "use") {
            match self.reexport() {
                Ok(r) => m.reexports.push(r),
                Err(e) => self.recover(e),
            }
            return;
        }
        match self.item() {
            Ok(it) => m.items.push(it),
            Err(e) => self.recover(e),
        }
        m.items.append(&mut self.lifted);
    }

    /// N13 and N24: `type S = A | B` over undeclared names, or over classes used nowhere else,
    /// declares the inline variants of a sum (R423).
    fn sums_from_aliases(&mut self, m: &mut Module) {
        let mut removed = Vec::new();
        for i in 0..m.items.len() {
            let ItemKind::Type(td) = &m.items[i].kind else {
                continue;
            };
            let TypeRhs::Alias(alts) = &td.rhs else {
                continue;
            };
            // `type X = A` is an alias: nothing in it suggests a sum.
            if alts.len() < 2 {
                continue;
            }
            let mut names = Vec::new();
            for t in alts {
                match t {
                    Type::Named { path, args } if path.len() == 1 && args.is_empty() => {
                        names.push(path[0].clone());
                    }
                    _ => {
                        names.clear();
                        break;
                    }
                }
            }
            if names.len() != alts.len() || !names.iter().all(|n| is_type_name(n)) {
                continue;
            }
            let record_at = |n: &str| {
                m.items
                    .iter()
                    .position(|it| matches!(&it.kind, ItemKind::Record(r) if r.name == n))
            };
            let declared = |n: &str| m.items.iter().any(|it| it.kind.name() == n);
            let mut variants = Vec::new();
            let mut classes = Vec::new();
            let mut ok = true;
            for n in &names {
                if let Some(at) = record_at(n) {
                    let ItemKind::Record(r) = &m.items[at].kind else {
                        unreachable!("record_at found a record")
                    };
                    let rest = format!("{:?}", (&m.items[..at], &m.items[at + 1..]));
                    let used = rest.matches(&format!("Named {{ path: [{n:?}]")).count();
                    let in_alts = names.iter().filter(|x| *x == n).count();
                    if !r.tparams.is_empty() || used != in_alts || in_alts != 1 {
                        ok = false;
                        break;
                    }
                    classes.push(at);
                    variants.push(Variant {
                        decorators: Vec::new(),
                        name: n.clone(),
                        name_span: m.items[at].name_span,
                        fields: r.fields.clone(),
                    });
                } else if !declared(n) && type_row(n, Surface::Yag).is_none() {
                    variants.push(Variant {
                        decorators: Vec::new(),
                        name: n.clone(),
                        name_span: m.items[i].name_span,
                        fields: Vec::new(),
                    });
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let span = m.items[i].span;
            let code = if classes.is_empty() { "N13" } else { "N24" };
            self.note(code, span, yan_diag::message(code, &[]));
            let ItemKind::Type(td) = &mut m.items[i].kind else {
                unreachable!("checked above")
            };
            td.rhs = TypeRhs::Sum(variants);
            removed.extend(classes);
        }
        removed.sort_unstable();
        for at in removed.into_iter().rev() {
            m.items.remove(at);
        }
    }

    /// An `ex` line at the left margin, where an item should start (N32).
    fn at_loose_ex(&self) -> bool {
        self.toks[self.pos].line_start
            && self.toks[self.pos].span.col == 1
            && self.soft("ex")
            && matches!(
                self.tok_at(1),
                Tok::Name(_)
                    | Tok::Int(_)
                    | Tok::Float(_)
                    | Tok::Str { .. }
                    | Tok::Op("-" | "[" | "(")
            )
    }

    fn recover(&mut self, e: PErr) {
        self.error(e.code, e.span, e.message);
        self.bump();
        while !matches!(self.tok(), Tok::Eof) {
            let t = &self.toks[self.pos];
            if t.line_start
                && t.span.col == 1
                && !matches!(t.tok, Tok::Dedent | Tok::Indent | Tok::Newline)
            {
                break;
            }
            self.bump();
        }
    }

    fn skip_line(&mut self) {
        while !matches!(self.tok(), Tok::Newline | Tok::Eof) {
            self.bump();
        }
        self.bump();
    }

    /// Skip one statement, including the block a compound header opens.
    fn skip_stmt(&mut self) {
        self.skip_line();
        if matches!(self.tok(), Tok::Indent) {
            let mut depth = 0;
            loop {
                match self.take() {
                    Tok::Indent => depth += 1,
                    Tok::Dedent => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    Tok::Eof => break,
                    _ => {}
                }
            }
        }
    }

    fn decorator_rest(&mut self, at: Span) -> P<Decorator> {
        let path = self.path()?;
        let args = if self.is_op("(") {
            Some(self.args()?)
        } else {
            None
        };
        let span = Span {
            end_line: self.span().line,
            end_col: self.span().col,
            ..at
        };
        self.expect_newline()?;
        Ok(Decorator { path, args, span })
    }

    /// `pub use path.item as name` (RFC 0084 D5), one name per line, no globs.
    fn reexport(&mut self) -> P<Reexport> {
        let span = self.span();
        self.bump();
        self.bump();
        let path = self.path()?;
        let name = if self.eat_kw("as") {
            self.name()?
        } else {
            path[path.len() - 1].clone()
        };
        self.expect_newline()?;
        Ok(Reexport { name, path, span })
    }

    fn item(&mut self) -> P<Item> {
        self.node(Kind::Item, Self::item_)
    }

    fn item_(&mut self) -> P<Item> {
        let mut decorators = Vec::new();
        while self.is_op("@") {
            let at = self.span();
            self.bump();
            let d = self.decorator_rest(at)?;
            if !self.strict
                && self.is_kw("class")
                && matches!(d.path.last(), Some(n) if n == "dataclass")
            {
                self.note("N08", at, yan_diag::message("N08", &[]));
                continue;
            }
            decorators.push(d);
        }
        let span = self.span();
        let vis = if self.eat_kw("pub") {
            Vis::Pub
        } else if self.is_kw("pkg") && matches!(self.tok_at(1), Tok::Name(_)) {
            self.bump();
            Vis::Pkg
        } else {
            Vis::Private
        };
        let name_at = |p: &Self| p.toks[(p.pos + 1).min(p.toks.len() - 1)].span;
        let (kind, name_span) = if self.is_kw("def") {
            self.bump();
            let f = self.funcdef_rest(false)?;
            let ns = f.name_span;
            (ItemKind::Func(f), ns)
        } else if self.is_kw("class") {
            let ns = name_at(self);
            self.bump();
            let r = self.class_rest(vis)?;
            self.declared_type_name("class", &r.name, ns);
            (ItemKind::Record(r), ns)
        } else if self.soft("type") && matches!(self.tok_at(1), Tok::Name(n) if is_type_name(n)) {
            let ns = name_at(self);
            self.bump();
            (ItemKind::Type(self.typedef_rest()?), ns)
        } else if self.soft("trait") && matches!(self.tok_at(1), Tok::Name(_)) {
            let ns = name_at(self);
            self.bump();
            let t = self.trait_rest()?;
            self.declared_type_name("trait", &t.name, ns);
            (ItemKind::Trait(t), ns)
        } else if self.soft("impl")
            && (matches!(self.tok_at(1), Tok::Name(_))
                || self.is_op_at(1, "[")
                    && matches!(self.tok_at(2), Tok::Name(n) if is_type_name(n)))
        {
            self.bump();
            (ItemKind::Impl(self.impl_rest()?), span)
        } else if self.soft("lemma") && matches!(self.tok_at(1), Tok::Name(_)) {
            self.bump();
            let f = self.funcdef_rest(true)?;
            let ns = f.name_span;
            (ItemKind::Lemma(f), ns)
        } else if !self.strict
            && matches!(self.tok(), Tok::Name(n) if is_type_name(n) && n.contains(|c: char| c.is_ascii_lowercase()))
            && self.is_op_at(1, "=")
            && matches!(self.tok_at(2), Tok::Name(_))
        {
            let ns = self.span();
            self.note("N20", ns, yan_diag::message("N20.alias", &[]));
            (ItemKind::Type(self.typedef_rest()?), ns)
        } else if matches!(self.tok(), Tok::Name(_)) && self.is_op_at(1, ":") {
            let ns = self.span();
            let name = self.name()?;
            self.expect_op(":")?;
            let ty = self.ty()?;
            self.expect_op("=")?;
            let value = self.expr()?;
            self.expect_newline()?;
            (ItemKind::Const { name, ty, value }, ns)
        } else {
            return self.unexpected(&yan_diag::message("parse.item", &[]));
        };
        Ok(Item {
            decorators,
            vis,
            kind,
            span,
            name_span,
        })
    }

    /// 13.2 declares a class or trait by a `TYPENAME`, which 13.1 shapes as PascalCase, so a
    /// name that does not start with a capital is the token the grammar does not expect there
    /// (E100), as Yan's reader reports `type u128 = ...`. Every built-in type word that 13.2's
    /// `base` and `scalar` spell in lowercase, every name 16.3 respells and every Yan Core
    /// spelling of a scalar (`uint128`, `int`, `str`, `u128`) is such a name, so a module's own
    /// type never takes a built-in's name, which in a type is always the built-in (R460, #4190).
    /// The parse goes on, so later items are still read. Consecutive capitals are `check_names`'s.
    fn declared_type_name(&mut self, what: &str, name: &str, at: Span) {
        if is_type_name(name) {
            return;
        }
        let built_in = matches!(name, "bool" | "char" | "tuple" | "int64" | "float64")
            || [Surface::Yag, Surface::Yir, Surface::Yn]
                .into_iter()
                .any(|s| type_row(name, s).is_some());
        let message = if built_in {
            yan_diag::message("E100.built_in_type", &[("n", name), ("what", what)])
        } else {
            let found = yan_diag::message("parse.quoted", &[("text", name)]);
            let wanted = yan_diag::message("parse.type_name", &[]);
            yan_diag::message("E100.unexpected", &[("found", &found), ("wanted", &wanted)])
        };
        self.error("E100", at, message);
    }

    /// After `def` or `lemma`.
    fn funcdef_rest(&mut self, lemma: bool) -> P<FuncDef> {
        let name_span = self.span();
        let name = self.name()?;
        let tparams = self.tparams()?;
        let params = self.params()?;
        let ret = if !lemma && self.eat_op("->") {
            Some(self.rettype()?)
        } else {
            None
        };
        let uses = if !lemma && self.soft("uses") {
            Some(self.uses()?)
        } else {
            None
        };
        self.expect_op(":")?;
        let body = if self.is_op("...") {
            self.bump();
            self.expect_newline()?;
            None
        } else {
            let fails = ret.as_ref().is_some_and(|r| !r.fail.is_empty());
            let outer = std::mem::replace(
                &mut self.clause_params,
                params
                    .iter()
                    .filter_map(|p| match p {
                        Param::Value { name, .. } => Some(name.clone()),
                        _ => None,
                    })
                    .collect(),
            );
            let b = self.fbody();
            self.clause_params = outer;
            let mut b = b?;
            if fails && !self.strict {
                self.normalize_returns(&mut b.stmts);
            }
            Some(b)
        };
        Ok(FuncDef {
            unsafe_at: None,
            name,
            name_span,
            tparams,
            params,
            ret,
            uses,
            body,
            infer_fail: false,
        })
    }

    /// N26: `return Ok(v)` and `return Err(e)` in a `T fail E` function.
    fn normalize_returns(&mut self, stmts: &mut [Stmt]) {
        for s in stmts {
            match &mut s.kind {
                StmtKind::Return(Some(e)) => {
                    if let ExprKind::Call(f, args) = &e.kind
                        && let ExprKind::Name(n) = &f.kind
                        && (n == "Ok" || n == "Err")
                        && args.len() == 1
                        && args[0].name.is_none()
                        && let ArgKind::Expr(v) = &args[0].kind
                    {
                        let ok = n == "Ok";
                        let v = v.clone();
                        self.note(
                            "N26",
                            s.span,
                            yan_diag::message(
                                "N26",
                                &[("constructor", if ok { "Ok" } else { "Err" })],
                            ),
                        );
                        s.kind = if ok {
                            StmtKind::Return(Some(v))
                        } else {
                            StmtKind::Fail(v)
                        };
                    }
                }
                StmtKind::If { arms, els } => {
                    for (_, b) in arms.iter_mut() {
                        self.normalize_returns(&mut b.stmts);
                    }
                    if let Some(b) = els {
                        self.normalize_returns(&mut b.stmts);
                    }
                }
                StmtKind::While { body, .. } | StmtKind::For { body, .. } => {
                    self.normalize_returns(body)
                }
                StmtKind::Match { cases, .. } => {
                    for c in cases {
                        self.normalize_returns(&mut c.body_mut().stmts);
                    }
                }
                StmtKind::With { body, .. } => self.normalize_returns(&mut body.stmts),
                _ => {}
            }
        }
    }

    fn rettype(&mut self) -> P<RetType> {
        let mut r = RetType {
            ty: None,
            fail: Vec::new(),
            from: Vec::new(),
        };
        if self.eat_kw("fail") {
            r.fail = self.errtype()?;
        } else {
            let at = self.span();
            let ty = self.ty()?;
            match ty {
                Type::Named { path, args }
                    if path == ["Result"] && args.len() == 2 && !self.strict =>
                {
                    self.note("N23", at, yan_diag::message("N23", &[]));
                    r.ty = match &args[0] {
                        TArg::Type(Type::None) => None,
                        TArg::Type(t) => Some(t.clone()),
                        _ => None,
                    };
                    r.fail = match &args[1] {
                        TArg::Type(t @ Type::Named { .. }) => vec![t.clone()],
                        TArg::Text(t) => t
                            .split(" | ")
                            .map(|p| {
                                let mut path = p.split('.').map(str::to_owned).collect();
                                self.builtin(&mut path, 0, at);
                                Type::Named {
                                    path,
                                    args: Vec::new(),
                                }
                            })
                            .collect(),
                        _ => Vec::new(),
                    };
                }
                Type::None => {}
                ty => r.ty = Some(ty),
            }
            if self.eat_kw("fail") {
                r.fail = self.errtype()?;
            }
        }
        if self.eat_kw("from") {
            r.from.push(self.name()?);
            while self.eat_op(",") {
                r.from.push(self.name()?);
            }
        }
        Ok(r)
    }

    fn errtype(&mut self) -> P<Vec<Type>> {
        let mut out = Vec::new();
        loop {
            out.push(self.ty()?);
            if !self.eat_op("|") {
                return Ok(out);
            }
        }
    }

    fn uses(&mut self) -> P<Uses> {
        self.expect_kw("uses")?;
        if self.eat_kw("none") {
            return Ok(Uses::None);
        }
        Ok(Uses::Caps(self.caprefs()?))
    }

    fn caprefs(&mut self) -> P<Vec<CapRef>> {
        let mut out = Vec::new();
        loop {
            let path = self.path()?;
            let alias = if self.eat_kw("as") {
                Some(self.name()?)
            } else {
                None
            };
            out.push(CapRef { path, alias });
            if !self.eat_op(",") {
                return Ok(out);
            }
        }
    }

    fn tparams(&mut self) -> P<Vec<TParam>> {
        let mut out = Vec::new();
        if !self.eat_op("[") {
            return Ok(out);
        }
        loop {
            let name = self.name()?;
            if is_type_name(&name) {
                let mut bounds = Vec::new();
                if self.eat_op(":") {
                    loop {
                        bounds.push(if self.eat_kw("Nat") {
                            Bound::Nat
                        } else {
                            let path = self.path()?;
                            let args = if self.eat_op("[") {
                                self.types_until("]")?
                            } else {
                                Vec::new()
                            };
                            Bound::Path { path, args }
                        });
                        if !self.eat_op("+") {
                            break;
                        }
                    }
                }
                out.push(TParam::Type { name, bounds });
            } else {
                self.expect_op(":")?;
                out.push(TParam::Value {
                    name,
                    ty: self.ty()?,
                });
            }
            if !self.eat_op(",") {
                break;
            }
        }
        self.expect_op("]")?;
        Ok(out)
    }

    fn types_until(&mut self, close: &str) -> P<Vec<Type>> {
        let mut out = Vec::new();
        while !self.is_op(close) {
            out.push(self.ty()?);
            if !self.eat_op(",") {
                break;
            }
        }
        self.expect_op(close)?;
        Ok(out)
    }

    fn params(&mut self) -> P<Vec<Param>> {
        self.node(Kind::Params, Self::params_)
    }

    fn params_(&mut self) -> P<Vec<Param>> {
        self.expect_op("(")?;
        let mut out = Vec::new();
        while !self.is_op(")") {
            // At most one `/` and one `**`, in that order (13.2, R428).
            let slash = out.iter().any(|p| matches!(p, Param::Slash));
            let pack = out.iter().any(|p| matches!(p, Param::Pack { .. }));
            let wrong = match self.tok() {
                Tok::Op("/") if slash => Some("E100.params_slash"),
                Tok::Op("/") if pack => Some("E100.params_order"),
                Tok::Op("**") if pack => Some("E100.params_pack"),
                _ => None,
            };
            if let Some(key) = wrong {
                self.error("E100", self.span(), yan_diag::message(key, &[]));
            }
            if self.eat_op("/") {
                out.push(Param::Slash);
            } else if self.eat_op("**") {
                let name = self.name()?;
                self.expect_op(":")?;
                out.push(Param::Pack {
                    name,
                    ty: self.ty()?,
                });
            } else {
                let conv = if matches!(self.tok_at(1), Tok::Name(_)) {
                    match self.tok() {
                        Tok::Name(n) if n == "var" => Some(Conv::Var),
                        Tok::Name(n) if n == "take" => Some(Conv::Take),
                        Tok::Name(n) if n == "ghost" => Some(Conv::Ghost),
                        _ => None,
                    }
                } else {
                    None
                };
                if conv.is_some() {
                    self.bump();
                }
                let span = self.span();
                let name = if self.eat_kw("_") {
                    "_".to_owned()
                } else {
                    self.name()?
                };
                if out.is_empty()
                    && name == "self"
                    && !self.is_op(":")
                    && let Some(ty) = self.self_ty.clone()
                {
                    out.push(Param::Value {
                        conv,
                        name,
                        span,
                        ty,
                        default: None,
                    });
                    if !self.eat_op(",") {
                        break;
                    }
                    continue;
                }
                if !self.is_op(":") {
                    return Err(PErr {
                        code: "E240",
                        span,
                        message: yan_diag::message("E240.name", &[("name", &name)]),
                    });
                }
                self.bump();
                let ty = self.ty()?;
                let default = if self.eat_op("=") {
                    Some(self.expr()?)
                } else {
                    None
                };
                out.push(Param::Value {
                    conv,
                    name,
                    span,
                    ty,
                    default,
                });
            }
            if !self.eat_op(",") {
                break;
            }
        }
        self.expect_op(")")?;
        Ok(out)
    }

    /// `case` arms up to and including the closing dedent.
    fn case_arms(&mut self) -> P<Vec<Case>> {
        let mut cases = Vec::new();
        while self.eat_kw("case") {
            let span = self.span();
            let pat = self.pattern()?;
            let guard = if self.eat_kw("if") {
                Some(self.expr()?)
            } else {
                None
            };
            cases.push(Case {
                pat,
                span,
                guard,
                body: self.colon_block()?.into(),
            });
        }
        if !matches!(self.tok(), Tok::Dedent) {
            return self.unexpected(&yan_diag::message("parse.case", &[]));
        }
        self.bump();
        Ok(cases)
    }

    fn fbody(&mut self) -> P<Body> {
        self.node(Kind::Body, Self::fbody_)
    }

    fn fbody_(&mut self) -> P<Body> {
        self.expect_newline_then_indent()?;
        let doc = self.docstring();
        let mut contracts = Vec::new();
        while CONTRACT_WORDS
            .iter()
            .any(|w| self.soft(w) && (*w != "cost" || self.cost_bound_at(1)))
        {
            contracts.push(self.contract()?);
        }
        let stmts = if !self.strict && self.is_kw("case") && !self.clause_params.is_empty() {
            let span = self.span();
            let cases = self.case_arms()?;
            self.note("N29", span, yan_diag::message("N29", &[]));
            let mut names: Vec<Expr> = self
                .clause_params
                .iter()
                .map(|n| Expr {
                    kind: ExprKind::Name(n.clone()),
                    span,
                    paren: false,
                })
                .collect();
            let scrutinee = if names.len() == 1 {
                names.remove(0)
            } else {
                Expr {
                    kind: ExprKind::Tuple(names),
                    span,
                    paren: false,
                }
            };
            vec![Stmt {
                kind: StmtKind::Match { scrutinee, cases },
                span,
            }]
        } else {
            self.stmts_until_dedent()?
        };
        Ok(Body {
            doc,
            contracts,
            stmts,
        })
    }

    fn docstring(&mut self) -> Option<yan_hir::doc::Doc> {
        if let Tok::Str { value, prefix, .. } = self.tok()
            && prefix.is_empty()
            && matches!(self.tok_at(1), Tok::Newline)
        {
            let d = written_doc(value.clone(), self.span());
            self.bump();
            self.bump();
            return Some(d);
        }
        None
    }

    fn contract(&mut self) -> P<Contract> {
        let Tok::Name(w) = self.take() else {
            unreachable!("caller checked a contract word")
        };
        if w == "cost" {
            return self.cost();
        }
        let e = self.expr()?;
        let c = match w.as_str() {
            "pre" => Contract::Pre(e),
            "post" => Contract::Post(e),
            "decreases" => Contract::Decreases(e),
            _ => {
                let panics = self.ex_panics()?;
                let mut with = Vec::new();
                if self.eat_kw("with") {
                    loop {
                        let n = self.name()?;
                        self.expect_op("=")?;
                        with.push((n, self.expr()?));
                        if !self.eat_op(",") {
                            break;
                        }
                    }
                }
                if matches!(self.tok(), Tok::Name(n) if n == "fail" || n == "raises")
                    || matches!(self.tok(), Tok::Op(o) if *o == "->")
                {
                    return self.unexpected(&yan_diag::message(
                        "parse.end_of_line_ex_states_failure",
                        &[],
                    ));
                }
                Contract::Ex {
                    expr: e,
                    with,
                    panics,
                }
            }
        };
        self.expect_newline()?;
        Ok(c)
    }

    /// `panics kind ["text"]` after the expression of an `ex` line (RFC 0128 D1); `panics` is a
    /// soft keyword there, since no expression continues with a bare name.
    fn ex_panics(&mut self) -> P<Option<ExPanics>> {
        if !matches!(self.tok(), Tok::Name(n) if n == "panics") {
            return Ok(None);
        }
        self.bump();
        let span = self.span();
        // `assert` and `unreachable` are reserved words and also panic kinds.
        let kind = match self.tok() {
            Tok::Name(n) if n == "assert" || n == "unreachable" => {
                let n = n.clone();
                self.bump();
                n
            }
            _ => self.name()?,
        };
        let message = match self.tok() {
            Tok::Str { prefix, value, .. } if prefix.is_empty() => {
                let v = value.clone();
                self.bump();
                Some(v)
            }
            _ => None,
        };
        Ok(Some(ExPanics {
            kind,
            span,
            message,
        }))
    }

    fn cost_bound_at(&self, n: usize) -> bool {
        matches!(self.tok_at(n), Tok::Name(w) if w == "steps" || w == "alloc")
    }

    /// `cost steps <= A, alloc <= B`, after the `cost` word.
    fn cost(&mut self) -> P<Contract> {
        let (mut steps, mut alloc) = (None, None);
        loop {
            if !self.cost_bound_at(0) {
                return self.unexpected(&yan_diag::message("parse.steps_or_alloc", &[]));
            }
            let w = self.name()?;
            self.expect_op("<=")?;
            let e = self.expr()?;
            let slot = if w == "steps" { &mut steps } else { &mut alloc };
            if slot.replace(e).is_some() {
                return self.err("E106", yan_diag::message("E106.cost", &[("bound", &w)]));
            }
            if !self.eat_op(",") {
                break;
            }
        }
        self.expect_newline()?;
        Ok(Contract::Cost { steps, alloc })
    }

    fn expect_newline_then_indent(&mut self) -> P<()> {
        if !matches!(self.tok(), Tok::Newline) {
            return self.unexpected(&yan_diag::message("parse.end_of_line", &[]));
        }
        self.bump();
        if !matches!(self.tok(), Tok::Indent) {
            return self.unexpected(&yan_diag::message("parse.indented_block", &[]));
        }
        self.bump();
        Ok(())
    }

    fn stmts_until_dedent(&mut self) -> P<Vec<Stmt>> {
        let mut out = Vec::new();
        while !matches!(self.tok(), Tok::Dedent | Tok::Eof) {
            if let Some(s) = self.stmt()? {
                out.append(&mut self.hoisted);
                out.push(s);
            }
        }
        if matches!(self.tok(), Tok::Dedent) {
            self.bump();
        }
        Ok(out)
    }

    fn class_rest(&mut self, vis: Vis) -> P<Record> {
        let name = self.name()?;
        let tparams = self.tparams()?;
        if !self.strict && self.is_op("(") && self.is_kw_at(1, "Exception") && self.is_op_at(2, ")")
        {
            let at = self.toks[self.pos + 1].span;
            self.note("N20", at, yan_diag::message("N20.exception", &[]));
            self.bump();
            self.bump();
            self.bump();
        }
        self.expect_op(":")?;
        self.expect_newline_then_indent()?;
        let doc = self.docstring();
        let mut fields = Vec::new();
        if self.eat_kw("pass") {
            self.expect_newline()?;
        } else {
            while !matches!(self.tok(), Tok::Dedent | Tok::Eof) {
                if !self.strict && self.is_kw("def") {
                    self.method(&name, &tparams, vis, &mut fields)?;
                    continue;
                }
                if !self.strict
                    && !fields.is_empty()
                    && matches!(self.tok(), Tok::Str { .. })
                    && matches!(self.tok_at(1), Tok::Newline)
                {
                    let at = self.span();
                    self.note("N41", at, yan_diag::message("N41.field", &[]));
                    self.bump();
                    self.bump();
                    continue;
                }
                fields.push(self.field(true)?);
                self.expect_newline()?;
            }
        }
        if matches!(self.tok(), Tok::Dedent) {
            self.bump();
        }
        Ok(Record {
            name,
            tparams,
            doc,
            fields,
            positional: 0,
        })
    }

    /// N09: a method of class `class` becomes a top-level function taking `self: C`.
    fn method(
        &mut self,
        class: &str,
        tparams: &[TParam],
        vis: Vis,
        fields: &mut Vec<Field>,
    ) -> P<()> {
        let span = self.span();
        self.bump();
        let args = tparams
            .iter()
            .map(|t| match t {
                TParam::Type { name, .. } | TParam::Value { name, .. } => TArg::Type(Type::Named {
                    path: vec![name.clone()],
                    args: Vec::new(),
                }),
            })
            .collect();
        self.self_ty = Some(Type::Named {
            path: vec![class.to_owned()],
            args,
        });
        let f = self.funcdef_rest(false);
        self.self_ty = None;
        let mut f = f?;
        if f.name == "__init__"
            && fields.is_empty()
            && let Some(fs) = init_fields(&f)
        {
            self.note("N30", span, yan_diag::message("N30", &[]));
            *fields = fs;
            return Ok(());
        }
        self.note(
            "N09",
            span,
            yan_diag::message("N09", &[("method", &f.name), ("class", class)]),
        );
        f.tparams.splice(0..0, tparams.iter().cloned());
        self.lifted.push(Item {
            decorators: Vec::new(),
            vis,
            span,
            name_span: f.name_span,
            kind: ItemKind::Func(f),
        });
        Ok(())
    }

    /// `declared`: a field of a class, the only place a modifier is written.
    fn field(&mut self, declared: bool) -> P<Field> {
        let named = matches!(self.tok_at(1), Tok::Name(_));
        let vis = if named && self.is_kw("pub") {
            Vis::Pub
        } else if named && self.is_kw("pkg") {
            Vis::Pkg
        } else {
            Vis::Private
        };
        if vis != Vis::Private {
            if !declared {
                return self.unexpected(&yan_diag::message(
                    "parse.field_name_only_field_of_class",
                    &[],
                ));
            }
            self.bump();
        }
        let name = self.name()?;
        self.expect_op(":")?;
        let start = self.span();
        let ty = self.ty()?;
        let ty_span = Span {
            end_line: self.toks[self.pos - 1].span.end_line,
            end_col: self.toks[self.pos - 1].span.end_col,
            ..start
        };
        let default = if self.eat_op("=") {
            Some(self.expr()?)
        } else {
            None
        };
        Ok(Field {
            decorators: Vec::new(),
            vis,
            name,
            ty,
            ty_span,
            default,
        })
    }

    fn typedef_rest(&mut self) -> P<TypeDef> {
        let name = self.name()?;
        let tparams = self.tparams()?;
        self.expect_op("=")?;
        let rhs = if self.soft("uses") {
            self.bump();
            TypeRhs::Caps(self.caprefs()?)
        } else if self.is_kw("newtype") && self.is_op_at(1, "[") {
            self.bump();
            self.bump();
            let t = self.ty()?;
            self.expect_op("]")?;
            TypeRhs::Newtype(t)
        } else if matches!(self.tok(), Tok::Newline) && matches!(self.tok_at(1), Tok::Indent) {
            // Block layout of a sum (R1279): one `| Variant(...)` per line.
            self.expect_newline_then_indent()?;
            let mut variants = Vec::new();
            while !matches!(self.tok(), Tok::Dedent | Tok::Eof) {
                self.expect_op("|")?;
                variants.push(self.variant()?);
                self.expect_newline()?;
            }
            if matches!(self.tok(), Tok::Dedent) {
                self.bump();
            }
            return Ok(TypeDef {
                name,
                tparams,
                rhs: TypeRhs::Sum(variants),
                where_: None,
            });
        } else {
            let mut variants = Vec::new();
            let mut others = Vec::new();
            let mut first_other = None;
            loop {
                if matches!(self.tok(), Tok::Name(n) if is_type_name(n)) && self.is_op_at(1, "(") {
                    variants.push(self.variant()?);
                } else {
                    first_other.get_or_insert(self.span());
                    others.push(self.base_ty()?);
                }
                if !self.eat_op("|") {
                    break;
                }
            }
            match (variants.is_empty(), others.is_empty()) {
                (false, true) => TypeRhs::Sum(variants),
                (true, _) => TypeRhs::Alias(others),
                (false, false) => {
                    let at = first_other.expect("a non-variant alternative was seen");
                    self.error("E232", at, yan_diag::message("E232", &[]));
                    TypeRhs::Sum(variants)
                }
            }
        };
        let where_ = if self.eat_kw("where") {
            let e = self.expr()?;
            if !matches!(rhs, TypeRhs::Newtype(_)) {
                self.error("E147", e.span, yan_diag::message("E147", &[]));
            }
            Some(e)
        } else {
            None
        };
        self.expect_newline()?;
        Ok(TypeDef {
            name,
            tparams,
            rhs,
            where_,
        })
    }

    fn variant(&mut self) -> P<Variant> {
        let name_span = self.span();
        let name = self.name()?;
        self.expect_op("(")?;
        let mut fields = Vec::new();
        while !self.is_op(")") {
            fields.push(self.field(false)?);
            if !self.eat_op(",") {
                break;
            }
        }
        self.expect_op(")")?;
        Ok(Variant {
            decorators: Vec::new(),
            name,
            name_span,
            fields,
        })
    }

    fn trait_rest(&mut self) -> P<Trait> {
        let name = self.name()?;
        let tparams = self.tparams()?;
        let supers = self.supertraits()?;
        self.expect_op(":")?;
        // `...`: a marker trait with no docstring (R1003), as a marker impl is written.
        if self.eat_op("...") {
            self.expect_newline()?;
            return Ok(Trait {
                unsafe_: false,
                name,
                tparams,
                supers,
                doc: None,
                assoc: Vec::new(),
                sigs: Vec::new(),
                derived: None,
            });
        }
        self.expect_newline_then_indent()?;
        let doc = self.docstring();
        let mut assoc = Vec::new();
        while self.is_kw("type")
            && matches!(self.tok_at(1), Tok::Name(_))
            && matches!(self.tok_at(2), Tok::Newline)
        {
            self.bump();
            assoc.push(self.name()?);
            self.expect_newline()?;
        }
        let mut sigs = Vec::new();
        while !matches!(self.tok(), Tok::Dedent | Tok::Eof) {
            let mut decs = Vec::new();
            loop {
                let at = self.span();
                if !self.eat_op("@") {
                    break;
                }
                decs.push(self.decorator_rest(at)?);
            }
            self.expect_kw("def")?;
            sigs.push((decs, self.funcdef_rest(false)?));
        }
        if matches!(self.tok(), Tok::Dedent) {
            self.bump();
        }
        Ok(Trait {
            unsafe_: false,
            name,
            tparams,
            supers,
            doc,
            assoc,
            sigs,
            derived: None,
        })
    }

    /// The supertraits of a trait, Python's class bases: `(Eq, Into[str])`, at least one, each a
    /// trait at its arguments as a bound is (13.2, 10.2).
    fn supertraits(&mut self) -> P<Vec<Bound>> {
        let mut out = Vec::new();
        if !self.eat_op("(") {
            return Ok(out);
        }
        loop {
            let path = self.path()?;
            let args = if self.eat_op("[") {
                self.types_until("]")?
            } else {
                Vec::new()
            };
            out.push(Bound::Path { path, args });
            if !self.eat_op(",") {
                break;
            }
        }
        self.expect_op(")")?;
        Ok(out)
    }

    fn impl_rest(&mut self) -> P<Impl> {
        let tparams = self.tparams()?;
        let trait_ = self.path()?;
        let args = if self.eat_op("[") {
            self.types_until("]")?
        } else {
            Vec::new()
        };
        self.expect_kw("for")?;
        let for_ty = self.ty()?;
        self.expect_op(":")?;
        if self.eat_op("...") {
            self.expect_newline()?;
            return Ok(Impl {
                unsafe_: false,
                tparams,
                trait_,
                args,
                for_ty,
                assoc: Vec::new(),
                fns: Vec::new(),
                subs: Vec::new(),
            });
        }
        self.expect_newline_then_indent()?;
        let mut assoc = Vec::new();
        while self.is_kw("type") && matches!(self.tok_at(1), Tok::Name(_)) && self.is_op_at(2, "=")
        {
            self.bump();
            let n = self.name()?;
            self.bump();
            assoc.push((n, self.ty()?));
            self.expect_newline()?;
        }
        let mut fns = Vec::new();
        while !matches!(self.tok(), Tok::Dedent | Tok::Eof) {
            let mut decs = Vec::new();
            loop {
                let at = self.span();
                if !self.eat_op("@") {
                    break;
                }
                decs.push(self.decorator_rest(at)?);
            }
            self.expect_kw("def")?;
            fns.push((decs, self.funcdef_rest(false)?));
        }
        if matches!(self.tok(), Tok::Dedent) {
            self.bump();
        }
        Ok(Impl {
            unsafe_: false,
            tparams,
            trait_,
            args,
            for_ty,
            assoc,
            fns,
            subs: Vec::new(),
        })
    }

    // ---- types ----

    fn ty(&mut self) -> P<Type> {
        self.nested(|p| p.node(Kind::Type, Self::ty_))
    }

    fn ty_(&mut self) -> P<Type> {
        let at = self.span();
        let base = self.base_ty()?;
        if self.is_op("|") && self.is_kw_at(1, "None") {
            self.bump();
            self.bump();
            if self.is_op("|") && self.is_kw_at(1, "None") {
                self.bump();
                let end = self.span();
                self.bump();
                let span = Span {
                    end_line: end.end_line,
                    end_col: end.end_col,
                    ..at
                };
                self.error(
                    "E276",
                    span,
                    yan_diag::message("E276", &[("inner", &crate::printer::ty(&base))]),
                );
                return Ok(option(option(base)));
            }
            return Ok(option(base));
        }
        Ok(base)
    }

    fn base_ty(&mut self) -> P<Type> {
        let at = self.span();
        if self.eat_kw("None") {
            return Ok(Type::None);
        }
        if !self.strict
            && let Tok::Str { prefix, value, .. } = self.tok()
            && prefix.is_empty()
            && !value.is_empty()
            && value.split('.').all(|n| {
                n.starts_with(|c: char| c.is_alphabetic() || c == '_')
                    && n.chars().all(|c| c.is_alphanumeric() || c == '_')
            })
        {
            let path = value.split('.').map(str::to_owned).collect();
            self.note("N19", at, yan_diag::message("N19", &[]));
            self.bump();
            return Ok(Type::Named {
                path,
                args: Vec::new(),
            });
        }
        // `par`, `once` or `par once` before `Callable` (R436, R815).
        let par = self.is_kw("par")
            && (self.is_kw_at(1, "Callable")
                || self.is_kw_at(1, "once") && self.is_kw_at(2, "Callable"));
        if par {
            self.bump();
        }
        let once = self.is_kw("once") && self.is_kw_at(1, "Callable");
        if once {
            self.bump();
        }
        if self.is_kw("Callable") && self.is_op_at(1, "[") {
            self.bump();
            self.bump();
            self.expect_op("[")?;
            let params = self.types_until("]")?;
            self.expect_op(",")?;
            let ret = Box::new(self.ty()?);
            let (mut fail, mut uses) = (Vec::new(), Vec::new());
            while self.eat_op(",") {
                if self.eat_kw("fail") {
                    self.expect_op("(")?;
                    fail = self.errtype()?;
                    self.expect_op(")")?;
                } else {
                    self.expect_kw("uses")?;
                    self.expect_op("(")?;
                    uses.push(self.name()?);
                    while self.eat_op(",") {
                        uses.push(self.name()?);
                    }
                    self.expect_op(")")?;
                }
            }
            self.expect_op("]")?;
            return Ok(Type::Callable {
                par,
                once,
                params,
                ret,
                fail,
                uses,
            });
        }
        let mut path = self.path()?;
        if self.is_op("(") {
            let args = self.args()?;
            return Ok(Type::Call { path, args });
        }
        let mut args = Vec::new();
        if self.eat_op("[") {
            while !self.is_op("]") {
                args.push(self.targ()?);
                if !self.eat_op(",") {
                    break;
                }
            }
            self.expect_op("]")?;
        }
        if !self.strict {
            let rename = match path.as_slice() {
                [n] if n == "int64" => Some(("N27", "int")),
                [n] if n == "float64" => Some(("N27", "float")),
                [n] if n == "List" => Some(("N04", "list")),
                [n] if n == "Dict" => Some(("N04", "dict")),
                [n] if n == "Set" => Some(("N04", "set")),
                [n] if n == "Tuple" => Some(("N04", "tuple")),
                [n] if n == "Optional" && args.len() == 1 => Some(("N04", "")),
                _ => None,
            };
            if let Some((code, to)) = rename {
                self.note(
                    code,
                    at,
                    yan_diag::message(code, &[("path", &path.join("."))]),
                );
                if to.is_empty() {
                    let TArg::Type(t) = args.remove(0) else {
                        return Ok(Type::Named { path, args });
                    };
                    return Ok(option(t));
                }
                path = vec![to.to_owned()];
            }
        }
        self.builtin(&mut path, args.len(), at);
        Ok(Type::Named { path, args })
    }

    /// Respells a built-in type name as HIR does, in Yan (16.3).
    fn builtin(&mut self, path: &mut Path, arity: usize, at: Span) {
        let [n] = path.as_slice() else {
            return;
        };
        let yan = match n.as_str() {
            "int64" => Some("i64"),
            "float64" => Some("f64"),
            n => type_row(n, Surface::Yag)
                .filter(|r| r.arity == arity)
                .map(|r| r.yir),
        };
        if let Some(y) = yan {
            *path = vec![y.to_owned()];
        } else if n == "Option" || TYPES.iter().any(|r| r.yir == n && r.yag != n) {
            // Yan Core's own spelling would otherwise pass for Yan Agent's.
            self.error("E200", at, yan_diag::message("E200.type", &[("name", n)]));
        }
    }

    fn targ(&mut self) -> P<TArg> {
        if let Tok::Int(s) = self.tok() {
            let s = s.clone();
            self.bump();
            return Ok(TArg::Int(s));
        }
        let t = self.ty()?;
        if self.is_op("|") || self.is_op("*") || self.is_op("/") || self.is_op("**") {
            let mut text = crate::printer::ty(&t);
            while let Tok::Op(o @ ("|" | "*" | "/" | "**")) = self.tok() {
                let o = *o;
                self.bump();
                let rhs = match self.take() {
                    Tok::Name(n) => n,
                    Tok::Int(n) => n,
                    _ => return self.unexpected(&yan_diag::message("parse.name", &[])),
                };
                if o == "**" {
                    text.push_str(&format!("**{rhs}"));
                } else {
                    text.push_str(&format!(" {o} {rhs}"));
                }
                while self.is_op(".") {
                    self.bump();
                    text.push('.');
                    text.push_str(&self.name()?);
                }
            }
            return Ok(TArg::Text(text));
        }
        Ok(TArg::Type(t))
    }

    // ---- statements ----

    fn block(&mut self) -> P<Block> {
        self.node(Kind::Body, Self::block_)
    }

    fn block_(&mut self) -> P<Block> {
        if matches!(self.tok(), Tok::Newline) {
            self.expect_newline_then_indent()?;
            return Ok(Block {
                inline: false,
                stmts: self.stmts_until_dedent()?,
            });
        }
        let s = self.simple_stmt()?;
        self.expect_newline()?;
        let mut stmts = std::mem::take(&mut self.hoisted);
        stmts.push(s);
        Ok(Block {
            inline: true,
            stmts,
        })
    }

    fn lbody(&mut self) -> P<(Vec<LoopContract>, Vec<Stmt>)> {
        self.expect_newline_then_indent()?;
        let mut cs = Vec::new();
        loop {
            if self.soft("invariant") {
                self.bump();
                cs.push(LoopContract::Invariant(self.expr()?));
            } else if self.soft("decreases") {
                self.bump();
                cs.push(LoopContract::Decreases(self.expr()?));
            } else {
                break;
            }
            self.expect_newline()?;
        }
        Ok((cs, self.stmts_until_dedent()?))
    }

    fn target(&mut self) -> P<Vec<Name>> {
        let mut out = Vec::new();
        loop {
            out.push(if self.eat_kw("_") {
                "_".to_owned()
            } else {
                self.name()?
            });
            if !self.eat_op(",") {
                return Ok(out);
            }
        }
    }

    /// One statement, or `None` for a rejected one that was reported and skipped.
    fn stmt(&mut self) -> P<Option<Stmt>> {
        self.nested(|p| p.node(Kind::Stmt, Self::stmt_))
    }

    fn stmt_(&mut self) -> P<Option<Stmt>> {
        let span = self.span();
        let word = match self.tok() {
            Tok::Name(n) => n.clone(),
            _ => String::new(),
        };
        if REJECTED_E120.contains(&word.as_str()) {
            self.error("E120", span, yan_diag::message("E120", &[("word", &word)]));
            self.skip_stmt();
            while ["except", "finally", "else"].iter().any(|w| self.is_kw(w)) {
                self.skip_stmt();
            }
            return Ok(None);
        }
        if REJECTED_E121.contains(&word.as_str()) {
            self.error("E121", span, yan_diag::message("E121", &[("word", &word)]));
            self.skip_stmt();
            return Ok(None);
        }
        if CONTRACT_WORDS.contains(&word.as_str())
            && matches!(
                self.tok_at(1),
                Tok::Name(_) | Tok::Int(_) | Tok::Float(_) | Tok::Str { .. } | Tok::Op("-" | "[")
            )
        {
            self.error(
                "E106",
                span,
                yan_diag::message("E106.contract", &[("word", &word)]),
            );
            self.skip_stmt();
            return Ok(None);
        }
        let kind = match word.as_str() {
            "if" => {
                self.bump();
                let mut arms = vec![(self.expr()?, self.colon_block()?)];
                let mut els = None;
                loop {
                    if self.eat_kw("elif") {
                        arms.push((self.expr()?, self.colon_block()?));
                    } else if self.eat_kw("else") {
                        els = Some(self.colon_block()?);
                        break;
                    } else {
                        break;
                    }
                }
                StmtKind::If { arms, els }
            }
            "while" => {
                self.bump();
                let cond = self.expr()?;
                self.expect_op(":")?;
                let (contracts, body) = self.lbody()?;
                StmtKind::While {
                    label: None,
                    cond,
                    contracts,
                    body,
                }
            }
            "for" => {
                self.bump();
                let target = self.target()?;
                self.expect_kw("in")?;
                let iter = self.expr()?;
                self.expect_op(":")?;
                let (contracts, body) = self.lbody()?;
                StmtKind::For {
                    label: None,
                    target,
                    iter,
                    contracts,
                    body,
                }
            }
            "match"
                if self.soft("match")
                    && (!self.is_op_at(1, "(") || self.paren_then_colon(1))
                    && !self.is_op_at(1, ".") =>
            {
                self.bump();
                let scrutinee = self.expr()?;
                self.expect_op(":")?;
                self.expect_newline_then_indent()?;
                let cases = self.case_arms()?;
                StmtKind::Match { scrutinee, cases }
            }
            "with" => {
                self.bump();
                let kind =
                    if (self.is_kw("deadline") || self.is_kw("timeout") || self.is_kw("shield"))
                        && self.is_op_at(1, "(")
                    {
                        let deadline = self.is_kw("deadline");
                        let shield = self.is_kw("shield");
                        self.bump();
                        self.bump();
                        let e = self.expr()?;
                        self.expect_op(")")?;
                        if deadline {
                            WithKind::Deadline(e)
                        } else if shield {
                            WithKind::Shield(e)
                        } else {
                            WithKind::Timeout(e)
                        }
                    } else if self.is_kw("supervisor") && self.is_op_at(1, "(") {
                        self.bump();
                        self.bump();
                        let e = self.expr()?;
                        self.expect_op(")")?;
                        WithKind::Supervisor(e)
                    } else if matches!(self.tok(), Tok::Name(_)) && self.is_op_at(1, "=") {
                        let n = self.name()?;
                        self.expect_op("=")?;
                        WithKind::Bind(n, self.expr()?)
                    } else {
                        // `with m.lock() as g:` binds a guard for the block (R1036).
                        let e = self.expr()?;
                        self.expect_kw("as")?;
                        WithKind::Bind(self.name()?, e)
                    };
                StmtKind::With {
                    kind,
                    body: self.colon_block()?,
                }
            }
            "par" if !self.par_expr_follows() => {
                self.bump();
                let concurrent = self.eat_kw("concurrent");
                let limit = if self.eat_op("(") {
                    self.expect_kw("limit")?;
                    self.expect_op("=")?;
                    let e = self.expr()?;
                    self.expect_op(")")?;
                    Some(e)
                } else {
                    None
                };
                let body = if self.eat_kw("for") {
                    let target = self.target()?;
                    self.expect_kw("in")?;
                    let iter = self.expr()?;
                    self.expect_op(":")?;
                    let (contracts, body) = self.lbody()?;
                    ParBody::For {
                        target,
                        iter,
                        contracts,
                        body,
                    }
                } else {
                    self.expect_op(":")?;
                    self.expect_newline_then_indent()?;
                    ParBody::Block(self.stmts_until_dedent()?)
                };
                StmtKind::Par {
                    concurrent,
                    limit,
                    body,
                }
            }
            _ => {
                let s = self.simple_stmt()?;
                self.expect_newline()?;
                return Ok(Some(s));
            }
        };
        Ok(Some(Stmt { kind, span }))
    }

    fn colon_block(&mut self) -> P<Block> {
        self.expect_op(":")?;
        self.block()
    }

    fn par_expr_follows(&self) -> bool {
        let n = if self.is_kw_at(1, "concurrent") { 2 } else { 1 };
        self.is_op_at(n, "[") || self.is_op_at(n, "{")
    }

    fn simple_stmt(&mut self) -> P<Stmt> {
        let outer = std::mem::replace(&mut self.in_simple, true);
        let s = self.simple();
        self.in_simple = outer;
        s
    }

    fn simple(&mut self) -> P<Stmt> {
        let mut span = self.span();
        let word = match self.tok() {
            Tok::Name(n) => n.clone(),
            _ => String::new(),
        };
        let kind = match word.as_str() {
            "return" => {
                self.bump();
                let ends = matches!(self.tok(), Tok::Newline | Tok::Dedent | Tok::Eof);
                StmtKind::Return(if ends { None } else { Some(self.exprs()?) })
            }
            "become" => {
                self.bump();
                StmtKind::Become(self.postfix()?)
            }
            "fail" => {
                self.bump();
                StmtKind::Fail(self.expr()?)
            }
            "break" => {
                self.bump();
                StmtKind::Break
            }
            "continue" => {
                self.bump();
                StmtKind::Continue
            }
            "pass" => {
                self.bump();
                StmtKind::Pass
            }
            "assert" => {
                self.bump();
                StmtKind::Assert(self.expr()?)
            }
            "unreachable" => {
                self.bump();
                StmtKind::Unreachable
            }
            "reveal" if self.soft("reveal") && matches!(self.tok_at(1), Tok::Name(_)) => {
                self.bump();
                StmtKind::Reveal(self.path()?)
            }
            "ghost" if self.soft("ghost") && matches!(self.tok_at(1), Tok::Name(_)) => {
                self.bump();
                let name = if self.eat_kw("_") {
                    "_".to_owned()
                } else {
                    self.name()?
                };
                let ty = if self.eat_op(":") {
                    Some(self.ty()?)
                } else {
                    None
                };
                self.expect_op("=")?;
                StmtKind::Ghost {
                    name,
                    ty,
                    value: self.expr()?,
                }
            }
            "var" | "let"
                if matches!(self.tok_at(1), Tok::Name(_))
                    && (self.is_op_at(2, "=") || self.is_op_at(2, ":")) =>
            {
                self.note("N14", span, yan_diag::message("N14", &[("word", &word)]));
                self.bump();
                return self.simple();
            }
            _ => {
                let target = self.exprs()?;
                if self.eat_op(":") {
                    let ty = self.ty()?;
                    self.expect_op("=")?;
                    StmtKind::Assign {
                        target,
                        ty: Some(ty),
                        value: self.exprs()?,
                    }
                } else if self.eat_op("=") {
                    StmtKind::Assign {
                        target,
                        ty: None,
                        value: self.exprs()?,
                    }
                } else if let Some(op) = AUGOPS.iter().find(|a| self.is_op(a)) {
                    self.bump();
                    StmtKind::AugAssign {
                        target,
                        op,
                        value: self.expr()?,
                    }
                } else {
                    // A call's statement has the call's span, its callee (#2775 item 3).
                    if let ExprKind::Call(..) | ExprKind::Try(..) = &target.kind
                        && (target.span.line, target.span.col) == (span.line, span.col)
                    {
                        span = target.span;
                    }
                    StmtKind::Expr(target)
                }
            }
        };
        Ok(Stmt { kind, span })
    }

    // ---- patterns ----

    fn pattern(&mut self) -> P<Pat> {
        self.nested(|p| p.node(Kind::Pattern, Self::pattern_))
    }

    fn pattern_(&mut self) -> P<Pat> {
        let mut p = self.pattern_one()?;
        while self.eat_kw("as") {
            p = Pat::As(Box::new(p), self.name()?);
        }
        Ok(p)
    }

    fn pattern_one(&mut self) -> P<Pat> {
        if self.eat_kw("_") {
            return Ok(Pat::Wild);
        }
        if self.is_op("(") {
            self.bump();
            let mut ps = vec![self.pattern()?];
            while self.eat_op(",") {
                if self.is_op(")") {
                    break;
                }
                ps.push(self.pattern()?);
            }
            self.expect_op(")")?;
            return Ok(Pat::Tuple(ps));
        }
        if matches!(
            self.tok(),
            Tok::Int(_) | Tok::Float(_) | Tok::Str { .. } | Tok::Char(_) | Tok::Op("-")
        ) || self.is_kw("True")
            || self.is_kw("False")
            || self.is_kw("None")
        {
            return Ok(Pat::Lit(self.unary()?));
        }
        let path = self.path()?;
        let args = if self.eat_op("(") {
            let mut args: Vec<(Option<String>, Pat)> = Vec::new();
            while !self.is_op(")") {
                let name = if matches!(self.tok(), Tok::Name(_)) && self.is_op_at(1, "=") {
                    let n = self.name()?;
                    self.bump();
                    Some(n)
                } else {
                    // Keyword patterns follow positional ones (13.2, R428).
                    if args.iter().any(|(n, _)| n.is_some()) {
                        let msg = yan_diag::message("E100.pattern_order", &[]);
                        self.error("E100", self.span(), msg);
                    }
                    None
                };
                args.push((name, self.pattern()?));
                if !self.eat_op(",") {
                    break;
                }
            }
            self.expect_op(")")?;
            Some(args)
        } else {
            None
        };
        Ok(Pat::Path { path, args })
    }

    // ---- expressions ----

    fn exprs(&mut self) -> P<Expr> {
        let first = self.expr()?;
        if !self.is_op(",") {
            return Ok(first);
        }
        let span = first.span;
        let mut xs = vec![first];
        while self.eat_op(",") {
            if matches!(self.tok(), Tok::Newline | Tok::Op("=" | ":")) {
                break;
            }
            xs.push(self.expr()?);
        }
        Ok(Expr {
            kind: ExprKind::Tuple(xs),
            span,
            paren: false,
        })
    }

    fn expr(&mut self) -> P<Expr> {
        self.nested(|p| p.node(Kind::Expr, Self::expr_))
    }

    fn expr_(&mut self) -> P<Expr> {
        if self.is_kw("lambda") {
            let span = self.span();
            self.bump();
            let mut ps = Vec::new();
            while !self.is_op(":") {
                ps.push(self.name()?);
                if !self.eat_op(",") {
                    break;
                }
            }
            self.expect_op(":")?;
            let body = self.expr()?;
            return Ok(Expr {
                kind: ExprKind::Lambda(ps, Box::new(body)),
                span,
                paren: false,
            });
        }
        self.fallback()
    }

    fn fallback(&mut self) -> P<Expr> {
        let lhs = self.cond()?;
        if !self.is_kw("else") {
            return Ok(lhs);
        }
        let span = lhs.span;
        self.bump();
        if matches!(lhs.kind, ExprKind::Cond { .. }) && !lhs.paren {
            self.mix(span, &yan_diag::message("E101.what.ternary", &[]));
        }
        let fb = if matches!(self.tok(), Tok::Name(_)) && self.is_op_at(1, "->") {
            let n = self.name()?;
            self.bump();
            Fallback::Bind(n, self.cond()?)
        } else if self.eat_kw("return") {
            let ends = matches!(
                self.tok(),
                Tok::Newline | Tok::Dedent | Tok::Eof | Tok::Op(")" | "]" | "}" | ",")
            );
            Fallback::Return(if ends { None } else { Some(self.cond()?) })
        } else if self.eat_kw("fail") {
            Fallback::Fail(self.cond()?)
        } else if self.eat_kw("break") {
            Fallback::Break
        } else if self.eat_kw("continue") {
            Fallback::Continue
        } else {
            let v = self.cond()?;
            let arith = op_of(&v).is_some_and(|o| ARITH.contains(&o) || BITWISE.contains(&o));
            if arith || matches!(v.kind, ExprKind::Cond { .. }) && !v.paren {
                self.mix(span, &yan_diag::message("E101.what.fallback", &[]));
            }
            Fallback::Value(v)
        };
        Ok(Expr {
            kind: ExprKind::Fallback(Box::new(lhs), Box::new(fb)),
            span,
            paren: false,
        })
    }

    fn cond(&mut self) -> P<Expr> {
        let then = self.disj()?;
        if !self.is_kw("if") {
            return Ok(then);
        }
        let span = then.span;
        self.bump();
        let cond = self.disj()?;
        self.expect_kw("else")?;
        let els = self.nested(Self::cond)?;
        Ok(Expr {
            kind: ExprKind::Cond {
                then: Box::new(then),
                cond: Box::new(cond),
                els: Box::new(els),
            },
            span,
            paren: false,
        })
    }

    fn disj(&mut self) -> P<Expr> {
        let mut l = self.conj()?;
        while self.eat_kw("or") {
            let r = self.conj()?;
            if op_of(&l) == Some("and") || op_of(&r) == Some("and") {
                self.mix(l.span, &yan_diag::message("E101.what.and_or", &[]));
            }
            l = bin("or", l, r);
        }
        Ok(l)
    }

    fn conj(&mut self) -> P<Expr> {
        let mut l = self.neg()?;
        while self.eat_kw("and") {
            let r = self.neg()?;
            l = bin("and", l, r);
        }
        Ok(l)
    }

    fn neg(&mut self) -> P<Expr> {
        if !self.is_kw("not") {
            return self.comp();
        }
        let span = self.span();
        self.bump();
        let e = self.nested(Self::neg)?;
        if !self.strict
            && !e.paren
            && let ExprKind::Compare(op @ ("in" | "is"), l, r) = &e.kind
        {
            let to = if *op == "in" { "not in" } else { "is not" };
            self.note(
                "N28",
                span,
                yan_diag::message("N28", &[("op", op), ("to", to)]),
            );
            return Ok(Expr {
                kind: ExprKind::Compare(to, l.clone(), r.clone()),
                span,
                paren: false,
            });
        }
        Ok(Expr {
            kind: ExprKind::Not(Box::new(e)),
            span,
            paren: false,
        })
    }

    fn compop(&mut self) -> Option<&'static str> {
        let op = match self.tok() {
            Tok::Op(o @ ("==" | "!=" | "<" | "<=" | ">" | ">=")) => *o,
            Tok::Name(n) if n == "in" => "in",
            Tok::Name(n) if n == "not" && self.is_kw_at(1, "in") => {
                self.bump();
                "not in"
            }
            Tok::Name(n) if n == "is" => {
                if self.is_kw_at(1, "not") {
                    self.bump();
                    "is not"
                } else {
                    "is"
                }
            }
            _ => return None,
        };
        self.bump();
        Some(op)
    }

    fn comp(&mut self) -> P<Expr> {
        let l = self.bitor()?;
        let Some(mut op) = self.compop() else {
            return Ok(l);
        };
        let span = l.span;
        let r = self.bitor()?;
        for side in [&l, &r] {
            if op_of(side).is_some_and(|o| BITWISE.contains(&o)) {
                self.mix(span, &yan_diag::message("E101.what.bitwise_compare", &[]));
                break;
            }
        }
        let mut r = r;
        if matches!(r.kind, ExprKind::Lit(Lit::None)) && !self.strict && (op == "==" || op == "!=")
        {
            let to = if op == "==" { "is" } else { "is not" };
            self.note(
                "N10",
                span,
                yan_diag::message("N10", &[("op", op), ("to", to)]),
            );
            op = to;
        }
        let mut e = Expr {
            kind: ExprKind::Compare(op, Box::new(l), Box::new(r.clone())),
            span,
            paren: false,
        };
        if let Some(op2) = self.compop() {
            let rr = self.bitor()?;
            let simple_mid = matches!(r.kind, ExprKind::Name(_) | ExprKind::Lit(_));
            if simple_mid && !self.strict {
                self.note("N22", span, yan_diag::message("N22", &[]));
            } else {
                self.error("E104", span, yan_diag::message("E104.yag", &[]));
            }
            r.paren = false;
            let second = Expr {
                kind: ExprKind::Compare(op2, Box::new(r), Box::new(rr)),
                span,
                paren: false,
            };
            e = bin("and", e, second);
            while self.compop().is_some() {
                self.bitor()?;
            }
        }
        Ok(e)
    }

    fn bitwise_level(&mut self, ops: &[&'static str], next: fn(&mut Self) -> P<Expr>) -> P<Expr> {
        let mut l = next(self)?;
        while let Tok::Op(o) = self.tok() {
            let Some(op) = ops.iter().find(|x| **x == *o).copied() else {
                break;
            };
            self.bump();
            let r = next(self)?;
            for side in [&l, &r] {
                if let Some(o2) = op_of(side)
                    && o2 != op
                    && (BITWISE.contains(&o2) || ARITH.contains(&o2))
                {
                    self.mix(l.span, &yan_diag::message("E101.what.bitwise", &[]));
                    break;
                }
            }
            l = bin(op, l, r);
        }
        Ok(l)
    }

    fn bitor(&mut self) -> P<Expr> {
        self.bitwise_level(&["|"], Self::bitxor)
    }

    fn bitxor(&mut self) -> P<Expr> {
        self.bitwise_level(&["^"], Self::bitand)
    }

    fn bitand(&mut self) -> P<Expr> {
        self.bitwise_level(&["&"], Self::shift)
    }

    fn shift(&mut self) -> P<Expr> {
        self.bitwise_level(&["<<", ">>"], Self::arith)
    }

    fn arith(&mut self) -> P<Expr> {
        let mut l = self.term()?;
        while let Tok::Op(o @ ("+" | "-")) = self.tok() {
            let op = *o;
            self.bump();
            let r = self.term()?;
            l = bin(op, l, r);
        }
        Ok(l)
    }

    fn term(&mut self) -> P<Expr> {
        let mut l = self.unary()?;
        while let Tok::Op(o @ ("*" | "/" | "//" | "%" | "@")) = self.tok() {
            let op = *o;
            self.bump();
            let r = self.unary()?;
            let muldiv = ["*", "/", "//", "%"];
            if let Some(lo) = op_of(&l)
                && muldiv.contains(&lo)
                && muldiv.contains(&op)
                && lo != op
                && (lo == "%" || op == "%")
            {
                self.mix(l.span, &yan_diag::message("E101.what.modulo", &[]));
            }
            l = bin(op, l, r);
        }
        Ok(l)
    }

    fn unary(&mut self) -> P<Expr> {
        if let Tok::Op(o @ ("-" | "+" | "~")) = self.tok() {
            let op = *o;
            let span = self.span();
            self.bump();
            let e = self.nested(Self::unary)?;
            if op == "-" && op_of(&e) == Some("**") {
                self.mix(span, &yan_diag::message("E101.what.unary_power", &[]));
            }
            if op == "-"
                && let ExprKind::Lit(Lit::Int(s) | Lit::Float(s)) = &e.kind
                && !e.paren
            {
                let neg = format!("-{s}");
                let lit = if matches!(e.kind, ExprKind::Lit(Lit::Int(_))) {
                    Lit::Int(neg)
                } else {
                    Lit::Float(neg)
                };
                return Ok(Expr {
                    kind: ExprKind::Lit(lit),
                    span,
                    paren: false,
                });
            }
            return Ok(Expr {
                kind: ExprKind::Unary(op, Box::new(e)),
                span,
                paren: false,
            });
        }
        self.power()
    }

    fn power(&mut self) -> P<Expr> {
        let l = self.postfix()?;
        if self.eat_op("**") {
            let r = self.nested(Self::unary)?;
            return Ok(bin("**", l, r));
        }
        Ok(l)
    }

    fn postfix(&mut self) -> P<Expr> {
        let mut e = self.atom()?;
        loop {
            let span = e.span;
            if self.is_op(".") && matches!(self.tok_at(1), Tok::Name(_)) {
                self.bump();
                let at = self.span();
                let n = self.name()?;
                e = Expr {
                    kind: ExprKind::Attr(Box::new(e), n, at),
                    span,
                    paren: false,
                };
            } else if self.is_op("(") {
                let args = self.args()?;
                // A method call's span is its callee, as a function call's is: the receiver
                // through the method's name, `w.put` (#2775 item 3).
                let span = match &e.kind {
                    ExprKind::Attr(_, _, at) if at.line == span.line => Span {
                        end_line: at.end_line,
                        end_col: at.end_col,
                        ..span
                    },
                    _ => span,
                };
                e = self.lenient_call(e, args, span);
            } else if self.is_op("[") {
                self.bump();
                e = self.subscript(e)?;
                self.expect_op("]")?;
            } else if self.eat_op("?") {
                e = Expr {
                    kind: ExprKind::Try(Box::new(e)),
                    span,
                    paren: false,
                };
            } else {
                return Ok(e);
            }
        }
    }

    /// N17: `d.get(k, v)` becomes `d.get(k) else v`.
    fn lenient_call(&mut self, f: Expr, mut args: Vec<Arg>, span: Span) -> Expr {
        let get = matches!(&f.kind, ExprKind::Attr(_, n, _) if n == "get");
        if get
            && !self.strict
            && args.len() == 2
            && args
                .iter()
                .all(|a| a.name.is_none() && matches!(a.kind, ArgKind::Expr(_)))
        {
            self.note("N17", span, yan_diag::message("N17", &[]));
            let ArgKind::Expr(dflt) = args.pop().expect("two arguments").kind else {
                unreachable!("checked above")
            };
            let call = Expr {
                kind: ExprKind::Call(Box::new(f), args),
                span,
                paren: false,
            };
            return Expr {
                kind: ExprKind::Fallback(Box::new(call), Box::new(Fallback::Value(dflt))),
                span,
                paren: true,
            };
        }
        Expr {
            kind: ExprKind::Call(Box::new(f), args),
            span,
            paren: false,
        }
    }

    fn subscript(&mut self, base: Expr) -> P<Expr> {
        let span = base.span;
        let opt = |p: &mut Self| -> P<Option<Box<Expr>>> {
            if p.is_op(":") || p.is_op("]") {
                Ok(None)
            } else {
                Ok(Some(Box::new(p.expr()?)))
            }
        };
        let first = opt(self)?;
        if !self.is_op(":") {
            let Some(idx) = first else {
                return self.unexpected(&yan_diag::message("parse.index", &[]));
            };
            let mut idx = *idx;
            if self.is_op(",") {
                // A comma list is a tuple, as in Python's subscription: `dict[str, int]` is
                // `dict[(str, int)]` written bare, a type-argument list on a generic call target.
                let at = idx.span;
                let mut xs = vec![idx];
                while self.eat_op(",") {
                    xs.push(self.expr()?);
                }
                idx = Expr {
                    kind: ExprKind::Tuple(xs),
                    span: at,
                    paren: false,
                };
            }
            if !self.strict
                && let ExprKind::Lit(Lit::Int(s)) = &idx.kind
                && s.starts_with('-')
            {
                self.note("N16", span, yan_diag::message("N16", &[]));
            }
            return Ok(Expr {
                kind: ExprKind::Index(Box::new(base), Box::new(idx)),
                span,
                paren: false,
            });
        }
        self.bump();
        let hi = opt(self)?;
        let (step, has_step) = if self.eat_op(":") {
            (opt(self)?, true)
        } else {
            (None, false)
        };
        Ok(Expr {
            kind: ExprKind::Slice(Box::new(base), [first, hi, step], has_step),
            span,
            paren: false,
        })
    }

    fn args(&mut self) -> P<Vec<Arg>> {
        self.expect_op("(")?;
        let mut out = Vec::new();
        while !self.is_op(")") {
            let span = self.span();
            let name = if matches!(self.tok(), Tok::Name(_)) && self.is_op_at(1, "=") {
                let n = self.name()?;
                self.bump();
                Some(n)
            } else {
                None
            };
            let kind = if self.eat_op("&") {
                ArgKind::Ref(self.postfix()?)
            } else if self.eat_kw("become") {
                ArgKind::Become(self.postfix()?)
            } else {
                let e = self.expr()?;
                if self.is_kw("for") && out.is_empty() {
                    let c = self.comp_rest(e, None, CompKind::List, None, span)?;
                    if self.strict {
                        self.error("E101", span, yan_diag::message("E101.generator", &[]));
                    } else {
                        self.note("N18", span, yan_diag::message("N18", &[]));
                    }
                    if !self.is_op(")") {
                        return self.unexpected(&yan_diag::message("parse.close_paren", &[]));
                    }
                    ArgKind::Expr(c)
                } else {
                    ArgKind::Expr(e)
                }
            };
            let span = Span {
                end_line: self.toks[self.pos - 1].span.end_line,
                end_col: self.toks[self.pos - 1].span.end_col,
                ..span
            };
            out.push(Arg { name, kind, span });
            if !self.eat_op(",") {
                break;
            }
        }
        self.expect_op(")")?;
        Ok(out)
    }

    /// After the element of a comprehension, at `for`.
    fn comp_rest(
        &mut self,
        elem: Expr,
        value: Option<Expr>,
        kind: CompKind,
        par: Option<bool>,
        span: Span,
    ) -> P<Expr> {
        self.expect_kw("for")?;
        let target = self.target()?;
        self.expect_kw("in")?;
        let iter = self.disj()?;
        let cond = if self.eat_kw("if") {
            Some(Box::new(self.disj()?))
        } else {
            None
        };
        if self.is_kw("for")
            && !self.strict
            && self.in_simple
            && par.is_none()
            && matches!(kind, CompKind::List)
        {
            return self.multi_for(elem, (target, iter, cond.map(|c| *c)), span);
        }
        if self.is_kw("for") {
            self.error("E107", span, yan_diag::message("E107", &[]));
            while !matches!(
                self.tok(),
                Tok::Op("]" | "}" | ")") | Tok::Newline | Tok::Eof
            ) {
                self.bump();
            }
        }
        Ok(Expr {
            kind: ExprKind::Comp {
                kind,
                par,
                elem: Box::new(elem),
                value: value.map(Box::new),
                target,
                iter: Box::new(iter),
                cond,
            },
            span,
            paren: false,
        })
    }

    /// N45: the list comprehension `[e for a in A for b in B ...]` as nested `for` statements that
    /// fill a fresh name, hoisted before the statement; the comprehension reads as that name.
    fn multi_for(
        &mut self,
        elem: Expr,
        first: (Vec<Name>, Expr, Option<Expr>),
        span: Span,
    ) -> P<Expr> {
        let mut clauses = vec![first];
        while self.eat_kw("for") {
            let target = self.target()?;
            self.expect_kw("in")?;
            let iter = self.disj()?;
            let cond = if self.eat_kw("if") {
                Some(self.disj()?)
            } else {
                None
            };
            clauses.push((target, iter, cond));
        }
        self.comps += 1;
        let name = format!("comp_{}", self.comps);
        self.note("N45", span, yan_diag::message("N45", &[]));
        let mk = |kind| Expr {
            kind,
            span,
            paren: false,
        };
        let var = || mk(ExprKind::Name(name.clone()));
        let (init, fill) = (ExprKind::List(Vec::new()), method(var(), "append", elem));
        let mut body = Stmt { kind: fill, span };
        for (target, iter, cond) in clauses.into_iter().rev() {
            let mut inner = vec![body];
            if let Some(c) = cond {
                inner = vec![Stmt {
                    kind: StmtKind::If {
                        arms: vec![(
                            c,
                            Block {
                                inline: false,
                                stmts: inner,
                            },
                        )],
                        els: None,
                    },
                    span,
                }];
            }
            body = Stmt {
                kind: StmtKind::For {
                    label: None,
                    target,
                    iter,
                    contracts: Vec::new(),
                    body: inner,
                },
                span,
            };
        }
        self.hoisted.push(Stmt {
            kind: StmtKind::Assign {
                target: var(),
                ty: None,
                value: mk(init),
            },
            span,
        });
        self.hoisted.push(body);
        Ok(var())
    }

    fn atom(&mut self) -> P<Expr> {
        let span = self.span();
        let mk = |kind| Expr {
            kind,
            span,
            paren: false,
        };
        if self.is_kw("fail") {
            // `fail e` as an operand is the failed outcome, `Err(e)` (R424): `ex f(x) == fail E`.
            self.bump();
            let e = self.unary()?;
            let arg = Arg {
                name: None,
                span: e.span,
                kind: ArgKind::Expr(e),
            };
            return Ok(mk(ExprKind::Call(
                Box::new(mk(ExprKind::Name("Err".into()))),
                vec![arg],
            )));
        }
        let kind = match self.tok().clone() {
            Tok::Int(s) => ExprKind::Lit(Lit::Int(s)),
            Tok::Float(s) => ExprKind::Lit(Lit::Float(s)),
            Tok::Str { prefix, value, .. } => ExprKind::Lit(Lit::Str { prefix, value }),
            Tok::Char(c) => ExprKind::Lit(Lit::Char(c)),
            Tok::FStr { template, parts } => {
                self.bump();
                let mut pieces = Vec::new();
                for p in parts {
                    pieces.push(match p {
                        FPart::Lit(s) => FPiece::Lit(s),
                        FPart::Expr {
                            src,
                            line,
                            col,
                            fmt,
                            closed,
                        } => {
                            if !closed {
                                // The string ended before this interpolation's `}` (13.1): at
                                // its `{`, as Yan's lexer reports an unclosed `\(`.
                                let at = col.saturating_sub(1).max(1);
                                let sp = Span {
                                    line,
                                    col: at,
                                    end_line: line,
                                    end_col: at,
                                };
                                self.error(
                                    "E102",
                                    sp,
                                    yan_diag::message("E102.interpolation", &[]),
                                );
                            }
                            FPiece::Expr(self.sub_expr(&src, line, col)?, fmt)
                        }
                    });
                }
                return Ok(mk(ExprKind::FStr { template, pieces }));
            }
            Tok::Op("...") => ExprKind::Hole,
            Tok::Op("(") => {
                self.bump();
                if self.eat_op(")") {
                    return Ok(Expr {
                        kind: ExprKind::Tuple(Vec::new()),
                        span,
                        paren: true,
                    });
                }
                let first = self.expr()?;
                if self.eat_op(")") {
                    return Ok(Expr {
                        paren: true,
                        ..first
                    });
                }
                let mut xs = vec![first];
                while self.eat_op(",") {
                    if self.is_op(")") {
                        break;
                    }
                    xs.push(self.expr()?);
                }
                self.expect_op(")")?;
                return Ok(Expr {
                    kind: ExprKind::Tuple(xs),
                    span,
                    paren: true,
                });
            }
            Tok::Op("[") => return self.list_like(None, span),
            Tok::Op("{") => return self.brace_like(None, span),
            Tok::Name(n) => match n.as_str() {
                "True" => ExprKind::Lit(Lit::Bool(true)),
                "False" => ExprKind::Lit(Lit::Bool(false)),
                "None" => ExprKind::Lit(Lit::None),
                "_" => ExprKind::Wild,
                "par" => {
                    self.bump();
                    let concurrent = self.eat_kw("concurrent");
                    return if self.is_op("[") {
                        self.list_like(Some(concurrent), span)
                    } else if self.is_op("{") {
                        self.brace_like(Some(concurrent), span)
                    } else {
                        self.unexpected(&yan_diag::message("parse.comprehension", &[]))
                    };
                }
                _ => {
                    let n = self.name()?;
                    return Ok(mk(ExprKind::Name(n)));
                }
            },
            _ => return self.unexpected(&yan_diag::message("parse.expression", &[])),
        };
        self.bump();
        Ok(mk(kind))
    }

    fn list_like(&mut self, par: Option<bool>, span: Span) -> P<Expr> {
        self.expect_op("[")?;
        if self.eat_op("]") {
            return Ok(Expr {
                kind: ExprKind::List(Vec::new()),
                span,
                paren: false,
            });
        }
        let first = self.expr()?;
        if self.is_kw("for") {
            let c = self.comp_rest(first, None, CompKind::List, par, span)?;
            self.expect_op("]")?;
            return Ok(c);
        }
        let mut xs = vec![first];
        while self.eat_op(",") {
            if self.is_op("]") {
                break;
            }
            xs.push(self.expr()?);
        }
        self.expect_op("]")?;
        Ok(Expr {
            kind: ExprKind::List(xs),
            span,
            paren: false,
        })
    }

    fn brace_like(&mut self, par: Option<bool>, span: Span) -> P<Expr> {
        self.expect_op("{")?;
        if self.eat_op("}") {
            return Ok(Expr {
                kind: ExprKind::Dict(Vec::new()),
                span,
                paren: false,
            });
        }
        let first = self.expr()?;
        if self.eat_op(":") {
            let v = self.expr()?;
            if self.is_kw("for") {
                let c = self.comp_rest(first, Some(v), CompKind::Dict, par, span)?;
                self.expect_op("}")?;
                return Ok(c);
            }
            let mut kvs = vec![(first, v)];
            while self.eat_op(",") {
                if self.is_op("}") {
                    break;
                }
                let k = self.expr()?;
                self.expect_op(":")?;
                kvs.push((k, self.expr()?));
            }
            self.expect_op("}")?;
            return Ok(Expr {
                kind: ExprKind::Dict(kvs),
                span,
                paren: false,
            });
        }
        if self.is_kw("for") {
            let c = self.comp_rest(first, None, CompKind::Set, par, span)?;
            self.expect_op("}")?;
            return Ok(c);
        }
        let mut xs = vec![first];
        while self.eat_op(",") {
            if self.is_op("}") {
                break;
            }
            xs.push(self.expr()?);
        }
        self.expect_op("}")?;
        Ok(Expr {
            kind: ExprKind::Set(xs),
            span,
            paren: false,
        })
    }

    /// Parse an f-string interpolation, with spans placed where its text sits in the file.
    ///
    /// The interpolation is code, so its lexical issues are the file's (13.1): a forbidden
    /// character or an unknown token in it is reported where it stands (#2561). N03 is not: a
    /// single-quoted string is the canonical spelling inside a double-quoted f-string. When the
    /// lexer stops early its last issue says why, and it is the interpolation's error. Its braces
    /// are a bracket, so a line break in a triple-quoted f-string's interpolation is joined as in
    /// any bracket (13.1; Python 3.12 does the same, PEP 701), and everything after the
    /// expression is an error, never dropped (#2571).
    fn sub_expr(&mut self, src: &str, line: u32, col: u32) -> P<Expr> {
        let lexed = lex_interpolation(src);
        let shift = |mut s: Span| {
            if s.line == 1 {
                s.col += col - 1;
            }
            if s.end_line == 1 {
                s.end_col += col - 1;
            }
            s.line += line - 1;
            s.end_line += line - 1;
            s
        };
        let mut issues: Vec<Issue> = lexed
            .issues
            .into_iter()
            .filter(|i| i.code != "N03")
            .map(|mut i| {
                i.span = shift(i.span);
                if let Some(f) = &mut i.fix {
                    f.spans.iter_mut().for_each(|s| *s = shift(*s));
                }
                i
            })
            .collect();
        if lexed.fatal {
            let stop = issues.pop().expect("a fatal lex reports why it stopped");
            self.issues.append(&mut issues);
            return Err(PErr {
                code: stop.code,
                span: stop.span,
                message: stop.message,
            });
        }
        self.issues.append(&mut issues);
        let toks = lexed
            .tokens
            .into_iter()
            .map(|t| Token {
                span: shift(t.span),
                ..t
            })
            .collect();
        let mut sub = Parser {
            toks,
            pos: 0,
            strict: self.strict,
            issues: Vec::new(),
            lifted: Vec::new(),
            self_ty: None,
            nodes: Vec::new(),
            hoisted: Vec::new(),
            in_simple: false,
            clause_params: Vec::new(),
            comps: 0,
            nesting: self.nesting,
            deadline: self.deadline,
            tops: Vec::new(),
        };
        let r = sub.expr();
        self.issues.append(&mut sub.issues);
        let e = r?;
        if sub.tok() != &Tok::Eof {
            return Err(PErr {
                code: "E100",
                span: sub.span(),
                message: yan_diag::message("E100.interpolation_text", &[]),
            });
        }
        Ok(e)
    }
}

fn option(t: Type) -> Type {
    Type::Named {
        path: vec!["Option".into()],
        args: vec![TArg::Type(t)],
    }
}

/// `receiver.name(arg)` as a statement.
fn method(receiver: Expr, name: &str, arg: Expr) -> StmtKind {
    let span = arg.span;
    let callee = Expr {
        kind: ExprKind::Attr(Box::new(receiver), name.to_owned(), span),
        span,
        paren: false,
    };
    let arg = Arg {
        name: None,
        span,
        kind: ArgKind::Expr(arg),
    };
    StmtKind::Expr(Expr {
        kind: ExprKind::Call(Box::new(callee), vec![arg]),
        span,
        paren: false,
    })
}

/// N30: the fields a constructor-only `__init__(self, ...)` declares, or `None` when the body does
/// more than assign `self.f = e` with `e` a parameter or a literal.
fn init_fields(f: &FuncDef) -> Option<Vec<Field>> {
    let body = f.body.as_ref()?;
    if !body.contracts.is_empty() || body.stmts.is_empty() {
        return None;
    }
    let param_ty = |n: &str| {
        f.params.iter().find_map(|p| match p {
            Param::Value { name, ty, .. } if name == n => Some(ty.clone()),
            _ => None,
        })
    };
    let mut out = Vec::new();
    for st in &body.stmts {
        let StmtKind::Assign { target, ty, value } = &st.kind else {
            return None;
        };
        let ExprKind::Attr(base, fname, _) = &target.kind else {
            return None;
        };
        if !matches!(&base.kind, ExprKind::Name(n) if n == "self") {
            return None;
        }
        let (ty, default) = match (&value.kind, ty) {
            (ExprKind::Name(p), ty) if let Some(pt) = param_ty(p) => {
                (ty.clone().unwrap_or(pt), None)
            }
            (ExprKind::Lit(_), Some(t)) => (t.clone(), Some(value.clone())),
            (ExprKind::Lit(l), None) => {
                let n = match l {
                    Lit::Int(_) => "i64",
                    Lit::Float(_) => "f64",
                    Lit::Str { .. } => "Str",
                    Lit::Bool(_) => "bool",
                    Lit::Char(_) | Lit::None => return None,
                };
                let ty = Type::Named {
                    path: vec![n.to_owned()],
                    args: Vec::new(),
                };
                (ty, Some(value.clone()))
            }
            _ => return None,
        };
        out.push(Field {
            decorators: Vec::new(),
            vis: Vis::Private,
            name: fname.clone(),
            ty,
            ty_span: target.span,
            default,
        });
    }
    Some(out)
}

#[cfg(test)]
mod resource_tests {
    use super::*;

    #[test]
    fn type_spans_and_expired_deadlines() {
        let src = "def q(x: list[list[int]]) -> None: ...\n";
        let (_, issues, _) = parse_with_syntax(src, false);
        assert!(issues.is_empty());
        let (_, issues, _) = parse_with_deadline(src, false, Some(Instant::now()));
        assert!(issues.iter().any(|i| i.message.contains("cancelled")));
        let src = format!(
            "def q(x: {}int{}) -> None: ...\n",
            "list[".repeat(48),
            "]".repeat(48)
        );
        let (_, issues, _) = parse_with_syntax(&src, false);
        assert!(issues.iter().any(|i| i.message.contains("nesting")));
    }
}

#[cfg(test)]
mod declared_type_name_tests {
    use super::*;

    fn e100(src: &str, strict: bool) -> Vec<String> {
        let (_, issues, _) = parse_with_syntax(src, strict);
        issues
            .iter()
            .filter(|i| i.code == "E100")
            .map(|i| i.message.clone())
            .collect()
    }

    /// A class or trait is declared by a type name, so one named like a built-in that a
    /// surface spells in lowercase is E100 in both readers, and a PascalCase one is not (#4190).
    #[test]
    fn lowercase_class_and_trait_names_are_e100() {
        for strict in [false, true] {
            for n in [
                "uint128", "int128", "i128", "int", "str", "bool", "list", "uint3",
            ] {
                let got = e100(&format!("class {n}:\n    v: int\n"), strict);
                assert_eq!(got.len(), 1, "{n}: {got:?}");
                assert!(got[0].contains("built-in type"), "{n}: {got:?}");
            }
            let got = e100("trait int8:\n    def f(self: Self) -> int: ...\n", strict);
            assert!(
                got[0].ends_with("a trait is named in PascalCase (13.1)"),
                "{got:?}"
            );
            let got = e100("class point:\n    x: int\n", strict);
            assert_eq!(got.len(), 1, "{got:?}");
            assert_eq!(
                got[0], "unexpected `point`; expected a type name",
                "{got:?}"
            );
            assert!(e100("class Uint128:\n    v: uint128\n", strict).is_empty());
        }
    }
}
