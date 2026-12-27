//! Constrained decoding for Yan Agent (21.3): whether a text is the start of some module, tested
//! incrementally, and from that a mask over a tokenizer's vocabulary.
//!
//! The layout rules of 13.1 come from the lexer itself, resumed at a token boundary, and the
//! grammar is 13.2 as `yan-ebnf` reads it, so the mask follows INDENT and DEDENT, reserved words,
//! name shapes and joined lines exactly. Unlike the recognizer it refuses the mixes that need
//! parentheses (E101). Like it, it treats an f-string as one token.

use crate::grammar::{Contract, decoding_grammar, interpolation_grammar, token_class};
use crate::lexer::{
    FPart, OPS, OpenStr, Prefix, Resume, Tail, Tok, Token, interpolation_end, lex_prefix,
};
use crate::parser::AUGOPS;
use std::borrow::Cow;
use std::cell::Cell;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::rc::Rc;
use yan_core::escape::{BadEscape, Surface, escape, forbidden, open_text};
use yan_ebnf::{Chart, Table, Term, Tk};

/// Tokens kept out of the chart at the end of the text. The lexer looks at most two characters past a
/// number (`1e+5`), so more input can still regroup them.
const UNSETTLED: usize = 3;
/// Longest name the strict mask lets a model write; W111 warns past 32.
const MAX_WORD: usize = 64;

pub struct Decoder {
    table: Table,
    /// For the expression of each f-string interpolation.
    interpolation: Table,
    strict: bool,
    /// The grammar's literals, sorted, and each one's index.
    names: Vec<String>,
    lits: Map<String, u16>,
}

/// What a viable text allows at its end.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Probe {
    /// At column 0 of a new logical line.
    pub line_start: bool,
    /// The module may end here.
    pub complete: bool,
    /// The module has at least one token.
    pub some: bool,
}

impl Decoder {
    /// `strict` narrows the language to canonical layout, which every module has (`yan fmt`):
    /// four-space indents, no tabs, at most two spaces between tokens, at most two blank lines,
    /// double-quoted strings and names of at most `MAX_WORD` characters.
    pub fn new(strict: bool) -> Decoder {
        let table = decoding_grammar().table();
        let mut names: Vec<String> = table.literals().into_iter().map(str::to_owned).collect();
        names.sort_unstable();
        let lits = names
            .iter()
            .enumerate()
            .map(|(i, l)| (l.clone(), i as u16))
            .collect();
        Decoder {
            table,
            interpolation: interpolation_grammar().table(),
            strict,
            names,
            lits,
        }
    }

    pub fn start(&self) -> State<'_> {
        State::new(self, &self.table, false)
    }
}

/// A token as the grammar tells tokens apart: its literal, when the grammar names it, and its
/// terminal classes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Class {
    lit: Option<u16>,
    terms: [Option<Term>; 2],
}

/// FxHash: the keys are short and never adversarial, and SipHash was a tenth of the mask.
#[derive(Default)]
struct Fx(u64);

impl Hasher for Fx {
    fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.write_u64(u64::from(*b));
        }
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

type Map<K, V> = HashMap<K, V, BuildHasherDefault<Fx>>;

/// A viable prefix of a module, or of an interpolation's expression.
pub struct State<'a> {
    decoder: &'a Decoder,
    strict: bool,
    /// Inside an interpolation, where canonical strings are single-quoted.
    inner: bool,
    budget: Rc<Cell<Result<usize, DecodeLimit>>>,
    /// The open interpolation at the end of the text, and its expression so far, so that a mask
    /// inside it probes each entry from there.
    open: Option<(String, Box<State<'a>>)>,
    /// Holds the settled tokens, then the run in `pushed`.
    chart: Chart<'a>,
    base: usize,
    pushed: Vec<Class>,
    cache: Map<Vec<Class>, Option<Rc<Summary<'a>>>>,
    /// Lexer and contract-region state after the settled tokens.
    resume: Resume,
    contract: Contract,
    /// The text after the settled tokens.
    tail: String,
}

fn name_prefix(w: &str) -> bool {
    w.starts_with(|c: char| c.is_ascii_lowercase())
        && w.chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
        && !w.contains("__")
}

fn typename_prefix(w: &str) -> bool {
    let caps = |p: &[u8]| p[0].is_ascii_uppercase() && p[1].is_ascii_uppercase();
    w.starts_with(|c: char| c.is_ascii_uppercase())
        && w.chars().all(|c| c.is_ascii_alphanumeric())
        && !w.as_bytes().windows(2).any(caps)
}

/// The terminal classes a string with this prefix can be.
fn str_terms(prefix: &str, quote: char) -> &'static [Term] {
    match prefix {
        p if p.contains('f') => &[Term::FStr],
        p if p.contains('t') => &[Term::TStr],
        "b" => &[Term::Bytes],
        "c" if quote == '\'' => &[Term::Char],
        _ => &[Term::Str],
    }
}

/// Whether `body` starts a char literal: one character or one escape, so far.
fn char_prefix(body: &str) -> bool {
    open_text(body, Surface::Agent)
        .is_some_and(|(v, cut)| v.chars().count() + usize::from(cut) <= 1)
}

/// Whether an integer token keeps to its radix: `0x`, `0o` and `0b` need digits of that radix, and
/// a token more input may extend (`closed` false) may still be waiting for its first one.
fn radix_digits(tok: &Tok, closed: bool) -> bool {
    let Tok::Int(t) = tok else {
        return true;
    };
    let radix = match t.get(..2).map(str::to_ascii_lowercase).as_deref() {
        Some("0x") => 16,
        Some("0o") => 8,
        Some("0b") => 2,
        _ => return true,
    };
    let mut digits = t[2..].chars().filter(|c| *c != '_').peekable();
    (!closed || digits.peek().is_some()) && digits.all(|c| c.is_digit(radix))
}

fn adjacent(a: &Token, b: &Token) -> bool {
    a.span.end_line == b.span.line && a.span.end_col == b.span.col
}

/// How many tokens at the end are a float cut inside its exponent: `1e` and `1e+` lex as a number,
/// a name and a sign until the digit arrives.
fn split_float(toks: &[Token]) -> Option<usize> {
    let n = toks.len();
    let sign = matches!(toks.last()?.tok, Tok::Op("+" | "-"));
    let drop = 2 + usize::from(sign);
    let part = toks.get(n.checked_sub(drop)?..)?;
    let mantissa = match &part[0].tok {
        Tok::Int(_) => true,
        Tok::Float(t) => !t.contains(['e', 'E']),
        _ => false,
    };
    let shape = mantissa && matches!(&part[1].tok, Tok::Name(w) if w == "e" || w == "E");
    (shape && part.windows(2).all(|w| adjacent(&w[0], &w[1]))).then_some(drop)
}

/// Canonical spacing, for the strict mask.
fn tidy(buf: &str, p: &Prefix) -> bool {
    let text = |t: &&Token| !matches!(t.tok, Tok::Newline | Tok::Indent | Tok::Dedent);
    let toks: Vec<&Token> = p.tokens.iter().filter(text).collect();
    let wide = |w: &[&Token]| {
        w[0].span.end_line == w[1].span.line && w[1].span.col > w[0].span.end_col + 2
    };
    if toks.windows(2).any(wide) {
        return false;
    }
    if !matches!(p.tail, Tail::Line(_) | Tail::Gap) {
        return true;
    }
    let ws = &buf[buf.trim_end_matches([' ', '\n']).len()..];
    let spaces = ws.len() - ws.trim_end_matches(' ').len();
    let limit = if ws.contains('\n') { 48 } else { 2 };
    ws.matches('\n').count() <= 3 && (matches!(p.tail, Tail::Line(_)) || spaces <= limit)
}

/// What the grammar takes after a run of tokens.
struct Summary<'a> {
    /// The run, with the settled tokens before it, is not empty.
    some: bool,
    lits: Vec<&'a str>,
    terms: Vec<Term>,
    /// After each count of DEDENT the grammar takes here, from none: whether a token that is not
    /// layout may follow, and whether the module may end.
    levels: Vec<(bool, bool)>,
}

impl Summary<'_> {
    fn expects(&self, t: Term) -> bool {
        self.terms.contains(&t)
    }
}

fn layout(t: Term) -> Class {
    Class {
        lit: None,
        terms: [Some(t), None],
    }
}

/// Why a decoder stopped accepting input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeLimit {
    UnsettledBytes,
    Work,
}

const MAX_UNSETTLED_BYTES: usize = 64 * 1024;
const MAX_WORK: usize = 256 * 1024 * 1024;

impl<'a> State<'a> {
    fn new(decoder: &'a Decoder, table: &'a Table, inner: bool) -> State<'a> {
        State {
            decoder,
            strict: decoder.strict,
            inner,
            budget: Rc::new(Cell::new(Ok(MAX_WORK))),
            open: None,
            chart: table.chart(),
            base: 0,
            pushed: Vec::new(),
            cache: Map::default(),
            resume: if inner {
                Resume::interpolation()
            } else {
                Resume::default()
            },
            contract: Contract::new(),
            tail: String::new(),
        }
    }

    /// A terminal resource refusal, distinct from an ordinary invalid candidate.
    pub fn limit(&self) -> Option<DecodeLimit> {
        self.budget.get().err()
    }

    fn charge(&self, extra: usize, passes: usize) -> bool {
        let bytes = self.tail.len().saturating_add(extra);
        self.charge_work(bytes.max(1).saturating_mul(passes)) && bytes <= MAX_UNSETTLED_BYTES
    }

    fn charge_work(&self, work: usize) -> bool {
        let Ok(left) = self.budget.get() else {
            return false;
        };
        let Some(left) = left.checked_sub(work) else {
            self.budget.set(Err(DecodeLimit::Work));
            return false;
        };
        self.budget.set(Ok(left));
        true
    }

    fn interpolation_state(&self) -> State<'a> {
        let d = self.decoder;
        let mut state = State::new(d, &d.interpolation, true);
        state.budget = self.budget.clone();
        state
    }

    /// Whether `src` starts, or when `whole` is, the expression of an f-string interpolation.
    /// It is lexed inside its braces, so a line break in it is joined as the parser joins it
    /// (#2571). Canonical text has no space at either end of it and no line break.
    fn interpolation(&mut self, src: &str, whole: bool) -> bool {
        let src = if self.strict { src } else { src.trim_start() };
        if self.strict
            && (src.starts_with(char::is_whitespace)
                || src.contains('\n')
                || whole && src.ends_with(char::is_whitespace))
        {
            return false;
        }
        if src.is_empty() {
            return !whole;
        }
        if let Some((base, s)) = &mut self.open
            && let Some(rest) = src.strip_prefix(base.as_str())
        {
            return s.probe(rest).is_some() && (!whole || s.complete_after(rest));
        }
        let mut state = self.interpolation_state();
        if whole {
            state.advance(src).is_some() && state.complete()
        } else {
            state.probe(src).is_some()
        }
    }

    /// Keeps `open` at the interpolation the text ends in, if any.
    fn follow_interpolation(&mut self, p: &Prefix) {
        let src = match &p.tail {
            Tail::Str(s) if s.prefix.contains(['f', 't']) => {
                let body = &self.tail[s.start + s.prefix.len() + if s.triple { 3 } else { 1 }..];
                open_interpolation(body, s.prefix.contains('r'))
            }
            _ => None,
        };
        let Some(src) = src.map(|t| if self.strict { t } else { t.trim_start() }) else {
            self.open = None;
            return;
        };
        if let Some((base, s)) = &mut self.open
            && let Some(rest) = src.strip_prefix(base.as_str())
        {
            if s.advance(rest).is_some() {
                base.push_str(rest);
            }
            return;
        }
        let mut s = Box::new(self.interpolation_state());
        if s.advance(src).is_some() {
            self.open = Some((src.to_owned(), s));
        } else {
            self.open = None;
        }
    }

    /// Whether the escapes of an f-string body so far are taken (13.1) and its interpolations start
    /// expressions, and those whose expression has ended are expressions.
    fn fstring_body(&mut self, body: &str, raw: bool) -> bool {
        let b = body.as_bytes();
        let mut k = 0;
        while k < b.len() {
            if b[k] == b'\\' && !raw {
                match escape(&body[k + 1..], Surface::Agent, true) {
                    Ok((_, len)) => k += 1 + len,
                    Err(BadEscape::Truncated) => return true,
                    Err(BadEscape::Refused { .. }) => return false,
                }
            } else if b[k..].starts_with(b"{{") || b[k..].starts_with(b"}}") {
                k += 2;
            } else if b[k] == b'{' {
                let (end, colon) = interpolation_end(b, k + 1);
                let src = &body[k + 1..colon.unwrap_or(end)];
                if !self.interpolation(src, end < b.len() || colon.is_some()) {
                    return false;
                }
                k = end + 1;
            } else {
                k += 1;
            }
        }
        true
    }

    fn classify(&self, toks: &[Token], settled: bool) -> Vec<Class> {
        let mut c = self.contract;
        let one = |(i, t): (usize, &Token)| {
            let keyword = c.step(&t.tok, toks.get(i + 1).map(|t| &t.tok));
            // The token after the last one is not known yet, so the last may still be a name.
            self.shaped(&t.tok, keyword && (settled || i + 1 < toks.len()))
        };
        toks.iter().enumerate().map(one).collect()
    }

    /// The token's classes, with names held to the shapes of 13.1 (E110, E112).
    fn shaped(&self, tok: &Tok, keyword: bool) -> Class {
        let (lit, mut terms) = token_class(tok, keyword);
        if let Tok::Name(w) = tok {
            let fits = !self.strict || w.len() <= MAX_WORD;
            for t in &mut terms {
                *t = t.filter(|t| match t {
                    Term::Name => fits && name_prefix(w) && !w.ends_with('_'),
                    Term::TypeName => fits && typename_prefix(w),
                    _ => true,
                });
            }
        }
        Class {
            lit: lit.and_then(|l| self.decoder.lits.get(l).copied()),
            terms,
        }
    }

    fn tk(&self, c: &Class) -> Tk {
        Tk {
            lit: c.lit.map(|i| self.decoder.names[usize::from(i)].clone()),
            terms: c.terms.into_iter().flatten().collect(),
        }
    }

    /// What the grammar takes after the settled tokens and `toks`; None when it does not take them.
    /// Tokens of one class give one answer, so each run of classes is parsed once.
    fn summary(&mut self, toks: &[Class]) -> Option<Rc<Summary<'a>>> {
        if let Some(s) = self.cache.get(toks) {
            return s.clone();
        }
        let shared = toks
            .iter()
            .zip(&self.pushed)
            .take_while(|(a, b)| a == b)
            .count();
        self.chart.truncate(self.base + shared);
        self.pushed.truncate(shared);
        for k in &toks[shared..] {
            if !self.chart.push(&self.tk(k)) {
                self.cache.insert(toks.to_vec(), None);
                return None;
            }
            self.pushed.push(*k);
        }
        let (lits, terms) = self.chart.expected();
        let at = self.chart.len();
        let mut levels = vec![(self.chart.expects_text(), self.chart.complete())];
        let dedent = self.tk(&layout(Term::Dedent));
        loop {
            match self.chart.try_push(&dedent) {
                Ok(true) => levels.push((self.chart.expects_text(), self.chart.complete())),
                Ok(false) => break,
                Err(_) => {
                    self.chart.truncate(at);
                    self.cache.insert(toks.to_vec(), None);
                    return None;
                }
            }
        }
        self.chart.truncate(at);
        let s = Rc::new(Summary {
            some: at > 0,
            lits,
            terms,
            levels,
        });
        self.cache.insert(toks.to_vec(), Some(s.clone()));
        Some(s)
    }

    /// Whether the settled text followed by `text` starts some module, and what may follow it.
    pub fn probe(&mut self, text: &str) -> Option<Probe> {
        if !self.charge(text.len(), 1) {
            return None;
        }
        let buf = [self.tail.as_str(), text].concat();
        let p = lex_prefix(&buf, &self.resume, false);
        if p.error || self.strict && (p.loose || p.single && !self.inner || !tidy(&buf, &p)) {
            return None;
        }
        let fstrings: Vec<(String, bool)> = p
            .tokens
            .iter()
            .filter_map(|t| match &t.tok {
                Tok::FStr { parts, .. } => Some(parts),
                _ => None,
            })
            .flatten()
            .filter_map(|part| match part {
                FPart::Expr { src, closed, .. } => Some((src.clone(), *closed)),
                FPart::Lit(_) => None,
            })
            .collect();
        for (src, closed) in fstrings {
            if !closed || !self.interpolation(&src, true) {
                return None;
            }
        }
        let toks = self.classify(&p.tokens, false);
        let n = toks.len();
        let mid = Probe {
            some: true,
            ..Probe::default()
        };
        let open = matches!(p.tail, Tail::Token)
            && matches!(
                p.tokens[n - 1].tok,
                Tok::Name(_) | Tok::Int(_) | Tok::Float(_) | Tok::Op(_)
            );
        if open {
            // Readings in which the last tokens are one token cut short.
            let dots = n >= 2
                && adjacent(&p.tokens[n - 2], &p.tokens[n - 1])
                && p.tokens[n - 2..].iter().all(|t| t.tok == Tok::Op("."));
            let float = split_float(&p.tokens).map(|drop| (drop, None));
            for (drop, lit) in float.into_iter().chain(dots.then_some((2, Some("...")))) {
                let fits = |s: Rc<Summary>| match lit {
                    Some(l) => s.lits.contains(&l),
                    None => s.expects(Term::Float),
                };
                if self.summary(&toks[..n - drop]).is_some_and(fits) {
                    return Some(mid);
                }
            }
        }
        let last = |i: usize| open && i + 1 == n;
        if !p
            .tokens
            .iter()
            .enumerate()
            .all(|(i, t)| radix_digits(&t.tok, !last(i)))
        {
            return None;
        }
        if let Some(probe) = self.reading(&p, &buf, &toks[..n - usize::from(open)], open) {
            return Some(probe);
        }
        // An operator cut short may become `=` or an augmented assignment, after which the contract
        // word before it is a name (R462).
        let (true, [.., before, last]) = (open, p.tokens.as_slice()) else {
            return None;
        };
        let (Tok::Op(o), Tok::Name(_)) = (&last.tok, &before.tok) else {
            return None;
        };
        if toks[n - 2].terms[0].is_some() {
            return None;
        }
        let assign = std::iter::once("=").chain(AUGOPS);
        for x in assign.filter(|x| x.len() > o.len() && x.starts_with(o)) {
            let mut alt = p.tokens.clone();
            alt[n - 1].tok = Tok::Op(x);
            let alt = self.classify(&alt, false);
            if alt[n - 2] != toks[n - 2] && self.reading(&p, &buf, &alt[..n - 1], open).is_some() {
                return Some(mid);
            }
        }
        None
    }

    /// The probe of `p` when the grammar reads its tokens before an open last one as `closed`.
    fn reading(&mut self, p: &Prefix, buf: &str, closed: &[Class], open: bool) -> Option<Probe> {
        let s = self.summary(closed)?;
        let ok = match &p.tail {
            Tail::Line(w) => return self.line(p, *w, &s),
            Tail::Gap => true,
            Tail::Comment => p.depth > 0 || p.after_newline || s.expects(Term::Newline),
            Tail::Str(open) => self.open_str(buf, open, &s),
            Tail::Token if open => self.open_token(&p.tokens[p.tokens.len() - 1].tok, &s, closed),
            Tail::Token => true,
        };
        ok.then_some(Probe {
            some: true,
            ..Probe::default()
        })
    }

    /// At a line start after `w` columns of indentation: some block level must take a token at
    /// `w` or deeper.
    fn line(&self, p: &Prefix, w: u32, s: &Summary) -> Option<Probe> {
        let top = p.indents[p.indents.len() - 1];
        let levels = p.indents.iter().rev().zip(&s.levels);
        let ok = s.expects(Term::Indent) && w <= top + 4
            || levels
                .into_iter()
                .any(|(level, (text, _))| *text && w <= *level);
        let complete = s.levels.get(p.indents.len() - 1).is_some_and(|l| l.1);
        // Outside the strict mask the line can still turn out blank.
        (ok || complete && w == 0 || !self.strict).then_some(Probe {
            line_start: w == 0,
            complete,
            some: s.some,
        })
    }

    /// Whether the last token, which more input may extend, starts a token the grammar takes here.
    fn open_token(&mut self, tok: &Tok, s: &Summary, before: &[Class]) -> bool {
        match tok {
            Tok::Name(w) => {
                let room = !self.strict || w.len() < MAX_WORD;
                let prefix = w.to_ascii_lowercase();
                let string = w.len() <= 2 && prefix.chars().all(|c| "rbcft".contains(c));
                s.lits.iter().any(|l| l.starts_with(w.as_str()))
                    || s.expects(Term::Name) && name_prefix(w) && (room || !w.ends_with('_'))
                    || s.expects(Term::TypeName) && typename_prefix(w)
                    || string && ['"', '\''].iter().any(|q| self.takes_str(&prefix, *q, s))
            }
            Tok::Int(_) => s.expects(Term::Int) || s.expects(Term::Float),
            // `1.` is a float at the end of the text, and an integer before a field name.
            Tok::Float(t) => {
                let int = [before, &[layout(Term::Int)]].concat();
                let field = |s: Rc<Summary>| s.lits.contains(&".");
                s.expects(Term::Float) || t.ends_with('.') && self.summary(&int).is_some_and(field)
            }
            Tok::Op(o) => {
                s.lits.iter().any(|l| l.starts_with(o) && OPS.contains(l))
                    || *o == "." && s.expects(Term::Float)
            }
            _ => true,
        }
    }

    fn takes_str(&self, prefix: &str, quote: char, s: &Summary) -> bool {
        (!self.strict || self.inner || quote == '"' || prefix == "c")
            && str_terms(prefix, quote).iter().any(|t| s.expects(*t))
    }

    fn open_str(&mut self, buf: &str, open: &OpenStr, s: &Summary) -> bool {
        let body = &buf[open.start + open.prefix.len() + if open.triple { 3 } else { 1 }..];
        let inside = match (open.prefix.as_str(), open.quote) {
            ("c", '\'') => char_prefix(body),
            (p, _) if p.contains(['f', 't']) => self.fstring_body(body, p.contains('r')),
            (p, _) if p.contains(['r', 'b']) => true,
            ("c", _) => open_text(body, Surface::Agent).is_some_and(|(v, _)| !v.contains('\0')),
            _ => open_text(body, Surface::Agent).is_some(),
        };
        inside && self.takes_str(&open.prefix, open.quote, s)
    }

    /// Extends the text. None, with nothing changed, when no module starts with the result.
    pub fn advance(&mut self, text: &str) -> Option<Probe> {
        if self.tail.len().saturating_add(text.len()) > MAX_UNSETTLED_BYTES {
            if self.limit().is_none() {
                self.budget.set(Err(DecodeLimit::UnsettledBytes));
            }
            return None;
        }
        let probe = self.probe(text)?;
        if !self.charge(text.len(), 2) {
            return None;
        }
        let old_tail_len = self.tail.len();
        self.tail.push_str(text);
        let p = lex_prefix(&self.tail, &self.resume, true);
        self.follow_interpolation(&p);
        if let Some(cut) = p.marks.len().checked_sub(UNSETTLED).map(|i| &p.marks[i]) {
            self.chart.truncate(self.base);
            let mut c = self.contract;
            for (i, t) in p.tokens[..cut.tokens].iter().enumerate() {
                let keyword = c.step(&t.tok, p.tokens.get(i + 1).map(|t| &t.tok));
                let tk = self.tk(&self.shaped(&t.tok, keyword));
                if self.chart.try_push(&tk) != Ok(true) {
                    self.chart.truncate(self.base);
                    self.pushed.clear();
                    self.cache.clear();
                    self.tail.truncate(old_tail_len);
                    return None;
                }
            }
            self.contract = c;
            self.resume = cut.resume.clone();
            self.tail.drain(..cut.at);
            self.base = self.chart.len();
            self.pushed.clear();
            self.cache.clear();
        }
        Some(probe)
    }

    /// Whether the text so far is a whole module.
    pub fn complete(&mut self) -> bool {
        self.complete_after("")
    }

    /// Whether the text so far followed by `text` is a whole module.
    fn complete_after(&mut self, text: &str) -> bool {
        if !self.charge(text.len(), 1) {
            return false;
        }
        let buf = [self.tail.as_str(), text].concat();
        let p = lex_prefix(&buf, &self.resume, false);
        if p.error
            || p.depth > usize::from(self.inner)
            || matches!(p.tail, Tail::Str(_))
            || !p.tokens.iter().all(|t| radix_digits(&t.tok, true))
        {
            return false;
        }
        let mut toks = self.classify(&p.tokens, true);
        if !p.after_newline {
            toks.push(layout(Term::Newline));
        }
        let ends = |s: Rc<Summary>| s.levels.get(p.indents.len() - 1).is_some_and(|l| l.1);
        self.summary(&toks).is_some_and(ends)
    }

    /// For each vocabulary entry, whether the text may continue with it.
    pub fn mask(&mut self, vocab: &Vocab) -> Vec<bool> {
        self.mask_after(vocab, &[])
    }

    /// As `mask`, after `pending`, the bytes of a character cut short at the end of the text.
    fn mask_after(&mut self, vocab: &Vocab, pending: &[u8]) -> Vec<bool> {
        if !self.charge(pending.len(), 1) {
            return vec![false; vocab.entries.len()];
        }
        // Inside a comment or a string, an entry that cannot end it continues it.
        let p = lex_prefix(&self.tail, &self.resume, false);
        let inert: Box<dyn Fn(&str) -> bool> = match p.tail {
            Tail::Comment => Box::new(|t| !t.contains(|c| c == '\n' || forbidden(c))),
            Tail::Str(s) if !(s.prefix == "c" && s.quote == '\'') => {
                // In an f-string, braces start or end an interpolation, and inside one every entry
                // is probed.
                let body = &self.tail[s.start + s.prefix.len() + if s.triple { 3 } else { 1 }..];
                let fstring = s.prefix.contains(['f', 't']);
                let raw = s.prefix.contains(['r', 'b']);
                let literal = if fstring {
                    in_literal(body, s.prefix.contains('r'))
                } else {
                    raw || open_text(body, Surface::Agent).is_some_and(|(_, cut)| !cut)
                };
                Box::new(move |t| {
                    literal
                        && !t.contains(|c| {
                            c == s.quote
                                || c == '\\'
                                || c == '\n' && !s.triple
                                || fstring && (c == '{' || c == '}')
                        })
                })
            }
            _ => Box::new(|_| false),
        };
        // Every start of a viable text is viable, so an entry is out when its first character is, or
        // an entry it starts with.
        let mut first: Map<char, bool> = Map::default();
        let mut out = vec![false; vocab.entries.len()];
        for &i in &vocab.order {
            let e = &vocab.entries[i];
            if !self.charge_work(e.len().saturating_add(pending.len()).max(1)) {
                break;
            }
            let t = match pending {
                [] => text_of(e),
                _ if e.is_empty() => None,
                _ => text_of(&[pending, e].concat()).map(|t| Cow::Owned(t.into_owned())),
            };
            let Some(c) = t.as_deref().and_then(|t| t.chars().next()) else {
                continue;
            };
            let t = t.as_deref().unwrap_or_default();
            if self.tail.len().saturating_add(t.len()) > MAX_UNSETTLED_BYTES {
                continue;
            }
            out[i] = inert(t)
                || vocab.prefix[i].is_none_or(|p| out[p])
                    && *first
                        .entry(c)
                        .or_insert_with(|| self.probe(c.encode_utf8(&mut [0; 4])).is_some())
                    && (t.len() == c.len_utf8() || self.probe(t).is_some());
            if self.limit().is_some() {
                break;
            }
        }
        if self.limit().is_some() {
            out.fill(false);
        }
        out
    }
}

/// The expression so far of the interpolation an f-string body so far ends in, before any format
/// spec.
fn open_interpolation(body: &str, raw: bool) -> Option<&str> {
    let b = body.as_bytes();
    let mut k = 0;
    while k < b.len() {
        match b[k] {
            b'\\' if !raw => k = past_escape(body, k),
            b'{' | b'}' if b.get(k + 1) == Some(&b[k]) => k += 2,
            b'{' => {
                let (end, colon) = interpolation_end(b, k + 1);
                if end >= b.len() && colon.is_none() {
                    return Some(&body[k + 1..]);
                }
                k = end + 1;
            }
            _ => k += 1,
        }
    }
    None
}

/// Where an f-string body goes on after the escape whose backslash is at `k`: past it, taken or
/// not, or at the end when the end cuts it short. The brace of `\u{...}` opens nothing.
fn past_escape(body: &str, k: usize) -> usize {
    match escape(&body[k + 1..], Surface::Agent, true) {
        Ok((_, len)) | Err(BadEscape::Refused { len, .. }) => k + 1 + len,
        Err(BadEscape::Truncated) => body.len(),
    }
}

/// Whether an f-string body so far ends outside its interpolations, and not after a `{` or `}` that
/// the next character may double, nor inside an escape the next character may refuse.
fn in_literal(body: &str, raw: bool) -> bool {
    let b = body.as_bytes();
    let mut k = 0;
    while k < b.len() {
        match b[k] {
            b'\\' if !raw => match escape(&body[k + 1..], Surface::Agent, true) {
                Ok((_, len)) | Err(BadEscape::Refused { len, .. }) => k += 1 + len,
                Err(BadEscape::Truncated) => return false,
            },
            b'{' | b'}' if b.get(k + 1) == Some(&b[k]) => k += 2,
            b'{' => k = interpolation_end(b, k + 1).0 + 1,
            _ => k += 1,
        }
    }
    k == b.len() && !body.ends_with(['{', '}'])
}

/// `bytes` as text for a probe: its whole characters, then, when the last one is cut short, a
/// character that completes it. A non-ASCII character may stand only in a string or a comment, and
/// a comment refuses the E105 characters, so the first completion that is not one stands for them
/// all. None when `bytes` is not UTF-8 cut short at most inside its last character.
fn text_of(bytes: &[u8]) -> Option<Cow<'_, str>> {
    let (head, cut) = match std::str::from_utf8(bytes) {
        Ok(t) => return Some(Cow::Borrowed(t)),
        Err(e) if e.error_len().is_none() => bytes.split_at(e.valid_up_to()),
        Err(_) => return None,
    };
    let (len, lead) = match cut[0] {
        0xC0..=0xDF => (2, cut[0] & 0x1F),
        0xE0..=0xEF => (3, cut[0] & 0x0F),
        _ => (4, cut[0] & 0x07),
    };
    let known = cut[1..]
        .iter()
        .fold(u32::from(lead), |cp, b| cp << 6 | u32::from(b & 0x3F));
    let free = 6 * (len - cut.len()) as u32;
    let least = [0x80, 0x800, 0x1_0000][len - 2];
    let mut chars = ((known << free).max(least)..=(known << free | ((1 << free) - 1)))
        .filter_map(char::from_u32)
        .filter(|c| c.encode_utf8(&mut [0; 4]).as_bytes().starts_with(cut));
    let first = chars.clone().next()?;
    let c = chars.find(|c| !forbidden(*c)).unwrap_or(first);
    let head = std::str::from_utf8(head).expect("valid up to the cut");
    Some(Cow::Owned(format!("{head}{c}")))
}

/// A tokenizer's vocabulary, indexed by token id. An entry is bytes: a byte-level tokenizer has
/// entries that hold part of a character.
pub struct Vocab {
    entries: Vec<Vec<u8>>,
    /// Each entry's longest proper prefix that is also an entry.
    prefix: Vec<Option<usize>>,
    /// The ids, shortest entry first, so a prefix comes before the entries it starts.
    order: Vec<usize>,
}

/// An entry is too long for the decoder's unfinished token limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VocabEntryTooLong {
    pub id: usize,
    pub bytes: usize,
}

impl std::fmt::Display for VocabEntryTooLong {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "vocabulary entry {} has {} bytes; the limit is {MAX_UNSETTLED_BYTES}",
            self.id, self.bytes
        )
    }
}

impl std::error::Error for VocabEntryTooLong {}

impl Vocab {
    pub fn new(entries: Vec<Vec<u8>>) -> Result<Self, VocabEntryTooLong> {
        for (id, entry) in entries.iter().enumerate() {
            if entry.len() > MAX_UNSETTLED_BYTES {
                return Err(VocabEntryTooLong {
                    id,
                    bytes: entry.len(),
                });
            }
        }
        let mut edges = HashMap::new();
        let mut terminal = vec![None];
        let mut finish = Vec::with_capacity(entries.len());
        // Create all paths first so a prefix can use the final id even when entries repeat.
        for (i, entry) in entries.iter().enumerate() {
            let mut node = 0;
            for &byte in entry {
                node = *edges.entry((node, byte)).or_insert_with(|| {
                    let node = terminal.len();
                    terminal.push(None);
                    node
                });
            }
            terminal[node] = Some(i);
            finish.push(node);
        }
        let prefix = entries
            .iter()
            .zip(finish)
            .map(|(entry, end)| {
                let (mut node, mut prefix) = (0, None);
                for &byte in entry {
                    node = edges[&(node, byte)];
                    if node != end && terminal[node].is_some() {
                        prefix = terminal[node];
                    }
                }
                prefix
            })
            .collect();
        let mut order: Vec<usize> = (0..entries.len()).collect();
        order.sort_by_key(|i| entries[*i].len());
        Ok(Vocab {
            entries,
            prefix,
            order,
        })
    }

    /// A vocabulary of whole texts.
    pub fn of_text(entries: Vec<String>) -> Result<Self, VocabEntryTooLong> {
        Vocab::new(entries.into_iter().map(String::into_bytes).collect())
    }

    pub fn entries(&self) -> &[Vec<u8>] {
        &self.entries
    }
}

const OPEN: &str = "```yag\n";
const CLOSE: &str = "```\n";

/// A reply that is exactly one fenced module, as the benchmark harness asks for: the opening
/// fence, a module with at least one token, and the closing fence at a line start.
pub struct Fenced<'a> {
    state: State<'a>,
    /// Bytes of the opening fence written.
    opened: usize,
    /// Bytes of the closing fence written.
    closed: usize,
    /// The module may close here.
    ready: bool,
    /// The bytes of a character cut short at the end of the reply.
    pending: Vec<u8>,
}

impl<'a> Fenced<'a> {
    pub fn new(state: State<'a>) -> Fenced<'a> {
        Fenced {
            state,
            opened: 0,
            closed: 0,
            ready: false,
            pending: Vec::new(),
        }
    }

    /// A terminal resource refusal, distinct from a reply that cannot continue grammatically.
    pub fn limit(&self) -> Option<DecodeLimit> {
        self.state.limit()
    }

    /// The closing fence is written; only the end of the reply may follow.
    pub fn done(&self) -> bool {
        self.closed >= 3
    }

    fn step(&mut self, text: &str, commit: bool) -> bool {
        if self.limit().is_some() {
            return false;
        }
        let mut next = (self.opened, self.closed, self.ready);
        let mut body = text;
        if next.0 < OPEN.len() {
            let rest = &OPEN[next.0..];
            let k = rest.len().min(body.len());
            if rest.as_bytes()[..k] != body.as_bytes()[..k] {
                return false;
            }
            next.0 += k;
            body = &body[k..];
        }
        if !body.is_empty() && next.1 == 0 {
            let whole = if commit {
                self.state.advance(body)
            } else {
                self.state.probe(body)
            };
            if let Some(p) = whole {
                next.2 = p.line_start && p.complete && p.some;
                body = "";
            } else {
                let Some(tick) = body.find('`') else {
                    return false;
                };
                let head = &body[..tick];
                let ready = match self.state.probe(head) {
                    _ if head.is_empty() => next.2,
                    Some(p) => p.line_start && p.complete && p.some,
                    None => false,
                };
                if !ready {
                    return false;
                }
                if commit && !head.is_empty() && self.state.advance(head).is_none() {
                    return false;
                }
                body = &body[tick..];
            }
        }
        if !body.is_empty() {
            if !CLOSE[next.1..].starts_with(body) {
                return false;
            }
            next.1 += body.len();
        }
        if commit {
            (self.opened, self.closed, self.ready) = next;
        }
        true
    }

    /// Whether the reply may continue with `bytes`, which may end inside a character.
    pub fn viable(&mut self, bytes: &[u8]) -> bool {
        if !self
            .state
            .charge(self.pending.len().saturating_add(bytes.len()), 1)
        {
            return false;
        }
        let all = [self.pending.as_slice(), bytes].concat();
        text_of(&all).is_some_and(|t| self.step(&t, false))
    }

    /// Extends the reply by the longest part of `bytes` that keeps it viable; returns its length.
    pub fn feed(&mut self, bytes: &[u8]) -> usize {
        for (i, b) in bytes.iter().enumerate() {
            let all = [self.pending.as_slice(), &[*b]].concat();
            let fits = match String::from_utf8(all) {
                Ok(c) => self.step(&c, true),
                Err(e) if self.viable(&[*b]) => {
                    self.pending = e.into_bytes();
                    continue;
                }
                Err(_) => false,
            };
            if !fits {
                return i;
            }
            self.pending.clear();
        }
        bytes.len()
    }

    pub fn mask(&mut self, vocab: &Vocab) -> Vec<bool> {
        if self.opened < OPEN.len() || self.closed > 0 {
            return vocab
                .entries
                .iter()
                .map(|t| !t.is_empty() && self.viable(t))
                .collect();
        }
        let mut out = self.state.mask_after(vocab, &self.pending);
        for (ok, t) in out.iter_mut().zip(&vocab.entries) {
            if self.limit().is_some() {
                break;
            }
            if !*ok {
                if !self.state.charge_work(t.len().max(1)) {
                    break;
                }
                *ok = t.contains(&b'`') && self.viable(t);
            }
        }
        if self.limit().is_some() {
            out.fill(false);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grammar::grammar;
    use std::path::Path;

    #[test]
    fn inert_vocabulary_entries_consume_the_work_budget() {
        let decoder = Decoder::new(false);
        let mut fenced = Fenced::new(decoder.start());
        let head = b"```yag\ndef f() -> str:\n    return \"";
        assert_eq!(fenced.feed(head), head.len());
        let vocab = Vocab::new(vec![vec![b'a'; 16]; 2]).unwrap();
        assert_eq!(fenced.mask(&vocab), vec![true, true]);
        fenced.state.budget.set(Ok(fenced.state.tail.len() + 16));
        assert_eq!(fenced.mask(&vocab), vec![false, false]);
        assert_eq!(fenced.limit(), Some(DecodeLimit::Work));
    }

    fn corpus() -> Vec<(String, String)> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let dirs = [
            "conformance/yag/pass",
            "conformance/yag/run",
            "conformance/golden",
            "bench/r567/oracle",
        ];
        let mut out = Vec::new();
        let mut stack: Vec<_> = dirs.iter().map(|d| root.join(d)).collect();
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
                let p = e.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|x| x == "yag") {
                    let src = std::fs::read_to_string(&p).unwrap();
                    out.push((p.display().to_string(), src));
                }
            }
        }
        // The canonical examples of `yan skill`, which the R567 harness sends as its shots (#4151).
        let skill = root.join("crates/yan-cli/skill.md");
        let text = std::fs::read_to_string(&skill).unwrap();
        for (i, block) in text.split("```yag\n").skip(1).enumerate() {
            let src = &block[..block.find("```").unwrap()];
            out.push((format!("{}#{}", skill.display(), i + 1), src.to_owned()));
        }
        out.sort();
        out
    }

    /// The byte at which the text stops being the start of a module, or whether it is a whole one.
    fn run(d: &Decoder, src: &str) -> Result<bool, usize> {
        let mut s = d.start();
        for (i, c) in src.char_indices() {
            s.advance(c.encode_utf8(&mut [0; 4])).ok_or(i)?;
        }
        Ok(s.complete())
    }

    fn accepts(d: &Decoder, src: &str) -> bool {
        run(d, src) == Ok(true)
    }

    /// Whether the strict parser reports no error.
    fn parses(src: &str) -> bool {
        crate::parse("t.yag", src, true)
            .1
            .iter()
            .all(|d| d.severity != yan_diag::Severity::Error)
    }

    /// Whether the parser finds a mix that needs parentheses (E101).
    fn mixes(src: &str) -> bool {
        crate::parse("t.yag", src, true)
            .1
            .iter()
            .any(|d| d.code == "E101")
    }

    /// As `accepts`, fed a line at a time.
    fn accepts_lines(d: &Decoder, src: &str) -> bool {
        let mut s = d.start();
        src.split_inclusive('\n').all(|l| s.advance(l).is_some()) && s.complete()
    }

    #[test]
    fn every_prefix_of_a_module_is_viable() {
        let (d, g) = (Decoder::new(false), grammar());
        let files: Vec<_> = corpus()
            .into_iter()
            .filter(|(_, s)| g.accepts(s) && !mixes(s))
            .collect();
        assert!(files.len() > 40, "{} files", files.len());
        // Character by character for every third file, line by line for all.
        let fed = |(i, (_, s)): &(usize, &(String, String))| {
            accepts_lines(&d, s) && (i % 3 > 0 || accepts(&d, s))
        };
        let bad: Vec<_> = files
            .iter()
            .enumerate()
            .filter(|f| !fed(f))
            .map(|(_, f)| f)
            .map(|(p, s)| format!("{p}: {:?}", run(&d, s).map_err(|i| &s[..i])))
            .collect();
        assert!(bad.is_empty(), "{bad:#?}");
    }

    #[test]
    fn strict_takes_formatted_modules() {
        let d = Decoder::new(true);
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let (bench, skill) = (
            root.join("bench/r567"),
            root.join("crates/yan-cli/skill.md"),
        );
        let files: Vec<_> = corpus()
            .into_iter()
            .filter(|(p, _)| {
                Path::new(p).starts_with(&bench) || p.starts_with(&*skill.to_string_lossy())
            })
            .collect();
        assert!(files.len() >= 15, "{} files", files.len());
        for (p, s) in files {
            assert_eq!(run(&d, &s).map_err(|i| &s[..i]), Ok(true), "{p}");
        }
    }

    /// One line's indent changed, one word deleted, or two words swapped.
    fn mutants(src: &str, seed: usize) -> Vec<String> {
        let lines: Vec<&str> = src.lines().collect();
        let code: Vec<usize> = (0..lines.len())
            .filter(|&i| {
                let t = lines[i].trim_start();
                !t.is_empty() && !t.starts_with('#') && !t.contains('"')
            })
            .collect();
        if code.is_empty() {
            return Vec::new();
        }
        let li = code[seed % code.len()];
        let indent = &lines[li][..lines[li].len() - lines[li].trim_start().len()];
        let words: Vec<&str> = lines[li].split_whitespace().collect();
        let with = |l: String| {
            let mut v: Vec<String> = lines.iter().map(|l| (*l).to_owned()).collect();
            v[li] = l;
            v.join("\n") + "\n"
        };
        let mut out = vec![
            with(format!("  {}", lines[li])),
            with(lines[li].trim_start().to_owned()),
        ];
        if words.len() > 1 {
            let mut w = words.clone();
            w.remove(seed % words.len());
            out.push(with(format!("{indent}{}", w.join(" "))));
            let mut w = words.clone();
            w.swap(seed % (words.len() - 1), seed % (words.len() - 1) + 1);
            out.push(with(format!("{indent}{}", w.join(" "))));
        }
        out
    }

    #[test]
    fn agrees_with_the_recognizer_on_mutants() {
        let (d, g) = (Decoder::new(false), grammar());
        let (mut rejected, mut differ) = (0, Vec::new());
        for (n, (_, src)) in corpus().iter().filter(|(_, s)| g.accepts(s)).enumerate() {
            for m in (0..2).flat_map(|k| mutants(src, n * 7 + k * 13 + 3)) {
                let want = g.accepts(&m) && !mixes(&m);
                rejected += usize::from(!want);
                if accepts_lines(&d, &m) != want {
                    differ.push(format!("recognizer {want}:\n{m}"));
                }
            }
        }
        assert!(rejected >= 100, "{rejected} rejected");
        assert!(
            differ.is_empty(),
            "{} differ:\n{}",
            differ.len(),
            differ[..differ.len().min(5)].join("\n---\n")
        );
    }

    /// Random expressions over every operator: the mask takes one exactly when the parser does.
    /// Every parameter list and class pattern of up to four items: the mask takes one exactly when
    /// the parser accepts its order (R428).
    #[test]
    fn orders_agree_with_the_parser() {
        let d = Decoder::new(true);
        let mut differ = Vec::new();
        let mut lists = |items: &[&str], shape: &dyn Fn(&str) -> String| {
            let mut n = 0;
            for len in 0..=4 {
                for mut k in 0..items.len().pow(len) {
                    let mut list = Vec::new();
                    for i in 0..len {
                        list.push(items[k % items.len()].replace('#', &i.to_string()));
                        k /= items.len();
                    }
                    let src = shape(&list.join(", "));
                    n += usize::from(parses(&src));
                    if accepts(&d, &src) != parses(&src) {
                        differ.push(src);
                    }
                }
            }
            n
        };
        let params = |l: &str| format!("def f({l}) -> int:\n    return 0\n");
        let taken = lists(&["a#: int", "/", "**k#: int"], &params);
        let pattern = |l: &str| {
            format!(
                "def f(p: int) -> int:\n    match p:\n        case P({l}):\n            return 1\n    return 0\n"
            )
        };
        let matched = lists(&["#", "y#=_"], &pattern);
        assert!(taken > 20 && matched > 10, "{taken} {matched}");
        assert!(differ.is_empty(), "{differ:#?}");
    }

    #[test]
    fn mixes_agree_with_the_parser() {
        const OPS: [&str; 20] = [
            "and", "or", "+", "-", "*", "/", "//", "%", "@", "**", "|", "^", "&", "<<", ">>", "==",
            "<", "in", "is", "else",
        ];
        const ATOMS: [&str; 4] = ["x", "1", "(x + 1)", "f(x)"];
        const PREFIX: [&str; 5] = ["", "", "-", "not ", "~"];
        // `%` mixes with `*`, `/` and `//` only, as 13.2 lists and `yan fmt` prints.
        assert!(mixes("y: int = x % 2 * x\n") && mixes("y: int = x * 2 % x\n"));
        assert!(!mixes("y: int = x % 2 @ x\n") && !mixes("y: int = x @ 2 % x\n"));
        let d = Decoder::new(true);
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut rand = move |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as usize % n
        };
        let (mut taken, mut refused, mut differ) = (0, 0, Vec::new());
        for _ in 0..4000 {
            let mut e = format!("{}{}", PREFIX[rand(5)], ATOMS[rand(4)]);
            for _ in 0..1 + rand(3) {
                let next = format!("{}{}", PREFIX[rand(5)], ATOMS[rand(4)]);
                e = match rand(8) {
                    0 => format!("{e} if {next} else x"),
                    _ => format!("{e} {} {next}", OPS[rand(OPS.len())]),
                };
            }
            let src = format!("y: int = {e}\n");
            let want = crate::parse("t.yag", &src, true)
                .1
                .iter()
                .all(|d| d.severity != yan_diag::Severity::Error);
            if want {
                taken += 1;
            } else {
                refused += usize::from(mixes(&src));
            }
            if accepts(&d, &src) != want {
                differ.push(format!("parser {want}: {e}"));
            }
        }
        assert!(
            taken > 500 && refused > 500,
            "{taken} taken, {refused} mixes"
        );
        assert!(
            differ.is_empty(),
            "{} differ:\n{}",
            differ.len(),
            differ[..differ.len().min(20)].join("\n")
        );
    }

    #[test]
    fn interpolations_are_expressions() {
        let d = Decoder::new(true);
        let stops = |src: &str| run(&d, src).map_err(|i| src[i..].to_owned());
        let takes = |e: &str| stops(&format!("y: str = {e}\n"));
        for e in [
            r#"f"{x + 1} and {d['k']:>10} {{x}}""#,
            r#"t"{f(x, y)}{x.y}""#,
            r#"f"{f'{x}'}""#,
            r#"f"{[x for x in xs]}""#,
        ] {
            assert_eq!(takes(e), Ok(true), "{e}");
        }
        // Refused where the parser refuses, and where canonical text differs.
        for (e, rest) in [
            (r#"f"{x +}""#, "}\"\n"),
            (r#"f"{x )}""#, ")}\"\n"),
            (r#"f"{a and b or c}""#, "or c}\"\n"),
            (r#"f"{}""#, "}\"\n"),
            (r#"f"{x""#, "\"\n"),
            (r#"f"{ x}""#, " x}\"\n"),
            (r#"f"{x }""#, "}\"\n"),
            (r#"f"{d["k"]}""#, "\"k\"]}\"\n"),
        ] {
            assert_eq!(takes(e), Err(rest.into()), "{e}");
        }
        // The loose mask takes what the parser takes.
        let loose = Decoder::new(false);
        for (e, ok) in [
            (r#"f"{ x }""#, true),
            (r#"f"{x +}""#, false),
            (r#"f"{x""#, false),
            // A line break in an interpolation is joined, as in any bracket (#2571).
            ("f\"\"\"{x\n + 1}\"\"\"", true),
            ("f\"\"\"{(x,\n  x)}\"\"\"", true),
            ("f\"\"\"{x\n y}\"\"\"", false),
        ] {
            let src = format!("y: str = {e}\n");
            assert_eq!(accepts(&loose, &src), ok, "{e}");
            assert_eq!(parses(&src), ok, "{e}");
        }
    }

    /// Random interpolations: the mask takes one exactly when the parser does.
    #[test]
    fn interpolations_agree_with_the_parser() {
        const PARTS: [&str; 16] = [
            "x", "1", " ", "+", "-", "*", "(", ")", "[", "]", ",", ".y", "and", "or", "'a'", ":",
        ];
        let d = Decoder::new(false);
        let mut seed = 0x2545_f491_4f6c_dd1d_u64;
        let mut rand = move |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as usize % n
        };
        let (mut taken, mut differ) = (0, Vec::new());
        for _ in 0..6000 {
            let e: Vec<&str> = (0..1 + rand(5)).map(|_| PARTS[rand(PARTS.len())]).collect();
            let src = format!("y: str = f\"<{}>\"\n", e.join(" ")).replace(['<', '>'], "");
            let src = src.replacen("f\"", "f\"{", 1).replacen("\"\n", "}\"\n", 1);
            if src.replace(" ", "").contains("()") {
                continue; // `()` is a tuple to the parser and not to 13.2
            }
            let want = parses(&src);
            taken += usize::from(want);
            if accepts(&d, &src) != want {
                differ.push(format!("parser {want}: {src}"));
            }
        }
        assert!(taken > 150, "{taken} taken");
        assert!(
            differ.is_empty(),
            "{} differ:\n{}",
            differ.len(),
            differ[..differ.len().min(20)].join("")
        );
    }

    #[test]
    fn layout_and_words() {
        let d = Decoder::new(true);
        let stops = |src: &str| run(&d, src).map_err(|i| src[i..].to_owned());
        let head = "def f(x: int) -> int:\n";
        assert_eq!(stops(&format!("{head}    return x\n")), Ok(true));
        // A body is indented, by exactly four columns, and a dedent returns to an open block.
        assert_eq!(
            stops(&format!("{head}return x\n")),
            Err("return x\n".into())
        );
        assert_eq!(
            stops(&format!("{head}  return x\n")),
            Err("return x\n".into())
        );
        assert_eq!(
            stops(&format!("{head}     return x\n")),
            Err(" return x\n".into())
        );
        assert_eq!(
            stops(&format!(
                "{head}    if x > 0:\n        return x\n  return 0\n"
            )),
            Err("return 0\n".into())
        );
        assert_eq!(
            stops(&format!("{head}    return x\n        return x\n")),
            Err("    return x\n".into())
        );
        // Reserved words are not names, and words do not fuse.
        assert_eq!(
            stops(&format!("{head}    return = x\n")),
            Err("= x\n".into())
        );
        assert_eq!(stops("defmain() -> int:\n"), Err("() -> int:\n".into()));
        assert_eq!(stops(&format!("{head}    returnx\n")), Ok(true));
        // A contract word before `%=` is a name, though `%` alone would make it a keyword (R462).
        assert_eq!(
            stops(&format!("{head}    pre %= 1\n    return x\n")),
            Ok(true)
        );
        // Name shapes (E110, E112) and soft keywords.
        assert_eq!(
            stops(&format!("{head}    my__x = 1\n")),
            Err("_x = 1\n".into())
        );
        assert_eq!(
            stops(&format!("{head}    HTTPError\n")),
            Err("TTPError\n".into())
        );
        assert_eq!(
            stops(&format!(
                "{head}    pre x > 0\n    match = x\n    return match\n"
            )),
            Ok(true)
        );
        assert_eq!(
            stops(&format!("{head}    x = 1\n    pre x > 0\n")),
            Err("x > 0\n".into())
        );
        // Lines join inside brackets; a statement cannot end inside one.
        assert_eq!(
            stops(&format!("{head}    return f(\n        x,\n    )\n")),
            Ok(true)
        );
        assert_eq!(stops(&format!("{head}    return (x\n")), Ok(false));
        // Tokens cut at any character.
        assert_eq!(
            stops("x: float = 1e-9\ny: float = 1.5 + .5\nz: int = 1 .real\n"),
            Ok(true)
        );
        assert_eq!(stops("x: int = 1 !\n"), Err("\n".into()));
        assert_eq!(stops("x: int = 1  +   2\n"), Err(" 2\n".into()));
        assert_eq!(stops("x: str = 'a'\n"), Err("'a'\n".into()));
        assert_eq!(stops("x: char = c'ab'\n"), Err("b'\n".into()));
        assert_eq!(stops("\n\n\n\nx: int = 1\n"), Err("\nx: int = 1\n".into()));
        // A radix literal has at least one digit, and only digits of its radix.
        assert_eq!(stops("x: int = 0x1F + 0o_7 + 0B10\n"), Ok(true));
        assert_eq!(stops("x: int = 0x\n"), Err("\n".into()));
        assert_eq!(stops("x: int = 0b12\n"), Err("2\n".into()));
    }

    /// A walk that takes any viable character never reaches a text with no viable character.
    /// The mask leaves out an entry when an entry it starts with is out, which holds only while
    /// every start of a viable text is viable.
    #[test]
    fn viable_texts_have_viable_starts() {
        let d = Decoder::new(true);
        let head = "def f(x: int) -> int:\n";
        let mut s = d.start();
        s.advance(head).unwrap();
        // Whole, these were viable though their starts were not: canonical layout has no
        // single-quoted strings and no spaces before a line break.
        for t in [
            "    y = 'a'\n",
            "    y = 1 \n",
            "\n    \n",
            "    return x\n  \n",
        ] {
            assert!(s.probe(t).is_none(), "{t:?}");
        }
        let g = grammar();
        let files: Vec<_> = corpus()
            .into_iter()
            .filter(|(_, s)| g.accepts(s) && accepts(&d, s))
            .collect();
        let extras = ["'+',", " %=", " //= 1", "\n \n", "   \n", " '#'", "\n\n\n"];
        for (path, src) in files.iter().step_by(5) {
            let cuts: Vec<usize> = src.char_indices().map(|(i, _)| i).step_by(37).collect();
            for &cut in &cuts {
                let mut s = d.start();
                s.advance(&src[..cut]).unwrap();
                let ahead = src[cut..].char_indices().map(|(i, c)| i + c.len_utf8());
                let windows = ahead.take(12).map(|end| &src[cut..cut + end]);
                for t in windows.chain(extras) {
                    if s.probe(t).is_none() {
                        continue;
                    }
                    for (k, _) in t.char_indices().skip(1) {
                        let start = &t[..k];
                        assert!(
                            s.probe(start).is_some(),
                            "{path} at {cut}: {t:?} is viable but {start:?} is not"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn no_dead_ends() {
        let d = Decoder::new(true);
        let alphabet =
            Vocab::of_text((' '..='~').chain(['\n']).map(String::from).collect()).unwrap();
        let g = grammar();
        let files: Vec<_> = corpus()
            .into_iter()
            .filter(|(_, s)| g.accepts(s) && accepts(&d, s))
            .collect();
        let mut seed = 0x2545_f491_4f6c_dd1d_u64;
        let mut rand = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as usize
        };
        for (path, src) in files.iter().step_by(13) {
            let mut cut = rand() % src.len();
            while !src.is_char_boundary(cut) {
                cut -= 1;
            }
            let mut s = d.start();
            s.advance(&src[..cut])
                .unwrap_or_else(|| panic!("{path}: prefix {cut}"));
            let mut text = src[..cut].to_owned();
            for _ in 0..60 {
                let mask = s.mask(&alphabet);
                let live: Vec<&str> = alphabet
                    .entries()
                    .iter()
                    .zip(&mask)
                    .filter(|(_, m)| **m)
                    .map(|(c, _)| std::str::from_utf8(c).unwrap())
                    .collect();
                assert!(!live.is_empty(), "{path}: dead end after\n{text}");
                let c = live[rand() % live.len()];
                s.advance(c).expect("a masked character");
                text.push_str(c);
            }
        }
    }

    #[test]
    fn an_open_escape_masks_only_what_it_takes() {
        let d = Decoder::new(true);
        let alphabet =
            Vocab::of_text((' '..='~').chain(['\n']).map(String::from).collect()).unwrap();
        for prefix in [
            "def f():\n    x = \"a\\",
            "def f():\n    x = f\"a\\",
            "def f():\n    x = \"a\\x4",
        ] {
            let mut s = d.start();
            s.advance(prefix).expect(prefix);
            let mask = s.mask(&alphabet);
            for (c, m) in alphabet.entries().iter().zip(&mask) {
                let c = std::str::from_utf8(c).unwrap();
                let mut t = d.start();
                t.advance(prefix).expect(prefix);
                assert_eq!(*m, t.advance(c).is_some(), "{prefix:?} then {c:?}");
            }
            let e = alphabet.entries().iter().position(|c| c == b"e").unwrap();
            assert_eq!(mask[e], prefix.ends_with("x4"), "{prefix:?} then \"e\"");
        }
    }

    #[test]
    fn mask_over_a_vocabulary() {
        let d = Decoder::new(true);
        let vocab: Vec<String> = [
            "    ",
            "    return",
            "return",
            "  x",
            " ",
            "\n",
            "#",
            "        ",
            "    pre x",
            "\"\"\"",
            "    f\"",
            "```",
        ]
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
        let vocab = Vocab::of_text(vocab).unwrap();
        let mut s = d.start();
        s.advance("def f(x: int) -> int:\n").unwrap();
        let allowed: Vec<&str> = vocab
            .entries()
            .iter()
            .zip(s.mask(&vocab))
            .filter(|(_, m)| *m)
            .map(|(t, _)| std::str::from_utf8(t).unwrap())
            .collect();
        assert_eq!(
            allowed,
            ["    ", "    return", " ", "\n", "#", "    pre x", "    f\""]
        );
    }

    #[test]
    fn characters_cut_across_entries() {
        let d = Decoder::new(true);
        let head = "```yag\ndef f() -> str:\n    ";
        let tail = "return \"é→😀\"  # ünï\n```";
        let all = [head, tail].concat().into_bytes();
        let mut f = Fenced::new(d.start());
        for chunk in all.chunks(1) {
            assert!(f.viable(chunk), "{chunk:?}");
            assert_eq!(f.feed(chunk), 1);
        }
        assert!(f.done());
        // Outside a string or comment no character but ASCII stands; the cut byte is refused.
        let mut f = Fenced::new(d.start());
        f.feed(head.as_bytes());
        assert!(!f.viable("é".as_bytes()) && !f.viable(&"é".as_bytes()[..1]));
        assert_eq!(f.feed(b"return \"\xC3"), 9);
        let vocab = Vocab::new(vec![
            vec![0xA9],
            b"\xA9\"".to_vec(),
            vec![0x41],
            vec![0xFF],
            "😀".as_bytes()[..2].to_vec(),
        ])
        .unwrap();
        assert_eq!(f.mask(&vocab), [true, true, false, false, false]);
        // A comment takes any character but the E105 ones, such as a bidirectional override.
        let mut f = Fenced::new(d.start());
        f.feed([head, "return 1  # "].concat().as_bytes());
        assert!(f.viable(&"é".as_bytes()[..1]) && !f.viable("\u{202E}".as_bytes()));
    }

    #[test]
    fn fenced_reply() {
        let d = Decoder::new(true);
        let reply = "```yag\ndef f(x: int) -> int:\n    return x\n```";
        let mut f = Fenced::new(d.start());
        assert_eq!(f.feed(reply.as_bytes()), reply.len());
        assert!(f.done());
        assert!(!f.viable(b"x") && f.viable(b"\n"));
        // No empty module, no fence inside a block's line, nothing but the fence first.
        let mut f = Fenced::new(d.start());
        assert_eq!(f.feed(b"```yag\n```"), "```yag\n".len());
        assert_eq!(
            f.feed(b"def f() -> int:\n    return 1```"),
            "def f() -> int:\n    return 1".len()
        );
        assert!(f.viable(b"\n```") && f.viable(b"\n``") && !f.viable(b"\n    ```"));
        assert_eq!(Fenced::new(d.start()).feed(b"Here is"), 0);
        let mut f = Fenced::new(d.start());
        assert!(f.viable(b"```yag\ndef") && !f.viable(b"```py") && !f.viable(b"```yag\n  def"));
    }

    /// A comma list in a subscript (13.2 `postfix`, #2830): the mask takes it as the parser
    /// does, in both modes, and refuses a trailing comma or a slice in the list.
    #[test]
    fn a_comma_list_in_a_subscript() {
        let d = Decoder::new(true);
        let stops = |src: &str| run(&d, src).map_err(|i| src[i..].to_owned());
        for src in [
            "y: str = json.dump[dict[str, int]](s)\n",
            "y: int = e[1, 2]\n",
            "def f():\n    e[i, j] = 3\n",
        ] {
            assert!(parses(src), "{src}");
            assert_eq!(stops(src), Ok(true), "{src}");
        }
        for (src, rest) in [
            ("y: int = e[1, 2,]\n", "]\n"),
            ("y: int = e[1, 2:3]\n", ":3]\n"),
        ] {
            assert_eq!(stops(src), Err(rest.into()), "{src}");
        }
        assert!(!parses("y: int = e[1, 2,]\n") && !parses("y: int = e[1, 2:3]\n"));
        let loose = Decoder::new(false);
        assert!(accepts(&loose, "y: int = e[1,  2]\n"));
        assert!(!accepts(&loose, "y: int = e[1, 2,]\n"));
    }
}

#[cfg(test)]
mod resource_tests {
    use super::*;

    #[test]
    fn vocabulary_keeps_longest_prefix_and_last_duplicate() {
        let vocab = Vocab::new(vec![
            b"abc".to_vec(),
            b"a".to_vec(),
            b"ab".to_vec(),
            b"ab".to_vec(),
            vec![],
        ])
        .unwrap();
        assert_eq!(vocab.prefix, [Some(3), None, Some(1), Some(1), None]);
        assert_eq!(
            Vocab::new(vec![vec![0; MAX_UNSETTLED_BYTES + 1]])
                .err()
                .unwrap()
                .id,
            0
        );
    }

    #[test]
    fn feed_tracks_open_interpolation_and_reports_exhaustion() {
        let d = Decoder::new(true);
        let mut f = Fenced::new(d.start());
        let head = b"```yag\ndef f(x: int) -> str:\n    return f\"{x";
        assert_eq!(f.feed(head), head.len());
        assert_eq!(
            f.state.open.as_ref().map(|(src, _)| src.as_str()),
            Some("x")
        );
        f.state.budget.set(Ok(1));
        assert_eq!(f.feed(b"+"), 0);
        assert_eq!(f.limit(), Some(DecodeLimit::Work));

        let mut state = d.start();
        assert!(
            state
                .advance(&"x".repeat(MAX_UNSETTLED_BYTES + 1))
                .is_none()
        );
        assert_eq!(state.limit(), Some(DecodeLimit::UnsettledBytes));
    }
}
