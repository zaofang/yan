//! Diagnostic records (spec 18.2) and their line rendering (R294).

use serde::{Deserialize, Serialize};

pub const SCHEMA: u32 = 1;
pub const DEFAULT_MAX_ERRORS: usize = 10;

#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize,
)]
pub struct Span {
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

/// The linker moves the spans of an item copied from another module this many lines down, so the
/// copy is told apart from the module's own items; `Span::unlinked` undoes it.
pub const PULLED: u32 = 10_000_000;

impl Span {
    /// Whether the span is in an item copied from another module.
    pub fn is_pulled(self) -> bool {
        self.line >= PULLED
    }

    /// The span in its own module's lines.
    pub fn unlinked(self) -> Span {
        if self.is_pulled() {
            Span {
                line: self.line - PULLED,
                end_line: self.end_line.saturating_sub(PULLED),
                ..self
            }
        } else {
            self
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Error,
    Warning,
    Note,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub schema: u32,
    pub code: String,
    pub severity: Severity,
    pub item: String,
    pub file: String,
    pub span: Span,
    pub message: String,
    pub notes: Vec<String>,
    pub fixes: Vec<serde_json::Value>,
    pub counterexample: Option<serde_json::Value>,
    pub quote: String,
    /// Secondary spans, each with what happened there (R290).
    #[serde(default)]
    pub labels: Vec<Label>,
    /// Nested notes (R290), such as the habit behind the diagnostic (R662).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub children: Vec<Child>,
    /// A follow-on error the driver stops on and does not report: its cause may be in a module
    /// the link could not read, whose own errors the build reports (#3862). Not part of the record.
    #[serde(skip)]
    pub follow_on: bool,
    /// The dotted path of the module of this package whose copied item the diagnostic is about,
    /// while its span is still `PULLED` lines down; the driver puts it on that module's file
    /// (RFC 0187 D2). Not part of the record.
    #[serde(skip)]
    pub module: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Child {
    pub kind: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lang: Option<String>,
    pub text: String,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Label {
    pub span: Span,
    pub text: String,
    /// The file the span is in, when it is not the diagnostic's own: a label at an item of
    /// another module (R290).
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub file: String,
    /// The dotted path of the module whose copied item holds the span, while the span is still
    /// `PULLED` lines down; the driver turns it into `file`. Not part of the record.
    #[serde(skip)]
    pub module: String,
}

impl Label {
    pub fn new(span: Span, text: impl Into<String>) -> Self {
        Self {
            span,
            text: text.into(),
            ..Self::default()
        }
    }

    /// `line:col`, after `file:` when the label is in another file than its diagnostic.
    fn place(&self) -> String {
        if self.file.is_empty() {
            format!("{}:{}", self.span.line, self.span.col)
        } else {
            format!("{}:{}:{}", self.file, self.span.line, self.span.col)
        }
    }
}

impl Diagnostic {
    pub fn error(
        code: &str,
        file: &str,
        span: Span,
        quote: &str,
        message: impl Into<String>,
    ) -> Self {
        Self {
            schema: SCHEMA,
            code: code.to_owned(),
            severity: Severity::Error,
            item: String::new(),
            file: file.to_owned(),
            span,
            message: message.into(),
            notes: Vec::new(),
            fixes: Vec::new(),
            counterexample: None,
            quote: quote.to_owned(),
            labels: Vec::new(),
            children: Vec::new(),
            follow_on: false,
            module: String::new(),
        }
    }

    /// The item the diagnostic is in. One in the function that draws the argument of a test's
    /// parameter (`test_f._yan_p`, RFC 0131) is in the test, where its text stands.
    pub fn with_item(mut self, item: impl Into<String>) -> Self {
        self.item = item.into();
        if let Some(at) = self.item.find("._yan_") {
            self.item.truncate(at);
        }
        self
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Add a nested note (R290): `notes` keeps its text too, so a reader of the record's notes
    /// sees it.
    pub fn push_child(&mut self, child: Child) {
        self.notes.push(child.text.clone());
        self.children.push(child);
    }

    /// The notes that are not the text of a child, which renders on its own.
    fn own_notes(&self) -> impl Iterator<Item = &String> {
        self.notes
            .iter()
            .filter(|n| !self.children.iter().any(|c| c.text == **n))
    }

    pub fn with_label(mut self, span: Span, text: impl Into<String>) -> Self {
        self.labels.push(Label::new(span, text));
        self
    }

    /// Adds a one-edit fix that replaces `search` at `span` with `text` (R292).
    pub fn with_fix(
        self,
        applicability: Applicability,
        title: impl Into<String>,
        span: Span,
        search: &str,
        text: &str,
    ) -> Self {
        self.with_fix_edits(applicability, title, &[(span, search, text)])
    }

    /// A fix of several edits, each replacing `search` at its span with its text.
    pub fn with_fix_edits(
        mut self,
        applicability: Applicability,
        title: impl Into<String>,
        edits: &[(Span, &str, &str)],
    ) -> Self {
        let edits: Vec<_> = edits
            .iter()
            .map(|(s, search, text)| serde_json::json!({"span": s, "search": search, "text": text}))
            .collect();
        self.fixes.push(serde_json::json!({
            "title": title.into(),
            "applicability": applicability,
            "edits": edits,
        }));
        self
    }

    /// A fix that replaces the text `search` of every span in `spans` with `text`.
    pub fn with_edits(
        mut self,
        applicability: Applicability,
        title: impl Into<String>,
        spans: &[Span],
        search: &str,
        text: &str,
    ) -> Self {
        let edits: Vec<_> = spans
            .iter()
            .map(|s| serde_json::json!({"span": s, "search": search, "text": text}))
            .collect();
        self.fixes.push(serde_json::json!({
            "title": title.into(),
            "applicability": applicability,
            "edits": edits,
        }));
        self
    }

    /// `[#n ] code path:line:col[ item:][ `quote`] message { | note } { | kind: old -> new }`
    /// (R294, R650). A label renders as the note `text at line:col`, or `text at path:line:col`
    /// when it is in another file. A child, such as a habit (R662), is left out (R290).
    pub fn render_line(&self, id: Option<usize>) -> String {
        let mut out = String::new();
        if let Some(n) = id {
            out.push_str(&format!("#{n} "));
        }
        out.push_str(&format!(
            "{} {}:{}:{}",
            self.code, self.file, self.span.line, self.span.col
        ));
        if !self.item.is_empty() {
            out.push_str(&format!(" {}:", self.item));
        }
        if !self.quote.is_empty() {
            out.push_str(&format!(" `{}`", self.quote));
        }
        out.push(' ');
        out.push_str(&self.message);
        for l in &self.labels {
            out.push_str(&format!(" | {} at {}", l.text, l.place()));
        }
        for note in self.own_notes() {
            out.push_str(" | ");
            out.push_str(note);
        }
        out.push_str(&self.fix_text());
        terminal_text(&out).into_owned()
    }

    /// The line form's fix part: ` | kind: old -> new` for each fix (R294).
    fn fix_text(&self) -> String {
        let mut out = String::new();
        for fix in &self.fixes {
            let kind = match fix["applicability"].as_str() {
                Some("auto") => "fix",
                Some("choice") => "maybe",
                Some("template") => "fill",
                _ => continue,
            };
            let edit = &fix["edits"][0];
            if let (Some(old), Some(new)) = (edit["search"].as_str(), edit["text"].as_str()) {
                out.push_str(&format!(" | {kind}: {old} -> {new}"));
            }
        }
        out
    }
}

/// The line form of `diags` (R294): one with the code and fix of an earlier one in the same item
/// collapses into that one's line as ` (+k like this at l:c, ...)`. One with no fix keeps its own
/// line.
pub fn render_lines(diags: &[Diagnostic]) -> Vec<String> {
    let mut groups: Vec<(&Diagnostic, String, Vec<Span>)> = Vec::new();
    for d in diags {
        let fix = d.fix_text();
        let group = groups.iter_mut().find(|(h, f, _)| {
            !fix.is_empty() && *f == fix && h.code == d.code && h.file == d.file && h.item == d.item
        });
        match group {
            Some(g) => g.2.push(d.span),
            None => groups.push((d, fix, Vec::new())),
        }
    }
    groups
        .into_iter()
        .map(|(d, _, more)| {
            let mut line = d.render_line(None);
            if !more.is_empty() {
                let at: Vec<String> = more
                    .iter()
                    .map(|s| format!("{}:{}", s.line, s.col))
                    .collect();
                line.push_str(&format!(
                    " (+{} like this at {})",
                    more.len(),
                    at.join(", ")
                ));
            }
            line
        })
        .collect()
}

pub mod habit;
pub mod wrap;

mod generated {
    include!(concat!(env!("OUT_DIR"), "/messages.rs"));
}

/// The message for `key` in `messages.toml` with each `{name}` replaced by its argument, in one
/// pass, so an argument holding braces is kept as it is; `{{` and `}}` are literal braces. A key
/// or placeholder with no entry is a bug in the caller, so it panics.
pub fn message(key: &str, args: &[(&str, &str)]) -> String {
    let template = generated::template(key).unwrap_or_else(|| panic!("no message template {key}"));
    let mut out = String::with_capacity(template.len());
    let mut rest = template;
    while let Some(i) = rest.find(['{', '}']) {
        out.push_str(&rest[..i]);
        let tail = &rest[i..];
        if tail.starts_with("{{") || tail.starts_with("}}") {
            out.push_str(&tail[..1]);
            rest = &tail[2..];
            continue;
        }
        let close = tail
            .find('}')
            .filter(|_| tail.starts_with('{'))
            .unwrap_or_else(|| panic!("unbalanced brace in {key}"));
        let name = &tail[1..close];
        let (_, value) = args
            .iter()
            .find(|(n, _)| *n == name)
            .unwrap_or_else(|| panic!("unfilled placeholder {{{name}}} in {key}"));
        out.push_str(value);
        rest = &tail[close + 1..];
    }
    out.push_str(rest);
    out
}

const CATALOGUE: &str = include_str!("../../../spec/25-diagnostics-catalogue.md");

/// The section 25 entry for `code`: its meaning and the spec sections it cites.
pub fn catalogue(code: &str) -> Option<(String, &'static str)> {
    CATALOGUE.lines().find_map(|l| {
        let cells: Vec<&str> = l.split('|').map(str::trim).collect();
        match cells.as_slice() {
            ["", c, meaning, rest @ ..] if *c == code => {
                let meaning = meaning.replace("* new*", "").replace("*new*", "");
                Some((
                    meaning.trim().to_owned(),
                    rest.first().copied().unwrap_or(""),
                ))
            }
            _ => None,
        }
    })
}

/// Represent controls in diagnostic data as visible escapes. Layout and styling are
/// added separately by the renderers.
fn terminal_text(text: &str) -> std::borrow::Cow<'_, str> {
    let escape = |c: char| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}');
    if !text.contains(escape) {
        return text.into();
    }
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        if escape(c) {
            out.extend(c.escape_debug());
        } else {
            out.push(c);
        }
    }
    out.into()
}

const LENIENT: &str =
    include_str!("../../../spec/14-agent-semantics-canonical-form-and-lenient-reader.md");

/// What `yan explain` prints for `code`: its section 25 entry; for a lenient-reader note listed
/// there only in a range, its 14.4 row; else the range row of section 25 that covers it.
pub fn explanation(code: &str) -> Option<(String, &'static str)> {
    catalogue(code)
        .or_else(|| {
            rows(LENIENT).find_map(|r| match r.as_slice() {
                [c, input, output, ..] if c == code => Some((
                    format!("the lenient reader reads {input} as {output}"),
                    "14.4",
                )),
                _ => None,
            })
        })
        .or_else(|| {
            rows(CATALOGUE).find_map(|r| {
                let (lo, hi) = r.first()?.split_once(" to ")?;
                let num = |c: &str| {
                    let n = c.strip_prefix(&lo[..1])?;
                    (n.len() == lo.len() - 1).then(|| n.parse::<u32>().ok())?
                };
                let (a, b, n) = (num(lo)?, num(hi)?, num(code)?);
                (a..=b)
                    .contains(&n)
                    .then(|| (r[1].replace("*new*", "").trim().to_owned(), ""))
            })
        })
}

/// The cells of each table row in `doc`, an escaped `\|` kept as `|`.
fn rows(doc: &'static str) -> impl Iterator<Item = Vec<String>> {
    doc.lines().filter_map(|l| {
        let l = l.strip_prefix('|')?.replace("\\|", "\u{0}");
        Some(
            l.split('|')
                .map(|c| c.trim().replace('\u{0}', "|"))
                .collect(),
        )
    })
}

impl Diagnostic {
    /// The prose rendering for people (R296): header, location, excerpt with the primary span
    /// and labels, notes, each fix as a diff, and the `yan explain` pointer. `src` is the
    /// file's text.
    pub fn render_prose(&self, src: &str) -> String {
        self.render_prose_with(src, |_| None)
    }

    /// [`Self::render_prose`], where `other` gives the text of another file a label is in, so
    /// the label is shown in an excerpt of that file under a `:::` location; a label whose file
    /// `other` does not give is shown at its location alone.
    pub fn render_prose_with<'a>(
        &self,
        src: &str,
        other: impl Fn(&str) -> Option<&'a str>,
    ) -> String {
        let lines: Vec<&str> = src.lines().collect();
        // Glyph first, so the severity reads without colour (Workshop Standard L5).
        let (glyph, kind) = match self.severity {
            Severity::Error => ("✗", "error"),
            Severity::Warning => ("▲", "warning"),
            Severity::Note => ("◆", "note"),
        };
        let title = catalogue(&self.code).map_or_else(|| self.message.clone(), |(m, _)| m);
        let mut marks: Vec<(Span, char, &str)> = vec![(self.span, '^', self.message.as_str())];
        marks.extend(
            self.labels
                .iter()
                .filter(|l| l.file.is_empty())
                .map(|l| (l.span, '-', l.text.as_str())),
        );
        marks.sort_by_key(|(s, ..)| (s.line, s.col));
        let width = marks
            .iter()
            .map(|(s, ..)| s.line)
            .chain(self.labels.iter().map(|l| l.span.line))
            .max()
            .unwrap_or(1)
            .to_string()
            .len();
        let pad = " ".repeat(width);
        let title = terminal_text(&title);
        let code = terminal_text(&self.code);
        let file = terminal_text(&self.file);
        let mut out = format!(
            "{glyph} {kind}[{code}]: {title}\n{pad}--> {file}:{}:{}\n{pad} |\n",
            self.span.line, self.span.col
        );
        excerpt(&mut out, &lines, marks, &pad, width);
        for l in self.labels.iter().filter(|l| !l.file.is_empty()) {
            out += &format!("{pad} ::: {}\n", terminal_text(&l.place()));
            match other(&l.file) {
                Some(text) => {
                    out += &format!("{pad} |\n");
                    let lines: Vec<&str> = text.lines().collect();
                    excerpt(
                        &mut out,
                        &lines,
                        vec![(l.span, '-', l.text.as_str())],
                        &pad,
                        width,
                    );
                }
                None => out += &format!("{pad} | {}\n", terminal_text(&l.text)),
            }
        }
        for note in self.own_notes() {
            out += &format!("{pad} = note: {}\n", terminal_text(note));
        }
        for fix in &self.fixes {
            let kind = match fix["applicability"].as_str() {
                Some("auto") => "fix",
                Some("choice") => "maybe",
                _ => "fill",
            };
            let title = terminal_text(fix["title"].as_str().unwrap_or(""));
            out += &format!("{pad} = {kind}: {title}\n");
            for e in fix["edits"].as_array().into_iter().flatten() {
                let at = e["span"]["line"].as_u64().unwrap_or(0) as usize;
                let (Some(line), Some(search), Some(text)) = (
                    lines.get(at.wrapping_sub(1)),
                    e["search"].as_str(),
                    e["text"].as_str(),
                ) else {
                    continue;
                };
                let col = e["span"]["col"].as_u64().unwrap_or(1) as usize - 1;
                if line.get(col..col + search.len()) == Some(search) {
                    let new = format!("{}{text}{}", &line[..col], &line[col + search.len()..]);
                    out += &format!("{pad}   - {}\n", terminal_text(line));
                    for added in new.split('\n') {
                        out += &format!("{pad}   + {}\n", terminal_text(added));
                    }
                }
            }
        }
        for c in &self.children {
            out += &format!("{pad} = note: {}\n", terminal_text(&c.text));
        }
        out += &format!("{pad} = more: yan explain {code}\n");
        out
    }
}

/// The excerpt lines of `lines` that `marks` fall on, each mark underlined below its line.
fn excerpt(
    out: &mut String,
    lines: &[&str],
    marks: Vec<(Span, char, &str)>,
    pad: &str,
    width: usize,
) {
    let mut shown = None;
    for (span, mark, text) in marks {
        let Some(line) = lines.get((span.line as usize).wrapping_sub(1)) else {
            continue;
        };
        if shown != Some(span.line) {
            *out += &format!("{:>width$} | {}\n", span.line, terminal_text(line));
            shown = Some(span.line);
        }
        let from = (span.col as usize).saturating_sub(1).min(line.len());
        let to = if span.end_line == span.line {
            (span.end_col as usize)
                .saturating_sub(1)
                .clamp(from + 1, line.len().max(from + 1))
        } else {
            line.len().max(from + 1)
        };
        // Span columns are byte offsets into the original source, not the escaped text.
        let from = line.floor_char_boundary(from);
        let to = line.ceil_char_boundary(to.min(line.len()));
        let indent = " ".repeat(terminal_text(&line[..from]).chars().count());
        let under = mark
            .to_string()
            .repeat(terminal_text(&line[from..to]).chars().count().max(1));
        let text = terminal_text(text);
        *out += &format!("{pad} | {indent}{under} {text}\n");
    }
}

/// How a fix may be applied (R292): `auto` keeps meaning, `choice` changes it, `template`
/// has typed holes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Applicability {
    Auto,
    Choice,
    Template,
}

/// Remaining work shared by all attempts within a single diagnostic or layout.
struct Work(usize);

impl Work {
    fn spend(&mut self, amount: usize) -> Option<()> {
        self.0 = self.0.checked_sub(amount)?;
        Some(())
    }
}

/// The source text a one-line span covers, when it lies within its line.
pub fn span_text(src: &str, at: Span) -> Option<&str> {
    if at.line != at.end_line {
        return None;
    }
    let line = src.lines().nth((at.line as usize).checked_sub(1)?)?;
    line.get((at.col as usize).checked_sub(1)?..(at.end_col as usize).checked_sub(1)?)
}

/// The quote for bytes `from..to` of `line` (R293): that text, extended outward by whole
/// tokens until it is no longer repeated in `item` or cannot grow. On budget exhaustion,
/// keep the original span text; it is still an exact source excerpt and may be ambiguous.
pub fn unique_quote<'a>(line: &'a str, from: usize, to: usize, item: &str) -> &'a str {
    const QUOTE_WORK: usize = 1024 * 1024;
    quote_with_budget(line, from, to, item, Work(QUOTE_WORK))
}

fn quote_with_budget<'a>(line: &'a str, from: usize, to: usize, item: &str, work: Work) -> &'a str {
    expand_quote(line, from, to, item, work).unwrap_or(&line[from..to])
}

fn expand_quote<'a>(
    line: &'a str,
    mut from: usize,
    mut to: usize,
    item: &str,
    mut work: Work,
) -> Option<&'a str> {
    // Trim the outer whitespace once so a failed token lookup cannot rescan it on each step.
    work.spend(line.len())?;
    let left = line.len() - line.trim_start().len();
    let right = line.trim_end().len();
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let next = |to| next_token(line.get(to..right)?, word);
    let prev = |from| next_token_back(line.get(left..from)?, word).map(|k| left + k);
    let mut repeated = |from: usize, to: usize| {
        work.spend(item.len().saturating_add(to - from))?;
        Some(item.matches(&line[from..to]).nth(1).is_some())
    };
    while from < to && repeated(from, to)? {
        let mut grew = false;
        if let Some(n) = next(to) {
            to += n;
            grew = true;
            if !repeated(from, to)? {
                break;
            }
        }
        if let Some(k) = prev(from) {
            from = k;
            grew = true;
        }
        if !grew {
            break;
        }
    }
    // Close brackets the quote opens or closes, so it never ends in a lone `(` or `)`.
    work.spend(line.len())?;
    loop {
        work.spend(to - from)?;
        let (open, close) = unmatched(&line[from..to]);
        if close > 0
            && let Some(k) = prev(from)
        {
            from = k;
        } else if open > 0
            && let Some(n) = next(to)
        {
            to += n;
        } else {
            break;
        }
    }
    Some(&line[from..to])
}

/// The brackets `s` opens and does not close, and closes without opening.
fn unmatched(s: &str) -> (usize, usize) {
    let (mut open, mut close) = (0usize, 0usize);
    for c in s.chars() {
        match c {
            '(' | '[' | '{' => open += 1,
            ')' | ']' | '}' if open > 0 => open -= 1,
            ')' | ']' | '}' => close += 1,
            _ => {}
        }
    }
    (open, close)
}

/// The byte length of the leading whitespace and first token of `s`.
fn next_token(s: &str, word: impl Fn(char) -> bool) -> Option<usize> {
    let ws = s.len() - s.trim_start().len();
    let rest = &s[ws..];
    let first = rest.chars().next()?;
    let len = if word(first) {
        rest.find(|c: char| !word(c)).unwrap_or(rest.len())
    } else {
        first.len_utf8()
    };
    Some(ws + len)
}

/// The byte offset in `s` where its last token, with the whitespace after it, starts.
fn next_token_back(s: &str, word: impl Fn(char) -> bool) -> Option<usize> {
    let end = s.trim_end().len();
    let last = s[..end].chars().next_back()?;
    Some(if word(last) {
        s[..end]
            .char_indices()
            .rfind(|&(_, c)| !word(c))
            .map_or(0, |(k, c)| k + c.len_utf8())
    } else {
        end - last.len_utf8()
    })
}

const NEAR_LIMIT: usize = 2;
const NEAR_WORK: usize = 1024 * 1024;

/// The candidates within edit distance 2 of `name`, nearest first, at most three (R651).
/// If comparison exceeds the work budget, omit suggestions; the original error still renders.
pub fn near<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Vec<&'a str> {
    near_with_budget(name, candidates, Work(NEAR_WORK)).unwrap_or_default()
}

fn near_with_budget<'a>(
    name: &str,
    candidates: impl IntoIterator<Item = &'a str>,
    mut work: Work,
) -> Option<Vec<&'a str>> {
    work.spend(name.len())?;
    let chars: Vec<char> = name.chars().collect();
    let mut hits = Vec::with_capacity(3);
    for candidate in candidates {
        // Charge even skipped candidates and the byte comparisons used for equality and ties.
        work.spend(candidate.len().saturating_add(1))?;
        if candidate == name || chars.len().abs_diff(candidate.chars().count()) > NEAR_LIMIT {
            continue;
        }
        work.spend(chars.len().saturating_mul(2 * NEAR_LIMIT + 1))?;
        let other: Vec<char> = candidate.chars().collect();
        let d = distance(&chars, &other);
        if d <= NEAR_LIMIT
            && let Err(i) = hits.binary_search(&(d, candidate))
            && i < 3
        {
            if hits.len() == 3 {
                hits.pop();
            }
            hits.insert(i, (d, candidate));
        }
    }
    Some(hits.into_iter().map(|(_, candidate)| candidate).collect())
}

/// Optimal string alignment distance capped at `NEAR_LIMIT + 1`. The caller has checked
/// the length difference. A path costing at most the limit cannot leave the diagonal band.
fn distance(a: &[char], b: &[char]) -> usize {
    const MID: usize = NEAR_LIMIT + 1;
    const ROW: usize = 2 * MID + 1;
    const FAR: usize = NEAR_LIMIT + 1;
    let mut older = [FAR; ROW];
    let mut prev = [FAR; ROW];
    for j in 0..=b.len().min(NEAR_LIMIT) {
        prev[MID + j] = j;
    }
    for i in 1..=a.len() {
        let mut row = [FAR; ROW];
        if i <= NEAR_LIMIT {
            row[MID - i] = i;
        }
        for j in i.saturating_sub(NEAR_LIMIT).max(1)..=(i + NEAR_LIMIT).min(b.len()) {
            let k = MID + j - i;
            let cost = usize::from(a[i - 1] != b[j - 1]);
            row[k] = (prev[k + 1] + 1)
                .min(row[k - 1] + 1)
                .min(prev[k] + cost)
                .min(FAR);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                row[k] = row[k].min(older[k] + 1);
            }
        }
        older = prev;
        prev = row;
    }
    prev[MID + b.len() - a.len()]
}

/// Sort by file, line, column, then code, and keep at most `max_errors` errors (18.2).
pub fn finish(mut diags: Vec<Diagnostic>, max_errors: usize) -> Vec<Diagnostic> {
    diags.sort_by(|a, b| {
        (&a.file, a.span.line, a.span.col, &a.code).cmp(&(
            &b.file,
            b.span.line,
            b.span.col,
            &b.code,
        ))
    });
    let mut errors = 0;
    diags.retain(|d| {
        if d.severity != Severity::Error {
            return true;
        }
        errors += 1;
        errors <= max_errors
    });
    diags
}

#[cfg(test)]
mod selftest {
    use super::*;

    fn at(line: u32, col: u32) -> Span {
        Span {
            line,
            col,
            end_line: line,
            end_col: col + 1,
        }
    }

    /// R294 (#3540): the same code and fix in one item collapse into the first line.
    #[test]
    fn the_same_code_and_fix_in_one_item_collapse_into_one_line() {
        let e200 = |line, item: &str| {
            Diagnostic::error("E200", "m.yag", at(line, 5), "", "cannot find `foo`")
                .with_item(item)
                .with_fix(
                    Applicability::Choice,
                    "call `food`",
                    at(line, 5),
                    "foo",
                    "food",
                )
        };
        let bare =
            Diagnostic::error("E200", "m.yag", at(9, 1), "", "cannot find `bar`").with_item("f");
        let lines = render_lines(&[
            e200(2, "f"),
            e200(4, "f"),
            e200(6, "g"),
            e200(7, "f"),
            bare.clone(),
        ]);
        assert_eq!(
            lines,
            [
                "E200 m.yag:2:5 f: cannot find `foo` | maybe: foo -> food (+2 like this at 4:5, 7:5)",
                "E200 m.yag:6:5 g: cannot find `foo` | maybe: foo -> food",
                "E200 m.yag:9:1 f: cannot find `bar`",
            ]
        );
        let twice = render_lines(&[bare.clone(), bare]);
        assert_eq!(
            twice.len(),
            2,
            "a diagnostic with no fix keeps its own line"
        );
    }

    #[test]
    fn explanation_reads_a_lenient_note_from_14_4_and_a_ranged_code_from_its_range() {
        let (m, s) = explanation("N12").expect("N12");
        assert_eq!(s, "14.4");
        assert!(
            m.contains("`s[i]` on a `str`") && m.contains("char_at"),
            "{m}"
        );
        let (m, _) = explanation("N10").expect("N10");
        assert!(m.contains("`x is None`"), "{m}");
        assert!(
            explanation("I998")
                .expect("I998")
                .0
                .starts_with("internal errors")
        );
        assert!(explanation("I002").expect("I002").0.contains("panic"));
        assert!(explanation(&format!("N{}", 99)).is_none());
        assert!(explanation("E0001").is_none());
        let r: Vec<_> = rows("| N1 | `T \\| None` | x |").collect();
        assert_eq!(r, [vec!["N1", "`T | None`", "x", ""]]);
    }

    #[test]
    fn unlinked_removes_the_linker_offset() {
        let s = at(PULLED + 20, 3);
        assert!(s.is_pulled());
        assert_eq!(s.unlinked(), at(20, 3));
        assert_eq!(at(20, 3).unlinked(), at(20, 3));
    }

    #[test]
    fn message_keeps_braces_in_an_argument() {
        assert_eq!(
            message("E024.reserved", &[("name", "{x}")]),
            "`{x}` is a reserved root name and cannot be a top-level module"
        );
    }

    #[test]
    fn message_doubled_braces_are_literal() {
        assert_eq!(
            message("W854", &[]),
            "Yan prints `${...}` literally; interpolate with `\\(...)`"
        );
    }

    /// The placeholder names of a template, sorted.
    fn placeholders(template: &str) -> Vec<String> {
        let mut out = Vec::new();
        let mut rest = template;
        while let Some(i) = rest.find(['{', '}']) {
            let tail = &rest[i..];
            if tail.starts_with("{{") || tail.starts_with("}}") {
                rest = &tail[2..];
                continue;
            }
            let close = tail.find('}').unwrap();
            out.push(tail[1..close].to_string());
            rest = &tail[close + 1..];
        }
        out.sort();
        out.dedup();
        out
    }

    /// The end of the string literal opening at `s[i]`.
    fn skip_str(s: &[u8], mut i: usize) -> usize {
        i += 1;
        while s[i] != b'"' {
            i += if s[i] == b'\\' { 2 } else { 1 };
        }
        i + 1
    }

    /// `(key, argument names)` of each `message` call in `src` whose key is a literal.
    fn message_calls(src: &str) -> Vec<(String, Vec<String>)> {
        let needle = concat!("message", "(\"");
        let s = src.as_bytes();
        let mut out = Vec::new();
        for (at, _) in src.match_indices(needle) {
            if src[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_') {
                continue;
            }
            let k = at + needle.len() - 1;
            let end = skip_str(s, k);
            let key = src[k + 1..end - 1].to_string();
            let Some(open) = src[end..].find('[').map(|j| end + j) else {
                continue;
            };
            let (mut i, mut depth, mut names) = (open + 1, 0, Vec::new());
            while depth > 0 || s[i] != b']' {
                match s[i] {
                    b'"' => {
                        let e = skip_str(s, i);
                        if depth == 1 && src[..i].trim_end().ends_with('(') {
                            names.push(src[i + 1..e - 1].to_string());
                        }
                        i = e;
                        continue;
                    }
                    b'(' | b'[' | b'{' => depth += 1,
                    b')' | b']' | b'}' => depth -= 1,
                    _ => {}
                }
                i += 1;
            }
            names.sort();
            names.dedup();
            out.push((key, names));
        }
        out
    }

    #[test]
    fn every_message_call_names_a_template_and_fills_it_and_every_template_is_used() {
        let crates = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap();
        // This file is skipped: its own tests call `message` with wrong arguments on purpose.
        let mut dirs = vec![crates.to_path_buf()];
        let mut bad = Vec::new();
        let mut all = String::new();
        while let Some(dir) = dirs.pop() {
            for entry in std::fs::read_dir(&dir).unwrap() {
                let p = entry.unwrap().path();
                if p.is_dir() {
                    dirs.push(p);
                } else if p.extension().is_some_and(|e| e == "rs") {
                    let src = std::fs::read_to_string(&p).unwrap();
                    all.push_str(&src);
                    if p.ends_with("yan-diag/src/lib.rs") {
                        continue;
                    }
                    for (key, names) in message_calls(&src) {
                        match generated::template(&key) {
                            None => bad.push(format!("{}: no template {key}", p.display())),
                            Some(t) if placeholders(t) != names => bad.push(format!(
                                "{}: {key} fills {names:?}, template has {:?}",
                                p.display(),
                                placeholders(t)
                            )),
                            Some(_) => {}
                        }
                    }
                }
            }
        }
        for key in generated::KEYS {
            if !all.contains(&format!("\"{key}\"")) {
                bad.push(format!("template {key} is used nowhere"));
            }
        }
        assert!(bad.is_empty(), "{}", bad.join("\n"));
    }

    #[test]
    fn message_fills_named_placeholders() {
        assert_eq!(
            message("E024.reserved", &[("name", "std")]),
            "`std` is a reserved root name and cannot be a top-level module"
        );
    }

    #[test]
    #[should_panic(expected = "unfilled placeholder")]
    fn message_rejects_a_missing_argument() {
        message("E024.reserved", &[]);
    }

    #[test]
    fn json_uses_spec_field_names() {
        let d = Diagnostic::error("E100", "a.yir", at(1, 2), "}", "unexpected token");
        let v = serde_json::to_value(&d).unwrap();
        assert_eq!(v["schema"], 1);
        assert_eq!(v["severity"], "error");
        assert_eq!(v["span"]["end_col"], 3);
        assert!(v["counterexample"].is_null());
    }

    #[test]
    fn line_rendering() {
        let d = Diagnostic::error(
            "E501",
            "src/p.yag",
            at(14, 9),
            "xs[i]",
            "index not proven in bounds",
        )
        .with_item("value")
        .with_note("a\nb");
        assert_eq!(
            d.render_line(Some(1)),
            "#1 E501 src/p.yag:14:9 value: `xs[i]` index not proven in bounds | a\\nb"
        );
    }

    #[test]
    fn line_rendering_omits_empty_item_and_quote() {
        let d = Diagnostic::error("P002", "m.yag", at(5, 1), "", "`t` matches 9 times");
        assert_eq!(d.render_line(None), "P002 m.yag:5:1 `t` matches 9 times");
        let d = Diagnostic::error("E101", "f.yag", at(6, 12), "a", "needs parentheses");
        assert_eq!(d.render_line(None), "E101 f.yag:6:12 `a` needs parentheses");
    }

    #[test]
    fn prose_shows_the_excerpt_labels_and_fix_as_a_diff() {
        let src = "def f(xs):\n    ys = xs\n    return len(xs)\n";
        let d = Diagnostic::error(
            "E413",
            "m.yag",
            at(2, 10),
            "= xs",
            "`xs` is used again later",
        )
        .with_label(at(3, 16), "used again")
        .with_fix(Applicability::Auto, "copy", at(2, 10), "xs", "xs.copy()");
        let d = Diagnostic {
            span: Span {
                end_col: 12,
                ..d.span
            },
            ..d
        };
        assert_eq!(
            d.render_prose(src),
            "✗ error[E413]: implicit copy of a heap-backed value (fix inserts `copy` or `share`)\n\
             \x20--> m.yag:2:10\n  |\n\
             2 |     ys = xs\n  |          ^^ `xs` is used again later\n\
             3 |     return len(xs)\n  |                - used again\n\
             \x20 = fix: copy\n    -     ys = xs\n    +     ys = xs.copy()\n\
             \x20 = more: yan explain E413\n"
        );
    }

    #[test]
    fn a_label_in_another_file_names_its_file() {
        let mut d = Diagnostic::error("E220", "src/main.yn", at(4, 1), "impl", "again")
            .with_label(at(2, 3), "here");
        d.labels.push(Label {
            file: "src/traits.yn".into(),
            ..Label::new(at(7, 1), "first implemented")
        });
        assert_eq!(
            d.render_line(None),
            "E220 src/main.yn:4:1 `impl` again | here at 2:3 | first implemented at src/traits.yn:7:1"
        );
        let v = serde_json::to_value(&d).unwrap();
        assert!(v["labels"][0].get("file").is_none());
        assert_eq!(v["labels"][1]["file"], "src/traits.yn");
        assert!(v["labels"][1].get("module").is_none());
        let src = "a\nb x\nc\nimpl T for R\n";
        let other = "x\nx\nx\nx\nx\nx\nimpl T for R\n";
        let prose = d.render_prose_with(src, |f| (f == "src/traits.yn").then_some(other));
        assert!(
            prose.contains(
                " ::: src/traits.yn:7:1\n  |\n7 | impl T for R\n  | - first implemented\n"
            ),
            "{prose}"
        );
        assert!(!prose.contains("2 | b x\n  |   - first"), "{prose}");
        let alone = d.render_prose(src);
        assert!(
            alone.contains(" ::: src/traits.yn:7:1\n  | first implemented\n"),
            "{alone}"
        );
    }

    #[test]
    fn terminal_controls_are_visible_in_diagnostic_text() {
        let mut d = Diagnostic::error("E-test", "a\rb.yag", at(1, 4), "\x1b", "bad\x1b name")
            .with_label(at(1, 1), "a\tlabel")
            .with_note("first\nsecond")
            .with_fix(Applicability::Auto, "fix\x07", at(1, 4), "x", "y\nz\x07");
        d.children.push(Child {
            kind: "note".into(),
            lang: None,
            text: "child\x7f".into(),
        });
        let prose = d.render_prose("\x1béx");
        assert!(prose.chars().all(|c| c == '\n' || !c.is_control()));
        for expected in [
            r"✗ error[E-test]: bad\u{1b} name",
            r"a\rb.yag:1:4",
            r"1 | \u{1b}éx",
            r"| ------ a\tlabel",
            r"  |        ^ bad\u{1b} name",
            r"note: first\nsecond",
            r"fix: fix\u{7}",
            r"- \u{1b}éx",
            r"+ \u{1b}éy",
            r"+ z\u{7}",
            r"note: child\u{7f}",
        ] {
            assert!(
                prose.contains(expected),
                "{expected:?} missing in {prose:?}"
            );
        }
        let line = d.render_line(None);
        assert!(line.chars().all(|c| !c.is_control()));
        assert!(line.contains(r"`\u{1b}` bad\u{1b} name"));
    }

    #[test]
    fn quotes_grow_by_tokens_until_unique() {
        let item = "def f(xs):\n    ys = xs\n    return len(xs)\n";
        let line = "    return len(xs)";
        assert_eq!(unique_quote(line, 15, 17, item), "len(xs)");
        let item = "f(&a, a)\ng(&a)\n";
        assert_eq!(unique_quote("g(&a)", 2, 4, item), "(&a)");
        assert_eq!(unique_quote(line, 4, 10, item), "return");
        let item = "a = 1\na = 1\n";
        assert_eq!(unique_quote("a = 1", 0, 1, item), "a = 1");
    }

    #[test]
    fn quote_budget_keeps_the_original_span() {
        let line = "collect(xs)";
        let item = "xs; collect(xs)";
        assert_eq!(unique_quote(line, 8, 10, item), "(xs)");
        assert_eq!(quote_with_budget(line, 8, 10, item, Work(32)), "xs");
        assert_eq!(unique_quote("α。β", 5, 7, "β; α。β"), "。β");
    }

    #[test]
    fn near_names_nearest_first() {
        let names = ["len", "lens", "length", "sort", "x"];
        assert_eq!(near("lenght", names), ["length"]);
        assert_eq!(near("lne", names), ["len", "lens"]);
        assert!(near("zzzzzz", names).is_empty());
    }

    #[test]
    fn near_uses_a_distance_two_band_and_a_shared_budget() {
        let prefix = "é".repeat(4096);
        let name = format!("{prefix}αβ");
        let swap = format!("{prefix}βα");
        let insert = format!("{prefix}αβγδ");
        let far = format!("{prefix}αβγδε");
        assert_eq!(
            near(
                &name,
                [insert.as_str(), far.as_str(), swap.as_str(), swap.as_str()]
            ),
            [swap.as_str(), insert.as_str()]
        );
        assert_eq!(
            near_with_budget("abc", ["abd"], Work(25)),
            Some(vec!["abd"])
        );
        assert_eq!(near_with_budget("abc", ["abd", "abe"], Work(25)), None);
    }

    #[test]
    fn line_rendering_shows_fixes() {
        let d = Diagnostic::error("E200", "f.yag", at(2, 12), "lenght", "cannot find `lenght`")
            .with_item("f")
            .with_fix(
                Applicability::Choice,
                "use `length`",
                at(2, 12),
                "lenght",
                "length",
            );
        assert_eq!(
            d.render_line(None),
            "E200 f.yag:2:12 f: `lenght` cannot find `lenght` | maybe: lenght -> length"
        );
        let v = serde_json::to_value(&d).unwrap();
        assert_eq!(v["fixes"][0]["applicability"], "choice");
    }

    #[test]
    fn finish_sorts_and_caps_errors_only() {
        let mut w = Diagnostic::error("W800", "a", at(9, 1), "x", "w");
        w.severity = Severity::Warning;
        let diags = vec![
            Diagnostic::error("E2", "a", at(2, 1), "x", "e"),
            w,
            Diagnostic::error("E1", "a", at(2, 1), "x", "e"),
            Diagnostic::error("E3", "a", at(1, 5), "x", "e"),
        ];
        let codes: Vec<_> = finish(diags, 2).into_iter().map(|d| d.code).collect();
        assert_eq!(codes, ["E3", "E1", "W800"]);
    }
}
