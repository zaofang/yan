//! The doc model of 18.9 (R310, R846 to R848, R1315): one record per doc position, parsed once
//! from the text as written into its summary, its prose and its tagged sections (RFC 0120 D6).
//! Every reader takes the record; none parses a doc's text or reads the source for it again.

/// A doc comment or docstring: the text as written and its parse.
#[derive(Clone, Debug, Default)]
pub struct Doc {
    /// The doc as written: a docstring's value, or the joined text of a run of `#:` or `---`
    /// lines without their markers. The printers print it; the fields below are read from it.
    pub text: String,
    /// The first sentence (R310).
    pub summary: String,
    /// The Markdown before the first tagged section, summary included.
    pub body: String,
    pub sections: Vec<Section>,
    /// The 1-based source line and byte column of the first byte of each line of `text`, for
    /// diagnostics on a doc; empty for a doc no source wrote.
    pub origin: Vec<(u32, u32)>,
}

/// Two docs are the same doc when their text is: everything else is read from it, and where it
/// was written is not part of what it says.
impl PartialEq for Doc {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Section {
    /// One of [`TAGS`].
    pub tag: &'static str,
    /// The line of the raw doc text that holds the tag, counted from 0.
    pub line: usize,
    /// The section's lines after its tag, dedented.
    pub text: String,
    /// The entries of an `Args:`, `Attributes:` or `Variants:` section, in written order.
    pub entries: Vec<Entry>,
}

/// `name: text`, or `name (type): text` in an `Args:` section (R846, R849).
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub name: String,
    /// The type written in parentheses after the name, if any.
    pub ty: Option<String>,
    /// The entry's text, continuation lines joined by spaces.
    pub text: String,
    /// The line of the raw doc text that holds the name, counted from 0.
    pub line: usize,
}

/// Tagged sections, in the order R310, R846 to R848 and R1280 list them.
pub const TAGS: [&str; 10] = [
    "Args",
    "Attributes",
    "Variants",
    "Returns",
    "Yields",
    "Fails",
    "Uses",
    "Panics",
    "Safety",
    "See also",
];

const ENTRY_TAGS: [&str; 3] = ["Args", "Attributes", "Variants"];

impl Doc {
    /// The doc of `text`, written nowhere in a source.
    pub fn new(text: impl Into<String>) -> Doc {
        parse(&text.into())
    }

    /// The doc of `text`, whose line `k` starts at `origin[k]` in its source.
    pub fn written(text: impl Into<String>, origin: Vec<(u32, u32)>) -> Doc {
        Doc {
            origin,
            ..Doc::new(text)
        }
    }

    pub fn section(&self, tag: &str) -> Option<&Section> {
        self.sections.iter().find(|s| s.tag == tag)
    }

    /// No summary, or the summary `...` of an unfilled skeleton (R1319): no doc for W830, W861
    /// and E026.
    pub fn is_missing(&self) -> bool {
        matches!(self.summary.trim(), "" | "...")
    }

    /// Line `k` of the text as written.
    pub fn line(&self, k: usize) -> Option<&str> {
        self.text.lines().nth(k)
    }

    /// The source position of byte `col` of line `k` of the text, when the source wrote it.
    pub fn at(&self, k: usize, col: usize) -> Option<(u32, u32)> {
        let (line, start) = *self.origin.get(k)?;
        Some((line, start + col as u32))
    }
}

/// A fenced code block of a doc (R310).
#[derive(Clone, Debug, PartialEq)]
pub struct Fence<'a> {
    /// The info string, trimmed: a surface (`yag`, `yn!`), `text`, another language, or empty.
    pub tag: &'a str,
    /// The opening line, as an index into the lines scanned.
    pub open: usize,
    /// The closing line; `None` when the lines end first.
    pub close: Option<usize>,
    /// The indentation of the opening marker.
    pub indent: usize,
    /// The lines between the markers, as written.
    pub body: Vec<&'a str>,
}

/// The fences in `lines`: a line that starts with three backticks after its indentation opens a
/// fence, and the next such line closes it.
pub fn fences<'a>(lines: impl IntoIterator<Item = &'a str>) -> Vec<Fence<'a>> {
    let mut out: Vec<Fence> = Vec::new();
    let mut open = false;
    for (k, line) in lines.into_iter().enumerate() {
        let t = line.trim_start();
        match t.strip_prefix("```") {
            Some(_) if open => {
                out.last_mut().expect("an open fence").close = Some(k);
                open = false;
            }
            Some(tag) => {
                out.push(Fence {
                    tag: tag.trim(),
                    open: k,
                    close: None,
                    indent: line.len() - t.len(),
                    body: Vec::new(),
                });
                open = true;
            }
            None if open => out.last_mut().expect("an open fence").body.push(line),
            None => {}
        }
    }
    out
}

/// The first and last lines of the Yan Agent docstring of the item declared on line `def`
/// (counted from 1), as indexes into the lines of its file.
pub fn docstring(lines: &[&str], def: usize) -> Option<(usize, usize)> {
    let first = (def..lines.len()).find(|&k| lines[k].trim_start().starts_with("\"\"\""))?;
    let rest = &lines[first].trim_start()[3..];
    if rest.contains("\"\"\"") {
        return Some((first, first));
    }
    let last = (first + 1..lines.len()).find(|&k| lines[k].contains("\"\"\""))?;
    Some((first, last))
}

/// Parses a docstring's value or the joined text of `---` lines. Indentation common to every line
/// after the first is removed, as PEP 257 trims a docstring. A section runs from its tag line to the
/// next tag line or to the first line indented no deeper than the tag, which is prose again; a tag
/// line inside a code fence is prose.
pub fn parse(raw: &str) -> Doc {
    let mut doc = Doc {
        text: raw.to_owned(),
        ..Doc::default()
    };
    let mut body = Vec::new();
    let mut open: Option<Open> = None;
    let mut fenced = false;
    for (k, line) in trim(raw) {
        let t = line.trim_start();
        let indent = line.len() - t.len();
        if t.starts_with("```") {
            fenced = !fenced;
        }
        let ends = !t.is_empty() && open.as_ref().is_some_and(|o| indent <= o.indent);
        if let Some((tag, rest)) = (!fenced).then(|| tag_line(t)).flatten() {
            doc.sections.extend(open.take().map(Open::close));
            open = Some(Open {
                tag,
                line: k,
                indent,
                lines: rest.map(|r| (k, r)).into_iter().collect(),
            });
        } else if let Some(o) = open.as_mut().filter(|_| fenced || !ends) {
            o.lines.push((k, line));
        } else {
            doc.sections.extend(open.take().map(Open::close));
            body.push(line);
        }
    }
    doc.sections.extend(open.map(Open::close));
    doc.body = body.join("\n").trim().to_owned();
    doc.summary = summary(&doc.body);
    doc
}

struct Open<'a> {
    tag: &'static str,
    line: usize,
    indent: usize,
    lines: Vec<(usize, &'a str)>,
}

/// A line that opens a tagged section: `Tag:` alone, or followed by the section's first text, as
/// in `Uses: io, log`.
fn tag_line(t: &str) -> Option<(&'static str, Option<&str>)> {
    let (head, rest) = t.split_once(':')?;
    let tag = TAGS.iter().find(|&&k| k == head)?;
    let rest = rest.trim();
    Some((tag, (!rest.is_empty()).then_some(rest)))
}

/// PEP 257's trim: the first line loses its leading space, the rest their common indent, and
/// blank lines at either end go. Each line keeps its index in `raw`.
fn trim(raw: &str) -> Vec<(usize, &str)> {
    let raw: Vec<&str> = raw.lines().collect();
    let indent = raw
        .iter()
        .skip(1)
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    let mut lines: Vec<(usize, &str)> = raw
        .iter()
        .enumerate()
        .map(|(k, l)| {
            let l = if k == 0 {
                l.trim_start()
            } else {
                l.get(indent..).unwrap_or("")
            };
            (k, l.trim_end())
        })
        .collect();
    while lines.last().is_some_and(|(_, l)| l.is_empty()) {
        lines.pop();
    }
    let lead = lines.iter().take_while(|(_, l)| l.is_empty()).count();
    lines.drain(..lead);
    lines
}

impl Open<'_> {
    fn close(self) -> Section {
        let indent = self
            .lines
            .iter()
            .filter(|(_, l)| !l.trim().is_empty())
            .map(|(_, l)| l.len() - l.trim_start().len())
            .min()
            .unwrap_or(0);
        let lines: Vec<(usize, &str)> = self
            .lines
            .iter()
            .map(|&(k, l)| (k, l.get(indent..).unwrap_or("").trim_end()))
            .collect();
        let mut entries: Vec<Entry> = Vec::new();
        if ENTRY_TAGS.contains(&self.tag) {
            for &(k, l) in &lines {
                match entry_head(l) {
                    Some((name, ty, text)) => entries.push(Entry {
                        name: name.to_owned(),
                        ty: ty.map(str::to_owned),
                        text: text.trim().to_owned(),
                        line: k,
                    }),
                    None => {
                        if let Some(e) = entries.last_mut()
                            && !l.trim().is_empty()
                        {
                            e.text.push(' ');
                            e.text.push_str(l.trim());
                        }
                    }
                }
            }
        }
        let text: Vec<&str> = lines.iter().map(|&(_, l)| l).collect();
        Section {
            tag: self.tag,
            line: self.line,
            text: text.join("\n").trim().to_owned(),
            entries,
        }
    }
}

/// The name, written type and text of an entry line that starts at the section's indent.
fn entry_head(l: &str) -> Option<(&str, Option<&str>, &str)> {
    if l.starts_with(' ') {
        return None;
    }
    let (head, text) = l.split_once(':')?;
    let (name, ty) = match head.split_once(" (") {
        Some((n, rest)) => (n, Some(rest.strip_suffix(')')?)),
        None => (head, None),
    };
    is_name(name).then_some((name, ty, text))
}

fn is_name(s: &str) -> bool {
    !s.is_empty()
        && s.split('.').all(|p| {
            p.chars()
                .next()
                .is_some_and(|c| c.is_alphabetic() || c == '_')
                && p.chars().all(|c| c.is_alphanumeric() || c == '_')
        })
}

/// The first sentence of the first paragraph: up to a `.`, `!` or `?` followed by a space or the
/// end, with line breaks read as spaces.
fn summary(body: &str) -> String {
    let para = body
        .split("\n\n")
        .next()
        .unwrap_or("")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    let chars: Vec<char> = para.chars().collect();
    for (k, c) in chars.iter().enumerate() {
        if matches!(c, '.' | '!' | '?') && chars.get(k + 1).is_none_or(|n| *n == ' ') {
            return chars[..=k].iter().collect();
        }
    }
    para
}

#[cfg(test)]
mod tests {
    #[test]
    fn fences_keep_tags_lines_and_an_unclosed_end() {
        let lines = ["Prose.", "  ```yn!", "  x", "  ```", "```", "y"];
        let f = super::fences(lines);
        assert_eq!(
            (f[0].tag, f[0].open, f[0].close, f[0].indent),
            ("yn!", 1, Some(3), 2)
        );
        assert_eq!(f[0].body, ["  x"]);
        assert_eq!(
            (f[1].tag, f[1].close, &f[1].body[..]),
            ("", None, &["y"][..])
        );
    }

    use super::*;

    #[test]
    fn summary_body_and_sections() {
        let d = parse(
            "Moves a point.\n    Returns a new one, e.g. the sum.\n\n    Args:\n        p: the point\n            to move\n        d: the offset\n\n    Fails:\n        `Overflow` when a coordinate overflows.\n    ",
        );
        assert_eq!(d.summary, "Moves a point.");
        assert_eq!(d.body, "Moves a point.\nReturns a new one, e.g. the sum.");
        let args = &d.section("Args").unwrap().entries;
        assert_eq!(
            args.iter()
                .map(|e| (e.name.as_str(), e.text.as_str(), e.line))
                .collect::<Vec<_>>(),
            [("p", "the point to move", 4), ("d", "the offset", 6)]
        );
        assert_eq!(
            d.section("Fails").unwrap().text,
            "`Overflow` when a coordinate overflows."
        );
    }

    #[test]
    fn tags_in_fences_are_prose_and_variant_fields_are_names() {
        let d = parse(
            "Shapes.\n\n```text\nArgs:\n```\n\nVariants:\n  Circle: round\n  Circle.r: radius",
        );
        assert_eq!(d.sections.len(), 1);
        assert!(d.body.contains("Args:"));
        assert_eq!(d.section("Variants").unwrap().entries.len(), 2);
    }

    #[test]
    fn inline_sections_and_typed_entries() {
        let d = parse(
            "Reads.\n\nUses: io, log\nFails: Eof\n\nArgs:\n    path (str): where\n    n: how many",
        );
        assert_eq!(d.body, "Reads.");
        assert_eq!(d.section("Uses").unwrap().text, "io, log");
        assert_eq!(d.section("Fails").unwrap().text, "Eof");
        let args = &d.section("Args").unwrap().entries;
        assert_eq!(
            args.iter()
                .map(|e| (e.name.as_str(), e.ty.as_deref(), e.text.as_str()))
                .collect::<Vec<_>>(),
            [("path", Some("str"), "where"), ("n", None, "how many")]
        );
    }

    #[test]
    fn prose_back_at_the_tag_indent_ends_a_section() {
        let d = parse("\n    Does f.\n\n    Args:\n        x: the x\n    More prose.\n    ");
        assert_eq!(d.section("Args").unwrap().entries[0].line, 4);
        assert_eq!(d.section("Args").unwrap().line, 3);
        assert_eq!(d.body, "Does f.\n\nMore prose.");
    }

    #[test]
    fn summary_without_a_full_stop_is_the_first_paragraph() {
        assert_eq!(parse("Adds one\nto x\n\nMore.").summary, "Adds one to x");
        assert_eq!(parse("").summary, "");
    }
}
