//! The doc model of 18.9 (R310, R846 to R848): a doc's summary, its prose and its tagged sections.

/// A doc comment or docstring, parsed.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Doc {
    /// The first sentence (R310).
    pub summary: String,
    /// The Markdown before the first tagged section, summary included.
    pub body: String,
    pub sections: Vec<Section>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Section {
    /// One of [`TAGS`].
    pub tag: &'static str,
    /// The section's lines after its tag line, dedented.
    pub text: String,
    /// `name: text` entries of an `Args:`, `Attributes:` or `Variants:` section, in written order.
    pub entries: Vec<(String, String)>,
}

/// Tagged sections, in the order R310 and R846 to R848 list them.
pub const TAGS: [&str; 8] = [
    "Args",
    "Attributes",
    "Variants",
    "Fails",
    "Uses",
    "Panics",
    "Safety",
    "See also",
];

const ENTRY_TAGS: [&str; 3] = ["Args", "Attributes", "Variants"];

impl Doc {
    pub fn section(&self, tag: &str) -> Option<&Section> {
        self.sections.iter().find(|s| s.tag == tag)
    }
}

/// Parses a docstring's value or the joined text of `---` lines. Indentation common to every line
/// after the first is removed, as PEP 257 trims a docstring; a tag line inside a code fence is prose.
pub fn parse(raw: &str) -> Doc {
    let lines = trim(raw);
    let mut doc = Doc::default();
    let mut body = Vec::new();
    let mut open: Option<(&'static str, Vec<&str>)> = None;
    let mut fenced = false;
    for line in &lines {
        if line.trim_start().starts_with("```") {
            fenced = !fenced;
        }
        let tag = (!fenced).then(|| tag_line(line)).flatten();
        match (tag, &mut open) {
            (Some((t, rest)), _) => {
                if let Some((t0, ls)) = open.take() {
                    doc.sections.push(section(t0, &ls));
                }
                open = Some((t, rest.into_iter().collect()));
            }
            (None, Some((_, ls))) => ls.push(line),
            (None, None) => body.push(*line),
        }
    }
    if let Some((t, ls)) = open {
        doc.sections.push(section(t, &ls));
    }
    doc.body = body.join("\n").trim().to_owned();
    doc.summary = summary(&doc.body);
    doc
}

/// A line that opens a tagged section: `Tag:` alone, or followed by the section's first text, as
/// in `Uses: io, log`.
fn tag_line(line: &str) -> Option<(&'static str, Option<&str>)> {
    let (head, rest) = line.split_once(':')?;
    let tag = TAGS.iter().find(|&&k| k == head)?;
    let rest = rest.trim();
    Some((tag, (!rest.is_empty()).then_some(rest)))
}

/// PEP 257's trim: the first line loses its leading space, the rest their common indent, and
/// blank lines at either end go.
fn trim(raw: &str) -> Vec<&str> {
    let mut lines: Vec<&str> = raw.lines().collect();
    let indent = lines
        .iter()
        .skip(1)
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    for (k, l) in lines.iter_mut().enumerate() {
        *l = if k == 0 {
            l.trim_start()
        } else {
            l.get(indent..).unwrap_or("")
        }
        .trim_end();
    }
    while lines.last().is_some_and(|l| l.is_empty()) {
        lines.pop();
    }
    while lines.first().is_some_and(|l| l.is_empty()) {
        lines.remove(0);
    }
    lines
}

fn section(tag: &'static str, lines: &[&str]) -> Section {
    let indent = lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    let lines: Vec<&str> = lines
        .iter()
        .map(|l| l.get(indent..).unwrap_or("").trim_end())
        .collect();
    let mut entries: Vec<(String, String)> = Vec::new();
    if ENTRY_TAGS.contains(&tag) {
        for l in &lines {
            let starts_entry = !l.starts_with(' ');
            let head = l.split_once(':').map(|(h, text)| {
                let name = h.split_once(" (").filter(|(_, ty)| ty.ends_with(')'));
                (name.map_or(h, |(n, _)| n), text)
            });
            match head {
                Some((name, text)) if starts_entry && is_name(name) => {
                    entries.push((name.to_owned(), text.trim().to_owned()));
                }
                _ => {
                    if let Some((_, text)) = entries.last_mut()
                        && !l.trim().is_empty()
                    {
                        text.push(' ');
                        text.push_str(l.trim());
                    }
                }
            }
        }
    }
    Section {
        tag,
        text: lines.join("\n").trim().to_owned(),
        entries,
    }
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
    use super::*;

    #[test]
    fn summary_body_and_sections() {
        let d = parse(
            "Moves a point.\n    Returns a new one, e.g. the sum.\n\n    Args:\n        p: the point\n            to move\n        d: the offset\n\n    Fails:\n        `Overflow` when a coordinate overflows.\n    ",
        );
        assert_eq!(d.summary, "Moves a point.");
        assert_eq!(d.body, "Moves a point.\nReturns a new one, e.g. the sum.");
        assert_eq!(
            d.section("Args").unwrap().entries,
            [
                ("p".to_owned(), "the point to move".to_owned()),
                ("d".to_owned(), "the offset".to_owned())
            ]
        );
        assert_eq!(
            d.section("Fails").unwrap().text,
            "`Overflow` when a coordinate overflows."
        );
    }

    #[test]
    fn tags_in_fences_are_prose_and_variant_fields_are_names() {
        let d =
            parse("Shapes.\n\n```text\nArgs:\n```\n\nVariants:\nCircle: round\nCircle.r: radius");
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
        assert_eq!(
            d.section("Args").unwrap().entries,
            [
                ("path".to_owned(), "where".to_owned()),
                ("n".to_owned(), "how many".to_owned())
            ]
        );
    }

    #[test]
    fn summary_without_a_full_stop_is_the_first_paragraph() {
        assert_eq!(parse("Adds one\nto x\n\nMore.").summary, "Adds one to x");
        assert_eq!(parse("").summary, "");
    }
}
