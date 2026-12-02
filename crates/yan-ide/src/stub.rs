//! Doc skeletons (RFC 0120 D9, R1319): a summary `...`, an `Args:` entry per parameter, a
//! `Returns:` line, a `Fails:` entry per `fail` type and an entry per field or variant, inserted at
//! the item's canonical doc position. Served by `yan fix --doc`, a code action and `doc_stub`.

use serde::Serialize;
use yan_db::docs::DocIndex;
use yan_db::{Db, Front, SourceFile};
use yan_hir as h;
use yan_names::Surface;

/// Lines to insert before 1-based `line` (`text` ends with a newline).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DocStub {
    pub item: String,
    /// The item's name, where the code action is offered.
    pub at: yan_diag::Span,
    pub line: u32,
    pub text: String,
}

/// The skeleton of each undocumented module item, or of `item` alone. An item that already has a
/// doc gets none; naming an item the module does not declare, or one whose skeleton has no
/// position (a body on the header line), is an error.
pub fn doc_stubs(
    db: &dyn Db,
    file: SourceFile,
    item: Option<&str>,
) -> Result<Vec<DocStub>, String> {
    let src = file.text(db);
    let s = yan_db::surface(file.path(db)).ok_or("not a Yan source file")?;
    let Ok(Front::Hir(m, _)) = yan_db::front(db, file) else {
        return Err("the module has errors; fix them first".to_owned());
    };
    let empty = DocIndex::default();
    let index = yan_db::doc_index(db, file).as_ref().unwrap_or(&empty);
    if let Some(i) = item
        && !m.items.iter().any(|it| it.kind.name() == i)
    {
        return Err(format!("the module declares no item `{i}`"));
    }
    let mut out = Vec::new();
    for it in &m.items {
        let name = it.kind.name();
        if item.is_some_and(|i| i != name) || index.of(it).is_some() {
            continue;
        }
        let Some(lines) = skeleton(&it.kind) else {
            if item.is_some() {
                return Err(format!("`{name}` takes no doc"));
            }
            continue;
        };
        out.push(place(src, s, it, &lines)?);
    }
    Ok(out)
}

/// The skeleton's lines, unindented and unmarked; `None` for an item that takes no doc.
fn skeleton(kind: &h::ItemKind) -> Option<Vec<String>> {
    let mut sections: Vec<(&str, Vec<String>)> = Vec::new();
    let entry = |n: &str| format!("    {n}: ...");
    match kind {
        h::ItemKind::Func(f) | h::ItemKind::Lemma(f) | h::ItemKind::Sub(f) => {
            let args: Vec<String> = f
                .params
                .iter()
                .filter_map(|p| match p {
                    h::Param::Value { name, .. } | h::Param::Pack { name, .. } => Some(entry(name)),
                    h::Param::Slash => None,
                })
                .collect();
            sections.push(("Args", args));
            if let Some(r) = &f.ret {
                if r.ty.as_ref().is_some_and(|t| !is_unit(t)) {
                    sections.push(("Returns", vec!["    ...".to_owned()]));
                }
                let fails = r
                    .fail
                    .iter()
                    .map(|t| entry(&yan_yag::print_type(t)))
                    .collect();
                sections.push(("Fails", fails));
            }
        }
        h::ItemKind::Record(r) => {
            sections.push((
                "Attributes",
                r.fields.iter().map(|f| entry(&f.name)).collect(),
            ));
        }
        h::ItemKind::Type(t) => {
            if let h::TypeRhs::Sum(vs) = &t.rhs {
                sections.push(("Variants", vs.iter().map(|v| entry(&v.name)).collect()));
            }
        }
        h::ItemKind::Trait(_) | h::ItemKind::Const { .. } => {}
        _ => return None,
    }
    let mut lines = vec!["...".to_owned()];
    for (tag, entries) in sections.into_iter().filter(|(_, e)| !e.is_empty()) {
        lines.push(String::new());
        lines.push(format!("{tag}:"));
        lines.extend(entries);
    }
    Some(lines)
}

fn is_unit(t: &h::Type) -> bool {
    matches!(yan_yag::print_type(t).as_str(), "None" | "()" | "unit")
}

/// The skeleton at the canonical position: a docstring for a Yan Agent function, class or
/// trait, else a `#:` (Yan Agent) or `---` (Yan) run above the item and its decorators.
fn place(src: &str, s: Surface, it: &h::Item, lines: &[String]) -> Result<DocStub, String> {
    let name = it.kind.name().to_owned();
    let docstring = s != Surface::Yn
        && matches!(
            it.kind,
            h::ItemKind::Func(_)
                | h::ItemKind::Lemma(_)
                | h::ItemKind::Sub(_)
                | h::ItemKind::Record(_)
                | h::ItemKind::Trait(_)
        );
    if docstring {
        let (line, indent) = body_start(src, it.name_span)
            .ok_or_else(|| format!("`{name}` has its body on the header line"))?;
        let pad = " ".repeat(indent);
        let mut text = String::new();
        for (k, l) in lines.iter().enumerate() {
            let open = if k == 0 { "\"\"\"" } else { "" };
            if l.is_empty() {
                text.push('\n');
            } else {
                text.push_str(&format!("{pad}{open}{l}\n"));
            }
        }
        if lines.len() == 1 {
            text.pop();
            text.push_str("\"\"\"\n");
        } else {
            text.push_str(&format!("{pad}\"\"\"\n"));
        }
        return Ok(DocStub {
            item: name,
            at: it.name_span,
            line,
            text,
        });
    }
    let first = it
        .decorators
        .iter()
        .map(|d| d.span)
        .chain([it.span])
        .filter(|sp| sp.line > 0)
        .min_by_key(|sp| (sp.line, sp.col))
        .ok_or_else(|| format!("`{name}` has no source position"))?;
    let pad = " ".repeat(first.col as usize - 1);
    let marker = if s == Surface::Yn { "---" } else { "#:" };
    let text = lines
        .iter()
        .map(|l| {
            if l.is_empty() {
                format!("{pad}{marker}\n")
            } else {
                format!("{pad}{marker} {l}\n")
            }
        })
        .collect();
    Ok(DocStub {
        item: name,
        at: it.name_span,
        line: first.line,
        text,
    })
}

/// The 1-based line and indentation of the first body line of the Yan Agent declaration named
/// at `at`: past the `:` that ends its header, outside brackets, strings and comments. `None`
/// when the body starts on the header line.
fn body_start(src: &str, at: yan_diag::Span) -> Option<(u32, usize)> {
    let lines: Vec<&str> = src.lines().collect();
    let mut depth = 0i32;
    let mut quote: Option<char> = None;
    for (k, line) in lines.iter().enumerate().skip(at.line as usize - 1) {
        let start = if k + 1 == at.line as usize {
            at.col as usize - 1
        } else {
            0
        };
        let chars: Vec<(usize, char)> = line.char_indices().filter(|(i, _)| *i >= start).collect();
        let mut j = 0;
        while j < chars.len() {
            let (i, c) = chars[j];
            match (quote, c) {
                (Some(q), '\\') if q != '\0' => j += 1,
                (Some(q), _) if c == q => quote = None,
                (Some(_), _) => {}
                (None, '"' | '\'') => quote = Some(c),
                (None, '#') => break,
                (None, '(' | '[' | '{') => depth += 1,
                (None, ')' | ']' | '}') => depth -= 1,
                (None, ':') if depth == 0 => {
                    let rest = line[i + 1..].trim();
                    if !rest.is_empty() && !rest.starts_with('#') {
                        return None;
                    }
                    let (n, body) = lines
                        .iter()
                        .enumerate()
                        .skip(k + 1)
                        .find(|(_, l)| !l.trim().is_empty())?;
                    let indent = body.len() - body.trim_start().len();
                    return Some((n as u32 + 1, indent));
                }
                _ => {}
            }
            j += 1;
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::Database;

    fn apply(src: &str, stubs: &[DocStub]) -> String {
        let mut lines: Vec<String> = src.lines().map(|l| format!("{l}\n")).collect();
        for s in stubs.iter().rev() {
            lines.insert(s.line as usize - 1, s.text.clone());
        }
        lines.concat()
    }

    #[test]
    fn yan_agent_skeletons_take_the_canonical_positions() {
        let src = "type Shape = Circle(r: float) | Square(side: float)\n\nclass Point:\n    x: float\n    y: float\n\n@pure\ndef area(s: Shape, scale: float = 1.0) -> float fail ValueError:\n    return 1.0\n\ndef done(x: int):\n    \"\"\"Has a doc.\"\"\"\n    pass\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        let stubs = doc_stubs(&db, file, None).unwrap();
        let names: Vec<&str> = stubs.iter().map(|s| s.item.as_str()).collect();
        assert_eq!(names, ["Shape", "Point", "area"]);
        assert_eq!(
            stubs[2].text,
            "    \"\"\"...\n\n    Args:\n        s: ...\n        scale: ...\n\n    Returns:\n        ...\n\n    Fails:\n        ValueError: ...\n    \"\"\"\n"
        );
        assert_eq!(stubs[0].line, 1);
        assert!(
            stubs[0]
                .text
                .starts_with("#: ...\n#:\n#: Variants:\n#:     Circle: ...")
        );
        let out = apply(src, &stubs);
        let fixed = db.file(Path::new("m.yag"), &out);
        assert_eq!(doc_stubs(&db, fixed, None).unwrap(), Vec::new());
        let index = yan_db::doc_index(&db, fixed).as_ref().unwrap();
        for n in ["Shape", "Point", "area"] {
            assert!(index.item(n).unwrap().doc.is_missing(), "{n}");
        }
        assert!(doc_stubs(&db, file, Some("nope")).is_err());
    }

    #[test]
    fn yan_skeletons_are_runs_above_the_item() {
        let src = "twice(x: int) -> int =\n  x * 2\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yn"), src);
        let stubs = doc_stubs(&db, file, Some("twice")).unwrap();
        assert_eq!(stubs.len(), 1);
        assert_eq!((stubs[0].line, stubs[0].at.line), (1, 1));
        assert_eq!(
            stubs[0].text,
            "--- ...\n---\n--- Args:\n---     x: ...\n---\n--- Returns:\n---     ...\n"
        );
        let fixed = db.file(Path::new("m.yn"), &apply(src, &stubs));
        assert!(
            yan_db::doc_index(&db, fixed)
                .as_ref()
                .unwrap()
                .item("twice")
                .is_some()
        );
    }
}
