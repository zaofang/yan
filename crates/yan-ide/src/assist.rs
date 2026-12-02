//! Signature help and completion (RFC 0120 D7): the active parameter's doc, and each completion
//! item's summary and deprecation, read from the module's doc index (D6).

use serde::Serialize;
use yan_db::docs::{DocIndex, Position};
use yan_db::{Db, Front, SourceFile};
use yan_hir as h;
use yan_names::Surface;

/// The signature of the call around a position.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SignatureHelp {
    /// The callee's signature, `name(p: T, q: U) -> R`.
    pub label: String,
    /// The callee's summary.
    pub doc: Option<String>,
    pub params: Vec<ParamHelp>,
    /// The parameter the cursor is on, counted from 0.
    pub active: usize,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ParamHelp {
    /// The parameter as it appears in `label`.
    pub label: String,
    pub doc: Option<String>,
}

/// The signature of the innermost call whose argument list holds 1-based `line` and `col`, for a
/// function of this module.
pub fn signature_help(db: &dyn Db, file: SourceFile, line: u32, col: u32) -> Option<SignatureHelp> {
    let src = file.text(db);
    let s = yan_db::surface(file.path(db))?;
    let Ok(Front::Hir(m, _)) = yan_db::front(db, file) else {
        return None;
    };
    let empty = DocIndex::default();
    let index = yan_db::doc_index(db, file).as_ref().unwrap_or(&empty);
    let open = open_call(src, line, col)?;
    let f = m.items.iter().find_map(|it| match &it.kind {
        h::ItemKind::Func(f) if f.name == open.callee => Some(f),
        _ => None,
    })?;
    let values: Vec<(&str, String)> = f
        .params
        .iter()
        .filter_map(|p| match p {
            h::Param::Value { name, ty, span, .. } if s == Surface::Yn && span.line > 0 => {
                Some((name.as_str(), crate::span_text(src, *span).to_owned()))
            }
            h::Param::Value { name, ty, .. } | h::Param::Pack { name, ty } => Some((
                name.as_str(),
                format!("{name}: {}", yan_yag::print_type(ty)),
            )),
            h::Param::Slash => None,
        })
        .collect();
    let params: Vec<ParamHelp> = values
        .iter()
        .map(|(name, label)| ParamHelp {
            label: label.clone(),
            doc: index
                .sub(&f.name, Position::Param, name)
                .map(|r| r.doc.text.trim().to_owned()),
        })
        .collect();
    let active = match &open.keyword {
        Some(k) => values.iter().position(|(n, _)| n == k)?,
        None => open.commas.min(values.len().saturating_sub(1)),
    };
    let ret = f
        .ret
        .as_ref()
        .and_then(|r| r.ty.as_ref())
        .map(|t| format!(" -> {}", yan_yag::print_type(t)))
        .unwrap_or_default();
    let labels: Vec<&str> = values.iter().map(|(_, l)| l.as_str()).collect();
    Some(SignatureHelp {
        label: format!("{}({}){ret}", f.name, labels.join(", ")),
        doc: index
            .item(&f.name)
            .map(|r| r.doc.summary.clone())
            .filter(|s| !s.is_empty()),
        params,
        active,
    })
}

struct OpenCall {
    callee: String,
    /// Commas at the call's own depth before the position.
    commas: usize,
    /// The keyword the argument at the position is passed by.
    keyword: Option<String>,
}

/// The call whose argument list is open at the position: the `(` with no matching `)` before
/// the position, read back over the lines before it, strings and comments not considered.
fn open_call(src: &str, line: u32, col: u32) -> Option<OpenCall> {
    let lines: Vec<&str> = src.lines().collect();
    let here = lines.get(line as usize - 1)?;
    let mut text: String = lines[..line as usize - 1]
        .iter()
        .map(|l| format!("{l}\n"))
        .collect();
    text.push_str(here.get(..(col as usize - 1).min(here.len()))?);
    let b = text.as_bytes();
    let mut depth = 0usize;
    let mut commas = 0;
    let mut arg_start = 0;
    for k in (0..b.len()).rev() {
        match b[k] {
            b')' | b']' | b'}' => depth += 1,
            b'[' | b'{' if depth > 0 => depth -= 1,
            b'(' if depth > 0 => depth -= 1,
            b'(' => {
                let before = &text[..k];
                let callee: String = before
                    .chars()
                    .rev()
                    .take_while(|c| c.is_alphanumeric() || *c == '_')
                    .collect::<Vec<_>>()
                    .into_iter()
                    .rev()
                    .collect();
                if callee.is_empty() {
                    return None;
                }
                let from = if commas == 0 { k + 1 } else { arg_start };
                let arg = text[from..].trim_start();
                let keyword = arg
                    .split_once('=')
                    .map(|(k, _)| k.trim())
                    .filter(|k| !k.is_empty() && k.chars().all(|c| c.is_alphanumeric() || c == '_'))
                    .map(str::to_owned);
                return Some(OpenCall {
                    callee,
                    commas,
                    keyword,
                });
            }
            b',' if depth == 0 => {
                if commas == 0 {
                    arg_start = k + 1;
                }
                commas += 1;
            }
            b'[' | b'{' => return None,
            _ => {}
        }
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum CompletionKind {
    Function,
    Type,
    Trait,
    Variant,
    Const,
}

/// A name the module declares, with what hover shows first.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Completion {
    pub label: String,
    pub kind: CompletionKind,
    /// The declaration's signature line.
    pub detail: String,
    /// The summary of its doc.
    pub summary: Option<String>,
    /// `@deprecated`, with the replacement its `use` names (R1321).
    pub deprecated: Option<String>,
}

/// The module's names that start with the word before 1-based `line` and `col`.
pub fn completions(db: &dyn Db, file: SourceFile, line: u32, col: u32) -> Vec<Completion> {
    let src = file.text(db);
    let Ok(Front::Hir(m, _)) = yan_db::front(db, file) else {
        return Vec::new();
    };
    let empty = DocIndex::default();
    let index = yan_db::doc_index(db, file).as_ref().unwrap_or(&empty);
    let here = src.lines().nth(line as usize - 1).unwrap_or("");
    let before = here.get(..(col as usize - 1).min(here.len())).unwrap_or("");
    let prefix: String = before
        .chars()
        .rev()
        .take_while(|c| c.is_alphanumeric() || *c == '_')
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();
    let mut out = Vec::new();
    for it in &m.items {
        let rec = index.of(it);
        let summary = rec.map(|r| r.doc.summary.clone()).filter(|s| !s.is_empty());
        let (kind, detail) = match &it.kind {
            h::ItemKind::Func(f) => (CompletionKind::Function, signature(f)),
            h::ItemKind::Record(r) => (CompletionKind::Type, format!("class {}", r.name)),
            h::ItemKind::Type(t) => (CompletionKind::Type, format!("type {}", t.name)),
            h::ItemKind::Trait(t) => (CompletionKind::Trait, format!("trait {}", t.name)),
            h::ItemKind::Const { name, ty, .. } => (
                CompletionKind::Const,
                format!("{name}: {}", yan_yag::print_type(ty)),
            ),
            _ => continue,
        };
        out.push(Completion {
            label: it.kind.name().to_owned(),
            kind,
            detail,
            summary,
            deprecated: deprecation(&it.decorators),
        });
        if let h::ItemKind::Type(t) = &it.kind
            && let h::TypeRhs::Sum(vs) = &t.rhs
        {
            for v in vs {
                let fields: Vec<String> = v
                    .fields
                    .iter()
                    .map(|f| format!("{}: {}", f.name, yan_yag::print_type(&f.ty)))
                    .collect();
                out.push(Completion {
                    label: v.name.clone(),
                    kind: CompletionKind::Variant,
                    detail: format!("{}.{}({})", t.name, v.name, fields.join(", ")),
                    summary: index
                        .sub(&t.name, Position::Variant, &v.name)
                        .map(|r| r.doc.summary.clone())
                        .filter(|s| !s.is_empty()),
                    deprecated: deprecation(&v.decorators),
                });
            }
        }
    }
    out.retain(|c| c.label.starts_with(&prefix));
    out
}

fn signature(f: &h::FuncDef) -> String {
    let params: Vec<String> = f
        .params
        .iter()
        .map(|p| match p {
            h::Param::Value { name, ty, .. } | h::Param::Pack { name, ty } => {
                format!("{name}: {}", yan_yag::print_type(ty))
            }
            h::Param::Slash => "/".to_owned(),
        })
        .collect();
    let ret = f
        .ret
        .as_ref()
        .and_then(|r| r.ty.as_ref())
        .map(|t| format!(" -> {}", yan_yag::print_type(t)))
        .unwrap_or_default();
    format!("def {}({}){ret}", f.name, params.join(", "))
}

/// `@deprecated(...)`: its note, and the replacement `use` names.
fn deprecation(decs: &[h::Decorator]) -> Option<String> {
    let d = decs
        .iter()
        .find(|d| d.path.last().is_some_and(|n| n == "deprecated"))?;
    let mut out = Vec::new();
    for a in d.args.iter().flatten() {
        let (Some(name), h::ArgKind::Expr(e)) = (&a.name, &a.kind) else {
            continue;
        };
        let value = match &e.kind {
            h::ExprKind::Lit(h::Lit::Str { value, .. }) => value.clone(),
            _ => yan_yag::print_expr(e, 0),
        };
        match name.as_str() {
            "note" => out.push(value),
            "use" => out.push(format!("use `{value}`")),
            _ => {}
        }
    }
    Some(if out.is_empty() {
        "deprecated".to_owned()
    } else {
        format!("deprecated: {}", out.join("; "))
    })
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::Database;

    const SRC: &str = "def scale(\n    #: the value\n    x: float,\n    #: the factor\n    by: float,\n) -> float:\n    \"\"\"Scales a value.\"\"\"\n    return x * by\n\ndef g() -> int:\n    return 1\n\n@deprecated(since=\"0.1\", note=\"old\", use=g)\ndef old_g() -> int:\n    return 1\n\ndef main():\n    y = scale(1.0, 2.0)\n    z = scale(by=2.0, x=1.0)\n    print(y + z + float(old_g()))\n";

    fn db() -> (Database, SourceFile) {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), SRC);
        (db, file)
    }

    #[test]
    fn signature_help_shows_the_active_parameter_doc() {
        let (db, file) = db();
        let h = signature_help(&db, file, 18, 20).unwrap();
        assert_eq!(h.label, "scale(x: float, by: float) -> float");
        assert_eq!(h.doc.as_deref(), Some("Scales a value."));
        assert_eq!(h.active, 1);
        assert_eq!(h.params[1].doc.as_deref(), Some("the factor"));
        assert_eq!(signature_help(&db, file, 18, 15).unwrap().active, 0);
        let k = signature_help(&db, file, 19, 26).unwrap();
        assert_eq!(k.active, 0);
    }

    #[test]
    fn completion_items_carry_summary_and_deprecation() {
        let (db, file) = db();
        let c = completions(&db, file, 20, 26);
        let labels: Vec<&str> = c.iter().map(|c| c.label.as_str()).collect();
        assert_eq!(labels, ["old_g"]);
        assert_eq!(c[0].deprecated.as_deref(), Some("deprecated: old; use `g`"));
        let s = completions(&db, file, 18, 11);
        assert_eq!(s[0].label, "scale");
        assert_eq!(s[0].summary.as_deref(), Some("Scales a value."));
    }
}
