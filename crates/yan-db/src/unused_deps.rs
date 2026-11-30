//! The unused-dependency lint (RFC 0133 D4): a `dependencies` entry that no `src/` module names, or a
//! `dev_dependencies` entry that no test, bench, example or doc fence names, on its manifest line.

use yan_diag::{Applicability, Diagnostic, Severity, Span};
use yan_elab::{DepKind, DepName};

use crate::graph::{Package, dependency_roots};
use crate::layout::Root;
use crate::manifest_text::{field_span, without_entry};
use crate::{Db, FileIndex, Front, front, source_modules};

/// Placeholder until RFC 0133 is accepted and the code is numbered.
const UNUSED_DEPENDENCY: &str = "W8UP";

pub(crate) fn diagnostics(
    db: &dyn Db,
    packages: &[Package],
    p: &Package,
    file: &str,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for (d, found) in dependency_roots(packages, p) {
        let (field, roots): (&str, &[Root]) = match d.kind {
            DepKind::Normal => ("dependencies", &[Root::Src]),
            DepKind::Dev => (
                "dev_dependencies",
                &[Root::Tests, Root::Benches, Root::Examples],
            ),
            DepKind::Tool => continue,
        };
        let names: Vec<String> = match found {
            Some(dep) => source_modules(dep)
                .into_iter()
                .map(|(rel, _)| {
                    if rel == "lib" {
                        d.local.clone()
                    } else {
                        format!("{}.{rel}", d.local)
                    }
                })
                .collect(),
            None => vec![d.local.clone()],
        };
        let named = p
            .modules
            .iter()
            .filter(|m| roots.contains(&m.root))
            .any(|m| names_dependency(db, &m.file, &d.local, &names))
            || d.kind == DepKind::Dev && in_doc_fence(db, p, &d.local)
            || in_ceiling(p, d);
        if !named && let Some(diag) = report(p, d, field, file) {
            out.push(diag);
        }
    }
    out
}

/// Whether the module at `path` names the dependency; a module that is not loaded or did not
/// lower to the HIR counts as naming it, since nothing shows it does not.
fn names_dependency(db: &dyn Db, path: &std::path::Path, local: &str, names: &[String]) -> bool {
    let Some(&sf) = FileIndex::get(db).by_path(db).get(path) else {
        return true;
    };
    let Ok(Front::Hir(h, _)) = front(db, sf) else {
        return true;
    };
    h.reexports
        .iter()
        .any(|r| r.path.first().is_some_and(|n| n == local))
        || !yan_elab::referenced(h, names).is_empty()
}

/// Whether a fenced example in a `src/` module's doc names `local`, so a doc test uses it.
fn in_doc_fence(db: &dyn Db, p: &Package, local: &str) -> bool {
    let index = FileIndex::get(db).by_path(db);
    p.modules.iter().filter(|m| m.root == Root::Src).any(|m| {
        index.get(&m.file).is_none_or(|sf| {
            sf.text(db)
                .split("```")
                .skip(1)
                .step_by(2)
                .any(|fence| mentions(fence, local))
        })
    })
}

/// Whether `text` has `local.` where `local` is not the tail of a longer name.
fn mentions(text: &str, local: &str) -> bool {
    let pat = format!("{local}.");
    text.match_indices(&pat).any(|(i, _)| {
        !text[..i]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '.')
    })
}

/// Whether a capability ceiling entry names the dependency's package (`"@a/b:zlib"`).
fn in_ceiling(p: &Package, d: &DepName) -> bool {
    let Some(pkg) = d.requirement.split_whitespace().next() else {
        return false;
    };
    p.manifest
        .capabilities
        .iter()
        .flatten()
        .any(|c| c.split(':').next() == Some(pkg))
}

/// The warning on the entry's line, with a fix that removes the entry once the manifest without it
/// still reads and lacks exactly that entry (R292).
fn report(p: &Package, d: &DepName, field: &str, file: &str) -> Option<Diagnostic> {
    let src = &p.manifest_src;
    let (start, end) = field_span(src, field)?;
    let key = format!("\"{}\"", d.local);
    let whole = format!("\"{}\"", d.requirement);
    let is_entry = |e: &str| e.starts_with(&format!("{key}:")) || e == whole;
    let at = src[start..end]
        .find(&format!("{key}:"))
        .or_else(|| src[start..end].find(&whole))
        .map(|i| start + i)?;
    let quote = if src[at..].starts_with(&whole) {
        &whole
    } else {
        &key
    };
    let span = span_of(src, at, at + quote.len());
    let message = yan_diag::message("W8UP", &[("local", &d.local), ("field", field)]);
    let mut diag = Diagnostic::error(UNUSED_DEPENDENCY, file, span, quote, message);
    diag.severity = Severity::Warning;
    if let Some(fixed) = without_entry(src, field, is_entry).filter(|t| removes_only(p, d, t)) {
        let replaced = &src[start..end];
        let len = end - start + fixed.len() - src.len();
        let text = &fixed[start..start + len];
        let title = yan_diag::message("W8UP.fix", &[("local", &d.local)]);
        diag = diag.with_fix(
            Applicability::Auto,
            title,
            span_of(src, start, end),
            replaced,
            text,
        );
        if let Some(f) = diag.fixes.last_mut() {
            f["verified"] = serde_json::Value::Bool(true);
        }
    }
    Some(diag)
}

/// Whether the manifest `text` still reads and names every dependency of `p` but `d`.
fn removes_only(p: &Package, d: &DepName, text: &str) -> bool {
    let (m, _) = yan_yag::parse("package.yag", text, false);
    let Some(after) = m.and_then(|m| yan_elab::manifest(&m)) else {
        return false;
    };
    let mut want = p.manifest.dep_names.clone();
    want.retain(|x| x != d);
    after.dep_names == want
}

/// The span of the bytes `from..to` of `src`, one-based.
fn span_of(src: &str, from: usize, to: usize) -> Span {
    let pos = |i: usize| {
        let line = src[..i].matches('\n').count() as u32 + 1;
        let col = (i - src[..i].rfind('\n').map_or(0, |n| n + 1)) as u32 + 1;
        (line, col)
    };
    let ((line, col), (end_line, end_col)) = (pos(from), pos(to));
    Span {
        line,
        col,
        end_line,
        end_col,
    }
}
