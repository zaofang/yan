//! The analysis API (22.2, R560) over the query database: diagnostics, hover, inlay hints and
//! view-as. `yan-cli` and `yan mcp` use it, and the language server will.

mod assist;
mod context;
pub mod docs;
pub mod examples;
mod hole;
mod hover;
mod stub;
mod to_yn;

use std::collections::HashMap;
use std::path::Path;

pub use assist::{
    Completion, CompletionKind, ParamHelp, SignatureHelp, completions, signature_help,
};
pub use context::{Packed, TypeHit, pack_context, search_type, search_type_until};
pub use hole::{DEFAULT_MAX_TOKENS, HoleContext};
pub use hover::{Hover, hover};
pub use stub::{DocStub, doc_stubs};

use serde::Serialize;
use yan_core::ast as y;
use yan_db::{Db, Front, Loaded};
use yan_diag::{Diagnostic, Span};
use yan_names::Surface;

pub use yan_db::{Analysis, Database, SourceFile, ice};

/// The context of the typed hole at 1-based `line` and `col` of a Yan Agent file (21.2, R997).
pub fn hole_context(
    db: &dyn Db,
    file: SourceFile,
    line: u32,
    col: u32,
    max_tokens: usize,
) -> Result<HoleContext, String> {
    let mut inferred = HashMap::new();
    if let (Some(s), Ok(Loaded::Ready(m, _, _))) =
        (yan_db::surface(file.path(db)), yan_db::load(db, file))
    {
        for_each_let(m, &mut |name, at, ty| {
            inferred.insert((name.to_owned(), at.line), show_type(ty, s));
        });
    }
    match yan_db::front(db, file).as_ref().map_err(Clone::clone)? {
        Front::Hir(h, _) => hole::hole_context(h, line, col, max_tokens, &inferred),
        _ => Err("hole_context reads Yan Agent files".to_owned()),
    }
}

/// Every diagnostic of the module, or a tool failure (an unsupported construct, no front end).
/// Each fix is kept only once it is verified (R292). A verification budget failure is a tool error.
pub fn diagnostics(db: &dyn Db, file: SourceFile) -> Result<Vec<Diagnostic>, String> {
    diagnostics_where(db, file, |_| true)
}

/// The error diagnostics of `file`; warnings go before any fix is verified, so a module's
/// warnings never spend the verification budget of a build that only asks for its errors.
pub fn errors(db: &dyn Db, file: SourceFile) -> Result<Vec<Diagnostic>, String> {
    diagnostics_where(db, file, |d| d.severity == yan_diag::Severity::Error)
}

/// `diagnostics`, keeping only those `keep` holds before any fix is verified. A fix still counts
/// every diagnostic of the file when it is re-checked.
pub(crate) fn diagnostics_where(
    db: &dyn Db,
    file: SourceFile,
    keep: impl Fn(&Diagnostic) -> bool,
) -> Result<Vec<Diagnostic>, String> {
    let all = yan_db::diagnostics(db, file).clone()?;
    annotated(db, file, verified(db, file, all, keep)?)
}

/// [`diagnostics_where`] of the module under its own closure ([`yan_db::module_diagnostics`]):
/// a text the check edits, such as `ex` lines appended, is not its package's unit's.
pub(crate) fn module_diagnostics_where(
    db: &dyn Db,
    file: SourceFile,
    keep: impl Fn(&Diagnostic) -> bool,
) -> Result<Vec<Diagnostic>, String> {
    let all = yan_db::module_diagnostics(db, file).clone()?;
    annotated(db, file, verified(db, file, all, keep)?)
}

/// `diags` of `file` with their habits and quotes grown (R293).
fn annotated(
    db: &dyn Db,
    file: SourceFile,
    mut diags: Vec<Diagnostic>,
) -> Result<Vec<Diagnostic>, String> {
    yan_diag::habit::annotate(file.text(db), &mut diags);
    unique_quotes(db, file, &mut diags);
    Ok(diags)
}

/// The diagnostics of `file` that `keep` holds, each fix kept only once verified (R292), with
/// their quotes as found. A fix still counts every diagnostic of the file when it is re-checked.
pub(crate) fn verified_where(
    db: &dyn Db,
    file: SourceFile,
    keep: impl Fn(&Diagnostic) -> bool,
) -> Result<Vec<Diagnostic>, String> {
    verified(
        db,
        file,
        yan_db::module_diagnostics(db, file).clone()?,
        keep,
    )
}

/// Those of `all`, the diagnostics of `file`, that `keep` holds, each fix kept only once verified.
fn verified(
    db: &dyn Db,
    file: SourceFile,
    all: Vec<Diagnostic>,
    keep: impl Fn(&Diagnostic) -> bool,
) -> Result<Vec<Diagnostic>, String> {
    // A fix is judged by what the file itself reports: a package's unit gives a file only the
    // diagnostics on it, where its own closure also carries its copies' (RFC 0187 D3).
    let path = file.path(db).display().to_string();
    let mut allowed = HashMap::new();
    for d in all.iter().filter(|d| d.file == path) {
        *allowed.entry(d.code.clone()).or_insert(0usize) += 1;
    }
    let mut diags: Vec<Diagnostic> = all.into_iter().filter(|d| keep(d)).collect();
    verify_fixes(db, file, &mut diags, &allowed)?;
    Ok(diags)
}

/// Grows each quote until it occurs once in its item (R293).
fn unique_quotes(db: &dyn Db, file: SourceFile, diags: &mut [Diagnostic]) {
    let src = file.text(db);
    let lines: Vec<&str> = src.lines().collect();
    let items: Vec<Span> = match yan_db::front(db, file) {
        Ok(Front::Hir(m, _)) => m.items.iter().map(|i| i.span).collect(),
        Ok(Front::Yir(m)) => m.items.iter().map(|i| i.span).collect(),
        _ => Vec::new(),
    };
    for d in diags {
        let Some(&line) = lines.get((d.span.line as usize).wrapping_sub(1)) else {
            continue;
        };
        let from = (d.span.col as usize).saturating_sub(1);
        let to = from + d.quote.len();
        if d.quote.is_empty() || line.get(from..to) != Some(d.quote.as_str()) {
            continue;
        }
        let item = match items
            .iter()
            .find(|s| (s.line..=s.end_line).contains(&d.span.line))
        {
            Some(s) => {
                lines[s.line as usize - 1..(s.end_line as usize).min(lines.len())].join("\n")
            }
            None => src.to_owned(),
        };
        d.quote = yan_diag::unique_quote(line, from, to, &item).to_owned();
    }
}

/// Applies each fix to a copy of the file and re-checks it. A fix that removes its diagnostic
/// and adds none is marked `verified: true`; any other fix is dropped (R292).
/// `allowed` counts each code among all the file's diagnostics.
fn verify_fixes(
    db: &dyn Db,
    file: SourceFile,
    diags: &mut [Diagnostic],
    allowed: &HashMap<String, usize>,
) -> Result<(), String> {
    const MAX_CANDIDATES: usize = 64;
    const MAX_SOURCE_BYTES: usize = 32 * 1024 * 1024;
    let settings = yan_db::Settings::get(db);
    let (strict, release) = (settings.strict(db), settings.release(db));
    let src = file.text(db);
    let mut scratch = None;
    let mut remaining = MAX_SOURCE_BYTES;
    let mut candidates = MAX_CANDIDATES;
    let limit = || "automatic fix verification exceeded its work budget".to_owned();
    for d in diags {
        for mut fix in std::mem::take(&mut d.fixes) {
            // A hole is filled later (R292): only auto and choice fixes are verified.
            if fix["applicability"] == "template" {
                d.fixes.push(fix);
                continue;
            }
            candidates = candidates.checked_sub(1).ok_or_else(limit)?;
            remaining = remaining.checked_sub(src.len()).ok_or_else(limit)?;
            // Account for replacements before constructing the edited document.
            if let Some(edits) = fix["edits"].as_array() {
                for edit in edits {
                    let bytes = edit["text"].as_str().map_or(0, str::len);
                    remaining = remaining.checked_sub(bytes).ok_or_else(limit)?;
                }
            }
            let Some(text) = apply_edits(src, &fix["edits"]) else {
                continue;
            };
            // The re-check reads only what the session may: beneath its served root.
            let scratch = scratch.get_or_insert_with(|| {
                // The editor's stage-zero budget holds for the re-check too.
                let fresh = Database::new(strict, release).with_analysis(settings.analysis(db));
                let fresh = if settings.untrusted(db) {
                    fresh.untrusted()
                } else {
                    fresh
                };
                match settings.served_root(db) {
                    Some(root) => fresh.confined(root),
                    None => fresh,
                }
            });
            let f = scratch.file(file.path(db), &text);
            // The edited module alone, under its own closure: its items say the same in its
            // package's unit (RFC 0187 D2).
            let Ok(after) = yan_db::module_diagnostics(scratch, f) else {
                continue;
            };
            let mut seen = HashMap::new();
            let own = file.path(db).display().to_string();
            let adds_none = after.iter().filter(|a| a.file == own).all(|a| {
                let count = seen.entry(a.code.as_str()).or_insert(0);
                *count += 1;
                *count + usize::from(a.code == d.code) <= allowed.get(&a.code).copied().unwrap_or(0)
            });
            if adds_none {
                fix["verified"] = serde_json::Value::Bool(true);
                d.fixes.push(fix);
            }
        }
    }
    Ok(())
}

/// `src` with each single-line edit applied, or `None` when an edit's span does not hold its
/// `search` text.
fn apply_edits(src: &str, edits: &serde_json::Value) -> Option<String> {
    let mut lines: Vec<String> = src.split('\n').map(str::to_owned).collect();
    let mut edits: Vec<_> = edits.as_array()?.iter().collect();
    edits.sort_by_key(|e| (e["span"]["line"].as_u64(), e["span"]["col"].as_u64()));
    for e in edits.into_iter().rev() {
        let span = &e["span"];
        if span["line"] != span["end_line"] {
            return None;
        }
        let line = lines.get_mut((span["line"].as_u64()? as usize).checked_sub(1)?)?;
        let from = (span["col"].as_u64()? as usize).checked_sub(1)?;
        let to = (span["end_col"].as_u64()? as usize).checked_sub(1)?;
        if line.get(from..to)? != e["search"].as_str()? {
            return None;
        }
        line.replace_range(from..to, e["text"].as_str()?);
    }
    Some(lines.join("\n"))
}

/// The diagnostics reported in item `name` of the module.
pub fn item_diagnostics(
    db: &dyn Db,
    file: SourceFile,
    name: &str,
) -> Result<Vec<Diagnostic>, String> {
    let items = yan_db::items(db, file)
        .as_ref()
        .map_err(|e| e.to_string())?;
    match items.iter().find(|i| i.key(db) == name) {
        Some(&i) => Ok(yan_db::item_diagnostics(db, i).clone()),
        None => Ok(diagnostics(db, file)?
            .into_iter()
            .filter(|d| d.item == name)
            .collect()),
    }
}

/// The text a one-line span covers.
pub(crate) fn span_text(src: &str, s: Span) -> &str {
    let l = source_line(src, s.line);
    let lo = (s.col.saturating_sub(1) as usize).min(l.len());
    let hi = if s.end_line == s.line {
        (s.end_col.saturating_sub(1) as usize).clamp(lo, l.len())
    } else {
        l.len()
    };
    l.get(lo..hi).unwrap_or("")
}

/// The callee path and span of the smallest call whose span holds the position.
pub(crate) fn innermost_call(m: &y::Module, line: u32, col: u32) -> Option<(y::Path, Span)> {
    let mut best: Option<(y::Path, Span)> = None;
    for it in &m.items {
        yan_core::path::walk(it, &mut |_, n| {
            if let yan_core::path::Node::Call(c) = n
                && contains(c.span, line, col)
                && best
                    .as_ref()
                    .is_none_or(|(_, b)| c.span != *b && contains(*b, c.span.line, c.span.col))
            {
                best = Some((c.path.clone(), c.span));
            }
        });
    }
    best
}

pub(crate) fn fenced(lang: &str, code: &str) -> String {
    format!("```{lang}\n{code}\n```")
}

pub(crate) fn is_contract(t: &str) -> bool {
    ["pre ", "post ", "ex ", "decreases ", "cost "]
        .iter()
        .any(|k| t.starts_with(k))
}

/// Whether a line indented `indent` continues a contract indented `at`: deeper, or its closing
/// bracket as the printer wraps it.
fn continues(t: &str, indent: usize, at: usize) -> bool {
    indent > at || (indent == at && t.starts_with([')', ']', '}']))
}

/// Splits a Yan Agent header into its decorator and `def` lines and its contract lines, dropping
/// the docstring between them.
fn split_header(h: &str) -> (String, Vec<String>) {
    let mut sig = Vec::new();
    let mut contracts = Vec::new();
    let mut lines = h.lines();
    for l in lines.by_ref() {
        sig.push(l);
        if !l.starts_with('@') && l.trim_end().ends_with(':') {
            break;
        }
    }
    let mut indent = 0;
    for l in lines {
        let t = l.trim_start();
        if is_contract(t) {
            indent = l.len() - t.len();
            contracts.push(t.to_owned());
        } else if let Some(c) = contracts.last_mut()
            && continues(t, l.len() - t.len(), indent)
        {
            c.push('\n');
            c.push_str(&l[indent..]);
        }
    }
    (sig.join("\n"), contracts)
}

#[derive(Clone, Debug, PartialEq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum InlayKind {
    /// The inferred type of a local binding written without one.
    Type,
    /// A Yan function's inferred `uses` (7, 15.6).
    Uses,
    /// A Yan function's inferred `fail` (15.6).
    Fail,
    /// The inferred `cost` of a function written without one (R610).
    Cost,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Inlay {
    pub line: u32,
    pub col: u32,
    pub kind: InlayKind,
    pub label: String,
}

/// Inlay hints for what the source leaves to inference, in source order.
pub fn inlays(db: &dyn Db, file: SourceFile) -> Vec<Inlay> {
    let Some(s) = yan_db::surface(file.path(db)) else {
        return Vec::new();
    };
    let Ok(Loaded::Ready(m, _, _)) = yan_db::load(db, file) else {
        return Vec::new();
    };
    let src = file.text(db);
    let mut out = Vec::new();
    if s != Surface::Yir {
        for_each_let(m, &mut |_, at, ty| {
            let rest = source_line(src, at.end_line)
                .get(at.end_col.saturating_sub(1) as usize..)
                .unwrap_or("");
            if at.line == at.end_line && at.line > 0 && !rest.trim_start().starts_with(':') {
                out.push(Inlay {
                    line: at.end_line,
                    col: at.end_col,
                    kind: InlayKind::Type,
                    label: format!(": {}", show_type(ty, s)),
                });
            }
        });
    }
    if s == Surface::Yn {
        yn_signatures(db, file, m, &mut out);
    }
    costs(src, m, &mut out);
    out.sort_by_key(|i| (i.line, i.col));
    out.dedup();
    out
}

/// The inferred `cost` of each source function without a `cost` line, at the end of its first
/// line, in every surface (R610).
fn costs(src: &str, m: &y::Module, out: &mut Vec<Inlay>) {
    use yan_hir::raise::Std;
    for it in &m.items {
        let y::ItemKind::Fn(d) = &it.kind else {
            continue;
        };
        let path = d.path.join(".");
        if path.starts_with("__")
            || yan_elab::StdInfo.inserted(&path)
            || d.contracts
                .iter()
                .any(|c| matches!(c, y::Contract::Cost { .. }))
        {
            continue;
        }
        let Some(label) = yan_elab::inferred_cost(&m.items, d) else {
            continue;
        };
        let line = d.name_span.line;
        out.push(Inlay {
            line,
            col: source_line(src, line).trim_end().len() as u32 + 1,
            kind: InlayKind::Cost,
            label: format!("  {label}"),
        });
    }
}

/// Inferred `uses` and `fail` of Yan functions that do not write them, after the signature.
fn yn_signatures(db: &dyn Db, file: SourceFile, m: &y::Module, out: &mut Vec<Inlay>) {
    let s = Surface::Yn;
    for it in &yan_db::yn_syntax(db, file).0.items {
        let yan_yn::ast::ItemKind::Fn(f) = &it.kind else {
            continue;
        };
        let sig = &f.sig;
        let Some(def) = m.items.iter().find_map(|i| match &i.kind {
            y::ItemKind::Fn(d) if d.path.last() == Some(&sig.name) => Some(d),
            _ => None,
        }) else {
            continue;
        };
        let (line, col) = (sig.span.end_line, sig.span.end_col);
        let caps: Vec<&str> = def
            .params
            .iter()
            .filter_map(|p| match p {
                y::Param::Cap { name, .. } => Some(name.as_str()),
                y::Param::Value { .. } => None,
            })
            .collect();
        if sig.uses.is_none() && !caps.is_empty() {
            out.push(Inlay {
                line,
                col,
                kind: InlayKind::Uses,
                label: format!(" uses {}", caps.join(", ")),
            });
        }
        if let (Some(t), None) = (&def.fail, &sig.fail) {
            out.push(Inlay {
                line,
                col,
                kind: InlayKind::Fail,
                label: format!(" fail {}", show_type(t, s)),
            });
        }
    }
}

/// Why a view was not printed.
#[derive(Debug)]
pub enum ViewError {
    /// The module has errors.
    Diagnostics(Vec<Diagnostic>),
    /// The module is outside the target surface's subset.
    Outside(String),
    /// A failure of the tool: no printer, no front end, an unsupported construct.
    Tool(String),
}

/// The module printed in another surface (16.4): any input as Yan Core, Yan as Yan Agent.
/// How [`view`] uses the spelling marks of elaboration (RFC 0034).
#[derive(Clone, Copy, Debug, Default)]
pub struct Marks {
    /// A mark that raise did not use is an error (D6).
    pub strict: bool,
    /// Raise with an empty table: the bare check of D7.
    pub bare: bool,
}

pub fn view(
    db: &dyn Db,
    file: SourceFile,
    as_: Surface,
    marks: Marks,
) -> Result<String, ViewError> {
    match (as_, yan_db::surface(file.path(db))) {
        (Surface::Yir, _) => match yan_db::load(db, file).as_ref().map_err(|m| tool(m))? {
            Loaded::Ready(m, _, _) => Ok(yan_core::print(m)),
            Loaded::Stopped(d) => Err(ViewError::Diagnostics(d.clone())),
        },
        // Yan's HIR printed by the Yan Agent printer: the Yan Agent projection of law 3 (16.5).
        (Surface::Yag, Some(Surface::Yn)) => {
            match yan_db::front(db, file).as_ref().map_err(|m| tool(m))? {
                Front::Hir(h, _) => yan_yag::resugar(with_inferred_fails(db, file, h))
                    .map(|x| yan_yag::print(&x))
                    .map_err(|what| ViewError::Outside(what.to_owned())),
                Front::Stopped(d) => Err(ViewError::Diagnostics(d.clone())),
                Front::Yir(_) => unreachable!("a .yn file has a Yan front end"),
            }
        }
        // print(raise(elaborate(X))) as Yan: the Yan projection of law 5 (16.4).
        (Surface::Yn, Some(Surface::Yn)) => canonical(file.path(db), file.text(db)),
        (Surface::Yn, Some(Surface::Yag)) => {
            match yan_db::front(db, file).as_ref().map_err(|m| tool(m))? {
                Front::Hir(h, _) => to_yn(h),
                Front::Stopped(d) => Err(ViewError::Diagnostics(d.clone())),
                Front::Yir(_) => unreachable!("a .yag file has a Yan Agent front end"),
            }
        }
        (Surface::Yn, _) => to_yn(&raised(db, file, marks)?),
        // print(resugar(raise(elaborate(X)))) (16.4, R559).
        (Surface::Yag, _) => yan_yag::resugar(raised(db, file, marks)?)
            .map(|x| yan_yag::print(&x))
            .map_err(|what| ViewError::Outside(what.to_owned())),
    }
}

/// Yan's HIR `h` with the `fail` that elaboration inferred (15.3) written on each function that
/// omits it, since Yan Agent writes every header in full. A module that does not elaborate keeps
/// its HIR as written.
fn with_inferred_fails(db: &dyn Db, file: SourceFile, h: &yan_hir::Module) -> yan_hir::Module {
    let mut h = h.clone();
    let infers = |i: &yan_hir::Item| matches!(&i.kind, yan_hir::ItemKind::Func(f) if f.infer_fail);
    if !h.items.iter().any(infers) {
        return h;
    }
    let Ok(raised) = raised(db, file, Marks::default()) else {
        return h;
    };
    let fails: HashMap<&str, &[yan_hir::Type]> = raised
        .items
        .iter()
        .filter_map(|i| match &i.kind {
            yan_hir::ItemKind::Func(f) => Some((
                f.name.as_str(),
                f.ret.as_ref().map_or(&[][..], |r| r.fail.as_slice()),
            )),
            _ => None,
        })
        .collect();
    for i in &mut h.items {
        if let yan_hir::ItemKind::Func(f) = &mut i.kind
            && f.infer_fail
            && let Some(fail) = fails.get(f.name.as_str()).filter(|t| !t.is_empty())
        {
            f.ret
                .get_or_insert_with(|| yan_hir::RetType {
                    ty: None,
                    fail: Vec::new(),
                    from: Vec::new(),
                })
                .fail = fail.to_vec();
        }
    }
    h
}

/// `h` as Yan text, or what it holds that Yan cannot spell.
pub fn yn_text(h: &yan_hir::Module) -> Result<String, String> {
    to_yn::to_yn(h).map(|m| yan_yn::print(&m))
}

fn to_yn(h: &yan_hir::Module) -> Result<String, ViewError> {
    to_yn::to_yn(h)
        .map(|m| yan_yn::print(&m))
        .map_err(ViewError::Outside)
}

/// The Yan Core module of `file` raised to the HIR, with the spellings its trivia kept.
fn raised(db: &dyn Db, file: SourceFile, marks: Marks) -> Result<yan_hir::Module, ViewError> {
    match yan_db::load(db, file).as_ref().map_err(|m| tool(m))? {
        Loaded::Ready(m, trivia, _) => {
            let trivia = &if marks.bare {
                trivia.bare()
            } else {
                trivia.clone()
            };
            let raised = yan_hir::in_module::raise(m, trivia, &yan_elab::StdInfo)
                .map_err(|e| unsupported(&format!("raising {e}")))?;
            if marks.strict {
                let unused = yan_hir::raise::unconsumed(trivia, &raised);
                if !unused.is_empty() {
                    return Err(ViewError::Diagnostics(unused_spellings(
                        file.path(db),
                        m,
                        &unused,
                    )?));
                }
            }
            Ok(raised.module)
        }
        Loaded::Stopped(d) => Err(ViewError::Diagnostics(d.clone())),
    }
}

/// E279 for each spelling that `raise` did not use (16.5, RFC 0034 D6), at its item.
fn unused_spellings(
    path: &Path,
    m: &y::Module,
    unused: &[yan_hir::raise::Unused],
) -> Result<Vec<Diagnostic>, ViewError> {
    let hashes = yan_core::hash::hash_module(m).map_err(|e| tool(&e.to_string()))?;
    let spans: HashMap<String, Span> = m
        .items
        .iter()
        .zip(hashes)
        .map(|(it, h)| (h.identity.to_string(), it.span))
        .collect();
    let file = path.display().to_string();
    Ok(unused
        .iter()
        .map(|u| {
            let at = spans.get(&u.item).copied().unwrap_or_default();
            Diagnostic::error(
                "E279",
                &file,
                at,
                "",
                yan_diag::message("E279", &[("spelling", &u.what)]),
            )
            .with_item(&u.item)
        })
        .collect())
}

/// `src` in canonical form (18.4): print(parse(src)), for the surfaces with a printer.
pub fn canonical(path: &Path, src: &str) -> Result<String, ViewError> {
    let name = path.display().to_string();
    let (text, diags) = match yan_db::surface(path) {
        Some(Surface::Yag) => {
            let (m, d) = yan_yag::parse(&name, src, false);
            let text = m
                .filter(|_| !yan_db::has_error(&d))
                .map(|m| yan_yag::print_source(&m, src));
            (text, d)
        }
        Some(Surface::Yn) => {
            let (m, d) = yan_yn::parse(&name, src);
            ((!yan_db::has_error(&d)).then(|| yan_yn::print(&m)), d)
        }
        _ => return Err(ViewError::Tool(format!("{name}: no printer for this file"))),
    };
    text.ok_or(ViewError::Diagnostics(diags))
}

/// `yan fmt` of one file (18.5): the formatted text, with an item that fails to read kept byte
/// for byte, and the file's diagnostics.
pub fn format(path: &Path, src: &str) -> Result<(Option<String>, Vec<Diagnostic>), ViewError> {
    let name = path.display().to_string();
    match yan_db::surface(path) {
        Some(Surface::Yag) => Ok(yan_yag::format(&name, src)),
        Some(Surface::Yn) => Ok(yan_yn::format(&name, src)),
        _ => Err(ViewError::Tool(format!("{name}: no printer for this file"))),
    }
}

pub fn surface_name(s: Surface) -> &'static str {
    match s {
        Surface::Yir => "yir",
        Surface::Yag => "yag",
        Surface::Yn => "yn",
    }
}

pub fn surface_title(s: Surface) -> &'static str {
    match s {
        Surface::Yir => "Yan",
        Surface::Yag => "Yan Agent",
        Surface::Yn => "Yan",
    }
}

fn tool(msg: &str) -> ViewError {
    ViewError::Tool(msg.to_owned())
}

fn unsupported(what: &str) -> ViewError {
    ViewError::Tool(format!("not supported yet: {what}"))
}

/// A Yan Core type in a surface's spelling (16.3).
pub fn show_type(t: &y::Type, s: Surface) -> String {
    if s == Surface::Yir {
        return yan_core::type_text(t);
    }
    match t {
        y::Type::Named(n) => {
            let head = n.path.join(".");
            let args: Vec<String> = n
                .args
                .iter()
                .map(|a| match a {
                    y::TArg::Type(t) => show_type(t, s),
                    y::TArg::Nat(k) => k.clone(),
                })
                .collect();
            match (head.as_str(), s, args.as_slice()) {
                ("Unit", Surface::Yag, []) => "None".to_owned(),
                ("Option", Surface::Yag, [a]) => format!("{a} | None"),
                _ => {
                    let head = yan_names::type_name(&head, Surface::Yir, s).unwrap_or(&head);
                    if args.is_empty() {
                        head.to_owned()
                    } else {
                        format!("{head}[{}]", args.join(", "))
                    }
                }
            }
        }
        y::Type::Tuple(ts) => {
            let ts: Vec<String> = ts.iter().map(|t| show_type(t, s)).collect();
            match s {
                Surface::Yag => format!("tuple[{}]", ts.join(", ")),
                _ => format!("({})", ts.join(", ")),
            }
        }
        _ => yan_core::type_text(t),
    }
}

/// Every local binding the source names: its name, the span of its pattern and its type.
fn for_each_let(m: &y::Module, f: &mut dyn FnMut(&str, Span, &y::Type)) {
    for it in &m.items {
        match &it.kind {
            y::ItemKind::Fn(d) | y::ItemKind::Gen(d) => {
                if let Some(b) = &d.body {
                    block(b, f);
                }
            }
            y::ItemKind::Impl(i) => {
                for d in &i.fns {
                    if let Some(b) = &d.body {
                        block(b, f);
                    }
                }
            }
            _ => {}
        }
    }
}

fn block(b: &y::Block, f: &mut dyn FnMut(&str, Span, &y::Type)) {
    for s in &b.stmts {
        match &s.kind {
            y::StmtKind::Let {
                pat: y::Pat::Bind(name),
                pat_span,
                ty,
                ..
            } if !name.starts_with('_') => f(name, *pat_span, ty),
            y::StmtKind::If { then, els, .. } | y::StmtKind::ComptimeIf { then, els, .. } => {
                block(then, f);
                if let Some(e) = els {
                    block(e, f);
                }
            }
            y::StmtKind::Match { arms, .. } => arms.iter().for_each(|(_, b)| block(b, f)),
            y::StmtKind::Loop { body, .. }
            | y::StmtKind::Jp { body, .. }
            | y::StmtKind::With { body, .. }
            | y::StmtKind::ComptimeFor { body, .. }
            | y::StmtKind::Unsafe(body) => block(body, f),
            y::StmtKind::Par { blocks, .. } => blocks.iter().for_each(|b| block(b, f)),
            _ => {}
        }
    }
}

fn contains(s: Span, line: u32, col: u32) -> bool {
    (s.line, s.col) <= (line, col) && (line, col) < (s.end_line, s.end_col)
}

fn source_line(src: &str, line: u32) -> &str {
    src.lines()
        .nth(line.saturating_sub(1) as usize)
        .unwrap_or("")
}

fn single(it: &yan_hir::Item) -> yan_hir::Module {
    yan_hir::Module {
        header: Vec::new(),
        attrs: Vec::new(),
        doc: None,
        items: vec![it.clone()],
        reexports: Vec::new(),
    }
}

/// Signatures, docstrings, contracts and examples: each function's canonical text up to its
/// first body statement, and every other item whole. A budget in tokens (four bytes each)
/// keeps items in module order while they fit.
pub fn sig(m: &yan_hir::Module, budget: Option<usize>) -> String {
    let mut out = Vec::new();
    let mut used = 0;
    for it in &m.items {
        let text = yan_yag::print(&single(it));
        let text = match &it.kind {
            yan_hir::ItemKind::Func(_) | yan_hir::ItemKind::Lemma(_) => header(&text),
            _ => text.trim_end().to_owned(),
        };
        used += text.len() / 4 + 1;
        if budget.is_some_and(|b| used > b) {
            break;
        }
        out.push(text);
    }
    out.join("\n\n")
}

/// The decorator, `def` and continuation lines, then the docstring and contract lines.
fn header(item: &str) -> String {
    let mut lines = item.lines();
    let mut out: Vec<&str> = Vec::new();
    for l in lines.by_ref() {
        out.push(l);
        if !l.starts_with('@') && l.trim_end().ends_with(':') {
            break;
        }
    }
    let mut in_doc = false;
    let mut contract_indent = None;
    for l in lines {
        let t = l.trim_start();
        let indent = l.len() - t.len();
        if in_doc || t.starts_with("\"\"\"") {
            let opens = t.starts_with("\"\"\"") && !in_doc;
            out.push(l);
            let closes = t.ends_with("\"\"\"") && (!opens || t.len() >= 6);
            in_doc = !closes;
        } else if is_contract(t) {
            out.push(l);
            contract_indent = Some(indent);
        } else if contract_indent.is_some_and(|c| continues(t, indent, c)) {
            out.push(l);
        } else {
            break;
        }
    }
    out.join("\n")
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;

    const SRC: &str = "def f(x: int) -> int:\n    y = x + 1\n    z: int = y\n    return z\n";

    fn yag_view(src: &str) -> Result<String, String> {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yn"), src);
        view(&db, file, Surface::Yag, Marks::default()).map_err(|e| match e {
            ViewError::Outside(what) => what,
            other => panic!("{other:?}"),
        })
    }

    #[test]
    fn a_copy_out_of_a_borrowed_parameter_prints_as_written() {
        // #2861: the copy elaboration inserts for `c = s` carries its origin, so raise leaves it out.
        let src = "type Shape = Circle(r: float) | Rect(w: float, h: float)\n\ndef flat(s: Shape) -> str:\n    c = s\n    return f\"{c}\"\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        let strict = Marks {
            strict: true,
            bare: false,
        };
        let got = view(&db, file, Surface::Yag, strict).expect("raises");
        assert_eq!(got, src);
    }

    #[test]
    fn a_yan_name_that_is_a_yan_agent_keyword_is_outside_the_subset() {
        // #2678: Yan Agent renames nothing (16.4) and cannot spell `pass`, so the item is reported.
        let src = "pass(x: int) -> int = x + 1\n\nf() -> int = pass(1)\n";
        assert_eq!(
            yag_view(src),
            Err("the name `pass`, a Yan Agent keyword".to_owned())
        );
        let param = "g(from: int, to: int) -> int = from + to\n";
        assert_eq!(
            yag_view(param),
            Err("the name `from`, a Yan Agent keyword".to_owned())
        );
        let field = "type R = { lambda: int }\n";
        assert!(yag_view(field).is_err());
        assert!(yag_view("h(x: int) -> int = x + 1\n").is_ok());
    }

    #[test]
    fn a_one_character_str_taken_as_char_prints_as_written() {
        // #2858: `"0"` where a `char` is expected (R802) keeps its `str` spelling.
        let src = "def is_digit(c: char) -> bool:\n    return c >= \"0\" and c <= \"9\"\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        let strict = Marks {
            strict: true,
            bare: false,
        };
        assert_eq!(view(&db, file, Surface::Yag, strict).expect("raises"), src);
    }

    #[test]
    fn forms_yan_agent_cannot_spell_are_outside_the_subset() {
        // #2676: a `derived` block (R1181), `unsafe trait` and `unsafe impl` (R1283) and an
        // impl's `sub` are reported, not dropped.
        let derived =
            "trait Describe\n  names(self) -> str\n  derived\n    names(self) -> str = \"x\"\n";
        assert_eq!(yag_view(derived), Err("a `derived` block".to_owned()));
        let unsafe_trait = "unsafe trait Raw\n  peek(self) -> int\n";
        assert_eq!(yag_view(unsafe_trait), Err("an `unsafe trait`".to_owned()));
        let sub = "type Grid = { w: int }\n\nimpl Index[int] for Grid\n  sub at(self, k: int) -> int =\n    yield self.w + k\n";
        assert_eq!(yag_view(sub), Err("a `sub` item".to_owned()));
    }

    #[test]
    fn unused_spelling_is_e279_at_its_item() {
        let m = y::Module {
            header: Vec::new(),
            path: y::Path::default(),
            items: Vec::new(),
        };
        let unused = [yan_hir::raise::Unused {
            item: "h".to_owned(),
            what: "Out at h [0]".to_owned(),
        }];
        let d = unused_spellings(Path::new("t.yag"), &m, &unused).unwrap();
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, "E279");
        assert_eq!(d[0].file, "t.yag");
        assert_eq!(d[0].message, "spelling not used by raise: Out at h [0]");
    }

    /// An `ex` error sits on the written token that causes it, as a body error does (#3252).
    #[test]
    fn an_ex_error_is_at_its_written_token() {
        let src = "def f(xs: list[int]) -> int:\n    ex f(&[1, 2]) == 2\n    return len(xs)\n";
        let mut db = Database::new(false, false);
        let d = examples::ex_errors(&mut db, Path::new("m.yag"), src).unwrap();
        let at: Vec<_> = d
            .iter()
            .map(|d| (d.code.as_str(), d.span.line, d.span.col))
            .collect();
        assert_eq!(at, [("E405", 2, 10)], "{d:?}");
    }

    #[test]
    fn fix_verification_keeps_the_untrusted_policy() {
        for trusted in [true, false] {
            let mut db = Database::new(false, false);
            if !trusted {
                db = db.untrusted();
            }
            let file = db.file(Path::new("m.yn"), "let x: int = 1\n");
            let mut d = Diagnostic::error("E200", "m.yn", Span::default(), "", "test");
            d.fixes.push(serde_json::json!({
                "applicability": "auto",
                "edits": [{
                    "span": {"line":1, "end_line":1, "col":14, "end_col":15},
                    "search": "1", "text": "#(1 + 2)"
                }]
            }));
            verify_fixes(&db, file, std::slice::from_mut(&mut d), &HashMap::new()).unwrap();
            assert_eq!(!d.fixes.is_empty(), trusted, "{:?}", d.fixes);
        }
    }

    #[test]
    fn only_verified_fixes_are_reported() {
        let src = "def f(name: str, count: int) -> int:\n    _ = name\n    return cont + 1\n\n\
                   def g(nane: str, pane: int) -> int:\n    _ = pane\n    return nam + 1\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        let fixes: Vec<_> = diagnostics(&db, file)
            .unwrap()
            .iter()
            .map(|d| {
                d.fixes
                    .iter()
                    .map(|f| (f["edits"][0]["text"].clone(), f["verified"].clone()))
                    .collect::<Vec<_>>()
            })
            .collect();
        // `nane + 1` would be a new E201, so g's near name is dropped.
        assert_eq!(fixes, [vec![("count".into(), true.into())], vec![]]);
    }

    /// The re-check of a fix reads what the session reads: a `yan.toml` above the served root
    /// turns W861 on only outside it, so it does not make the fix look like it adds a warning.
    #[test]
    fn fixes_are_verified_beneath_the_served_root() {
        let dir = std::env::temp_dir().join(format!("yan-ide-served-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let root = dir.join("served");
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(
            dir.join("yan.toml"),
            "[lint]\nmissing-sub-item-docs = true\n",
        )
        .unwrap();
        let src = "def f(name: str, count: int) -> int:\n    _ = name\n    return cont + 1\n\n\
                   pub def h(x: int) -> int:\n    \"\"\"Does h.\"\"\"\n    return x\n";
        let mut db = Database::new(false, false).confined(&root);
        let file = db.file(&root.join("m.yag"), src);
        let fixes: Vec<_> = diagnostics(&db, file)
            .unwrap()
            .iter()
            .flat_map(|d| d.fixes.iter().map(|f| f["verified"].clone()))
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(fixes, [serde_json::Value::Bool(true)]);
    }

    #[test]
    fn header_keeps_doc_and_contracts() {
        let f = "@inline\ndef f(x: int) -> int:\n    \"\"\"Doc\n    more.\"\"\"\n    pre x > 0\n    ex f(1) == 2\n    return x + 1\n";
        assert_eq!(
            header(f),
            "@inline\ndef f(x: int) -> int:\n    \"\"\"Doc\n    more.\"\"\"\n    pre x > 0\n    ex f(1) == 2"
        );
        let wrapped =
            "def f(x: int) -> int:\n    ex f(\n        1,\n    ) == 2\n    return x + 1\n";
        let (sig, contracts) = split_header(&header(wrapped));
        assert_eq!(sig, "def f(x: int) -> int:");
        assert_eq!(contracts, ["ex f(\n    1,\n) == 2"]);
    }

    #[test]
    fn inlays_show_only_unwritten_types() {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), SRC);
        let labels: Vec<_> = inlays(&db, file)
            .into_iter()
            .filter(|i| i.kind != InlayKind::Cost)
            .map(|i| (i.line, i.col, i.label))
            .collect();
        assert_eq!(labels, [(2, 6, ": int".to_owned())]);
    }

    #[test]
    fn inlays_show_inferred_cost_where_none_is_written() {
        let src = "def total(xs: list[int]) -> int:\n    t = 0\n    for x in xs:\n        t += x\n    return t\n\n\
                   def kept(xs: list[int]) -> int:\n    cost steps <= len(xs) + 1\n    return total(xs)\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        let labels: Vec<_> = inlays(&db, file)
            .into_iter()
            .filter(|i| i.kind == InlayKind::Cost)
            .map(|i| (i.line, i.col, i.label))
            .collect();
        assert_eq!(
            labels,
            [(1, 33, "  cost steps <= len(xs), alloc <= 0".to_owned())]
        );
    }

    #[test]
    fn yn_inlays_show_inferred_uses() {
        let src = "sq(x: int) -> int = x * x\n\nmain() =\n  let a = sq(2)\n  io.print(\"\\(a)\")\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yn"), src);
        let labels: Vec<_> = inlays(&db, file)
            .into_iter()
            .filter(|i| i.kind != InlayKind::Cost)
            .map(|i| (i.line, i.col, i.label))
            .collect();
        assert_eq!(
            labels,
            [(3, 7, " uses io".to_owned()), (4, 8, ": int".to_owned())]
        );
    }

    #[test]
    fn hover_shows_bindings_and_signatures() {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), SRC);
        assert_eq!(hover(&db, file, 2, 5).unwrap().text, "y: int");
        assert_eq!(
            hover(&db, file, 1, 5).unwrap().text,
            "def f(x: int) -> int:"
        );
        assert!(hover(&db, file, 4, 1).is_none());
    }

    const DOCUMENTED: &str = "def shift(p: int, d: int) -> int:\n    \"\"\"Moves a point.\n\n    Returns the moved point.\n\n    Args:\n        p: the point\n        d: the offset\n    \"\"\"\n    pre d >= 0\n    ex shift(1, 2) == 3\n    return p + d\n\npub def main() uses io:\n    io.print(f\"{shift(1, 2)}\")\n";

    #[test]
    fn hover_shows_doc_contracts_and_sections_at_the_name_and_at_calls() {
        let want = "```yag\ndef shift(p: int, d: int) -> int:\n```\n\nMoves a point.\n\nReturns the moved point.\n\n```yag\npre d >= 0\nex shift(1, 2) == 3\n```\n\n**Args**\n\n- `p`: the point\n- `d`: the offset";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), DOCUMENTED);
        assert_eq!(hover(&db, file, 1, 6).unwrap().text, want);
        let at_call = hover(&db, file, 15, 18).unwrap();
        assert_eq!(at_call.text, want);
        assert_eq!(at_call.span.line, 15);
    }

    #[test]
    fn hover_on_a_parameter_shows_its_args_entry() {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), DOCUMENTED);
        assert_eq!(
            hover(&db, file, 1, 11).unwrap().text,
            "```yag\np: int\n```\n\nthe point"
        );
        let src = "--- Adds.\n---\n--- Args:\n---     x: the input\nadd(x: int, y: int) -> int =\n  x + y\n";
        let file = db.file(Path::new("n.yn"), src);
        assert_eq!(
            hover(&db, file, 5, 5).unwrap().text,
            "```yn\nx: int\n```\n\nthe input"
        );
        assert_eq!(hover(&db, file, 5, 13).unwrap().text, "y: int");
    }

    #[test]
    fn hover_on_a_field_shows_its_attributes_entry() {
        let src = "class Point:\n    \"\"\"A point.\n\n    Attributes:\n        x: across\n    \"\"\"\n    x: int\n    y: int\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        assert_eq!(
            hover(&db, file, 7, 5).unwrap().text,
            "```yag\nx: int\n```\n\nacross"
        );
        assert_eq!(hover(&db, file, 8, 5).unwrap().text, "y: int");
        let src =
            "--- A point.\n---\n--- Attributes:\n---     x: across\ntype P = { x: int, y: int }\n";
        let file = db.file(Path::new("n.yn"), src);
        assert_eq!(
            hover(&db, file, 5, 12).unwrap().text,
            "```yn\nx: int\n```\n\nacross"
        );
        assert_eq!(hover(&db, file, 5, 20).unwrap().text, "y: int");
    }

    #[test]
    fn hover_reads_yan_doc_comments() {
        let src = "--- Adds one.\ninc(x: int) -> int =\n  pre x > 0\n  x + 1\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yn"), src);
        let h = hover(&db, file, 2, 2).unwrap().text;
        assert_eq!(
            h,
            "```yn\ninc(x: int) -> int =\n```\n\nAdds one.\n\n```yn\npre x > 0\n```"
        );
    }

    #[test]
    fn function_values_and_their_calls_print_as_written() {
        // #4461: a function used as a value prints by its name, not as the lambda elaboration
        // makes of it, whose parameter names no surface can write (E110); and a call of a value
        // that is not a name, as `fs[i](5)`, keeps its callee instead of dropping it to `_ = fs[i]`.
        let src = concat!(
            "class Bad:\n",
            "    code: int\n",
            "\n",
            "def inc(x: int) -> int:\n",
            "    return x + 1\n",
            "\n",
            "def add(a: int, b: int) -> int:\n",
            "    return a + b\n",
            "\n",
            "def boom(x: int) -> int fail Bad:\n",
            "    if x < 0:\n",
            "        fail Bad(code=x)\n",
            "    return x\n",
            "\n",
            "def make() -> Callable[[int], int]:\n",
            "    return inc\n",
            "\n",
            "def fold(f: Callable[[int, int], int], xs: list[int]) -> int:\n",
            "    acc = 0\n",
            "    for x in xs:\n",
            "        acc = f(acc, x)\n",
            "    return acc\n",
            "\n",
            "def run(f: Callable[[int], int, fail(Bad)], v: int) -> int fail Bad:\n",
            "    return f(v)?\n",
            "\n",
            "pub def main() uses io:\n",
            "    fs: list[Callable[[int], int]] = [inc]\n",
            "    i = 0\n",
            "    io.print(f\"{fs[i](5)}\")\n",
            "    t = (inc, 2)\n",
            "    io.print(f\"{t[0](3)} {make()(4)} {fold(add, [1, 2])}\")\n",
            "    r = run(boom, 7) else e -> e.code\n",
            "    io.print(f\"{r} {sorted(['bb', 'a'], key=len)}\")\n",
        );
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        let strict = Marks {
            strict: true,
            bare: false,
        };
        assert_eq!(view(&db, file, Surface::Yag, strict).expect("raises"), src);
        // A call of a written local is no use of it as a value: without marks, the closure it
        // binds keeps its untyped binding (RFC 0109).
        let called =
            "pub def main() uses io:\n    f = lambda x: x + 1\n    io.print(f\"{f(1)}\")\n";
        let file = db.file(Path::new("c.yag"), called);
        let bare = Marks {
            strict: false,
            bare: true,
        };
        assert_eq!(view(&db, file, Surface::Yag, bare).expect("raises"), called);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SymbolKind {
    Function,
    Record,
    Type,
    Trait,
    Impl,
    Const,
    Extern,
}

/// A top-level item: its name, the item's whole span and the name's span.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Symbol {
    pub name: String,
    pub kind: SymbolKind,
    pub span: Span,
    pub name_span: Span,
}

/// The module's items in source order. Empty while the front end stops. An item's span runs from
/// its first token to its last non-blank line, since the front ends record only the start.
pub fn symbols(db: &dyn Db, file: SourceFile) -> Vec<Symbol> {
    use yan_hir::ItemKind as K;
    let src = file.text(db);
    let Ok(front) = yan_db::front(db, file).as_ref() else {
        return Vec::new();
    };
    let lines: Vec<&str> = src.lines().collect();
    let line_at = |line: u32| {
        lines
            .get(line.saturating_sub(1) as usize)
            .copied()
            .unwrap_or("")
    };
    let name_at = |s: Span| {
        let line = line_at(s.line);
        let (a, b) = (s.col as usize - 1, (s.end_col as usize - 1).min(line.len()));
        line.get(a..b).unwrap_or("").to_owned()
    };
    let mut out: Vec<Symbol> = match front {
        Front::Hir(m, _) => m
            .items
            .iter()
            .filter_map(|it| {
                let kind = match &it.kind {
                    K::Func(_) | K::Lemma(_) | K::Sub(_) => SymbolKind::Function,
                    K::Record(_) => SymbolKind::Record,
                    K::Type(_) => SymbolKind::Type,
                    K::Trait(_) => SymbolKind::Trait,
                    K::Impl(_) => SymbolKind::Impl,
                    K::Const { .. } => SymbolKind::Const,
                    K::Extern(_) => SymbolKind::Extern,
                    K::Verbatim(_) => return None,
                };
                Some(Symbol {
                    name: name_at(it.name_span),
                    kind,
                    span: it.span,
                    name_span: it.name_span,
                })
            })
            .collect(),
        Front::Yir(m) => m
            .items
            .iter()
            .filter_map(|it| match &it.kind {
                y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => Some(Symbol {
                    name: name_at(f.name_span),
                    kind: SymbolKind::Function,
                    span: it.span,
                    name_span: f.name_span,
                }),
                _ => None,
            })
            .collect(),
        Front::Stopped(_) => Vec::new(),
    };
    out.sort_by_key(|s| s.span.line);
    for i in 0..out.len() {
        let next = out
            .get(i + 1)
            .map_or(lines.len() as u32 + 1, |n| n.span.line);
        let start = out[i].span;
        let last = (start.line..next)
            .rev()
            .find(|l| !line_at(*l).trim().is_empty())
            .unwrap_or(start.line);
        out[i].span.end_line = last;
        out[i].span.end_col = line_at(last).len() as u32 + 1;
    }
    out
}

#[cfg(test)]
mod fix_budget_tests {
    use super::*;

    #[test]
    fn automatic_fix_checks_fail_loudly_at_the_candidate_limit() {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("budget.yag"), "");
        let mut diagnostic = Diagnostic::error(
            "E000",
            "budget.yag",
            Span {
                line: 1,
                col: 1,
                end_line: 1,
                end_col: 1,
            },
            "",
            "test",
        );
        // Malformed edits are rejected without a compile, but still cost a verification attempt.
        let template = serde_json::json!({"applicability": "template"});
        let malformed = serde_json::json!({"applicability": "choice"});
        diagnostic.fixes = vec![template.clone(); 70];
        diagnostic.fixes.extend(vec![malformed.clone(); 64]);
        let mut below_limit = [diagnostic.clone()];
        verify_fixes(&db, file, &mut below_limit, &HashMap::new()).unwrap();
        assert_eq!(below_limit[0].fixes, vec![template; 70]);
        diagnostic.fixes.push(malformed);
        assert_eq!(
            verify_fixes(&db, file, &mut [diagnostic], &HashMap::new()).unwrap_err(),
            "automatic fix verification exceeded its work budget"
        );
    }

    #[test]
    fn a_free_call_of_a_std_test_method_prints_free() {
        // #2859: `trace(r)` keeps its `Function` mark and prints as written, not as `r.trace()`.
        let src = "pub def main() uses io:\n    with rand = seeded(0):\n        r = record([rand])\n        a = rand.next_u64()\n        t = trace(r)\n        io.print(f\"{len(t.entries)} {a}\")\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        let strict = Marks {
            strict: true,
            bare: false,
        };
        let got = view(&db, file, Surface::Yag, strict).expect("raises");
        assert!(got.contains("        t = trace(r)\n"), "{got}");
    }
}
