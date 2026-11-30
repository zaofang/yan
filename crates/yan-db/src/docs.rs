//! Doc lints W831 to W833 (R317, 18.9) on function docstrings, read from the source text.

use std::collections::HashSet;

use yan_diag::{Diagnostic, Severity, Span};
use yan_hir as j;
use yan_names::Surface;

/// `sub_items` enables W861, the opt-in missing sub-item doc lint (`yan.toml`, R848).
pub(crate) fn lint(
    file: &str,
    src: &str,
    m: &j::Module,
    surface: Surface,
    sub_items: bool,
) -> Vec<Diagnostic> {
    let names = item_names(m);
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    if surface == Surface::Yag {
        out.extend(foreign_docs(file, &lines, m));
        out.extend(double_docs(file, &lines, m));
        out.extend(stray_docs(file, &lines));
    }
    for it in &m.items {
        let j::ItemKind::Func(f) = &it.kind else {
            continue;
        };
        let parsed = f
            .body
            .as_ref()
            .and_then(|b| b.doc.as_deref())
            .map(j::doc::parse);
        let doc = parsed
            .as_ref()
            .and_then(|_| j::doc::docstring(&lines, f.name_span.line as usize));
        let args = match (&parsed, doc) {
            (Some(d), Some((first, _))) => args_entries(&lines, first, d),
            _ => Vec::new(),
        };
        if surface == Surface::Yag {
            out.extend(param_docs(
                file,
                &lines,
                it.vis.is_pub(),
                sub_items,
                f,
                doc,
                &args,
            ));
        }
        let Some((first, last)) = doc else {
            continue;
        };
        let mut warn = |code: &str, line: usize, col: usize, len: usize, msg: String| {
            let span = Span {
                line: line as u32 + 1,
                col: col as u32 + 1,
                end_line: line as u32 + 1,
                end_col: (col + len) as u32 + 1,
            };
            let quote = &lines[line][col..col + len];
            let mut d = Diagnostic::error(code, file, span, quote, msg).with_item(&f.name);
            d.severity = Severity::Warning;
            out.push(d);
        };
        let fences = j::doc::fences(lines[first..=last].iter().copied());
        for (k, line) in lines.iter().enumerate().take(last + 1).skip(first) {
            let at = k - first;
            let text = fences
                .iter()
                .find(|fe| fe.close == Some(at) && fe.tag == "text");
            if let Some(fe) = text {
                let body: Vec<&str> = fe.body.iter().map(|l| l.trim_start()).collect();
                if is_code(&body.join("\n"), surface) {
                    warn(
                        "W833",
                        first + fe.open,
                        fe.indent + 3,
                        4,
                        yan_diag::message("W833", &[]),
                    );
                }
            }
            let fenced = fences
                .iter()
                .any(|fe| fe.open <= at && fe.close.is_none_or(|c| at <= c));
            if fenced {
                continue;
            }
            for (col, name) in links(line) {
                if !names.contains(name) {
                    warn(
                        "W831",
                        k,
                        col,
                        name.len(),
                        yan_diag::message("W831", &[("name", name)]),
                    );
                }
            }
        }
        let unit = f.ret.as_ref().and_then(|r| r.ty.as_ref()).is_none();
        let returns = parsed.iter().flat_map(|d| &d.sections);
        for sec in returns.filter(|s| s.tag == "Returns" && unit) {
            let k = first + sec.line;
            if k <= last {
                let indent = lines[k].len() - lines[k].trim_start().len();
                warn(
                    "W860",
                    k,
                    indent,
                    "Returns:".len(),
                    yan_diag::message("W860.returns_on_unit", &[("name", &f.name)]),
                );
            }
        }
        let sections = parsed.iter().flat_map(|d| &d.sections);
        for sec in sections.filter(|s| matches!(s.tag, "Uses" | "Fails")) {
            let written = if sec.tag == "Uses" { uses(f) } else { fails(f) };
            let said: HashSet<&str> = sec
                .text
                .split([',', '\n'])
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .collect();
            let sig: HashSet<&str> = written.iter().map(String::as_str).collect();
            let k = first + sec.line;
            if said != sig && k <= last {
                let mut sig: Vec<&str> = sig.into_iter().collect();
                sig.sort_unstable();
                let section = format!("{}:", sec.tag);
                let indent = lines[k].len() - lines[k].trim_start().len();
                warn(
                    "W832",
                    k,
                    indent,
                    section.len(),
                    yan_diag::message(
                        "W832",
                        &[("section", &section), ("signature", &sig.join(", "))],
                    ),
                );
            }
        }
    }
    out
}

/// N41 to N43: parameter, attribute and member docs written in the Python conventions.
fn foreign_docs(file: &str, lines: &[&str], m: &j::Module) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut note = |code: &str, k: usize, item: &str, msg: &str| {
        let col = lines[k].len() - lines[k].trim_start().len();
        let len = lines[k].trim().len().max(1);
        let span = Span {
            line: k as u32 + 1,
            col: col as u32 + 1,
            end_line: k as u32 + 1,
            end_col: (col + len) as u32 + 1,
        };
        let mut d =
            Diagnostic::error(code, file, span, lines[k].trim(), msg.to_owned()).with_item(item);
        d.severity = Severity::Note;
        out.push(d);
    };
    for it in &m.items {
        let (name, is_class, doc) = match &it.kind {
            j::ItemKind::Func(f) => (
                f.name.as_str(),
                false,
                f.body.as_ref().is_some_and(|b| b.doc.is_some()),
            ),
            j::ItemKind::Record(r) => (r.name.as_str(), true, r.doc.is_some()),
            _ => continue,
        };
        let def = it.name_span.line as usize;
        if !doc || def == 0 || def >= lines.len() {
            continue;
        }
        let Some((first, last)) = j::doc::docstring(lines, def) else {
            continue;
        };
        for k in first..=last.min(lines.len() - 1) {
            let t = lines[k].trim();
            let numpy = lines.get(k + 1).is_some_and(|n| {
                let n = n.trim();
                !n.is_empty() && n.chars().all(|c| c == '-')
            });
            if !is_class
                && (t.starts_with(":param ")
                    || t.starts_with(":type ")
                    || t == "Arguments:"
                    || (t == "Parameters" && numpy))
            {
                note("N42", k, name, &yan_diag::message("N42", &[]));
            } else if is_class && (t == "Attributes:" || (t == "Attributes" && numpy)) {
                note("N41", k, name, &yan_diag::message("N41", &[]));
            } else if is_class && (t == "Members:" || (t == "Members" && numpy)) {
                note("N43", k, name, &yan_diag::message("N43", &[]));
            }
        }
    }
    out
}

/// E145: a `def` or `class` documented by a `#:` run above it and by a docstring (R1278).
fn double_docs(file: &str, lines: &[&str], m: &j::Module) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for it in &m.items {
        let (name, doc) = match &it.kind {
            j::ItemKind::Func(f) => (
                f.name.as_str(),
                f.body.as_ref().is_some_and(|b| b.doc.is_some()),
            ),
            j::ItemKind::Record(r) => (r.name.as_str(), r.doc.is_some()),
            _ => continue,
        };
        let def = it.name_span.line as usize;
        if !doc || def == 0 || def > lines.len() {
            continue;
        }
        let above = (0..def - 1)
            .rev()
            .find(|&k| !lines[k].trim_start().starts_with('@'))
            .is_some_and(|k| lines[k].trim_start().starts_with("#:"));
        let Some((first, _)) = j::doc::docstring(lines, def).filter(|_| above) else {
            continue;
        };
        let col = lines[first].len() - lines[first].trim_start().len();
        let span = Span {
            line: first as u32 + 1,
            col: col as u32 + 1,
            end_line: first as u32 + 1,
            end_col: col as u32 + 4,
        };
        out.push(
            Diagnostic::error(
                "E145",
                file,
                span,
                "\"\"\"",
                yan_diag::message("E145", &[("name", name)]),
            )
            .with_item(name),
        );
    }
    out
}

/// W864: a `#:` run followed by a blank line, the end of its block or the end of the file
/// documents no node (R1282). Lines inside triple-quoted strings are not read.
fn stray_docs(file: &str, lines: &[&str]) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut quoted = false;
    let mut run: Option<usize> = None;
    let indent = |l: &str| l.len() - l.trim_start().len();
    for (k, line) in lines.iter().enumerate() {
        let t = line.trim_start();
        let in_string = quoted;
        if t.matches("\"\"\"").count() % 2 == 1 {
            quoted = !quoted;
        }
        if in_string {
            continue;
        }
        if t.starts_with("#:") {
            run.get_or_insert(k);
            continue;
        }
        let Some(start) = run.take() else {
            continue;
        };
        if t.is_empty() || indent(line) < indent(lines[start]) {
            out.push(stray(file, lines, start));
        }
    }
    if let Some(start) = run {
        out.push(stray(file, lines, start));
    }
    out
}

fn stray(file: &str, lines: &[&str], k: usize) -> Diagnostic {
    let col = lines[k].len() - lines[k].trim_start().len();
    let span = Span {
        line: k as u32 + 1,
        col: col as u32 + 1,
        end_line: k as u32 + 1,
        end_col: col as u32 + 3,
    };
    let mut d = Diagnostic::error("W864", file, span, "#:", yan_diag::message("W864", &[]));
    d.severity = Severity::Warning;
    d
}

struct ArgsEntry<'a> {
    name: &'a str,
    ty: Option<&'a str>,
    line: usize,
    col: usize,
}

/// The `Args:` entries of a docstring that starts on source line `first`, placed at their names.
fn args_entries<'a>(lines: &[&str], first: usize, d: &'a j::doc::Doc) -> Vec<ArgsEntry<'a>> {
    let Some(args) = d.section("Args") else {
        return Vec::new();
    };
    args.entries
        .iter()
        .filter_map(|e| {
            let line = first + e.line;
            let col = lines.get(line)?.find(e.name.as_str())?;
            Some(ArgsEntry {
                name: &e.name,
                ty: e.ty.as_deref(),
                line,
                col,
            })
        })
        .collect()
}

/// E280, E281, W860 and W861 for the parameter docs of a function (R846 to R849).
fn param_docs(
    file: &str,
    lines: &[&str],
    is_pub: bool,
    sub_items: bool,
    f: &j::FuncDef,
    doc: Option<(usize, usize)>,
    entries: &[ArgsEntry],
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let mut report = |code: &str, line: usize, col: usize, len: usize, msg: String| {
        let span = Span {
            line: line as u32 + 1,
            col: col as u32 + 1,
            end_line: line as u32 + 1,
            end_col: (col + len) as u32 + 1,
        };
        let mut d = Diagnostic::error(code, file, span, &lines[line][col..col + len], msg)
            .with_item(&f.name);
        if code.starts_with('W') {
            d.severity = Severity::Warning;
        }
        out.push(d);
    };
    let params: Vec<(&str, &j::Type)> = f
        .params
        .iter()
        .filter_map(|p| match p {
            j::Param::Value { name, ty, .. } | j::Param::Pack { name, ty } => {
                Some((name.as_str(), ty))
            }
            j::Param::Slash => None,
        })
        .collect();
    let sig_end = doc.map_or(lines.len(), |(first, _)| first);
    let above: HashSet<&str> = (f.name_span.line as usize..sig_end)
        .filter(|&k| k > 0 && lines[k - 1].trim_start().starts_with("#:"))
        .filter_map(|k| lines[k].trim_start().split_once(':').map(|(n, _)| n.trim()))
        .collect();
    for e in entries {
        let Some((_, ty)) = params.iter().find(|(n, _)| *n == e.name) else {
            report(
                "W860",
                e.line,
                e.col,
                e.name.len(),
                yan_diag::message("W860", &[("name", e.name)]),
            );
            continue;
        };
        if above.contains(e.name) {
            report(
                "E280",
                e.line,
                e.col,
                e.name.len(),
                yan_diag::message("E280", &[("name", e.name)]),
            );
        }
        if let Some(written) = e.ty {
            let sig = yan_yag::print_type(ty);
            let squash = |s: &str| s.split_whitespace().collect::<String>();
            if squash(written) != squash(&sig) {
                report(
                    "E281",
                    e.line,
                    e.col,
                    e.name.len(),
                    yan_diag::message(
                        "E281",
                        &[("name", e.name), ("written", written), ("signature", &sig)],
                    ),
                );
            }
        }
    }
    if is_pub && sub_items {
        let documented: HashSet<&str> = entries.iter().map(|e| e.name).collect();
        for (name, _) in params.iter().filter(|(n, _)| *n != "self") {
            if documented.contains(name) || above.contains(name) {
                continue;
            }
            let line = f.name_span.line as usize - 1;
            let at = (line..sig_end.min(lines.len()))
                .find_map(|k| {
                    let t = lines[k].trim_start();
                    let ind = lines[k].len() - t.len();
                    let from = if k == line {
                        f.name_span.col as usize
                    } else {
                        ind
                    };
                    lines[k][from.min(lines[k].len())..]
                        .find(name)
                        .map(|c| (k, from + c))
                })
                .unwrap_or((line, f.name_span.col as usize - 1));
            if lines[at.0].len() >= at.1 + name.len() {
                report(
                    "W861",
                    at.0,
                    at.1,
                    name.len(),
                    yan_diag::message("W861", &[("name", name)]),
                );
            }
        }
    }
    out
}

/// `[Name]` links in a doc line, by byte column of the name.
fn links(line: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let b = line.as_bytes();
    for (i, _) in line.match_indices('[') {
        let word_before = i > 0 && (b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
        let Some(len) = line[i + 1..].find(']') else {
            continue;
        };
        let name = &line[i + 1..i + 1 + len];
        let ident = name.split('.').all(|p| {
            p.chars()
                .next()
                .is_some_and(|c| c.is_alphabetic() || c == '_')
                && p.chars().all(|c| c.is_alphanumeric() || c == '_')
        });
        if !word_before && ident && line.as_bytes().get(i + 2 + len) != Some(&b'(') {
            out.push((i + 1, name));
        }
    }
    out
}

fn item_names(m: &j::Module) -> HashSet<String> {
    let mut out = HashSet::new();
    for it in &m.items {
        match &it.kind {
            j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f) => {
                out.insert(f.name.clone());
            }
            j::ItemKind::Record(r) => {
                out.insert(r.name.clone());
            }
            j::ItemKind::Type(t) => {
                out.insert(t.name.clone());
                if let j::TypeRhs::Sum(vs) = &t.rhs {
                    out.extend(vs.iter().map(|v| v.name.clone()));
                }
            }
            j::ItemKind::Trait(t) => {
                out.insert(t.name.clone());
                out.extend(t.sigs.iter().map(|(_, f)| format!("{}.{}", t.name, f.name)));
            }
            j::ItemKind::Const { name, .. } => {
                out.insert(name.clone());
            }
            j::ItemKind::Impl(_) | j::ItemKind::Extern(_) | j::ItemKind::Verbatim(_) => {}
        }
    }
    out
}

/// The capabilities a function's `uses` clause names, by alias where it gives one.
pub fn uses(f: &j::FuncDef) -> Vec<String> {
    match &f.uses {
        Some(j::Uses::Caps(cs)) => cs
            .iter()
            .map(|c| c.alias.clone().unwrap_or_else(|| c.path.join(".")))
            .collect(),
        _ => Vec::new(),
    }
}

/// The types a function's `fail` clause names, as Yan Agent text.
pub fn fails(f: &j::FuncDef) -> Vec<String> {
    f.ret
        .iter()
        .flat_map(|r| r.fail.iter().map(yan_yag::print_type))
        .collect()
}

/// Whether a `text` fence's body parses as statements of the file's surface.
fn is_code(body: &str, surface: Surface) -> bool {
    if body.trim().is_empty() {
        return false;
    }
    let indented: String = body.lines().map(|l| format!("    {l}\n")).collect();
    match surface {
        Surface::Yag => {
            let src = format!("def doc_probe():\n{indented}");
            let (m, d) = yan_yag::parse("doc", &src, true);
            m.is_some() && d.iter().all(|d| d.severity != Severity::Error)
        }
        _ => false,
    }
}
