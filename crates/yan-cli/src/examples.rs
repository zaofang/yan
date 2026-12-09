//! `ex` lines and doc fences as tests (R309, R315, R316) and `ex` lines as spec-gate checks
//! (21.1). Each `ex E` of `def f` becomes a function appended to the module text,
//! `def ex_of_f_k(): assert E`, so the checker types it and the interpreter runs it without either
//! learning about `ex`. With `pre`, the spec gate also gets `def pre_of_f_k(): p = arg ... assert
//! pre`, which holds when the example's arguments satisfy the precondition. A code fence becomes a
//! function the same way. Diagnostics in the appended text are moved to the written line.

use std::collections::BTreeMap;

use yan_diag::{Diagnostic, Severity, Span};
use yan_yag::ast::{ArgKind, Contract, ExprKind, FuncDef, ItemKind, Param};

pub enum Kind {
    /// The example holds.
    Holds,
    /// The example's arguments satisfy `pre`.
    Pre,
    /// A code fence of a doc or a guide page runs (R315, R316).
    Fence,
}

/// Appended lines copied from written ones: line `at + i` of the augmented text is written line
/// `line + i`, for `i` below `len`, and its column plus `shift` is the written one. A fence
/// translated from the other surface maps every line to its marker instead.
#[derive(Clone, Copy)]
struct Segment {
    at: u32,
    len: u32,
    line: u32,
    shift: i64,
    translated: bool,
}

/// One appended function.
pub struct Example {
    pub kind: Kind,
    /// The function it belongs to, the documented item of a fence, or a guide page's name.
    pub func: String,
    /// 1 for the first `ex` line or fence of `func`.
    pub k: usize,
    /// The appended function's name.
    pub name: String,
    /// Where the `ex` expression or the fence starts in the written text.
    pub span: Span,
    /// The `ex` expression, printed; empty for a fence.
    pub text: String,
    /// The written rest of the `ex` line from its expression on; empty for a fence.
    written: String,
    /// The panic an `ex ... panics` line expects (RFC 0128 D1).
    pub panics: Option<Expect>,
    first: u32,
    last: u32,
    /// The written lines a fence's appended text was copied from.
    copied: Vec<Segment>,
    /// A guide page's fence, whose `func` is the page's stem.
    page: bool,
}

/// What a guide page's test ids start with: its file, which no module path can spell, so a module
/// named `docs` cannot share them.
pub fn guide_key(stem: &str) -> String {
    format!("docs/{stem}.md")
}

/// What an `ex E panics kind "text"` line expects: a panic of `kind` whose message contains
/// `message` (RFC 0128 D1).
#[derive(Clone, Debug, PartialEq)]
pub struct Expect {
    pub kind: String,
    pub message: Option<String>,
}

impl Expect {
    fn of(p: &yan_hir::ExPanics) -> Expect {
        Expect {
            kind: p.kind.clone(),
            message: p.message.clone(),
        }
    }

    /// Whether a panic of `kind` with `message` is the one expected.
    pub fn met_by(&self, kind: &str, message: &str) -> bool {
        kind == self.kind
            && self
                .message
                .as_ref()
                .is_none_or(|m| message.contains(m.as_str()))
    }
}

impl std::fmt::Display for Expect {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "panic({})", self.kind)?;
        match &self.message {
            Some(m) => write!(f, " with a message containing {m:?}"),
            None => Ok(()),
        }
    }
}

impl Example {
    /// The test id `yan test` reports: `module.f#ex1`, `module.f#fence1` for a doc fence, or
    /// `docs/page.md#fence1` for a guide page's.
    pub fn id(&self, module: &str) -> String {
        let what = match self.kind {
            Kind::Fence => "fence",
            _ => "ex",
        };
        let owner = if self.page {
            guide_key(&self.func)
        } else if self.func.is_empty() {
            module.to_owned()
        } else {
            format!("{module}.{}", self.func)
        };
        format!("{owner}#{what}{}", self.k)
    }

    pub fn is_fence(&self) -> bool {
        matches!(self.kind, Kind::Fence)
    }

    /// The written line of line `line` of the augmented text, when a fence copied it.
    pub fn source_line(&self, line: u32) -> Option<u32> {
        self.segment(line).map(|s| {
            if s.translated {
                self.span.line
            } else {
                s.line + line - s.at
            }
        })
    }

    fn segment(&self, line: u32) -> Option<&Segment> {
        self.copied
            .iter()
            .find(|s| (s.at..s.at + s.len).contains(&line))
    }

    /// Whether diagnostic `d` is about this example's appended text in `file`, the name the
    /// augmented file's diagnostics carry.
    fn covers(&self, file: &str, d: &Diagnostic) -> bool {
        d.file == file && (self.appended(d.span.line) || d.item == self.name)
    }

    /// Whether line `line` of the augmented text is one this example appended.
    fn appended(&self, line: u32) -> bool {
        (self.first..=self.last).contains(&line) || self.segment(line).is_some()
    }

    /// Where span `s` of this example's appended text is in the written text, when a fence copied
    /// it there untranslated.
    fn place(&self, s: Span) -> Option<Span> {
        let seg = self.segment(s.line).filter(|g| !g.translated)?;
        let col = |c: u32| (i64::from(c) + seg.shift).max(1) as u32;
        let line = seg.line + s.line - seg.at;
        Some(Span {
            line,
            col: col(s.col),
            end_line: self.source_line(s.end_line).unwrap_or(line),
            end_col: col(s.end_col),
        })
    }
}

/// Span `s` of the augmented text in the written text: unchanged above the appended functions,
/// placed by the example that appended its line, or `None` when no written text holds it.
fn place(found: &[Example], s: Span) -> Option<Span> {
    match found.iter().find(|x| x.appended(s.line)) {
        Some(x) => x.place(s),
        None => Some(s),
    }
}

/// The longest end of `quote` that the written `ex` expression holds, or nothing: an `ex` line
/// is appended printed after `assert`, so a quote may hold generated words or spelling.
fn written_quote(quote: &str, written: &str) -> String {
    quote
        .char_indices()
        .map(|(i, _)| quote[i..].trim())
        .find(|q| !q.is_empty() && written.contains(q))
        .unwrap_or_default()
        .to_owned()
}

/// The written text of an `ex` line from its expression on: the expression's span may cover only
/// its head, and a quote never holds the `ex` keyword before it.
fn written(src: &str, span: Span) -> String {
    let line = src
        .lines()
        .nth((span.line as usize).wrapping_sub(1))
        .unwrap_or("");
    line.get((span.col as usize).saturating_sub(1)..)
        .unwrap_or("")
        .to_owned()
}

/// `name`, or `name_2`, `name_3` and on, the first that no text of `out` holds, so an appended function never shares
/// a name with a written or appended one.
fn fresh(out: &str, name: String) -> String {
    (1..)
        .map(|n| {
            if n == 1 {
                name.clone()
            } else {
                format!("{name}_{n}")
            }
        })
        .find(|n| !out.contains(n.as_str()))
        .unwrap_or(name)
}

/// `src` with every `ex` line appended as a function, and the appended functions. `pre` adds
/// the precondition checks. A module that does not parse comes back unchanged.
pub fn augment(file: &str, src: &str, pre: bool) -> (String, Vec<Example>) {
    if file.ends_with(".yn") {
        return augment_yn(file, src);
    }
    let (Some(m), _) = yan_yag::parse(file, src, false) else {
        return (src.to_owned(), Vec::new());
    };
    let text = |e: &yan_yag::ast::Expr| yan_yag::print_expr(e, 0);
    let mut out = src.trim_end().to_owned();
    out.push('\n');
    let mut next = out.lines().count() as u32 + 1;
    let mut found = Vec::new();
    let mut push = |out: &mut String,
                    kind,
                    f: &str,
                    k,
                    e: &yan_yag::ast::Expr,
                    body: String,
                    panics: Option<Expect>| {
        let name = fresh(
            out,
            match kind {
                Kind::Holds => format!("ex_of_{f}_{k}"),
                Kind::Pre | Kind::Fence => format!("pre_of_{f}_{k}"),
            },
        );
        let item = format!("\ndef {name}():\n{body}");
        let first = next + 1;
        next += item.lines().count() as u32;
        out.push_str(&item);
        found.push(Example {
            kind,
            func: f.to_owned(),
            k,
            name,
            span: e.span,
            text: yan_yag::print_expr(e, 0),
            written: written(src, e.span),
            panics,
            first,
            last: next - 1,
            copied: Vec::new(),
            page: false,
        });
    };
    for it in &m.items {
        let ItemKind::Func(f) = &it.kind else {
            continue;
        };
        let Some(body) = &f.body else { continue };
        let pres: Vec<String> = body
            .contracts
            .iter()
            .filter_map(|c| match c {
                Contract::Pre(e) => Some(format!("({})", text(e))),
                _ => None,
            })
            .collect();
        let exs = body.contracts.iter().filter_map(|c| match c {
            Contract::Ex { expr, with, panics } => Some((expr, with, panics)),
            _ => None,
        });
        for (k, (e, with, panics)) in exs.enumerate() {
            let k = k + 1;
            let mut indent = "    ".to_owned();
            let mut held = String::new();
            for (n, h) in with {
                held.push_str(&format!("{indent}with {n} = {}:\n", text(h)));
                indent.push_str("    ");
            }
            // An example that expects a panic evaluates its expression and drops the value; the
            // verdict comes from how the run ended (RFC 0128 D1, D3).
            if panics.is_some() {
                held.push_str(&format!("{indent}_ = {}\n", text(e)));
            } else {
                held.push_str(&format!("{indent}assert {}\n", text(e)));
            }
            let expect = panics.as_ref().map(Expect::of);
            push(&mut out, Kind::Holds, &f.name, k, e, held, expect);
            // Its arguments break `pre` on purpose when it expects a `contract` panic, so E619
            // does not check them.
            if pre
                && panics.is_none()
                && !pres.is_empty()
                && let Some(binds) = bindings(f, e, &text)
            {
                let mut body: String = binds
                    .iter()
                    .map(|(n, v)| format!("    {n} = {v}\n"))
                    .collect();
                body.push_str(&format!("    assert {}\n", pres.join(" and ")));
                push(&mut out, Kind::Pre, &f.name, k, e, body, None);
            }
        }
    }
    (out, found)
}

/// `augment` for a Yan module: each `ex E` of a function `f` becomes `ex_of_f_k() =` with
/// `assert E`, or, for `ex E panics kind`, `let _ = E` (RFC 0128 D1, R374). A module that
/// does not parse comes back unchanged.
fn augment_yn(file: &str, src: &str) -> (String, Vec<Example>) {
    use yan_yn::ast::{Body, ContractKind, ItemKind as K};
    let (m, d) = yan_yn::parse(file, src);
    if d.iter().any(|d| d.severity == Severity::Error) {
        return (src.to_owned(), Vec::new());
    }
    let mut out = src.trim_end().to_owned();
    out.push('\n');
    let mut next = out.lines().count() as u32 + 1;
    let mut found = Vec::new();
    for it in &m.items {
        let K::Fn(f) = &it.kind else { continue };
        let (Body::Block { contracts, .. } | Body::Clauses { contracts, .. }) = &f.body else {
            continue;
        };
        let exs = contracts.iter().filter(|c| c.kind == ContractKind::Ex);
        for (k, c) in exs.enumerate() {
            let k = k + 1;
            let name = fresh(&out, format!("ex_of_{}_{k}", f.sig.name));
            let e = yan_yn::print_expr(&c.expr);
            let body = match &c.panics {
                Some(_) => format!("  let _ = {e}\n"),
                None => format!("  assert {e}\n"),
            };
            let item = format!("\n{name}() =\n{body}");
            let first = next + 1;
            next += item.lines().count() as u32;
            out.push_str(&item);
            found.push(Example {
                kind: Kind::Holds,
                func: f.sig.name.clone(),
                k,
                name,
                span: c.expr.span,
                text: e,
                written: written(src, c.expr.span),
                panics: c.panics.as_ref().map(Expect::of),
                first,
                last: next - 1,
                copied: Vec::new(),
                page: false,
            });
        }
    }
    (out, found)
}

/// The parameter bindings of the call to `f` that `ex` makes, as `f(args)` or `f(args) == r`;
/// none when the example is another shape, passes `&x`, or leaves out a parameter that has no
/// default.
fn bindings(
    f: &FuncDef,
    ex: &yan_yag::ast::Expr,
    text: &dyn Fn(&yan_yag::ast::Expr) -> String,
) -> Option<Vec<(String, String)>> {
    let call = match &ex.kind {
        ExprKind::Compare("==", l, _) => l,
        _ => ex,
    };
    let ExprKind::Call(callee, args) = &call.kind else {
        return None;
    };
    if !matches!(&callee.kind, ExprKind::Name(n) if *n == f.name) {
        return None;
    }
    let params: Vec<(&str, Option<&yan_yag::ast::Expr>)> = f
        .params
        .iter()
        .filter_map(|p| match p {
            Param::Value { name, default, .. } => Some((name.as_str(), default.as_ref())),
            _ => None,
        })
        .collect();
    let mut given: Vec<Option<String>> = vec![None; params.len()];
    let mut pos = 0;
    for a in args {
        let ArgKind::Expr(e) = &a.kind else {
            return None;
        };
        let k = match &a.name {
            Some(n) => params.iter().position(|(p, _)| p == n)?,
            None => {
                pos += 1;
                pos - 1
            }
        };
        *given.get_mut(k)? = Some(text(e));
    }
    // An empty literal has no type of its own as a local; the parameter's type gives it one.
    let types = f.params.iter().filter_map(|p| match p {
        Param::Value { ty, .. } => Some(yan_yag::print_type(ty)),
        _ => None,
    });
    params
        .iter()
        .zip(given)
        .zip(types)
        .map(|(((n, d), g), t)| {
            let v = g.or_else(|| d.map(text))?;
            let empty = matches!(v.as_str(), "[]" | "{}") && f.tparams.is_empty();
            let n = if empty {
                format!("{n}: {t}")
            } else {
                (*n).to_owned()
            };
            Some((n, v))
        })
        .collect()
}

/// The capabilities a fence may use: those of the 7.3 test handler set (R377) within the package's
/// `ceiling`. Yan infers a fence's own.
fn fence_uses(ceiling: Option<&[String]>) -> String {
    let set = ["io", "fs", "time", "rand", "log", "env", "proc"];
    let kept: Vec<&str> = set
        .into_iter()
        .filter(|c| ceiling.is_none_or(|cs| cs.iter().any(|x| x == c)))
        .collect();
    kept.join(", ")
}

/// Whether a fence tagged `tag` runs in a file of the given surface: `Some(true)` when it does,
/// `Some(false)` for code of another surface, which cannot run there yet, and `None` for prose
/// (`text`, or another language's tag). An untagged fence takes the file's surface (R310).
fn runs_here(tag: &str, yag: bool) -> Option<bool> {
    match tag.trim_end_matches('!') {
        "" => Some(true),
        "yag" => Some(yag),
        "yn" => Some(!yag),
        "yir" | "ymt" => Some(false),
        _ => None,
    }
}

/// The fences `yan test` numbers (R315): closed ones in a code surface, counted from 1, each with
/// whether it runs in a file of this surface.
fn numbered<'f, 'a>(
    fs: &'f [yan_hir::doc::Fence<'a>],
    yag: bool,
) -> impl Iterator<Item = (usize, &'f yan_hir::doc::Fence<'a>, bool)> {
    fs.iter()
        .filter(|fe| fe.close.is_some())
        .filter_map(move |fe| Some((fe, runs_here(fe.tag, yag)?)))
        .zip(1..)
        .map(|((fe, here), k)| (k, fe, here))
}

/// The fences of `lines` that `yan test` numbers, each with its number and its body without the
/// fence's indentation.
pub fn fence_bodies(lines: &[&str]) -> Vec<(usize, String)> {
    let fs = yan_hir::doc::fences(lines.iter().copied());
    numbered(&fs, true)
        .map(|(k, fe, _)| {
            let body: Vec<&str> = dedent(fe, fe.open).into_iter().map(|(_, l)| l).collect();
            (k, body.join("\n"))
        })
        .collect()
}

/// `fence_bodies` of the doc of each item of `src` that has fences, by item name.
pub fn doc_fences(file: &str, src: &str) -> Vec<(String, Vec<(usize, String)>)> {
    docs(file, src, !file.ends_with(".yn"))
        .into_iter()
        .map(|(item, doc)| {
            let lines: Vec<&str> = doc.iter().map(|(_, l)| l.as_str()).collect();
            (item, fence_bodies(&lines))
        })
        .filter(|(_, fs)| !fs.is_empty())
        .collect()
}

/// Lines of a fence, without the fence's indentation, each with its written line counted from 0.
fn dedent<'a>(fe: &yan_hir::doc::Fence<'a>, open: usize) -> Vec<(usize, &'a str)> {
    fe.body
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let lead = l.len() - l.trim_start().len();
            let l = if lead >= fe.indent {
                &l[fe.indent..]
            } else {
                l.trim_start()
            };
            (open + 1 + i, l)
        })
        .collect()
}

/// Appends `lines` to `out` under `pad`, starting on augmented line `*next`, and the segment that
/// maps them back to the written text, whose fence marker is at column `tick`.
fn copy(
    out: &mut String,
    next: &mut u32,
    lines: &[(usize, &str)],
    pad: &str,
    tick: usize,
    translated: bool,
) -> Segment {
    let at = *next;
    for (_, l) in lines {
        if l.trim().is_empty() {
            out.push('\n');
        } else {
            out.push_str(&format!("{pad}{l}\n"));
        }
    }
    *next += lines.len() as u32;
    Segment {
        at,
        len: lines.len() as u32,
        line: lines.first().map_or(0, |(k, _)| *k as u32 + 1),
        shift: tick as i64 - pad.len() as i64,
        translated,
    }
}

/// The head of a fence function `name` with capabilities `uses` (inferred in Yan when `None`),
/// and the indentation of its body, which binds `fs` to `fixtures` when given and `fs` is used.
fn fence_head(
    name: &str,
    yag: bool,
    uses: Option<&str>,
    fixtures: Option<&BTreeMap<String, String>>,
) -> (String, String) {
    let step = if yag { "    " } else { "  " };
    let mut head = match (yag, uses) {
        (true, Some("") | None) => format!("\ndef {name}():\n"),
        (true, Some(u)) => format!("\ndef {name}() uses {u}:\n"),
        (false, Some("")) => format!("\n{name}() uses none =\n"),
        (false, Some(u)) => format!("\n{name}() uses {u} =\n"),
        (false, None) => format!("\n{name}() =\n"),
    };
    let mut pad = step.to_owned();
    let bind = uses.is_none_or(|u| u.split(',').any(|c| c.trim() == "fs"));
    if let Some(files) = fixtures.filter(|_| bind) {
        let q = |s: &str| {
            if yag {
                yan_yag::str_lit(s)
            } else {
                yan_yn::str_lit(s)
            }
        };
        let entries: Vec<String> = files
            .iter()
            .map(|(p, t)| format!("{}: {}", q(p), q(t)))
            .collect();
        let colon = if yag { ":" } else { "" };
        head.push_str(&format!(
            "{pad}with fs = fake_fs({{{}}}){colon}\n",
            entries.join(", ")
        ));
        pad.push_str(step);
    }
    (head, pad)
}

fn empty_body(pad: &str, yag: bool) -> String {
    format!("{pad}{}\n", if yag { "pass" } else { "()" })
}

/// `text` with every code fence of a doc in `src` appended as a function that runs it (R315),
/// using the R377 capabilities within `ceiling`, with `fs` bound to `fixtures` when given; the
/// appended functions; and the ids of fences in
/// another surface, which cannot run in this file yet.
pub fn fences(
    file: &str,
    src: &str,
    text: String,
    module: &str,
    fixtures: Option<&BTreeMap<String, String>>,
    ceiling: Option<&[String]>,
) -> (String, Vec<Example>, Vec<(String, String)>) {
    let yag = !file.ends_with(".yn");
    let uses = yag.then(|| fence_uses(ceiling));
    let lines: Vec<&str> = src.lines().collect();
    let mut out = text.trim_end().to_owned();
    out.push('\n');
    let mut next = out.lines().count() as u32 + 1;
    let (mut found, mut other) = (Vec::new(), Vec::new());
    for (item, doc) in docs(file, src, yag) {
        let fs = yan_hir::doc::fences(doc.iter().map(|(_, l)| l.as_str()));
        for (k, fe, here) in numbered(&fs, yag) {
            let at = doc[fe.open].0;
            let tick = lines[at].find("```").unwrap_or(0);
            let mut x = Example {
                kind: Kind::Fence,
                func: item.clone(),
                k,
                name: if item.is_empty() {
                    format!("module_fence_{k}")
                } else {
                    format!("fence_of_{}_{k}", item.to_lowercase().replace('.', "_"))
                },
                span: marker(at, tick),
                text: String::new(),
                written: String::new(),
                panics: None,
                first: next + 1,
                last: 0,
                copied: Vec::new(),
                page: false,
            };
            let written: Vec<(usize, &str)> = dedent(fe, fe.open)
                .into_iter()
                .map(|(i, l)| (doc[i].0, l))
                .collect();
            let translated = !here;
            let owned = if here {
                String::new()
            } else {
                let text: Vec<&str> = written.iter().map(|(_, l)| *l).collect();
                match translate(&text.join("\n"), fe.tag, false) {
                    Ok(t) => t,
                    Err(why) => {
                        other.push((x.id(module), why));
                        continue;
                    }
                }
            };
            let body: Vec<(usize, &str)> = if here {
                written
            } else {
                owned.lines().map(|l| (at, l)).collect()
            };
            let (head, pad) = fence_head(&x.name, yag, uses.as_deref(), fixtures);
            out.push_str(&head);
            next += head.lines().count() as u32;
            x.copied
                .push(copy(&mut out, &mut next, &body, &pad, tick, translated));
            if body.iter().all(|(_, l)| l.trim().is_empty()) {
                out.push_str(&empty_body(&pad, yag));
                next += 1;
            }
            x.last = next - 1;
            found.push(x);
        }
    }
    (out, found, other)
}

/// Guide page `stem` (R316) as a module: its fences in order, each a function that runs every
/// fence up to it, so the fences share a scope. A block of a fence that parses as items (a
/// `def`, a `class`, an import) is declared once at the top instead. The capabilities are the
/// page's front-matter `uses`, else the R377 set within the package's `ceiling`; and `fs` holds `fixtures` when given. Also the
/// ids of fences in another surface than the package's, which cannot run here yet.
pub fn guide(
    stem: &str,
    page: &str,
    yag: bool,
    fixtures: Option<&BTreeMap<String, String>>,
    ceiling: Option<&[String]>,
) -> (String, Vec<Example>, Vec<(String, String)>) {
    let lines: Vec<&str> = page.lines().collect();
    let declared = crate::doc_site::front_matter(page).and_then(|(fm, _)| {
        fm.lines().find_map(|l| {
            let v = l.trim().strip_prefix("uses:")?;
            let v = v.trim().trim_start_matches('[').trim_end_matches(']');
            let caps: Vec<&str> = v
                .split(',')
                .map(str::trim)
                .filter(|c| !c.is_empty())
                .collect();
            Some(caps.join(", "))
        })
    });
    let uses = declared.or_else(|| yag.then(|| fence_uses(ceiling)));
    let (mut found, mut other) = (Vec::new(), Vec::new());
    let fences = yan_hir::doc::fences(lines.iter().copied());
    // Each block of a fence in the other surface, translated to this one first, so the loop below
    // can borrow it.
    let mut translations: BTreeMap<usize, Result<Vec<(String, bool)>, String>> = BTreeMap::new();
    for (k, fe, here) in numbered(&fences, yag) {
        if !here {
            let t = blocks(dedent(fe, fe.open))
                .into_iter()
                .map(|block| {
                    let text: Vec<&str> = block.iter().map(|(_, l)| *l).collect();
                    let text = text.join("\n");
                    let items = is_items(&text, !yag);
                    Ok((translate(&text, fe.tag, items)?, items))
                })
                .collect();
            translations.insert(k, t);
        }
    }
    let mut items: Vec<(usize, Block, usize, bool)> = Vec::new();
    let mut steps: Vec<(Block, usize, bool)> = Vec::new();
    let mut ks: Vec<(usize, usize, usize)> = Vec::new();
    for (k, fe, here) in numbered(&fences, yag) {
        let tick = lines[fe.open].find("```").unwrap_or(0);
        if !here {
            match &translations[&k] {
                Ok(ts) => {
                    for (text, item) in ts {
                        let block: Block = text.lines().map(|l| (fe.open, l)).collect();
                        if *item {
                            items.push((k, block, tick, true));
                        } else {
                            steps.push((block, tick, true));
                        }
                    }
                }
                Err(why) => {
                    other.push((format!("{}#fence{k}", guide_key(stem)), why.clone()));
                    continue;
                }
            }
            ks.push((k, steps.len(), fe.open));
            continue;
        }
        for block in blocks(dedent(fe, fe.open)) {
            let text: String = block.iter().map(|(_, l)| format!("{l}\n")).collect();
            if is_items(&text, yag) {
                items.push((k, block, tick, false));
            } else {
                steps.push((block, tick, false));
            }
        }
        ks.push((k, steps.len(), fe.open));
    }
    let mut out = String::new();
    let mut next = 1;
    let mut copied: BTreeMap<usize, Vec<Segment>> = BTreeMap::new();
    for (k, block, tick, translated) in &items {
        let seg = copy(&mut out, &mut next, block, "", *tick, *translated);
        copied.entry(*k).or_default().push(seg);
        out.push('\n');
        next += 1;
    }
    for &(k, upto, open) in &ks {
        let name = format!("fence_{k}");
        let (head, pad) = fence_head(&name, yag, uses.as_deref(), fixtures);
        let first = next + 1;
        out.push_str(&head);
        next += head.lines().count() as u32;
        let mut segs = copied.remove(&k).unwrap_or_default();
        for (block, tick, translated) in &steps[..upto] {
            segs.push(copy(&mut out, &mut next, block, &pad, *tick, *translated));
        }
        out.push_str(&empty_body(&pad, yag));
        next += 1;
        found.push(Example {
            kind: Kind::Fence,
            func: stem.to_owned(),
            k,
            name,
            span: marker(open, lines[open].find("```").unwrap_or(0)),
            text: String::new(),
            written: String::new(),
            panics: None,
            first,
            last: next - 1,
            copied: segs,
            page: true,
        });
    }
    (out, found, other)
}

/// Lines of a fence, each with its written line counted from 0.
type Block<'a> = Vec<(usize, &'a str)>;

/// Whether `text` reads as items (a `def`, a `class`, an import) in Yan Agent, or in Yan.
fn is_items(text: &str, yag: bool) -> bool {
    if yag {
        matches!(yan_yag::parse("guide", text, false), (Some(m), d)
            if !m.items.is_empty() && d.iter().all(|d| d.severity != Severity::Error))
    } else {
        let (m, d) = yan_yn::parse("guide", text);
        !m.items.is_empty() && d.iter().all(|d| d.severity != Severity::Error)
    }
}

/// The text of a fence tagged `tag`, in the other surface than the file's, in the file's: read
/// to the HIR and printed back, as `yan view` projects a module (16.4, 16.5). `items` reads it
/// as items, else as the statements of a function body. `Err` says why it cannot run here.
fn translate(text: &str, tag: &str, items: bool) -> Result<String, String> {
    const BODY: &str = "fence_body";
    let from_yag = match tag.trim_end_matches('!') {
        "yag" => true,
        "yn" => false,
        t => {
            return Err(format!(
                "not supported yet: a `{t}` fence runs only in a `{t}` file"
            ));
        }
    };
    let indent = |pad: &str| -> String {
        text.lines()
            .map(|l| {
                if l.trim().is_empty() {
                    String::new()
                } else {
                    format!("{pad}{l}")
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    let src = match (from_yag, items) {
        (_, true) => format!("{text}\n"),
        (true, false) => format!("def {BODY}():\n{}\n", indent("    ")),
        (false, false) => format!("{BODY}() =\n{}\n", indent("  ")),
    };
    let unreadable = |d: &[Diagnostic]| {
        d.iter()
            .find(|d| d.severity == Severity::Error)
            .map(|d| format!("the fence does not read: {}", d.message))
    };
    let printed = if from_yag {
        let (m, d) = yan_yag::parse("fence.yag", &src, false);
        if let Some(why) = unreadable(&d) {
            return Err(why);
        }
        let m = m.ok_or("the fence does not read")?;
        yan_ide::yn_text(&m).map_err(|w| format!("the fence holds {w}, which Yan cannot spell"))?
    } else {
        let (m, d) = yan_yn::parse("fence.yn", &src);
        if let Some(why) = unreadable(&d) {
            return Err(why);
        }
        let (h, d) = yan_yn::lower("fence.yn", &src, &m)
            .map_err(|u| format!("the fence holds {}, which Yan Agent cannot spell", u.what))?;
        if let Some(why) = unreadable(&d) {
            return Err(why);
        }
        let h = yan_yag::resugar(h)
            .map_err(|w| format!("the fence holds {w}, which Yan Agent cannot spell"))?;
        yan_yag::print(&h)
    };
    if items {
        return Ok(printed);
    }
    let body = body_of(&printed, BODY).ok_or("the fence did not translate to a function body")?;
    // A Yan block's last expression is its value; a Yan Agent statement cannot discard one (E312).
    if body
        .lines()
        .last()
        .is_some_and(|l| l.starts_with("return "))
    {
        return Err(
            "the fence ends in a value, which Yan Agent cannot discard; end it with a statement"
                .into(),
        );
    }
    Ok(body)
}

/// The body of function `name` in printed text, without its indentation.
fn body_of(printed: &str, name: &str) -> Option<String> {
    let lines: Vec<&str> = printed.lines().collect();
    let head = lines.iter().position(|l| {
        l.starts_with(&format!("def {name}(")) || l.starts_with(&format!("{name}("))
    })?;
    let inline = lines[head]
        .split_once(") =")
        .map(|(_, e)| e.trim())
        .filter(|e| !e.is_empty());
    if let Some(e) = inline {
        return Some(e.to_owned());
    }
    let body: Vec<&str> = lines[head + 1..]
        .iter()
        .take_while(|l| l.trim().is_empty() || l.starts_with([' ', '\t']))
        .copied()
        .collect();
    let lead = body
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    let body: Vec<&str> = body.iter().map(|l| l.get(lead..).unwrap_or("")).collect();
    Some(body.join("\n").trim_end().to_owned())
}

/// The blocks of a fence: a line at the left margin and the indented or blank lines after it.
fn blocks(lines: Block<'_>) -> Vec<Block<'_>> {
    let mut out: Vec<Block> = Vec::new();
    for (k, l) in lines {
        let starts = !l.trim().is_empty() && !l.starts_with([' ', '\t']);
        match out.last_mut() {
            Some(b) if !starts => b.push((k, l)),
            _ => out.push(vec![(k, l)]),
        }
    }
    out
}

/// The span of a fence's opening marker on written line `at`, counted from 0.
fn marker(at: usize, tick: usize) -> Span {
    Span {
        line: at as u32 + 1,
        col: tick as u32 + 1,
        end_line: at as u32 + 1,
        end_col: tick as u32 + 4,
    }
}

/// Each doc of `src` with its owner and lines: the line of the file, counted from 0, and the text
/// without the doc marker. The owner is `""` for the module's doc, an item's name, `Trait.method`
/// for a trait method and `Type.method` for an impl's, with the trait after the type when two
/// impls of one type document the same method (R315).
fn docs(file: &str, src: &str, yag: bool) -> Vec<(String, Vec<(usize, String)>)> {
    let mut out = Owners::default();
    if yag {
        yag_docs(file, src, &mut out);
    } else {
        yn_docs(file, src, &mut out);
    }
    out.0
}

#[derive(Default)]
struct Owners(Vec<(String, Vec<(usize, String)>)>);

impl Owners {
    fn push(&mut self, owner: String, alt: Option<String>, doc: Vec<(usize, String)>) {
        if doc.is_empty() {
            return;
        }
        let taken = |o: &str| self.0.iter().any(|(x, _)| x == o);
        let owner = match alt {
            Some(a) if taken(&owner) => a,
            _ => owner,
        };
        self.0.push((owner, doc));
    }
}

fn yag_docs(file: &str, src: &str, out: &mut Owners) {
    use yan_hir::Type;
    let lines: Vec<&str> = src.lines().collect();
    let (Some(m), _) = yan_yag::parse(file, src, false) else {
        return;
    };
    let doc_at = |has: bool, line: u32| -> Vec<(usize, String)> {
        let at = has
            .then(|| yan_hir::doc::docstring(&lines, line as usize))
            .flatten();
        at.map(|(first, last)| (first..=last).map(|k| (k, lines[k].to_owned())).collect())
            .unwrap_or_default()
    };
    let first = m
        .items
        .first()
        .map_or(lines.len() as u32, |it| it.span.line);
    let module = doc_at(m.doc.is_some(), 0);
    if module.iter().all(|(k, _)| (*k as u32) < first) {
        out.push(String::new(), None, module);
    }
    let func_doc = |f: &FuncDef| {
        doc_at(
            f.body.as_ref().is_some_and(|b| b.doc.is_some()),
            f.name_span.line,
        )
    };
    for it in &m.items {
        match &it.kind {
            ItemKind::Func(f) | ItemKind::Lemma(f) | ItemKind::Sub(f) => {
                out.push(f.name.clone(), None, func_doc(f));
            }
            ItemKind::Record(r) => out.push(
                r.name.clone(),
                None,
                doc_at(r.doc.is_some(), it.name_span.line),
            ),
            ItemKind::Trait(t) => {
                out.push(
                    t.name.clone(),
                    None,
                    doc_at(t.doc.is_some(), it.name_span.line),
                );
                for (_, f) in &t.sigs {
                    out.push(format!("{}.{}", t.name, f.name), None, func_doc(f));
                }
            }
            ItemKind::Impl(i) => {
                let ty = match &i.for_ty {
                    Type::Named { path, .. } => path.last().cloned().unwrap_or_default(),
                    t => yan_yag::print_type(t),
                };
                let tr = i.trait_.last().map(|t| format!("{ty}.{t}"));
                for (_, f) in i.fns.iter().chain(&i.subs) {
                    let alt = tr.as_ref().map(|t| format!("{t}.{}", f.name));
                    out.push(format!("{ty}.{}", f.name), alt, func_doc(f));
                }
            }
            _ => {}
        }
    }
}

fn yn_docs(file: &str, src: &str, out: &mut Owners) {
    use yan_yn::ast::{ItemKind as K, TypeKind};
    let (m, _) = yan_yn::parse(file, src);
    let docs: BTreeMap<u32, String> = m.docs().into_iter().map(|(l, _, t)| (l, t)).collect();
    let above = |line: u32| -> Vec<(usize, String)> {
        let mut doc = Vec::new();
        let mut l = line;
        while let Some(t) = l.checked_sub(1).and_then(|p| docs.get(&p)) {
            l -= 1;
            doc.push((l as usize - 1, t.clone()));
        }
        doc.reverse();
        doc
    };
    // The first run of `---` lines before the attributes and items, unless it ends directly
    // above the first item, whose doc it then is (13.1).
    let first = m.items.first().map(|i| i.span.line);
    let bound = m.attrs.iter().map(|a| a.span.line).chain(first).min();
    if let Some(&start) = docs.keys().filter(|&&l| bound.is_none_or(|b| l < b)).min() {
        let mut end = start;
        while docs.contains_key(&(end + 1)) {
            end += 1;
        }
        if first != Some(end + 1) {
            out.push(String::new(), None, above(end + 1));
        }
    }
    let start = |attrs: &[yan_yn::ast::Attr], line: u32| {
        attrs
            .iter()
            .map(|a| a.span.line)
            .chain([line])
            .min()
            .unwrap_or(line)
    };
    for it in &m.items {
        let at = start(&it.attrs, it.span.line);
        match &it.kind {
            K::Fn(f) => out.push(f.sig.name.clone(), None, above(at)),
            K::Type(t) => out.push(t.name.clone(), None, above(at)),
            K::Trait(t) => {
                out.push(t.name.clone(), None, above(at));
                for f in &t.methods {
                    let at = start(&f.attrs, f.sig.span.line);
                    out.push(format!("{}.{}", t.name, f.sig.name), None, above(at));
                }
            }
            K::Impl(i) => {
                let ty = match &i.for_type.kind {
                    TypeKind::Path { path, .. } => path.last().cloned().unwrap_or_default(),
                    _ => continue,
                };
                let tr = i.trait_path.last().map(|t| format!("{ty}.{t}"));
                for f in &i.items {
                    let K::Fn(fd) = &f.kind else { continue };
                    let alt = tr.as_ref().map(|t| format!("{t}.{}", fd.sig.name));
                    let at = start(&f.attrs, f.span.line);
                    out.push(format!("{ty}.{}", fd.sig.name), alt, above(at));
                }
            }
            _ => {}
        }
    }
}

/// The errors of the appended functions of `file` alone, moved to their `ex` lines as `remap`
/// moves them. A lint that `--strict` or `@deny` makes an error is left out: it names generated
/// code. A module that stops may report its imports' diagnostics; those stay out too.
pub fn errors(file: &str, diags: Vec<Diagnostic>, found: &[Example]) -> Vec<Diagnostic> {
    let inside = diags
        .into_iter()
        .filter(|d| {
            d.severity == Severity::Error
                && d.code.starts_with('E')
                && found.iter().any(|x| x.covers(file, d))
        })
        .collect();
    remap(file, inside, found)
}

/// Diagnostics of the augmented text, named `file`, as the written text reports them: errors in
/// an appended function move to its `ex` line under the item of the function, and its other
/// diagnostics go. A diagnostic of another file, such as a stopped import's, stays as it is.
pub fn remap(file: &str, diags: Vec<Diagnostic>, found: &[Example]) -> Vec<Diagnostic> {
    diags
        .into_iter()
        .filter_map(|mut d| {
            let Some(x) = found.iter().find(|x| x.covers(file, &d)) else {
                return Some(d);
            };
            if d.severity != Severity::Error {
                return None;
            }
            let what = match x.kind {
                Kind::Holds => "common.ex",
                Kind::Pre => "common.ex_pre",
                Kind::Fence => "common.doc_fence",
            };
            d.span = x.place(d.span).unwrap_or(x.span);
            if matches!(x.kind, Kind::Holds) {
                d.quote = written_quote(&d.quote, &x.written);
            }
            // A label or fix edit in generated text has no written place: it goes.
            d.labels
                .retain_mut(|l| place(found, l.span).map(|s| l.span = s).is_some());
            d.fixes.retain_mut(|f| {
                f["edits"].as_array_mut().is_none_or(|edits| {
                    edits.iter_mut().all(|e| {
                        let at = serde_json::from_value(e["span"].clone()).ok();
                        match at.and_then(|s| place(found, s)) {
                            Some(s) => {
                                e["span"] = serde_json::json!(s);
                                true
                            }
                            None => false,
                        }
                    })
                })
            });
            let what = yan_diag::message(what, &[]);
            if x.func.is_empty() {
                d.notes
                    .push(yan_diag::message("common.note_in_module_doc", &[]));
            } else {
                d.item.clone_from(&x.func);
                d.notes.push(yan_diag::message(
                    "common.note_in_ex",
                    &[("what", &what), ("func", &x.func)],
                ));
            }
            Some(d)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::augment;
    use crate::test;

    #[test]
    fn pre_check_types_empty_literals_by_parameter() {
        let src = "def f(xs: list[int], d: dict[str, int]) -> int:\n    pre len(xs) >= 0\n    ex f([], {}) == 0\n    return 0\n";
        let (text, _) = augment("m.yag", src, true);
        assert!(text.contains("    xs: list[int] = []\n    d: dict[str, int] = {}\n"));
    }

    fn verdicts(files: &[(&str, &str)]) -> Vec<(String, bool)> {
        let dir = std::env::temp_dir().join(format!(
            "yan-fence-test-{}-{}",
            std::process::id(),
            files[0].0.replace('/', "_")
        ));
        let _ = std::fs::remove_dir_all(&dir);
        for (path, text) in files {
            let p = dir.join(path);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        crate::graph::install();
        let r = test::run(&dir, None, false, None, None).unwrap();
        let mut v: Vec<(String, bool)> = r
            .tests
            .iter()
            .map(|t| (t.id.clone(), t.verdict == test::Verdict::Pass))
            .collect();
        v.sort();
        v
    }

    #[test]
    fn doc_fences_run_with_fixtures_and_text_fences_do_not() {
        let src = "def f(n: int) -> int:\n    \"\"\"Doubles.\n\n    ```\n    print(f(2))\n    assert f(3) == 6\n    ```\n\n    ```text\n    not code\n    ```\n\n    ```yag\n    assert f(3) == 7\n    ```\n\n    ```\n    assert (fs.read(\"a/b.txt\") else \"\") == \"hi\"\n    ```\n\n    ```yn\n    assert f(1) == 3\n    ```\n    \"\"\"\n    return n * 2\n";
        let v = verdicts(&[("m.yag", src), ("docs/fixtures/a/b.txt", "hi")]);
        let want = [
            ("m.f#fence1", true),
            ("m.f#fence2", false),
            ("m.f#fence3", true),
            ("m.f#fence4", false),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn module_and_method_doc_fences_run_and_other_surface_fences_are_translated() {
        let src = "\"\"\"The module.\n\n```\nassert 1 + 1 == 2\n```\n\"\"\"\n\n\ntrait Size:\n    def size(self: Self) -> int:\n        \"\"\"The size.\n\n        ```\n        assert Bag(n=2).size() == 2\n        ```\n        \"\"\"\n        ...\n\n\nclass Bag:\n    n: int\n\n\nimpl Size for Bag:\n    def size(self: Bag) -> int:\n        \"\"\"The count.\n\n        ```yn\n        let y = Bag(n: 4).size()\n        assert y == 4\n        ```\n\n        ```yn\n        assert Bag(n: 1).size() == 3\n        ```\n\n        ```yir\n        let x: i64 = 1\n        ```\n        \"\"\"\n        return self.n\n";
        let v = verdicts(&[("n.yag", src)]);
        let want = [
            ("n#fence1", true),
            ("n.Bag.size#fence1", true),
            ("n.Bag.size#fence2", false),
            ("n.Bag.size#fence3", false),
            ("n.Size.size#fence1", true),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn yan_module_method_and_agent_fences_run_in_yan() {
        let src = "--- The module.\n---\n--- ```\n--- assert 1 + 1 == 2\n--- ```\n\n--- Has a size.\npub trait Size\n  --- The size.\n  ---\n  --- ```\n  --- assert Bag(n: 2).size() == 2\n  --- ```\n  size(self) -> int\n\npub type Bag = { n: int }\n\nimpl Size for Bag\n  --- The count.\n  ---\n  --- ```yag\n  --- x = Bag(n=4).size()\n  --- assert x == 4\n  --- ```\n  size(self) -> int = self.n\n";
        let v = verdicts(&[("n.yn", src)]);
        let want = [
            ("n#fence1", true),
            ("n.Bag.size#fence1", true),
            ("n.Size.size#fence1", true),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn yan_doc_fences_run_in_yan() {
        let src = "--- Doubles.\n---\n--- ```\n--- assert double(3) == 6\n--- ```\n---\n--- ```\n--- ```\npub double(n: int) -> int uses none =\n  n * 2\n\n--- A point.\n---\n--- ```yn\n--- assert Point(x: 1).x == 2\n--- ```\ntype Point = { x: int }\n";
        let v = verdicts(&[("m.yn", src)]);
        let want = [
            ("m.Point#fence1", false),
            ("m.double#fence1", true),
            ("m.double#fence2", true),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn guide_fences_share_a_scope_and_see_the_package_within_its_ceiling() {
        let manifest = "package: Package = Package(\n    name=\"@t/g\",\n    version=\"0.1.0\",\n    yan=\"1.x\",\n    platform=\"cli\",\n    capabilities=[\"io\", \"fs\"],\n    edition=\"next\",\n)\n";
        let page = "# Guide\n\n```\nx = g.fees.fee(1)\nprint(x)\n```\n\n```yag\ndef twice(n: int) -> int:\n    return n * 2\n\nassert twice(x) == 4\nassert (fs.read(\"a.txt\") else \"\") == \"hi\"\n```\n\n```text\nnot run\n```\n\n```\nassert x == 3\n```\n";
        let caps = "---\nuses: io\n---\n# Caps\n\n```\nprint(\"hi\")\n```\n";
        let v = verdicts(&[
            ("package.yag", manifest),
            (
                "src/fees.yag",
                "pub def fee(n: int) -> int:\n    return n + 1\n",
            ),
            ("docs/index.md", page),
            ("docs/caps.md", caps),
            ("docs/fixtures/a.txt", "hi"),
        ]);
        let want = [
            ("docs/caps.md#fence1", true),
            ("docs/index.md#fence1", true),
            ("docs/index.md#fence2", true),
            ("docs/index.md#fence3", false),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn a_fence_compile_error_is_reported_on_its_line() {
        let src = "def f() -> int:\n    \"\"\"One.\n\n    ```\n    y: int = \"s\"\n    ```\n    \"\"\"\n    return 1\n";
        let (text, _) = augment("m.yag", src, false);
        let (text, found, _) = super::fences("m.yag", src, text, "m", None, None);
        let line = text
            .lines()
            .collect::<Vec<_>>()
            .iter()
            .rposition(|l| l.contains("y: int"))
            .unwrap() as u32
            + 1;
        let x = &found[0];
        assert_eq!(
            (x.id("m"), x.source_line(line)),
            ("m.f#fence1".into(), Some(5))
        );
    }

    #[test]
    fn ex_lines_run_and_compare_outcomes() {
        let dir = std::env::temp_dir().join(format!("yan-ex-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let src = "class P:\n    x: int\n\ndef f(n: int) -> P fail str:\n    ex f(0) == Ok(P(0))\n    ex Err(\"no\") == f(1)\n    ex f(1) == Ok(P(1))\n    if n > 0:\n        fail \"no\"\n    return P(n)\n";
        std::fs::write(dir.join("m.yag"), src).unwrap();
        let r = test::run(&dir, None, false, None, None).unwrap();
        let v: Vec<(&str, bool)> = r
            .tests
            .iter()
            .map(|t| (t.id.as_str(), t.verdict == test::Verdict::Pass))
            .collect();
        assert_eq!(
            v,
            [("m.f#ex1", true), ("m.f#ex2", true), ("m.f#ex3", false)]
        );
    }
}
