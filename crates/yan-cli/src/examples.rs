//! `ex` lines and doc fences as tests (R309, R315) and as spec-gate checks (21.1). Each `ex E` of `def f` becomes a
//! function appended to the module text, `def ex_of_f_k(): assert E`, so the checker types it and
//! the interpreter runs it without either learning about `ex`. With `pre`, the spec gate also
//! gets `def pre_of_f_k(): p = arg ... assert pre`, which holds when the example's arguments
//! satisfy the precondition. Diagnostics in the appended text are moved to the `ex` line.

use std::collections::BTreeMap;

use yan_diag::{Diagnostic, Severity, Span};
use yan_yag::ast::{ArgKind, Contract, ExprKind, FuncDef, ItemKind, Param};

#[derive(Clone, Copy)]
pub enum Kind {
    /// The example holds.
    Holds,
    /// The example's arguments satisfy `pre`.
    Pre,
    /// A code fence of a doc runs (R315). Its body starts on written line `line`, and a column
    /// of the appended body plus `shift` is the written one.
    Fence { line: u32, shift: i64 },
}

/// One appended function.
pub struct Example {
    pub kind: Kind,
    /// The function it belongs to, or for a fence the documented item.
    pub func: String,
    /// 1 for the first `ex` line or fence of `func`.
    pub k: usize,
    /// The appended function's name.
    pub name: String,
    /// Where the `ex` expression or the fence starts in the written text.
    pub span: Span,
    /// The `ex` expression, printed; empty for a fence.
    pub text: String,
    first: u32,
    /// The first line of the fence's body in the augmented text.
    body: u32,
    last: u32,
}

impl Example {
    /// The test id `yan test` reports: `module.f#ex1`, or `module.f#fence1` for a fence.
    pub fn id(&self, module: &str) -> String {
        let what = match self.kind {
            Kind::Fence { .. } => "fence",
            _ => "ex",
        };
        format!("{module}.{}#{what}{}", self.func, self.k)
    }

    pub fn is_fence(&self) -> bool {
        matches!(self.kind, Kind::Fence { .. })
    }

    /// The written line of line `line` of the augmented text, for a line of a fence's body.
    pub fn source_line(&self, line: u32) -> Option<u32> {
        let Kind::Fence { line: from, .. } = self.kind else {
            return None;
        };
        (self.body..=self.last)
            .contains(&line)
            .then(|| from + line - self.body)
    }
}

/// `src` with every `ex` line appended as a function, and the appended functions. `pre` adds
/// the precondition checks. A module that does not parse comes back unchanged.
pub fn augment(file: &str, src: &str, pre: bool) -> (String, Vec<Example>) {
    let (Some(m), _) = yan_yag::parse(file, src, false) else {
        return (src.to_owned(), Vec::new());
    };
    let text = |e: &yan_yag::ast::Expr| yan_yag::print_expr(e, 0);
    let mut out = src.trim_end().to_owned();
    out.push('\n');
    let mut next = out.lines().count() as u32 + 1;
    let mut found = Vec::new();
    let mut push = |out: &mut String, kind, f: &str, k, e: &yan_yag::ast::Expr, body: String| {
        let name = match kind {
            Kind::Holds => format!("ex_of_{f}_{k}"),
            Kind::Pre | Kind::Fence { .. } => format!("pre_of_{f}_{k}"),
        };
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
            first,
            body: first,
            last: next - 1,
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
            Contract::Ex { expr, with } => Some((expr, with)),
            _ => None,
        });
        for (k, (e, with)) in exs.enumerate() {
            let k = k + 1;
            let mut indent = "    ".to_owned();
            let mut held = String::new();
            for (n, h) in with {
                held.push_str(&format!("{indent}with {n} = {}:\n", text(h)));
                indent.push_str("    ");
            }
            held.push_str(&format!("{indent}assert {}\n", text(e)));
            push(&mut out, Kind::Holds, &f.name, k, e, held);
            if pre
                && !pres.is_empty()
                && let Some(binds) = bindings(f, e, &text)
            {
                let mut body: String = binds
                    .iter()
                    .map(|(n, v)| format!("    {n} = {v}\n"))
                    .collect();
                body.push_str(&format!("    assert {}\n", pres.join(" and ")));
                push(&mut out, Kind::Pre, &f.name, k, e, body);
            }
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

/// The capabilities of the 7.3 test handler set (R377) that a Yan Agent fence may use; Yan infers
/// a fence's own.
const FENCE_USES: &str = "io, fs, time, rand, log, env, proc";

/// `text` with every code fence of a doc in `src` appended as a function that runs it (R315),
/// with `fs` bound to `fixtures` when given, and the appended functions. Fences tagged `text` or
/// with another language's tag are prose; a fence in the other surface cannot run in this file,
/// and comes back as `Err` with its id.
pub fn fences(
    file: &str,
    src: &str,
    text: String,
    module: &str,
    fixtures: Option<&BTreeMap<String, String>>,
) -> (String, Vec<Example>, Vec<String>) {
    let yag = !file.ends_with(".yn");
    let lines: Vec<&str> = src.lines().collect();
    let mut out = text.trim_end().to_owned();
    out.push('\n');
    let mut next = out.lines().count() as u32 + 1;
    let (mut found, mut other) = (Vec::new(), Vec::new());
    for (item, doc) in docs(file, src, yag) {
        let fs = yan_hir::doc::fences(doc.iter().map(|(_, l)| l.as_str()));
        let mut k = 0;
        for fe in fs.iter().filter(|fe| fe.close.is_some()) {
            let here = match fe.tag.trim_end_matches('!') {
                "" => true,
                "yag" => yag,
                "yn" => !yag,
                "yir" | "ymt" => false,
                _ => continue,
            };
            k += 1;
            let name = format!("fence_of_{}_{k}", item.to_lowercase());
            let at = doc[fe.open].0;
            let tick = lines[at].find("```").unwrap_or(0) as u32;
            let span = Span {
                line: at as u32 + 1,
                col: tick + 1,
                end_line: at as u32 + 1,
                end_col: tick + 4,
            };
            let ex = |kind, first, body, last| Example {
                kind,
                func: item.clone(),
                k,
                name: name.clone(),
                span,
                text: String::new(),
                first,
                body,
                last,
            };
            if !here {
                other.push(ex(Kind::Fence { line: 0, shift: 0 }, 0, 0, 0).id(module));
                continue;
            }
            let mut pad = if yag { "    " } else { "  " }.to_owned();
            let mut head = if yag {
                format!("\ndef {name}() uses {FENCE_USES}:\n")
            } else {
                format!("\n{name}() =\n")
            };
            if let Some(files) = fixtures {
                let entries: Vec<String> = files
                    .iter()
                    .map(|(p, t)| {
                        let q = |s: &str| {
                            if yag {
                                yan_yag::str_lit(s)
                            } else {
                                yan_yn::str_lit(s)
                            }
                        };
                        format!("{}: {}", q(p), q(t))
                    })
                    .collect();
                let colon = if yag { ":" } else { "" };
                head.push_str(&format!(
                    "{pad}with fs = fake_fs({{{}}}){colon}\n",
                    entries.join(", ")
                ));
                pad.push_str(if yag { "    " } else { "  " });
            }
            let mut body: String = fe
                .body
                .iter()
                .map(|l| {
                    let lead = l.len() - l.trim_start().len();
                    let l = if lead >= fe.indent {
                        &l[fe.indent..]
                    } else {
                        l.trim_start()
                    };
                    if l.trim().is_empty() {
                        "\n".to_owned()
                    } else {
                        format!("{pad}{l}\n")
                    }
                })
                .collect();
            if fe.body.iter().all(|l| l.trim().is_empty()) {
                body.push_str(&format!("{pad}{}\n", if yag { "pass" } else { "()" }));
            }
            let first = next + 1;
            let from = first + head.lines().count() as u32 - 1;
            next += (head.lines().count() + body.lines().count()) as u32;
            out.push_str(&head);
            out.push_str(&body);
            let kind = Kind::Fence {
                line: doc[fe.open].0 as u32 + 2,
                shift: i64::from(tick) - pad.len() as i64,
            };
            found.push(ex(kind, first, from, next - 1));
        }
    }
    (out, found, other)
}

/// Each documented function, record and trait of `src`, with its doc's lines: the line of the
/// file, counted from 0, and the text without the doc marker.
fn docs(file: &str, src: &str, yag: bool) -> Vec<(String, Vec<(usize, String)>)> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    if yag {
        let (Some(m), _) = yan_yag::parse(file, src, false) else {
            return out;
        };
        for it in &m.items {
            let (name, doc) = match &it.kind {
                ItemKind::Func(f) | ItemKind::Lemma(f) | ItemKind::Sub(f) => {
                    (&f.name, f.body.as_ref().and_then(|b| b.doc.as_ref()))
                }
                ItemKind::Record(r) => (&r.name, r.doc.as_ref()),
                ItemKind::Trait(t) => (&t.name, t.doc.as_ref()),
                _ => continue,
            };
            let at = doc.and(yan_hir::doc::docstring(&lines, it.name_span.line as usize));
            if let Some((first, last)) = at {
                let doc = (first..=last).map(|k| (k, lines[k].to_owned())).collect();
                out.push((name.clone(), doc));
            }
        }
        return out;
    }
    let (m, _) = yan_yn::parse(file, src);
    let docs: BTreeMap<u32, String> = m.docs().into_iter().collect();
    for it in &m.items {
        use yan_yn::ast::ItemKind as K;
        let name = match &it.kind {
            K::Fn(f) => &f.sig.name,
            K::Type(t) => &t.name,
            K::Trait(t) => &t.name,
            _ => continue,
        };
        let mut doc = Vec::new();
        let mut l = it.span.line;
        while let Some(t) = l.checked_sub(1).and_then(|p| docs.get(&p)) {
            l -= 1;
            doc.push((l as usize - 1, t.clone()));
        }
        if !doc.is_empty() {
            doc.reverse();
            out.push((name.clone(), doc));
        }
    }
    out
}

/// Diagnostics of the augmented text, as the written text reports them: errors in an appended
/// function move to its `ex` line under the item of the function, and its other diagnostics go.
pub fn remap(diags: Vec<Diagnostic>, found: &[Example]) -> Vec<Diagnostic> {
    diags
        .into_iter()
        .filter_map(|mut d| {
            let Some(x) = found
                .iter()
                .find(|x| (x.first..=x.last).contains(&d.span.line) || d.item == x.name)
            else {
                return Some(d);
            };
            if d.severity != Severity::Error {
                return None;
            }
            let what = match x.kind {
                Kind::Holds => "common.ex",
                Kind::Pre => "common.ex_pre",
                Kind::Fence { .. } => "common.doc_fence",
            };
            d.span = match (x.kind, x.source_line(d.span.line)) {
                (Kind::Fence { shift, .. }, Some(line)) => {
                    let col = |c: u32| (i64::from(c) + shift).max(1) as u32;
                    let end = x.source_line(d.span.end_line).unwrap_or(line);
                    Span {
                        line,
                        col: col(d.span.col),
                        end_line: end,
                        end_col: col(d.span.end_col),
                    }
                }
                _ => x.span,
            };
            d.item.clone_from(&x.func);
            let what = yan_diag::message(what, &[]);
            d.notes.push(yan_diag::message(
                "common.note_in_ex",
                &[("what", &what), ("func", &x.func)],
            ));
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
        let src = "def f(n: int) -> int:\n    \"\"\"Doubles.\n\n    ```\n    print(f(2))\n    assert f(3) == 6\n    ```\n\n    ```text\n    not code\n    ```\n\n    ```yag\n    assert f(3) == 7\n    ```\n\n    ```\n    assert (fs.read(\"a/b.txt\") else \"\") == \"hi\"\n    ```\n\n    ```yn\n    f(1)\n    ```\n    \"\"\"\n    return n * 2\n";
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
    fn a_fence_compile_error_is_reported_on_its_line() {
        let src = "def f() -> int:\n    \"\"\"One.\n\n    ```\n    y: int = \"s\"\n    ```\n    \"\"\"\n    return 1\n";
        let (text, _) = augment("m.yag", src, false);
        let (text, found, _) = super::fences("m.yag", src, text, "m", None);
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
