//! `yan doc [--out DIR | --json | --agent [PATH] | --coverage]` over the package's modules and
//! guide pages (18.9, R312, R316, R317). The site marks `ex` lines and fences that `yan test`
//! checked and shows what each fence printed, read from the verdict cache (R314, R315); the JSON
//! index and the agent view carry each example's verdict (RFC 0163).

use yan_core::discovery::{is_file, kind};

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::doc_site::{Checks, Guide};
use crate::test::Verdict;
use yan_ide::docs::{self, ModuleDocs};

pub enum Output {
    /// The HTML site, written into the directory.
    Site(PathBuf),
    Json,
    Agent(Option<PathBuf>),
    Coverage,
}

/// The doc index of every Yan Agent and Yan module under `root`, in path order.
pub fn index(root: &Path) -> Result<Vec<ModuleDocs>, String> {
    let mut files = Vec::new();
    collect(root, &mut files)?;
    files.sort();
    let mut db = yan_ide::Database::new(false, false);
    let mut out = Vec::new();
    for path in files {
        let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let module = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .with_extension("")
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join(".");
        let file = db.file(&path, &src);
        out.push(docs::index(&db, file, &module)?);
    }
    Ok(out)
}

fn collect(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for e in entries {
        let p = e.map_err(|e| e.to_string())?.path();
        let ty = kind(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        if ty.is_dir() {
            collect(&p, out)?;
        } else if is_file(&p, ty)
            && matches!(p.extension().and_then(|x| x.to_str()), Some("yag" | "yn"))
        {
            out.push(p);
        }
    }
    Ok(())
}

/// The verdict cache of the package at `root` as `crate::test::cached` reads it, with the
/// module verdicts filled into `modules`; nothing runs (R315, RFC 0163).
fn verdicts(
    root: &Path,
    modules: &mut [ModuleDocs],
) -> Result<BTreeMap<String, (Verdict, String)>, String> {
    let verdicts = crate::test::cached(root)?;
    crate::doc_checks::mark(modules, &verdicts)?;
    Ok(verdicts)
}

/// What `yan test` last checked, from `verdicts`: the tests that passed, with what each printed,
/// and the fences of each doc and guide page (R314, R315).
fn checks(
    verdicts: BTreeMap<String, (Verdict, String)>,
    modules: &[ModuleDocs],
    guides: &[Guide],
) -> Result<Checks, String> {
    let mut checks = Checks {
        verdicts: verdicts
            .into_iter()
            .filter(|(_, (v, _))| *v == Verdict::Pass)
            .map(|(id, (_, out))| (id, out))
            .collect(),
        ..Checks::default()
    };
    for m in modules {
        let src = std::fs::read_to_string(&m.file).map_err(|e| format!("{}: {e}", m.file))?;
        for (item, fences) in crate::examples::doc_fences(&m.file, &src) {
            let key = if item.is_empty() {
                m.module.clone()
            } else {
                format!("{}.{item}", m.module)
            };
            checks.fences.insert(key, fences);
        }
    }
    for g in guides {
        let lines: Vec<&str> = g.text.lines().collect();
        let fences = crate::examples::fence_bodies(&lines);
        checks
            .fences
            .insert(crate::examples::guide_key(&g.stem), fences);
    }
    Ok(checks)
}

/// A guide page in the JSON index (schema 6, R1491): its path (`page`), its `title` and the
/// verdict of each of its fences by test id (`examples`).
pub type GuideDocs = serde_json::Value;

/// The guide pages `guides`, in `docs/index.md` order, with their fences' verdicts from
/// `verdicts`.
fn guide_docs(guides: &[Guide], verdicts: &BTreeMap<String, (Verdict, String)>) -> Vec<GuideDocs> {
    guides
        .iter()
        .map(|g| {
            let page = crate::examples::guide_key(&g.stem);
            let examples = crate::doc_checks::guide(&page, &g.text, verdicts);
            serde_json::json!({ "page": page, "title": g.title, "examples": examples })
        })
        .collect()
}

pub fn render(modules: &[ModuleDocs], guides: &[GuideDocs], output: &Output) -> String {
    match output {
        Output::Json => {
            let v = serde_json::json!({
                "schema": docs::SCHEMA,
                "modules": modules,
                "guides": guides,
            });
            serde_json::to_string_pretty(&v).unwrap_or_default() + "\n"
        }
        Output::Site(_) | Output::Agent(_) => docs::agent_view(modules),
        Output::Coverage => {
            let public = modules
                .iter()
                .flat_map(|m| &m.items)
                .filter(|i| i.public && i.kind != "impl")
                .count();
            let missing = docs::undocumented(modules);
            let mut lines: Vec<String> = missing.iter().map(|n| format!("{n}: no doc")).collect();
            lines.push(format!(
                "{} of {public} pub items documented",
                public - missing.len()
            ));
            lines.join("\n") + "\n"
        }
    }
}

pub fn command(output: Output) -> ExitCode {
    let src = Path::new("src");
    let root = if kind(src).is_ok_and(|ty| ty.is_dir()) {
        src
    } else {
        Path::new(".")
    };
    let mut modules = match index(root) {
        Ok(m) => m,
        Err(m) => return crate::tool_failure(&m),
    };
    let read = match output {
        Output::Coverage => Ok(BTreeMap::new()),
        _ => verdicts(Path::new("."), &mut modules),
    };
    let verdicts = match read {
        Ok(v) => v,
        Err(m) => return crate::tool_failure(&m),
    };
    if let Output::Site(out) = &output {
        let written = crate::doc_site::guides(Path::new("docs")).and_then(|guides| {
            let checks = checks(verdicts, &modules, &guides)?;
            crate::doc_site::write(&modules, &guides, &checks, out)
        });
        return match written {
            Ok(()) => {
                println!("{}", out.join("index.html").display());
                ExitCode::SUCCESS
            }
            Err(m) => crate::tool_failure(&m),
        };
    }
    let guides = match output {
        Output::Json => match crate::doc_site::guides(Path::new("docs")) {
            Ok(g) => guide_docs(&g, &verdicts),
            Err(m) => return crate::tool_failure(&m),
        },
        _ => Vec::new(),
    };
    let text = render(&modules, &guides, &output);
    match &output {
        Output::Agent(Some(path)) => match std::fs::write(path, text) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => crate::tool_failure(&format!("{}: {e}", path.display())),
        },
        _ => {
            print!("{text}");
            ExitCode::SUCCESS
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn index_lists_real_modules_once() {
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir(root.path().join("real")).unwrap();
        std::fs::write(
            root.path().join("real/m.yag"),
            "def f() -> int:\n    return 1\n",
        )
        .unwrap();
        std::os::unix::fs::symlink("real", root.path().join("alias")).unwrap();
        let modules = index(root.path()).unwrap();
        assert_eq!(modules.len(), 1);
        assert!(modules[0].file.ends_with("real/m.yag"));
    }

    #[test]
    fn the_site_marks_what_yan_test_checked_and_shows_fence_output() {
        let dir = std::env::temp_dir().join(format!("yan-doc-checked-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let files = [
            (
                "package.yag",
                "package: Package = Package(\n    name=\"@t/d\",\n    version=\"0.1.0\",\n    yan=\"1.x\",\n    platform=\"cli\",\n    edition=\"next\",\n)\n",
            ),
            (
                "src/m.yag",
                "pub def double(x: int) -> int:\n    \"\"\"Doubles.\n\n    ```\n    print(double(2))\n    ```\n    \"\"\"\n    ex double(2) == 4\n    return x * 2\n\npub def bad() -> int:\n    \"\"\"Fails.\n\n    ```\n    assert bad() == 2\n    ```\n    \"\"\"\n    ex bad() == 2\n    return 1\n",
            ),
            (
                "src/z.yag",
                "pub def f() -> int:\n    \"\"\"One.\n\n    ```\n    y: int = \"s\"\n    ```\n    \"\"\"\n    return 1\n",
            ),
            (
                "docs/index.md",
                "# Guide\n\n```\nx = 1\nprint(x)\n```\n\n```\nprint(x + 1)\n```\n",
            ),
        ];
        for (path, text) in files {
            let p = dir.join(path);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        crate::graph::install();
        crate::test::run(&dir, None, false, Some(&dir), None).unwrap();
        let mut modules = index(&dir.join("src")).unwrap();
        let guides = crate::doc_site::guides(&dir.join("docs")).unwrap();
        let read = verdicts(&dir, &mut modules).unwrap();
        let guide = guide_docs(&guides, &read);
        let checks = checks(read, &modules, &guides).unwrap();
        let json: serde_json::Value =
            serde_json::from_str(&render(&modules, &guide, &Output::Json)).unwrap();
        let examples = &json["modules"][0]["examples"];
        assert_eq!(json["schema"], 6);
        // Guide pages carry their fences' verdicts (R1491, #2637 item 3).
        assert_eq!(
            json["guides"],
            serde_json::json!([{
                "page": "docs/index.md",
                "title": "Guide",
                "examples": {
                    "docs/index.md#fence1": {"verdict": "pass"},
                    "docs/index.md#fence2": {"verdict": "pass"},
                },
            }])
        );
        assert_eq!(
            examples["m.double#ex1"],
            serde_json::json!({"verdict": "pass"})
        );
        assert_eq!(examples["m.double#fence1"]["verdict"], "pass");
        assert_eq!(examples["m.bad#ex1"]["verdict"], "fail");
        assert_eq!(examples["m.bad#ex1"]["panic"], "`bad() == 2` does not hold");
        assert_eq!(examples["m.bad#fence1"]["verdict"], "fail");
        assert_eq!(examples.as_object().unwrap().len(), 4);
        // A fence that does not compile fails, with its error (R315, #2637 item 2).
        let z = &json["modules"][1]["examples"]["z.f#fence1"];
        assert_eq!(z["verdict"], "fail");
        assert_eq!(z["panic"], "E201 expected `int`, found `str`");
        let out = dir.join("site");
        crate::doc_site::write(&modules, &guides, &checks, &out).unwrap();
        let page = std::fs::read_to_string(out.join("m.html")).unwrap();
        let checked = "<p class=\"check\" title=\"yan test passed on this code\">checked</p>";
        let unchecked = "<p class=\"check unchecked\" title=\"yan test has no verdict for this code\">not checked</p>";
        assert!(
            page.contains(&format!(
                "</code></pre>\n{checked}\n<pre class=\"output\"><code>4\n</code></pre>"
            )),
            "{page}"
        );
        assert!(
            page.contains(&format!("<li><code>double(2) == 4</code>{checked}</li>")),
            "{page}"
        );
        assert!(
            page.contains(&format!("<li><code>bad() == 2</code>{unchecked}</li>")),
            "{page}"
        );
        assert!(
            page.contains(&format!("</code></pre>\n{unchecked}")),
            "{page}"
        );
        let llms = std::fs::read_to_string(out.join("llms.txt")).unwrap();
        assert!(llms.starts_with(docs::MARKED), "{llms}");
        assert!(llms.contains("    ex double(2) == 4\n"), "{llms}");
        assert!(llms.contains("    ex bad() == 2  # fail\n"), "{llms}");
        let index = std::fs::read_to_string(out.join("index.html")).unwrap();
        let shown: Vec<&str> = index.matches("<pre class=\"output\"><code>").collect();
        assert_eq!(shown.len(), 2, "{index}");
        assert!(index.contains("<code>1\n</code>"), "{index}");
        assert!(index.contains("<code>2\n</code>"), "{index}");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn without_a_verdict_cache_every_example_is_unchecked() {
        let dir = std::env::temp_dir().join(format!("yan-doc-unchecked-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(
            dir.join("src/m.yag"),
            "pub def one() -> int:\n    \"\"\"One.\n\n    ```\n    assert one() == 1\n    ```\n    \"\"\"\n    ex one() == 1\n    return 1\n",
        )
        .unwrap();
        let mut modules = index(&dir.join("src")).unwrap();
        assert!(verdicts(&dir, &mut modules).unwrap().is_empty());
        let examples = modules[0].examples.as_ref().unwrap();
        assert_eq!(
            examples.keys().collect::<Vec<_>>(),
            ["m.one#ex1", "m.one#fence1"]
        );
        assert!(
            examples
                .values()
                .all(|c| c.verdict == docs::Verdict::Unchecked && c.panic.is_none())
        );
        let view = render(&modules, &[], &Output::Agent(None));
        assert!(view.contains("    ex one() == 1  # unchecked\n"), "{view}");
        assert!(!dir.join(".yan").exists());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn indexes_both_surfaces_and_reports_coverage() {
        let dir = std::env::temp_dir().join(format!("yan-doc-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("geo")).unwrap();
        std::fs::write(
            dir.join("geo/pts.yag"),
            "pub def f() -> int:\n    \"\"\"One.\"\"\"\n    return 1\n\npub def g() -> int:\n    return 2\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("inc.yn"),
            "--- Adds one.\npub inc(x: int) -> int = x + 1\n",
        )
        .unwrap();
        let m = index(&dir).unwrap();
        assert_eq!(
            m.iter().map(|m| m.module.as_str()).collect::<Vec<_>>(),
            ["geo.pts", "inc"]
        );
        assert_eq!(m[1].items[0].doc.as_ref().unwrap().summary, "Adds one.");
        assert_eq!(
            render(&m, &[], &Output::Coverage),
            "geo.pts.g: no doc\n2 of 3 pub items documented\n"
        );
        let json: serde_json::Value =
            serde_json::from_str(&render(&m, &[], &Output::Json)).unwrap();
        assert_eq!(json["schema"], docs::SCHEMA);
        assert_eq!(json["modules"][0]["items"][0]["doc"]["summary"], "One.");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn indexes_yan_bodies_that_yan_agent_cannot_spell() {
        let tally = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/tally/package/src");
        let m = index(&tally).unwrap();
        let fees = m.iter().find(|m| m.module == "fees").unwrap();
        assert_eq!(
            fees.doc.as_ref().unwrap().summary,
            "Interchange fee rules: pure functions over Money, reviewed by people."
        );
        let fee = fees.items.iter().find(|i| i.name == "fee").unwrap();
        assert_eq!(fee.contracts.len(), 4);
        assert_eq!(
            fee.doc.as_ref().unwrap().summary,
            "Interchange fee, rounded down to the currency's minor unit."
        );
        let bps = fees.items.iter().find(|i| i.name == "bps").unwrap();
        assert!(bps.doc.is_none());
    }
}
