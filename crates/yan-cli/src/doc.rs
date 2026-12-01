//! `yan doc [--out DIR | --json | --agent [PATH] | --coverage]` over the package's modules and
//! guide pages (18.9, R312, R316, R317). The site marks `ex` lines and fences that `yan test`
//! checked and shows what each fence printed, read from the verdict cache (R314, R315).

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::doc_site::{Checks, Guide};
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
        if p.is_dir() {
            collect(&p, out)?;
        } else if matches!(p.extension().and_then(|x| x.to_str()), Some("yag" | "yn")) {
            out.push(p);
        }
    }
    Ok(())
}

/// What `yan test` last checked in the package at `root`, read from its verdict cache; nothing
/// runs (R314, R315).
fn checks(root: &Path, modules: &[ModuleDocs], guides: &[Guide]) -> Result<Checks, String> {
    let mut checks = Checks {
        verdicts: crate::test::checked(root)?,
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

pub fn render(modules: &[ModuleDocs], output: &Output) -> String {
    match output {
        Output::Json => {
            let v = serde_json::json!({ "schema": docs::SCHEMA, "modules": modules });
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
    let root = if src.is_dir() { src } else { Path::new(".") };
    let modules = match index(root) {
        Ok(m) => m,
        Err(m) => return crate::tool_failure(&m),
    };
    if let Output::Site(out) = &output {
        let written = crate::doc_site::guides(Path::new("docs")).and_then(|guides| {
            let checks = checks(Path::new("."), &modules, &guides)?;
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
    let text = render(&modules, &output);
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
        let cache = crate::test::cache_file(&dir);
        crate::test::run(&dir, None, false, Some(&cache), None).unwrap();
        let modules = index(&dir.join("src")).unwrap();
        let guides = crate::doc_site::guides(&dir.join("docs")).unwrap();
        let checks = checks(&dir, &modules, &guides).unwrap();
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
        let index = std::fs::read_to_string(out.join("index.html")).unwrap();
        let shown: Vec<&str> = index.matches("<pre class=\"output\"><code>").collect();
        assert_eq!(shown.len(), 2, "{index}");
        assert!(index.contains("<code>1\n</code>"), "{index}");
        assert!(index.contains("<code>2\n</code>"), "{index}");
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
            render(&m, &Output::Coverage),
            "geo.pts.g: no doc\n2 of 3 pub items documented\n"
        );
        let json: serde_json::Value = serde_json::from_str(&render(&m, &Output::Json)).unwrap();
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
