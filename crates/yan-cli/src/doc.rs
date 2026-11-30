//! `yan doc [--out DIR | --json | --agent [PATH] | --coverage]` over the package's modules and
//! guide pages (18.9, R312, R316, R317).

use std::path::{Path, PathBuf};
use std::process::ExitCode;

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
        let written = crate::doc_site::guides(Path::new("docs"))
            .and_then(|guides| crate::doc_site::write(&modules, &guides, out));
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
