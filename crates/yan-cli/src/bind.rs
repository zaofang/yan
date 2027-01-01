//! `yan bind` (12.7, RFC 0271): what another language needs to call a library's `@export` functions.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use yan_db::Database;
use yan_ffi::bind::{Library, header};

use crate::{build, checked, native_refusal, print_diags, tool_failure};

#[derive(Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum Lang {
    /// A header, for C and C++.
    C,
}

pub fn run(file: &Path, lang: Lang, output: Option<PathBuf>, mut db: Database) -> ExitCode {
    let files = db
        .open(file)
        .map(|f| yan_db::module_files(&db, f))
        .unwrap_or_default();
    let docs = docs(&mut db, file, &files);
    let opened = db.open(file);
    if let Err(code) = checked(&mut db, file) {
        return code;
    }
    let module = match opened.and_then(|f| build::exporting(&db, f)) {
        Ok(m) => m,
        Err(what) => return tool_failure(&what),
    };
    let shown = file.display().to_string();
    let refused = yan_mir::refused_exports(module);
    if !refused.is_empty() {
        let refused: Vec<_> = (refused.iter())
            .map(|r| native_refusal(&shown, &files, r))
            .collect();
        print_diags(&refused);
        return ExitCode::FAILURE;
    }
    let name = match yan_db::package_name(&db, file) {
        Some(n) => n.rsplit('/').next().unwrap_or_default().to_owned(),
        None => file
            .file_stem()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned(),
    };
    let name: String = (name.chars())
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    let library = match Library::of(&name, module, &|item| docs.get(item).cloned()) {
        Ok(l) => l,
        Err(what) => return tool_failure(&what),
    };
    if library.is_empty() {
        return tool_failure(&format!("{shown}: a library needs an `@export` function"));
    }
    let text = match lang {
        Lang::C => header(&library),
    };
    match output.filter(|o| o != Path::new("-")) {
        None => print!("{text}"),
        Some(o) => {
            if let Err(e) = std::fs::write(&o, text) {
                return tool_failure(&format!("{}: {e}", o.display()));
            }
        }
    }
    ExitCode::SUCCESS
}

/// The doc of each item of the program of `file`, by the item's path in it.
fn docs(db: &mut Database, file: &Path, files: &[(String, PathBuf)]) -> HashMap<String, String> {
    let mut out = HashMap::new();
    let own = (String::new(), file.to_path_buf());
    for (module, path) in std::iter::once(&own).chain(files) {
        let index = db
            .open(path)
            .and_then(|f| yan_ide::docs::index(db, f, module));
        for it in index.into_iter().flat_map(|m| m.items) {
            let Some(doc) = it.doc else { continue };
            // The body starts with the summary.
            let text = if doc.body.is_empty() {
                doc.summary
            } else {
                doc.body
            };
            let item = match module.as_str() {
                "" => it.name,
                m => format!("{m}.{}", it.name),
            };
            out.entry(item).or_insert(text.trim().to_owned());
        }
    }
    out
}
