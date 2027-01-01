//! What needs the whole linked program: its `@export` functions, and E909 across modules and
//! packages (12.8).

use std::collections::HashMap;

use yan_diag::Diagnostic;

use crate::{Db, Front, SourceFile, front, linked_modules, module_files};

/// E909: two modules linked with `file` export the same symbol, or one exports what another calls
/// of a C library; what frees the result of an export has a name of its own there too (12.7). What
/// one module has alone is the elaborator's.
pub fn export_collisions(db: &dyn Db, file: SourceFile) -> Vec<Diagnostic> {
    let mut imported: HashMap<&str, (SourceFile, &str)> = HashMap::new();
    for &f in linked_modules(db, file) {
        if let Ok(Front::Hir(h, _)) = front(db, f) {
            for (sym, lib) in yan_elab::imported_symbols(&h.items) {
                imported.entry(sym).or_insert((f, lib));
            }
        }
    }
    let freed: HashMap<&str, (SourceFile, &str, &str)> = (imported.iter())
        .filter_map(|(sym, (f, lib))| Some((yan_core::attrs::frees(sym)?, (*f, *sym, *lib))))
        .collect();
    let mut of: HashMap<String, SourceFile> = HashMap::new();
    for &f in linked_modules(db, file) {
        if let Ok(Front::Hir(h, _)) = front(db, f) {
            for (sym, ..) in yan_elab::export_symbols(&h.items) {
                of.entry(sym).or_insert(f);
            }
        }
    }
    let mut first: HashMap<String, (SourceFile, String)> = HashMap::new();
    let mut out = Vec::new();
    for &f in linked_modules(db, file) {
        let Ok(Front::Hir(h, _)) = front(db, f) else {
            continue;
        };
        let mut here: Vec<String> = Vec::new();
        for (sym, name, span) in yan_elab::export_symbols(&h.items) {
            if here.contains(&sym) {
                continue;
            }
            let mut no = |id: &str, args: &[(&str, &str)]| {
                let file = f.path(db).display().to_string();
                let message = yan_diag::message(id, args);
                out.push(Diagnostic::error("E909", &file, span, &name, message));
            };
            if let Some((g, lib)) = imported.get(sym.as_str())
                && *g != f
            {
                no("E909.export_name_imported", &[("sym", &sym), ("lib", lib)]);
            }
            if let Some((g, free, lib)) = freed.get(sym.as_str())
                && *g != f
            {
                let args = [("sym", *free), ("of", &sym), ("lib", *lib)];
                no("E909.frees_name_imported", &args);
            }
            if let Some(whose) = yan_core::attrs::frees(&sym)
                && of.get(whose).is_some_and(|g| *g != f)
            {
                no("E909.export_name_frees", &[("sym", &sym), ("of", whose)]);
            }
            match first.get(&sym) {
                Some((g, other)) if *g != f => {
                    no("E909", &[("symbol", &sym), ("other", other)]);
                }
                _ => {
                    first
                        .entry(sym.clone())
                        .or_insert((f, f.path(db).display().to_string()));
                }
            }
            here.push(sym);
        }
    }
    out
}

/// The `@export` functions of every module linked with `file` but its own, each by its module, as
/// `file` names it, and its name.
pub(crate) fn exports_of_others(
    db: &dyn Db,
    file: SourceFile,
) -> Result<Vec<(String, String)>, String> {
    let names = module_files(db, file);
    let mut out = Vec::new();
    for &f in linked_modules(db, file).iter().filter(|f| **f != file) {
        let Ok(Front::Hir(h, _)) = front(db, f) else {
            continue;
        };
        for (symbol, name, _) in yan_elab::export_symbols(&h.items) {
            let path = f.path(db);
            let module = names.iter().find(|(_, p)| p == path).ok_or_else(|| {
                let path = path.display();
                format!("not supported yet: the export `{symbol}` of {path}, a module of a dependency's own dependency")
            })?;
            out.push((module.0.clone(), name));
        }
    }
    Ok(out)
}
