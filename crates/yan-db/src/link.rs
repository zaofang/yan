//! Checks that need the whole linked program: E909 across modules and packages (12.8).

use std::collections::HashMap;

use yan_diag::Diagnostic;

use crate::{Db, Front, SourceFile, front, linked_modules};

/// E909: two modules linked with `file` export the same symbol. A repeat inside one module is
/// the elaborator's.
pub fn export_collisions(db: &dyn Db, file: SourceFile) -> Vec<Diagnostic> {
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
            match first.get(&sym) {
                Some((g, other)) if *g != f => out.push(Diagnostic::error(
                    "E909",
                    &f.path(db).display().to_string(),
                    span,
                    &name,
                    yan_diag::message("E909", &[("symbol", &sym), ("other", other)]),
                )),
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
