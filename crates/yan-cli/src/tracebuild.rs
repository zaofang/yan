//! The build a run's trace names in its header (7.6, R305): the package edition (20.4) and the
//! identity hashes (3.6, R348) of the run's root items. A driver names it once per run, before
//! the run starts; both backends read it from `yan_rt::tracewire`.

use std::path::Path;

use yan_db::Database;

/// The edition `file` is written in; a file no manifest covers is in the edition in progress.
pub(crate) fn edition(db: &mut Database, file: &Path) -> String {
    db.open(file)
        .ok()
        .and_then(|f| yan_db::edition(db, f))
        .unwrap_or_else(|| yan_rt::tracewire::NEXT_EDITION.to_owned())
}

/// Names the build of the run of `roots` in `m`, which is the checked module, as `yan hash`
/// hashes it.
pub(crate) fn set(edition: String, m: &yan_core::ast::Module, roots: &[&str]) {
    let hashes = yan_core::hash::hash_module(m);
    let roots = roots
        .iter()
        .filter_map(|r| hashes.iter().find(|h| h.key == *r))
        .map(|h| h.identity.to_string())
        .collect();
    yan_rt::tracewire::set_build(yan_rt::tracewire::Build { edition, roots });
}
