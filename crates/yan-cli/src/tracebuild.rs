//! The build a run's trace names in its header (7.6, R305): the package edition (20.4) and the
//! identity hashes (3.6, R348) of the run's root items. A driver names it once per run, before
//! the run starts (`yan run`, `yan debug`, each test of `yan test`, and the MCP tools that run
//! code); both backends read it from `yan_rt::tracewire`. An executable of `yan build` names its
//! own ([`yan_mir::Program::name_build`]).

use std::path::Path;

use yan_core::hash::Hashed;
use yan_db::{Database, SourceFile};
use yan_rt::tracewire::Build;

/// The edition `file` is written in; a file no manifest covers is in the edition in progress.
pub(crate) fn edition(db: &mut Database, file: &Path) -> String {
    match db.open(file) {
        Ok(f) => edition_of(db, f),
        Err(_) => yan_rt::tracewire::NEXT_EDITION.to_owned(),
    }
}

/// The edition of the loaded file `f`, as [`edition`] reads it.
pub(crate) fn edition_of(db: &Database, f: SourceFile) -> String {
    yan_db::edition(db, f).unwrap_or_else(|| yan_rt::tracewire::NEXT_EDITION.to_owned())
}

/// The build of the run of `roots`, among `hashes`, which are the checked module's as `yan hash`
/// hashes it.
pub(crate) fn build(edition: String, hashes: &[Hashed], roots: &[&str]) -> Build {
    let roots = roots
        .iter()
        .filter_map(|r| hashes.iter().find(|h| h.key == *r))
        .map(|h| h.identity.to_string())
        .collect();
    Build { edition, roots }
}

/// Names the build of the run of `roots` in `m`, which is the checked module.
pub(crate) fn set(
    edition: String,
    m: &yan_core::ast::Module,
    roots: &[&str],
) -> Result<(), String> {
    let hashes = yan_core::hash::hash_module(m).map_err(|e| e.to_string())?;
    yan_rt::tracewire::set_build(build(edition, &hashes, roots));
    Ok(())
}
