//! The foreign libraries a dependency brings (R1031, R1064, #4678). A dependency's `ffi/` modules
//! are never visible to a dependent, so a function copied from the dependency that declares
//! `uses c` for its library `c` reaches the dependent with no extern block of `c`. The linker is
//! told each dependency's libraries, those of its foreign set (R1034, [`crate::foreign`], the one
//! producer of that fact) and of every package in its normal-dependency closure, whose libraries
//! are its capabilities too (R1031), so it can tell a library's capability from a name that means
//! no capability.

use std::collections::HashSet;
use std::path::Path;

use crate::{Package, dependency_roots_in};

/// The `lib` names of the foreign sets of `dep` and of the packages in its normal-dependency
/// closure in the workspace at `ws`, each once.
pub(crate) fn of(packages: &[Package], ws: &Path, dep: &Package) -> Vec<String> {
    let mut reached: HashSet<&Path> = HashSet::from([dep.root.as_path()]);
    let mut work = vec![dep];
    let mut out: Vec<String> = Vec::new();
    while let Some(p) = work.pop() {
        for lib in &p.foreign.libs {
            if !out.contains(&lib.name) {
                out.push(lib.name.clone());
            }
        }
        for (d, found) in dependency_roots_in(packages, ws, p) {
            if let Some(r) = found.filter(|_| d.kind == yan_elab::DepKind::Normal)
                && reached.insert(&r.root)
            {
                work.push(r);
            }
        }
    }
    out
}
