//! The files an edit of one module can break (18.3 rule 5).

use std::path::{Path, PathBuf};

use crate::{Db, Package, PackageGraph, dependency_roots, for_target, graph, owner};

/// The other files `yan check` reads of the package that holds the module at `path`, and of each
/// package of its workspace that depends on it, directly or through another: every file whose
/// check can read the module. None for a file outside a package, which no other file can name.
pub fn dependents(db: &dyn Db, path: &Path) -> Vec<PathBuf> {
    let packages = PackageGraph::get(db).packages(db);
    let Some(own) = owner(packages, path) else {
        return Vec::new();
    };
    let sources: Vec<&Package> = graph::workspace(packages, &own.workspace)
        .into_iter()
        .filter(|p| p.role != graph::Role::Locked)
        .collect();
    let mut hit = vec![own];
    let mut next = 0;
    while let Some(&p) = hit.get(next) {
        next += 1;
        for &q in &sources {
            let names = || {
                let deps = dependency_roots(packages, q);
                deps.iter()
                    .any(|(_, d)| d.is_some_and(|d| d.root == p.root))
            };
            if !hit.iter().any(|h| h.root == q.root) && names() {
                hit.push(q);
            }
        }
    }
    hit.iter()
        .flat_map(|p| {
            let below = |m: &crate::layout::Module| Some(m.file.strip_prefix(&p.root).ok()?.into());
            let files = for_target(p.modules.iter().filter_map(below).collect());
            files.into_iter().map(|f| p.root.join(f))
        })
        .filter(|f| !graph::same_dir(f, path))
        .collect()
}
