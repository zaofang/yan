//! What raise needs from std for one module (R559, R1498; #4188).
//!
//! A module that declares a type by a std type's name holds std's as its copy
//! `std.<module>.<name>` and keeps the bare name for its own (`yan_core::std_origin`). Raise
//! leaves std's items out by their names, so in Yan Core with no name table, as hand-written
//! Yan Core is, a bare std name is the module's own where the module declares a copy of it:
//! raise keeps it, and the Yan Agent it prints elaborates back to the same Yan Core.

use std::collections::HashSet;

use yan_core::ast as y;
use yan_hir::raise::{Std, StdParam};

use super::StdInfo;

/// [`StdInfo`] for module `m`: a bare std name that `m` declares a copy of is not std's.
pub struct StdWithin {
    copied: HashSet<String>,
}

impl StdInfo {
    /// [`StdInfo`] for module `m` ([`StdWithin`]).
    pub fn within(&self, m: &y::Module) -> StdWithin {
        let paths = m.items.iter().filter_map(|it| match &it.kind {
            y::ItemKind::Record(r) => Some(&r.path),
            y::ItemKind::Sum(s) => Some(&s.path),
            _ => None,
        });
        let copied = paths
            .filter_map(|p| yan_core::std_origin::copy(p).map(str::to_owned))
            .collect();
        StdWithin { copied }
    }
}

impl Std for StdWithin {
    fn inserted(&self, path: &str) -> bool {
        StdInfo.inserted(path) && !self.copied.contains(path)
    }

    fn type_module(&self, name: &str) -> Option<String> {
        StdInfo.type_module(name)
    }

    fn params(&self, path: &str) -> Option<Vec<StdParam>> {
        StdInfo.params(path)
    }

    fn returns_value(&self, path: &str) -> bool {
        StdInfo.returns_value(path)
    }

    fn bounds(&self, path: &str) -> Vec<Vec<String>> {
        StdInfo.bounds(path)
    }
}
