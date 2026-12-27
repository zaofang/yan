//! The closure check at resolution and for a locked build (RFC 0079 D3); the check itself is
//! `yan_db::closure`, shared with the compiler's graph diagnostics.

use yan_db::closure::{Node, duplicates, violations};
pub(crate) use yan_db::closure::{deps_of, entry, from_package, reach};
use yan_diag::Diagnostic;

use crate::lock::fail;

/// E345 when two packages hold one name and major (RFC 0176 D1).
pub(crate) fn check_identity(nodes: &[Node]) -> Result<(), Box<Diagnostic>> {
    match duplicates(nodes).into_iter().next() {
        Some((i, _)) => {
            let (name, major) = nodes[i].key.clone().unwrap_or_default();
            let message =
                yan_diag::message("E345.resolution", &[("name", &name), ("major", &major)]);
            Err(fail("E345", message))
        }
        None => Ok(()),
    }
}

/// E345, then E314.
pub(crate) fn check(nodes: &[Node]) -> Result<(), Box<Diagnostic>> {
    check_identity(nodes)?;
    match violations(nodes).into_iter().next() {
        Some((_, message)) => Err(fail("E314", message)),
        None => Ok(()),
    }
}
