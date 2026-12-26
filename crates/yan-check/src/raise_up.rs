//! A raise with nowhere to go (8.1, R1543, RFC 0222 D1). A `?` or a `fail` in a body that cannot
//! fail is E310 at the raise. The failure a body raises into is `Cx::fail`: the function's
//! `fail`, or a closure's as [`yan_core::failing::body_fail`] reads it (R1544), so a
//! fail-transparent closure in a function without `fail` is E310 where it raises, as in Yan
//! Agent (4.6), and never reaches E426.

use super::Cx;
use yan_diag::Span;

impl Cx<'_, '_> {
    /// A `?` at `at` passes `raised` (its type text, when known) up, or a `fail` statement
    /// raises it when `stmt`: E310 when the body cannot fail. True when it was reported.
    pub(crate) fn raise_up(&mut self, raised: Option<&str>, at: Span, stmt: bool) -> bool {
        if self.fail.is_some() {
            return false;
        }
        let item = self.def.path.join(".");
        let msg = match (stmt, raised) {
            (false, Some(e)) => yan_diag::message("E310", &[("e", e), ("item", &item)]),
            (false, None) => yan_diag::message("E310.cannot_fail", &[("item", &item)]),
            (true, Some(e)) => yan_diag::message("E310.fail_up", &[("e", e), ("item", &item)]),
            (true, None) => yan_diag::message("E310.fail_cannot_fail", &[("item", &item)]),
        };
        self.err("E310", at, msg);
        true
    }
}
