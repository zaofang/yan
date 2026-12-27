//! The marker capabilities of Yan Core (7.1): a call that depends on other tasks needs `nondet`
//! in scope (6.5, 7.7, E709), and a `shield` block needs `shield` (9.4, R812, E301). Neither is
//! passed as a `cap` argument, so the scope is checked where the call or the block is. A closure's
//! body is checked in the scope it is made in, whose `nondet` it captures when its body runs such
//! a call (7.2, R1025). The surfaces report both before Yan Core exists, so for them these checks
//! find nothing the elaborator did not stop at; the list of calls is `yan_core::nondet`'s.

use super::{Cx, Kind};
use yan_core::ast::Call;
use yan_core::nondet::{Site, site};
use yan_diag::Span;

impl Cx<'_, '_> {
    /// E709 at `c` when it depends on other tasks and the scope holds no `nondet` (6.5).
    pub(super) fn task_dependent(&mut self, c: &Call) {
        let Some(s) = site(c) else {
            return;
        };
        if self.has_nondet() {
            return;
        }
        let msg = match s {
            Site::Op(m) => yan_diag::message("E709.depends_other_tasks", &[("m", m)]),
            Site::Select => yan_diag::message("E709.select_depends_other", &[]),
            Site::Policy(p) => yan_diag::message("E709", &[("code", p)]),
        };
        self.err("E709", c.span, msg);
    }

    /// E301 at a `shield` block opened where the scope holds no `shield` (9.4, R812).
    pub(super) fn opens_shield(&mut self, at: Span) {
        if self.env.get("shield").is_some_and(|b| b.kind == Kind::Cap) {
            return;
        }
        let msg = yan_diag::message("E301.opens_shield_declare", &[("item", &self.item)]);
        self.err("E301", at, msg);
    }
}
