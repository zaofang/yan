//! A generic application in Yan Core lists its type arguments: Yan performs no inference (3), so
//! a call of a function of the module or of a std function with another number of type
//! arguments than the callee has type parameters, none included, is E202 at the call (25), and
//! its value arguments and result are then not checked against an instance it does not name
//! (#4600, #4581). Only Yan Core written by hand has one: the elaborator writes every type
//! argument.

use yan_core::ast::Call;

use crate::Cx;

impl Cx<'_, '_> {
    /// Whether `c`, a call of a callee with `takes` type parameters, gives that many type
    /// arguments; E202 at the call where it does not.
    pub(crate) fn targ_count(&mut self, c: &Call, takes: usize) -> bool {
        if c.targs.len() == takes {
            return true;
        }
        let what = c.path.join(".");
        let n = format!("{takes} type");
        let msg = yan_diag::message(
            "E202.takes_argument",
            &[
                ("what", &what),
                ("n", &n),
                ("else", if takes == 1 { "" } else { "s" }),
            ],
        );
        self.err("E202", c.span, msg);
        false
    }
}
