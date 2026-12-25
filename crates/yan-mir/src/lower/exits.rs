//! Leaving lexical scopes early: what a `ret`, `break`, `continue` or `jump` passes through on
//! its way out, and what each scope needs done before control leaves it.

use super::*;

pub(super) enum Scope {
    Loop {
        label: String,
        head: BlockId,
        exit: BlockId,
    },
    /// A `with deadline` body, left by `break` or `continue` through it.
    Deadline,
    /// A block that declares join points. A jump from its statement `at` sets `cont` to `at`,
    /// and the end of a join point's body resumes after that statement.
    Jps {
        jps: Vec<(String, BlockId, Vec<Local>, Vec<Shape>)>,
        cont: Local,
        at: Option<i128>,
        /// The statements a jump set `cont` to: only these resume through the switch.
        used: Vec<i128>,
    },
    /// A `with proc` body whose handler, the `fake_proc` dict, the `with` owns: an exit through
    /// it drops the dict, as the end of the body does (#4068).
    Held(Vec<Operand>, Shape),
}

impl Fn<'_, '_> {
    /// Return `v` with the final `inout` slots.
    pub(super) fn ret(&mut self, mut v: Vec<Operand>) {
        self.drop_held(0);
        v.extend(self.inout.iter().map(|l| Operand::Local(*l)));
        self.end_costs();
        self.end_sups();
        self.end_deadlines();
        self.end(Term::Return(v));
    }

    /// Drop the handlers held by the scopes from index `from` on, innermost first, for an exit
    /// that leaves them; each stays on the stack for the paths that do not.
    pub(super) fn drop_held(&mut self, from: usize) {
        let held: Vec<(Vec<Operand>, Shape)> = self.scopes[from..]
            .iter()
            .rev()
            .filter_map(|s| match s {
                Scope::Held(v, s) => Some((v.clone(), s.clone())),
                _ => None,
            })
            .collect();
        for (v, s) in held {
            self.glue(&s, &v);
        }
    }
}
