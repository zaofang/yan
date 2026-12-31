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
    /// A body whose handler is written in Yan: an exit through it frees the block that holds the
    /// handler's words. The handler itself is a local of the body, which the drop pass drops.
    Handler(Operand),
    /// A `with alloc` body: an exit through it ends the binding (`heap.rs`).
    Heap,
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

    /// Drop the handlers held by the scopes from index `from` on, free the blocks of those written
    /// in Yan and end the bindings of `alloc`, innermost first, for an exit that leaves them; each stays on the stack for the paths that do not.
    pub(super) fn drop_held(&mut self, from: usize) {
        for k in (from..self.scopes.len()).rev() {
            match &self.scopes[k] {
                Scope::Held(v, s) => {
                    let (v, s) = (v.clone(), s.clone());
                    self.glue(&s, &v);
                }
                Scope::Handler(block) => {
                    let block = block.clone();
                    self.free(RtFn::EnvFree, block);
                }
                Scope::Heap => self.unbind_heap(),
                Scope::Loop { .. } | Scope::Deadline | Scope::Jps { .. } => {}
            }
        }
    }
}
