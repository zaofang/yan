//! The scheduling points of `yan test --explore` in native code (18.4, R304): a task yields before
//! each synchronizing operation, and waits for a lock that another task holds. A coroutine variant
//! carries a yield out of the functions that the task called, as it does any other wait.

use std::cell::Cell;

use super::*;

thread_local! {
    /// Set while a test is being lowered for the explorer.
    static EXPLORED: Cell<bool> = const { Cell::new(false) };
}

/// Runs `f` with a scheduling point before each synchronizing operation.
pub(super) fn in_explored<T>(f: impl FnOnce() -> T) -> T {
    let was = EXPLORED.replace(true);
    let r = f();
    EXPLORED.set(was);
    r
}

const YIELD: i128 = 0;
const LOCK: i128 = 1;
const UNLOCKED: i128 = 2;

impl Fn<'_, '_> {
    fn explore(&mut self, op: i128, word: Operand) {
        if EXPLORED.get() {
            self.blocking(RtFn::Explore, vec![Operand::Int(op), word]);
        }
    }

    /// Before the std operation `id`.
    pub(super) fn yield_before(&mut self, id: registry::Id) {
        if registry::synchronizes(id) {
            self.explore(YIELD, Operand::Int(0));
        }
    }

    /// Before the lock flag at `word` is taken by a task that waits for it.
    pub(super) fn wait_for_lock(&mut self, word: &Operand) {
        self.explore(LOCK, word.clone());
    }

    /// After the lock flag at `word` is cleared: a task that waits for it can go on.
    pub(super) fn lock_released(&mut self, word: &Operand) {
        self.explore(UNLOCKED, word.clone());
    }
}
