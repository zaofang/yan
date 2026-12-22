//! The budgets of a test's run on the machine (R309): the interpreter's [`Limits`], with its
//! semantics. Steps are calls and loop iterations: each call, tail call included, and each jump
//! to a block at or before the jumping one, which every cycle of the control flow graph takes at
//! least once. The depth is the calls open, the heap the bytes allocated past what was live when
//! the run started, and the deadline is read at the first step and every 4096th. A run past one
//! stops with [`Stop::Limit`] naming it, as the interpreter's does.

use yan_rt::limits::Limits;

use crate::{Machine, Stop};

/// The budget of one run: what is left of `limits`, which the run spends.
pub(crate) struct Budget<'l> {
    pub(crate) limits: &'l mut Limits,
    depth: usize,
    /// Steps taken in this run.
    steps: u64,
    /// Heap bytes live when the run started.
    base: usize,
}

impl<'l> Budget<'l> {
    pub(crate) fn new(limits: &'l mut Limits) -> Self {
        Budget {
            limits,
            depth: 0,
            steps: 0,
            base: yan_rt::heap::live(),
        }
    }
}

impl Machine<'_> {
    /// One step, under the budget if the run has one.
    pub(crate) fn step(&mut self) -> Result<(), Stop> {
        let Some(b) = self.budget.as_mut() else {
            return Ok(());
        };
        b.limits.steps = b.limits.steps.checked_sub(1).ok_or(Stop::Limit("steps"))?;
        b.steps += 1;
        if yan_rt::heap::live().saturating_sub(b.base) > b.limits.heap {
            return Err(Stop::Limit("heap"));
        }
        if (b.steps == 1 || b.steps % 4096 == 0) && b.limits.out_of_time() {
            return Err(Stop::Limit("time"));
        }
        Ok(())
    }

    /// A call opens; `Err` past the depth budget.
    pub(crate) fn deeper(&mut self) -> Result<(), Stop> {
        if let Some(b) = self.budget.as_mut() {
            if b.depth >= b.limits.depth {
                return Err(Stop::Limit("depth"));
            }
            b.depth += 1;
        }
        Ok(())
    }

    /// The call `deeper` opened has returned.
    pub(crate) fn shallower(&mut self) {
        if let Some(b) = self.budget.as_mut() {
            b.depth -= 1;
        }
    }
}
