//! The budgets of a metered run (10.4, R309, R487, R676), one representation for every engine
//! that enforces them: the interpreter, and the checked machine under `yan test --ub`.

#[allow(unused_imports)]
use crate::os::prelude::*;
/// Budgets: call depth, steps counted as executed calls and loop iterations, bytes allocated
/// above what the process held at the start (counted only under [`crate::heap::Counting`]), and
/// a wall-clock deadline. A run past one stops with the limit's name: `depth`, `steps`, `heap`
/// or `time`.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub depth: usize,
    pub steps: u64,
    pub heap: usize,
    pub deadline: Option<std::time::Instant>,
}

impl Limits {
    /// The deterministic budgets for compile-time evaluation (10.4).
    pub fn stage0() -> Self {
        Self {
            heap: 1 << 30,
            ..Self::default()
        }
    }

    /// The heap bytes left when the run's budget started with `base` bytes live.
    pub fn remaining_heap(self, base: usize) -> usize {
        self.heap
            .saturating_sub(crate::heap::live().saturating_sub(base))
    }

    /// Whether the deadline has passed.
    pub fn out_of_time(self) -> bool {
        self.deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
    }

    /// Each budget at the tighter of `self` and `host`; the earlier deadline.
    pub fn capped_by(self, host: Self) -> Self {
        Self {
            depth: self.depth.min(host.depth),
            steps: self.steps.min(host.steps),
            heap: self.heap.min(host.heap),
            deadline: match (self.deadline, host.deadline) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        }
    }
}

impl Default for Limits {
    fn default() -> Self {
        Limits {
            depth: 1_000,
            steps: 50_000_000,
            heap: usize::MAX,
            deadline: None,
        }
    }
}
