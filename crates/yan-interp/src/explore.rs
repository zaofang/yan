//! Schedule exploration (18.4, R304): the scheduler `yan test --explore` binds for one run of a
//! test. At each decision of a `par concurrent` block where two or more tasks can run, it chooses
//! by its policy and records the choice. While it is bound a task also yields before each
//! synchronizing operation (an atomic, channel, `select` or `Mutex` operation, an actor send, or a
//! handler call or `@reentrant` retake taking an actor's state), so the explorer decides which
//! task performs it next: the scheduling points of CHESS (Musuvathi et al., OSDI 2008). Without it
//! nothing here runs, and tasks switch only where they block (R390).
//!
//! A run is a function of its choices: the rest of the test handler set is deterministic (7.3),
//! so replaying the choices of a run repeats it, which is what the depth-first search, the
//! shrinker and `.yan/found/` rely on.

use std::cell::RefCell;
use std::collections::HashMap;

use yan_rt::pct::Pct;

/// The park key of a task that yielded at a scheduling point: it stays runnable.
pub(crate) const YIELD_KEY: usize = 1 << (usize::BITS - 3);

/// How one run chooses among the tasks that can run.
pub enum Policy {
    /// Depth-first search (stateless model checking): at the n-th decision take `prefix[n]` when
    /// that task can run, else the first option. Past `bound` decisions the run goes on fairly
    /// without branching.
    Explore { prefix: Vec<u32>, bound: u32 },
    /// A uniform choice at each decision, from a SplitMix64 `state`: the random probes of the
    /// estimate (Knuth, "Estimating the efficiency of backtrack programs", 1975).
    Random { state: u64, bound: u32 },
    /// PCT (Burckhardt et al., ASPLOS 2010), the one scheduler `std.sim.pct` also builds (R999).
    /// Past `bound` decisions the run goes on fairly, as a spin loop would otherwise never yield
    /// to the lower-priority task it waits for.
    Pct { pct: Pct, bound: u32 },
}

/// One decision with more than one option: the task index chosen in its block, and the task
/// indices that could run, the default first (the task that ran last when it can still run,
/// else the lowest index), then the others in index order.
#[derive(Clone, Debug, PartialEq)]
pub struct Decision {
    pub chosen: u32,
    pub options: Vec<u32>,
    /// Whether the default is the task that ran last, which could go on.
    pub continuing: bool,
}

impl Decision {
    /// Whether the run preempted the task that ran last while it could go on (the preemptions
    /// that iterative context bounding counts, Musuvathi and Qadeer, PLDI 2007).
    pub fn switched(&self) -> bool {
        self.continuing && self.options.first() != Some(&self.chosen)
    }
}

/// What a run chose.
#[derive(Default)]
pub struct Schedule {
    pub decisions: Vec<Decision>,
    /// Whether the run went past its bound, so the decisions after it were not explored.
    pub cut: bool,
}

struct Run {
    policy: Policy,
    taken: Vec<Decision>,
    cut: bool,
    /// The task about to run resumes a park, so the operation it parked at runs without
    /// yielding again: the resumption was the decision.
    resumed: bool,
}

thread_local! {
    static RUN: RefCell<Option<Run>> = const { RefCell::new(None) };
}

/// The explorer of one run that is another process: native code asks it what the interpreter's
/// `par concurrent` asks [`pick`].
pub struct Explorer {
    run: Run,
    /// The PCT priorities of the tasks of each block, by its handle.
    priorities: HashMap<u64, Vec<i64>>,
}

impl Explorer {
    pub fn new(policy: Policy) -> Explorer {
        Explorer {
            run: Run::new(policy),
            priorities: HashMap::new(),
        }
    }

    /// Whether the policy counts the steps at which one task alone can run.
    pub fn every_step(&self) -> bool {
        matches!(self.run.policy, Policy::Pct { .. })
    }

    /// Block `block` began with `tasks` tasks.
    pub fn entered(&mut self, block: u64, tasks: usize) {
        let given = self.run.priorities(tasks);
        let given = given.unwrap_or_else(|| vec![0; tasks]);
        self.priorities.insert(block, given);
    }

    /// The task of `block` to run, as [`pick`]; `None` also when `block` has not as many tasks.
    pub fn pick(&mut self, block: u64, runnable: &[bool], last: Option<usize>) -> Option<usize> {
        let priorities = self.priorities.get_mut(&block)?;
        if priorities.len() != runnable.len() {
            return None;
        }
        self.run.pick(priorities, runnable, last)
    }

    pub fn schedule(self) -> Schedule {
        self.run.schedule()
    }
}

/// Bind `policy` for the run that follows on this thread, or nothing.
pub(crate) fn begin(policy: Option<Policy>) {
    RUN.with(|r| {
        *r.borrow_mut() = policy.map(Run::new);
    });
}

/// The choices of the run and unbind its policy.
pub(crate) fn take() -> Schedule {
    RUN.with(|r| match r.borrow_mut().take() {
        Some(run) => run.schedule(),
        None => Schedule::default(),
    })
}

pub(crate) fn active() -> bool {
    RUN.with(|r| r.borrow().is_some())
}

/// The PCT priorities of `n` new tasks, when the policy is PCT.
pub(crate) fn priorities(n: usize) -> Option<Vec<i64>> {
    RUN.with(|r| r.borrow_mut().as_mut()?.priorities(n))
}

/// The task about to run resumes a park (`true`) or starts (`false`).
pub(crate) fn resuming(parked: bool) {
    RUN.with(|r| {
        if let Some(run) = r.borrow_mut().as_mut() {
            run.resumed = parked;
        }
    });
}

/// Whether the running task yields at the synchronizing operation it is about to perform.
pub(crate) fn yield_here() -> bool {
    RUN.with(|r| match r.borrow_mut().as_mut() {
        Some(run) => !std::mem::take(&mut run.resumed),
        None => false,
    })
}

/// The task to run among `runnable`, `last` the one that ran last in the block, under the bound
/// policy; `None` when no policy is bound. PCT reads and demotes `prios`.
pub(crate) fn pick(
    prios: &mut [i64],
    runnable: &[bool],
    last: Option<usize>,
) -> Option<Option<usize>> {
    RUN.with(|r| Some(r.borrow_mut().as_mut()?.pick(prios, runnable, last)))
}

/// The default first, then the other runnable tasks in index order.
fn options(runnable: &[bool], last: Option<usize>) -> Vec<u32> {
    let first = last
        .filter(|&l| runnable.get(l) == Some(&true))
        .or_else(|| runnable.iter().position(|r| *r));
    let mut out: Vec<u32> = first.into_iter().map(|i| i as u32).collect();
    out.extend(
        (0..runnable.len())
            .filter(|&i| runnable[i] && Some(i) != first)
            .map(|i| i as u32),
    );
    out
}

/// Round robin from the task after `last`: every task that stays runnable runs again within one
/// round, so a spin loop past the bound ends once the task it waits for has run (fair stateless
/// model checking, Musuvathi and Qadeer, PLDI 2008).
fn fair(runnable: &[bool], last: Option<usize>) -> Option<usize> {
    let n = runnable.len();
    let from = last.map_or(0, |l| l + 1);
    (0..n).map(|k| (from + k) % n).find(|&i| runnable[i])
}

/// SplitMix64.
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

impl Run {
    fn new(policy: Policy) -> Run {
        Run {
            policy,
            taken: Vec::new(),
            cut: false,
            resumed: false,
        }
    }

    fn schedule(self) -> Schedule {
        Schedule {
            decisions: self.taken,
            cut: self.cut,
        }
    }

    fn priorities(&mut self, n: usize) -> Option<Vec<i64>> {
        match &mut self.policy {
            Policy::Pct { pct, .. } => Some(pct.priorities(n)),
            _ => None,
        }
    }

    fn pick(&mut self, prios: &mut [i64], runnable: &[bool], last: Option<usize>) -> Option<usize> {
        let options = options(runnable, last);
        let bound = match &self.policy {
            Policy::Explore { bound, .. }
            | Policy::Random { bound, .. }
            | Policy::Pct { bound, .. } => *bound as usize,
        };
        if options.len() > 1 && self.taken.len() >= bound {
            self.cut = true;
            return fair(runnable, last);
        }
        let n = self.taken.len();
        let chosen = match &mut self.policy {
            // PCT counts every step, as `std.sim.pct` does (R999).
            Policy::Pct { pct, .. } => pct.pick(prios, runnable)? as u32,
            _ if options.len() < 2 => return options.first().map(|i| *i as usize),
            Policy::Explore { prefix, .. } => prefix
                .get(n)
                .copied()
                .filter(|c| options.contains(c))
                .unwrap_or(options[0]),
            Policy::Random { state, .. } => options[(next(state) % options.len() as u64) as usize],
        };
        if options.len() > 1 {
            let continuing = last.is_some_and(|l| options[0] as usize == l);
            self.taken.push(Decision {
                chosen,
                options,
                continuing,
            });
        }
        Some(chosen as usize)
    }
}

#[cfg(test)]
mod tests {
    use super::{fair, options};

    #[test]
    fn the_task_that_ran_last_is_the_default() {
        assert_eq!(options(&[true, true, true], Some(1)), vec![1, 0, 2]);
        assert_eq!(options(&[true, false, true], Some(1)), vec![0, 2]);
        assert_eq!(options(&[false, true, true], None), vec![1, 2]);
    }

    #[test]
    fn fair_picks_the_next_runnable_task_round_robin() {
        assert_eq!(fair(&[true, true, true], Some(0)), Some(1));
        assert_eq!(fair(&[true, false, true], Some(2)), Some(0));
        assert_eq!(fair(&[false, false], Some(0)), None);
    }
}
