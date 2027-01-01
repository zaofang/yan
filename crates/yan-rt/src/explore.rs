//! Schedule exploration of a test that runs as native code (18.4, R304). The explorer is the
//! `yan test` that started the test's process: the scheduler of `par concurrent` asks it which task
//! runs next ([`crate::testhost`]), and a task yields before each synchronizing operation, as the
//! interpreter's tasks do (`yan_interp::explore`).

use std::sync::atomic::{AtomicU64, Ordering::SeqCst};

use crate::sched::{self, Park};

/// What the explorer said when the test started: that it explores nothing, that it chooses among
/// the tasks that can run, or that it has to hear of each step, which PCT counts.
pub const OFF: u64 = 0;
pub const ON: u64 = 1;
pub const EVERY_STEP: u64 = 2;

static MODE: AtomicU64 = AtomicU64::new(OFF);

#[cfg(unix)]
pub(crate) fn begin(mode: u64) {
    MODE.store(mode, SeqCst);
}

pub(crate) fn active() -> bool {
    MODE.load(SeqCst) != OFF
}

/// The park key of the lock flag at address 0. Channels count up from `1 << 61`, an atomic adds its
/// address to `1 << 62`, and actors count down from the top.
const LOCKS: usize = 3 << (usize::BITS - 3);
/// The park of a task that yielded, which can run on at once.
pub(crate) const YIELDED: Park = (false, LOCKS - 1);

/// Whether `p` is a wait for a lock, which the cancellation of the task does not end.
pub(crate) fn waits_for_lock(p: Option<Park>) -> bool {
    matches!(p, Some((false, k)) if (LOCKS..LOCKS + (1 << (usize::BITS - 4))).contains(&k))
}

/// The new block `block` has `tasks` tasks.
pub(crate) fn entered(block: u64, tasks: u64) {
    if active() {
        crate::testhost::tasks(block, tasks);
    }
}

/// The task of `block` to run among `runnable`, after `last`.
pub(crate) fn pick(block: u64, runnable: &[bool], last: Option<usize>) -> Option<usize> {
    let mut options = (0..runnable.len()).filter(|i| runnable[*i]);
    let first = options.next()?;
    if options.next().is_none() && MODE.load(SeqCst) != EVERY_STEP {
        return Some(first);
    }
    Some(crate::testhost::pick(block, runnable, last))
}

/// `explore(op, word, in_task)` of `RtFn::Explore`: 1 when it parked the task.
///
/// # Safety
/// For op 1, `word` is the address of a live lock flag.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_explore(op: u64, word: u64, in_task: u64) -> u64 {
    if !active() {
        return 0;
    }
    let in_task = in_task != 0;
    let park = match op {
        0 if sched::take_yielded() || crate::actor::in_message() => return 0,
        0 => YIELDED,
        1 => {
            let flag = std::ptr::with_exposed_provenance::<AtomicU64>(word as usize);
            // SAFETY: the caller's contract.
            if unsafe { &*flag }.load(SeqCst) == 0 {
                return 0;
            }
            if in_task && sched::forced() {
                crate::abi::panic_with("deadlock", &crate::panic_text::describe("deadlock", &[]).1);
            }
            (false, LOCKS + word as usize)
        }
        _ => {
            sched::progressed();
            return 0;
        }
    };
    u64::from(sched::park(park, in_task))
}
