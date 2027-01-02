//! The cooperative scheduler of `par concurrent` in native code (RFC 0043 D2), a port of the
//! interpreter's `run_tasks`: a task that parks yields to the lowest-index task that can
//! progress, and a task is retried only after some channel progress since it parked (R390).
//! Every task parked is a global deadlock (R396). A task that leaves the function cancels the
//! others, whose blocking operations then fail `Cancelled` until they end (9.4, R394).

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cell::RefCell;

use crate::bound::Bound;
use crate::held::{Chain, Held, Hold};

/// A park: (is a receive, channel).
pub(crate) type Park = (bool, usize);

/// The park of a task whose nested `par concurrent` yielded: every task in it is parked.
const NESTED: Park = (false, usize::MAX);

#[derive(Default)]
struct Task {
    done: bool,
    park: Option<Park>,
    seen: Option<u64>,
    /// The monotonic reading a parked `select` waits for, if it has a timer arm.
    timer: Option<i128>,
    /// The PCT priority (R999); unused without a `pct` scheduler.
    prio: i64,
    /// The deadline scopes the task has open while it is not running.
    deadlines: crate::deadline::Stack,
    /// The handler of `alloc` that is bound in the task, while it is not running (RFC 0249 D4).
    heap: Bound,
    /// What the plain `par` blocks the task has open hold while it is not running (R1515).
    hold: Hold,
}

struct Block {
    tasks: Vec<Task>,
    running: Option<usize>,
    /// The task that ran last since the block was last entered, for the explorer.
    last: Option<usize>,
    /// The block runs in a task that can suspend, so it may yield instead of forcing.
    can_yield: bool,
    /// The block whose task was running when this one began.
    parent: Option<usize>,
    /// The task of `parent` that was running when this block began.
    parent_task: Option<usize>,
    cancelled: bool,
    /// The block's `std.scope` id.
    scope: u64,
    /// The deadline scopes and the handler of `alloc` of the enclosing task, restored when the
    /// block returns to it.
    outer: crate::deadline::Stack,
    outer_heap: Bound,
    /// The kept exit: its task and kind (0 returned, 1 failed, 2 failed `Cancelled`).
    kept: Option<(usize, u64)>,
}

impl Block {
    /// The enclosing task runs again.
    fn back(&self) {
        crate::deadline::install(self.outer.clone());
        crate::bound::replace(self.outer_heap.clone());
    }
}

#[derive(Default)]
struct State {
    /// Set by `ParExitKind` for the exit that follows.
    exit_kind: u64,
    /// The `par concurrent` blocks entered and not left, by handle. A block that yielded
    /// stays while its enclosing task runs others.
    blocks: Vec<Option<Block>>,
    /// Counts channel progress: a transfer, or a task starting to wait for a receive.
    progress: u64,
    /// The channels tasks are parked receiving on, once per task.
    waiting_recv: Vec<usize>,
    /// Set by a blocking operation that parked.
    park: Option<Park>,
    /// Set with `park` by a `select` that has a timer arm: its earliest reading.
    park_timer: Option<i128>,
    /// The block whose tasks are all parked and that runs one anyway: blocking operations
    /// cannot park, and blocks nested in that task cannot yield.
    force: Option<usize>,
    /// The block whose task is running.
    cur: Option<usize>,
    /// The running task parked at a yield to the explorer, and goes on from it.
    yielded: bool,
    /// The PCT scheduler last built, which chooses the next task (R999).
    pct: Option<crate::pct::Pct>,
}

crate::os::per_thread! {
    static STATE: RefCell<State> = RefCell::default();
}

fn with<T>(f: impl FnOnce(&mut State) -> T) -> T {
    STATE.with(|s| f(&mut s.borrow_mut()))
}

fn unwait(st: &mut State, c: usize) -> bool {
    match st.waiting_recv.iter().position(|w| *w == c) {
        Some(k) => {
            st.waiting_recv.swap_remove(k);
            true
        }
        None => false,
    }
}

/// Block `h`. An internal invariant, so a dead handle is a Rust panic and never a Yan failure:
/// lowered code passes only the handle of a block it entered and has not left, and every
/// failure inside a block leaves it through `yan_rt_par_end`, or ends the run (a panic, or the
/// checked interpreter's `Stop`) before any later call (#4232).
fn block(st: &mut State, h: u64) -> &mut Block {
    st.blocks[h as usize].as_mut().expect("a live par block")
}

/// A task of a block nested in task `i` of block `h`, at any depth, holds `level` in a shield.
fn nested_held(st: &State, h: usize, i: usize, level: usize) -> bool {
    let holds = |t: &Task| !t.done && t.deadlines.iter().any(|e| e.1 >= level);
    let out = |b: &Block| st.blocks.get(b.parent?)?.as_ref();
    let inside = |b: &Block| {
        let mut b = Some(b);
        while let Some(at) = b {
            if at.parent == Some(h) && at.parent_task == Some(i) {
                return true;
            }
            b = out(at);
        }
        false
    };
    let mut blocks = st.blocks.iter().flatten();
    blocks.any(|b| b.tasks.iter().any(holds) && inside(b))
}

#[cfg(feature = "hosted")]
/// A `pct` scheduler is bound: plain `par` stays inline so its order is the handler's.
pub(crate) fn pct_bound() -> bool {
    with(|st| st.pct.is_some())
}

/// Whether the running task goes on from a yield to the explorer, which happens once.
#[cfg(feature = "hosted")]
pub(crate) fn take_yielded() -> bool {
    with(|st| core::mem::take(&mut st.yielded))
}

pub(crate) fn progressed() {
    with(|st| st.progress += 1);
}

/// At a cancellation point: [`crate::chan::CANCELLED`] when the running task is cancelled (its
/// block or one around it is, or the grace of a drain around it has passed), or
/// [`crate::chan::SHUTDOWN`] when it outlived a drain's cancel grace too
/// ([`crate::scope::cancel_point`]).
///
/// Counted as a poll of `op`, for a trace file ([`crate::waits`]).
pub(crate) fn cancellation(op: crate::waits::Op, in_task: bool) -> Option<u64> {
    let poll = crate::waits::poll(op);
    if !in_task {
        return None;
    }
    if crate::waits::replaying() {
        if let Some(end) = crate::waits::taken(op, Some(poll)) {
            return crate::waits::status(end);
        }
    } else if let Some(s) = crate::scope::cancel_point() {
        return Some(crate::waits::failed(op, s));
    }
    left().then_some(crate::chan::CANCELLED)
}

/// The `std.scope` id of the block whose task is running; the root's outside every block.
pub(crate) fn scope() -> u64 {
    with(|st| {
        st.cur
            .map_or(crate::scope::ROOT, |h| block(st, h as u64).scope)
    })
}

/// The count of `par` blocks the running task is inside.
pub(crate) fn depth() -> usize {
    with(|st| {
        let mut n = 0;
        let mut at = st.cur;
        while let Some(h) = at {
            n += 1;
            at = st.blocks[h].as_ref().expect("a live par block").parent;
        }
        n
    })
}

pub(crate) fn waiting(c: usize) -> usize {
    with(|st| st.waiting_recv.iter().filter(|w| **w == c).count())
}

/// The running task's path (R398): the index of the running task of each block from the
/// outermost in.
pub(crate) fn path() -> Vec<usize> {
    with(|st| path_to(st, st.cur))
}

/// The path of the running task of block `at`.
fn path_to(st: &State, mut at: Option<usize>) -> Vec<usize> {
    let mut p = Vec::new();
    while let Some(h) = at {
        let b = st.blocks[h].as_ref().expect("a live par block");
        p.extend(b.running);
        at = b.parent;
    }
    p.reverse();
    p
}

/// The running task is cancelled: a task left a `par concurrent` block around it, and no shield
/// holds that.
pub(crate) fn left() -> bool {
    let held = crate::deadline::floor();
    with(|st| {
        let mut chain = Vec::new();
        let mut at = st.cur;
        while let Some(h) = at {
            let b = st.blocks[h].as_ref().expect("a live par block");
            chain.push(b.cancelled);
            at = b.parent;
        }
        // The blocks a shield held when it opened are the outermost `held` of the chain.
        chain.iter().rev().skip(held).any(|c| *c)
    })
}

/// A block runs a task although every task is parked.
pub(crate) fn forced() -> bool {
    with(|st| st.force.is_some())
}

/// No `par concurrent` block is running.
pub(crate) fn idle() -> bool {
    with(|st| st.blocks.iter().all(Option::is_none))
}

/// Park the running task on `p`; false when it cannot park (outside a task, or forced).
pub(crate) fn park(p: Park, in_task: bool) -> bool {
    park_until(p, None, in_task)
}

/// As [`park`], also waking at monotonic reading `timer`.
pub(crate) fn park_until(p: Park, timer: Option<i128>, in_task: bool) -> bool {
    with(|st| {
        if !in_task || st.force.is_some() || st.blocks.iter().all(Option::is_none) {
            return false;
        }
        st.park = Some(p);
        st.park_timer = timer;
        true
    })
}

/// Enter a `par concurrent` of `n` tasks; its handle. `can_yield` (nonzero) when it runs in a
/// task that can suspend.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_par_begin(n: u64, can_yield: u64) -> u64 {
    let scope = crate::scope::open(false);
    let h = with(|st| {
        let prios = match st.pct.as_mut() {
            Some(p) => p.priorities(n as usize),
            None => vec![0; n as usize],
        };
        let outer = crate::deadline::snapshot();
        // A task's inherited deadline stands for the block, so the block is its innermost scope.
        let inherited: crate::deadline::Stack = outer
            .last()
            .map(|e| (e.0, e.1, e.2, scope))
            .into_iter()
            .collect();
        let outer_heap = crate::bound::current();
        let heap = crate::bound::inherited();
        let b = Block {
            tasks: prios
                .into_iter()
                .map(|prio| Task {
                    prio,
                    deadlines: inherited.clone(),
                    heap: heap.clone(),
                    ..Task::default()
                })
                .collect(),
            outer,
            outer_heap,
            running: None,
            last: None,
            can_yield: can_yield != 0,
            parent: st.cur,
            parent_task: st.cur.and_then(|c| block(st, c as u64).running),
            cancelled: false,
            scope,
            kept: None,
        };
        match st.blocks.iter().position(Option::is_none) {
            Some(h) => {
                st.blocks[h] = Some(b);
                h as u64
            }
            None => {
                st.blocks.push(Some(b));
                st.blocks.len() as u64 - 1
            }
        }
    });
    #[cfg(feature = "hosted")]
    crate::explore::entered(h, n);
    h
}

/// The running task of block `h` ended its branch. Only that task calls it, after
/// [`yan_rt_par_next`] chose it, so the block has a running task (an internal invariant).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_par_task_end(h: u64) {
    with(|st| {
        let b = block(st, h);
        let i = b.running.expect("a running task");
        b.tasks[i].done = true;
    });
}

/// The task about to leave the function failed (1) or failed `Cancelled` (2).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_par_exit_kind(kind: u64) {
    with(|st| st.exit_kind = kind);
}

/// The running task of block `h` leaves the function: it ends and cancels the others. 1 if
/// its result is the one the block returns: the first exit, or a failure that is not
/// `Cancelled` with a lower index than the failure kept (R394); 0 otherwise. As for
/// [`yan_rt_par_task_end`], the block has a running task.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_par_cancel(h: u64) -> u64 {
    with(|st| {
        let kind = core::mem::take(&mut st.exit_kind);
        let b = block(st, h);
        let i = b.running.expect("a running task");
        b.tasks[i].done = true;
        b.cancelled = true;
        let keep = match b.kept {
            None => true,
            Some((j, k)) => kind == 1 && (k != 1 || i < j),
        };
        if keep {
            b.kept = Some((i, kind));
        }
        u64::from(keep)
    })
}

/// Account for the step of block `h` that just ended, then the task to run next: the task
/// count when every task is done, one past it when every task is parked and the block yields
/// to its enclosing task, or two past it to run an idle actor's message first.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_par_next(h: u64) -> u64 {
    let (i, held) = crate::held::with_chain(|c| next_with(h, c));
    crate::held::write_out(held);
    i
}

/// [`yan_rt_par_next`] for an engine whose hold contexts are `chain`: the task that ran keeps its
/// context, or ends it when it is done, and the task chosen runs with its own, so each task's
/// writes go out at once or are held by its own open blocks (9.2, R1515). What a task that is
/// done still held, to write.
pub fn next_with(h: u64, chain: &mut Chain) -> (u64, Held) {
    let mut held = Held::new();
    with(|st| {
        let b = block(st, h);
        if let Some(i) = b.running {
            let context = chain.leave();
            if b.tasks[i].done {
                held = chain.finish(context, false);
            } else {
                b.tasks[i].hold = context;
            }
        }
    });
    let i = next(h);
    with(|st| {
        let b = block(st, h);
        if b.running == Some(i as usize) {
            chain.enter(core::mem::take(&mut b.tasks[i as usize].hold));
        }
    });
    (i, held)
}

/// Block `h` stops because the run, or the frame that began it, stopped: the contexts of its
/// tasks end in task order, the running task's taken from `chain`, as the interpreter ends them
/// (R1515). What is now to be written, and nothing after an overflow.
pub fn stop_block(h: u64, chain: &mut Chain, overflowed: bool) -> Held {
    let contexts: Vec<Hold> = with(|st| {
        let Some(b) = st.blocks.get_mut(h as usize).and_then(Option::as_mut) else {
            return Vec::new();
        };
        let running = b.running.take();
        (b.tasks.iter_mut().enumerate())
            .map(|(i, t)| match running == Some(i) {
                true => chain.leave(),
                false => core::mem::take(&mut t.hold),
            })
            .collect()
    });
    let mut out = Held::new();
    for context in contexts {
        for (to, b) in chain.finish(context, overflowed) {
            crate::held::push(&mut out, to, &b);
        }
    }
    out
}

/// A panic ends the run of native code: every open block stops, innermost first
/// ([`stop_block`]). Nothing when the panic came from inside the scheduler.
pub(crate) fn stop_all(chain: &mut Chain) -> Held {
    let open = STATE
        .try_with(|s| {
            s.try_borrow().map_or_else(
                |_| Vec::new(),
                |st| {
                    let mut open = Vec::new();
                    let mut at = st.cur;
                    while let Some(h) = at {
                        open.push(h as u64);
                        at = st.blocks[h].as_ref().and_then(|b| b.parent);
                    }
                    open
                },
            )
        })
        .unwrap_or_default();
    let mut out = Held::new();
    for h in open {
        for (to, b) in stop_block(h, chain, false) {
            crate::held::push(&mut out, to, &b);
        }
    }
    out
}

#[cfg(feature = "hosted")]
use hosted::*;
#[cfg(feature = "hosted")]
mod hosted {
    pub(super) use crate::explore::{active as explored, pick, waits_for_lock};

    pub(super) fn is_yield(p: super::Park) -> bool {
        p == crate::explore::YIELDED
    }
}

/// A program without an operating system has no test to explore.
#[cfg(not(feature = "hosted"))]
use bare::*;
#[cfg(not(feature = "hosted"))]
mod bare {
    use super::Park;

    pub(super) fn explored() -> bool {
        false
    }
    pub(super) fn pick(_: u64, _: &[bool], _: Option<usize>) -> Option<usize> {
        None
    }
    pub(super) fn waits_for_lock(_: Option<Park>) -> bool {
        false
    }
    pub(super) fn is_yield(_: Park) -> bool {
        false
    }
}

fn next(h: u64) -> u64 {
    // The block around this one, when a replay finds no such choice next in its stream.
    let mut lost = None;
    let i = with(|st| {
        let parked = st.park.take();
        let timer = st.park_timer.take();
        let b = block(st, h);
        if let Some(i) = b.running.take() {
            b.tasks[i].deadlines = crate::deadline::take();
            b.tasks[i].heap = crate::bound::replace(Bound::default());
            b.tasks[i].timer = timer;
            let prev = b.tasks[i].park.take();
            if let Some(now) = parked {
                let yielded = is_yield(now);
                b.tasks[i].park = Some(now);
                if prev != Some(now) {
                    if let Some((true, c)) = prev {
                        unwait(st, c);
                    }
                    if now.0 {
                        st.waiting_recv.push(now.1);
                    }
                    // A yield is no progress that another task waits on.
                    if now != NESTED && (!yielded || matches!(prev, Some((true, _)))) {
                        st.progress += 1;
                    }
                }
                let progress = st.progress + crate::futex::epoch();
                block(st, h).tasks[i].seen = (!yielded).then_some(progress);
            } else if let Some((true, c)) = prev
                && unwait(st, c)
            {
                st.progress += 1;
            }
        }
        let progress = st.progress + crate::futex::epoch();
        let inherited = st.force.is_some_and(|f| f != h as usize);
        let b = st.blocks[h as usize].as_mut().expect("a live par block");
        let parent = b.parent;
        let Some(first) = b.tasks.iter().position(|t| !t.done) else {
            let n = b.tasks.len() as u64;
            b.back();
            st.cur = parent;
            return n;
        };
        // A cancelled task runs on to fail its next wait.
        // A task holding this block's cancellation in a shield is not run for it (R811).
        let mut level = 1;
        let mut up = parent;
        while let Some(p) = up {
            level += 1;
            up = st.blocks[p].as_ref().expect("a live par block").parent;
        }
        let nested: Vec<bool> = (0..block(st, h).tasks.len())
            .map(|i| nested_held(st, h as usize, i, level))
            .collect();
        let around = path_to(st, parent);
        let b = st.blocks[h as usize].as_mut().expect("a live par block");
        let cancelled = b.cancelled;
        let runnable: Vec<bool> = b
            .tasks
            .iter()
            .enumerate()
            .map(|(i, t)| {
                let held = nested[i] || t.deadlines.iter().any(|e| e.1 >= level);
                let wakes = cancelled && !held && !waits_for_lock(t.park);
                !t.done && (wakes || t.seen.is_none_or(|s| s != progress))
            })
            .collect();
        let pick = match st.pct.as_mut() {
            _ if explored() => pick(h, &runnable, b.last),
            Some(p) => {
                let mut prios: Vec<i64> = b.tasks.iter().map(|t| t.prio).collect();
                let i = p.pick(&mut prios, &runnable);
                b.tasks.iter_mut().zip(prios).for_each(|(t, q)| t.prio = q);
                i
            }
            None => runnable.iter().position(|r| *r),
        };
        // No task can progress: an idle actor runs a queued message, as an actor task would
        // (RFC 0056 D4), and the parked tasks retry.
        if pick.is_none() && crate::actor::idle_ready() {
            let n = b.tasks.len() as u64;
            b.back();
            st.cur = parent;
            return n + 2;
        }
        let (i, forced) = match pick {
            Some(i) => (i, false),
            None if b.can_yield && !inherited => {
                let n = b.tasks.len() as u64;
                b.back();
                b.last = None;
                st.park = Some(NESTED);
                st.cur = parent;
                return n + 1;
            }
            // A timer is the only thing that can end the wait: the earliest one fires.
            None => {
                let timed =
                    || (b.tasks.iter().enumerate()).filter(|(_, t)| !t.done && t.timer.is_some());
                let earliest = timed()
                    .min_by_key(|(_, t)| t.timer)
                    .map_or(first, |(i, _)| i);
                let i = if timed().count() > 1 {
                    let has_timer = |i: usize| timed().any(|(k, _)| k == i);
                    crate::waits::woke(&around, earliest, has_timer).unwrap_or_else(|| {
                        lost = Some(around);
                        earliest
                    })
                } else {
                    earliest
                };
                (i, true)
            }
        };
        b.running = Some(i);
        b.last = Some(i);
        st.yielded = b.tasks[i].park.is_some_and(is_yield);
        crate::deadline::install(core::mem::take(&mut b.tasks[i].deadlines));
        crate::bound::replace(core::mem::take(&mut b.tasks[i].heap));
        st.force = forced.then_some(h as usize);
        st.cur = Some(h as usize);
        i as u64
    });
    if let Some(around) = lost {
        crate::replay::wait_diverged(&around, crate::waits::Op::Wake);
    }
    i
}

/// Leave block `h`, normally or through a task's early exit.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_par_end(h: u64) {
    with(|st| {
        let b = st.blocks[h as usize].take().expect("a live par block");
        for t in &b.tasks {
            if let Some((true, c)) = t.park {
                unwait(st, c);
            }
        }
        if st.force == Some(h as usize) {
            st.force = None;
        }
        // A task that left the function may have left scopes open.
        let left = crate::deadline::take();
        for e in b.tasks.iter().flat_map(|t| &t.deadlines).chain(&left) {
            crate::scope::close(e.3);
        }
        crate::scope::close(b.scope);
        b.back();
        st.park = None;
        st.cur = b.parent;
    });
}

/// `pct(depth, seed, steps)`: the scheduler of every `par concurrent` that begins after it,
/// as the interpreter keeps the last one built.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_sim_pct(depth: i64, seed: i64, steps: i64) {
    if let Err(message) = sim_pct(depth, seed, steps) {
        crate::abi::panic_with("contract", &message);
    }
}

pub fn sim_pct(depth: i64, seed: i64, steps: i64) -> Result<(), String> {
    let pct = crate::pct::Pct::new(seed as u64, depth, steps)?;
    with(|st| st.pct = Some(pct));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chan::*;

    /// The R390 case by hand: task 0 sends 0, 1, 2 on a rendezvous channel and task 1 receives
    /// them; the trace is the order of completed operations, as the interpreter runs them.
    #[test]
    fn a_rendezvous_hands_over_in_send_order() {
        let ch = yan_rt_chan_new(0, 1, 0);
        let mut next = [0u64; 2];
        let mut trace = Vec::new();
        let h = yan_rt_par_begin(2, 0);
        loop {
            let k = yan_rt_par_next(h) as usize;
            if k == 2 {
                break;
            }
            loop {
                if next[k] == 3 {
                    yan_rt_par_task_end(h);
                    break;
                }
                let mut w = [next[k]];
                // SAFETY: a live channel and one-word buffers.
                let st = unsafe {
                    if k == 0 {
                        yan_rt_chan_send(ch | SENDER, w.as_ptr(), 1, 0, 1)
                    } else {
                        yan_rt_chan_recv(ch, w.as_mut_ptr(), 1, 0, 1)
                    }
                };
                if st == BLOCKED {
                    break;
                }
                trace.push((k, w[0]));
                next[k] += 1;
            }
        }
        yan_rt_par_end(h);
        assert_eq!(trace, [(0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2)]);
        // SAFETY: both ends, once each.
        yan_rt_chan_drop_sender(ch | SENDER, 0);
        yan_rt_chan_drop(ch, 0);
    }
}
