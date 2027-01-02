//! `std.actor` for native code (RFC 0056 D8), a port of the interpreter's `sync.rs` and
//! `supervise.rs`. An actor holds its state as slots and a mailbox of message closures. Native
//! code runs closures, never this module: an operation that needs one run returns [`WORK`] with
//! the closure in [`yan_rt_actor_arg`], and the caller runs it and retries. A handle is the
//! actor's index and owns nothing (9.6).

#[allow(unused_imports)]
use crate::os::prelude::*;
use alloc::collections::VecDeque;
use core::cell::RefCell;

use crate::bound::Bound;
use crate::sched;
use crate::waits::{Op, failed};

/// Retry after running the closure in the work slots.
pub const WORK: u64 = 10;
/// A call fails `Stopped`.
pub const STOPPED: u64 = 4;
/// A call fails `Deadlock`.
pub const DEADLOCK: u64 = 5;
/// A wait outlived its deadline: `Timeout`.
pub const TIMEOUT: u64 = 6;
/// A send to a full `Reject` mailbox fails `Full`.
pub const FULL: u64 = 7;
/// A message through `Remote` was lost: `Unreachable` (RFC 0063 D5).
pub const UNREACHABLE: u64 = 8;
/// A send through `Remote` carried an argument the codec rejects: `SchemaMismatch` (R408).
pub const SCHEMA_MISMATCH: u64 = 9;
/// A wait on a busy actor that can neither park (it runs where no task can suspend, such as an
/// actor message run at `par concurrent` quiescence) nor wait out a deadline scope: not
/// supported yet, as in the interpreter ([`busy`]). The native entry points end the run with
/// it ([`unsupported`]); the Rust API returns it, so the checked interpreter refuses the run
/// and the process goes on (#4232). Past every status native code reads, and
/// [`crate::chan::DEADLOCK`] and [`crate::chan::SHUTDOWN`].
pub const BUSY: u64 = 13;
/// A `Block` send in a cancelled task fails `Cancelled`.
pub use crate::chan::CANCELLED;

/// The deadline of a call or a `Block` send outside every deadline scope (9.6).
const DEFAULT_DEADLINE: i128 = 5_000_000_000;

#[derive(Clone, Copy, PartialEq)]
enum Policy {
    Block,
    DropOldest,
    DropNew,
    Reject,
}

/// Why an actor stopped (R977); natively never `Normal` or `NodeDown`.
enum Reason {
    Shutdown,
    Crashed(String),
}

/// A queued message: its thunk, closure code, captures block, arguments block and drop thunk.
/// Compiled code runs the thunk (tail convention, never called from here); yan-rt calls the drop
/// thunk, a C-ABI entry or 0, to drop the arguments of a message it disposes of (#3298).
pub type Message = [u64; 5];

/// What an actor leaves to be disposed of: a dropped message, a start closure's captures, a
/// stopped actor's state, or its hold of the handler of `alloc` it ran with.
pub enum Disposal {
    /// The message's drop thunk on its arguments, then its captures and arguments blocks.
    Message(Message),
    Env(u64),
    /// A C-ABI drop thunk and the state slots it drops, held in a block made for the call and
    /// freed after it (#4219).
    State(u64, Vec<u64>),
    Heap(Bound),
}

crate::os::per_thread! {
    /// `Some` while the machine disposes, which runs thunks as MIR: disposals queue here.
    static DEFERRED: RefCell<Option<Vec<Disposal>>> = const { RefCell::new(None) };
    /// Native disposals made while [`STATE`] is borrowed, run once [`with`] releases it, so a
    /// drop thunk whose glue reaches actor state again does not find it borrowed (#4230).
    static PENDING: RefCell<Vec<Disposal>> = const { RefCell::new(Vec::new()) };
}

/// The machine disposes of what actors drop: [`take_disposals`] hands it out.
pub fn defer_disposal() {
    DEFERRED.with(|d| *d.borrow_mut() = Some(Vec::new()));
}

pub fn take_disposals() -> Vec<Disposal> {
    DEFERRED.with(|d| {
        d.borrow_mut()
            .as_mut()
            .map(core::mem::take)
            .unwrap_or_default()
    })
}

/// `d` is disposed of: by the machine when it defers disposals, else natively once no
/// [`with`] holds [`STATE`] (#4230).
fn dispose(d: Disposal) {
    let native = DEFERRED.with(|q| match q.borrow_mut().as_mut() {
        Some(q) => {
            q.push(d);
            None
        }
        None => Some(d),
    });
    if let Some(d) = native {
        PENDING.with(|p| p.borrow_mut().push(d));
        if STATE.with(|s| s.try_borrow_mut().is_ok()) {
            run_pending();
        }
    }
}

/// Runs the native disposals queued while [`STATE`] was borrowed, and those they queue.
fn run_pending() {
    loop {
        let queued = PENDING.with(|p| core::mem::take(&mut *p.borrow_mut()));
        if queued.is_empty() {
            return;
        }
        queued.into_iter().for_each(run_disposal);
    }
}

/// A native disposal runs, outside every borrow of [`STATE`].
fn run_disposal(d: Disposal) {
    match d {
        Disposal::Heap(b) => drop(b),
        Disposal::Env(env) => {
            // SAFETY: the captures block of a start closure, owned by the actor.
            unsafe { crate::abi::yan_rt_free_env(env as *mut u64) }
        }
        Disposal::Message(m) => {
            // SAFETY: a message's captures and arguments blocks, from `yan_rt_alloc`, owned by
            // the mailbox; a nonzero drop thunk is a C-ABI entry that drops the arguments.
            unsafe {
                if m[4] != 0 {
                    let drop: extern "C" fn(u64, u64, u64) = core::mem::transmute(m[4] as usize);
                    drop(0, 0, m[3]);
                }
                crate::abi::yan_rt_free_env(m[2] as *mut u64);
                crate::abi::yan_rt_free_env(m[3] as *mut u64);
            }
        }
        Disposal::State(drop, state) => {
            // SAFETY: a fresh block of the state's slots, which the drop thunk, a C-ABI entry,
            // drops and this frees.
            unsafe {
                let block = crate::abi::yan_rt_alloc(state.len().max(1) as u64);
                core::ptr::copy_nonoverlapping(state.as_ptr(), block, state.len());
                let drop: extern "C" fn(u64, u64, u64) = core::mem::transmute(drop as usize);
                drop(0, 0, block as u64);
                crate::abi::yan_rt_free_env(block);
            }
        }
    }
}

/// The state slots `state` of an actor whose state drop thunk is `drop` (0 when the state holds
/// nothing to drop) are dropped.
fn drop_state(drop: u64, state: Option<Vec<u64>>) {
    if let Some(s) = state
        && drop != 0
    {
        dispose(Disposal::State(drop, s));
    }
}

fn free(m: Message) {
    dispose(Disposal::Message(m));
}

#[derive(Clone, Copy, PartialEq)]
enum Restart {
    Permanent,
    Transient,
    Temporary,
}

#[derive(Clone, Copy, PartialEq)]
enum Strategy {
    OneForOne,
    OneForAll,
    RestForOne,
}

struct Actor {
    words: usize,
    /// `None` while a handler holds it, or once stopped.
    state: Option<Vec<u64>>,
    capacity: usize,
    policy: Policy,
    mail: VecDeque<Message>,
    /// A queued message is running, so the actor takes no other from its mailbox.
    running: bool,
    /// Each handler's take of the state not yet put back (R435): its task path and the start it
    /// took the state from, innermost last. Only a take from the running start of an actor that
    /// has not stopped holds the live state ([`Actor::holder`]); the others hold a state the
    /// actor dropped when it stopped, which goes when they put it back (#4230).
    /// Each keeps the handler of `alloc` its task had bound, which its end binds again.
    holds: Vec<(Vec<usize>, u64, Bound)>,
    /// Why it stopped, until it restarts.
    stopped: Option<Reason>,
    /// Starts so far, so neither a handler that took the state nor a `@reentrant` one that lent
    /// it can put back or retake across a restart.
    starts: u64,
    /// Why the last start stopped, for a `@reentrant` handler that lent it the state.
    ended: Option<Reason>,
    /// The task paths of the `@reentrant` handlers that lent the state, innermost last, each
    /// marked once its retake failed.
    lent: Vec<(Vec<usize>, bool)>,
    sup: usize,
    /// The node it runs on (RFC 0063 D1).
    home: usize,
    restart: Restart,
    /// The restart thunk, then the start closure's code and captures block.
    start: [u64; 3],
    /// The C-ABI thunk that drops the state, or 0 when it holds nothing to drop (#4219).
    drop: u64,
    /// The handler of `alloc` bound where it was spawned, for its handlers and restarts.
    heap: Bound,
}

impl Actor {
    /// Its queue is dropped, and its state with it (R813).
    fn stop(&mut self, why: Reason) {
        self.stopped = Some(why);
        drop_state(self.drop, self.state.take());
        self.mail.drain(..).for_each(free);
    }

    /// A take from start `start` holds the live state: the actor still runs that start.
    fn live(&self, start: u64) -> bool {
        start == self.starts && self.stopped.is_none()
    }

    /// The task path of the handler holding the live state, while one does.
    fn holder(&self) -> Option<&Vec<usize>> {
        self.holds.iter().find(|h| self.live(h.1)).map(|h| &h.0)
    }

    /// Task `me`'s innermost take of the state, by its index in `holds`.
    fn take_of(&self, me: &[usize]) -> Option<usize> {
        self.holds.iter().rposition(|h| h.0 == me)
    }

    /// Stopped for good: the start closure goes too.
    fn end(&mut self) {
        self.stop(Reason::Shutdown);
        self.release_start();
        dispose(Disposal::Heap(core::mem::take(&mut self.heap)));
    }

    fn release_start(&mut self) {
        dispose(Disposal::Env(core::mem::take(&mut self.start[2])));
    }
}

pub(crate) struct Sup {
    strategy: Strategy,
    intensity: usize,
    period: i128,
    /// Its children, by actor, in start order.
    children: Vec<usize>,
    /// When each restart within the last `period` happened.
    restarts: VecDeque<i128>,
    /// For the scope of `with cluster = sim(..)`: the cluster and the root supervisor of each
    /// of its nodes 1 to n-1 (RFC 0063 D1).
    pub(crate) nodes: Option<(usize, Vec<usize>)>,
}

impl Sup {
    /// A root supervisor: `one_for_one`, 1 restart per 5 s (R957).
    pub(crate) fn root() -> Self {
        Sup {
            strategy: Strategy::OneForOne,
            intensity: 1,
            period: 5_000_000_000,
            children: Vec::new(),
            restarts: VecDeque::new(),
            nodes: None,
        }
    }
}

pub(crate) struct State {
    actors: Vec<Actor>,
    /// Every supervisor, the root first (R957), and the open `with supervisor` scopes.
    pub(crate) sups: Vec<Sup>,
    pub(crate) open: Vec<usize>,
    /// The node ids of each `sim` cluster built (RFC 0063 D3).
    pub(crate) sims: Vec<Vec<String>>,
    /// The seed each of `sims` was built from.
    pub(crate) sim_seeds: Vec<i64>,
    /// The nodes tasks entered, innermost last, by task path (D1).
    pub(crate) nodes: Vec<(Vec<usize>, usize)>,
    /// The node a `cluster.spawn` placed its start on, when not the caller's (D2).
    pub(crate) placed: Option<usize>,
    /// The faults of the last `sim` built and its messages, as `yan_rt::cluster` keeps them.
    pub(crate) faults: crate::cluster::Faults,
    /// Tasks parked on a busy actor, by task path, and the actor each waits for (RFC 0056 D6).
    waits: Vec<(Vec<usize>, usize)>,
    /// When each task parked on an actor began waiting, for its deadline.
    since: Vec<(Vec<usize>, i128, Option<i128>)>,
    /// Callers that close a wait cycle as its youngest, failing `Deadlock` when they resume.
    doomed: Vec<Vec<usize>>,
    /// Children a crash restarts, in order.
    restarts: VecDeque<usize>,
    /// The closure the last [`WORK`] asks for.
    work: [u64; 5],
    /// The handler of `alloc` bound where the restart in the work slots runs.
    restarting: Bound,
    /// The work slots hold a message, not a restart.
    work_message: bool,
    /// The task of each message that runs, and the message's actor.
    messages: Vec<(Vec<usize>, usize)>,
    start: i128,
    /// `(actor, channel, node of the watcher)` of each monitor not yet delivered.
    pub(crate) monitors: Vec<(usize, usize, usize)>,
    /// Set by a host whose `Str` blocks are not native strings: [`settle`] then queues a
    /// `Crashed` delivery in `stopped` for the host to build the text and [`deliver_stopped`].
    defer_text: bool,
    stopped: Vec<(usize, String)>,
    /// Each named group's element type identity (RFC 0176 D2) and its members in join order
    /// (R414).
    pub(crate) groups: Vec<(String, String, Vec<u64>)>,
}

impl Default for State {
    fn default() -> Self {
        State {
            actors: Vec::new(),
            sups: vec![Sup::root()],
            open: Vec::new(),
            sims: Vec::new(),
            sim_seeds: Vec::new(),
            nodes: Vec::new(),
            placed: None,
            faults: Default::default(),
            waits: Vec::new(),
            since: Vec::new(),
            doomed: Vec::new(),
            restarts: VecDeque::new(),
            restarting: Bound::default(),
            work: [0; 5],
            work_message: false,
            messages: Vec::new(),
            monitors: Vec::new(),
            defer_text: false,
            stopped: Vec::new(),
            groups: Vec::new(),
            start: crate::os::monotonic(),
        }
    }
}

crate::os::per_thread! {
    static STATE: RefCell<State> = RefCell::default();
}

/// `f` on the actor state; what it disposes of natively runs after the borrow ends (#4230).
pub(crate) fn with<T>(f: impl FnOnce(&mut State) -> T) -> T {
    let r = STATE.with(|s| f(&mut s.borrow_mut()));
    run_pending();
    r
}

/// A panic raised at site `key` of [`crate::panic_text`] with no operands.
pub(crate) fn panic_at(key: &str) -> ! {
    let (kind, msg) = crate::panic_text::describe(key, &[]);
    panic_with(kind, &msg)
}

pub(crate) fn panic_with(kind: &str, msg: &str) -> ! {
    crate::abort::end(kind, msg, 101)
}

/// The construct a [`BUSY`] status names: a handler call, or with `send` a `Block` send, that
/// waits on a busy actor.
pub fn busy(send: bool) -> String {
    let what = if send { "a send" } else { "a handler call" };
    format!("{what} that waits on a busy actor")
}

/// `status` from a handler call or a send for native code: a [`BUSY`] ends the run as not
/// supported, and a status that ends the run raises its panic ([`crate::chan::raised`]).
fn raised(status: u64, send: bool) -> u64 {
    if status == BUSY {
        unsupported(&busy(send));
    }
    crate::chan::raised(status)
}

pub(crate) fn unsupported(what: &str) -> ! {
    crate::held::release_all();
    crate::os::flush();
    crate::os::eprintln!("yan: not supported yet: {what} in native code");
    crate::os::exit(2)
}

/// The park key of a wait on actor `id`, apart from channels.
fn key(id: usize) -> (bool, usize) {
    (false, usize::MAX - 1 - id)
}

/// Pop actor `id`'s oldest message into the work slots if the actor is idle.
fn queued(st: &mut State, id: usize) -> bool {
    let a = &mut st.actors[id];
    if a.running || a.state.is_none() {
        return false;
    }
    let Some([thunk, code, env, args, _]) = a.mail.pop_front() else {
        return false;
    };
    a.running = true;
    st.messages.push((sched::path(), id));
    st.work = [thunk, code, env, args, id as u64];
    st.work_message = true;
    true
}

/// Whether some idle actor has a queued message (RFC 0056 D4).
pub(crate) fn idle_ready() -> bool {
    with(|st| {
        st.actors
            .iter()
            .any(|a| !a.running && a.state.is_some() && !a.mail.is_empty())
    })
}

/// One queued message of the first idle actor that has one, into the work slots.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_actor_idle() -> u64 {
    with(|st| (0..st.actors.len()).any(|id| queued(st, id))).into()
}

/// Work slot `i` of the last [`WORK`]: a message's thunk, code, captures, arguments and actor;
/// or a restart's thunk, start code, start captures and actor. A thunk takes the three slots
/// after it.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_actor_arg(i: u64) -> u64 {
    with(|st| st.work[i as usize])
}

/// The actor of the work slots and, for a message, its arguments block.
pub fn work_target() -> (u64, Option<u64>) {
    with(|st| {
        if st.work_message {
            (st.work[4], Some(st.work[3]))
        } else {
            (st.work[3], None)
        }
    })
}

/// The message in the work slots ran.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_actor_ran() {
    with(|st| {
        let me = sched::path();
        let k = st.messages.iter().rposition(|(p, _)| *p == me);
        let (_, id) = st.messages.remove(k.expect("a message of the task"));
        st.actors[id].running = false;
    });
    sched::progressed();
}

/// Whether the running task runs a queued message, which no other task's step interrupts.
#[cfg(feature = "hosted")]
pub(crate) fn in_message() -> bool {
    let me = sched::path();
    with(|st| st.messages.iter().any(|(p, _)| *p == me))
}

/// A new actor with the `words` slots at `state`, a child of the innermost supervisor, with
/// overflow `policy` 0 `Block`, 1 `DropOldest`, 2 `DropNew` or 3 `Reject` (R974): `restart` 0
/// permanent, 1 transient, 2 temporary, restarted by calling `thunk(code, env, actor)`. `drop`
/// (a C-ABI drop thunk, or 0) drops the state when the actor stops (#4219).
///
/// # Safety
/// `state` holds `words` slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_actor_spawn(
    state: *const u64,
    words: u64,
    cap: i64,
    policy: u64,
    restart: u64,
    thunk: u64,
    code: u64,
    env: u64,
    drop: u64,
) -> u64 {
    // SAFETY: the caller's contract.
    let v = unsafe { core::slice::from_raw_parts(state, words as usize) };
    spawn(v, cap, policy, restart, [thunk, code, env], drop).unwrap_or_else(|kind| {
        panic_at(kind);
    })
}

/// [`yan_rt_actor_spawn`] over the state's slots; `Err` is the panic kind of a bad capacity.
pub fn spawn(
    state: &[u64],
    cap: i64,
    policy: u64,
    restart: u64,
    start: [u64; 3],
    drop: u64,
) -> Result<u64, &'static str> {
    if cap < 1 {
        return Err("contract.spawn_capacity");
    }
    let (v, words) = (state.to_vec(), state.len() as u64);
    let me = sched::path();
    Ok(with(|st| {
        let id = st.actors.len();
        let sup = adopter(st);
        let home = current(st, &me);
        st.sups[sup].children.push(id);
        st.actors.push(Actor {
            words: words as usize,
            state: Some(v),
            capacity: crate::abi::size(cap),
            policy: match policy {
                1 => Policy::DropOldest,
                2 => Policy::DropNew,
                3 => Policy::Reject,
                _ => Policy::Block,
            },
            mail: VecDeque::new(),
            running: false,
            holds: Vec::new(),
            stopped: None,
            starts: 0,
            ended: None,
            lent: Vec::new(),
            sup,
            home,
            restart: match restart {
                0 => Restart::Permanent,
                1 => Restart::Transient,
                _ => Restart::Temporary,
            },
            start,
            drop,
            heap: crate::bound::inherited(),
        });
        id as u64
    }))
}

fn unwait(st: &mut State, me: &[usize]) {
    st.waits.retain(|(p, _)| p != me);
    st.since.retain(|(p, ..)| p != me);
}

/// Task `me` waits on actor `id`, keyed apart from channels (R959): 1 when it parked. Where it
/// cannot, nothing else runs, so it fails [`TIMEOUT`] at the enclosing deadline scope's end, or
/// outside every scope 5 s after the wait began (9.6) when no `par concurrent` block is running
/// or one runs a task although every task is parked; otherwise, outside every scope, it is
/// [`BUSY`], as the interpreter's wait is not supported there (#4232).
fn wait(id: usize, me: Vec<usize>, in_task: bool) -> u64 {
    if sched::park(key(id), in_task) {
        with(|st| {
            if !st.since.iter().any(|(p, ..)| *p == me) {
                st.since
                    .push((me, crate::os::monotonic(), crate::civil::clocks_last()));
            }
        });
        return 1;
    }
    if !sched::forced() && !sched::idle() && crate::deadline::in_force().is_none() {
        with(|st| unwait(st, &me));
        return BUSY;
    }
    let since = with(|st| {
        let s = st.since.iter().find(|(p, ..)| *p == me).map(|w| (w.1, w.2));
        unwait(st, &me);
        s
    });
    // Under `fixed_time` or `virtual` handlers the wait takes no host time: their clocks jump.
    // A drain's grace end cuts the wait only when it comes before the deadline or the default.
    let cut = crate::deadline::current();
    let replayed = crate::waits::replaying().then(|| crate::waits::must_end(Op::Wait));
    let default = DEFAULT_DEADLINE;
    let end = match since.and_then(|s| s.1).or_else(crate::civil::clocks_last) {
        Some(now) => now + default,
        None => {
            let waited = since.map_or(0, |s| crate::os::monotonic() - s.0);
            crate::civil::mono_now() + default - waited
        }
    };
    let end = crate::deadline::in_force().unwrap_or(end);
    crate::civil::wait_until(cut.map_or(end, |c| c.min(end)));
    let timeout = crate::chan::TIMEOUT;
    let cut = || failed(Op::Wait, crate::deadline::cut_status(timeout, CANCELLED));
    match replayed.unwrap_or_else(cut) {
        s if s == timeout => TIMEOUT,
        s => s,
    }
}

/// The youngest caller of a wait cycle that `me` closes by waiting on actor `id`, if it closes
/// one (RFC 0056 D6).
fn cycle(st: &State, me: &[usize], id: usize) -> Option<Vec<usize>> {
    let mut callers = vec![me.to_vec()];
    let mut at = id;
    for _ in 0..=st.actors.len() {
        let h = st.actors[at].holder()?;
        if callers.iter().any(|c| c.starts_with(h)) {
            return callers.into_iter().max();
        }
        at = st.waits.iter().find(|(p, _)| p == h)?.1;
        callers.push(h.clone());
    }
    None
}

/// Take actor `id`'s state for a handler call (R435): 0 with its slots in `out`, or
/// [`crate::chan::BLOCKED`], [`WORK`], [`STOPPED`], [`DEADLOCK`], [`TIMEOUT`] or, for a call through
/// `Remote` whose request was lost, [`UNREACHABLE`]. A call is a barrier: the actor first runs
/// every message queued before it (R813).
///
/// # Safety
/// `out` has room for the state's slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_actor_take(id: u64, out: *mut u64, in_task: u64) -> u64 {
    let (r, state) = take(id, in_task != 0);
    // SAFETY: the caller's contract.
    unsafe { core::ptr::copy_nonoverlapping(state.as_ptr(), out, state.len()) };
    raised(r, false)
}

/// [`yan_rt_actor_take`]: the status, and the state's slots when it is 0; [`BUSY`] where the
/// call can neither wait nor time out, which the native entry point raises.
pub fn take(id: u64, in_task: bool) -> (u64, Vec<u64>) {
    let me = sched::path();
    if with(|st| st.faults.refused(&me)) {
        return (UNREACHABLE, Vec::new());
    }
    let (r, state) = take_state(id as usize, in_task, true);
    if ![0, WORK, crate::chan::BLOCKED].contains(&r) {
        with(|st| st.faults.forget(&me));
    }
    (r, state)
}

fn take_state(id: usize, in_task: bool, barrier: bool) -> (u64, Vec<u64>) {
    let me = sched::path();
    let r = with(|st| {
        if let Some(k) = st.doomed.iter().position(|p| *p == me) {
            st.doomed.swap_remove(k);
            unwait(st, &me);
            return Some((DEADLOCK, Vec::new()));
        }
        if barrier && queued(st, id) {
            return Some((WORK, Vec::new()));
        }
        if st.actors[id].stopped.is_some() {
            unwait(st, &me);
            return Some((STOPPED, Vec::new()));
        }
        if let Some(s) = st.actors[id].state.take() {
            let a = &mut st.actors[id];
            let bound = crate::bound::replace(a.heap.clone());
            a.holds.push((me.clone(), a.starts, bound));
            unwait(st, &me);
            // The handler runs on its actor's node (D1.3).
            let home = st.actors[id].home;
            st.nodes.push((me.clone(), home));
            return Some((0, s));
        }
        match cycle(st, &me, id) {
            Some(y) if y == me => {
                unwait(st, &me);
                return Some((DEADLOCK, Vec::new()));
            }
            Some(y) if !st.doomed.contains(&y) => {
                st.doomed.push(y);
                sched::progressed();
            }
            _ => {}
        }
        None
    });
    if let Some(r) = r {
        return r;
    }
    let st = wait(id, me.clone(), in_task);
    if st == 1 {
        with(|s| {
            if !s.waits.iter().any(|(p, _)| *p == me) {
                s.waits.push((me, id));
            }
        });
    }
    (st, Vec::new())
}

/// A `@reentrant` handler lends the state slots at `state` back to actor `id` at a suspension
/// (9.6): the start count it took the state from, for [`yan_rt_actor_retake`].
///
/// # Safety
/// `state` holds the actor's state slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_actor_lend(id: u64, state: *const u64) -> u64 {
    // SAFETY: the caller's contract.
    lend(id, unsafe { slots(id, state) })
}

/// The state's slots at `state`, as actor `id` has them.
///
/// # Safety
/// `state` holds the actor's state slots.
unsafe fn slots<'a>(id: u64, state: *const u64) -> &'a [u64] {
    let n = with(|st| st.actors[id as usize].words);
    // SAFETY: the caller's contract.
    unsafe { core::slice::from_raw_parts(state, n) }
}

/// The slot count of actor `id`'s state.
pub fn words(id: u64) -> usize {
    with(|st| st.actors[id as usize].words)
}

/// [`yan_rt_actor_lend`] over the state's slots.
pub fn lend(id: u64, state: &[u64]) -> u64 {
    let since = release(id, state);
    with(|st| st.actors[id as usize].lent.push((sched::path(), false)));
    since
}

/// The `@reentrant` handler that lent actor `id`'s state while it had made `since` starts takes
/// it back into `out`, as [`yan_rt_actor_take`] without the barrier. It fails [`STOPPED`] when
/// the actor stopped or restarted meanwhile.
///
/// # Safety
/// `out` has room for the state's slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_actor_retake(
    id: u64,
    since: u64,
    out: *mut u64,
    in_task: u64,
) -> u64 {
    let (r, state) = retake(id, since, in_task != 0);
    // SAFETY: the caller's contract.
    unsafe { core::ptr::copy_nonoverlapping(state.as_ptr(), out, state.len()) };
    raised(r, false)
}

/// [`yan_rt_actor_retake`]: the status, and the state's slots when it is 0; [`BUSY`] as for
/// [`take`].
pub fn retake(id: u64, since: u64, in_task: bool) -> (u64, Vec<u64>) {
    let id = id as usize;
    let restarted = with(|st| st.actors[id].starts != since && st.actors[id].stopped.is_none());
    let (r, state) = if restarted {
        (STOPPED, Vec::new())
    } else {
        take_state(id, in_task, false)
    };
    if matches!(r, 0 | STOPPED | DEADLOCK | TIMEOUT) {
        let me = sched::path();
        with(|st| {
            let lent = &mut st.actors[id].lent;
            // Lowered code retakes only after its `lend` in the same task (an internal
            // invariant).
            let k = lent
                .iter()
                .rposition(|(p, _)| *p == me)
                .expect("lent first");
            if r == 0 {
                lent.remove(k);
            } else {
                lent[k].1 = true;
            }
        });
    }
    (r, state)
}

/// A handler call ends: the state slots at `state` go back to actor `id` if this task took it,
/// or are dropped if the start it took them from stopped meanwhile (#4230). 1 when the
/// handler's failure stops the actor (RFC 0060 D3): it held the live state, or it is a
/// `@reentrant` handler that failed while it lent it; 0 when its retake failed or its start
/// stopped.
///
/// # Safety
/// `state` holds the actor's state slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_actor_give(id: u64, state: *const u64) -> u64 {
    // SAFETY: the caller's contract.
    give(id, unsafe { slots(id, state) })
}

/// [`yan_rt_actor_give`] over the state's slots. A handler that took the state from a start
/// that stopped meanwhile puts it back to be dropped, and its failure stops nothing (#4230).
pub fn give(id: u64, state: &[u64]) -> u64 {
    let me = sched::path();
    let took = with(|st| {
        let a = &st.actors[id as usize];
        a.take_of(&me).map(|k| a.live(a.holds[k].1))
    });
    if let Some(live) = took {
        put(id, state);
        return u64::from(live);
    }
    with(|st| {
        leave(st, &me);
        let lent = &mut st.actors[id as usize].lent;
        match lent.iter().rposition(|(p, _)| *p == me) {
            Some(k) => u64::from(!lent.remove(k).1),
            None => 0,
        }
    })
}

/// The state's `words` slots at `state` go back to actor `id` after a handler ran.
///
/// # Safety
/// `state` holds the actor's state slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_actor_put(id: u64, state: *const u64) {
    // SAFETY: the caller's contract.
    put(id, unsafe { slots(id, state) });
}

/// [`yan_rt_actor_put`] over the state's slots. A state taken from a start that stopped
/// meanwhile is dropped, as the actor's state was when it stopped (#4219), and never replaces
/// the state a restart made (#4230).
pub fn put(id: u64, state: &[u64]) {
    release(id, state);
}

/// The running task's innermost take of actor `id`'s state ends with the state slots `state`:
/// the live state goes back to the actor, a stale one is dropped. The start the take was from.
fn release(id: u64, state: &[u64]) -> u64 {
    let me = sched::path();
    let (since, bound) = with(|st| {
        leave(st, &me);
        let a = &mut st.actors[id as usize];
        // Lowered code puts back or lends only after its take returned the state, in the same
        // task (an internal invariant).
        let k = a
            .take_of(&me)
            .expect("a handler puts back only a state it took");
        let (_, since, bound) = a.holds.remove(k);
        if a.live(since) {
            a.state = Some(state.to_vec());
        } else {
            drop_state(a.drop, Some(state.to_vec()));
        }
        (since, bound)
    });
    crate::bound::replace(bound);
    sched::progressed();
    since
}

/// Enqueue on actor `id` the message `thunk(code, env, args)` (R813), whose arguments `drop` (a
/// C-ABI drop thunk, or 0) drops if the message is disposed of: 0, 1 when parked on a full
/// mailbox, [`WORK`] to run the actor's oldest message first, or why it is undelivered:
/// [`UNREACHABLE`], [`STOPPED`], [`FULL`], [`CANCELLED`] or [`TIMEOUT`], leaving the message to
/// the caller (R976). A full mailbox does what the actor's policy says (R974).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_actor_send(
    id: u64,
    thunk: u64,
    code: u64,
    env: u64,
    args: u64,
    drop: u64,
    in_task: u64,
) -> u64 {
    raised(send(id, [thunk, code, env, args, drop], in_task != 0), true)
}

/// [`yan_rt_actor_send`] of the message `m`, its thunk, code, captures, arguments and drop
/// thunk: the same statuses, or [`BUSY`] where a `Block` send can neither wait nor time out, or
/// [`crate::chan::SHUTDOWN`] where it outlived a drain's cancel grace.
pub fn send(id: u64, m: Message, in_task: bool) -> u64 {
    let id = id as usize;
    let me = sched::path();
    let r = with(|st| {
        if let Some(s) = st.faults.lost_send(&me) {
            return Some(s);
        }
        let a = &mut st.actors[id];
        if a.stopped.is_some() {
            return Some(STOPPED);
        }
        if a.mail.len() >= a.capacity {
            match a.policy {
                Policy::Reject => return Some(FULL),
                Policy::DropNew => {
                    free(m);
                    return Some(0);
                }
                Policy::DropOldest => a.mail.pop_front().into_iter().for_each(free),
                // A full mailbox parks a `Block` sender, so the actor runs its oldest message
                // first; waiting is a cancellation point (9.6).
                Policy::Block => {
                    if let Some(s) = sched::cancellation(Op::Point, true) {
                        return Some(s);
                    }
                    return Some(if queued(st, id) { WORK } else { WAIT });
                }
            }
        }
        st.actors[id].mail.push_back(m);
        None
    });
    match r {
        Some(WAIT) => wait(id, me, in_task),
        Some(r) => r,
        None => {
            with(|st| unwait(st, &me));
            sched::progressed();
            0
        }
    }
}

/// A full `Block` mailbox with no message ready to run: the sender waits.
const WAIT: u64 = u64::MAX;

fn now(st: &State) -> i128 {
    crate::os::monotonic() - st.start
}

/// A handler of actor `id` failed with the shown failure `error`, which stops it `Crashed`
/// (RFC 0060 D3, R977). Its supervisor queues the restarts its strategy asks for, which
/// [`yan_rt_actor_restart_next`] hands out, unless that exceeds the restart intensity: then
/// every child stops and the run panics `supervisor`.
///
/// # Safety
/// `error` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_actor_crash(id: u64, error: *const String) {
    // SAFETY: the caller's contract.
    if let Err(msg) = crashed(id, unsafe { &*error }.clone()) {
        panic_with("supervisor", &msg);
    }
}

/// [`yan_rt_actor_crash`] with the shown failure; `Err` is the message of the `supervisor` panic.
pub fn crashed(id: u64, error: String) -> Result<(), String> {
    let id = id as usize;
    let over = with(|st| {
        let over = crash(st, id, error);
        settle(st);
        over
    });
    match over {
        Some((n, p)) => Err(crate::panic_text::supervisor_intensity(n, p)),
        None => Ok(()),
    }
}

fn crash(st: &mut State, id: usize, error: String) -> Option<(usize, i128)> {
    {
        st.actors[id].stop(Reason::Crashed(error));
        let (s, restart) = (st.actors[id].sup, st.actors[id].restart);
        if restart == Restart::Temporary {
            st.actors[id].release_start();
            return None;
        }
        let t = now(st);
        let sup = &mut st.sups[s];
        while sup.restarts.front().is_some_and(|r| t - r >= sup.period) {
            sup.restarts.pop_front();
        }
        if sup.restarts.len() >= sup.intensity {
            let (n, p) = (sup.intensity, sup.period);
            for c in sup.children.clone().into_iter().rev() {
                st.actors[c].end();
            }
            return Some((n, p));
        }
        sup.restarts.push_back(t);
        let at = sup.children.iter().position(|c| *c == id).expect("a child");
        let group = match sup.strategy {
            Strategy::OneForOne => vec![id],
            Strategy::OneForAll => sup.children.clone(),
            Strategy::RestForOne => sup.children[at..].to_vec(),
        };
        for &c in group.iter().rev().filter(|c| **c != id) {
            if st.actors[c].restart == Restart::Temporary {
                st.actors[c].end();
            } else {
                st.actors[c].stop(Reason::Shutdown);
            }
        }
        st.restarts.extend(
            group
                .into_iter()
                .filter(|c| st.actors[*c].restart != Restart::Temporary),
        );
        None
    }
}

/// The next queued restart into the work slots: 1, or 0 when none is left.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_actor_restart_next() -> u64 {
    with(|st| match st.restarts.pop_front() {
        Some(c) => {
            let [thunk, code, env] = st.actors[c].start;
            st.work = [thunk, code, env, c as u64, 0];
            st.work_message = false;
            st.restarting = crate::bound::replace(st.actors[c].heap.clone());
            1
        }
        None => 0,
    })
}

/// A restart of actor `id` from the state slots at `state`, with an empty mailbox (R958).
///
/// # Safety
/// `state` holds the actor's state slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_actor_restarted(id: u64, state: *const u64) {
    // SAFETY: the caller's contract.
    restarted(id, unsafe { slots(id, state) });
}

/// [`yan_rt_actor_restarted`] over the state's slots. A state the actor still held is dropped
/// (#4219).
pub fn restarted(id: u64, state: &[u64]) {
    let (drop, old, bound) = with(|st| {
        let bound = core::mem::take(&mut st.restarting);
        let a = &mut st.actors[id as usize];
        a.ended = a.stopped.take();
        a.starts += 1;
        (a.drop, a.state.replace(state.to_vec()), bound)
    });
    crate::bound::replace(bound);
    drop_state(drop, old);
}

/// Why actor `id` stopped, or why its last start did once it restarted.
fn why(a: &Actor) -> Option<&Reason> {
    a.stopped.as_ref().or(a.ended.as_ref())
}

/// Delivers the `Stopped` of each monitor whose actor has stopped, and the `NodeDown` of each
/// whose watcher a partition cuts from it (RFC 0063 D7): a `Stopped` is a `StopReason` tag
/// (0 `Normal`, 1 `Shutdown`, 2 `Crashed`, 3 `NodeDown`) and the `Crashed` error.
pub(crate) fn settle(st: &mut State) {
    let t = st.faults.since();
    let mut kept = Vec::new();
    for (id, ch, owner) in core::mem::take(&mut st.monitors) {
        let a = &st.actors[id];
        let word = match &a.stopped {
            Some(Reason::Shutdown) => Some([1, 0]),
            Some(Reason::Crashed(e)) if st.defer_text => {
                st.stopped.push((ch, e.clone()));
                continue;
            }
            Some(Reason::Crashed(e)) => Some([2, crate::abi::str_block(e) as u64]),
            None if owner != a.home && st.faults.cut(owner, a.home, t) => Some([3, 0]),
            None => None,
        };
        let Some(v) = word else {
            kept.push((id, ch, owner));
            continue;
        };
        crate::chan::checked(crate::chan::push(ch as u64, &v));
        crate::chan::checked(crate::chan::drop_end(ch as u64, true, None));
    }
    st.monitors = kept;
}

/// Why stopped actor `id` stopped: 1 `Shutdown`, 2 `Crashed`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_actor_reason(id: u64) -> u64 {
    with(|st| match why(&st.actors[id as usize]) {
        Some(Reason::Crashed(_)) => 2,
        _ => 1,
    })
}

/// The shown failure that crashed actor `id`, as a new string.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_actor_reason_text(id: u64) -> *mut String {
    crate::abi::leak(reason_text(id))
}

/// The shown failure that crashed actor `id`.
pub fn reason_text(id: u64) -> String {
    with(|st| match why(&st.actors[id as usize]) {
        Some(Reason::Crashed(s)) => s.clone(),
        _ => String::new(),
    })
}

/// `with supervisor(spec):` opens a scope with strategy `strategy` (0 one for one, 1 one for
/// all, 2 rest for one), `intensity` restarts per `period` ns. Its result is the lower of
/// `low` and the open scope count before it, for [`yan_rt_sup_end_to`] at the frame's exit.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_sup_begin(low: u64, strategy: u64, intensity: i64, period: i64) -> u64 {
    with(|st| {
        let depth = st.open.len() as u64;
        st.sups.push(Sup {
            strategy: match strategy {
                1 => Strategy::OneForAll,
                2 => Strategy::RestForOne,
                _ => Strategy::OneForOne,
            },
            intensity: crate::abi::size(intensity),
            period: i128::from(period),
            children: Vec::new(),
            restarts: VecDeque::new(),
            nodes: None,
        });
        st.open.push(st.sups.len() - 1);
        low.min(depth)
    })
}

/// The scopes past the first `depth` end: their children stop in reverse start order (9.6),
/// and for a `with cluster` scope each node's children, the last node first (RFC 0063 D1).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_sup_end_to(depth: u64) {
    with(|st| {
        while st.open.len() as u64 > depth {
            // The loop runs while a scope is open past `depth`.
            let s = st.open.pop().expect("an open scope");
            let nodes = st.sups[s].nodes.as_ref().map(|n| n.1.clone());
            for s in nodes.unwrap_or_default().into_iter().rev().chain([s]) {
                for c in st.sups[s].children.clone().into_iter().rev() {
                    st.actors[c].end();
                }
            }
        }
        settle(st);
    });
}

/// From now on a `Crashed` delivery waits for [`take_stopped`] and [`deliver_stopped`], so the
/// host builds the error `Str`.
pub fn defer_stopped_text() {
    with(|st| st.defer_text = true);
}

/// The `(channel, error)` of each deferred `Crashed` delivery, in order.
pub fn take_stopped() -> Vec<(usize, String)> {
    with(|st| core::mem::take(&mut st.stopped))
}

/// Completes a delivery from [`take_stopped`]: `text` is the host's `Str` of the error.
pub fn deliver_stopped(ch: usize, text: u64) {
    crate::chan::checked(crate::chan::push(ch as u64, &[2, text]));
    crate::chan::checked(crate::chan::drop_end(ch as u64, true, None));
}

/// The program ends: the root supervisor's children stop, the last started first (R957).
pub fn end_root() {
    crate::scope::reset();
    with(|st| {
        for c in st.sups[0].children.clone().into_iter().rev() {
            st.actors[c].end();
        }
        settle(st);
        // A monitor of an actor that never stopped holds its channel's sender end.
        for (_, ch, _) in core::mem::take(&mut st.monitors) {
            crate::chan::checked(crate::chan::drop_end(ch as u64, true, None));
        }
        // Groups and their element types belong to this program; the next run on this thread
        // opens its own (R1450).
        st.groups.clear();
    });
}

/// The node task `me` runs on: the innermost node entered by it or a task it descends from
/// (D1.2), else node 0, the binding task's (D1.1).
pub(crate) fn current(st: &State, me: &[usize]) -> usize {
    st.nodes
        .iter()
        .rev()
        .find(|(p, _)| me.starts_with(p))
        .map_or(0, |n| n.1)
}

/// The node actor `id` runs on.
pub(crate) fn home(st: &State, id: usize) -> usize {
    st.actors[id].home
}

/// Task `me` returns from the node it last entered.
pub(crate) fn leave(st: &mut State, me: &[usize]) {
    if let Some(k) = st.nodes.iter().rposition(|(p, _)| p == me) {
        st.nodes.remove(k);
    }
}

/// The supervisor of an actor started now: the innermost open scope that is not a cluster's,
/// or for a start placed on another node, that node's root supervisor (RFC 0063 D2).
fn adopter(st: &State) -> usize {
    let mut open = st.open.iter().rev().map(|s| (*s, &st.sups[*s]));
    match st.placed {
        Some(0) => 0,
        Some(k) => open
            .find_map(|(_, s)| s.nodes.as_ref())
            .and_then(|n| n.1.get(k - 1).copied())
            .unwrap_or(0),
        None => open.find(|(_, s)| s.nodes.is_none()).map_or(0, |s| s.0),
    }
}

/// The innermost scope ends.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_sup_end() {
    let n = with(|st| st.open.len() as u64);
    yan_rt_sup_end_to(n.saturating_sub(1));
}

#[cfg(test)]
mod tests {
    use super::*;

    crate::os::per_thread! {
        /// The first slot of each state the test drop thunk dropped, in order.
        static DROPPED: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
    }

    /// A state drop thunk that records the state's one slot.
    extern "C" fn record(_: u64, _: u64, block: u64) {
        // SAFETY: yan-rt hands the thunk a block holding the state's slot.
        let v = unsafe { *(block as *const u64) };
        DROPPED.with(|d| d.borrow_mut().push(v));
    }

    /// A state drop thunk whose glue reaches actor state again, as drop glue that sends to an
    /// actor or drops a handle's monitor would.
    extern "C" fn reenter(_: u64, _: u64, block: u64) {
        record(0, 0, block);
        assert_eq!(words(0), 1);
    }

    /// A drop thunk as yan-rt holds it.
    fn thunk(f: extern "C" fn(u64, u64, u64)) -> u64 {
        f as usize as u64
    }

    fn dropped() -> Vec<u64> {
        DROPPED.with(|d| d.borrow().clone())
    }

    /// Two restartable one-slot children of a `one_for_all` scope, a and b, whose states drop
    /// through `drop`.
    fn siblings(drop: u64) -> (u64, u64) {
        yan_rt_sup_begin(0, 1, 5, 5_000_000_000);
        let a = spawn(&[1], 4, 0, 0, [0; 3], drop).unwrap();
        let b = spawn(&[100], 4, 0, 0, [0; 3], drop).unwrap();
        (a, b)
    }

    /// A handler holds b's state while a's crash stops every sibling; the restart makes b's
    /// state 200 and a's 2.
    fn crash_and_restart(a: u64, b: u64) {
        crashed(a, "e".into()).unwrap();
        assert_eq!(yan_rt_actor_restart_next(), 1);
        restarted(a, &[2]);
        assert_eq!(yan_rt_actor_restart_next(), 1);
        restarted(b, &[200]);
        assert_eq!(yan_rt_actor_restart_next(), 0);
    }

    #[test]
    fn a_handler_that_held_the_state_across_a_stop_drops_it_at_give() {
        let (a, b) = siblings(thunk(record));
        let (r, s) = take(b, false);
        assert_eq!((r, s.as_slice()), (0, &[100][..]));
        // a's crash stops b (one_for_all), whose state its handler holds.
        crashed(a, "e".into()).unwrap();
        assert_eq!(dropped(), vec![1]);
        // b's handler ends: its failure stops nothing, and the state it held is dropped.
        assert_eq!(give(b, &[101]), 0);
        assert_eq!(dropped(), vec![1, 101]);
    }

    #[test]
    fn a_handler_that_held_the_state_across_a_restart_never_replaces_the_new_state() {
        let (a, b) = siblings(thunk(record));
        assert_eq!(take(b, false).0, 0);
        crash_and_restart(a, b);
        assert_eq!(dropped(), vec![1]);
        // The stale handler puts back its state: it is dropped, and b keeps its restart's.
        put(b, &[101]);
        assert_eq!(dropped(), vec![1, 101]);
        assert_eq!(take(b, false), (0, vec![200]));
        put(b, &[201]);
        yan_rt_sup_end_to(0);
        assert_eq!(dropped(), vec![1, 101, 201, 2]);
    }

    #[test]
    fn a_stale_take_and_a_live_one_by_the_same_task_end_apart() {
        let (a, b) = siblings(thunk(record));
        assert_eq!(take(b, false).0, 0);
        crash_and_restart(a, b);
        // The same task takes the restart's state inside the stale handler: a failure of that
        // inner handler would stop b, one of the stale handler would not.
        assert_eq!(take(b, false), (0, vec![200]));
        assert_eq!(give(b, &[201]), 1);
        assert_eq!(give(b, &[101]), 0);
        assert_eq!(dropped(), vec![1, 101]);
        assert_eq!(take(b, false), (0, vec![201]));
        put(b, &[202]);
    }

    #[test]
    fn a_lend_of_a_state_taken_before_a_restart_cannot_retake_the_new_one() {
        let (a, b) = siblings(thunk(record));
        assert_eq!(take(b, false).0, 0);
        crash_and_restart(a, b);
        assert_eq!(lend(b, &[101]), 0);
        assert_eq!(dropped(), vec![1, 101]);
        assert_eq!(retake(b, 0, false).0, STOPPED);
        assert_eq!(give(b, &[0]), 0);
        assert_eq!(take(b, false), (0, vec![200]));
        put(b, &[200]);
    }

    /// Actor a's state taken by task 0 of a two-task `par concurrent` block, whose task 1 now
    /// runs.
    fn held_by_a_sibling() -> u64 {
        let a = spawn(&[1], 4, 0, 0, [0; 3], 0).unwrap();
        let h = sched::yan_rt_par_begin(2, 0);
        assert_eq!(sched::yan_rt_par_next(h), 0);
        assert_eq!(take(a, true).0, 0);
        sched::yan_rt_par_task_end(h);
        assert_eq!(sched::yan_rt_par_next(h), 1);
        a
    }

    #[test]
    fn a_call_on_a_busy_actor_that_can_neither_park_nor_time_out_is_busy() {
        let a = held_by_a_sibling();
        // A call where no task can suspend (an actor message run at quiescence), outside every
        // deadline scope: not supported, returned to the Rust API's caller (#4232).
        assert_eq!(take(a, false), (BUSY, Vec::new()));
        assert_eq!(retake(a, 0, false).0, BUSY);
        assert_eq!(busy(false), "a handler call that waits on a busy actor");
        assert_eq!(busy(true), "a send that waits on a busy actor");
    }

    #[test]
    fn a_call_on_a_busy_actor_inside_a_deadline_scope_times_out_there() {
        let a = held_by_a_sibling();
        // A deadline that has passed: the call fails `Timeout` there, as the interpreter's does.
        let at = crate::civil::mono_now() - 1;
        crate::deadline::yan_rt_deadline_begin(0, (at >> 64) as i64, at as i64);
        assert_eq!(take(a, false), (TIMEOUT, Vec::new()));
        crate::deadline::yan_rt_deadline_end();
    }

    #[test]
    fn a_state_drop_thunk_may_reach_actor_state() {
        yan_rt_sup_begin(0, 0, 1, 5_000_000_000);
        spawn(&[7], 4, 0, 2, [0; 3], thunk(reenter)).unwrap();
        yan_rt_sup_end_to(0);
        assert_eq!(dropped(), vec![7]);
    }
}
