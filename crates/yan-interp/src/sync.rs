//! std.rc, std.sync, std.chan, std.actor and std.lattice: checked by the elaborator and the Yan Core checker.
//! The interpreter runs channels and local actors on one thread and stops with "not supported"
//! at the rest.

use std::cell::Cell;
use std::collections::VecDeque;
use std::rc::Rc;

use yan_rt::waits::{End, Op};
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::supervise::{self, Child, Restart};
use super::time::{advance_to, cut, mono_now, wait_out, wait_until};
use super::vm::{Clo, Vm};
use super::waits::end_of;
use super::{ArenaSlots, ArenaToken, Interp, R, Value, data, panic, unsupported};

/// A channel: its capacity, queued values and live `Sender`s. With none left and the queue
/// empty it is closed (9.5); a channel nothing ever closes counts `usize::MAX`.
pub(crate) struct Chan {
    pub cap: usize,
    pub q: VecDeque<Value>,
    pub senders: usize,
}

impl Chan {
    pub fn new(cap: usize, senders: usize) -> Self {
        Chan {
            cap,
            q: VecDeque::new(),
            senders,
        }
    }
}

/// The `chan` of a `Sender` that `close` ended (9.5).
const CLOSED_SENDER: i128 = -1;

/// A `Sender` goes out of scope: the last one closes its channel.
pub(crate) fn drop_sender(it: &mut Interp, v: &Value) {
    if let Value::Data { name, fields } = v
        && &**name == "Sender"
        && !matches!(fields[0].1, Value::Int(CLOSED_SENDER))
    {
        let s = &mut it.chans[chan(v)].senders;
        *s = s.saturating_sub(1);
        it.progress += 1;
    }
}

/// A `MutexGuard` goes out of scope: the mutex unlocks.
pub(crate) fn drop_guard(it: &mut Interp, v: &Value) {
    let g = match v {
        Value::Data { name, fields } if name == "Some" => &fields[0].1,
        Value::Data { .. } => return,
        _ => v,
    };
    it.mutexes[atom(g)].1 = false;
    it.progress += 1;
}

/// The channel of a `Sender` that is still open; a closed one breaks the operation's precondition.
fn open_sender(v: &Value) -> R<usize> {
    match v {
        Value::Data { fields, .. } if matches!(fields[0].1, Value::Int(CLOSED_SENDER)) => {
            panic("contract.sender_closed")
        }
        _ => Ok(chan(v)),
    }
}

pub(crate) fn end(name: &str, chan: usize) -> Value {
    Value::Data {
        name: name.into(),
        fields: vec![("chan".into(), Value::Int(chan as i128))],
    }
}

/// The dynamic net behind E414: a `Ref` used after its arena's value was dropped.
fn live(it: &Interp, arena: usize) -> R<()> {
    if it.arenas[arena].dead.get() {
        return panic("unreachable.ref_dropped");
    }
    Ok(())
}

fn slot_of(v: &Value) -> (usize, usize) {
    match v {
        Value::Tuple(p) => match p[..] {
            [Value::Int(a), Value::Int(s)] => (a as usize, s as usize),
            _ => unreachable!("a Ref"),
        },
        _ => unreachable!("a Ref"),
    }
}

fn atom(v: &Value) -> usize {
    match v {
        Value::Int(i) => *i as usize,
        _ => unreachable!("an Atomic"),
    }
}

/// `compare_exchange(current, new, ..)`: `Ok(previous)` on a match, `Err(actual)` otherwise.
fn cas(it: &mut Interp, a: &mut [Value]) -> Value {
    let slot = &mut it.atoms[atom(&a[0])];
    let old = slot.clone();
    if old == a[1] {
        *slot = std::mem::take(&mut a[2]);
        data("Ok", "value", old)
    } else {
        data("Err", "error", old)
    }
}

/// A fetch operation: returns the previous value. An integer wraps to its type (6.2); a
/// `bool` takes only the bitwise operations.
fn rmw(it: &mut Interp, a: &mut [Value], f: fn(i128, i128) -> i128) -> Value {
    let i = atom(&a[0]);
    let slot = &mut it.atoms[i];
    let old = slot.clone();
    *slot = match (&old, &a[1]) {
        (Value::Int(x), Value::Int(y)) => {
            Value::Int(crate::bits::wrap_to(&it.atom_tys[i], f(*x, *y)))
        }
        (Value::Bool(x), Value::Bool(y)) => Value::Bool(f(*x as i128, *y as i128) != 0),
        _ => unreachable!("an Atomic of integers or bool"),
    };
    old
}

/// The park key of a task waiting on an atom: apart from channels and actors (R959).
const FUTEX_KEY: usize = 1 << 62;
/// The park key of a task waiting for a `Mutex` under schedule exploration (R304).
pub(crate) fn is_mutex_wait(key: usize) -> bool {
    (MUTEX_KEY..FUTEX_KEY).contains(&key)
}

const MUTEX_KEY: usize = 3 << 60;

/// Under schedule exploration (R304) a task at task level yields before a synchronizing
/// operation, and the operation runs when the explorer resumes it; whether it yielded.
fn preempt(it: &mut Interp) -> bool {
    if !it.park_ok || it.force || !crate::explore::yield_here() {
        return false;
    }
    it.park = Some((false, crate::explore::YIELD_KEY));
    true
}

/// `wait` and `notify` are for 32-bit atomics only (6.2).
fn word32(it: &Interp, i: usize, op: &str) -> R<()> {
    match &*it.atom_tys[i] {
        "u32" | "i32" => Ok(()),
        t => unsupported(format!("`Atomic.{op}` on a `{t}` atomic")),
    }
}

/// Release up to `count` tasks parked on atom `i`, oldest first.
fn notify(it: &mut Interp, i: usize, count: usize) -> Value {
    let mut n = 0;
    let mut k = 0;
    while k < it.futex.len() && n < count {
        if it.futex[k].1 == i {
            let (p, _) = it.futex.remove(k);
            it.woken.push(p);
            n += 1;
        } else {
            k += 1;
        }
    }
    if n > 0 {
        it.progress += 1;
    }
    Value::Unit
}

pub(crate) fn chan(v: &Value) -> usize {
    match v {
        Value::Data { fields, .. } => match fields[0].1 {
            Value::Int(c) => c as usize,
            _ => unreachable!("a channel end or an actor"),
        },
        _ => unreachable!("a channel end or an actor"),
    }
}

/// A branch of a `par concurrent` at task level parks and the VM switches to another task (R390).
/// Elsewhere nothing can end the wait: under a deadline it fails with `Timeout` at the deadline
/// (9.4). Without one, every task parked or no task at all is a global deadlock (R396); a wait
/// in a call nested in a task stops the run.
fn blocked(it: &mut Interp, op: &str, chan: usize) -> R<Result<Value, Value>> {
    if it.park_ok && !it.force {
        it.park = Some((op == "recv", chan));
        return Ok(Ok(Value::Unit));
    }
    match cut_wait(it)? {
        Some(t) => Ok(Err(t)),
        None if it.force || it.in_par == 0 => panic("deadlock"),
        None => unsupported(format!(
            "a `{op}` that waits on another task, in the interpreter"
        )),
    }
}

/// For an operation that nothing but the clock can end: waits for the deadline or the grace end
/// of a drain and returns its failure; `None` when neither is there (9.4).
pub(super) fn cut_wait(it: &mut Interp) -> R<Option<Value>> {
    if it.replaying() {
        let end = it.taken(Op::Wait, None)?;
        if end.is_some() || cut(it).is_some() {
            let end = it.must_take(Op::Wait, end)?;
            return it.cut_failure(end).map(Some);
        }
    }
    let t = wait_out(it)?;
    if let Some(t) = &t {
        it.ended(Op::Wait, end_of(t))?;
    }
    Ok(t)
}

/// A wait that cannot park leaves nothing else to run, so an idle actor runs a queued message
/// first, as it would at `par concurrent` quiescence (RFC 0056 D4); whether one ran.
fn idle_ran(vm: &mut Vm) -> R<bool> {
    if vm.it.park_ok && !vm.it.force {
        return Ok(false);
    }
    run_idle(vm)
}

/// Whether a send on channel `c` completes now. A rendezvous channel hands over only to a
/// receiver already waiting.
fn send_room(it: &Interp, c: usize) -> bool {
    let ch = &it.chans[c];
    if ch.cap == 0 {
        ch.q.len() < it.waiting_recv.iter().filter(|w| **w == c).count()
    } else {
        ch.q.len() < ch.cap
    }
}

/// The arm kinds in the low two bits of a `select_wait` key, the channel above: a receive that
/// is ready on a message or on close, a send, a receive that wants a message (`is Some(..)`), and
/// one that wants close (`is None`).
const SEL_RECV: i128 = 0;
const SEL_SEND: i128 = 1;
const SEL_VALUE: i128 = 2;

/// `select_wait` (15.3): the first arm in source order that is ready. A receive is ready with a
/// message queued or every sender gone, a send with room, a timer at its reading. Nothing is
/// consumed: the arm's own operation then runs and cannot block.
fn select_wait(vm: &mut Vm, a: &[Value]) -> R<Result<Value, Value>> {
    let (Value::List(keys), Value::List(at)) = (&a[0], &a[1]) else {
        return bad_args(STD_PRELUDE_SELECT_WAIT);
    };
    let keys: Vec<i128> = keys
        .iter()
        .map(|k| match k {
            Value::Int(n) => *n,
            _ => unreachable!("an arm key"),
        })
        .collect();
    let at: Vec<i128> = at
        .iter()
        .map(|t| match t {
            Value::Mono(n) => *n,
            _ => unreachable!("a monotonic reading"),
        })
        .collect();
    // The clock decides how a wait with a timer ends, so a trace file holds the end of each.
    let op = if at.is_empty() { Op::Point } else { Op::Select };
    if op == Op::Select && vm.it.replaying() {
        return replayed_select(vm, &keys, &at);
    }
    loop {
        if let Some(e) = cancelled(&mut vm.it, op)? {
            return Ok(Err(e));
        }
        crate::simfault::sweep(&mut vm.it)?;
        let now = mono_now(&vm.it);
        let mut timers = at.iter();
        let mut wake: Option<i128> = None;
        for (i, k) in keys.iter().enumerate() {
            let ready = if *k < 0 {
                let t = *timers.next().expect("a reading per timer arm");
                wake = Some(wake.map_or(t, |w| w.min(t)));
                t <= now
            } else {
                let ch = &vm.it.chans[(*k / 4) as usize];
                match *k % 4 {
                    SEL_RECV => ch.senders == 0 || !ch.q.is_empty(),
                    SEL_SEND => send_room(&vm.it, (*k / 4) as usize),
                    SEL_VALUE => !ch.q.is_empty(),
                    _ => ch.senders == 0 && ch.q.is_empty(),
                }
            };
            if ready {
                if op == Op::Select {
                    vm.it.ended(op, End::At(i as i64))?;
                }
                return Ok(Ok(Value::Int(i as i128)));
            }
        }
        if idle_ran(vm)? {
            continue;
        }
        let it = &mut vm.it;
        if park_select(it, &keys, wake) {
            return Ok(Ok(Value::Unit));
        }
        match (wake, cut(it)) {
            (Some(w), Some(d)) if d < w => {
                let failure = wait_until(it, d)?;
                it.ended(op, end_of(&failure))?;
                return Ok(Err(failure));
            }
            (Some(w), _) => advance_to(it, w)?,
            (None, _) => {
                let on = first_recv(&keys).unwrap_or(usize::MAX);
                return blocked(it, "select", on);
            }
        }
    }
}

/// The channel of the first receive arm.
fn first_recv(keys: &[i128]) -> Option<usize> {
    let k = keys.iter().find(|k| **k >= 0 && **k % 4 != SEL_SEND)?;
    Some((k / 4) as usize)
}

/// Parks the task of a `select` whose earliest timer is `wake`; whether it could.
fn park_select(it: &mut Interp, keys: &[i128], wake: Option<i128>) -> bool {
    if !it.park_ok || it.force {
        return false;
    }
    it.park = Some(first_recv(keys).map_or((false, usize::MAX), |c| (true, c)));
    it.park_timer = wake;
    true
}

/// `select_wait` with a timer arm in the replay of a trace file (R342): it ends at the poll and
/// on the arm that the file holds, and until then waits as it did in the run.
fn replayed_select(vm: &mut Vm, keys: &[i128], at: &[i128]) -> R<Result<Value, Value>> {
    loop {
        let poll = vm.it.poll(Op::Select);
        match vm.it.taken(Op::Select, Some(poll))? {
            Some(End::At(i)) => return Ok(Ok(Value::Int(i.into()))),
            Some(end) => return vm.it.cut_failure(end).map(Err),
            None if left(&vm.it) => return Ok(Err(std_failure("error", "Cancelled"))),
            None => {}
        }
        if idle_ran(vm)? {
            continue;
        }
        let wake = at.iter().min().copied();
        if park_select(&mut vm.it, keys, wake) {
            return Ok(Ok(Value::Unit));
        }
        let ends = vm.it.select_ends().filter(|p| *p == poll + 1);
        vm.it.must_take(Op::Select, ends)?;
        if let Some(w) = wake.filter(|_| !vm.it.clocks.is_empty()) {
            advance_to(&mut vm.it, w)?;
        }
    }
}

/// In a cancelled task a blocking operation fails `Cancelled` (9.4).
pub(super) fn cancelled(it: &mut Interp, op: Op) -> R<Option<Value>> {
    let poll = it.poll(op);
    let drained = if it.replaying() {
        it.taken(op, Some(poll))?
    } else {
        super::time::drain_end(it)
    };
    if let Some(end) = drained {
        if !it.replaying() {
            it.ended(op, end)?;
        }
        return it.failure(end).map(Some);
    }
    Ok(left(it).then(|| std_failure("error", "Cancelled")))
}

/// A task left a `par concurrent` block around the running one, which cancels it.
fn left(it: &Interp) -> bool {
    it.cancel.iter().skip(it.shield_floor).any(|c| *c)
}

/// What a send to a full mailbox does (R974).
#[derive(Clone, Copy, PartialEq)]
enum Policy {
    Block,
    DropOldest,
    DropNew,
    Reject,
}

/// A local actor (RFC 0056 D5): its state, `None` while a handler holds it, and its mailbox of
/// sent messages, each a closure that makes the handler call and the arguments it takes.
pub(crate) struct Actor {
    state: Option<Value>,
    capacity: usize,
    policy: Policy,
    mail: VecDeque<(Rc<Clo>, Value)>,
    /// A queued message is running, so the actor takes no other from its mailbox.
    running: bool,
    /// Each handler's take of the state not yet put back (R435): its task path and the start it
    /// took the state from, innermost last. Only a take from the running start of an actor that
    /// has not stopped holds the live state ([`Actor::holder`]); the others hold a state the
    /// actor dropped when it stopped, which is dropped when they put it back (#4230).
    holds: Vec<(Vec<usize>, i128)>,
    /// Why a failed handler or its supervisor stopped it, until it restarts (R977).
    pub(crate) stopped: Option<Value>,
    /// Starts so far, so neither a handler that took the state nor a `@reentrant` one that lent
    /// it can put back or retake across a restart.
    starts: i128,
    /// Why the last start stopped, for a `@reentrant` handler that lent it the state.
    ended: Option<Value>,
    /// The task paths of the `@reentrant` handlers that lent the state, innermost last, each
    /// marked once its retake failed.
    lent: Vec<(Vec<usize>, bool)>,
    /// The node it runs on (RFC 0063 D1).
    pub(crate) home: usize,
    child: Child,
}

impl Actor {
    /// Its queue is dropped and its state with it (R813).
    pub(crate) fn stop(&mut self, reason: Value) {
        self.stopped = Some(reason);
        self.state = None;
        self.mail.clear();
    }

    /// A take from start `start` holds the live state: the actor still runs that start.
    fn live(&self, start: i128) -> bool {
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

    pub(crate) fn child(&self) -> &Child {
        &self.child
    }

    /// A restart starts from `state` with an empty mailbox (R813, R958).
    pub(crate) fn restart_with(&mut self, state: Value) {
        self.ended = self.stopped.take();
        self.starts += 1;
        self.state = Some(state);
    }
}

/// A new actor with `state`, a child of the supervisor bound here (R957).
pub(crate) fn spawn(
    it: &mut Interp,
    home: usize,
    state: Value,
    cap: i128,
    restart: Restart,
    start: Option<Rc<Clo>>,
    policy: i128,
) -> R<Value> {
    if cap < 1 {
        return panic("contract.spawn_capacity");
    }
    let id = it.actors.len();
    let child = supervise::adopt(it, id, restart, start);
    it.actors.push(Actor {
        state: Some(state),
        capacity: cap as usize,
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
        home,
        child,
    });
    Ok(end("Actor", id))
}

/// `Stopped(reason)` (R977).
fn stopped(reason: &Value) -> Value {
    Value::Data {
        name: crate::std_origin::name("error", "Stopped"),
        fields: vec![("reason".into(), reason.clone())],
    }
}

/// `Crashed(error)`: the shown text of a handler's failure (R977).
pub(crate) fn crashed(e: &Value) -> Value {
    Value::Data {
        name: "Crashed".into(),
        fields: vec![(
            "error".into(),
            Value::Str(super::prelude::show(e, false).into()),
        )],
    }
}

/// A failed send gives back its arguments (R976).
fn undelivered(reason: Value, args: Value) -> Value {
    Value::Data {
        name: "Undelivered".into(),
        fields: vec![("reason".into(), reason), ("args".into(), args)],
    }
}

/// Run actor `id`'s oldest queued message if the actor is idle; whether one ran.
fn run_queued(vm: &mut Vm, id: usize) -> R<bool> {
    let a = &mut vm.it.actors[id];
    if a.running || a.state.is_none() || a.stopped.is_some() {
        return Ok(false);
    }
    let Some((m, args)) = a.mail.pop_front() else {
        return Ok(false);
    };
    a.running = true;
    // The message runs under this std frame, so it cannot park; the caller still may.
    let park_ok = vm.it.park_ok;
    let r = vm.apply_stored(&m, vec![args], "an actor message");
    vm.it.park_ok = park_ok;
    vm.it.actors[id].running = false;
    vm.it.progress += 1;
    r.map(|_| true)
}

/// Run one queued message of the first idle actor that has one; whether one ran.
pub(crate) fn run_idle(vm: &mut Vm) -> R<bool> {
    for id in 0..vm.it.actors.len() {
        if run_queued(vm, id)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Task `me` waits on actor `id`, keyed apart from channels (R959): it parks where it can.
/// Where it cannot, the call deadline ends the wait with `Timeout`: the enclosing scope's, or
/// 5 s after the wait began (9.6). `None` means it parked.
fn wait(it: &mut Interp, id: usize, me: &[usize], what: &str) -> R<Option<Value>> {
    if let Some(e) = cancelled(it, Op::Call)? {
        unwait(it, me);
        return Ok(Some(e));
    }
    if it.park_ok && !it.force {
        if !it.wait_since.iter().any(|(p, _)| p == me) {
            let now = mono_now(it);
            it.wait_since.push((me.to_vec(), now));
        }
        it.park = Some((false, usize::MAX - 1 - id));
        return Ok(None);
    }
    let since = it.wait_since.iter().find(|(p, _)| p == me).map(|w| w.1);
    let d = match super::time::deadline(it) {
        Some(d) => d,
        None if it.force || it.in_par == 0 => {
            since.unwrap_or_else(|| mono_now(it)) + DEFAULT_DEADLINE
        }
        None => {
            return unsupported(format!(
                "{what} that waits on a busy actor, in the interpreter"
            ));
        }
    };
    // A drain's grace end cuts the wait when it comes first.
    let d = cut(it).map_or(d, |c| c.min(d));
    unwait(it, me);
    if it.replaying() {
        let end = it.taken(Op::Wait, None)?;
        let end = it.must_take(Op::Wait, end)?;
        return it.cut_failure(end).map(Some);
    }
    let failure = wait_until(it, d)?;
    it.ended(Op::Wait, end_of(&failure))?;
    Ok(Some(failure))
}

/// The deadline of a `call` or a `Block` send outside every deadline scope (9.6).
const DEFAULT_DEADLINE: i128 = 5_000_000_000;

/// Another handler holds actor `id`: the caller `me` waits until it is free (R397). `None` means
/// it parked.
fn wait_call(it: &mut Interp, id: usize, me: Vec<usize>) -> R<Option<Value>> {
    if it.park_ok && !it.force && !it.actor_waits.iter().any(|(p, _)| *p == me) {
        it.actor_waits.push((me.clone(), id));
    }
    wait(it, id, &me, "a handler call")
}

/// Task `me` takes actor `id`'s state for a handler, or fails; `None` means it parked to wait
/// for the handler holding it (R397).
fn take_state(vm: &mut Vm, id: usize, me: Vec<usize>) -> R<Option<Result<Value, Value>>> {
    if let Some(k) = vm.it.doomed.iter().position(|p| *p == me) {
        vm.it.doomed.swap_remove(k);
        unwait(&mut vm.it, &me);
        return Ok(Some(Err(std_failure("error", "Deadlock"))));
    }
    if let Some(r) = &vm.it.actors[id].stopped {
        let e = stopped(r);
        unwait(&mut vm.it, &me);
        return Ok(Some(Err(e)));
    }
    if let Some(s) = vm.it.actors[id].state.take() {
        let a = &mut vm.it.actors[id];
        a.holds.push((me.clone(), a.starts));
        unwait(&mut vm.it, &me);
        return Ok(Some(Ok(s)));
    }
    if let Some(e) = cancelled(&mut vm.it, Op::Call)? {
        unwait(&mut vm.it, &me);
        return Ok(Some(Err(e)));
    }
    match cycle(&vm.it, &me, id) {
        Some(y) if y == me => {
            unwait(&mut vm.it, &me);
            return Ok(Some(Err(std_failure("error", "Deadlock"))));
        }
        Some(y) if !vm.it.doomed.contains(&y) => {
            vm.it.doomed.push(y);
            vm.it.progress += 1;
        }
        _ => {}
    }
    Ok(wait_call(&mut vm.it, id, me)?.map(Err))
}

fn unwait(it: &mut Interp, me: &[usize]) {
    it.actor_waits.retain(|(p, _)| p != me);
    it.wait_since.retain(|(p, _)| p != me);
}

/// Task `me`'s innermost take of actor `id`'s state ends with `state` after a handler ran: the
/// live state goes back to the actor, a stale one is dropped, never replacing a restart's
/// (#4230). The start the take was from.
fn give_back(it: &mut Interp, id: usize, me: &[usize], state: Value) -> i128 {
    let a = &mut it.actors[id];
    let k = a
        .take_of(me)
        .expect("a handler puts back only a state it took");
    let (_, since) = a.holds.remove(k);
    if a.live(since) {
        a.state = Some(state);
    }
    it.progress += 1;
    since
}

/// The youngest caller of a wait cycle that `me` closes by waiting on actor `id`, if it closes
/// one (RFC 0056 D6). Each actor's holder waits for the actor it is parked on, and a task waits
/// for the tasks of its own `par concurrent` blocks, whose paths extend its own.
fn cycle(it: &Interp, me: &[usize], id: usize) -> Option<Vec<usize>> {
    let mut callers = vec![me.to_vec()];
    let mut at = id;
    for _ in 0..=it.actors.len() {
        let h = it.actors[at].holder()?;
        if callers.iter().any(|c| c.starts_with(h)) {
            return callers.into_iter().max();
        }
        at = it.actor_waits.iter().find(|(p, _)| p == h)?.1;
        callers.push(h.clone());
    }
    None
}

pub(crate) fn failure(name: &str) -> Value {
    Value::Data {
        name: name.into(),
        fields: Vec::new(),
    }
}

/// A failure with no fields of std module `module`'s record `name`, by the name it carries in
/// the running program (`crate::std_origin`, #4188).
pub(crate) fn std_failure(module: &str, name: &str) -> Value {
    Value::Data {
        name: crate::std_origin::name(module, name),
        fields: Vec::new(),
    }
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_ACTOR_SPAWN,
        Bind::Vm(|vm, _, a| match a {
            [state, Value::Int(cap)] => {
                let home = crate::cluster::current(&vm.it, &vm.task_path);
                let s = std::mem::take(state);
                spawn(&mut vm.it, home, s, *cap, Restart::Temporary, None, 0)
            }
            _ => bad_args(STD_ACTOR_SPAWN),
        }),
    ),
    (
        STD_ACTOR_SPAWN_AS,
        Bind::Vm(|vm, _, a| match a {
            [state, Value::Int(cap), Value::Int(policy)] => {
                let home = crate::cluster::current(&vm.it, &vm.task_path);
                let s = std::mem::take(state);
                spawn(&mut vm.it, home, s, *cap, Restart::Temporary, None, *policy)
            }
            _ => bad_args(STD_ACTOR_SPAWN_AS),
        }),
    ),
    (STD_ACTOR_SEND_ONLY, Bind::Plain(|a| Ok(a[0].clone()))),
    (
        STD_ACTOR_TAKE,
        Bind::Vm(|vm, _, a| {
            // A handler call takes the state, so the explorer orders it against the other
            // tasks' calls and sends (R304, R397).
            if preempt(&mut vm.it) {
                return Ok(Value::Unit);
            }
            let id = chan(&a[0]);
            let me = vm.task_path.clone();
            if let Some(e) = crate::simfault::refused(&mut vm.it, &me) {
                return Ok(data("Err", "error", e));
            }
            // A call is a barrier: the actor runs every message queued before it (R813).
            if !vm.it.doomed.contains(&me) {
                while run_queued(vm, id)? {}
            }
            Ok(match take_state(vm, id, me.clone())? {
                None => {
                    crate::simfault::forget(&mut vm.it, &me);
                    Value::Unit
                }
                Some(Ok(s)) => {
                    let home = vm.it.actors[id].home;
                    crate::cluster::enter(&mut vm.it, me, home);
                    data("Ok", "value", s)
                }
                Some(Err(e)) => {
                    crate::simfault::forget(&mut vm.it, &me);
                    data("Err", "error", e)
                }
            })
        }),
    ),
    (
        STD_ACTOR_LEND,
        Bind::Vm(|vm, _, a| {
            let id = chan(&a[0]);
            let me = vm.task_path.clone();
            let since = give_back(&mut vm.it, id, &me, std::mem::take(&mut a[1]));
            vm.it.actors[id].lent.push((me, false));
            Ok(Value::Int(since))
        }),
    ),
    (
        STD_ACTOR_RETAKE,
        Bind::VmFallible(|vm, _, a| {
            // A `@reentrant` handler takes the state back after its suspension, as a call takes
            // it (R304, R397).
            if preempt(&mut vm.it) {
                return Ok(Ok(Value::Unit));
            }
            let (id, me) = (chan(&a[0]), vm.task_path.clone());
            let Value::Int(since) = a[1] else {
                return bad_args(STD_ACTOR_RETAKE);
            };
            let act = &vm.it.actors[id];
            let r = if act.starts != since && act.stopped.is_none() {
                let ended = act.ended.as_ref().expect("a restarted actor stopped first");
                Err(stopped(ended))
            } else {
                match take_state(vm, id, me.clone())? {
                    None => return Ok(Ok(Value::Unit)),
                    Some(r) => r,
                }
            };
            let lent = &mut vm.it.actors[id].lent;
            let k = lent
                .iter()
                .rposition(|(p, _)| *p == me)
                .expect("lent first");
            match r {
                Ok(s) => {
                    lent.remove(k);
                    a[2] = s;
                    Ok(Ok(Value::Unit))
                }
                Err(e) => {
                    lent[k].1 = true;
                    Ok(Err(e))
                }
            }
        }),
    ),
    (
        STD_ACTOR_SEND,
        Bind::VmFallible(|vm, _, a| {
            // Admission orders a message in the mailbox, with no order across senders (9.6), so
            // the explorer chooses which sender's message is admitted first (R304).
            if preempt(&mut vm.it) {
                return Ok(Ok(Value::Unit));
            }
            let id = chan(&a[0]);
            let me = vm.task_path.clone();
            if let Some(e) = crate::simfault::lost_send(&mut vm.it, &me) {
                return Ok(Err(undelivered(e, std::mem::take(&mut a[1]))));
            }
            if let Some(r) = &vm.it.actors[id].stopped {
                let e = stopped(r);
                return Ok(Err(undelivered(e, std::mem::take(&mut a[1]))));
            }
            let full = |it: &Interp| it.actors[id].mail.len() >= it.actors[id].capacity;
            if full(&vm.it) {
                match vm.it.actors[id].policy {
                    Policy::Reject => {
                        return Ok(Err(undelivered(
                            std_failure("actor", "Full"),
                            std::mem::take(&mut a[1]),
                        )));
                    }
                    Policy::DropNew => return Ok(Ok(Value::Unit)),
                    Policy::DropOldest => {
                        vm.it.actors[id].mail.pop_front();
                    }
                    // A full mailbox parks a `Block` sender, so the actor runs its oldest
                    // message first; waiting is a cancellation point (9.6).
                    Policy::Block => {
                        if let Some(c) = cancelled(&mut vm.it, Op::Point)? {
                            unwait(&mut vm.it, &me);
                            return Ok(Err(undelivered(c, std::mem::take(&mut a[1]))));
                        }
                        if !run_queued(vm, id)? {
                            let me = vm.task_path.clone();
                            return Ok(match wait(&mut vm.it, id, &me, "a send")? {
                                Some(t) => Err(undelivered(t, std::mem::take(&mut a[1]))),
                                None => Ok(Value::Unit),
                            });
                        }
                    }
                }
            }
            let me = vm.task_path.clone();
            unwait(&mut vm.it, &me);
            let Value::Closure(m) = std::mem::take(&mut a[2]) else {
                return bad_args(STD_ACTOR_SEND);
            };
            let args = std::mem::take(&mut a[1]);
            vm.it.actors[id].mail.push_back((m, args));
            vm.it.progress += 1;
            Ok(Ok(Value::Unit))
        }),
    ),
    (
        STD_ACTOR_PUT,
        Bind::Vm(|vm, _, a| {
            let me = vm.task_path.clone();
            crate::cluster::leave(&mut vm.it, &me);
            give_back(&mut vm.it, chan(&a[0]), &me, std::mem::take(&mut a[1]));
            Ok(Value::Unit)
        }),
    ),
    (
        STD_ACTOR_SETTLE,
        Bind::Vm(|vm, _, a| {
            let id = chan(&a[0]);
            let me = vm.task_path.clone();
            let outcome = std::mem::take(&mut a[2]);
            crate::cluster::leave(&mut vm.it, &me);
            let failed = match &outcome {
                Value::Data { name, fields } if name == "Err" => Some(crashed(&fields[0].1)),
                _ => None,
            };
            let act = &mut vm.it.actors[id];
            if let Some(k) = act.take_of(&me) {
                // A handler that took the state from a start that stopped meanwhile stops
                // nothing: its state is dropped (#4230).
                let live = act.live(act.holds[k].1);
                give_back(&mut vm.it, id, &me, std::mem::take(&mut a[1]));
                if !live {
                    return Ok(outcome);
                }
            } else {
                // A `@reentrant` handler failed while it lent the state, which stays with the
                // actor, or its retake failed and it holds nothing to settle.
                let k = act.lent.iter().rposition(|(p, _)| *p == me);
                if k.is_none_or(|k| act.lent.remove(k).1) {
                    return Ok(outcome);
                }
            }
            // A failed handler may have left the state half updated, so it stops the actor;
            // the caller still gets the failure (RFC 0060 D3).
            if let Some(reason) = failed {
                supervise::crash(vm, id, reason)?;
            }
            Ok(outcome)
        }),
    ),
    (
        STD_ACTOR_REPLY,
        Bind::CapFallible(|_, a| match std::mem::take(&mut a[0]) {
            Value::Data { name, mut fields } => {
                let v = fields.pop().expect("a result payload").1;
                Ok(if name == "Ok" { Ok(v) } else { Err(v) })
            }
            _ => bad_args(STD_ACTOR_REPLY),
        }),
    ),
    (STD_ACTOR_SHARE, Bind::Plain(|a| Ok(a[0].clone()))),
    (
        STD_CHAN_CHANNEL,
        Bind::Cap(|it, a| match a {
            [Value::Int(cap)] => {
                it.chans.push(Chan::new(*cap as usize, 1));
                let c = it.chans.len() - 1;
                Ok(Value::Tuple(vec![end("Sender", c), end("Receiver", c)]))
            }
            _ => bad_args(STD_CHAN_CHANNEL),
        }),
    ),
    (
        STD_CHAN_RECEIVER_RECV,
        Bind::VmFallible(|vm, _, a| {
            if preempt(&mut vm.it) {
                return Ok(Ok(Value::Unit));
            }
            let c = chan(&a[0]);
            loop {
                if let Some(e) = cancelled(&mut vm.it, Op::Point)? {
                    return Ok(Err(e));
                }
                crate::simfault::sweep(&mut vm.it)?;
                if let Some(v) = vm.it.chans[c].q.pop_front() {
                    vm.it.progress += 1;
                    return Ok(Ok(crate::native::opt(Some(v))));
                }
                if vm.it.chans[c].senders == 0 {
                    return Ok(Ok(crate::native::opt(None)));
                }
                if !idle_ran(vm)? {
                    return blocked(&mut vm.it, "recv", c);
                }
            }
        }),
    ),
    (
        STD_CHAN_RECEIVER_TRY_RECV,
        Bind::VmFallible(|vm, _, a| {
            if preempt(&mut vm.it) {
                return Ok(Ok(Value::Unit));
            }
            let c = chan(&a[0]);
            if let Some(e) = cancelled(&mut vm.it, Op::Point)? {
                return Ok(Err(e));
            }
            crate::simfault::sweep(&mut vm.it)?;
            if let Some(v) = vm.it.chans[c].q.pop_front() {
                vm.it.progress += 1;
                return Ok(Ok(Value::Data {
                    name: "Got".into(),
                    fields: vec![("value".into(), v)],
                }));
            }
            Ok(Ok(failure(if vm.it.chans[c].senders == 0 {
                "Closed"
            } else {
                "Empty"
            })))
        }),
    ),
    (
        STD_CHAN_RECEIVER_SELECT_KEY,
        Bind::Plain(|a| Ok(Value::Int(4 * chan(&a[0]) as i128 + SEL_RECV))),
    ),
    (
        STD_CHAN_SENDER_SELECT_KEY,
        Bind::Plain(|a| Ok(Value::Int(4 * open_sender(&a[0])? as i128 + SEL_SEND))),
    ),
    (
        STD_CHAN_SENDER_CLOSE,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            drop_sender(it, &a[0]);
            a[0] = Value::Data {
                name: "Sender".into(),
                fields: vec![("chan".into(), Value::Int(CLOSED_SENDER))],
            };
            Ok(Value::Unit)
        }),
    ),
    (
        STD_PRELUDE_SELECT_WAIT,
        Bind::VmFallible(|vm, _, a| {
            if preempt(&mut vm.it) {
                return Ok(Ok(Value::Unit));
            }
            select_wait(vm, a)
        }),
    ),
    (
        STD_CHAN_RECEIVER_SHARE,
        Bind::Plain(|_| unsupported("`std.chan.receiver.share` in the interpreter")),
    ),
    (
        STD_CHAN_SENDER_SEND,
        Bind::VmFallible(|vm, _, a| {
            if preempt(&mut vm.it) {
                return Ok(Ok(Value::Unit));
            }
            let c = open_sender(&a[0])?;
            loop {
                let it = &mut vm.it;
                if let Some(e) = cancelled(it, Op::Point)? {
                    return Ok(Err(e));
                }
                if send_room(it, c) {
                    it.chans[c].q.push_back(std::mem::take(&mut a[1]));
                    it.progress += 1;
                    return Ok(Ok(Value::Unit));
                }
                if !idle_ran(vm)? {
                    return blocked(&mut vm.it, "send", c);
                }
            }
        }),
    ),
    (
        STD_CHAN_SENDER_TRY_SEND,
        Bind::VmFallible(|vm, _, a| {
            if preempt(&mut vm.it) {
                return Ok(Ok(Value::Unit));
            }
            let c = open_sender(&a[0])?;
            let it = &mut vm.it;
            if let Some(e) = cancelled(it, Op::Point)? {
                return Ok(Err(e));
            }
            if !send_room(it, c) {
                return Ok(Err(Value::Data {
                    name: crate::std_origin::name("chan", "Full"),
                    fields: vec![("value".into(), std::mem::take(&mut a[1]))],
                }));
            }
            it.chans[c].q.push_back(std::mem::take(&mut a[1]));
            it.progress += 1;
            Ok(Ok(Value::Unit))
        }),
    ),
    (
        STD_CHAN_SENDER_SHARE,
        Bind::Plain(|_| unsupported("`std.chan.sender.share` in the interpreter")),
    ),
    (
        STD_RC_SHARE,
        Bind::Plain(|_| unsupported("`std.rc.share` in the interpreter")),
    ),
    (
        STD_RC_STRONG_COUNT,
        Bind::Plain(|_| unsupported("`std.rc.strong_count` in the interpreter")),
    ),
    (
        STD_SYNC_ARC_SHARE,
        Bind::Plain(|_| unsupported("`std.sync.arc.share` in the interpreter")),
    ),
    (
        STD_SYNC_ARC_STRONG_COUNT,
        Bind::Plain(|_| unsupported("`std.sync.arc.strong_count` in the interpreter")),
    ),
    (
        STD_SYNC_MUTEX_MUTEX,
        Bind::Cap(|it, a| {
            it.mutexes.push((std::mem::take(&mut a[0]), false));
            Ok(Value::Int(it.mutexes.len() as i128 - 1))
        }),
    ),
    (
        STD_SYNC_MUTEX_LOCK,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            let i = atom(&a[0]);
            // Under schedule exploration a task can be preempted holding the guard, so a task
            // that finds the mutex held waits for the unlock (R304); when every task waits, the
            // scheduler forces one and it reports the deadlock.
            if it.mutexes[i].1 && crate::explore::active() && it.park_ok {
                if it.force {
                    return panic("deadlock");
                }
                it.park = Some((false, MUTEX_KEY + i));
                return Ok(Value::Unit);
            }
            let m = &mut it.mutexes[i];
            if m.1 {
                return panic("deadlock.mutex_relock");
            }
            m.1 = true;
            Ok(a[0].clone())
        }),
    ),
    (
        STD_SYNC_MUTEX_INTO_INNER,
        Bind::Cap(|it, a| Ok(std::mem::take(&mut it.mutexes[atom(&a[0])].0))),
    ),
    (
        STD_SYNC_MUTEX_TRY_LOCK,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            let m = &mut it.mutexes[atom(&a[0])];
            if m.1 {
                return Ok(Value::Data {
                    name: "None".into(),
                    fields: Vec::new(),
                });
            }
            m.1 = true;
            Ok(data("Some", "value", a[0].clone()))
        }),
    ),
    (
        STD_SYNC_MUTEX_GUARD_GET,
        Bind::Cap(|it, a| Ok(it.mutexes[atom(&a[0])].0.clone())),
    ),
    (
        STD_SYNC_MUTEX_GUARD_SET,
        Bind::Cap(|it, a| {
            it.mutexes[atom(&a[0])].0 = std::mem::take(&mut a[1]);
            Ok(Value::Unit)
        }),
    ),
    (
        STD_SYNC_MUTEX_GUARD_REPLACE,
        Bind::Cap(|it, a| {
            let v = std::mem::take(&mut a[1]);
            Ok(std::mem::replace(&mut it.mutexes[atom(&a[0])].0, v))
        }),
    ),
    (
        STD_SYNC_ATOMIC_ATOMIC,
        Bind::Cap(|it, a| {
            it.atoms.push(std::mem::take(&mut a[0]));
            it.atom_tys.push(match &a[1] {
                Value::Str(t) => t.clone(),
                _ => "".into(),
            });
            Ok(Value::Int(it.atoms.len() as i128 - 1))
        }),
    ),
    (
        STD_SYNC_ATOMIC_LOAD,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(it.atoms[atom(&a[0])].clone())
        }),
    ),
    (
        STD_SYNC_ATOMIC_STORE,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            it.atoms[atom(&a[0])] = std::mem::take(&mut a[1]);
            Ok(Value::Unit)
        }),
    ),
    (
        STD_SYNC_ATOMIC_SWAP,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            let v = std::mem::take(&mut a[1]);
            Ok(std::mem::replace(&mut it.atoms[atom(&a[0])], v))
        }),
    ),
    (
        STD_SYNC_ATOMIC_COMPARE_EXCHANGE,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(cas(it, a))
        }),
    ),
    (
        STD_SYNC_ATOMIC_COMPARE_EXCHANGE_WEAK,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(cas(it, a))
        }),
    ),
    (
        STD_SYNC_ATOMIC_FETCH_ADD,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(rmw(it, a, |x, y| x + y))
        }),
    ),
    (
        STD_SYNC_ATOMIC_FETCH_SUB,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(rmw(it, a, |x, y| x - y))
        }),
    ),
    (
        STD_SYNC_ATOMIC_FETCH_AND,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(rmw(it, a, |x, y| x & y))
        }),
    ),
    (
        STD_SYNC_ATOMIC_FETCH_OR,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(rmw(it, a, |x, y| x | y))
        }),
    ),
    (
        STD_SYNC_ATOMIC_FETCH_XOR,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(rmw(it, a, |x, y| x ^ y))
        }),
    ),
    (
        STD_SYNC_ATOMIC_FETCH_MAX,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(rmw(it, a, i128::max))
        }),
    ),
    (
        STD_SYNC_ATOMIC_FETCH_MIN,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            Ok(rmw(it, a, i128::min))
        }),
    ),
    (
        STD_SYNC_ATOMIC_INTO_INNER,
        Bind::Cap(|it, a| Ok(it.atoms[atom(&a[0])].clone())),
    ),
    (
        STD_SYNC_ATOMIC_WAIT,
        Bind::VmFallible(|vm, _, a| {
            if preempt(&mut vm.it) {
                return Ok(Ok(Value::Unit));
            }
            let (i, expected) = (atom(&a[0]), a[1].clone());
            word32(&vm.it, i, "wait")?;
            let me = vm.task_path.clone();
            loop {
                let it = &mut vm.it;
                if let Some(e) = cancelled(it, Op::Point)? {
                    it.futex.retain(|(p, _)| *p != me);
                    it.woken.retain(|p| *p != me);
                    return Ok(Err(e));
                }
                if let Some(k) = it.woken.iter().position(|p| *p == me) {
                    it.woken.remove(k);
                    return Ok(Ok(Value::Unit));
                }
                if it.atoms[i] != expected {
                    it.futex.retain(|(p, _)| *p != me);
                    return Ok(Ok(Value::Unit));
                }
                if !it.futex.iter().any(|(p, _)| *p == me) {
                    it.futex.push((me.clone(), i));
                }
                if !idle_ran(vm)? {
                    let r = blocked(&mut vm.it, "wait", FUTEX_KEY + i);
                    if matches!(r, Ok(Err(_))) {
                        vm.it.futex.retain(|(p, _)| *p != me);
                    }
                    return r;
                }
            }
        }),
    ),
    (
        STD_SYNC_ATOMIC_NOTIFY_ONE,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            word32(it, atom(&a[0]), "notify_one")?;
            Ok(notify(it, atom(&a[0]), 1))
        }),
    ),
    (
        STD_SYNC_ATOMIC_NOTIFY_ALL,
        Bind::Cap(|it, a| {
            if preempt(it) {
                return Ok(Value::Unit);
            }
            word32(it, atom(&a[0]), "notify_all")?;
            Ok(notify(it, atom(&a[0]), usize::MAX))
        }),
    ),
    (STD_SYNC_ATOMIC_FENCE, Bind::Plain(|_| Ok(Value::Unit))),
    (
        STD_SYNC_ATOMIC_COMPILER_FENCE,
        Bind::Plain(|_| Ok(Value::Unit)),
    ),
    (
        STD_SYNC_CELL_GET,
        Bind::Plain(|_| unsupported("`std.sync.cell.get` in the interpreter")),
    ),
    (
        STD_SYNC_CELL_SET,
        Bind::Plain(|_| unsupported("`std.sync.cell.set` in the interpreter")),
    ),
    (
        STD_ARENA_ALLOC,
        Bind::Cap(|it, a| {
            let Value::Arena(t) = &a[0] else {
                unreachable!("an arena")
            };
            let (arena, a1) = (t.id, std::mem::take(&mut a[1]));
            let slots = &mut it.arenas[arena].slots;
            slots.push(a1);
            Ok(Value::Tuple(vec![
                Value::Int(arena as i128),
                Value::Int(slots.len() as i128 - 1),
            ]))
        }),
    ),
    (
        STD_ARENA_ARENA,
        Bind::Cap(|it, _| {
            // A dead arena's slots are freed when the next one is made.
            loop {
                let id = it.reclaim_arenas.borrow_mut().pop();
                let Some(id) = id else { break };
                it.check_host_time()?;
                for _ in 0..it.arenas[id].slots.len().div_ceil(256) {
                    it.budget_step()?;
                }
                it.arenas[id].slots = Vec::new();
            }
            let dead = Rc::new(Cell::new(false));
            it.arenas.push(ArenaSlots {
                slots: Vec::new(),
                dead: dead.clone(),
            });
            Ok(Value::Arena(Rc::new(ArenaToken {
                id: it.arenas.len() - 1,
                dead,
                reclaim: it.reclaim_arenas.clone(),
            })))
        }),
    ),
    (
        STD_ARENA_REF_GET,
        Bind::Cap(|it, a| {
            let (arena, slot) = slot_of(&a[0]);
            live(it, arena)?;
            Ok(it.arenas[arena].slots[slot].clone())
        }),
    ),
    (
        STD_ARENA_REF_SET,
        Bind::Cap(|it, a| {
            let (arena, slot) = slot_of(&a[0]);
            live(it, arena)?;
            it.arenas[arena].slots[slot] = std::mem::take(&mut a[1]);
            Ok(Value::Unit)
        }),
    ),
    (
        STD_LATTICE_GET,
        Bind::Plain(|_| unsupported("`std.lattice.get` in the interpreter")),
    ),
    (
        STD_LATTICE_MAX_VALUE,
        Bind::Plain(|_| unsupported("`std.lattice.max.value` in the interpreter")),
    ),
    (
        STD_LATTICE_MAX_OF,
        Bind::Plain(|_| unsupported("`std.lattice.max_of` in the interpreter")),
    ),
    (
        STD_LATTICE_PUT,
        Bind::Plain(|_| unsupported("`std.lattice.put` in the interpreter")),
    ),
    (
        STD_EVENTED_SCHED,
        Bind::Plain(|_| unsupported("`std.evented.sched` in the interpreter")),
    ),
    (
        STD_SCHED_POOL,
        Bind::Plain(|_| unsupported("`std.sched.pool` in the interpreter")),
    ),
    (
        STD_SCHED_SEQUENTIAL,
        Bind::Plain(|_| {
            Ok(Value::Data {
                name: "Sequential".into(),
                fields: Vec::new(),
            })
        }),
    ),
    // Every task already runs on the thread that runs `main` (RFC 0135 D5).
    (
        STD_SCHED_MAIN_THREAD,
        Bind::Plain(|_| {
            Ok(Value::Data {
                name: "MainThread".into(),
                fields: Vec::new(),
            })
        }),
    ),
];

#[cfg(test)]
#[test]
fn cancelled_actor_wait_withdraws_registrations() {
    let mut out = std::io::sink();
    let mut it = Interp::new(&mut out);
    let me = vec![1];
    it.park_ok = true;
    assert!(wait_call(&mut it, 0, me.clone()).unwrap().is_none());
    assert!(!it.actor_waits.is_empty());
    it.park = None;
    it.cancel.push(true);
    assert_eq!(
        wait_call(&mut it, 0, me).unwrap(),
        Some(std_failure("error", "Cancelled"))
    );
    assert!(it.actor_waits.is_empty() && it.wait_since.is_empty() && it.park.is_none());
}

#[cfg(test)]
#[test]
fn only_retired_arenas_are_reclaimed() {
    use yan_std::registry::id::STD_ARENA_ARENA;
    let mut out = std::io::sink();
    let mut it = Interp::new(&mut out);
    let Some(Bind::Cap(arena)) = crate::bind::get(STD_ARENA_ARENA) else {
        panic!("arena bind")
    };
    let old = arena(&mut it, &mut []).unwrap();
    let live = arena(&mut it, &mut []).unwrap();
    it.arenas[0].slots.push(Value::Int(1));
    it.arenas[1].slots.push(Value::Int(2));
    drop(old);
    let next = arena(&mut it, &mut []).unwrap();
    assert!(it.arenas[0].dead.get() && it.arenas[0].slots.is_empty());
    assert_eq!(it.arenas[1].slots, [Value::Int(2)]);
    assert!(it.reclaim_arenas.borrow().is_empty());
    drop((live, next));
}
