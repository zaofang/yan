//! `std.chan` for native code (RFC 0043): a channel is one block shared by its `Sender` and its
//! `Receiver`, holding a FIFO of element slots, freed with its last end. An operation that
//! cannot proceed parks its task (`sched`); outside a task, or with every task parked, nothing
//! can end the wait, which is a global deadlock (R396).

#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::sched;
use crate::waits::{End, Op, failed};

use crate::os::HashMap;
use crate::os::{Mutex, OnceLock};
use alloc::collections::VecDeque;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

struct Chan {
    cap: usize,
    layout: Layout,
    q: VecDeque<u64>,
    senders: u64,
    receivers: u64,
}

impl Chan {
    fn stride(&self) -> usize {
        self.layout.words.max(1)
    }

    fn len(&self) -> usize {
        self.q.len() / self.stride()
    }

    fn ends(&mut self, sender: bool) -> &mut u64 {
        if sender {
            &mut self.senders
        } else {
            &mut self.receivers
        }
    }
}

/// The compiler's element layout identity and the number of slots available in the buffer.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Layout {
    pub id: u64,
    pub words: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    InvalidHandle,
    WrongEnd,
    WrongLayout,
    InvalidBuffer,
    InvalidSelect,
    TooManyEnds,
    IdsExhausted,
}

type Result<T> = core::result::Result<T, Error>;

pub const SENDER: u64 = 4;

/// Select uses bits 0 and 1. Bit 2 records the endpoint kind, and the higher bits are a
/// generation that is never recycled, including when an endpoint is shared.
static NEXT: AtomicU64 = AtomicU64::new(1 << 61);
fn channels() -> &'static Mutex<Channels> {
    static CHANNELS: OnceLock<Mutex<Channels>> = OnceLock::new();
    CHANNELS.get_or_init(Mutex::default)
}

#[derive(Default)]
struct Channels {
    channels: HashMap<u64, Chan>,
    ends: HashMap<u64, u64>,
}

fn next_id() -> Result<u64> {
    NEXT.fetch_update(Relaxed, Relaxed, |n| {
        n.checked_add(8).filter(|&n| n <= i64::MAX as u64)
    })
    .map_err(|_| Error::IdsExhausted)
}

impl Channels {
    fn lookup(
        &mut self,
        end: u64,
        sender: Option<bool>,
        layout: Option<Layout>,
    ) -> Result<(u64, &mut Chan)> {
        let id = *self.ends.get(&end).ok_or(Error::InvalidHandle)?;
        let c = self.channels.get_mut(&id).expect("live endpoint's channel");
        if sender.is_some_and(|s| s != (end & SENDER != 0)) {
            return Err(Error::WrongEnd);
        }
        if layout.is_some_and(|l| l != c.layout) {
            return Err(Error::WrongLayout);
        }
        Ok((id, c))
    }
}

pub fn check(end: u64, sender: Option<bool>, layout: Option<Layout>) -> Result<()> {
    channels()
        .lock()
        .expect("channel table")
        .lookup(end, sender, layout)
        .map(|_| ())
}

/// The common scheduler key of a live endpoint, including its shared copies.
pub fn channel_key(end: u64) -> Result<u64> {
    channels()
        .lock()
        .expect("channel table")
        .lookup(end, None, None)
        .map(|(id, _)| id)
}

pub(crate) fn checked<T>(result: Result<T>) -> T {
    result.unwrap_or_else(|err| {
        crate::abi::panic_with("contract", &format!("invalid channel operation: {err:?}"))
    })
}

/// The pool releases blocks owned by discarded arms without running their drop glue.
unsafe fn release(id: usize) {
    let mut table = channels().lock().expect("channel table");
    table.channels.remove(&(id as u64));
    table.ends.retain(|_, channel| *channel != id as u64);
}

/// The panic site of a wait's `status` that ends the run: `deadlock` for [`DEADLOCK`],
/// `shutdown` for [`SHUTDOWN`]; `None` for every status the wait's caller acts on. The Rust API
/// returns these statuses and never raises them, so its caller, native code through [`raised`]
/// or the checked interpreter, raises the panic (#4225, #4232).
pub fn ending(status: u64) -> Option<&'static str> {
    match status {
        DEADLOCK => Some("deadlock"),
        SHUTDOWN => Some("shutdown"),
        _ => None,
    }
}

/// `status` from a wait for native code: one that ends the run ([`ending`]) is raised as its
/// panic at the runtime entry point, so that a caller of the Rust API, such as the checked
/// interpreter, raises it as its own panic and the process goes on (#4225, #4232).
pub(crate) fn raised(status: u64) -> u64 {
    if let Some(k) = ending(status) {
        // SAFETY: a static string.
        unsafe { crate::abi::yan_rt_panic(k.as_ptr(), k.len() as u64) }
    }
    status
}

/// Returns the receiver handle. The sender has the same ID with bit 2 set.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_chan_new(cap: u64, words: u64, layout: u64) -> u64 {
    let words = words as usize;
    let id = checked(next_id());
    let mut table = channels().lock().expect("channel table");
    table.channels.insert(
        id,
        Chan {
            cap: usize::try_from(cap).unwrap_or(usize::MAX),
            layout: Layout { id: layout, words },
            q: VecDeque::new(),
            senders: 1,
            receivers: 1,
        },
    );
    table.ends.insert(id, id);
    table.ends.insert(id | SENDER, id);
    drop(table);
    crate::heap::block_taken(id as usize, release);
    id
}

/// The status of an operation that parked its task: run it again when the task resumes.
pub const BLOCKED: u64 = 1;

/// The status of an operation in a cancelled task: it fails `Cancelled` (9.4).
pub const CANCELLED: u64 = 2;

/// The status of a `recv` on a closed, empty channel: it yields None (9.5).
pub const CLOSED: u64 = 3;

/// The status of a `try_recv` on an open channel with nothing queued, or a `try_send` on one
/// with no room (`Empty`, `Full`).
pub const NOT_READY: u64 = 4;

/// The status of a wait that nothing can end inside a deadline scope: it fails `Timeout` once
/// the deadline passes (9.4).
pub const TIMEOUT: u64 = 5;

/// The status of a wait that nothing can end: every task is blocked, outside every deadline
/// scope (R396). The native entry points raise it as the `deadlock` panic ([`raised`]) and never
/// return it; the Rust API returns it to its caller, which raises it as that panic.
pub const DEADLOCK: u64 = 11;

/// The status of a wait in a task still alive once the cancel grace after its drained scope's
/// cancel has passed: the run aborts with the `shutdown` panic (9.4, R1128). Like [`DEADLOCK`],
/// the native entry points raise it ([`raised`]) and the Rust API returns it (#4232).
pub const SHUTDOWN: u64 = 12;

/// A wait that cannot park leaves nothing else to run, so an idle actor runs a queued message
/// first, as it would at `par concurrent` quiescence (RFC 0056 D4): [`crate::actor::WORK`].
/// With no such message it waits out the enclosing deadline scope, and outside every scope it
/// is [`DEADLOCK`].
pub(crate) fn idle_or_deadlock() -> u64 {
    if crate::actor::yan_rt_actor_idle() == 0 {
        if crate::waits::replaying() {
            let cut = crate::deadline::current();
            if cut.is_none() && crate::waits::ends_at(Op::Wait).is_none() {
                return DEADLOCK;
            }
            let status = crate::waits::must_end(Op::Wait);
            cut.into_iter().for_each(crate::civil::wait_until);
            return status;
        }
        let Some(d) = crate::deadline::current() else {
            return DEADLOCK;
        };
        crate::civil::wait_until(d);
        return failed(Op::Wait, crate::deadline::cut_status(TIMEOUT, CANCELLED));
    }
    crate::actor::WORK
}

/// Sends an element, or returns a scheduler status when no room is available ([`DEADLOCK`]
/// when nothing can make room, [`SHUTDOWN`] past a drain's cancel grace).
pub fn send(ch: u64, v: &[u64], layout: Layout, in_task: bool, nonblocking: bool) -> Result<u64> {
    let mut table = channels().lock().expect("channel table");
    let (id, c) = table.lookup(ch, Some(true), Some(layout))?;
    if v.len() != layout.words {
        return Err(Error::InvalidBuffer);
    }
    if let Some(s) = sched::cancellation(Op::Point, in_task) {
        return Ok(s);
    }
    let id = id as usize;
    let room = if c.cap == 0 {
        sched::waiting(id)
    } else {
        c.cap
    };
    if c.len() >= room {
        drop(table);
        return Ok(if nonblocking {
            NOT_READY
        } else if sched::park((false, id), in_task) {
            BLOCKED
        } else {
            idle_or_deadlock()
        });
    }
    enqueue(c, v);
    drop(table);
    sched::progressed();
    Ok(0)
}

fn enqueue(c: &mut Chan, v: &[u64]) {
    c.q.extend(v);
    if v.is_empty() {
        c.q.push_back(0);
    }
}

fn dequeue(c: &mut Chan) -> Vec<u64> {
    c.q.drain(..c.stride()).take(c.layout.words).collect()
}

/// Receives an element, or returns a scheduler status with an empty buffer ([`DEADLOCK`] when
/// nothing can send, [`SHUTDOWN`] past a drain's cancel grace).
pub fn recv(ch: u64, layout: Layout, in_task: bool, nonblocking: bool) -> Result<(u64, Vec<u64>)> {
    let mut table = channels().lock().expect("channel table");
    let (id, c) = table.lookup(ch, Some(false), Some(layout))?;
    if let Some(s) = sched::cancellation(Op::Point, in_task) {
        return Ok((s, Vec::new()));
    }
    if c.len() != 0 {
        let v = dequeue(c);
        drop(table);
        sched::progressed();
        return Ok((0, v));
    }
    let closed = c.senders == 0;
    drop(table);
    let status = if closed {
        CLOSED
    } else if nonblocking {
        NOT_READY
    } else if sched::park((true, id as usize), in_task) {
        BLOCKED
    } else {
        idle_or_deadlock()
    };
    Ok((status, Vec::new()))
}

unsafe fn input<'a>(buf: *const u64, words: usize) -> Result<&'a [u64]> {
    if words == 0 {
        return Ok(&[]);
    }
    if buf.is_null() || !buf.is_aligned() || words > isize::MAX as usize / 8 {
        return Err(Error::InvalidBuffer);
    }
    // SAFETY: the caller provides a live, initialized buffer of the explicit capacity.
    Ok(unsafe { core::slice::from_raw_parts(buf, words) })
}

unsafe fn output<'a>(buf: *mut u64, words: usize) -> Result<&'a mut [core::mem::MaybeUninit<u64>]> {
    if words == 0 {
        return Ok(&mut []);
    }
    if buf.is_null() || !buf.is_aligned() || words > isize::MAX as usize / 8 {
        return Err(Error::InvalidBuffer);
    }
    // SAFETY: the caller provides a live, exclusively writable buffer of the explicit capacity.
    Ok(unsafe { core::slice::from_raw_parts_mut(buf.cast(), words) })
}

fn copy_out(out: &mut [core::mem::MaybeUninit<u64>], v: Vec<u64>) {
    for (slot, word) in out.iter_mut().zip(v) {
        slot.write(word);
    }
}

macro_rules! send_abi {
    ($name:ident, $nonblocking:expr) => {
        /// # Safety
        /// `buf` holds `words` initialized slots when the channel and layout match.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            ch: u64,
            buf: *const u64,
            words: u64,
            id: u64,
            in_task: u64,
        ) -> u64 {
            let words = words as usize;
            let layout = Layout { id, words };
            checked(check(ch, Some(true), Some(layout)));
            // SAFETY: validated against the channel's layout; the caller provides the storage.
            let v = checked(unsafe { input(buf, words) });
            raised(checked(send(ch, v, layout, in_task != 0, $nonblocking)))
        }
    };
}

macro_rules! recv_abi {
    ($name:ident, $nonblocking:expr) => {
        /// # Safety
        /// `buf` holds `words` writable slots when the channel and layout match.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            ch: u64,
            buf: *mut u64,
            words: u64,
            id: u64,
            in_task: u64,
        ) -> u64 {
            let words = words as usize;
            let layout = Layout { id, words };
            checked(check(ch, Some(false), Some(layout)));
            // SAFETY: validated against the channel's layout; the caller provides the storage.
            let out = checked(unsafe { output(buf, words) });
            let (status, v) = checked(recv(ch, layout, in_task != 0, $nonblocking));
            copy_out(out, v);
            raised(status)
        }
    };
}

send_abi!(yan_rt_chan_send, false);
send_abi!(yan_rt_chan_try_send, true);
recv_abi!(yan_rt_chan_recv, false);
recv_abi!(yan_rt_chan_try_recv, true);

/// The arm kinds in the low two bits of a `select_wait` key, the channel above: a receive that
/// is ready on a message or on close, a send, a receive that wants a message (`is Some(..)`),
/// and one that wants close (`is None`). A timer arm is -1.
const SEL_RECV: i64 = 0;
const SEL_SEND: i64 = 1;
const SEL_VALUE: i64 = 2;

/// `select_wait` (15.3): the index of the first ready arm in source order into `out`, as the
/// interpreter's; 0, or [`BLOCKED`], [`CANCELLED`] or [`crate::actor::WORK`] as for `recv`, with
/// a [`DEADLOCK`] or [`SHUTDOWN`] raised as its panic ([`raised`]).
/// A timer arm takes the next of `at`'s readings (two words each) and is ready once the clock
/// reaches it; with nothing else able to end the wait the clock runs up to the earliest.
///
/// # Safety
/// `keys` and `at` are live lists of arm keys and readings, and `out` has a slot.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_select_wait(
    keys: *const crate::abi::List,
    at: *const crate::abi::List,
    out: *mut u64,
    in_task: u64,
) -> u64 {
    // SAFETY: the caller's contract.
    let (keys, at) = unsafe { ((*keys).slots(), (*at).slots()) };
    let (status, arm) = checked(select_wait(&keys, &at, in_task != 0));
    let status = raised(status);
    if status == 0 {
        // SAFETY: the caller's contract.
        unsafe { *out = arm };
    }
    status
}

/// What a `select` of `keys` parks on: the channel of its first receive arm, if it has one.
fn first_recv(keys: &[u64]) -> Result<sched::Park> {
    let receives = |k: &i64| *k >= 0 && k & 3 != SEL_SEND;
    let Some(k) = keys.iter().map(|&k| k as i64).find(receives) else {
        return Ok((false, usize::MAX));
    };
    let mut table = channels().lock().expect("channel table");
    let (id, _) = table.lookup((k & !3) as u64, Some(false), None)?;
    Ok((true, id as usize))
}

/// One poll of a `select` with a timer arm in the replay of a trace file (R342): it ends at the
/// poll and on the arm that the file holds, and until then waits as it did in the run. None when
/// its next poll is the one that ends it.
fn replayed_select(on: sched::Park, wake: i128, in_task: bool) -> Option<(u64, u64)> {
    let poll = crate::waits::poll(Op::Select);
    match crate::waits::taken(Op::Select, Some(poll)) {
        Some(End::At(i)) => return Some((0, i as u64)),
        Some(end) => {
            let cut = crate::deadline::current();
            cut.into_iter().for_each(crate::civil::wait_until);
            return crate::waits::status(end).map(|s| (s, 0));
        }
        None if in_task && sched::left() => return Some((CANCELLED, 0)),
        None => {}
    }
    if sched::park_until(on, Some(wake), in_task) {
        return Some((BLOCKED, 0));
    }
    if crate::actor::yan_rt_actor_idle() != 0 {
        return Some((crate::actor::WORK, 0));
    }
    if crate::waits::ends_at(Op::Select) != Some(poll + 1) {
        crate::replay::wait_diverged(&sched::path(), Op::Select);
    }
    crate::civil::wait_until(wake);
    None
}

/// `select_wait` over the arm keys and timer readings: the status and, when 0, the ready arm.
pub fn select_wait(keys: &[u64], at: &[u64], in_task: bool) -> Result<(u64, u64)> {
    if !at.len().is_multiple_of(2)
        || keys.iter().filter(|&&k| k == u64::MAX).count() != at.len() / 2
        || keys.iter().any(|&k| (k as i64) < -1)
    {
        return Err(Error::InvalidSelect);
    }
    for &k in keys.iter().filter(|&&k| k != u64::MAX) {
        check(k & !3, Some(k & 3 == SEL_SEND as u64), None)?;
    }
    let at: Vec<i128> = at
        .chunks(2)
        .map(|w| (i128::from(w[0] as i64) << 64) | i128::from(w[1]))
        .collect();
    // The clock decides how a wait with a timer ends, so a trace file holds the end of each.
    let op = if at.is_empty() { Op::Point } else { Op::Select };
    let replayed = op == Op::Select && crate::waits::replaying();
    loop {
        if replayed {
            let wake = at.iter().min().copied().expect("a timer arm");
            let first = first_recv(keys)?;
            match replayed_select(first, wake, in_task) {
                Some(end) => return Ok(end),
                None => continue,
            }
        }
        if let Some(s) = sched::cancellation(op, in_task) {
            return Ok((s, 0));
        }
        let now = crate::civil::mono_now();
        let mut timers = at.iter();
        let mut wake: Option<i128> = None;
        for (i, &k) in keys.iter().enumerate() {
            let k = k as i64;
            let ready = if k < 0 {
                let t = *timers.next().expect("a reading per timer arm");
                wake = Some(wake.map_or(t, |w| w.min(t)));
                t <= now
            } else {
                let end = (k & !3) as u64;
                let mut table = channels().lock().expect("channel table");
                let (id, c) = table.lookup(end, Some(k & 3 == SEL_SEND), None)?;
                match k & 3 {
                    SEL_RECV => c.senders == 0 || c.len() > 0,
                    SEL_SEND => {
                        let room = if c.cap == 0 {
                            sched::waiting(id as usize)
                        } else {
                            c.cap
                        };
                        c.len() < room
                    }
                    SEL_VALUE => c.len() > 0,
                    _ => c.senders == 0 && c.len() == 0,
                }
            };
            if ready {
                if op == Op::Select {
                    crate::waits::ended(op, End::At(i as i64));
                }
                return Ok((0, i as u64));
            }
        }
        if sched::park_until(first_recv(keys)?, wake, in_task) {
            return Ok((BLOCKED, 0));
        }
        if crate::actor::yan_rt_actor_idle() != 0 {
            return Ok((crate::actor::WORK, 0));
        }
        match (wake, crate::deadline::current()) {
            (Some(w), Some(d)) if d < w => {
                crate::civil::wait_until(d);
                let status = crate::deadline::cut_status(TIMEOUT, CANCELLED);
                return Ok((failed(op, status), 0));
            }
            (Some(w), _) => crate::civil::wait_until(w),
            (None, _) => return Ok((idle_or_deadlock(), 0)),
        }
    }
}

/// Deliver a monitor message using the sender retained by the actor runtime.
pub(crate) fn push(ch: u64, v: &[u64]) -> Result<()> {
    let mut table = channels().lock().expect("channel table");
    let (_, c) = table.lookup(ch, Some(true), None)?;
    if c.layout.words != v.len() {
        return Err(Error::WrongLayout);
    }
    enqueue(c, v);
    Ok(())
}

/// # Safety
/// For a live channel of the given layout, `out` has `words` writable slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_chan_drain(
    ch: u64,
    out: *mut u64,
    words: u64,
    id: u64,
    sender: u64,
) -> u64 {
    let words = words as usize;
    let sender = sender != 0;
    if ch == 0 && sender {
        return 0;
    }
    let layout = Layout { id, words };
    checked(check(ch, Some(sender), Some(layout)));
    // SAFETY: the caller provides storage of the checked capacity.
    let out = checked(unsafe { output(out, words) });
    let Some(v) = checked(drain(ch, layout, sender)) else {
        return 0;
    };
    copy_out(out, v);
    1
}

/// Move the next queued element when the dropping handle is the last end.
pub fn drain(ch: u64, layout: Layout, sender: bool) -> Result<Option<Vec<u64>>> {
    if ch == 0 && sender {
        return Ok(None);
    }
    let mut table = channels().lock().expect("channel table");
    let (_, c) = table.lookup(ch, Some(sender), Some(layout))?;
    Ok((matches!((c.senders, c.receivers), (0, 1) | (1, 0)) && c.len() != 0).then(|| dequeue(c)))
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_chan_drop(ch: u64, id: u64) {
    checked(drop_end(ch, false, Some(id)));
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_chan_drop_sender(ch: u64, id: u64) {
    checked(drop_end(ch, true, Some(id)));
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_chan_clone(ch: u64, id: u64) -> u64 {
    checked(clone_end(ch, false, id))
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_chan_clone_sender(ch: u64, id: u64) -> u64 {
    checked(clone_end(ch, true, id))
}

pub fn clone_end(ch: u64, sender: bool, layout_id: u64) -> Result<u64> {
    if ch == 0 && sender {
        return Ok(0);
    }
    let mut table = channels().lock().expect("channel table");
    let (id, c) = table.lookup(ch, Some(sender), None)?;
    if layout_id != c.layout.id {
        return Err(Error::WrongLayout);
    }
    let copy = next_id()? | (ch & SENDER);
    let count = c.ends(sender);
    *count = count.checked_add(1).ok_or(Error::TooManyEnds)?;
    table.ends.insert(copy, id);
    Ok(copy)
}

pub fn drop_end(ch: u64, sender: bool, layout_id: Option<u64>) -> Result<()> {
    if ch == 0 && sender {
        return Ok(());
    }
    let mut table = channels().lock().expect("channel table");
    let (id, c) = table.lookup(ch, Some(sender), None)?;
    if layout_id.is_some_and(|layout| layout != c.layout.id) {
        return Err(Error::WrongLayout);
    }
    *c.ends(sender) -= 1;
    let last = c.senders == 0 && c.receivers == 0;
    table.ends.remove(&ch);
    if last {
        table.channels.remove(&id);
        crate::heap::block_freed(id as usize);
    }
    drop(table);
    if sender {
        sched::progressed();
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elements_come_out_in_send_order_and_the_last_end_frees() {
        let rx = yan_rt_chan_new(2, 2, 10);
        let tx = rx | SENDER;
        let mut out = [0u64; 2];
        // SAFETY: live handles and buffers of two words.
        unsafe {
            yan_rt_chan_send(tx, [1, 2].as_ptr(), 2, 10, 0);
            yan_rt_chan_send(tx, [3, 4].as_ptr(), 2, 10, 0);
            yan_rt_chan_recv(rx, out.as_mut_ptr(), 2, 10, 0);
            assert_eq!(out, [1, 2]);
            yan_rt_chan_recv(rx, out.as_mut_ptr(), 2, 10, 0);
            assert_eq!(out, [3, 4]);
        }
        yan_rt_chan_drop_sender(tx, 10);
        yan_rt_chan_drop(rx, 10);
    }

    #[test]
    fn layout_and_capacity_are_checked_before_dequeue() {
        let rx = yan_rt_chan_new(1, 2, 10);
        let layout = Layout { id: 10, words: 2 };
        send(rx | SENDER, &[1, 2], layout, false, true).unwrap();
        assert_eq!(
            recv(rx, Layout { words: 1, ..layout }, false, true),
            Err(Error::WrongLayout)
        );
        assert_eq!(
            recv(rx, Layout { id: 11, ..layout }, false, true),
            Err(Error::WrongLayout)
        );
        assert_eq!(recv(rx, layout, false, true), Ok((0, vec![1, 2])));
        yan_rt_chan_drop_sender(rx | SENDER, 10);
        yan_rt_chan_drop(rx, 10);
    }

    #[test]
    fn a_wait_past_a_drains_cancel_grace_returns_shutdown_to_the_rust_api() {
        let rx = yan_rt_chan_new(1, 1, 10);
        let layout = Layout { id: 10, words: 1 };
        // The root drained with a grace that ended past the cancel grace ago (9.4).
        let grace = -(crate::scope::CANCEL_GRACE + 1_000_000_000);
        crate::scope::yan_rt_scope_drain(crate::scope::ROOT, (grace >> 64) as i64, grace as i64);
        // In a task, each wait is a cancellation point: the run's `shutdown`, returned (#4232).
        assert_eq!(recv(rx, layout, true, false), Ok((SHUTDOWN, Vec::new())));
        assert_eq!(send(rx | SENDER, &[1], layout, true, false), Ok(SHUTDOWN));
        assert_eq!(select_wait(&[rx], &[], true), Ok((SHUTDOWN, 0)));
        assert_eq!(crate::futex::wait(1, true, true), SHUTDOWN);
        assert_eq!(ending(SHUTDOWN), Some("shutdown"));
        assert_eq!(ending(DEADLOCK), Some("deadlock"));
        assert_eq!(ending(CANCELLED), None);
        crate::scope::reset();
        yan_rt_chan_drop_sender(rx | SENDER, 10);
        yan_rt_chan_drop(rx, 10);
    }
}
