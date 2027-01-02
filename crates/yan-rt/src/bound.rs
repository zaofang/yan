//! Handlers of `alloc` that the program binds (RFC 0249). A handler serves the allocations of the
//! task that bound it, and a block goes back to the handler that made it, wherever it is freed. The
//! owner of a block is kept in a table beside the heap, so a program that binds no handler pays one
//! load for an allocation and one for a free ([`crate::heap::Heap`]).
//!
//! A handler is a cell that `with alloc` makes. It lives while it is bound or has a block. Its
//! operations run with the handler that was bound outside it.

use crate::os::HashMap;
use crate::os::Mutex;
use crate::os::System;
use crate::os::hash_map::Entry;
#[allow(unused_imports)]
use crate::os::prelude::*;
use alloc::alloc::{GlobalAlloc, Layout};
use core::cell::Cell;
use core::mem::ManuallyDrop;
use core::sync::atomic::{AtomicUsize, Ordering};

/// What a handler is asked: the operation, the block, its size, its alignment, the new size and the
/// handler's context. The answer is a block, or null. Compiled code takes and gives an address as
/// a word on every target.
type Ask = unsafe extern "C" fn(
    op: i64,
    block: u64,
    size: i64,
    align: i64,
    new_size: i64,
    context: u64,
) -> u64;
type Release = unsafe extern "C" fn(context: u64);
const ALLOC: i64 = 0;
const REMAP: i64 = 1;
const FREE: i64 = 2;

struct Handler {
    /// The bindings and the blocks that hold it.
    held: AtomicUsize,
    context: *mut u64,
    /// `None` for one the raw-memory machine binds, which asks it itself ([`Machine`]).
    ask: Option<Ask>,
    release: Release,
    /// Let go by the drop of the last holder.
    outer: ManuallyDrop<Bound>,
}

/// The handler bound in a task, null for the process's heap; it holds the handler.
pub struct Bound(*const Handler);

// SAFETY: the count is atomic, and a handler of `alloc` is Send and Sync (RFC 0249 D3).
unsafe impl Send for Bound {}
// SAFETY: as above; a shared `Bound` only counts.
unsafe impl Sync for Bound {}

crate::os::per_thread! {
    static CURRENT: Cell<*const Handler> = const { Cell::new(core::ptr::null()) };
    /// Whether this thread is at work on the table, whose own memory is the process's.
    static INSIDE: Cell<bool> = const { Cell::new(false) };
    /// How many operations are open whose memory is the process's too (D4): those of another
    /// capability, and the initializers of `lazy` items, whose values live for the whole run.
    static HOST: Cell<u32> = const { Cell::new(0) };
    /// How many of those are initializers, in which what a task starts is the process's too.
    static LAZY: Cell<u32> = const { Cell::new(0) };
    /// Whether an operation that reports exhaustion is asking (`try_append`).
    static MAY_FAIL: Cell<bool> = const { Cell::new(false) };
}

static OWNERS: Mutex<Option<Owners>> = Mutex::new(None);

/// The handlers that made each live block, by its address: a handler that passes on a block of the
/// one outside it makes a second at one address, which goes back first.
#[derive(Default)]
struct Owners(HashMap<usize, (Bound, Vec<Bound>)>);

impl Owners {
    // Neither this nor `gone` is entered while one runs, which the bound of a stack counts on
    // (`crates/yan-stack/src/runtime.rs`).
    #[inline(never)]
    fn made(&mut self, p: *mut u8, b: Bound) {
        match self.0.entry(p as usize) {
            Entry::Vacant(e) => {
                e.insert((b, Vec::new()));
            }
            Entry::Occupied(mut e) => e.get_mut().1.push(b),
        }
    }

    /// The last of `p`'s owners, which no longer owns it.
    #[inline(never)]
    fn gone(&mut self, p: *mut u8) -> Option<Bound> {
        match self.0.entry(p as usize) {
            Entry::Vacant(_) => None,
            Entry::Occupied(mut e) => match e.get_mut().1.pop() {
                Some(b) => Some(b),
                None => Some(e.remove().0),
            },
        }
    }
}

impl Default for Bound {
    fn default() -> Self {
        Bound(core::ptr::null())
    }
}

impl Clone for Bound {
    fn clone(&self) -> Self {
        // SAFETY: `self` holds the handler, so it is live.
        if let Some(h) = unsafe { self.0.as_ref() } {
            h.held.fetch_add(1, Ordering::Relaxed);
        }
        Bound(self.0)
    }
}

impl Drop for Bound {
    #[inline]
    fn drop(&mut self) {
        if !self.0.is_null() {
            self.let_go();
        }
    }
}

impl Bound {
    /// One function, since it runs code of the program (`crates/yan-stack/src/runtime.rs`).
    #[inline(never)]
    fn let_go(&self) {
        let mut next = self.0;
        // SAFETY: as in `clone`; the last holder alone reaches the end. A handler that ends lets go
        // of the one outside it, which a loop follows, so that the stack does not grow with them.
        unsafe {
            while let Some(h) = next.as_ref() {
                if h.held.fetch_sub(1, Ordering::Release) != 1 {
                    return;
                }
                core::sync::atomic::fence(Ordering::Acquire);
                let p = next.cast_mut();
                let h = p.read();
                under(&h.outer, || {
                    (h.release)(h.context.expose_provenance() as u64)
                });
                System.dealloc(p.cast(), Layout::new::<Handler>());
                next = h.outer.0;
            }
        }
    }
}

/// Puts the handler back that was bound before [`bound`], in an arm that panics too.
pub(crate) struct Back(*const Handler, u32, u32, bool);

impl Drop for Back {
    fn drop(&mut self) {
        CURRENT.set(self.0);
        HOST.set(self.1);
        LAZY.set(self.2);
        MAY_FAIL.set(self.3);
    }
}

fn bound(h: *const Handler) -> Back {
    Back(
        CURRENT.replace(h),
        HOST.replace(0),
        LAZY.replace(0),
        MAY_FAIL.replace(false),
    )
}

/// Runs `f`, code of the program or of a handler, with `b` bound.
pub(crate) fn under<T>(b: &Bound, f: impl FnOnce() -> T) -> T {
    let _back = bound(b.0);
    f()
}

/// As [`host`], until the value that it gives is dropped.
pub(crate) fn on_host() -> Back {
    bound(core::ptr::null())
}

/// Runs `f` with the process's heap for all it allocates: what the runtime needs for itself.
pub fn host<T>(f: impl FnOnce() -> T) -> T {
    under(&Bound::default(), f)
}

/// Runs `f`, which reports a request that the heap cannot serve.
pub(crate) fn may_fail<T>(f: impl FnOnce() -> T) -> T {
    let was = MAY_FAIL.replace(true);
    let out = f();
    MAY_FAIL.set(was);
    out
}

fn owners<T>(f: impl FnOnce(&mut Owners) -> T) -> T {
    INSIDE.set(true);
    let mut table = OWNERS.lock().unwrap_or_else(|e| e.into_inner());
    let out = f(table.get_or_insert_default());
    drop(table);
    INSIDE.set(false);
    out
}

/// The answer of `h` to `op`, with the handler outside it bound.
unsafe fn ask(h: &Handler, op: i64, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
    let (size, align) = (l.size() as i64, l.align() as i64);
    // SAFETY: the context lives as long as `h`.
    under(&h.outer, || unsafe {
        let ask = h.ask.expect("a routed handler");
        let (p, context) = (p.expose_provenance(), h.context.expose_provenance());
        let q = ask(op, p as u64, size, align, new as i64, context as u64);
        core::ptr::with_exposed_provenance_mut(q as usize)
    })
}

/// What an allocation gives when it got `p`. With no memory left the program ends here, as it does
/// when its stack is used up: no allocator may unwind, so an arm of a `par` does not either.
#[inline]
pub(crate) fn exhausted(p: *mut u8) -> *mut u8 {
    if p.is_null() && !MAY_FAIL.get() {
        out_of_memory();
    }
    p
}

#[cold]
fn out_of_memory() {
    crate::os::per_thread! {
        static ENDING: Cell<bool> = const { Cell::new(false) };
    }
    // The report itself found none: null ends the process.
    if !ENDING.replace(true) {
        report();
    }
}

/// The one report of [`out_of_memory`], of which a program without an operating system has no
/// second (`crates/yan-stack/src/runtime.rs`).
#[inline(never)]
fn report() {
    host(|| {
        let (kind, text) = crate::panic_text::describe("alloc.exhausted", &[]);
        crate::abort::end(kind, &text, 101)
    });
}

/// # Safety
/// As [`GlobalAlloc::alloc`].
#[cold]
pub(crate) unsafe fn alloc(l: Layout) -> *mut u8 {
    let current = CURRENT.get();
    // SAFETY: the binding holds the handler; else the caller's contract.
    unsafe {
        let served = |h: &&Handler| h.ask.is_some() && !INSIDE.get() && HOST.get() == 0;
        let Some(h) = current.as_ref().filter(served) else {
            return exhausted(System.alloc(l));
        };
        let p = exhausted(ask(h, ALLOC, core::ptr::null_mut(), l, 0));
        if !p.is_null() {
            h.held.fetch_add(1, Ordering::Relaxed);
            owners(|t| t.made(p, Bound(current)));
        }
        p
    }
}

/// # Safety
/// As [`GlobalAlloc::dealloc`].
#[cold]
pub(crate) unsafe fn dealloc(p: *mut u8, l: Layout) {
    let owner = match INSIDE.get() {
        true => None,
        false => owners(|t| t.gone(p)),
    };
    // SAFETY: the caller's contract, and `owner` made the block.
    unsafe {
        match owner {
            Some(b) => {
                ask(&*b.0, FREE, p, l, 0);
            }
            None => System.dealloc(p, l),
        }
    }
}

/// # Safety
/// As [`GlobalAlloc::realloc`].
#[cold]
pub(crate) unsafe fn realloc(p: *mut u8, l: Layout, new: usize) -> *mut u8 {
    // The address may be another block's as soon as the handler has moved this one.
    let owner = match INSIDE.get() {
        true => None,
        false => owners(|t| t.gone(p)),
    };
    // SAFETY: the caller's contract, and `owner` made the block.
    unsafe {
        let Some(b) = owner else {
            return exhausted(System.realloc(p, l, new));
        };
        let q = ask(&*b.0, REMAP, p, l, new);
        let at = if q.is_null() { p } else { q };
        owners(|t| t.made(at, b));
        exhausted(q)
    }
}

/// The handler that serves the running task, for what it starts: none in an initializer.
pub(crate) fn inherited() -> Bound {
    match LAZY.get() {
        0 => current(),
        _ => Bound::default(),
    }
}

/// Whether the running task has bound a handler.
pub(crate) fn handled() -> bool {
    !CURRENT.get().is_null()
}

/// The handler bound in the running task, to bind again.
pub(crate) fn current() -> Bound {
    let b = ManuallyDrop::new(Bound(CURRENT.get()));
    Bound::clone(&b)
}

/// Makes `b` the handler bound here, and gives the one that was.
pub(crate) fn replace(b: Bound) -> Bound {
    let b = ManuallyDrop::new(b);
    Bound(CURRENT.replace(b.0))
}

/// `with alloc = h`: bind the handler that `ask` calls with `context`, which `release` frees.
/// # Safety
/// `ask` and `release` are the compiled entries of a closure in `context` that is Send and Sync.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_heap_bind(ask: u64, context: *mut u64, release: u64) {
    crate::heap::routed();
    // SAFETY: the caller's contract.
    let (ask, release) = unsafe {
        let of = |f: u64| core::ptr::with_exposed_provenance::<()>(f as usize);
        (
            core::mem::transmute::<*const (), Ask>(of(ask)),
            core::mem::transmute::<*const (), Release>(of(release)),
        )
    };
    bind(Some(ask), context, release);
}

fn bind(ask: Option<Ask>, context: *mut u64, release: Release) {
    // SAFETY: a `Handler` has a size, and its block is the process's own.
    let h: *mut Handler = unsafe { exhausted(System.alloc(Layout::new::<Handler>())) }.cast();
    let made = Handler {
        held: AtomicUsize::new(1),
        context,
        ask,
        release,
        outer: ManuallyDrop::new(replace(Bound(h))),
    };
    // SAFETY: the block is new, and no one reads it before it is written.
    unsafe { h.write(made) };
}

/// A handler that the raw-memory machine binds, for the blocks of the memory it simulates: held by
/// each block it made. Its tasks inherit and switch the binding as compiled code's do.
#[derive(Clone)]
pub struct Machine(Bound);

crate::os::per_thread! {
    static RELEASED: core::cell::RefCell<Vec<usize>> = const { core::cell::RefCell::new(Vec::new()) };
}

impl Machine {
    /// Binds the machine's handler `index`.
    pub fn bind(index: usize) {
        unsafe extern "C" fn released(index: u64) {
            RELEASED.with_borrow_mut(|r| r.push(index as usize));
        }
        bind(None, core::ptr::without_provenance_mut(index), released);
    }

    /// The one that serves the running task.
    pub fn current() -> Option<Machine> {
        if HOST.get() > 0 {
            return None;
        }
        let b = current();
        (!b.0.is_null()).then_some(Machine(b))
    }

    pub fn index(&self) -> usize {
        // SAFETY: `self` holds the handler, and `current` made no null one.
        unsafe { (*self.0.0).context.addr() }
    }

    /// Runs `f`, an operation of the handler, with the one outside it bound.
    pub fn outside<T>(&self, f: impl FnOnce() -> T) -> T {
        // SAFETY: as in `index`.
        under(unsafe { &(*self.0.0).outer }, f)
    }

    /// The handlers whose extent has ended and whose last block has gone back since the last call.
    pub fn released() -> Vec<usize> {
        RELEASED.take()
    }
}

/// The end of the innermost `with alloc` of the running task.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_heap_unbind() {
    // SAFETY: the binding that ends holds the handler.
    let outer = unsafe { Bound::clone(&(*CURRENT.get()).outer) };
    drop(replace(outer));
}

/// Around an operation that the process's memory serves (D4): one more is open (1), or one ended (0).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_heap_host(on: u64) {
    HOST.set(match on {
        0 => HOST.get() - 1,
        _ => HOST.get() + 1,
    });
}

/// An initializer of a `lazy` item starts (not 0) or has ended (0) in this task.
pub fn lazy(on: u64) {
    yan_rt_heap_host(on);
    LAZY.set(match on {
        0 => LAZY.get() - 1,
        _ => LAZY.get() + 1,
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::sync::atomic::Ordering::SeqCst;

    /// What a test handler was asked, in words the thunks find through its slots.
    #[derive(Default)]
    struct Log {
        made: AtomicUsize,
        moved: AtomicUsize,
        freed: AtomicUsize,
        dropped: AtomicUsize,
        /// How many requests found another handler bound, or a request that may fail open.
        nested: AtomicUsize,
        /// The requests left before it answers null.
        left: AtomicUsize,
    }

    unsafe extern "C" fn ask_log(
        op: i64,
        p: u64,
        size: i64,
        align: i64,
        new: i64,
        context: u64,
    ) -> u64 {
        let p = core::ptr::with_exposed_provenance_mut(p as usize);
        // SAFETY: `with` passes a `Log` that outlives the handler.
        let q = unsafe {
            let log = &*core::ptr::with_exposed_provenance::<Log>(context as usize);
            if !CURRENT.get().is_null() || MAY_FAIL.get() {
                log.nested.fetch_add(1, SeqCst);
            }
            let l = Layout::from_size_align_unchecked(size as usize, align as usize);
            let spent = |n: usize| n.checked_sub(1);
            if op != FREE && log.left.fetch_update(SeqCst, SeqCst, spent).is_err() {
                return 0;
            }
            match op {
                ALLOC => {
                    log.made.fetch_add(1, SeqCst);
                    System.alloc(l)
                }
                REMAP => {
                    log.moved.fetch_add(1, SeqCst);
                    System.realloc(p, l, new as usize)
                }
                _ => {
                    log.freed.fetch_add(1, SeqCst);
                    System.dealloc(p, l);
                    core::ptr::null_mut()
                }
            }
        };
        q.expose_provenance() as u64
    }

    unsafe extern "C" fn drop_log(context: u64) {
        let log = core::ptr::with_exposed_provenance::<Log>(context as usize);
        // SAFETY: as in `ask_log`.
        unsafe { (*log).dropped.fetch_add(1, SeqCst) };
    }

    /// `f` with a handler that writes `log` bound, which answers `left` requests.
    fn with<T>(log: &Log, left: usize, f: impl FnOnce() -> T) -> T {
        log.left.store(left, SeqCst);
        let context = (&raw const *log).cast_mut();
        context.expose_provenance();
        let ask = (ask_log as *const ()).expose_provenance() as u64;
        let release = (drop_log as *const ()).expose_provenance() as u64;
        // SAFETY: the log outlives every block of its handler in these tests.
        unsafe { yan_rt_heap_bind(ask, context.cast(), release) };
        let out = f();
        yan_rt_heap_unbind();
        out
    }

    fn counts(log: &Log) -> [usize; 4] {
        [&log.made, &log.moved, &log.freed, &log.dropped].map(|n| n.load(SeqCst))
    }

    #[test]
    fn a_block_goes_back_to_its_handler_after_the_binding_ends() {
        let log = Log::default();
        let mut v = with(&log, 9, || Vec::<u64>::with_capacity(2));
        assert_eq!(counts(&log), [1, 0, 0, 0]);
        // It grows through its own handler, in another task too.
        v = std::thread::spawn(move || {
            v.reserve_exact(100);
            v
        })
        .join()
        .unwrap();
        assert_eq!(counts(&log), [1, 1, 0, 0]);
        drop(v);
        assert_eq!(counts(&log), [1, 1, 1, 1]);
        assert_eq!(log.nested.load(SeqCst), 0);
    }

    #[test]
    fn the_innermost_handler_serves_and_an_older_block_is_not_its() {
        let (outer, inner) = (Log::default(), Log::default());
        with(&outer, 9, || {
            let old = vec![1u8; 8];
            with(&inner, 9, || {
                drop(old);
                drop(vec![2u8; 8]);
                yan_rt_heap_host(1);
                let hosts = vec![3u8; 8];
                yan_rt_heap_host(0);
                drop(hosts);
            });
            drop(vec![4u8; 8]);
        });
        assert_eq!(counts(&outer), [2, 0, 2, 1]);
        assert_eq!(counts(&inner), [1, 0, 1, 1]);
    }

    #[test]
    fn a_request_that_may_fail_reports_exhaustion() {
        let log = Log::default();
        with(&log, 1, || {
            let mut v: Vec<u8> = Vec::new();
            assert!(may_fail(|| v.try_reserve_exact(8)).is_ok());
            assert!(may_fail(|| v.try_reserve_exact(64)).is_err());
            assert_eq!(v.capacity(), 8);
        });
        assert_eq!(counts(&log), [1, 0, 1, 1]);
        // What the handler itself asks for is another request.
        assert_eq!(log.nested.load(SeqCst), 0);
    }
}
