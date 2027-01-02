//! The worker pool of a plain `par` in native code (RFC 0086). A function whose `par` arms are
//! pool-safe (`yan-mir/src/pool.rs`) tests `yan_rt_pool_begin` and, when it says yes, hands the
//! arms to `yan_rt_pool_run`, which runs each on a worker and waits for all of them. Arms write
//! disjoint places (6.5), so the results do not depend on which worker ran what; what an arm
//! prints, on stdout or stderr, is held and written at the join in arm order. An arm that
//! panics or leaves by `?`, `fail` or `return` is recorded; the lowest such arm decides the block
//! once every arm has settled, as it would if the arms ran in source order (RFC 0086 D8). Arms
//! above it that have not started are skipped; those that ran have their output, results and exits
//! dropped.
//! A panicking arm unwinds to its worker. The join frees what it took and what the arms above the
//! deciding one took, but for blocks that a list or map of the caller reaches.
//!
//! The worker count is `YAN_THREADS`, one per core when unset; 1 runs every `par` inline.

use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock};

use crate::{abi::List, map::Map};

/// A worker's stack, as large as the machine thread's, for deep recursion in an arm.
const STACK: usize = 256 << 20;

thread_local! {
    /// The heap blocks the running arm took and has not freed, with how to free each.
    static BLOCKS: RefCell<Blocks> = RefCell::new(Blocks::default());
    /// The arm this thread is running, when it is a pool worker.
    static ARM: Cell<Option<usize>> = const { Cell::new(None) };
    /// The block that this worker runs arms of.
    static REGION: Cell<*const Region> = const { Cell::new(std::ptr::null()) };
    /// What the running arm wrote, held back so the join can emit it in arm order.
    static OUT: RefCell<Held> = const { RefCell::new(Vec::new()) };
}

/// Set before any thread first runs an arm, so a program that never does reads one global
/// instead of the `ARM` thread-local on every element access (#3262). A thread that runs an arm
/// sets it itself before `ARM`, so its own reads see it without ordering across threads. Native
/// code reads it by name before an inline element access (decision #3178 item 2).
#[unsafe(no_mangle)]
#[allow(non_upper_case_globals)]
pub static yan_rt_arms_ran: AtomicBool = AtomicBool::new(false);

/// Whether any thread has run an arm, so this one might be running one now.
#[inline]
pub(crate) fn arms_ran() -> bool {
    yan_rt_arms_ran.load(Relaxed)
}

/// The arm this thread is running, when it is a pool worker.
#[inline]
fn arm() -> Option<usize> {
    if arms_ran() { worker_arm() } else { None }
}

/// Out of line so the runtime's hot entry points keep only the `yan_rt_arms_ran` test inline.
#[inline(never)]
fn worker_arm() -> Option<usize> {
    ARM.with(Cell::get)
}

fn set_arm(k: Option<usize>) {
    if k.is_some() {
        yan_rt_arms_ran.store(true, Relaxed);
    }
    ARM.with(|a| a.set(k));
}

#[inline]
pub(crate) fn track(p: usize, release: unsafe fn(usize)) {
    if arm().is_some() {
        own(p, release);
    }
}

#[inline(never)]
fn own(p: usize, release: unsafe fn(usize)) {
    crate::bound::host(|| BLOCKS.with_borrow_mut(|blocks| blocks.owned.insert(p, release)));
}

#[inline]
pub(crate) fn untrack(p: usize) {
    if arm().is_some() {
        disown(p);
    }
}

#[inline(never)]
fn disown(p: usize) {
    BLOCKS.with_borrow_mut(|blocks| {
        blocks.owned.remove(&p);
        blocks.containers.remove(&p);
    });
}

#[derive(Default)]
struct Blocks {
    owned: HashMap<usize, unsafe fn(usize)>,
    containers: HashMap<usize, Container>,
}

#[derive(Clone, Copy)]
pub(crate) enum Container {
    List,
    Map,
}

/// Record a container allocated by the arm or exposed to it as writable element slots.
///
///
/// # Safety
/// The pointer must designate a live runtime block of this kind. Its words must be safe
/// to read at the join unless the arm untracks the container before freeing it.
#[inline]
pub(crate) unsafe fn track_container(p: usize, kind: Container) {
    if on_worker() {
        hold(p, kind);
    }
}

#[inline(never)]
fn hold(p: usize, kind: Container) {
    crate::bound::host(|| BLOCKS.with_borrow_mut(|blocks| blocks.containers.insert(p, kind)));
}

/// This thread is a pool worker running an arm.
#[inline]
pub(crate) fn on_worker() -> bool {
    arm().is_some()
}

/// The stream an arm wrote to, and its writes in order (`held`, R1515).
pub(crate) use crate::held::{Held, Stream};

/// Hold `bytes` for `to` until the join when this thread runs an arm; false when it should
/// write them.
pub(crate) fn capture(to: Stream, bytes: &[u8]) -> bool {
    if arm().is_none() {
        return false;
    }
    OUT.with_borrow_mut(|o| crate::held::push(o, to, bytes));
    true
}

/// The worker count: `YAN_THREADS` when it is a number, else one per core.
pub fn threads() -> usize {
    static N: OnceLock<usize> = OnceLock::new();
    *N.get_or_init(|| {
        std::env::var("YAN_THREADS")
            .ok()
            .and_then(|v| v.parse::<usize>().ok())
            .map_or_else(
                || std::thread::available_parallelism().map_or(1, |n| n.get()),
                |n| n.max(1),
            )
    })
}

struct Region {
    n: usize,
    frame: usize,
    next: AtomicUsize,
    /// The lowest arm that left.
    failed: Mutex<Option<(usize, Left)>>,
    /// What has ended, with a signal at each end.
    ended: Mutex<Ended>,
    end: Condvar,
    /// Per arm, 1 once an arm before it has left, so that it stops ([`yan_rt_pool_flag`]).
    stop: Vec<AtomicU64>,
    /// Per arm, what it wrote.
    out: Mutex<Vec<Held>>,
    /// Per arm, the blocks it ended with: the caller's, or nobody's when an arm before it left.
    blocks: Mutex<Vec<Blocks>>,
    /// The handler of `alloc` bound around the block, which its arms inherit (RFC 0249 D4).
    heap: crate::bound::Bound,
}

struct Ended {
    /// Per arm, whether it has ended, left or stopped.
    arms: Vec<bool>,
    /// The workers that run arms now.
    workers: usize,
    /// A worker found no arm left to start.
    over: bool,
    /// What unwound a worker other than an arm's own panic or stop: a fault of the runtime.
    stray: Option<Box<dyn Any + Send>>,
}

/// What an arm that an earlier one's leaving stopped unwinds with.
struct Stopped;

/// How an arm left its block, other than by falling out of its end.
enum Left {
    Panic(ArmPanic),
    /// The code of the exit the arm took (`yan-mir/src/pool.rs`).
    Exit(i64),
}

/// A panic of an arm: its kind, its message and the exit status.
struct ArmPanic {
    kind: String,
    message: String,
    code: i32,
}

/// Whether generated native code has unwind tables on this host.
pub const NATIVE_UNWIND: bool = cfg!(all(
    any(target_os = "linux", target_os = "macos"),
    panic = "unwind"
));

/// 1 when a plain `par` of `n` arms runs on the pool: the pool is on, there is more than one
/// arm, and this is not a worker (arms of a nested `par` run inline) nor a `pct` scheduler.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pool_begin(n: u64) -> u64 {
    u64::from(
        NATIVE_UNWIND
            && n > 1
            && threads() > 1
            && arm().is_none()
            && !crate::sched::pct_bound()
            && !crate::explore::active()
            && !crate::replay::active(),
    )
}

impl Region {
    /// The `n` arms in `frame`, none of which has started.
    fn new(frame: *mut u64, n: usize) -> Self {
        Self {
            n,
            frame: frame as usize,
            next: AtomicUsize::new(0),
            failed: Mutex::default(),
            ended: Mutex::new(Ended {
                arms: vec![false; n],
                workers: 0,
                over: false,
                stray: None,
            }),
            end: Condvar::new(),
            stop: (0..n).map(|_| AtomicU64::new(0)).collect(),
            out: Mutex::new(vec![Vec::new(); n]),
            blocks: Mutex::new((0..n).map(|_| Blocks::default()).collect()),
            heap: crate::bound::inherited(),
        }
    }

    /// An arm before arm `k` left.
    fn left_before(&self, k: usize) -> bool {
        (self.failed.lock().expect("not poisoned").as_ref()).is_some_and(|f| f.0 < k)
    }

    fn settle(&self, k: usize) {
        self.ended.lock().expect("not poisoned").arms[k] = true;
        self.end.notify_all();
    }

    /// Waits until no arm is left to start and no worker runs one, or until the block ends in a panic that no arm still
    /// running can change: the program ends then, however long those would go on.
    fn wait(&self) -> Option<(usize, ArmPanic)> {
        let mut ended = self.ended.lock().expect("not poisoned");
        loop {
            if ended.over && ended.workers == 0 {
                return None;
            }
            let mut failed = self.failed.lock().expect("not poisoned");
            if let Some((k, Left::Panic(_))) = &*failed
                && ended.arms[..*k].iter().all(|e| *e)
                && let Some((k, Left::Panic(p))) = failed.take()
            {
                return Some((k, p));
            }
            drop(failed);
            ended = self.end.wait(ended).expect("not poisoned");
        }
    }

    /// Writes what the arms before `upto` wrote, in source order.
    fn write(&self, upto: usize) {
        for (to, b) in self.out.lock().expect("not poisoned")[..upto]
            .iter()
            .flatten()
        {
            crate::held::write(*to, b);
        }
    }
}

/// The running arm changes what names outside its block own, so it waits for the first `n` arms,
/// among them each one before it that can leave. 1 when one before it left: in source order it
/// does not run then, and it ends at once (RFC 0086 D8, #5074).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pool_wait(n: u64) -> u64 {
    let (r, k) = running();
    // Arms are claimed in order, so another worker has each of the first `n`, and it waits for
    // none but arms before its own. One that was skipped comes after an arm that left.
    let mut ended = r.ended.lock().expect("not poisoned");
    loop {
        if r.left_before(k) {
            return 1;
        }
        if ended.arms[..n as usize].iter().all(|e| *e) {
            return 0;
        }
        ended = r.end.wait(ended).expect("not poisoned");
    }
}

/// The running arm's block, and its number there.
fn running() -> (&'static Region, usize) {
    let k = worker_arm().expect("an arm on a worker");
    // SAFETY: `work` set the region of this worker, which outlives its arms, and no caller keeps
    // it past the arm.
    (unsafe { &*REGION.get() }, k)
}

/// The word that is 1 once an arm before the running one has left.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pool_flag() -> *const u64 {
    let (r, k) = running();
    r.stop[k].as_ptr()
}

/// Ends the running arm where it is: an arm before it left, so in source order it does not run
/// (RFC 0086 D8, #4828). The join frees what it took.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_pool_stop() {
    UNWINDS.start(Box::new(Stopped));
}

fn work(r: &Region) {
    REGION.set(r);
    loop {
        let k = r.next.fetch_add(1, SeqCst);
        if k >= r.n || r.left_before(k) {
            return;
        }
        set_arm(Some(k));
        let result = catch_unwind(AssertUnwindSafe(|| {
            // SAFETY: words `0..n` are arm code addresses and the frame outlives every worker.
            unsafe {
                let code = *(r.frame as *const usize).add(k);
                let code: extern "C-unwind" fn(*mut u64) -> i64 = std::mem::transmute(code);
                crate::bound::under(&r.heap, || code(r.frame as *mut u64))
            }
        }));
        let failed = match result {
            Ok(exit) => (exit != 0).then_some(Left::Exit(exit)),
            Err(payload) if payload.is::<Stopped>() => {
                UNWINDS.end();
                None
            }
            Err(payload) => match payload.downcast::<ArmPanic>() {
                Ok(panic) => {
                    UNWINDS.end();
                    Some(Left::Panic(*panic))
                }
                Err(payload) => resume_unwind(payload),
            },
        };
        r.blocks.lock().expect("not poisoned")[k] = BLOCKS.with_borrow_mut(std::mem::take);
        set_arm(None);
        r.out.lock().expect("not poisoned")[k] = OUT.with_borrow_mut(std::mem::take);
        if let Some(failed) = failed {
            let mut first = r.failed.lock().expect("not poisoned");
            if first.as_ref().is_none_or(|(i, _)| k < *i) {
                *first = Some((k, failed));
            }
            drop(first);
            r.stop[k + 1..].iter().for_each(|s| s.store(1, Relaxed));
            r.settle(k);
            // Every unclaimed arm is above k. Other workers finish any lower arms already running.
            return;
        }
        r.settle(k);
    }
}

impl Blocks {
    fn reclaim(self) {
        let Self { owned, containers } = self;
        if owned.is_empty() {
            return;
        }
        // Containers that predate this arm survive it. Follow their slots through any
        // containers allocated by the arm, including nested lists.
        let mut pending: Vec<_> = containers
            .keys()
            .copied()
            .filter(|p| !owned.contains_key(p))
            .collect();
        let mut retains = HashMap::<usize, usize>::new();
        while let Some(p) = pending.pop() {
            // SAFETY: only registered, live containers are read, after workers have joined.
            let words = unsafe {
                match containers[&p] {
                    Container::List => (*(p as *const List)).slots(),
                    Container::Map => (*(p as *const Map)).slots().into(),
                }
            };
            for &word in words.iter() {
                let child = word as usize;
                if owned.contains_key(&child) {
                    let count = retains.entry(child).or_default();
                    if *count == 0 && containers.contains_key(&child) {
                        pending.push(child);
                    }
                    *count += 1;
                }
            }
        }
        // Slots are untyped. An integer matching a live block address can conservatively keep
        // that block alive; no slot is dereferenced as a pointer without a registered container.
        for (p, release) in owned {
            if retains.get(&p).copied().unwrap_or(0) == 0 {
                crate::heap::block_released(p, release);
            }
        }
    }
}

/// The arms that unwind now, and whether the process ends. The program may end while arms still run
/// ([`Region::wait`]), and C's `exit` forgets the unwind tables of a JIT: an arm that unwinds then
/// would find none and abort the process (#5127).
struct Unwinds {
    running: AtomicUsize,
    closed: AtomicBool,
}

static UNWINDS: Unwinds = Unwinds {
    running: AtomicUsize::new(0),
    closed: AtomicBool::new(false),
};

impl Unwinds {
    /// Counts an arm that is about to unwind, unless the process ends.
    fn enter(&self) -> bool {
        self.running.fetch_add(1, SeqCst);
        let open = !self.closed.load(SeqCst);
        if !open {
            self.end();
        }
        open
    }

    /// Unwinds the running arm with `payload`, or waits for the end of the process.
    fn start(&self, payload: Box<dyn std::any::Any + Send>) -> ! {
        if self.enter() {
            resume_unwind(payload)
        }
        crate::os::wait_for_the_end()
    }

    /// The arm that unwound is at its worker.
    fn end(&self) {
        self.running.fetch_sub(1, SeqCst);
    }

    /// Lets no arm unwind from now on, and waits for those that do.
    fn close(&self) {
        self.closed.store(true, SeqCst);
        while self.running.load(SeqCst) != 0 {
            std::thread::yield_now();
        }
    }
}

/// Before the process exits: no arm unwinds after this.
pub(crate) fn close() {
    UNWINDS.close();
}

/// Transfer a Yan panic to the worker boundary. Outside an arm, the caller reports and exits.
pub(crate) fn arm_failed(kind: &str, message: &str, code: i32) {
    if on_worker() {
        UNWINDS.start(Box::new(ArmPanic {
            kind: kind.into(),
            message: message.into(),
            code,
        }));
    }
}

/// Run the `n` arms in `frame` on `min(threads, n)` workers and wait for them. If the lowest arm
/// that left panicked, end the program as it does; if it left by an exit, return that exit's code.
/// Returns 0 when every arm fell out of its end.
///
/// # Safety
/// Words `0..n` of `frame` are the code addresses of arms `(frame) -> i64` that are pool-safe
/// and permit unwinding, including through any generated functions they call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_pool_run(frame: *mut u64, n: u64) -> i64 {
    run(frame, n as usize, threads())
}

/// What a worker needs to run arms of a block: the block, and what its arms have of the thread that forked.
#[derive(Clone)]
struct Job {
    region: Arc<Region>,
    /// An arm runs in its program's local debug mode (8.3, R1492).
    debug_mode: crate::panic_text::Mode,
    in_lazy: bool,
    handling: bool,
}

impl Job {
    /// Runs arms until none is left to start. False when a fault of the runtime unwound the worker.
    fn run(&self) -> bool {
        let r = &self.region;
        crate::abort::handle(self.handling);
        if self.in_lazy {
            crate::lazy::work(true);
        }
        let result = catch_unwind(AssertUnwindSafe(|| self.debug_mode.enter(|| work(r))));
        if self.in_lazy {
            crate::lazy::work(false);
        }
        crate::abort::handle(false);
        let fine = result.is_ok();
        if fine {
            CREW.free();
        }
        let mut ended = r.ended.lock().expect("not poisoned");
        ended.workers -= 1;
        ended.over = true;
        ended.stray = ended.stray.take().or(result.err());
        drop(ended);
        r.end.notify_all();
        fine
    }
}

/// The workers, which stay for the blocks that come (RFC 0278 D5): a thread costs more to start than most arms to run.
struct Crew {
    now: Mutex<Now>,
    wake: Condvar,
}

struct Now {
    /// A job for each worker that a block still wants.
    jobs: VecDeque<Job>,
    /// The workers without a job, among them those that are starting. No fewer than `jobs`, once [`Crew::offer`] is done.
    free: usize,
}

static CREW: Crew = Crew {
    now: Mutex::new(Now {
        jobs: VecDeque::new(),
        free: 0,
    }),
    wake: Condvar::new(),
};

/// C may fork while a worker is on its way back to [`Crew::serve`]. The new process has the forking thread alone, so
/// what that worker holds there would stay held: the forking thread waits for it, and lets go of it in both processes.
#[cfg(unix)]
mod fork {
    use super::{CREW, Cell, MutexGuard, Now};
    use crate::small;

    thread_local! {
        static HELD: Cell<Option<MutexGuard<'static, Now>>> = const { Cell::new(None) };
    }

    pub(super) fn watch() {
        static ONCE: std::sync::Once = std::sync::Once::new();
        // SAFETY: the three stay as long as the library, which the C library knows they are of.
        ONCE.call_once(|| unsafe {
            libc::pthread_atfork(Some(before), Some(after), Some(child));
        });
    }

    extern "C" fn before() {
        HELD.set(Some(CREW.now()));
        small::hold();
    }

    extern "C" fn after() {
        small::go_on();
        HELD.set(None);
    }

    extern "C" fn child() {
        small::go_on();
        if let Some(mut now) = HELD.take() {
            now.jobs.clear();
            now.free = 0;
        }
    }
}

impl Crew {
    fn now(&self) -> MutexGuard<'_, Now> {
        self.now.lock().expect("not poisoned")
    }

    /// Has `n` workers take `job`, each as soon as it can.
    fn offer(&self, job: &Job, n: usize) {
        #[cfg(unix)]
        fork::watch();
        let mut now = self.now();
        now.jobs.extend(std::iter::repeat_n(job.clone(), n));
        for _ in now.free..now.jobs.len() {
            std::thread::Builder::new()
                .stack_size(STACK)
                .spawn(|| CREW.serve())
                .expect("a worker starts");
            now.free += 1;
        }
        drop(now);
        for _ in 0..n {
            self.wake.notify_one();
        }
    }

    /// Takes back what no worker has taken of the jobs of `r`, whose arms have all started.
    fn withdraw(&self, r: &Arc<Region>) {
        self.now().jobs.retain(|j| !Arc::ptr_eq(&j.region, r));
    }

    fn free(&self) {
        self.now().free += 1;
    }

    /// The life of a worker.
    fn serve(&self) {
        let _guard = crate::stack_guard::enter_thread();
        loop {
            let mut now = self.now();
            let job = loop {
                if let Some(job) = now.jobs.pop_front() {
                    break job;
                }
                now = self.wake.wait(now).expect("not poisoned");
            };
            now.free -= 1;
            // Under the lock, so that who withdraws the others sees this one.
            job.region.ended.lock().expect("not poisoned").workers += 1;
            drop(now);
            if !job.run() {
                return;
            }
        }
    }
}

fn run(frame: *mut u64, n: usize, width: usize) -> i64 {
    let r = Arc::new(Region::new(frame, n));
    let job = Job {
        region: r.clone(),
        debug_mode: crate::panic_text::Mode::here(),
        in_lazy: crate::lazy::running(),
        handling: crate::abort::handling(),
    };
    CREW.offer(&job, width.min(n));
    let mut panicked = r.wait();
    CREW.withdraw(&r);
    // One may have taken a job between the two.
    panicked = panicked.or_else(|| r.wait());
    if let Some((k, p)) = panicked {
        r.write(k + 1);
        crate::abort::end(&p.kind, &p.message, p.code);
    }
    // The last that lets go of a handler of the program's own runs its `Drop`, and that is no worker.
    while r.heap.is_some() && Arc::strong_count(&r) > 2 {
        std::thread::yield_now();
    }
    if let Some(payload) = r.ended.lock().expect("not poisoned").stray.take() {
        resume_unwind(payload);
    }
    let failed = r.failed.lock().expect("not poisoned").take();
    // In source order no arm after the one that left runs, so what those took is nobody's; so is
    // what a panicking arm took.
    if let Some((k, left)) = &failed {
        let kept = k + usize::from(matches!(left, Left::Exit(_)));
        let blocks = std::mem::take(&mut *r.blocks.lock().expect("not poisoned"));
        blocks.into_iter().skip(kept).for_each(Blocks::reclaim);
    }
    // Output as the arms would have written it in source order: all of it, or up to and
    // including the lowest failing arm, held by the block around this one if it holds.
    r.write(failed.as_ref().map_or(n, |f| f.0 + 1));
    match failed {
        Some((_, Left::Panic(p))) => crate::abort::end(&p.kind, &p.message, p.code),
        Some((_, Left::Exit(code))) => code,
        None => 0,
    }
}

#[cfg(all(test, panic = "unwind"))]
mod tests {
    use super::*;
    use crate::abi::{leak, leak_list, yan_rt_list_free, yan_rt_list_push};
    use std::collections::HashSet;
    use std::thread::ThreadId;
    use std::time::Duration;

    /// The process exits between unwinds: after the last that runs, and before any other starts.
    #[test]
    fn the_exit_waits_for_an_arm_that_unwinds() {
        let unwinds = Unwinds {
            running: AtomicUsize::new(0),
            closed: AtomicBool::new(false),
        };
        let caught = AtomicBool::new(false);
        assert!(unwinds.enter());
        std::thread::scope(|s| {
            s.spawn(|| {
                while !unwinds.closed.load(SeqCst) {
                    std::thread::yield_now();
                }
                assert!(!unwinds.enter());
                caught.store(true, SeqCst);
                unwinds.end();
            });
            unwinds.close();
            assert!(caught.load(SeqCst));
        });
    }

    #[test]
    fn panic_cleanup_keeps_blocks_reachable_from_a_surviving_list() {
        struct Block<'a>(&'a AtomicBool);
        impl Drop for Block<'_> {
            fn drop(&mut self) {
                self.0.store(true, SeqCst);
            }
        }

        let kept = AtomicBool::new(false);
        let abandoned = AtomicBool::new(false);
        let outer = leak_list(List::images(1, vec![]));
        set_arm(Some(0));
        let inner = leak_list(List::images(1, vec![]));
        let element = leak(Block(&kept));
        let _unused = leak(Block(&abandoned));
        // SAFETY: each list is live and exclusively owned, and each slot has one word.
        unsafe {
            *yan_rt_list_push(outer) = inner as u64;
            *yan_rt_list_push(inner) = element as u64;
        }

        BLOCKS.with_borrow_mut(std::mem::take).reclaim();
        set_arm(None);

        assert!(abandoned.load(SeqCst));
        assert!(!kept.load(SeqCst));
        // SAFETY: the inner list and element survived the reclamation; we own all three blocks.
        unsafe {
            assert_eq!((*outer).slots()[..], [inner as u64]);
            assert_eq!((*inner).slots()[..], [element as u64]);
            crate::heap::block_freed(element as usize);
            drop(Box::from_raw(element));
            yan_rt_list_free(inner);
            yan_rt_list_free(outer);
        }
        assert!(kept.load(SeqCst));
    }

    #[test]
    fn an_arm_runs_in_its_program_s_local_debug_mode() {
        // A worker takes the mode of the thread that runs the region (8.3, R1492, #4091).
        extern "C-unwind" fn first(frame: *mut u64) -> i64 {
            // SAFETY: the test's frame holds a word for each arm after the two code addresses.
            unsafe { *frame.add(2) = u64::from(crate::panic_text::local_debug()) };
            0
        }
        extern "C-unwind" fn second(frame: *mut u64) -> i64 {
            // SAFETY: as in first.
            unsafe { *frame.add(3) = u64::from(crate::panic_text::local_debug()) };
            0
        }
        let mut frame = [first as *const () as u64, second as *const () as u64, 9, 9];
        {
            let _run = crate::panic_text::LocalDebugRun::start();
            assert_eq!(run(frame.as_mut_ptr(), 2, 2), 0);
        }
        assert_eq!(frame[2..], [1, 1], "arms of a local debug run");
        assert_eq!(run(frame.as_mut_ptr(), 2, 2), 0);
        assert_eq!(frame[2..], [0, 0], "arms of another run");
    }

    #[test]
    fn an_invalid_random_handler_in_an_arm_is_that_arm_s_panic() {
        use crate::abi::{
            yan_rt_rand_below, yan_rt_rand_f64, yan_rt_rand_next, yan_rt_rand_next_op,
            yan_rt_rand_state, yan_rt_rand_take,
        };
        extern "C-unwind" fn state(_: *mut u64) -> i64 {
            yan_rt_rand_state(-5) as i64
        }
        extern "C-unwind" fn take(_: *mut u64) -> i64 {
            yan_rt_rand_take(-5)
        }
        extern "C-unwind" fn next(_: *mut u64) -> i64 {
            yan_rt_rand_next(-5)
        }
        extern "C-unwind" fn next_op(_: *mut u64) -> i64 {
            yan_rt_rand_next_op(-5)
        }
        extern "C-unwind" fn f64(_: *mut u64) -> i64 {
            yan_rt_rand_f64(-5) as i64
        }
        extern "C-unwind" fn below(_: *mut u64) -> i64 {
            yan_rt_rand_below(-5, 3)
        }
        let arms: [extern "C-unwind" fn(*mut u64) -> i64; 6] =
            [state, take, next, next_op, f64, below];
        for arm in arms {
            let mut frame = [arm as *const () as u64];
            let r = Region::new(frame.as_mut_ptr(), 1);
            work(&r);
            let taken = r.blocks.into_inner().expect("not poisoned");
            taken.into_iter().for_each(Blocks::reclaim);
            let failed = r.failed.into_inner().expect("not poisoned");
            assert!(
                matches!(&failed, Some((0, Left::Panic(p)))
                    if p.kind == "value" && p.message == "invalid random handler -5"),
                "the arm's panic reaches its worker"
            );
        }
    }

    #[test]
    fn an_arm_that_waits_runs_after_an_earlier_one_and_only_if_it_does_not_leave() {
        extern "C-unwind" fn earlier(frame: *mut u64) -> i64 {
            std::thread::sleep(Duration::from_millis(20));
            // SAFETY: the test's frame has a word for each arm after the two addresses, and the
            // exit code of this arm after them.
            unsafe {
                *frame.add(2) = 1;
                *frame.add(4) as i64
            }
        }
        extern "C-unwind" fn later(frame: *mut u64) -> i64 {
            if yan_rt_pool_wait(1) == 0 {
                // SAFETY: as in `earlier`, which has ended.
                unsafe { *frame.add(3) = *frame.add(2) + 1 };
            }
            0
        }
        for (leaves, ran) in [(0, 2), (5, 0)] {
            let arms = [earlier as *const () as u64, later as *const () as u64];
            let mut frame = [arms[0], arms[1], 0, 0, leaves];
            assert_eq!(run(frame.as_mut_ptr(), 2, 2), leaves as i64);
            assert_eq!(
                frame[3], ran,
                "the later arm, when the earlier gives {leaves}"
            );
        }
    }

    #[test]
    fn the_join_frees_what_an_arm_after_the_one_that_left_took() {
        static TAKEN: AtomicUsize = AtomicUsize::new(0);
        static FREED: AtomicUsize = AtomicUsize::new(0);
        fn takes(p: usize) {
            crate::heap::block_taken(p, |_| _ = FREED.fetch_add(1, SeqCst));
            TAKEN.fetch_add(1, SeqCst);
        }
        extern "C-unwind" fn leaves(_: *mut u64) -> i64 {
            crate::heap::block_taken(0x5078_0010, |_| panic!("the caller owns it"));
            while TAKEN.load(SeqCst) < 2 {
                std::thread::yield_now();
            }
            3
        }
        extern "C-unwind" fn ends(_: *mut u64) -> i64 {
            takes(0x5078_0020);
            0
        }
        extern "C-unwind" fn leaves_later(_: *mut u64) -> i64 {
            takes(0x5078_0030);
            4
        }
        let arms = [
            leaves as *const (),
            ends as *const (),
            leaves_later as *const (),
        ];
        let mut frame = arms.map(|a| a as u64);
        assert_eq!(run(frame.as_mut_ptr(), 3, 3), 3);
        assert_eq!(FREED.load(SeqCst), 2);
        crate::heap::block_freed(0x5078_0010);
    }

    #[test]
    fn an_arm_after_the_one_that_left_stops_where_it_asks() {
        static RUNS: AtomicBool = AtomicBool::new(false);
        static FREED: AtomicUsize = AtomicUsize::new(0);
        extern "C-unwind" fn leaves(_: *mut u64) -> i64 {
            while !RUNS.load(SeqCst) {
                std::thread::yield_now();
            }
            3
        }
        extern "C-unwind" fn never_ends(_: *mut u64) -> i64 {
            // SAFETY: the word is the region's, which outlives this arm.
            let stop = unsafe { AtomicU64::from_ptr(yan_rt_pool_flag().cast_mut()) };
            assert_eq!(stop.load(Relaxed), 0, "no arm has left yet");
            crate::heap::block_taken(0x4828_0010, |_| _ = FREED.fetch_add(1, SeqCst));
            RUNS.store(true, SeqCst);
            while stop.load(Relaxed) == 0 {
                std::thread::yield_now();
            }
            yan_rt_pool_stop();
            unreachable!("the arm unwound")
        }
        let mut frame = [leaves as *const () as u64, never_ends as *const () as u64];
        assert_eq!(run(frame.as_mut_ptr(), 2, 2), 3);
        assert_eq!(FREED.load(SeqCst), 1, "what it took");
    }

    /// More blocks than workers would fit if each block started its own, one of them with a panic that is discarded.
    #[test]
    fn the_workers_stay_for_the_next_block() {
        extern "C-unwind" fn seen(frame: *mut u64) -> i64 {
            // SAFETY: the test puts a live set after the two code addresses.
            let seen = unsafe { &*(*frame.add(2) as *const Mutex<HashSet<ThreadId>>) };
            seen.lock().unwrap().insert(std::thread::current().id());
            0
        }
        extern "C-unwind" fn leaves(_: *mut u64) -> i64 {
            7
        }
        extern "C-unwind" fn panics(_: *mut u64) -> i64 {
            crate::abi::panic("value")
        }
        let workers = Mutex::new(HashSet::new());
        for _ in 0..200 {
            let at = &workers as *const Mutex<HashSet<ThreadId>> as u64;
            let mut frame = [seen as *const () as u64, seen as *const () as u64, at];
            assert_eq!(run(frame.as_mut_ptr(), 2, 2), 0);
            let mut frame = [leaves as *const () as u64, panics as *const () as u64];
            assert_eq!(run(frame.as_mut_ptr(), 2, 2), 7);
        }
        // The other tests of this process have blocks of their own at the same time.
        let n = workers.into_inner().unwrap().len();
        assert!(n < 50, "{n} workers");
    }
}
