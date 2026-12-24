//! The profile sink (R307): `yan profile` on the interpreter.
//!
//! **Counts.** The counter is the interpreter's abstract step, each executed call and loop
//! iteration (R487), the very count `yan test --bench` gates on: the sink reads the VM's own step
//! counter at each event and never counts a step itself, so the two cannot drift.
//!
//! Attribution is exact, as callgrind's (Weidendorfer, "Sequential performance analysis with
//! callgrind and kcachegrind", 2008), not sampled. An event is a frame starting or resuming, or
//! stopping (returning, failing or parking), a tail call, or a task starting or stopping. At each
//! event the steps since the last one are charged to the item on top of the profile's frame
//! stack (its *self* count) and to the running task. A call's own step is taken before its
//! callee's frame starts, so it is charged to the caller, as callgrind charges a call
//! instruction. An item's *inclusive* count is the steps taken while it is on the stack, counted
//! for its outermost activation only, so recursion never counts a step twice (gprof's cycle
//! problem, Graham, Kessler and McKusick 1982, does not arise from exact counts). A task's
//! inclusive count holds the steps of the tasks it opened.
//!
//! **Wall time.** Every capability operation (an `Effect::Cap` std call, as the recorder logs
//! them) is timed, wall and thread CPU, by operation and call site. In the single-threaded
//! interpreter a run blocks only inside capability operations, so their wall less CPU time is the
//! run's off-CPU time split by operation and site (Gregg, "Off-CPU analysis"); what remains of the
//! run's off-CPU time is the process being descheduled or faulting.
//!
//! The sink is a [`crate::cov`] mode, so with no profile set the VM runs its loop without hooks.

use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;
use std::rc::Rc;
use std::time::{Duration, Instant};

use yan_core::ast::Module;
use yan_diag::Span;
use yan_std::registry::Id;

use crate::R;
use crate::compile::Code;
use crate::cov::{self, Mode};

thread_local! {
    /// One session per VM made under the sink, the last one current.
    static SESSIONS: RefCell<Vec<Session>> = const { RefCell::new(Vec::new()) };
}

/// A frame on the profile's stack: its code, the step count when it started, and whether it is
/// the outermost activation of that code.
struct Seg {
    code: u32,
    start: u64,
    outer: bool,
}

/// A capability operation's accumulated time at one call site.
#[derive(Default)]
struct OpAcc {
    calls: u64,
    wall: Duration,
    cpu: Option<Duration>,
}

/// The counts of one VM.
struct Session {
    codes: Vec<Rc<Code>>,
    own: Vec<u64>,
    incl: Vec<u64>,
    calls: Vec<u64>,
    /// Activations of each code on the stack.
    active: Vec<u32>,
    segs: Vec<Seg>,
    /// The step count at the last event.
    last: u64,
    /// Steps charged while no frame was on the stack; none in a well-formed run.
    stray: u64,
    /// Per task, by first appearance: its path, own steps and inclusive steps.
    tasks: Vec<(Vec<usize>, u64, u64)>,
    task_index: HashMap<Vec<usize>, usize>,
    /// The running task, and the tasks it was started from with their start counts.
    cur: usize,
    task_stack: Vec<(usize, u64)>,
    ops: HashMap<(Id, u32, usize), OpAcc>,
    /// Whether a capability operation is being timed, so one it calls is not timed again.
    in_cap: bool,
    /// Whether the next frame to start is a parked callee resuming, not a call.
    resuming: bool,
}

impl Session {
    fn new(codes: &[Rc<Code>]) -> Session {
        let n = codes.len();
        Session {
            codes: codes.to_vec(),
            own: vec![0; n],
            incl: vec![0; n],
            calls: vec![0; n],
            active: vec![0; n],
            segs: Vec::new(),
            last: 0,
            stray: 0,
            tasks: vec![(Vec::new(), 0, 0)],
            task_index: HashMap::from([(Vec::new(), 0)]),
            cur: 0,
            task_stack: Vec::new(),
            ops: HashMap::new(),
            in_cap: false,
            resuming: false,
        }
    }

    /// Charge the steps since the last event to the top frame and the running task.
    fn charge(&mut self, now: u64) {
        let d = now.saturating_sub(self.last);
        self.last = now;
        match self.segs.last() {
            Some(s) => self.own[s.code as usize] += d,
            None => self.stray += d,
        }
        self.tasks[self.cur].1 += d;
    }

    fn enter(&mut self, code: u32, fresh: bool, now: u64) {
        self.charge(now);
        let c = code as usize;
        let resumed = std::mem::take(&mut self.resuming);
        if fresh && !resumed {
            self.calls[c] += 1;
        }
        let outer = self.active[c] == 0;
        self.active[c] += 1;
        self.segs.push(Seg {
            code,
            start: now,
            outer,
        });
    }

    fn leave(&mut self, now: u64) {
        self.charge(now);
        let s = self.segs.pop().expect("a frame left that was entered");
        let c = s.code as usize;
        self.active[c] -= 1;
        if s.outer {
            self.incl[c] += now - s.start;
        }
    }
}

/// Run `f` on the current session.
fn current(f: impl FnOnce(&mut Session)) {
    SESSIONS.with_borrow_mut(|ss| f(ss.last_mut().expect("a VM under the profile registers")));
}

/// A VM made under the sink runs `codes`.
pub(crate) fn register(codes: &[Rc<Code>]) {
    SESSIONS.with_borrow_mut(|ss| ss.push(Session::new(codes)));
}

/// Code `code` starts running in a frame at step count `now`: a fresh call when `fresh`, else a
/// frame or task body resuming.
#[cold]
#[inline(never)]
pub(crate) fn enter(code: u32, fresh: bool, now: u64) {
    current(|s| s.enter(code, fresh, now));
}

/// Code `code` resumes in a frame that parked in a call, which resumes next: that callee's frame
/// starts where it parked, perhaps at its first op, and is not a new call.
#[cold]
#[inline(never)]
pub(crate) fn resume(code: u32, now: u64) {
    current(|s| {
        s.resuming = false;
        s.enter(code, false, now);
        s.resuming = true;
    });
}

/// The frame on top stops running: it returned, failed or parked.
#[cold]
#[inline(never)]
pub(crate) fn leave(now: u64) {
    current(|s| s.leave(now));
}

/// The frame on top tail-calls `code` (`become`), which takes its place.
#[cold]
#[inline(never)]
pub(crate) fn switch(code: u32, now: u64) {
    current(|s| {
        s.leave(now);
        s.enter(code, true, now);
    });
}

/// The task at `path` starts or resumes.
#[cold]
#[inline(never)]
pub(crate) fn task_enter(now: u64, path: &[usize]) {
    current(|s| {
        s.charge(now);
        let next = s.tasks.len();
        let i = *s.task_index.entry(path.to_vec()).or_insert(next);
        if i == next {
            s.tasks.push((path.to_vec(), 0, 0));
        }
        s.task_stack.push((s.cur, now));
        s.cur = i;
    });
}

/// The running task stops: it finished, failed or parked.
#[cold]
#[inline(never)]
pub(crate) fn task_leave(now: u64) {
    current(|s| {
        s.charge(now);
        let (parent, start) = s.task_stack.pop().expect("a task left that was entered");
        s.tasks[s.cur].2 += now - start;
        s.cur = parent;
    });
}

/// The start of a timed capability operation.
pub(crate) struct Timing {
    id: Id,
    wall: Instant,
    cpu: Option<u64>,
}

/// A call of std function `id` starts: timed when it is a capability operation and none is
/// being timed already.
#[cold]
#[inline(never)]
pub(crate) fn cap_begin(id: Option<Id>) -> Option<Timing> {
    let id = id.filter(|&id| crate::record::is_capability_op(id))?;
    let mut fresh = false;
    current(|s| fresh = !std::mem::replace(&mut s.in_cap, true));
    // The CPU interval lies inside the wall interval, so the CPU time is at most the wall time
    // up to the two clocks' resolutions.
    let wall = Instant::now();
    fresh.then(|| Timing {
        id,
        wall,
        cpu: yan_rt::cputime::thread_ns(),
    })
}

/// The operation `t` started, called at op `pc` of code `code`, returned.
#[cold]
#[inline(never)]
pub(crate) fn cap_end(t: Timing, code: u32, pc: usize) {
    let cpu = t
        .cpu
        .zip(yan_rt::cputime::thread_ns())
        .map(|(a, b)| Duration::from_nanos(b.saturating_sub(a)));
    let wall = t.wall.elapsed();
    current(|s| {
        s.in_cap = false;
        let acc = s.ops.entry((t.id, code, pc)).or_default();
        acc.calls += 1;
        acc.wall += wall;
        acc.cpu = match (acc.calls, acc.cpu, cpu) {
            (1, _, c) => c,
            (_, Some(a), Some(c)) => Some(a + c),
            _ => None,
        };
    });
}

/// What one item (a function, method or closure, as panic traces name it) counted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemCount {
    pub name: String,
    /// Where it is declared.
    pub decl: Span,
    /// Steps taken in its own body, its calls' own steps included.
    pub own: u64,
    /// Steps taken while it ran, its callees' included.
    pub inclusive: u64,
    pub calls: u64,
}

/// What one task counted, by its task-tree path as a trace names it (`""` is the root).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskCount {
    pub task: String,
    pub own: u64,
    /// Its own steps and those of the tasks it opened.
    pub inclusive: u64,
}

/// One capability operation at one call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpTime {
    /// `capability.operation`, as a trace names it.
    pub op: String,
    /// The item the call is written in, and where.
    pub item: String,
    pub at: Span,
    pub calls: u64,
    pub wall: Duration,
    /// Thread CPU time; `None` where the platform has no thread clock.
    pub cpu: Option<Duration>,
}

impl OpTime {
    /// Wall time the thread spent off the CPU in the operation.
    pub fn off_cpu(&self) -> Option<Duration> {
        self.cpu.map(|c| self.wall.saturating_sub(c))
    }
}

/// A run's profile.
#[derive(Clone, Debug, Default)]
pub struct Profile {
    /// Every step the run took: the sum of the items' own counts.
    pub total: u64,
    /// Items that ran, most own steps first, then most inclusive, then by name.
    pub items: Vec<ItemCount>,
    /// Tasks, the root first, then by path.
    pub tasks: Vec<TaskCount>,
    /// Capability operations, most off-CPU (else wall) time first.
    pub ops: Vec<OpTime>,
    /// The run's wall time and thread CPU time.
    pub wall: Duration,
    pub cpu: Option<Duration>,
}

impl Profile {
    /// The run's off-CPU time.
    pub fn off_cpu(&self) -> Option<Duration> {
        self.cpu.map(|c| self.wall.saturating_sub(c))
    }
}

/// The profile of `sessions`: codes of one name and declaration are one item (an instance runs
/// as its generic function).
fn resolve(sessions: Vec<Session>) -> Profile {
    let mut p = Profile::default();
    let mut items: HashMap<(String, Span), ItemCount> = HashMap::new();
    let mut tasks: HashMap<String, (u64, u64)> = HashMap::new();
    let mut ops: HashMap<(String, String, Span), OpTime> = HashMap::new();
    for s in sessions {
        p.total += s.stray + s.own.iter().sum::<u64>();
        for (i, c) in s.codes.iter().enumerate() {
            if s.own[i] == 0 && s.incl[i] == 0 && s.calls[i] == 0 {
                continue;
            }
            let e = items
                .entry((c.name.clone(), c.decl))
                .or_insert_with(|| ItemCount {
                    name: c.name.clone(),
                    decl: c.decl,
                    own: 0,
                    inclusive: 0,
                    calls: 0,
                });
            e.own += s.own[i];
            e.inclusive += s.incl[i];
            e.calls += s.calls[i];
        }
        let root = s.own.iter().sum::<u64>() + s.stray;
        for (k, (path, own, incl)) in s.tasks.into_iter().enumerate() {
            // The root task runs the whole session.
            let incl = if k == 0 { root } else { incl };
            let e = tasks.entry(crate::record::task_path(&path)).or_default();
            e.0 += own;
            e.1 += incl;
        }
        for ((id, code, pc), acc) in s.ops {
            let c = &s.codes[code as usize];
            let (cap, op) = crate::record::split(id);
            let at = c.spans[pc];
            let e = ops
                .entry((format!("{cap}.{op}"), c.name.clone(), at))
                .or_insert_with(|| OpTime {
                    op: format!("{cap}.{op}"),
                    item: c.name.clone(),
                    at,
                    calls: 0,
                    wall: Duration::ZERO,
                    cpu: Some(Duration::ZERO),
                });
            e.calls += acc.calls;
            e.wall += acc.wall;
            e.cpu = e.cpu.zip(acc.cpu).map(|(a, b)| a + b);
        }
    }
    p.items = items.into_values().collect();
    p.items.sort_by(|a, b| {
        (b.own, b.inclusive)
            .cmp(&(a.own, a.inclusive))
            .then_with(|| {
                (&a.name, a.decl.line, a.decl.col).cmp(&(&b.name, b.decl.line, b.decl.col))
            })
    });
    p.tasks = tasks
        .into_iter()
        .map(|(task, (own, inclusive))| TaskCount {
            task,
            own,
            inclusive,
        })
        .collect();
    p.tasks.sort_by_key(|t| task_order(&t.task));
    p.ops = ops.into_values().collect();
    p.ops.sort_by(|a, b| {
        let key = |o: &OpTime| o.off_cpu().unwrap_or(o.wall);
        key(b).cmp(&key(a)).then_with(|| {
            (&a.op, &a.item, a.at.line, a.at.col).cmp(&(&b.op, &b.item, b.at.line, b.at.col))
        })
    });
    p
}

/// A task path in tree order: by its indices as numbers.
fn task_order(path: &str) -> Vec<u64> {
    path.split('.')
        .filter(|s| !s.is_empty())
        .map(|s| s.parse().unwrap_or(u64::MAX))
        .collect()
}

/// Sets the profile sink on this thread until dropped, and restores the mode it replaced.
struct Guard(Mode);

impl Drop for Guard {
    fn drop(&mut self) {
        cov::set(self.0);
    }
}

/// Run `f` on this thread under the profile sink, timing it, and return what it counted.
fn profiled<T>(f: impl FnOnce() -> T) -> (T, Profile) {
    SESSIONS.with_borrow_mut(Vec::clear);
    let guard = Guard(cov::set(Mode::Profile));
    let wall = Instant::now();
    let cpu = yan_rt::cputime::thread_ns();
    let r = f();
    let cpu = cpu
        .zip(yan_rt::cputime::thread_ns())
        .map(|(a, b)| Duration::from_nanos(b.saturating_sub(a)));
    let wall = wall.elapsed();
    drop(guard);
    let mut p = resolve(SESSIONS.take());
    p.wall = wall;
    p.cpu = cpu;
    (r, p)
}

/// Run `fn main` of `m` exactly as [`crate::run_reporting`] runs it for `yan run`, profiled.
pub fn run(
    m: &Module,
    written: &Module,
    out: &mut dyn Write,
    args: Vec<String>,
) -> (R<(i32, Option<String>)>, Profile) {
    profiled(|| {
        crate::run_in(
            m,
            written,
            out,
            args,
            yan_core::build_mode::BuildMode::CheckedAll,
        )
    })
}

/// Run the `bench_` function `f` of `m` once, exactly as `yan test --bench` counts it
/// ([`crate::bench`]), profiled: the profile's total is the bench's count.
pub fn bench(
    m: &Module,
    written: &Module,
    f: &str,
    out: &mut (dyn Write + Send),
) -> (R<bool>, Profile) {
    let debug_mode = yan_rt::panic_text::Mode::here();
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                let program = match crate::compile::compile_for(
                    m,
                    written,
                    None,
                    yan_core::build_mode::BuildMode::CheckedAll,
                ) {
                    Ok(program) => program,
                    Err(e) => return (crate::unsupported(e.to_string()), Profile::default()),
                };
                debug_mode.enter(|| {
                    profiled(|| crate::bench::once(m, program, f, crate::Limits::default(), out).0)
                })
            })
            .expect("spawn the profile thread")
            .join()
            .unwrap_or_else(|_| {
                (
                    crate::unsupported("the interpreter crashed"),
                    Profile::default(),
                )
            })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn module(src: &str) -> Module {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        m.unwrap()
    }

    fn item<'p>(p: &'p Profile, name: &str) -> &'p ItemCount {
        p.items.iter().find(|i| i.name == name).unwrap()
    }

    const SUM: &str = "module t\n\
        fn add(let a: i64, let b: i64) -> i64 {\n\
            let r: i64 = add_checked_i64(let a, let b)\n\
            ret r\n\
        }\n\
        fn sum(let n: i64) -> i64 {\n\
            var acc: i64 = 0\n\
            var i: i64 = 0\n\
            loop 'l {\n\
                let done: bool = ge_i64(let i, let n)\n\
                if done { break 'l }\n\
                acc = add(let acc, let i)\n\
                i = add_checked_i64(let i, let 1)\n\
            }\n\
            ret acc\n\
        }\n\
        fn fib(let n: i64) -> i64 {\n\
            let small: bool = lt_i64(let n, let 2)\n\
            if small { ret n }\n\
            let a: i64 = sub_checked_i64(let n, let 1)\n\
            let b: i64 = sub_checked_i64(let n, let 2)\n\
            let x: i64 = fib(let a)\n\
            let y: i64 = fib(let b)\n\
            let r: i64 = add_checked_i64(let x, let y)\n\
            ret r\n\
        }\n\
        fn bench_mixed() -> Unit {\n\
            let s: i64 = sum(let 10)\n\
            let f: i64 = fib(let 5)\n\
            ret ()\n\
        }\n";

    #[test]
    fn a_bench_profile_counts_what_the_bench_gates_on() {
        let m = module(SUM);
        let b = crate::bench(
            &m,
            &m,
            "bench_mixed",
            crate::Limits::default(),
            &mut Vec::new(),
            &|_| 0,
        );
        assert!(matches!(b.result, Ok(true)));
        let (r, p) = bench(&m, &m, "bench_mixed", &mut Vec::new());
        assert!(matches!(r, Ok(true)));
        assert_eq!(
            p.total, b.steps[0],
            "one counter for the bench and the profile"
        );
        assert_eq!(p.items.iter().map(|i| i.own).sum::<u64>(), p.total);
        let root = item(&p, "bench_mixed");
        assert_eq!((root.inclusive, root.calls), (p.total, 1));
        // `sum`: ten loop iterations and ten calls of `add`, plus its own call by the root.
        let sum = item(&p, "sum");
        assert_eq!((sum.own, sum.calls), (20, 1));
        assert_eq!(sum.inclusive, 20, "`add` takes no steps of its own");
        let add = item(&p, "add");
        assert_eq!((add.own, add.inclusive, add.calls), (0, 0, 10));
        // fib(5) makes 15 calls; 14 of them are made by fib, so its own count is 14, and its
        // inclusive count is the same, counted once for the outermost call however deep the
        // recursion.
        let fib = item(&p, "fib");
        assert_eq!((fib.own, fib.inclusive, fib.calls), (14, 14, 15));
        // The root's own steps are its two calls.
        assert_eq!(root.own, 2);
        assert_eq!(p.total, 2 + 20 + 14);
        assert_eq!(
            p.tasks,
            [TaskCount {
                task: String::new(),
                own: p.total,
                inclusive: p.total
            }]
        );
        assert!(p.ops.is_empty());
        assert_eq!(cov::mode(), Mode::Off, "the sink is unset after the run");
    }

    #[test]
    fn tail_calls_hand_the_frame_to_the_callee() {
        let src = "module t\n\
            fn down(let n: i64) -> i64 {\n\
                let done: bool = le_i64(let n, let 0)\n\
                if done { ret 0 }\n\
                let m: i64 = sub_checked_i64(let n, let 1)\n\
                become down(let m)\n\
            }\n\
            fn start() -> i64 {\n\
                become down(let 3)\n\
            }\n\
            fn bench_tail() -> Unit {\n\
                let r: i64 = start()\n\
                ret ()\n\
            }\n";
        let m = module(src);
        let b = crate::bench(
            &m,
            &m,
            "bench_tail",
            crate::Limits::default(),
            &mut Vec::new(),
            &|_| 0,
        );
        let (r, p) = bench(&m, &m, "bench_tail", &mut Vec::new());
        assert!(matches!(r, Ok(true)), "{r:?}");
        assert_eq!(p.total, b.steps[0]);
        // The root calls `start` (1); `start` becomes `down` (1); `down` becomes itself 3 times.
        let start = item(&p, "start");
        assert_eq!((start.own, start.inclusive, start.calls), (1, 1, 1));
        let down = item(&p, "down");
        assert_eq!((down.own, down.calls), (3, 4));
        assert_eq!(p.total, 5);
    }

    #[test]
    fn tasks_are_charged_their_own_steps_and_their_parents_include_them() {
        let src = "module t\n\
            fn spin(let n: i64) -> i64 {\n\
                var i: i64 = 0\n\
                loop 'l {\n\
                    let done: bool = ge_i64(let i, let n)\n\
                    if done { break 'l }\n\
                    i = add_checked_i64(let i, let 1)\n\
                }\n\
                ret i\n\
            }\n\
            fn bench_par() -> Unit {\n\
                par concurrent {\n\
                    { let a: i64 = spin(let 3) }\n\
                    { let b: i64 = spin(let 5) }\n\
                }\n\
                let c: i64 = spin(let 2)\n\
                ret ()\n\
            }\n";
        let m = module(src);
        let b = crate::bench(
            &m,
            &m,
            "bench_par",
            crate::Limits::default(),
            &mut Vec::new(),
            &|_| 0,
        );
        let (r, p) = bench(&m, &m, "bench_par", &mut Vec::new());
        assert!(matches!(r, Ok(true)), "{r:?}");
        assert_eq!(p.total, b.steps[0]);
        let task = |t: &str| p.tasks.iter().find(|x| x.task == t).cloned().unwrap();
        // Each branch: one call and its loop iterations.
        assert_eq!((task("0").own, task("0").inclusive), (4, 4));
        assert_eq!((task("1").own, task("1").inclusive), (6, 6));
        assert_eq!(task("").own, 3, "the call after the block");
        assert_eq!(task("").inclusive, p.total);
        assert_eq!(p.total, 13);
        let tasks: Vec<&str> = p.tasks.iter().map(|t| t.task.as_str()).collect();
        assert_eq!(tasks, ["", "0", "1"]);
    }
    #[test]
    fn a_task_parked_in_a_callee_is_charged_across_its_resumption() {
        let src = "module t\n\
            fn take(inout rx: Receiver[i64]) -> i64 {\n\
                let r: Result[Option[i64], Cancelled] = try std.chan.receiver.recv[i64](inout rx)\n\
                var got: i64 = 0\n\
                match r {\n\
                    Ok { value: Some { value: v } } => {\n\
                        got = v\n\
                    }\n\
                    Ok { value: None } => {\n\
                    }\n\
                    Err { error: e } => {\n\
                        drop e\n\
                    }\n\
                }\n\
                var i: i64 = 0\n\
                loop 'l {\n\
                    let done: bool = ge_i64(let i, let got)\n\
                    if done { break 'l }\n\
                    i = add_checked_i64(let i, let 1)\n\
                }\n\
                ret i\n\
            }\n\
            fn main(cap io: Io) -> Unit {\n\
                let c: Tuple(Sender[i64], Receiver[i64]) = std.chan.Channel[i64](let 0)\n\
                var tx: Sender[i64] = c._0\n\
                var rx: Receiver[i64] = c._1\n\
                par concurrent {\n\
                    {\n\
                        let n: i64 = take(inout rx)\n\
                    }\n\
                    {\n\
                        let w: Result[Unit, Cancelled] = try std.chan.sender.send[i64](inout tx, sink 4)\n\
                        drop w\n\
                    }\n\
                }\n\
                drop rx\n\
                drop tx\n\
                ret ()\n\
            }\n";
        let m = module(src);
        let b = crate::bench(
            &m,
            &m,
            "main",
            crate::Limits::default(),
            &mut Vec::new(),
            &|_| 0,
        );
        assert!(matches!(b.result, Ok(true)), "{:?}", b.result.err());
        let (r, p) = run(&m, &m, &mut Vec::new(), Vec::new());
        assert!(matches!(r, Ok((0, None))), "{r:?}");
        assert_eq!(
            p.total, b.steps[0],
            "the same count with and without limits"
        );
        let take = item(&p, "take");
        // `take` parks in its `recv`, then resumes to loop 4 times: its call (charged to the
        // task's body in `main`) and its iterations.
        assert_eq!((take.own, take.inclusive, take.calls), (4, 4, 1));
        let main = item(&p, "main");
        assert_eq!((main.own, main.inclusive), (p.total - 4, p.total));
        let task = |t: &str| p.tasks.iter().find(|x| x.task == t).cloned().unwrap();
        assert_eq!(task("0").own, 5, "the call of `take` and its 4 iterations");
        assert_eq!(
            task("0").inclusive,
            5,
            "summed over the two runs of the parked task"
        );
        assert_eq!(task("").inclusive, p.total);
        assert_eq!(p.tasks.iter().map(|t| t.own).sum::<u64>(), p.total);
        // The send and the receive are std calls, not capability operations.
        assert!(p.ops.is_empty(), "{:?}", p.ops);
    }

    #[test]
    fn capability_operations_are_timed_by_call_site() {
        let src = "module t\n\
            fn say(cap io: Io, let s: Str) -> Unit {\n\
                std.io.print(cap io, let s)\n\
                ret ()\n\
            }\n\
            fn main(cap io: Io) -> Unit {\n\
                say(cap io, let \"a\")\n\
                say(cap io, let \"b\")\n\
                std.io.print(cap io, let \"c\")\n\
                ret ()\n\
            }\n";
        let m = module(src);
        let mut out = Vec::new();
        let (r, p) = run(&m, &m, &mut out, Vec::new());
        assert!(matches!(r, Ok((0, None))), "{r:?}");
        assert_eq!(String::from_utf8(out).unwrap(), "a\nb\nc\n");
        let mut ops: Vec<(String, String, u32, u64)> = p
            .ops
            .iter()
            .map(|o| (o.op.clone(), o.item.clone(), o.at.line, o.calls))
            .collect();
        ops.sort();
        assert_eq!(
            ops,
            [
                ("io.print".into(), "main".into(), 9, 1),
                ("io.print".into(), "say".into(), 3, 2),
            ]
        );
        // Off-CPU time is wall time less CPU time, never negative.
        assert!(p.ops.iter().all(|o| o.off_cpu() <= Some(o.wall)));
        assert!(p.wall >= p.ops.iter().map(|o| o.wall).sum());
    }
}
