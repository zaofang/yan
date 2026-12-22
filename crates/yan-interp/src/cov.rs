//! The interpreter's coverage sinks (R303), recorded on this thread only while one is set.
//!
//! The edge sink serves `--fuzz`: the edges the VM's conditional ops take and the integer operands
//! its compares see. An edge is (code index, op index, outcome) hashed into a 64 KiB map of hit
//! counts, as AFL's shared map (Zalewski, AFL technical details).
//!
//! The exact sink serves `--coverage`: it keys by (code, op, outcome) with no hashing, and also
//! counts every op run and every call, so each op maps back to its statement span
//! ([`Code::spans`]) for line, region, branch and contract-clause coverage.
//!
//! The debug sink ([`crate::debug`], R306) is a third mode on the same hooks: the VM hands it every
//! op, call and capability read, and it counts no coverage.
//!
//! When no sink is set the VM runs a copy of its loop compiled without the hooks; each call pays
//! one predictable branch on a mode the VM read when it was made, and nothing else.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

pub use crate::compile::ClauseKind;
use crate::compile::{Code, Op};
use yan_diag::Span;

/// Map size: 64 KiB of 8-bit hit counters.
pub const MAP: usize = 1 << 16;
/// Compares one case may log; the rest of a long loop's compares add nothing new.
const MAX_CMPS: usize = 1024;

/// Which sink is set on a thread.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mode {
    Off,
    /// The profile sink of `yan profile` ([`crate::prof`], R307), which counts no coverage.
    Profile,
    /// The hashed edge map and compare log of `--fuzz`.
    Edges,
    /// Exact per-op counts for `--coverage`.
    Exact,
    /// The debugger's recording sink (R306), which counts no coverage.
    Debug,
}

thread_local! {
    /// The sink set on this thread; a VM reads it once, when it is made.
    static MODE: Cell<Mode> = const { Cell::new(Mode::Off) };
    static TRACE: RefCell<Trace> = RefCell::new(Trace::default());
    /// The exact sink: one session per program run under it, the last one current.
    static EXACT: RefCell<Vec<Session>> = const { RefCell::new(Vec::new()) };
    /// What the test threads this thread spawned covered, while it collects.
    static COLLECT: RefCell<Option<Coverage>> = const { RefCell::new(None) };
}

/// What the running case covered.
pub struct Trace {
    /// Hit counts by hashed edge, saturating.
    pub hits: Box<[u8; MAP]>,
    /// Integer compare operands as (a, b), each first seen, in order (comparison logging).
    pub cmps: Vec<(i128, i128)>,
}

impl Default for Trace {
    fn default() -> Trace {
        Trace {
            hits: Box::new([0; MAP]),
            cmps: Vec::new(),
        }
    }
}

/// The sink set on this thread.
pub(crate) fn mode() -> Mode {
    MODE.get()
}

/// Set the debug sink's mode on this thread until the guard drops (R306).
pub(crate) fn debug() -> ModeGuard {
    ModeGuard(MODE.replace(Mode::Debug))
}

/// Set no sink on this thread until the guard drops: a property test's generators run meanwhile,
/// and they are no part of what the test covers or compares (R301, R303).
pub(crate) fn quiet() -> ModeGuard {
    ModeGuard(MODE.replace(Mode::Off))
}

/// Restores the mode a debug run or a generator replaced.
pub(crate) struct ModeGuard(Mode);

impl Drop for ModeGuard {
    fn drop(&mut self) {
        MODE.set(self.0);
    }
}

/// Set an empty edge sink on this thread, so VMs made from now on record into it.
pub fn begin() {
    TRACE.with_borrow_mut(|t| {
        t.hits.fill(0);
        t.cmps.clear();
    });
    MODE.set(Mode::Edges);
}

/// Unset the edge sink and hand `f` what was recorded since `begin`.
pub fn end<T>(f: impl FnOnce(&Trace) -> T) -> T {
    MODE.set(Mode::Off);
    TRACE.with_borrow(f)
}

/// The edge slot of op `pc` of code `code` with `outcome`.
fn slot(code: u32, pc: usize, outcome: bool) -> usize {
    let k = (u64::from(code) << 33) | ((pc as u64) << 1) | u64::from(outcome);
    (k.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 48) as usize
}

/// Record that conditional op `pc` of code `code` went `outcome`, in whichever sink is set.
#[cold]
#[inline(never)]
pub(crate) fn edge(code: u32, pc: usize, outcome: bool) {
    match MODE.get() {
        Mode::Exact => current(|s| {
            let i = s.at(code, pc);
            s.taken[i][usize::from(outcome)] += 1;
        }),
        Mode::Edges => TRACE.with_borrow_mut(|t| {
            let h = &mut t.hits[slot(code, pc, outcome)];
            *h = h.saturating_add(1);
        }),
        Mode::Off | Mode::Debug | Mode::Profile => {}
    }
}

/// Record feature `class` at position `pos` of operation `at` under the edge sink: a value class
/// an operation implemented in Rust saw ([`crate::opcov`]), hashed into the edge map.
pub(crate) fn feature(at: u64, pos: u32, class: u32) {
    if MODE.get() != Mode::Edges {
        return;
    }
    let k = at.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29)
        ^ (u64::from(pos) << 32 | u64::from(class));
    let s = (k.wrapping_mul(0xBF58_476D_1CE4_E5B9) >> 48) as usize;
    TRACE.with_borrow_mut(|t| {
        let h = &mut t.hits[s];
        *h = h.saturating_add(1);
    });
}

/// `edge` of an integer compare and branch, with `cmp` of its operands.
#[cold]
#[inline(never)]
pub(crate) fn cmp_edge(code: u32, pc: usize, outcome: bool, a: i128, b: i128) {
    edge(code, pc, outcome);
    cmp(a, b);
}

/// Log the operands of an integer compare, under the edge sink.
#[cold]
#[inline(never)]
pub(crate) fn cmp(a: i128, b: i128) {
    if a == b || MODE.get() != Mode::Edges {
        return;
    }
    TRACE.with_borrow_mut(|t| {
        if t.cmps.len() < MAX_CMPS && !t.cmps.contains(&(a, b)) {
            t.cmps.push((a, b));
        }
    });
}

/// The exact counts of one program: per op by `start[code] + pc`.
struct Session {
    codes: Vec<Rc<Code>>,
    start: Vec<usize>,
    /// Times each op ran.
    ran: Vec<u64>,
    /// Per op, the times a conditional op went false and true; a contract check, failed and held.
    taken: Vec<[u64; 2]>,
    /// Calls of each code.
    calls: Vec<u64>,
}

impl Session {
    /// The index of op `pc` of code `code`.
    fn at(&self, code: u32, pc: usize) -> usize {
        self.start[code as usize] + pc
    }
}

/// Run `f` on the current session.
fn current(f: impl FnOnce(&mut Session)) {
    EXACT.with_borrow_mut(|ss| {
        f(ss.last_mut()
            .expect("a VM under the exact sink registers its program"))
    });
}

/// A VM made under the exact sink runs `codes`: count into their session, a new one unless it
/// is the program the last VM ran (a property test makes one VM per case).
pub(crate) fn register(codes: &[Rc<Code>]) {
    EXACT.with_borrow_mut(|ss| {
        let same = ss.last().is_some_and(|s| {
            s.codes.len() == codes.len() && s.codes.iter().zip(codes).all(|(a, b)| Rc::ptr_eq(a, b))
        });
        if same {
            return;
        }
        let mut start = Vec::with_capacity(codes.len());
        let mut n = 0;
        for c in codes {
            start.push(n);
            n += c.ops.len();
        }
        ss.push(Session {
            codes: codes.to_vec(),
            start,
            ran: vec![0; n],
            taken: vec![[0; 2]; n],
            calls: vec![0; codes.len()],
        });
    });
}

/// Op `pc` of code `code` is about to run.
#[inline(never)]
pub(crate) fn op(code: u32, pc: usize) {
    current(|s| {
        let i = s.at(code, pc);
        s.ran[i] += 1;
    });
}

/// Code `code` is called.
#[cold]
#[inline(never)]
pub(crate) fn call(code: u32) {
    current(|s| s.calls[code as usize] += 1);
}

/// Contract check or `assert` `pc` of code `code` held or failed.
#[cold]
#[inline(never)]
pub(crate) fn clause(code: u32, pc: usize, held: bool) {
    if MODE.get() == Mode::Exact {
        current(|s| {
            let i = s.at(code, pc);
            s.taken[i][usize::from(held)] += 1;
        });
    }
}

/// Exact coverage, by code: every code of every program run under the sink, run or not.
#[derive(Clone, Debug, Default)]
pub struct Coverage {
    pub codes: Vec<CodeCov>,
    /// Indices into `codes` by name and declaration.
    index: HashMap<(String, Span), Vec<usize>>,
}

/// One compiled function or closure.
#[derive(Clone, Debug, PartialEq)]
pub struct CodeCov {
    /// Its name: `f`, `T.method`, or `closure in f`.
    pub name: String,
    /// Where it is declared.
    pub decl: Span,
    pub calls: u64,
    /// Its ops, by pc.
    pub ops: Vec<OpCov>,
}

/// One op: its statement, the times it ran, and what kind of op it is.
#[derive(Clone, Debug, PartialEq)]
pub struct OpCov {
    pub span: Span,
    pub ran: u64,
    pub kind: OpKind,
    /// Whether any path from the code's entry reaches it. The compiler leaves some ops no path
    /// reaches, as the jump past an `else` after a `then` that returns; they are not code a test
    /// could run.
    pub reachable: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum OpKind {
    Plain,
    /// A conditional op (`JmpIf`, `JmpIfNot`, `CmpJmp`, a `match` arm): times it went false, and
    /// true (the arm matched).
    Branch {
        taken: [u64; 2],
    },
    /// A `requires` or `ensures` check, or a `cost` counter's start, of clause `clause` (its
    /// position among the item's clauses, R874): times it failed, and held (none for `cost`).
    Clause {
        kind: ClauseKind,
        clause: u32,
        taken: [u64; 2],
    },
    /// An `assert`, which is also how a `post` and a `pre` that is not a pure predicate are
    /// checked: times it failed, and held.
    Assert {
        taken: [u64; 2],
    },
}

impl Coverage {
    /// Add `other`'s counts: codes with the same name, declaration and op spans are the same
    /// code (an instance runs as its generic function, and every test recompiles its module).
    pub fn merge(&mut self, other: Coverage) {
        for c in other.codes {
            self.add(c);
        }
    }

    /// Add the counts of one code.
    pub fn add(&mut self, c: CodeCov) {
        let at = self.index.entry((c.name.clone(), c.decl)).or_default();
        match at.iter().copied().find(|&i| same_ops(&self.codes[i], &c)) {
            Some(i) => {
                let d = &mut self.codes[i];
                d.calls += c.calls;
                for (a, b) in d.ops.iter_mut().zip(c.ops) {
                    a.ran += b.ran;
                    match (&mut a.kind, b.kind) {
                        (OpKind::Branch { taken: x }, OpKind::Branch { taken: y })
                        | (OpKind::Assert { taken: x }, OpKind::Assert { taken: y })
                        | (OpKind::Clause { taken: x, .. }, OpKind::Clause { taken: y, .. }) => {
                            x[0] += y[0];
                            x[1] += y[1];
                        }
                        _ => {}
                    }
                }
            }
            None => {
                at.push(self.codes.len());
                self.codes.push(c);
            }
        }
    }
}

fn same_ops(a: &CodeCov, b: &CodeCov) -> bool {
    a.ops.len() == b.ops.len()
        && a.ops.iter().zip(&b.ops).all(|(x, y)| {
            x.span == y.span && std::mem::discriminant(&x.kind) == std::mem::discriminant(&y.kind)
        })
}

/// Which ops of `c` a path from its entry reaches, following every jump an op can take.
fn reachable(c: &Code) -> Vec<bool> {
    let n = c.ops.len();
    let mut seen = vec![false; n];
    let mut todo = vec![0];
    while let Some(pc) = todo.pop() {
        if pc >= n || std::mem::replace(&mut seen[pc], true) {
            continue;
        }
        let next = pc + 1;
        match c.ops[pc] {
            Op::Jmp(to) | Op::Loop(to) => todo.push(to as usize),
            Op::JmpIf { to, .. }
            | Op::JmpIfNot { to, .. }
            | Op::CmpJmp { to, .. }
            | Op::Match { to, .. }
            | Op::SetCont { to, .. } => todo.extend([next, to as usize]),
            Op::Par(i) => {
                let (entries, join) = &c.pars[i as usize];
                todo.extend(entries.iter().map(|e| *e as usize));
                todo.push(*join as usize);
            }
            // The targets of a join point's return are the `SetCont`s that set them.
            Op::JmpCont(_)
            | Op::TaskEnd
            | Op::Ret(_)
            | Op::Fail(_)
            | Op::FailShield(_)
            | Op::Become { .. }
            | Op::Panic(_)
            | Op::CompileError(_)
            | Op::Unsupported(_) => {}
            _ => todo.push(next),
        }
    }
    seen
}

/// `codes` with the counts of `s`, or zero counts.
fn resolve(codes: &[Rc<Code>], s: Option<&Session>) -> Coverage {
    let mut out = Coverage::default();
    for (i, c) in codes.iter().enumerate() {
        if c.ops.is_empty() {
            continue;
        }
        let base = s.map(|s| s.start[i]);
        let live = reachable(c);
        let ran = |pc: usize| base.map_or(0, |b| s.expect("counted").ran[b + pc]);
        let taken = |pc: usize| base.map_or([0; 2], |b| s.expect("counted").taken[b + pc]);
        let ops = c
            .ops
            .iter()
            .enumerate()
            .map(|(pc, op)| OpCov {
                span: c.spans[pc],
                ran: ran(pc),
                reachable: live[pc],
                kind: match *op {
                    Op::JmpIf { .. }
                    | Op::JmpIfNot { .. }
                    | Op::CmpJmp { .. }
                    | Op::Match { .. } => OpKind::Branch { taken: taken(pc) },
                    Op::Check { info, .. }
                    | Op::CostBegin { info, .. }
                    | Op::Decreases { info, .. } => {
                        let k = &c.contracts[info as usize];
                        OpKind::Clause {
                            kind: k.kind,
                            clause: k.clause,
                            taken: taken(pc),
                        }
                    }
                    Op::Assert { .. } => OpKind::Assert { taken: taken(pc) },
                    _ => OpKind::Plain,
                },
            })
            .collect();
        out.add(CodeCov {
            name: c.name.clone(),
            decl: c.decl,
            calls: s.map_or(0, |s| s.calls[i]),
            ops,
        });
    }
    out
}

/// Every code `m` compiles to, with zero counts: what the tests of `m` could cover.
pub fn baseline(m: &yan_core::ast::Module) -> Result<Coverage, yan_core::hash::NestingLimit> {
    Ok(resolve(&crate::compile::compile(m)?.codes, None))
}

/// Start collecting what test threads spawned from this thread cover, from empty.
pub fn collect_begin() {
    COLLECT.set(Some(Coverage::default()));
}

/// Stop collecting and return what was covered since `collect_begin`.
pub fn collect_end() -> Coverage {
    COLLECT.take().unwrap_or_default()
}

/// Whether this thread collects coverage; a test thread spawned from it runs under the exact sink.
pub(crate) fn collecting() -> bool {
    COLLECT.with_borrow(Option::is_some)
}

/// On a fresh test thread: run `f`, under the exact sink when `exact`, and return what it covered.
pub(crate) fn exact<T>(exact: bool, f: impl FnOnce() -> T) -> (T, Option<Coverage>) {
    if !exact {
        return (f(), None);
    }
    EXACT.with_borrow_mut(Vec::clear);
    MODE.set(Mode::Exact);
    let r = f();
    MODE.set(Mode::Off);
    let ss = EXACT.take();
    let mut out = Coverage::default();
    for s in &ss {
        out.merge(resolve(&s.codes, Some(s)));
    }
    (r, Some(out))
}

/// Add what a test thread covered to what this thread collects.
pub(crate) fn absorb(c: Option<Coverage>) {
    if let Some(c) = c {
        COLLECT.with_borrow_mut(|acc| {
            if let Some(acc) = acc {
                acc.merge(c);
            }
        });
    }
}

/// Set `mode` on this thread, returning the mode it replaces.
pub(crate) fn set(mode: Mode) -> Mode {
    MODE.replace(mode)
}

/// AFL's hit-count bucket of a counter, as one bit: 1, 2, 3, 4-7, 8-15, 16-31, 32-127, 128+.
pub fn bucket(n: u8) -> u8 {
    match n {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => 4,
        4..=7 => 8,
        8..=15 => 16,
        16..=31 => 32,
        32..=127 => 64,
        _ => 128,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edges_hash_into_distinct_slots_and_record_only_under_a_sink() {
        assert_ne!(slot(0, 3, true), slot(0, 3, false));
        assert_ne!(slot(0, 3, true), slot(1, 3, true));
        assert_eq!(mode(), Mode::Off);
        begin();
        assert_eq!(mode(), Mode::Edges);
        edge(2, 7, true);
        edge(2, 7, true);
        cmp(5, 9);
        cmp(5, 9);
        let (hits, cmps) = end(|t| (t.hits[slot(2, 7, true)], t.cmps.clone()));
        assert_eq!((hits, cmps), (2, vec![(5, 9)]));
        assert_eq!(mode(), Mode::Off);
        assert_eq!([0, 1, 2, 3, 5, 200].map(bucket), [0, 1, 2, 4, 8, 128]);
    }

    const CLAMP: &str = "module t\n\
        fn clamp(let x: i64, let hi: i64) -> i64\n\
            requires ge_i64(let hi, let 0)\n\
            ensures le_i64(let out, let hi)\n\
        {\n\
            let big: bool = gt_i64(let x, let hi)\n\
            if big { ret hi }\n\
            ret x\n\
        }\n\
        fn unused() -> i64 {\n\
            ret 1\n\
        }\n\
        fn test_clamp() -> bool {\n\
            let a: i64 = clamp(let 5, let 3)\n\
            let b: i64 = clamp(let 1, let 3)\n\
            let c: i64 = clamp(let 2, let 3)\n\
            ret true\n\
        }\n";

    fn code<'c>(c: &'c Coverage, name: &str) -> &'c CodeCov {
        c.codes.iter().find(|c| c.name == name).unwrap()
    }

    #[test]
    fn the_exact_sink_counts_ops_calls_branches_and_clauses_per_code() {
        let (m, d) = yan_core::parse("t.yir", CLAMP);
        assert!(d.is_empty(), "{d:?}");
        let m = m.unwrap();
        // Without collecting, a test runs with no sink and nothing is kept.
        assert!(
            crate::test(
                &m,
                &m,
                "test_clamp",
                crate::Limits::default(),
                &mut Vec::new()
            )
            .unwrap()
        );
        assert!(collect_end().codes.is_empty());
        collect_begin();
        for _ in 0..2 {
            let r = crate::test(
                &m,
                &m,
                "test_clamp",
                crate::Limits::default(),
                &mut Vec::new(),
            );
            assert!(r.unwrap());
        }
        let mut c = collect_end();
        assert!(!collecting());
        let clamp = code(&c, "clamp");
        assert_eq!(clamp.calls, 6, "three calls in each of two runs");
        // The one `if`: taken once and not twice per run.
        let branches: Vec<[u64; 2]> = clamp
            .ops
            .iter()
            .filter_map(|o| match o.kind {
                OpKind::Branch { taken } => Some(taken),
                _ => None,
            })
            .collect();
        assert_eq!(branches, [[4, 2]]);
        // `requires` is clause 0 and checked on every call; `ensures` is clause 1 and checked
        // at each of the two `ret`s, together once per call.
        let mut clauses: Vec<(ClauseKind, u32, [u64; 2])> = clamp
            .ops
            .iter()
            .filter_map(|o| match o.kind {
                OpKind::Clause {
                    kind,
                    clause,
                    taken,
                } => Some((kind, clause, taken)),
                _ => None,
            })
            .collect();
        clauses.sort_by_key(|(_, k, t)| (*k, t[1]));
        assert_eq!(
            clauses,
            [
                (ClauseKind::Requires, 0, [0, 6]),
                (ClauseKind::Ensures, 1, [0, 2]),
                (ClauseKind::Ensures, 1, [0, 4]),
            ]
        );
        // An op counts once per time it runs: the first op runs on every call.
        assert_eq!(clamp.ops[0].ran, 6);
        let lines = clamp
            .ops
            .iter()
            .filter(|o| o.reachable)
            .map(|o| o.span.line);
        assert!(
            lines.clone().all(|l| (2..=8).contains(&l)),
            "{:?}",
            lines.collect::<Vec<_>>()
        );
        // A run code merged with the program's baseline keeps its counts; an unrun one is there
        // with none.
        c.merge(baseline(&m).unwrap());
        assert_eq!(code(&c, "clamp").calls, 6);
        let unused = code(&c, "unused");
        assert_eq!((unused.calls, unused.ops[0].ran), (0, 0));
        assert_eq!(c.codes.iter().filter(|c| c.name == "clamp").count(), 1);
    }

    #[test]
    fn an_unchecked_measure_records_no_clause() {
        let src = "module t\n\
            fn by_int(let n: i64) -> i64\n\
                decreases n\n\
            {\n\
                ret n\n\
            }\n\
            fn by_bool(let b: bool) -> bool\n\
                decreases b\n\
            {\n\
                ret b\n\
            }\n\
            fn test_both() -> bool {\n\
                let x: i64 = by_int(let 1)\n\
                let y: bool = by_bool(let true)\n\
                ret true\n\
            }\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.unwrap();
        collect_begin();
        assert!(
            crate::test(
                &m,
                &m,
                "test_both",
                crate::Limits::default(),
                &mut Vec::new()
            )
            .unwrap()
        );
        let c = collect_end();
        let held = |name| {
            (code(&c, name).ops.iter())
                .filter_map(|o| match o.kind {
                    OpKind::Clause { taken, .. } => Some(taken),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        // A bool measure is not checked (RFC 0195 D3): its clause is never counted as held.
        assert_eq!(held("by_int"), [[0, 1]]);
        assert_eq!(held("by_bool"), [[0, 0]]);
    }

    #[test]
    fn ops_no_path_reaches_are_marked_and_never_run() {
        let src = "module t\n\
            fn pick(let b: bool) -> i64 {\n\
                if b { ret 1 } else { ret 2 }\n\
            }\n\
            fn test_pick() -> bool {\n\
                let x: i64 = pick(let true)\n\
                let y: i64 = pick(let false)\n\
                ret true\n\
            }\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.unwrap();
        collect_begin();
        assert!(
            crate::test(
                &m,
                &m,
                "test_pick",
                crate::Limits::default(),
                &mut Vec::new()
            )
            .unwrap()
        );
        let c = collect_end();
        let pick = code(&c, "pick");
        // Both arms ran; what no path reaches did not, and every other op did.
        assert!(
            pick.ops.iter().all(|o| o.reachable == (o.ran > 0)),
            "{pick:?}"
        );
        let dead = pick.ops.iter().filter(|o| !o.reachable).count();
        let fell_off = pick.ops.iter().filter(|o| o.span.line == 0).count();
        assert_eq!(
            dead,
            fell_off + 1,
            "the jump past `else`, and the trap after the body"
        );
    }
}
