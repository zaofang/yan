//! Property tests (18.4, R301): a test's value parameters are drawn from their types through a
//! choice sequence, and a failure is shrunk by shortening and lowering that sequence, so no type
//! needs its own shrinker (the Hypothesis model; MacIver and Donaldson, ECOOP 2020). The drawing
//! is the derived generators of `yan_core::arbitrary`, Yan Core run here; this module keeps the
//! sequence they read through `prop_choice` and the case, target and shrink loops (#4092).
//! The loops run over an [`Engine`]: the interpreter here (`Interp`), or the checked machine of
//! `yan test --ub`, which runs the same generators and the test as one program.

use std::cell::{Cell, RefCell};
use std::io::Write;
use std::rc::Rc;

use yan_core::arbitrary::{self, kind};
use yan_core::ast::{FnDef, Item, ItemKind, Module, Param};
use yan_rt::cov::Trace;
use yan_rt::rand::{ChaCha8, below, split};
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::{CheckTime, Limits, Mode, R, Stop, Value, compile, fault, panic_with, prelude};

thread_local! {
    /// Set while a property test case runs on this thread.
    static IN_CASE: Cell<bool> = const { Cell::new(false) };
    /// Set by an `assume(False)` of the running case.
    static DISCARDED: Cell<bool> = const { Cell::new(false) };
    /// The highest `target(score)` of the running case.
    static SCORE: Cell<Option<f64>> = const { Cell::new(None) };
    /// The choices of the case whose arguments are being drawn, which `prop_choice` reads.
    static DRAWING: RefCell<Option<Drawing>> = const { RefCell::new(None) };
}

/// What the derived generators of one case read and charge (R301): the choice sequence, and, on
/// the interpreter, the step budget a step choice spends, one step per value and per collection
/// element.
pub struct Drawing {
    src: Source,
    /// The interpreter's budget; the checked machine runs a case under none.
    meter: Option<Meter>,
    /// What a missing generator reports, by index.
    missing: Rc<[String]>,
}

/// The budget the interpreter's drawing of one case charges.
struct Meter {
    limits: Limits,
    /// Heap bytes the case holds outside the generator's interpreter: the arguments drawn and
    /// shown so far.
    outside: usize,
    /// Steps charged so far.
    steps: u64,
}

impl Drawing {
    /// The choices of a case, drawn from `prefix`, then `rng`, then zero, under no budget; a
    /// missing generator reports `missing[bound]` (`yan_core::arbitrary::Arbitrary::missing`).
    pub fn new(prefix: &[u64], rng: Option<ChaCha8>, missing: Rc<[String]>) -> Drawing {
        Drawing {
            src: Source {
                prefix: prefix.to_vec(),
                rng,
                drawn: Vec::new(),
                bounds: Vec::new(),
                overrun: false,
            },
            meter: None,
            missing,
        }
    }

    /// `prop_choice(kind, bound)` (`yan_core::arbitrary::kind`), under no budget.
    pub fn choice(&mut self, kind: u64, bound: u64) -> R<u64> {
        self.choose(kind, bound, 0)
    }

    /// Whether the case drew more than `MAX_DRAWS` choices, which discards it.
    pub fn overrun(&self) -> bool {
        self.src.overrun
    }

    /// The choices drawn and the bound of each.
    pub fn finish(self) -> (Vec<u64>, Vec<u64>) {
        (self.src.drawn, self.src.bounds)
    }

    /// `prop_choice(kind, bound)`; a step choice passes `vm_base` to [`Meter::step`].
    fn choose(&mut self, k: u64, bound: u64, vm_base: usize) -> R<u64> {
        Ok(match k {
            kind::UNIFORM => self.src.draw(bound),
            kind::BIASED => self.src.draw_biased(bound),
            kind::CHAR => self.src.draw_char(bound),
            kind::STEP => {
                if let Some(m) = self.meter.as_mut() {
                    m.step(vm_base)?;
                }
                0
            }
            kind::MISSING => {
                let what = usize::try_from(bound)
                    .ok()
                    .and_then(|i| self.missing.get(i))
                    .cloned()
                    .unwrap_or_else(|| format!("missing generator {bound}"));
                return Err(Stop::Unsupported(what));
            }
            kind::REFUSED => {
                self.src.overrun = true;
                0
            }
            _ => return super::unsupported(format!("`{}` of kind {k}", arbitrary::CHOICE)),
        })
    }
}

impl Meter {
    /// One step: the budget's time, heap and steps, in that order. `vm_base` is the live heap
    /// when the generator's interpreter set its budget, after making its own stack, so the heap
    /// charged is the values drawn, as when the host drew them.
    fn step(&mut self, vm_base: usize) -> R<()> {
        self.limits.check_time()?;
        let held = yan_rt::heap::live()
            .saturating_sub(vm_base)
            .saturating_add(self.outside);
        if held > self.limits.heap {
            return Err(Stop::Limit("heap"));
        }
        self.limits.steps = self
            .limits
            .steps
            .checked_sub(1)
            .ok_or(Stop::Limit("steps"))?;
        self.steps += 1;
        Ok(())
    }
}

/// `prop_choice(kind, bound)` (`yan_core::arbitrary::kind`).
fn choice(k: u64, bound: u64, vm_base: usize) -> R<Value> {
    DRAWING.with_borrow_mut(|d| {
        let Some(d) = d.as_mut() else {
            return super::unsupported(format!(
                "`{}` outside the generator of a property test",
                arbitrary::CHOICE
            ));
        };
        Ok(Value::Int(d.choose(k, bound, vm_base)?.into()))
    })
}

/// Whether a property test case is running on this thread.
pub(crate) fn in_case() -> bool {
    IN_CASE.get()
}

/// A case's highest `target` score once it calls `target(x)`, its highest before being `best`;
/// `Err` is the message of the `contract` panic that a score that is not finite raises (R301).
pub fn target_score(best: Option<f64>, x: f64) -> Result<f64, String> {
    if !x.is_finite() {
        return Err(format!("target score {x} is not finite"));
    }
    Ok(best.map_or(x, |s| s.max(x)))
}

/// `std.test.assume`, `std.test.note` and `std.test.target` (R301), and the choice primitive of
/// the derived generators, `prop_choice`.
pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        PROP_CHOICE,
        Bind::Vm(|vm, _, a| {
            let arg = |v: &Value| match v {
                Value::Int(n) => u64::try_from(*n).ok(),
                _ => None,
            };
            match a {
                [k, b] if let (Some(k), Some(b)) = (arg(k), arg(b)) => {
                    choice(k, b, vm.heap_base().unwrap_or_else(yan_rt::heap::live))
                }
                _ => bad_args(PROP_CHOICE),
            }
        }),
    ),
    (
        STD_TEST_TARGET,
        // Outside a property test there is nothing to steer.
        Bind::Plain(|a| match a {
            [Value::Float(_)] if !IN_CASE.get() => Ok(Value::Unit),
            [Value::Float(x)] => match target_score(SCORE.get(), *x) {
                Ok(s) => {
                    SCORE.set(Some(s));
                    Ok(Value::Unit)
                }
                Err(m) => panic_with("contract", m),
            },
            _ => bad_args(STD_TEST_TARGET),
        }),
    ),
    (
        STD_TEST_ASSUME,
        Bind::Plain(|a| match a {
            [Value::Bool(true)] => Ok(Value::Unit),
            // Ends the case; the runner discards it and nothing is printed.
            [Value::Bool(false)] if IN_CASE.get() => {
                DISCARDED.set(true);
                Err(Stop::Limit("assume"))
            }
            [Value::Bool(false)] => panic_with("assert", yan_rt::panic_text::ASSUME_OUTSIDE),
            _ => bad_args(STD_TEST_ASSUME),
        }),
    ),
    (
        STD_TEST_NOTE,
        // A test's output is shown only when it fails, and outside a test a note says nothing.
        Bind::Cap(|it, a| match a {
            [v] => {
                if it.test {
                    let note = prelude::show(v, false);
                    crate::hold::line(it, yan_rt::held::Stream::Out, &note)?;
                }
                Ok(Value::Unit)
            }
            _ => bad_args(STD_TEST_NOTE),
        }),
    ),
];

/// Draws past this many end a case as overrun; it counts as a discard.
const MAX_DRAWS: usize = 8 * 1024;
/// Test runs one shrink may spend.
const MAX_SHRINKS: u32 = 2000;
/// A choice below this many is lowered, once the other passes stop, by trying every smaller
/// value in turn: one byte, as Hypothesis 3.12's minimizer did for a one-byte block. It covers
/// a character's whole [`arbitrary::ASCII`] table and the scalar choices past it that repeat
/// ASCII, where failing is seldom monotone in the choice (#4104).
const SCAN_BELOW: u64 = 256;

/// The outcome of a property test: `result` and `fired` are those of the reported case, the
/// first failure after shrinking or else the last passing case.
pub struct Prop {
    pub result: R<bool>,
    pub fired: Vec<yan_rt::fault::Fired>,
    /// `name = value` for each value parameter of the failing case.
    pub args: Vec<String>,
    /// The failing case's choice sequence.
    pub choices: Vec<u64>,
    /// Cases run before the failure, or all of them.
    pub cases: u32,
    /// Discards exceeded ten times the case budget (R301).
    pub gave_up: bool,
    /// The choice sequence of the passing case with the highest `target` score, if any.
    pub best: Vec<u64>,
    /// The 6.7 item and message of a UB the reported case hit (the checked machine only), which
    /// fails the test whatever `result` says.
    pub ub: Option<(u8, String)>,
}

/// Run property test `f` of `m`: first each sequence in `replay`, then up to `cases` cases
/// drawn from `seed` (R301). The reported case's output goes to `out`.
#[allow(clippy::too_many_arguments)]
pub fn test_prop(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    spent: &mut u64,
    sim: Option<i128>,
    seed: u64,
    cases: u32,
    replay: &[Vec<u64>],
) -> Prop {
    on_test_thread(|| match Runner::new(m, written, f, limits, spent, sim) {
        Ok(mut runner) => runner.run(out, seed, cases, replay),
        Err(e) => Prop::unsupported(e.to_string(), 0),
    })
    .unwrap_or_else(Prop::crashed)
}

/// Run a property test's cases on `engine`: first each sequence in `replay`, then up to `cases`
/// cases drawn from `seed`, targeting and shrinking as [`test_prop`] does (R301). The reported
/// case's output goes to `out`. Runs on the calling thread.
pub fn run_prop<E: Engine + ?Sized>(
    engine: &mut E,
    out: &mut (dyn Write + Send),
    seed: u64,
    cases: u32,
    replay: &[Vec<u64>],
) -> Prop {
    Runner::with(engine).run(out, seed, cases, replay)
}

/// `name = value` for each value parameter of property test `f` of `m`, drawn on the interpreter
/// from `choices`: the arguments another engine's case drew from them, since the derived
/// generators make the same values from the same choices on every engine (#4092).
pub fn shown_args(m: &Module, f: &str, choices: &[u64]) -> R<Vec<String>> {
    on_test_thread(|| {
        let mut spent = 0;
        let mut g = Gen::new(m, m, f, Limits::default(), &mut spent);
        let mut args = Vec::new();
        match g.generate(choices, None, &mut args) {
            // A default that panicked has no value: those before it are shown.
            Ok(_) | Err(Stop::Panic(_)) => Ok(args),
            Err(e) => Err(e),
        }
    })
    .unwrap_or_else(|| super::unsupported("the interpreter crashed"))
}

/// Run `f` on a thread of its own with a deep stack, as every property test case runs; `None`
/// when the interpreter crashed.
/// A thread collecting coverage gets what the test covered (R303).
pub(crate) fn on_test_thread<T: Send>(f: impl FnOnce() -> T + Send) -> Option<T> {
    let exact = crate::cov::collecting();
    let debug_mode = yan_rt::panic_text::Mode::here();
    let (r, c) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || debug_mode.enter(|| crate::cov::exact(exact, f)))
            .expect("spawn the test thread")
            .join()
            .map_or((None, None), |(r, c)| (Some(r), c))
    });
    crate::cov::absorb(c);
    r
}

impl Prop {
    pub(crate) fn limited(limit: &'static str, cases: u32) -> Prop {
        let mut result = Self::unsupported(String::new(), cases);
        result.result = Err(Stop::Limit(limit));
        result
    }

    /// The interpreter itself crashed running the test.
    pub(crate) fn crashed() -> Prop {
        Prop::unsupported("the interpreter crashed".into(), 0)
    }

    /// A test that could not run: `what` is not supported yet.
    pub(crate) fn unsupported(what: String, cases: u32) -> Prop {
        Prop {
            result: super::unsupported(what),
            fired: Vec::new(),
            args: Vec::new(),
            choices: Vec::new(),
            cases,
            gave_up: false,
            best: Vec::new(),
            ub: None,
        }
    }
}

/// A case's arguments and the choices drawn for them.
type Drawn = (Vec<Value>, Vec<u64>);

/// How one case ended, as far as shrinking cares: a failure keeps its kind and place.
#[derive(PartialEq)]
pub(crate) enum Outcome {
    Pass,
    Fail(String),
    Discard,
    Unsupported(String),
    Limit(&'static str),
}

/// What runs a property test's cases (#4092): it draws the test's value arguments with the
/// derived generators of `yan_core::arbitrary`, whose `prop_choice` reads a [`Drawing`], and runs
/// the test on them. The case, target and shrink loops are the engine's caller's.
pub trait Engine {
    /// Run one case, its choices drawn from `prefix`, then `rng`, then zero. `args`, when given,
    /// gets `name = value` for each value argument; `out` gets what the test printed. `cov`,
    /// when given, is emptied and gets the edges and compare operands of the test's own run,
    /// never its generators' (R303): what `yan test --fuzz` steers by.
    fn run(
        &mut self,
        prefix: &[u64],
        rng: Option<ChaCha8>,
        args: Option<&mut Vec<String>>,
        out: &mut Vec<u8>,
        cov: Option<&mut Trace>,
    ) -> Ran;

    /// The bound of each choice the last case drew, in draw order (choice `i` was in
    /// `[0, bounds[i]]`), from the last drawing that finished, overrun or not; taken. The
    /// engine keeps them until its next drawing finishes, so a case's body holds only its own.
    fn take_bounds(&mut self) -> Vec<u64>;
}

impl<E: Engine + ?Sized> Engine for &mut E {
    fn run(
        &mut self,
        prefix: &[u64],
        rng: Option<ChaCha8>,
        args: Option<&mut Vec<String>>,
        out: &mut Vec<u8>,
        cov: Option<&mut Trace>,
    ) -> Ran {
        (**self).run(prefix, rng, args, out, cov)
    }

    fn take_bounds(&mut self) -> Vec<u64> {
        (**self).take_bounds()
    }
}

/// One case as an [`Engine`] ran it.
pub struct Ran {
    pub end: End,
    /// The choices the case drew; empty unless the test ran.
    pub drawn: Vec<u64>,
    /// The case's highest `target` score, if it called `target`.
    pub score: Option<f64>,
    /// The fault plan: the faults that fired, in order (RFC 0070 D2).
    pub fired: Vec<yan_rt::fault::Fired>,
}

/// How a case ended.
pub enum End {
    /// Drawing the arguments stopped before the test ran.
    Drawing(Stop),
    /// The drawing took more than `MAX_DRAWS` choices; the case is discarded unrun.
    Overrun,
    /// The test's `assume` failed; the case is discarded.
    Discarded,
    /// The test returned (`Ok(true)`), returned a failure (`Ok(false)`) or stopped.
    Returned(R<bool>),
    /// A UB of 6.7 item `.0` with its message (the checked machine only).
    Ub(u8, String),
}

impl Ran {
    /// A case whose drawing stopped or overran.
    fn unrun(end: End) -> Ran {
        Ran {
            end,
            drawn: Vec::new(),
            score: None,
            fired: Vec::new(),
        }
    }
}

/// The case, target and shrink loops of one property test, over `engine`.
pub(crate) struct Runner<E> {
    engine: E,
    exhausted: Option<&'static str>,
    /// The `target` score of the last case run, if it called `target`.
    score: Option<f64>,
}

/// The interpreter as an [`Engine`]: the test's program, and the generators run apart from it.
pub(crate) struct Interp<'m, 's> {
    draws: Gen<'m, 's>,
    program: compile::Program,
    sim: Option<i128>,
}

/// The interpreter's drawing of a property test's arguments, under the test's budget.
pub(crate) struct Gen<'m, 's> {
    m: &'m Module,
    f: &'m str,
    pub(crate) limits: Limits,
    heap_base: usize,
    pub(crate) spent: &'s mut u64,
    /// The bound of each choice the last drawing drew, from the last that finished or panicked; the
    /// next one replaces them as it finishes, before the test runs.
    pub(crate) bounds: Vec<u64>,
    /// The choices drawn by a drawing that panicked.
    stopped: Vec<u64>,
    /// The derived generators of the test's value parameters, or why there are none.
    arb: Result<Rc<Arb>, String>,
}

/// The derived generators of one property test (`yan_core::arbitrary`), compiled apart from the
/// test, so the test's program, coverage and compare log are as if the host drew its arguments.
struct Arb {
    module: Module,
    program: compile::Program,
    /// The generator of each value parameter.
    params: Vec<String>,
    missing: Rc<[String]>,
}

impl Arb {
    /// The generators of the value parameters of `fn f` of `m`.
    fn derive(m: &Module, f: &str) -> Result<Arb, String> {
        let params = test_item(m, f).map(arbitrary::params).unwrap_or_default();
        let a = arbitrary::derive(m, &params)?;
        let optimized = (a.code)
            .then(|| yan_opt::interp_module(f, &a.module))
            .transpose()
            .map_err(|e| match e {
                yan_opt::Error::Diag(d) => d.render_line(None),
                yan_opt::Error::Unsupported(w) => w,
            })?;
        let module = optimized.unwrap_or_else(|| a.module.clone());
        let program = compile::compile_for(
            &module,
            &a.module,
            None,
            yan_core::build_mode::BuildMode::CheckedAll,
        )
        .map_err(|e| e.to_string())?;
        Ok(Arb {
            module,
            program,
            params: a.params,
            missing: a.missing.into(),
        })
    }

    /// Draws a value with generator `f`, at depth 0, under `limits`' time and heap. The steps
    /// it charges go through `prop_choice`, so its own run is not counted, and it has a call
    /// depth of its own, so the test's depth budget stays the body's.
    fn draw(&self, f: &str, limits: Limits) -> R<Value> {
        let _quiet = crate::cov::quiet();
        let limits = Limits {
            steps: u64::MAX,
            depth: Limits::default().depth,
            ..limits
        };
        match super::entry_in(
            &self.module,
            self.program.clone(),
            f,
            &mut std::io::sink(),
            Some(limits),
            Vec::new(),
            &mut 0,
            Mode::Args(vec![Value::Int(0)]),
            &mut None,
        )? {
            Ok(v) => Ok(v),
            Err(e) => super::unsupported(format!("the generator `{f}` failed with {e:?}")),
        }
    }
}

/// The last `fn f` of `m`.
fn test_item<'m>(m: &'m Module, f: &str) -> Option<&'m Item> {
    (m.items.iter().rev()).find(|i| matches!(&i.kind, ItemKind::Fn(d) if d.path.join(".") == f))
}

fn test_fn<'m>(m: &'m Module, f: &str) -> Option<&'m FnDef> {
    match &test_item(m, f)?.kind {
        ItemKind::Fn(d) => Some(d),
        _ => None,
    }
}

/// The passing case with the highest `target` score: (score, choices).
type Best = Option<(f64, Vec<u64>)>;

impl<'m, 's> Runner<Interp<'m, 's>> {
    pub(crate) fn new(
        m: &'m Module,
        written: &Module,
        f: &'m str,
        limits: Limits,
        spent: &'s mut u64,
        sim: Option<i128>,
    ) -> Result<Self, String> {
        let program = compile::compile_for(
            m,
            written,
            None,
            yan_core::build_mode::BuildMode::CheckedAll,
        )?;
        Ok(Runner::with(Interp {
            draws: Gen::new(m, written, f, limits, spent),
            program,
            sim,
        }))
    }
}

impl<'m, 's> Gen<'m, 's> {
    /// The drawing of the arguments of `fn f` of `m` under `limits`. The types it draws are those
    /// of `written`, which still has the refined ones.
    fn new(
        m: &'m Module,
        written: &Module,
        f: &'m str,
        limits: Limits,
        spent: &'s mut u64,
    ) -> Self {
        let arb = Arb::derive(written, f).map(Rc::new);
        // The generators, like the test's program, are made before the heap budget starts.
        Gen {
            m,
            f,
            limits,
            heap_base: yan_rt::heap::live(),
            spent,
            bounds: Vec::new(),
            stopped: Vec::new(),
            arb,
        }
    }
}

impl<E: Engine> Runner<E> {
    pub(crate) fn with(engine: E) -> Self {
        Runner {
            engine,
            exhausted: None,
            score: None,
        }
    }

    /// [`Engine::take_bounds`].
    pub(crate) fn take_bounds(&mut self) -> Vec<u64> {
        self.engine.take_bounds()
    }

    fn run(
        &mut self,
        out: &mut (dyn Write + Send),
        seed: u64,
        cases: u32,
        replay: &[Vec<u64>],
    ) -> Prop {
        let mut failing = None;
        let mut best: Best = None;
        for r in replay {
            match self.case(r, None) {
                (Outcome::Fail(k), drawn) => {
                    failing = Some((k, drawn));
                    break;
                }
                (Outcome::Limit(l), _) => return Prop::limited(l, 0),
                (Outcome::Pass, drawn) => self.keep_best(&mut best, drawn),
                _ => {}
            }
        }
        let (mut ran, mut discards) = (0, 0);
        // Once the test calls `target`, the second half of the budget climbs from the best case.
        while failing.is_none() && ran < cases && !(best.is_some() && ran >= cases / 2) {
            // The first case is the simplest one, all choices zero.
            let n = ran + discards;
            let rng = (n > 0).then(|| ChaCha8::new(split(seed, 0, u64::from(n))));
            match self.case(&[], rng) {
                (Outcome::Pass, drawn) => {
                    ran += 1;
                    self.keep_best(&mut best, drawn);
                }
                (Outcome::Fail(k), drawn) => failing = Some((k, drawn)),
                (Outcome::Discard, _) => {
                    discards += 1;
                    if discards > cases.saturating_mul(10) {
                        return self.report(out, Vec::new(), ran, true, Vec::new());
                    }
                }
                (Outcome::Unsupported(what), _) => return Prop::unsupported(what, ran),
                (Outcome::Limit(l), _) => return Prop::limited(l, ran),
            }
        }
        if failing.is_none()
            && let Some(b) = best.as_mut()
        {
            failing = self.optimise(b, &mut ran, cases);
        }
        if let Some(l) = self.exhausted {
            return Prop::limited(l, ran);
        }
        match failing {
            Some((kind, drawn)) => self.minimize(out, &kind, drawn, ran),
            None => {
                let best = best.map(|(_, c)| c).unwrap_or_default();
                self.report(out, Vec::new(), ran, false, best)
            }
        }
    }

    /// Shrink failing case `drawn` while it fails with `kind`, and report the least one.
    pub(crate) fn minimize(
        &mut self,
        out: &mut (dyn Write + Send),
        kind: &str,
        drawn: Vec<u64>,
        ran: u32,
    ) -> Prop {
        let least = shrink(drawn, |c| match self.case(c, None) {
            (Outcome::Fail(k), d) if k == kind => Ok(Some(d)),
            (Outcome::Limit(l), _) => Err(l),
            _ => Ok(None),
        });
        match least {
            Ok(least) => self.report(out, least, ran, false, Vec::new()),
            Err(l) => Prop::limited(l, ran),
        }
    }

    fn keep_best(&self, best: &mut Best, drawn: Vec<u64>) {
        if let Some(s) = self.score
            && best.as_ref().is_none_or(|(b, _)| s > *b)
        {
            *best = Some((s, drawn));
        }
    }

    /// Hill climbing on `best`'s choices, as Hypothesis's target phase: move each choice up,
    /// then down, by the most that keeps raising the score, until the budget is spent or no
    /// move helps. Returns a failure it runs into.
    fn optimise(
        &mut self,
        best: &mut (f64, Vec<u64>),
        ran: &mut u32,
        cases: u32,
    ) -> Option<(String, Vec<u64>)> {
        let mut failing = None;
        loop {
            let before = best.0;
            let mut i = 0;
            while i < best.1.len() {
                for up in [true, false] {
                    let base = best.1.clone();
                    find_integer(|k| {
                        if failing.is_some() || self.exhausted.is_some() || *ran >= cases {
                            return false;
                        }
                        let moved = if up {
                            base[i].checked_add(k)
                        } else {
                            base[i].checked_sub(k)
                        };
                        let Some(v) = moved else { return false };
                        let mut c = base.clone();
                        c[i] = v;
                        *ran += 1;
                        match self.case(&c, None) {
                            (Outcome::Fail(kind), d) => {
                                failing = Some((kind, d));
                                false
                            }
                            (Outcome::Pass, d) => match self.score {
                                Some(s) if s > best.0 => {
                                    *best = (s, d);
                                    true
                                }
                                _ => false,
                            },
                            _ => false,
                        }
                    });
                }
                i += 1;
            }
            if failing.is_some() || self.exhausted.is_some() || *ran >= cases || best.0 <= before {
                return failing;
            }
        }
    }

    /// Rerun the reported case into `out`; an empty `choices` after passing cases reruns the
    /// simplest case, whose output stands for the test's.
    fn report(
        &mut self,
        out: &mut (dyn Write + Send),
        choices: Vec<u64>,
        cases: u32,
        gave_up: bool,
        best: Vec<u64>,
    ) -> Prop {
        let mut args = Vec::new();
        let mut buf = Vec::new();
        let (result, fired, ub) = match self.exhausted {
            Some(l) => (Err(Stop::Limit(l)), Vec::new(), None),
            None => {
                let ran = self
                    .engine
                    .run(&choices, None, Some(&mut args), &mut buf, None);
                match ran.end {
                    End::Overrun => (Ok(true), Vec::new(), None),
                    End::Drawing(e) => (Err(e), Vec::new(), None),
                    // The simplest case of a passing test may itself be discarded.
                    End::Discarded => (Ok(true), ran.fired, None),
                    End::Returned(r) => (r, ran.fired, None),
                    End::Ub(item, what) => (Ok(true), ran.fired, Some((item, what))),
                }
            }
        };
        let _ = out.write_all(&buf);
        let failed = !matches!(result, Ok(true)) || ub.is_some();
        Prop {
            result: if gave_up && !matches!(result, Err(Stop::Limit(_))) {
                Ok(false)
            } else {
                result
            },
            fired,
            args: if failed { args } else { Vec::new() },
            choices: if failed { choices } else { Vec::new() },
            cases,
            gave_up,
            best: if failed { Vec::new() } else { best },
            ub,
        }
    }

    /// Draw the arguments from `prefix` then `rng`, and run the test once.
    pub(crate) fn case(&mut self, prefix: &[u64], rng: Option<ChaCha8>) -> (Outcome, Vec<u64>) {
        self.case_in(prefix, rng, None)
    }

    /// [`Runner::case`], recording into `cov` what the test's run covered (R303); a case that
    /// did not run the test leaves it empty.
    pub(crate) fn covered(
        &mut self,
        prefix: &[u64],
        rng: Option<ChaCha8>,
        cov: &mut Trace,
    ) -> (Outcome, Vec<u64>) {
        cov.clear();
        self.case_in(prefix, rng, Some(cov))
    }

    fn case_in(
        &mut self,
        prefix: &[u64],
        rng: Option<ChaCha8>,
        cov: Option<&mut Trace>,
    ) -> (Outcome, Vec<u64>) {
        if let Some(l) = self.exhausted {
            return (Outcome::Limit(l), Vec::new());
        }
        let ran = self.engine.run(prefix, rng, None, &mut Vec::new(), cov);
        let o = match ran.end {
            End::Overrun => return (Outcome::Discard, Vec::new()),
            End::Drawing(Stop::Limit(l)) => {
                self.exhausted = Some(l);
                return (Outcome::Limit(l), Vec::new());
            }
            End::Drawing(Stop::Unsupported(what)) => {
                return (Outcome::Unsupported(what), Vec::new());
            }
            End::Drawing(e) => return (Outcome::Unsupported(format!("{e:?}")), Vec::new()),
            End::Discarded => Outcome::Discard,
            // A UB keeps its 6.7 item, so shrinking cannot slip to another one.
            End::Ub(item, _) => Outcome::Fail(format!("ub({item})")),
            End::Returned(Ok(true)) => Outcome::Pass,
            End::Returned(Ok(false)) => Outcome::Fail("returned a failure".into()),
            // An assert keeps its line, so shrinking cannot slip to another assert.
            End::Returned(Err(Stop::Panic(p))) if p.kind == "assert" => Outcome::Fail(format!(
                "assert {}",
                p.message.split(':').next().unwrap_or("")
            )),
            End::Returned(Err(Stop::Panic(p))) => Outcome::Fail(p.kind),
            End::Returned(Err(Stop::Limit(l))) => {
                self.exhausted = Some(l);
                Outcome::Limit(l)
            }
            End::Returned(Err(Stop::Unsupported(what))) => Outcome::Unsupported(what),
        };
        self.score = ran.score;
        (o, ran.drawn)
    }
}

impl Engine for Interp<'_, '_> {
    fn run(
        &mut self,
        prefix: &[u64],
        rng: Option<ChaCha8>,
        args: Option<&mut Vec<String>>,
        out: &mut Vec<u8>,
        cov: Option<&mut Trace>,
    ) -> Ran {
        let mut scratch = Vec::new();
        let r = self
            .draws
            .generate(prefix, rng, args.unwrap_or(&mut scratch));
        let (vals, drawn) = match r {
            Ok(Some(v)) => v,
            Ok(None) => return Ran::unrun(End::Overrun),
            // A panic of a parameter's default is one of the test.
            Err(e @ Stop::Panic(_)) => {
                let drawn = std::mem::take(&mut self.draws.stopped);
                let end = End::Returned(Err(e));
                return Ran {
                    drawn,
                    ..Ran::unrun(end)
                };
            }
            Err(e) => return Ran::unrun(End::Drawing(e)),
        };
        fault::begin(self.sim);
        let r = match cov {
            Some(t) => crate::cov::record(t, || self.call(vals, out)),
            None => self.call(vals, out),
        };
        let fired = fault::take_fired();
        let score = SCORE.take();
        Ran {
            end: if DISCARDED.take() {
                End::Discarded
            } else {
                End::Returned(r)
            },
            drawn,
            score,
            fired,
        }
    }

    fn take_bounds(&mut self) -> Vec<u64> {
        std::mem::take(&mut self.draws.bounds)
    }
}

impl Interp<'_, '_> {
    fn call(&mut self, vals: Vec<Value>, out: &mut Vec<u8>) -> R<bool> {
        let g = &mut self.draws;
        let mut used = 0;
        let limits = Limits {
            heap: g.limits.remaining_heap(g.heap_base),
            ..g.limits
        };
        IN_CASE.set(true);
        DISCARDED.set(false);
        SCORE.set(None);
        let r = super::entry_in(
            g.m,
            self.program.clone(),
            g.f,
            out,
            Some(limits),
            Vec::new(),
            &mut used,
            Mode::Args(vals),
            &mut None,
        )
        .map(|r| r.is_ok());
        IN_CASE.set(false);
        *g.spent += used;
        g.limits.steps = g.limits.steps.saturating_sub(used);
        r
    }
}

impl Gen<'_, '_> {
    /// The value arguments of the test and the choices drawn for them; `None` when the case
    /// overran its draws.
    pub(crate) fn generate(
        &mut self,
        prefix: &[u64],
        rng: Option<ChaCha8>,
        args: &mut Vec<String>,
    ) -> R<Option<Drawn>> {
        self.charge()?;
        let def = test_fn(self.m, self.f)
            .ok_or_else(|| Stop::Unsupported(format!("no `fn {}` in the module", self.f)))?;
        let (limits, heap_base) = (self.limits, self.heap_base);
        let arity = def
            .params
            .iter()
            .filter(|p| matches!(p, Param::Value { .. }))
            .count();
        let mut left = limits.remaining_heap(heap_base);
        crate::value_storage::take(&mut left, arity, std::mem::size_of::<Value>())?;
        crate::value_storage::take(&mut left, arity, std::mem::size_of::<String>())?;
        let mut vals = Vec::with_capacity(arity);
        args.clear();
        args.reserve_exact(arity);
        let arb = match (&self.arb, arity) {
            (_, 0) => None,
            (Ok(a), _) => Some(a.clone()),
            (Err(e), _) => return Err(Stop::Unsupported(e.clone())),
        };
        let mut drawing = Drawing::new(
            prefix,
            rng,
            arb.as_ref()
                .map_or_else(|| Rc::from([]), |a| a.missing.clone()),
        );
        drawing.meter = Some(Meter {
            limits: self.limits,
            outside: 0,
            steps: 0,
        });
        DRAWING.set(Some(drawing));
        let names = def.params.iter().filter_map(|p| match p {
            Param::Value { name, .. } => Some(name),
            Param::Cap { .. } => None,
        });
        // The heap the case holds, less the drawing's copy of `prefix`, which the host's own
        // drawing did not make.
        let copy = std::mem::size_of_val(prefix);
        let held = || {
            yan_rt::heap::live()
                .saturating_sub(heap_base)
                .saturating_sub(copy)
        };
        let drawn = || -> R<()> {
            let fs = arb
                .iter()
                .flat_map(|a| a.params.iter().map(move |f| (a, f)));
            for (name, (a, f)) in names.zip(fs) {
                let outside = held();
                DRAWING.with_borrow_mut(|d| {
                    if let Some(m) = d.as_mut().and_then(|d| d.meter.as_mut()) {
                        m.outside = outside;
                    }
                });
                let v = a.draw(
                    f,
                    Limits {
                        heap: limits.heap.saturating_sub(outside),
                        ..limits
                    },
                )?;
                left = left.min(limits.heap.saturating_sub(held()));
                let shown = crate::bounded_display(&v, &mut left, |v| prelude::show(v, true))?;
                crate::value_storage::take(
                    &mut left,
                    shown.len().saturating_add(name.len()).saturating_add(3),
                    1,
                )?;
                let mut arg = String::with_capacity(name.len() + 3 + shown.len());
                arg.push_str(name);
                arg.push_str(" = ");
                arg.push_str(&shown);
                args.push(arg);
                vals.push(v);
            }
            Ok(())
        };
        let r = drawn();
        let mut d = DRAWING.take().expect("set above");
        drop(std::mem::take(&mut d.src.prefix));
        let meter = d.meter.take().expect("set above");
        *self.spent += meter.steps;
        self.limits.steps = meter.limits.steps;
        // What a discarded case drew is no argument of the test, and a value that a `where`
        // clause kept refusing (R1628) panics as it leaves its generator.
        if d.src.overrun {
            return Ok(None);
        }
        match r {
            Ok(()) => self.bounds = d.src.bounds,
            Err(e @ Stop::Panic(_)) => {
                (self.bounds, self.stopped) = (d.src.bounds, d.src.drawn);
                return Err(e);
            }
            Err(e) => return Err(e),
        }
        self.check_generation_heap()?;
        Ok(Some((vals, d.src.drawn)))
    }

    fn charge(&mut self) -> R<()> {
        self.limits.check_time()?;
        self.check_generation_heap()?;
        self.limits.steps = self
            .limits
            .steps
            .checked_sub(1)
            .ok_or(Stop::Limit("steps"))?;
        *self.spent += 1;
        Ok(())
    }

    fn check_generation_heap(&self) -> R<()> {
        if yan_rt::heap::live().saturating_sub(self.heap_base) > self.limits.heap {
            return Err(Stop::Limit("heap"));
        }
        Ok(())
    }
}

/// The largest `n` with `f(n)`, assuming `f(0)`: a few small steps, then doubling, then
/// bisection, so a long run of successes costs logarithmically many calls.
fn find_integer(mut f: impl FnMut(u64) -> bool) -> u64 {
    for n in 1..5 {
        if !f(n) {
            return n - 1;
        }
    }
    let (mut lo, mut hi) = (4u64, 8u64);
    while f(hi) {
        lo = hi;
        let Some(h) = hi.checked_mul(2) else {
            return lo;
        };
        hi = h;
    }
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if f(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The sequence `test` still fails on that is smallest in shortlex order among those reached by
/// deleting blocks, zeroing blocks and lowering single choices; a choice below [`SCAN_BELOW`]
/// ends at the least value that still fails with the others fixed. `test` returns the choices
/// the candidate actually drew when it fails the same way.
fn shrink(
    mut best: Vec<u64>,
    mut test: impl FnMut(&[u64]) -> Result<Option<Vec<u64>>, &'static str>,
) -> Result<Vec<u64>, &'static str> {
    let mut budget = MAX_SHRINKS;
    let mut try_ = |best: &mut Vec<u64>, c: &[u64]| -> Result<bool, &'static str> {
        if budget == 0 || !shortlex_lt(c, best) {
            return Ok(false);
        }
        budget -= 1;
        Ok(match test(c)? {
            Some(d) if shortlex_lt(&d, best) => {
                *best = d;
                true
            }
            _ => false,
        })
    };
    loop {
        let before = best.clone();
        for k in (1..=8).rev() {
            let mut i = 0;
            while i + k <= best.len() {
                let mut c = best.clone();
                c.drain(i..i + k);
                if !try_(&mut best, &c)? {
                    i += 1;
                }
            }
        }
        for k in (1..=8).rev() {
            let mut i = 0;
            while i + k <= best.len() {
                let mut c = best.clone();
                c[i..i + k].fill(0);
                try_(&mut best, &c)?;
                i += 1;
            }
        }
        let mut i = 0;
        while i < best.len() {
            // The least value at `i` that still fails, by binary search below the current one.
            let (mut lo, mut hi) = (0, best[i]);
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let mut c = best.clone();
                c[i] = mid;
                if try_(&mut best, &c)? {
                    hi = best.get(i).copied().unwrap_or(0).min(mid);
                } else {
                    lo = mid + 1;
                }
            }
            // Search assumes failing is monotone in the value; a discard (an `assume` on parity,
            // say) breaks that, so also subtract the most multiples of 2, then of 1, that still
            // fail, as Hypothesis's integer shrinker does.
            for k in [2, 1] {
                let Some(&base) = best.get(i) else { break };
                let mut stopped = None;
                find_integer(|n| {
                    if stopped.is_some() {
                        return false;
                    }
                    let Some(v) = n.checked_mul(k).and_then(|d| base.checked_sub(d)) else {
                        return false;
                    };
                    let mut c = best.clone();
                    c[i] = v;
                    match try_(&mut best, &c) {
                        Ok(accepted) => accepted,
                        Err(l) => {
                            stopped = Some(l);
                            false
                        }
                    }
                });
                if let Some(l) = stopped {
                    return Err(l);
                }
            }
            i += 1;
        }
        if best != before {
            continue;
        }
        // The passes above stop at a value whose smaller neighbours pass, but failing need not
        // be monotone in a choice: a character's table orders letters before punctuation, so
        // `ord(c) >= 100` fails at 'd' and again at '{' past passing ones (#4104). Once they
        // stop, try every smaller value of a small choice, least first.
        let mut i = 0;
        while i < best.len() {
            let below = if best[i] < SCAN_BELOW { best[i] } else { 0 };
            for v in 0..below {
                let mut c = best.clone();
                c[i] = v;
                if try_(&mut best, &c)? {
                    break;
                }
            }
            i += 1;
        }
        if best == before {
            return Ok(best);
        }
    }
}

fn shortlex_lt(a: &[u64], b: &[u64]) -> bool {
    (a.len(), a) < (b.len(), b)
}

/// The choice sequence: each draw comes from `prefix` while it lasts, clamped to its bound, then
/// from `rng`, then zero.
struct Source {
    prefix: Vec<u64>,
    rng: Option<ChaCha8>,
    drawn: Vec<u64>,
    /// The bound of each drawn choice.
    bounds: Vec<u64>,
    overrun: bool,
}

impl Source {
    /// A choice in `[0, n]`, uniform when fresh.
    fn draw(&mut self, n: u64) -> u64 {
        self.choose(n, |g| uniform(g, n))
    }

    /// A choice in `[0, n]` that, when fresh, is `n` one time in sixteen and otherwise has a
    /// bit width uniform up to that of `n`, so small and extreme magnitudes both come up.
    fn draw_biased(&mut self, n: u64) -> u64 {
        self.choose(n, |g| {
            if uniform(g, 15) == 0 {
                return n;
            }
            let w = uniform(g, u64::from(64 - n.leading_zeros())) as u32;
            let below_w = if w == 64 { u64::MAX } else { (1 << w) - 1 };
            uniform(g, below_w).min(n)
        })
    }

    /// A character's choice in `[0, n]`, `n` being the ASCII table's length plus
    /// `arbitrary::SCALARS`: when fresh, inside the table seven times in eight.
    fn draw_char(&mut self, n: u64) -> u64 {
        let ascii = n.saturating_sub(arbitrary::SCALARS).max(1);
        self.choose(n, |g| {
            if uniform(g, 7) < 7 {
                uniform(g, ascii - 1)
            } else {
                ascii.saturating_add(uniform(g, arbitrary::SCALARS)).min(n)
            }
        })
    }

    fn choose(&mut self, n: u64, fresh: impl FnOnce(&mut ChaCha8) -> u64) -> u64 {
        if self.drawn.len() >= MAX_DRAWS {
            self.overrun = true;
            return 0;
        }
        let v = match (self.prefix.get(self.drawn.len()), &mut self.rng) {
            (Some(&v), _) => v.min(n),
            (None, Some(g)) => fresh(g),
            (None, None) => 0,
        };
        self.drawn.push(v);
        self.bounds.push(n);
        v
    }
}

fn uniform(g: &mut ChaCha8, n: u64) -> u64 {
    if n == u64::MAX {
        g.next_u64()
    } else {
        below(n + 1, || g.next_u64())
    }
}

#[cfg(test)]
mod tests {
    use super::shrink;

    #[test]
    fn shrinking_deletes_and_lowers_choices_while_the_failure_holds() {
        // Fails when some choice is at least 5 and there are at least two choices.
        let fails = |c: &[u64]| (c.len() >= 2 && c.iter().any(|&x| x >= 5)).then(|| c.to_vec());
        assert_eq!(
            shrink(vec![9, 3, 70, 0, 8], |c| Ok(fails(c))).unwrap(),
            [0, 5]
        );
    }

    #[test]
    fn shrinking_steps_past_values_an_assume_discards() {
        // Odd values are discarded, so failing is not monotone in the value.
        let fails = |c: &[u64]| {
            c.first()
                .is_some_and(|&x| x % 2 == 0 && x >= 10)
                .then(|| c.to_vec())
        };
        assert_eq!(shrink(vec![1594], |c| Ok(fails(c))).unwrap(), [10]);
    }

    #[test]
    fn shrinking_reaches_the_least_failing_small_choice_when_failing_is_not_monotone() {
        // As `ord(c) >= 100` over a character's choice: 'd' to 'z' and '{' to '~' in the table,
        // then past its 98 entries every scalar value from 100, 'd' again (#4104).
        let fails = |c: &[u64]| {
            c.first()
                .is_some_and(|&x| matches!(x, 4..=26 | 91..=94 | 198..))
                .then(|| c.to_vec())
        };
        assert_eq!(shrink(vec![91], |c| Ok(fails(c))).unwrap(), [4]);
        assert_eq!(shrink(vec![20_000], |c| Ok(fails(c))).unwrap(), [4]);
    }
}

#[cfg(test)]
#[test]
fn property_cases_draw_from_one_step_allowance() {
    let m = crate::selftest::checked_module("fn check() -> Unit {\n ret ()\n}\n");
    let mut spent = 0;
    let mut runner = Runner::new(
        &m,
        &m,
        "check",
        Limits {
            steps: 1,
            ..Limits::default()
        },
        &mut spent,
        None,
    )
    .expect("module within the nesting limit");
    assert!(runner.case(&[], None).0 == Outcome::Pass);
    assert!(runner.case(&[], None).0 == Outcome::Limit("steps"));
    assert_eq!(spent, 1);
}

#[cfg(test)]
#[test]
fn property_arguments_fit_the_heap_before_invoking_the_body() {
    let m = crate::selftest::checked_module("fn check(let x: Unit) -> Unit {\n ret ()\n}\n");
    let mut spent = 0;
    let mut runner = Runner::new(
        &m,
        &m,
        "check",
        Limits {
            heap: 1,
            ..Limits::default()
        },
        &mut spent,
        None,
    )
    .unwrap();
    assert!(runner.case(&[], None).0 == Outcome::Limit("heap"));
}

#[cfg(test)]
#[path = "prop_arbitrary_tests.rs"]
mod arbitrary_tests;

/// The generators run under a call depth of their own, so a test's depth budget is the body's,
/// as it was when the host drew the arguments.
#[cfg(test)]
#[test]
fn drawing_arguments_takes_none_of_the_bodys_call_depth() {
    let outcome = |params: &str, depth| {
        let m = crate::selftest::checked_module(&format!(
            "record P {{ a: Unit }}\nfn test_x({params}) -> Unit {{\n ret ()\n}}\n"
        ));
        let mut spent = 0;
        let limits = Limits {
            depth,
            ..Limits::default()
        };
        let mut runner = Runner::new(&m, &m, "test_x", limits, &mut spent, None).unwrap();
        runner.case(&[], None).0
    };
    for depth in 0..3 {
        assert!(
            outcome("let p: P", depth) == outcome("", depth),
            "depth {depth}"
        );
    }
}
