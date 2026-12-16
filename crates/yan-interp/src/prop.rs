//! Property tests (18.4, R301): a test's value parameters are drawn from their types through a
//! choice sequence, and a failure is shrunk by shortening and lowering that sequence, so no type
//! needs its own shrinker (the Hypothesis model; MacIver and Donaldson, ECOOP 2020).

use std::cell::Cell;
use std::io::Write;

use indexmap::{IndexMap, IndexSet};
use yan_core::ast::{Field, ItemKind, Module, Param, TArg, TParam, Type};
use yan_rt::rand::{ChaCha8, below, split};
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::{Key, Limits, Mode, R, Stop, Value, compile, fault, int_range, panic_with, prelude};

thread_local! {
    /// Set while a property test case runs on this thread.
    static IN_CASE: Cell<bool> = const { Cell::new(false) };
    /// Set by an `assume(False)` of the running case.
    static DISCARDED: Cell<bool> = const { Cell::new(false) };
    /// The highest `target(score)` of the running case.
    static SCORE: Cell<Option<f64>> = const { Cell::new(None) };
}

/// Whether a property test case is running on this thread.
pub(crate) fn in_case() -> bool {
    IN_CASE.get()
}

/// `std.test.assume`, `std.test.note` and `std.test.target` (R301).
pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_TEST_TARGET,
        // Outside a property test there is nothing to steer.
        Bind::Plain(|a| match a {
            [Value::Float(_)] if !IN_CASE.get() => Ok(Value::Unit),
            [Value::Float(x)] if !x.is_finite() => {
                panic_with("contract", format!("target score {x} is not finite"))
            }
            [Value::Float(x)] => {
                SCORE.set(Some(SCORE.get().map_or(*x, |s| s.max(*x))));
                Ok(Value::Unit)
            }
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
            [Value::Bool(false)] => panic_with("assert", "assume(False) outside a property test"),
            _ => bad_args(STD_TEST_ASSUME),
        }),
    ),
    (
        STD_TEST_NOTE,
        // A test's output is shown only when it fails, and outside a test a note says nothing.
        Bind::Cap(|it, a| match a {
            [v] => {
                if it.test {
                    writeln!(it.out, "{}", prelude::show(v, false))
                        .or_else(|e| super::unsupported(format!("test output: {e}")))?;
                }
                Ok(Value::Unit)
            }
            _ => bad_args(STD_TEST_NOTE),
        }),
    ),
];

/// Draws past this many end a case as overrun; it counts as a discard.
const MAX_DRAWS: usize = 8 * 1024;
/// Nesting below which a sum still picks recursive variants and collections still grow.
const MAX_DEPTH: u32 = 4;
const MAX_LEN: usize = 32;
/// Test runs one shrink may spend.
const MAX_SHRINKS: u32 = 2000;

/// The outcome of a property test: `result` and `fired` are those of the reported case, the
/// first failure after shrinking or else the last passing case.
pub struct Prop {
    pub result: R<bool>,
    pub fired: Vec<(String, u64)>,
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

/// Run `f` on a thread of its own with a deep stack, as every property test case runs; `None`
/// when the interpreter crashed.
/// A thread collecting coverage gets what the test covered (R303).
pub(crate) fn on_test_thread<T: Send>(f: impl FnOnce() -> T + Send) -> Option<T> {
    let exact = crate::cov::collecting();
    let (r, c) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || crate::cov::exact(exact, f))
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

pub(crate) struct Runner<'m, 's> {
    m: &'m Module,
    f: &'m str,
    program: compile::Program,
    limits: Limits,
    heap_base: usize,
    exhausted: Option<&'static str>,
    spent: &'s mut u64,
    sim: Option<i128>,
    /// The `target` score of the last case run, if it called `target`.
    score: Option<f64>,
    /// The bound of each choice the last case drew, in draw order: choice `i` was in
    /// `[0, bounds[i]]`.
    pub(crate) bounds: Vec<u64>,
}

/// The passing case with the highest `target` score: (score, choices).
type Best = Option<(f64, Vec<u64>)>;

impl<'m, 's> Runner<'m, 's> {
    pub(crate) fn new(
        m: &'m Module,
        written: &Module,
        f: &'m str,
        limits: Limits,
        spent: &'s mut u64,
        sim: Option<i128>,
    ) -> Result<Self, yan_core::hash::NestingLimit> {
        Ok(Runner {
            m,
            f,
            program: compile::compile_for(
                m,
                written,
                None,
                yan_core::build_mode::BuildMode::CheckedAll,
            )?,
            limits,
            heap_base: yan_rt::heap::live(),
            exhausted: None,
            spent,
            sim,
            score: None,
            bounds: Vec::new(),
        })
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
            match self.case(r, None, &mut Vec::new()) {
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
            match self.case(&[], rng, &mut Vec::new()) {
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
        let least = shrink(drawn, |c| match self.case(c, None, &mut Vec::new()) {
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
                        match self.case(&c, None, &mut Vec::new()) {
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
        let (result, fired) = match self.generate(&choices, None, &mut args) {
            Ok(Some((vals, _))) => {
                fault::begin(self.sim);
                let r = self.call(vals, &mut buf);
                // The simplest case of a passing test may itself be discarded.
                let r = if DISCARDED.take() { Ok(true) } else { r };
                (r, fault::take_fired())
            }
            Ok(None) => (Ok(true), Vec::new()),
            Err(e) => (Err(e), Vec::new()),
        };
        let _ = out.write_all(&buf);
        let failed = !matches!(result, Ok(true));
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
        }
    }

    /// Draw the arguments from `prefix` then `rng`, and run the test once.
    pub(crate) fn case(
        &mut self,
        prefix: &[u64],
        rng: Option<ChaCha8>,
        args: &mut Vec<String>,
    ) -> (Outcome, Vec<u64>) {
        let (vals, drawn) = match self.generate(prefix, rng, args) {
            Ok(Some(v)) => v,
            Ok(None) => return (Outcome::Discard, Vec::new()),
            Err(Stop::Limit(l)) => {
                self.exhausted = Some(l);
                return (Outcome::Limit(l), Vec::new());
            }
            Err(Stop::Unsupported(what)) => return (Outcome::Unsupported(what), Vec::new()),
            Err(e) => return (Outcome::Unsupported(format!("{e:?}")), Vec::new()),
        };
        fault::begin(self.sim);
        let r = self.call(vals, &mut Vec::new());
        fault::take_fired();
        self.score = SCORE.take();
        let o = match r {
            _ if DISCARDED.take() => Outcome::Discard,
            Ok(true) => Outcome::Pass,
            Ok(false) => Outcome::Fail("returned a failure".into()),
            // An assert keeps its line, so shrinking cannot slip to another assert.
            Err(Stop::Panic(p)) if p.kind == "assert" => Outcome::Fail(format!(
                "assert {}",
                p.message.split(':').next().unwrap_or("")
            )),
            Err(Stop::Panic(p)) => Outcome::Fail(p.kind),
            Err(Stop::Limit(l)) => {
                self.exhausted = Some(l);
                Outcome::Limit(l)
            }
            Err(Stop::Unsupported(what)) => Outcome::Unsupported(what),
        };
        (o, drawn)
    }

    /// The value arguments of the test and the choices drawn for them; `None` when the case
    /// overran its draws.
    fn generate(
        &mut self,
        prefix: &[u64],
        rng: Option<ChaCha8>,
        args: &mut Vec<String>,
    ) -> R<Option<Drawn>> {
        self.charge()?;
        let def = self
            .m
            .items
            .iter()
            .rev()
            .find_map(|i| match &i.kind {
                ItemKind::Fn(d) if d.path.join(".") == self.f => Some(d),
                _ => None,
            })
            .ok_or_else(|| Stop::Unsupported(format!("no `fn {}` in the module", self.f)))?;
        let (limits, heap_base) = (self.limits, self.heap_base);
        let mut g = Gen {
            m: self.m,
            meter: &mut || self.charge(),
            src: Source {
                prefix,
                rng,
                drawn: Vec::new(),
                bounds: Vec::new(),
                overrun: false,
            },
        };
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
        for p in &def.params {
            if let Param::Value { name, ty, .. } = p {
                let v = g.value(ty, 0)?;
                left = left.min(limits.remaining_heap(heap_base));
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
        }
        let Source {
            bounds,
            drawn,
            overrun,
            ..
        } = g.src;
        self.bounds = bounds;
        self.check_generation_heap()?;
        Ok((!overrun).then_some((vals, drawn)))
    }

    fn charge(&mut self) -> R<()> {
        if let Some(l) = self.exhausted {
            return Err(Stop::Limit(l));
        }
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

    fn call(&mut self, vals: Vec<Value>, out: &mut Vec<u8>) -> R<bool> {
        let mut used = 0;
        let limits = Limits {
            heap: self.limits.remaining_heap(self.heap_base),
            ..self.limits
        };
        IN_CASE.set(true);
        DISCARDED.set(false);
        SCORE.set(None);
        let r = super::entry_in(
            self.m,
            self.program.clone(),
            self.f,
            out,
            Some(limits),
            Vec::new(),
            &mut used,
            Mode::Args(vals),
            &mut None,
        )
        .map(|r| r.is_ok());
        IN_CASE.set(false);
        *self.spent += used;
        self.limits.steps = self.limits.steps.saturating_sub(used);
        r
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
/// deleting blocks, zeroing blocks and lowering single choices. `test` returns the choices the
/// candidate actually drew when it fails the same way.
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
        if best == before {
            return Ok(best);
        }
    }
}

/// Whether `t` names the type at `path` anywhere inside it.
fn mentions(t: &Type, path: &[String]) -> bool {
    match t {
        Type::Named(n) => {
            n.path == path
                || n.args
                    .iter()
                    .any(|a| matches!(a, TArg::Type(t) if mentions(t, path)))
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| mentions(t, path)),
        Type::Refined { ty, .. } => mentions(ty, path),
        Type::Dyn(_) | Type::Fn(_) => false,
    }
}

fn shortlex_lt(a: &[u64], b: &[u64]) -> bool {
    (a.len(), a) < (b.len(), b)
}

/// The choice sequence: each draw comes from `prefix` while it lasts, clamped to its bound, then
/// from `rng`, then zero.
struct Source<'p> {
    prefix: &'p [u64],
    rng: Option<ChaCha8>,
    drawn: Vec<u64>,
    /// The bound of each drawn choice.
    bounds: Vec<u64>,
    overrun: bool,
}

impl Source<'_> {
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

/// The derived `Arbitrary` of every type (R301): smaller choices give simpler values, so the
/// shrinker reaches zero, `False`, empty and the first variant.
struct Gen<'m, 'p, 'b> {
    meter: &'b mut dyn FnMut() -> R<()>,
    m: &'m Module,
    src: Source<'p>,
}

/// Printable ASCII in the order a shrunk character should prefer.
const ASCII: &[u8] = b"a0bcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ123456789 \
    !\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~\n\t\0";

impl Gen<'_, '_, '_> {
    fn value(&mut self, t: &Type, depth: u32) -> R<Value> {
        (self.meter)()?;
        let no = || Stop::Unsupported(format!("no generator for `{}` yet", yan_core::type_text(t)));
        let Type::Named(n) = t else {
            return match t {
                Type::Tuple(ts) => Ok(Value::Tuple(
                    ts.iter()
                        .map(|t| self.value(t, depth + 1))
                        .collect::<Result<_, _>>()?,
                )),
                _ => Err(no()),
            };
        };
        let arg = |k: usize| match n.args.get(k) {
            Some(TArg::Type(t)) => Ok(t),
            _ => Err(no()),
        };
        let name = n.path.join(".");
        if let Some((lo, hi)) = int_range(&name) {
            return Ok(Value::Int(self.int(lo, hi)));
        }
        Ok(match name.as_str() {
            "Unit" => Value::Unit,
            "bool" => Value::Bool(self.src.draw(1) == 1),
            "f64" => Value::Float(self.float()),
            "f32" => Value::F32(yan_rt::nan::canon32(self.float() as f32)),
            "u128" => Value::U128(self.magnitude(u128::MAX)),
            "char" => Value::Char(self.char()),
            "Str" => Value::Str(
                self.elems(depth, |g, _| Ok(g.char()))?
                    .into_iter()
                    .collect::<String>()
                    .into(),
            ),
            "Bytes" => Value::Bytes(self.elems(depth, |g, _| Ok(g.int(0, 255) as u8))?.into()),
            "List" => {
                let t = arg(0)?;
                Value::List(self.elems(depth, |g, d| g.value(t, d))?)
            }
            "Set" => {
                let t = arg(0)?;
                let xs = self.elems(depth, |g, d| g.value(t, d))?;
                Value::Set(xs.into_iter().map(Key).collect::<IndexSet<_, _>>())
            }
            "Map" => {
                let (k, v) = (arg(0)?, arg(1)?);
                let kvs = self.elems(depth, |g, d| Ok((g.value(k, d)?, g.value(v, d)?)))?;
                Value::Dict(
                    kvs.into_iter()
                        .map(|(k, v)| (Key(k), v))
                        .collect::<IndexMap<_, _, _>>(),
                )
            }
            "Deque" => {
                let t = arg(0)?;
                Value::Deque(self.elems(depth, |g, d| g.value(t, d))?.into(), None)
            }
            "Heap" => {
                let t = arg(0)?;
                let xs = self.elems(depth, |g, d| g.value(t, d))?;
                Value::Heap(yan_rt::collections::heapify(xs, crate::order::cmp))
            }
            "SortedSet" => {
                let t = arg(0)?;
                Value::SortedSet(super::collections::sorted(
                    self.elems(depth, |g, d| g.value(t, d))?,
                ))
            }
            "SortedMap" => {
                let (k, v) = (arg(0)?, arg(1)?);
                let mut kvs = self.elems(depth, |g, d| Ok((g.value(k, d)?, g.value(v, d)?)))?;
                kvs.sort_by(|a, b| crate::order::cmp(&a.0, &b.0));
                kvs.dedup_by(|a, b| crate::order::cmp(&a.0, &b.0).is_eq());
                Value::SortedMap(kvs)
            }
            "Result" => {
                let (t, e) = (arg(0)?, arg(1)?);
                if self.src.draw(1) == 0 {
                    super::data("Ok", "value", self.value(t, depth + 1)?)
                } else {
                    super::data("Err", "error", self.value(e, depth + 1)?)
                }
            }
            "Option" => {
                let t = arg(0)?;
                if self.src.draw(3) == 0 {
                    Value::Data {
                        name: "None".into(),
                        fields: Vec::new(),
                    }
                } else {
                    super::data("Some", "value", self.value(t, depth + 1)?)
                }
            }
            _ => self.data(&n.path, &n.args, depth).ok_or_else(no)??,
        })
    }

    /// A record or sum of the module, or `None` when `path` names neither.
    fn data(&mut self, path: &[String], args: &[TArg], depth: u32) -> Option<R<Value>> {
        let item = self.m.items.iter().find_map(|i| match &i.kind {
            ItemKind::Record(r) if r.path == path => Some(&i.kind),
            ItemKind::Sum(s) if s.path == path => Some(&i.kind),
            _ => None,
        })?;
        let name = path.last().expect("paths are non-empty");
        let fields = |g: &mut Self, fs: &[Field], ps: &[TParam]| {
            fs.iter()
                .map(|f| {
                    let t = yan_core::subst::apply(&f.ty, ps, args);
                    Ok((f.name.as_str().into(), g.value(&t, depth + 1)?))
                })
                .collect::<R<Vec<_>>>()
        };
        Some(match item {
            ItemKind::Record(r) => fields(self, &r.fields, &r.tparams).map(|fields| Value::Data {
                name: name.as_str().into(),
                fields,
            }),
            ItemKind::Sum(s) => {
                // Deep down, only variants that do not nest the sum again, when it has any.
                let flat: Vec<usize> = (0..s.variants.len())
                    .filter(|&k| {
                        s.variants[k]
                            .fields
                            .iter()
                            .flatten()
                            .all(|f| !mentions(&f.ty, path))
                    })
                    .collect();
                let pick: Vec<usize> = if depth >= MAX_DEPTH && !flat.is_empty() {
                    flat
                } else {
                    (0..s.variants.len()).collect()
                };
                let v = &s.variants[pick[self.src.draw(pick.len() as u64 - 1) as usize]];
                fields(self, v.fields.as_deref().unwrap_or_default(), &s.tparams).map(|fields| {
                    Value::Data {
                        name: v.name.as_str().into(),
                        fields,
                    }
                })
            }
            _ => unreachable!("a record or sum"),
        })
    }

    /// Elements while a continue choice is nonzero: zeroing one ends the collection there.
    fn elems<T>(&mut self, depth: u32, mut one: impl FnMut(&mut Self, u32) -> R<T>) -> R<Vec<T>> {
        let more = if depth >= MAX_DEPTH { 1 } else { 7 };
        let mut out = Vec::new();
        while out.len() < MAX_LEN && !self.src.overrun && self.src.draw(more) != 0 {
            (self.meter)()?;
            out.push(one(self, depth + 1)?);
        }
        Ok(out)
    }

    /// An integer in `[lo, hi]`: a sign, then the magnitude from the point nearest zero, so
    /// every integer takes the same choices and lowering them moves it toward that point.
    fn int(&mut self, lo: i128, hi: i128) -> i128 {
        let origin = 0i128.clamp(lo, hi);
        let (up, down) = (origin.abs_diff(hi), origin.abs_diff(lo));
        let neg = self.src.draw(u64::from(up > 0 && down > 0)) == 1 || up == 0;
        let mag = self.magnitude(if neg { down } else { up });
        if neg {
            origin.saturating_sub_unsigned(mag)
        } else {
            origin.saturating_add_unsigned(mag)
        }
    }

    /// A distance from zero in `0..=room`, small ones first.
    fn magnitude(&mut self, room: u128) -> u128 {
        match u64::try_from(room) {
            Ok(r) => u128::from(self.src.draw_biased(r)),
            Err(_) => {
                let top = (room >> 64) as u64;
                let high = self.src.draw_biased(top);
                let low = self.src.draw_biased(u64::MAX);
                ((u128::from(high) << 64) | u128::from(low)).min(room)
            }
        }
    }

    /// A float: a kind, zero for a finite value, then its sign, whole part, fraction width and
    /// fraction, drawn for every kind so lowering the kind keeps the sequence's length.
    fn float(&mut self) -> f64 {
        let kind = self.src.draw(31);
        let neg = self.src.draw(1) == 1;
        let whole = self.src.draw_biased((1 << 20) - 1) as f64;
        let k = self.src.draw(52);
        let frac = self.src.draw_biased((1 << k) - 1) as f64 / (1u64 << k) as f64;
        let x = match kind {
            31 => yan_rt::nan::F64,
            30 => f64::INFINITY,
            29 => f64::MAX,
            28 => f64::MIN_POSITIVE,
            27 => 0.0,
            _ => whole + frac,
        };
        if neg { -x } else { x }
    }

    /// A character in one choice: printable ASCII first, in the order a shrunk one prefers,
    /// then every other scalar value; fresh draws are ASCII seven times in eight.
    fn char(&mut self) -> char {
        let n = ASCII.len() as u64;
        let c = self.src.choose(n + 0x10_FFFF, |g| {
            if uniform(g, 7) < 7 {
                uniform(g, n - 1)
            } else {
                n + uniform(g, 0x10_FFFF)
            }
        });
        match c.checked_sub(n) {
            None => ASCII[c as usize] as char,
            Some(u) => char::from_u32(u as u32).unwrap_or('\u{FFFD}'),
        }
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
    assert!(runner.case(&[], None, &mut vec![]).0 == Outcome::Pass);
    assert!(runner.case(&[], None, &mut vec![]).0 == Outcome::Limit("steps"));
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
    assert!(runner.case(&[], None, &mut vec![]).0 == Outcome::Limit("heap"));
}
