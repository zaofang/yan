//! Coverage-guided fuzzing of property tests on the interpreter (18.4, R303): mutate the choice
//! sequences the R301 generators read, keep every input that reaches a new edge or hit-count
//! bucket of the VM's coverage map (`cov`), and shrink the first failing one with the R301
//! shrinker. Inputs are drawn, run and shrunk by `prop::Runner`, so a fuzzed case is exactly a
//! property test case, on whichever [`Engine`] runs it: the interpreter, or the checked machine
//! of `--ub`, each recording into the one [`cov::Trace`] the loop reads.
//!
//! The mutations are AFL's havoc stage over choices instead of bytes (Zalewski; Fioraldi et al.,
//! "AFL++", WOOT 2020), each value kept inside the bound its draw had, plus input-to-state
//! replacement from compare operands (Aschermann et al., "Redqueen", NDSS 2019), so a branch on
//! `x == 1234` is solved by writing 1234 where the choice that made `x` stood. Everything is drawn
//! from one seeded generator: a fixed seed gives the same corpus and the same result.

use std::collections::VecDeque;
use std::io::Write;
use std::time::Instant;

use indexmap::IndexSet;
use yan_core::ast::Module;
use yan_rt::rand::{ChaCha8, below, split};

use crate::Limits;
use crate::cov;
use crate::prop::{Engine, Outcome, Prop, Runner, on_test_thread};

/// Random cases run after the seeds and before mutation, the first with every choice zero.
const RANDOM_SEEDS: u64 = 16;
/// Compare operands kept for the dictionary mutation.
const MAX_DICT: usize = 256;
/// Compare operand pairs kept per corpus entry for input-to-state replacement.
const MAX_PAIRS: usize = 64;
/// Input-to-state candidates tried per new corpus entry.
const MAX_SOLVE: usize = 64;
/// The stream of the mutation generator, apart from the random seed cases' streams.
const HAVOC: u64 = u64::MAX;

/// One compare's operands as choice-sized magnitudes, and whether their signs differ.
///
/// An integer draws a sign choice (bound 1) and then its magnitude (`yan_core::arbitrary`), so
/// writing one operand's magnitude where the other's stands reaches it only with the sign
/// choice before it turned over too.
type Pair = (u64, u64, bool);

/// One corpus entry: the choices a case drew, the bound of each, and its compare operands.
struct Entry {
    choices: Vec<u64>,
    bounds: Vec<u64>,
    pairs: Vec<Pair>,
}

/// The state of one property test's fuzzing, kept across slices so `--fuzz all` can round-robin.
pub struct Fuzz {
    seed: u64,
    rng: ChaCha8,
    /// Saved inputs still to run before random cases and mutation.
    seeds: Vec<Vec<u64>>,
    next_seed: usize,
    randoms: u64,
    /// Input-to-state candidates of new corpus entries, tried before havoc.
    solve: VecDeque<Vec<u64>>,
    corpus: Vec<Entry>,
    /// The hit-count buckets reached so far, by edge slot.
    virgin: Box<[u8; cov::MAP]>,
    dict: IndexSet<u64>,
    execs: u64,
    edges: u32,
    /// Corpus inputs added since the last `take_added`.
    added: Vec<Vec<u64>>,
}

impl Fuzz {
    /// Fuzzing from `seed`, first running the saved inputs `seeds` in order.
    pub fn new(seed: u64, seeds: Vec<Vec<u64>>) -> Fuzz {
        Fuzz {
            seed,
            rng: ChaCha8::new(split(seed, 0, HAVOC)),
            solve: VecDeque::new(),
            seeds,
            next_seed: 0,
            randoms: 0,
            corpus: Vec::new(),
            virgin: Box::new([0; cov::MAP]),
            dict: IndexSet::new(),
            execs: 0,
            edges: 0,
            added: Vec::new(),
        }
    }

    /// Cases run so far.
    pub fn execs(&self) -> u64 {
        self.execs
    }

    /// Inputs in the corpus.
    pub fn corpus(&self) -> usize {
        self.corpus.len()
    }

    /// Edges reached so far.
    pub fn edges(&self) -> u32 {
        self.edges
    }

    /// The inputs that joined the corpus since the last call, oldest first.
    pub fn take_added(&mut self) -> Vec<Vec<u64>> {
        std::mem::take(&mut self.added)
    }

    /// Add a case that reached new coverage, and queue its input-to-state candidates: for each
    /// compare operand that stands as a choice, the input with the other operand (and one either
    /// side of it, for an ordering compare) written there, where the choice's bound allows, and
    /// the sign before it turned over when the operands' signs differ.
    fn add(&mut self, choices: Vec<u64>, bounds: Vec<u64>, pairs: Vec<Pair>) {
        let mut queued = 0;
        'pairs: for &(a, b, flip) in &pairs {
            for (from, to) in [(a, b), (b, a)] {
                for j in (0..choices.len()).filter(|&j| choices[j] == from) {
                    for v in [Some(to), to.checked_add(1), to.checked_sub(1)] {
                        let Some(v) = v.filter(|&v| {
                            (v != from || flip) && bounds.get(j).is_some_and(|&b| v <= b)
                        }) else {
                            continue;
                        };
                        if queued == MAX_SOLVE {
                            break 'pairs;
                        }
                        let mut c = choices.clone();
                        c[j] = v;
                        if flip {
                            flip_sign(&mut c, &bounds, j);
                        }
                        self.solve.push_back(c);
                        queued += 1;
                    }
                }
            }
        }
        self.added.push(choices.clone());
        self.corpus.push(Entry {
            choices,
            bounds,
            pairs,
        });
    }

    /// The next input: a saved one, a random case, an input-to-state candidate, then a mutant of
    /// the corpus; with the generator for draws past its end.
    fn next(&mut self) -> (Vec<u64>, Option<ChaCha8>) {
        if let Some(s) = self.seeds.get(self.next_seed) {
            self.next_seed += 1;
            return (s.clone(), None);
        }
        if self.randoms < RANDOM_SEEDS || self.corpus.is_empty() {
            let n = self.randoms;
            self.randoms += 1;
            return (
                Vec::new(),
                (n > 0).then(|| ChaCha8::new(split(self.seed, 0, n))),
            );
        }
        let c = match self.solve.pop_front() {
            Some(c) => c,
            None => self.mutate(),
        };
        (c, Some(ChaCha8::new(self.rng.next_u64())))
    }

    fn below(&mut self, n: u64) -> u64 {
        below(n, || self.rng.next_u64())
    }

    /// A value in `[0, bound]`, of uniformly random bit width, so small values come up often.
    fn value(&mut self, bound: u64) -> u64 {
        let w = self.below(u64::from(65 - bound.leading_zeros())) as u32;
        let top = if w >= 64 { u64::MAX } else { (1 << w) - 1 };
        match top.checked_add(1) {
            Some(n) => self.below(n).min(bound),
            None => self.rng.next_u64().min(bound),
        }
    }

    /// A havoc stack of one to eight mutations of a corpus entry.
    fn mutate(&mut self) -> Vec<u64> {
        let k = self.below(self.corpus.len() as u64) as usize;
        let mut c = self.corpus[k].choices.clone();
        let bounds = self.corpus[k].bounds.clone();
        let pairs = self.corpus[k].pairs.clone();
        let bound = |c: &[u64], i: usize| bounds.get(i).copied().unwrap_or(u64::MAX).max(c[i]);
        for _ in 0..1u32 << self.below(4) {
            let op = if c.is_empty() { 4 } else { self.below(8) };
            let i = self.below(c.len().max(1) as u64) as usize;
            match op {
                // A small step up or down.
                0 => {
                    let d = 1 + self.below(16);
                    c[i] = if self.below(2) == 0 {
                        c[i].saturating_add(d).min(bound(&c, i))
                    } else {
                        c[i].saturating_sub(d)
                    };
                }
                1 => c[i] = self.value(bound(&c, i)),
                2 => c[i] = [0, 1, bound(&c, i)][self.below(3) as usize],
                // Input to state: where a compare's operand stands, write the other operand.
                3 => {
                    if let Some(&(a, b, flip)) =
                        pairs.get(self.below(pairs.len().max(1) as u64) as usize)
                    {
                        let (from, to) = if self.below(2) == 0 { (a, b) } else { (b, a) };
                        let to = match self.below(4) {
                            0 => to.saturating_add(1),
                            1 => to.saturating_sub(1),
                            _ => to,
                        };
                        let at: Vec<usize> = (0..c.len())
                            .filter(|&j| c[j] == from && to <= bound(&c, j))
                            .collect();
                        let j = match at.len() {
                            0 => i,
                            n => at[self.below(n as u64) as usize],
                        };
                        c[j] = to;
                        if flip {
                            flip_sign(&mut c, &bounds, j);
                        }
                    } else if !self.dict.is_empty() {
                        let d = self.below(self.dict.len() as u64) as usize;
                        c[i] = self.dict[d];
                    }
                }
                4 => {
                    let at = self.below(c.len() as u64 + 1) as usize;
                    let v = if !self.dict.is_empty() && self.below(2) == 0 {
                        let d = self.below(self.dict.len() as u64) as usize;
                        self.dict[d]
                    } else {
                        self.value(u64::MAX)
                    };
                    c.insert(at, v);
                }
                5 => {
                    let n = 1 + self.below((c.len() - i).min(8) as u64) as usize;
                    c.drain(i..i + n);
                }
                6 => {
                    let n = 1 + self.below((c.len() - i).min(8) as u64) as usize;
                    let span: Vec<u64> = c[i..i + n].to_vec();
                    let at = self.below(c.len() as u64 + 1) as usize;
                    c.splice(at..at, span);
                }
                // Splice: this entry's head, another's tail.
                _ => {
                    let o = self.below(self.corpus.len() as u64) as usize;
                    let other = &self.corpus[o].choices;
                    let j = (i).min(other.len());
                    c.truncate(i);
                    c.extend_from_slice(&other[j..]);
                }
            }
        }
        c
    }

    /// Fold a case's trace into the coverage reached so far: whether it reached a new edge or
    /// bucket, and its compare operands as choice-sized pairs.
    fn merge(&mut self, t: &cov::Trace) -> (bool, Vec<Pair>) {
        let mut new = false;
        for (vs, hs) in self.virgin.chunks_exact_mut(8).zip(t.hits.chunks_exact(8)) {
            if hs == [0; 8] {
                continue;
            }
            for (v, &h) in vs.iter_mut().zip(hs) {
                let b = cov::bucket(h);
                if *v & b == 0 && b != 0 {
                    self.edges += u32::from(*v == 0);
                    *v |= b;
                    new = true;
                }
            }
        }
        let mag = |x: i128| u64::try_from(x.unsigned_abs()).ok();
        let mut pairs = Vec::new();
        for &(x, y) in &t.cmps {
            let (Some(a), Some(b)) = (mag(x), mag(y)) else {
                continue;
            };
            for v in [a, b] {
                if self.dict.len() < MAX_DICT {
                    self.dict.insert(v);
                }
            }
            let p = (a, b, (x < 0) != (y < 0));
            if (a != b || p.2) && pairs.len() < MAX_PAIRS && !pairs.contains(&p) {
                pairs.push(p);
            }
        }
        (new, pairs)
    }
}

/// Turn over the sign choice of the integer whose magnitude is choice `j`: the choice before it,
/// when that one has bound 1 (the derived generator of an integer draws a sign, then a magnitude,
/// `yan_core::arbitrary`).
fn flip_sign(c: &mut [u64], bounds: &[u64], j: usize) {
    if let Some(s) = j.checked_sub(1)
        && bounds.get(s) == Some(&1)
        && let Some(v) = c.get_mut(s)
    {
        *v ^= 1;
    }
}

/// Fuzz property test `f` of `m` on the interpreter for up to `execs` more cases, stopping early
/// at `until` once it has run one. Returns the shrunk failure, reported as `test_prop` reports
/// one, when a case fails or cannot run.
#[allow(clippy::too_many_arguments)]
pub fn fuzz_prop(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    spent: &mut u64,
    sim: Option<i128>,
    fuzz: &mut Fuzz,
    execs: u64,
    until: Option<Instant>,
) -> Option<Prop> {
    on_test_thread(|| match Runner::new(m, written, f, limits, spent, sim) {
        Ok(mut runner) => fuzz_cases(&mut runner, out, fuzz, execs, until),
        Err(e) => Some(Prop::unsupported(e.to_string(), 0)),
    })
    .unwrap_or_else(|| Some(Prop::crashed()))
}

/// [`fuzz_prop`] over `engine`, on the calling thread: the checked machine's fuzzing under
/// `yan test --fuzz NAME --ub`, steered by the coverage the engine records (R303, #4093).
pub fn fuzz_on<E: Engine>(
    engine: E,
    out: &mut (dyn Write + Send),
    fuzz: &mut Fuzz,
    execs: u64,
    until: Option<Instant>,
) -> Option<Prop> {
    fuzz_cases(&mut Runner::with(engine), out, fuzz, execs, until)
}

/// The fuzzing loop of every engine: each case runs with a trace the engine fills, which is
/// folded into the coverage reached so far.
fn fuzz_cases<E: Engine>(
    runner: &mut Runner<E>,
    out: &mut (dyn Write + Send),
    fuzz: &mut Fuzz,
    execs: u64,
    until: Option<Instant>,
) -> Option<Prop> {
    let mut trace = cov::Trace::default();
    let end = fuzz.execs.saturating_add(execs);
    // A test runs at least one case, so a pass under `--for` never rests on none.
    while fuzz.execs < end && (fuzz.execs == 0 || until.is_none_or(|t| Instant::now() < t)) {
        let (prefix, tail) = fuzz.next();
        let (o, drawn) = runner.covered(&prefix, tail, &mut trace);
        let (new, pairs) = fuzz.merge(&trace);
        fuzz.execs += 1;
        let ran = u32::try_from(fuzz.execs).unwrap_or(u32::MAX);
        match o {
            Outcome::Limit(l) => return Some(Prop::limited(l, ran)),
            Outcome::Fail(kind) => return Some(runner.minimize(out, &kind, drawn, ran)),
            Outcome::Unsupported(what) => return Some(Prop::unsupported(what, ran)),
            Outcome::Pass | Outcome::Discard if new => {
                fuzz.add(drawn, runner.take_bounds(), pairs);
            }
            Outcome::Pass | Outcome::Discard => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{Fuzz, fuzz_prop};
    use crate::{Limits, cov, test_prop};

    /// Fails only when three drawn integers each hit one value out of 2^64.
    const RARE: &str = "module t\n\
        fn test_rare(let a: i64, let b: i64, let c: i64) -> Unit {\n\
            let t1: bool = eq_i64(let a, let 1234)\n\
            if t1 {\n\
                let t2: bool = eq_i64(let b, let 5678)\n\
                if t2 {\n\
                    let t3: bool = ne_i64(let c, let 4321)\n\
                    assert t3\n\
                }\n\
            }\n\
            ret ()\n\
        }\n";

    fn module(src: &str) -> yan_core::ast::Module {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        m.unwrap()
    }

    fn fuzz(m: &yan_core::ast::Module, seed: u64, execs: u64) -> (Option<crate::Prop>, Fuzz) {
        let mut f = Fuzz::new(seed, Vec::new());
        let found = fuzz_prop(
            m,
            m,
            "test_rare",
            Limits::default(),
            &mut Vec::new(),
            &mut 0,
            None,
            &mut f,
            execs,
            None,
        );
        (found, f)
    }

    #[test]
    fn fuzzing_finds_a_rare_branch_that_random_cases_miss() {
        let m = module(RARE);
        for seed in 0..4 {
            let p = test_prop(
                &m,
                &m,
                "test_rare",
                Limits::default(),
                &mut Vec::new(),
                &mut 0,
                None,
                seed,
                100,
                &[],
            );
            assert!(
                matches!(p.result, Ok(true)),
                "seed {seed}: 100 random cases pass"
            );
            let (found, f) = fuzz(&m, seed, 10_000);
            let found =
                found.unwrap_or_else(|| panic!("seed {seed}: no failure in {} cases", f.execs()));
            assert!(found.result.is_err(), "seed {seed}");
            assert_eq!(
                found.args,
                ["a = 1234", "b = 5678", "c = 4321"],
                "seed {seed}"
            );
            // Both compares, each taken both ways; input-to-state solves each equality in a
            // few cases once the random seed cases have run.
            assert_eq!(f.edges(), 4, "seed {seed}");
            assert!(f.execs() < 100, "seed {seed}: {} cases", f.execs());
        }
    }

    /// Fails only when `a` and `b` fall in narrow ranges and `c` hits one value, as
    /// `conformance/cli/test-fuzz-rare` has it: each ordering compare starts from the sign and
    /// magnitude the random cases drew, often a negative one.
    const RANGED: &str = "module t\n\
\n\
fn test_rare(let a: i64, let b: i64, let c: i64) -> Unit {\n\
let _t1: bool = ge_i64(let a, let 1000)\n\
jp _k2(sink _v3: bool) {\n\
if _v3 {\n\
let _t5: bool = ge_i64(let b, let 5000)\n\
jp _k6(sink _v7: bool) {\n\
if _v7 {\n\
let _t9: bool = ne_i64(let c, let 4321)\n\
assert _t9\n\
}\n\
}\n\
if _t5 {\n\
let _t8: bool = lt_i64(let b, let 5005)\n\
jump _k6(_t8)\n\
} else {\n\
jump _k6(false)\n\
}\n\
}\n\
ret ()\n\
}\n\
if _t1 {\n\
let _t4: bool = lt_i64(let a, let 1010)\n\
jump _k2(_t4)\n\
} else {\n\
jump _k2(false)\n\
}\n\
}\n";

    #[test]
    fn input_to_state_fixes_the_sign_of_a_negative_operand() {
        let m = module(RANGED);
        let missed: Vec<u64> = (0..256)
            .filter(|&seed| fuzz(&m, seed, 10_000).0.is_none())
            .collect();
        assert!(
            missed.is_empty(),
            "no failure in 10,000 cases for seeds {missed:?}"
        );
    }

    #[test]
    fn a_fixed_seed_gives_the_same_corpus_and_result() {
        let m = module(RARE);
        let (a, mut fa) = fuzz(&m, 7, 10_000);
        let (b, mut fb) = fuzz(&m, 7, 10_000);
        assert_eq!(fa.execs(), fb.execs());
        assert_eq!(fa.take_added(), fb.take_added());
        assert_eq!(a.map(|p| p.choices), b.map(|p| p.choices));
        // Round-robin slices resume where they stopped: two slices are one run.
        let (_, mut whole) = fuzz(&m, 3, 300);
        let mut split = Fuzz::new(3, Vec::new());
        for _ in 0..2 {
            fuzz_prop(
                &m,
                &m,
                "test_rare",
                Limits::default(),
                &mut Vec::new(),
                &mut 0,
                None,
                &mut split,
                150,
                None,
            );
        }
        assert_eq!(whole.take_added(), split.take_added());
    }

    #[test]
    fn the_coverage_hook_is_off_unless_a_sink_is_set() {
        let src = "module t\nfn main(cap io: Io) -> Unit {\n var i: i64 = 0\n loop 'l {\n \
                   i = add_checked_i64(let i, let 1)\n let big: bool = gt_i64(let i, let 3)\n \
                   if big {\n break 'l\n }\n }\n ret ()\n}\n";
        let m = module(src);
        let hits = |t: &cov::Trace| t.hits.iter().filter(|&&h| h != 0).count();
        crate::run(&m, &mut Vec::new()).unwrap();
        assert_eq!(cov::end(hits), 0, "nothing is recorded without a sink");
        cov::begin();
        crate::run(&m, &mut Vec::new()).unwrap();
        // The loop's exit branch, taken and not; and the classes `add_checked` saw (#2597): `i`
        // zero and positive, the positive 1, and a positive sum.
        assert_eq!(cov::end(hits), 6);
    }
}
