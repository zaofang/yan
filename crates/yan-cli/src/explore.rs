//! `yan test --explore[=N]` (18.4, R304): schedule exploration of the `@explore` tests on the
//! interpreter. A bare `@explore` estimates the number of executions first and runs `explore`
//! when the estimate fits the budget `N` (default 100,000 executions), otherwise `pct(3, N)`;
//! `@explore(explore(bound))` and `@explore(pct(depth, runs))` pin one. A failing schedule is
//! shrunk toward fewer preemptions and written to `.yan/found/` as a proposed regression test
//! (R300). One run is `yan_interp::test_explore` under a `yan_interp::explore::Policy`.

use std::path::{Path, PathBuf};

use yan_core::ast as y;
use yan_interp::explore::{Decision, Policy, Schedule};
use yan_interp::{Limits, Tested};
use yan_rt::pct::Pct;

use crate::test::{Verdict, verdict_of};

/// Executions a bare `@explore` test may take (18.4).
pub const DEFAULT_BUDGET: u64 = 100_000;
/// Scheduling decisions a run of `explore` branches on before it goes on fairly.
pub const DEFAULT_BOUND: u32 = 1_000;
/// The PCT depth when the estimate exceeds the budget (18.4).
const PCT_DEPTH: u32 = 3;
/// Random probes behind an estimate.
const PROBES: u32 = 32;
/// Reruns the shrinker may spend on one failing schedule.
const SHRINK_RUNS: u32 = 500;

/// What `--explore` asked for.
#[derive(Clone, Copy)]
pub struct Opts {
    /// `N` of `--explore=N`: the most executions one test may take.
    pub budget: u64,
    /// `--estimate`: report each test's estimate and run only its probes.
    pub estimate_only: bool,
    /// Whether each test runs as native code.
    pub native: bool,
}

impl Opts {
    /// The command that repeats an exploration of test `id`.
    fn repro(&self, t: &Target) -> String {
        let n = match self.budget {
            DEFAULT_BUDGET => String::new(),
            n => format!("={n}"),
        };
        let backend = match t.native {
            Some(_) => format!("--backend {} ", crate::test::NATIVE),
            None => String::new(),
        };
        format!("yan {backend}test --explore{n} --only {}", t.id)
    }
}

/// A sched handler of 18.4 that explores schedules.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Handler {
    /// Depth-first search of every schedule, branching on the first `bound` decisions of a run.
    Explore { bound: u32 },
    /// `runs` runs of PCT with `depth - 1` priority change points each.
    Pct { depth: u32, runs: u64 },
}

impl Handler {
    pub fn name(&self) -> String {
        match self {
            Handler::Explore { bound } => format!("explore({bound})"),
            Handler::Pct { depth, runs } => format!("pct({depth}, {runs})"),
        }
    }
}

/// Whether `it` is an `@explore` test, and the handler it pins: `Some(None)` for a bare
/// `@explore`, which leaves the choice to the estimate.
pub(crate) fn pinned(it: &y::Item) -> Option<Option<Handler>> {
    let a = it.attrs.iter().find(|a| a.name == "explore")?;
    let Some(args) = a.args.as_deref() else {
        return Some(None);
    };
    let [
        y::AttrArg {
            value: y::ConstVal::Call(path, xs),
            ..
        },
    ] = args
    else {
        return None;
    };
    let ns: Vec<u64> = xs
        .iter()
        .filter_map(|x| match &x.value {
            y::ConstVal::Lit(y::Literal::Int(n)) => n.parse().ok(),
            _ => None,
        })
        .collect();
    Some(Some(match (path.join(".").as_str(), ns.as_slice()) {
        ("explore", [b]) => Handler::Explore {
            bound: u32::try_from(*b).unwrap_or(u32::MAX),
        },
        ("pct", [d, r]) => Handler::Pct {
            depth: u32::try_from(*d).unwrap_or(u32::MAX),
            runs: *r,
        },
        _ => return None,
    }))
}

/// One test's exploration, for the report.
pub struct Explored {
    pub id: String,
    /// The handler that ran, or `estimate` when only the probes ran.
    pub handler: String,
    pub executions: u64,
    /// The estimated number of executions, when the test was estimated.
    pub estimate: Option<f64>,
    /// Executions that went past the bound, so their later decisions were not explored.
    pub cut: u64,
    /// Whether `explore` visited every schedule within its bound.
    pub complete: bool,
    /// The proposed test written to `.yan/found/`, if a failing schedule was found.
    pub found: Option<PathBuf>,
}

impl Explored {
    pub fn line(&self) -> String {
        let runs = |n: u64| format!("{n} execution{}", if n == 1 { "" } else { "s" });
        let estimate = self
            .estimate
            .map(|e| format!(", estimate {}", shown(e)))
            .unwrap_or_default();
        let mut out = match (self.handler.as_str(), &self.found) {
            ("estimate", Some(_)) => format!(
                "explore {}: a probe failed after {}, before a handler ran",
                self.id,
                runs(self.executions)
            ),
            ("estimate", None) => {
                format!("explore {}: {} probes{estimate}", self.id, self.executions)
            }
            (h, _) => format!(
                "explore {}: {h} ran {}{estimate}",
                self.id,
                runs(self.executions)
            ),
        };
        if self.handler.starts_with("explore(") && self.found.is_none() {
            out += if self.complete {
                ", every schedule"
            } else {
                ", stopped at the budget"
            };
        }
        if self.cut > 0 {
            out += &format!(", {} past the bound", self.cut);
        }
        out
    }

    pub fn json(&self) -> serde_json::Value {
        serde_json::json!({
            "kind": "explore",
            "id": self.id,
            "handler": self.handler,
            "executions": self.executions,
            "estimate": self.estimate.map(|e| e.round().min(1e18)),
            "past_bound": self.cut,
            "complete": self.complete,
            "found": self.found.as_ref().map(|p| p.display().to_string()),
        })
    }
}

/// An estimate as a whole number, or `>1e18` past what a report needs.
fn shown(e: f64) -> String {
    if e > 1e18 {
        ">1e18".into()
    } else {
        format!("{}", e.round() as u64)
    }
}

/// A selected `@explore` test.
pub(crate) struct Target<'a> {
    pub m: &'a y::Module,
    /// The checked module `m` was rewritten from, whose item hashes a failing check names (R796).
    pub written: &'a y::Module,
    pub fname: &'a str,
    pub id: &'a str,
    pub hash: &'a str,
    pub shown: &'a str,
    pub text: &'a str,
    /// The tests of the module as native code, where that is what runs.
    pub native: Option<&'a crate::nativetest::Tests>,
}

/// What an exploration ran to.
pub(crate) struct Outcome {
    pub verdict: Verdict,
    pub output: String,
    /// The shrunk failing schedule, as `schedule = ...`.
    pub schedule: Option<String>,
    pub repro: Option<String>,
    pub steps: u64,
    pub explored: Explored,
}

/// The seed of probe or PCT run `index` of a test: a function of its hash and the index, so a
/// found schedule repeats on every machine (as `--sim` seeds do, RFC 0070 D3).
fn seed(test_hash: &str, what: &str, index: u64) -> u64 {
    let mut h = blake3::Hasher::new();
    h.update(b"yan explore seed 1\0");
    h.update(what.as_bytes());
    h.update(b"\0");
    h.update(test_hash.as_bytes());
    h.update(&index.to_le_bytes());
    u64::from_le_bytes(h.finalize().as_bytes()[..8].try_into().expect("8 bytes"))
}

/// One run of the test under `policy`.
struct Ran {
    verdict: Verdict,
    output: String,
    schedule: Schedule,
}

struct Runner<'a> {
    t: &'a Target<'a>,
    steps: u64,
    runs: u64,
}

impl Runner<'_> {
    fn run(&mut self, policy: Policy) -> Result<Ran, String> {
        if let Some(native) = self.t.native {
            return self.run_native(native, policy);
        }
        let mut out = Vec::new();
        let (Tested { result, snaps, .. }, schedule) = yan_interp::test_explore(
            self.t.m,
            self.t.written,
            self.t.fname,
            Limits::default(),
            &mut out,
            &mut self.steps,
            policy,
        );
        self.runs += 1;
        if !snaps.is_empty() {
            return Err(format!(
                "{}: not supported yet: a snapshot in an `@explore` test under `--explore`: \
                 snapshots are compared once per test, not once per schedule (R302, R304)",
                self.t.id
            ));
        }
        let verdict = verdict_of(result, None, None, self.t.shown, self.t.text, self.t.id)?;
        Ok(Ran {
            verdict,
            output: String::from_utf8_lossy(&out).into_owned(),
            schedule,
        })
    }

    /// As [`Self::run`], in a process of its own.
    fn run_native(
        &mut self,
        native: &crate::nativetest::Tests,
        policy: Policy,
    ) -> Result<Ran, String> {
        let run = native.explore(self.t.fname, policy)?;
        self.runs += 1;
        let verdict = match run.died {
            Some(how) => Verdict::Fail(format!("its process {how}")),
            None => verdict_of(run.result, None, None, self.t.shown, self.t.text, self.t.id)?,
        };
        Ok(Ran {
            verdict,
            output: String::from_utf8_lossy(&run.output).into_owned(),
            schedule: run.schedule,
        })
    }
}

fn chosen(ds: &[Decision]) -> Vec<u32> {
    ds.iter().map(|d| d.chosen).collect()
}

/// The prefix of the next schedule in depth-first order after a run that took `ds`: the deepest
/// decision with an option not yet taken moves to its next option. With `within`, only
/// schedules of at most that many preemptions are next, as the decisions after the prefix take
/// the default and preempt nothing.
fn backtrack(ds: &[Decision], within: Option<usize>) -> Option<Vec<u32>> {
    let mut used: Vec<usize> = Vec::with_capacity(ds.len());
    let mut n = 0;
    for d in ds {
        used.push(n);
        n += usize::from(d.switched());
    }
    let open = |d: usize| {
        let at = ds[d].options.iter().position(|o| *o == ds[d].chosen)?;
        let cost = usize::from(ds[d].continuing);
        (at + 1 < ds[d].options.len() && within.is_none_or(|c| used[d] + cost <= c))
            .then_some(at + 1)
    };
    let (d, next) = (0..ds.len()).rev().find_map(|d| open(d).map(|k| (d, k)))?;
    let mut prefix = chosen(&ds[..d]);
    prefix.push(ds[d].options[next]);
    Some(prefix)
}

/// Shrink a failing schedule to one with the fewest preemptions that fails the same way, by
/// iterative context bounding (Musuvathi and Qadeer, PLDI 2007): every schedule with no
/// preemption, then with one, and so on below the failing schedule's count, within
/// `SHRINK_RUNS` reruns. Fewer preemptions is what makes a schedule easy to follow (Jalbert
/// and Sen, FSE 2010).
fn shrink(r: &mut Runner, failing: Ran, bound: u32) -> Result<Ran, String> {
    let mut tries = 0;
    for c in 0..preemptions(&failing.schedule) {
        let mut prefix = Some(Vec::new());
        while let Some(p) = prefix.take() {
            if tries >= SHRINK_RUNS {
                return Ok(failing);
            }
            let ran = r.run(Policy::Explore { prefix: p, bound })?;
            tries += 1;
            if ran.verdict == failing.verdict {
                return Ok(ran);
            }
            prefix = backtrack(&ran.schedule.decisions, Some(c));
        }
    }
    Ok(failing)
}

fn preemptions(s: &Schedule) -> usize {
    s.decisions.iter().filter(|d| d.switched()).count()
}

/// The schedule as the task index chosen at each decision, separated by spaces.
fn line(ds: &[Decision]) -> String {
    let words: Vec<String> = ds.iter().map(|d| d.chosen.to_string()).collect();
    words.join(" ")
}

/// Write a failing schedule of `t` to `.yan/found/` as a proposed regression test (R300): the
/// test, its hash, the handler that found it, the failure, the shrunk schedule and the command
/// that repeats it.
fn write_found(
    root: &Path,
    t: &Target,
    handler: &str,
    ran: &Ran,
    failure: &str,
    repro: &str,
) -> Result<PathBuf, String> {
    let schedule = line(&ran.schedule.decisions);
    let hex = t.hash.strip_prefix("blake3:").unwrap_or(t.hash);
    let input = blake3::hash(schedule.as_bytes()).to_hex();
    let file = root
        .join(".yan/found")
        .join(format!("{hex}-{}.toml", &input[..16]));
    let mut fields: Vec<(&str, toml::Value)> = vec![
        ("test", t.id.into()),
        ("hash", t.hash.into()),
        ("found_by", "explore".into()),
        ("handler", handler.into()),
        ("failure", failure.into()),
        ("schedule", schedule.into()),
        (
            "preemptions",
            toml::Value::Integer(preemptions(&ran.schedule) as i64),
        ),
    ];
    if !ran.output.is_empty() {
        fields.push(("output", ran.output.clone().into()));
    }
    fields.push(("repro", repro.into()));
    let mut text = "# A proposed regression test (R300): a failing schedule `yan test --explore` \
                    found and shrunk (R304). `schedule` is the task chosen at each scheduling \
                    decision, by its index in its `par concurrent` block.\n"
        .to_owned();
    for (k, v) in fields {
        text += &format!("{k} = {v}\n");
    }
    crate::artifact::write(root, &file, &text)?;
    Ok(file)
}

/// Knuth's estimate of the number of executions within `bound`: the mean, over random probes,
/// of the product of the options at each decision, or none when a probe failed. Also the most
/// decisions a probe took, the PCT step count, and the probe that failed.
fn estimate(r: &mut Runner, bound: u32) -> Result<(Option<f64>, u32, Option<Ran>), String> {
    let (mut sum, mut steps) = (0f64, 1u32);
    for k in 0..PROBES {
        let ran = r.run(Policy::Random {
            state: seed(r.t.hash, "probe", u64::from(k)),
            bound,
        })?;
        if ran.verdict != Verdict::Pass {
            return Ok((None, steps, Some(ran)));
        }
        let ds = &ran.schedule.decisions;
        steps = steps.max(u32::try_from(ds.len()).unwrap_or(u32::MAX));
        sum += ds.iter().map(|d| d.options.len() as f64).product::<f64>();
    }
    Ok((Some(sum / f64::from(PROBES)), steps, None))
}

/// Explore test `t` under `pinned`, or the handler the estimate chooses.
pub(crate) fn run(
    root: &Path,
    t: &Target,
    pinned: Option<Handler>,
    opts: &Opts,
) -> Result<Outcome, String> {
    if let Some(Handler::Pct { depth, .. }) = pinned {
        Pct::validate(i64::from(depth), 1)?;
    }
    let mut r = Runner {
        t,
        steps: 0,
        runs: 0,
    };
    let mut est = None;
    let mut pct_steps = None;
    let mut failing = None;
    let mut handler = pinned;
    if pinned.is_none() || opts.estimate_only {
        let bound = match pinned {
            Some(Handler::Explore { bound }) => bound,
            _ => DEFAULT_BOUND,
        };
        let (e, k, f) = estimate(&mut r, bound)?;
        est = e;
        pct_steps = Some(k);
        failing = f;
        if handler.is_none() {
            handler = Some(if e.is_some_and(|e| e <= opts.budget as f64) {
                Handler::Explore {
                    bound: DEFAULT_BOUND,
                }
            } else {
                Handler::Pct {
                    depth: PCT_DEPTH,
                    runs: opts.budget,
                }
            });
        }
    }
    let handler = handler.expect("chosen above");
    let mut explored = Explored {
        id: t.id.to_owned(),
        handler: if opts.estimate_only || failing.is_some() {
            "estimate".into()
        } else {
            handler.name()
        },
        executions: 0,
        estimate: est,
        cut: 0,
        complete: false,
        found: None,
    };
    let bound = match handler {
        Handler::Explore { bound } => bound,
        Handler::Pct { .. } => DEFAULT_BOUND,
    };
    if failing.is_none() && !opts.estimate_only {
        let mut cut = 0;
        let mut execs = 0;
        match handler {
            Handler::Explore { bound } => {
                let mut prefix = Some(Vec::new());
                while let Some(p) = prefix.take() {
                    if execs >= opts.budget {
                        break;
                    }
                    let ran = r.run(Policy::Explore { prefix: p, bound })?;
                    execs += 1;
                    cut += u64::from(ran.schedule.cut);
                    if ran.verdict != Verdict::Pass {
                        failing = Some(ran);
                        break;
                    }
                    prefix = backtrack(&ran.schedule.decisions, None);
                    explored.complete = prefix.is_none();
                }
            }
            Handler::Pct { depth, runs } => {
                let k = match pct_steps {
                    Some(k) => k,
                    // The step count of the default schedule, the run without preemptions
                    // (Burckhardt et al. take k from a run of the program).
                    None => {
                        let probe = r.run(Policy::Explore {
                            prefix: Vec::new(),
                            bound,
                        })?;
                        let k = u32::try_from(probe.schedule.decisions.len()).unwrap_or(u32::MAX);
                        if probe.verdict != Verdict::Pass {
                            failing = Some(probe);
                            explored.handler = "estimate".into();
                            execs = r.runs;
                        }
                        k.max(1)
                    }
                };
                for i in 0..runs {
                    if failing.is_some() {
                        break;
                    }
                    let pct = Pct::new(seed(t.hash, "pct", i), i64::from(depth), i64::from(k))?;
                    let ran = r.run(Policy::Pct { pct, bound })?;
                    execs += 1;
                    cut += u64::from(ran.schedule.cut);
                    if ran.verdict != Verdict::Pass {
                        failing = Some(ran);
                    }
                }
            }
        }
        explored.executions = execs;
        explored.cut = cut;
    } else if let Some(f) = &failing {
        explored.executions = r.runs;
        explored.cut = u64::from(f.schedule.cut);
    } else {
        explored.executions = r.runs;
    }
    let repro = opts.repro(t);
    let Some(failing) = failing else {
        return Ok(Outcome {
            verdict: Verdict::Pass,
            output: String::new(),
            schedule: None,
            repro: None,
            steps: r.steps,
            explored,
        });
    };
    let shrunk = shrink(&mut r, failing, bound)?;
    let failure = match &shrunk.verdict {
        Verdict::Fail(why) => why.clone(),
        Verdict::Budget => "ran out of its step budget".into(),
        v => v.name().into(),
    };
    explored.found = Some(
        write_found(root, t, &explored.handler, &shrunk, &failure, &repro)
            .map(|f| f.strip_prefix(root).map(Path::to_path_buf).unwrap_or(f))?,
    );
    Ok(Outcome {
        verdict: shrunk.verdict,
        output: shrunk.output,
        schedule: Some(format!(
            "schedule = {} ({} preemption{})",
            line(&shrunk.schedule.decisions),
            preemptions(&shrunk.schedule),
            if preemptions(&shrunk.schedule) == 1 {
                ""
            } else {
                "s"
            }
        )),
        repro: Some(repro),
        steps: r.steps,
        explored,
    })
}

/// Why a test cannot be explored, if it cannot.
pub(crate) fn refused(prop: bool) -> Option<&'static str> {
    prop.then_some(
        "not supported yet: `@explore` on a property test: a property test's cases are not \
         explored under schedules (R304)",
    )
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::{DEFAULT_BUDGET, Decision, Opts, backtrack};
    use crate::test::{Report, Verdict, run_explore, run_sim};

    fn package(name: &str, src: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("yan-explore-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), src).unwrap();
        dir
    }

    fn explore(dir: &std::path::Path, budget: u64) -> Report {
        let opts = Opts {
            budget,
            estimate_only: false,
            native: false,
        };
        run_explore(dir, None, false, None, None, &opts).unwrap()
    }

    const INCR: &str = "def incr(c: Atomic[int]) -> None uses nondet:\n    \
                        v = c.load(LoadOrdering.SeqCst())\n    \
                        c.store(v + 1, StoreOrdering.SeqCst())\n\n";

    fn racy(attr: &str) -> String {
        format!(
            "{INCR}{attr}\ndef test_race() uses nondet:\n    \
             c = Atomic[int](0)\n    \
             par concurrent:\n        \
             incr(c)\n        \
             incr(c)\n    \
             assert c.load(LoadOrdering.SeqCst()) == 2\n"
        )
    }

    #[test]
    fn a_lost_update_is_found_shrunk_and_written_to_found() {
        let dir = package("race", &racy("@explore"));
        // Without `--explore` the test runs once, in source order, and passes.
        let plain = run_sim(&dir, None, false, None, None, None, None).unwrap();
        assert!(plain.tests[0].verdict == Verdict::Pass);
        let r = explore(&dir, DEFAULT_BUDGET);
        let t = &r.tests[0];
        assert!(matches!(&t.verdict, Verdict::Fail(why) if why.contains("left is 1")));
        // One preemption suffices: after the first task loads, the second runs to its end.
        assert_eq!(
            t.counterexample.as_deref(),
            Some("schedule = 0 0 1 1 1 (1 preemption)")
        );
        assert_eq!(
            t.repro.as_deref(),
            Some("yan test --explore --only m.test_race")
        );
        let found = r.explore[0].found.as_ref().expect("a found file");
        assert!(found.starts_with(".yan/found"));
        let text = std::fs::read_to_string(dir.join(found)).unwrap();
        for want in [
            "found_by = \"explore\"",
            "schedule = \"0 0 1 1 1\"",
            "preemptions = 1",
        ] {
            assert!(text.contains(want), "{want} in {text}");
        }
    }

    #[test]
    fn pinned_handlers_run_and_report_which_ran() {
        let dir = package("pinned", &racy("@explore(pct(2, 100))"));
        let r = explore(&dir, 5);
        assert!(r.tests[0].verdict != Verdict::Pass);
        assert_eq!(r.explore[0].handler, "pct(2, 100)");
        assert!(r.explore[0].estimate.is_none());
        // Past its one branching decision a run goes on round robin, which itself interleaves
        // the two loads, and the report counts the runs that went past the bound.
        let dir = package("bounded", &racy("@explore(explore(1))"));
        let r = explore(&dir, DEFAULT_BUDGET);
        assert!(r.tests[0].verdict != Verdict::Pass);
        assert!(r.explore[0].cut > 0);
        assert!(r.explore[0].line().contains("explore(1) ran"));
    }

    #[test]
    fn an_atomic_increment_passes_every_schedule() {
        let src = "def bump(c: Atomic[int]) -> None uses nondet:\n    \
                   _ = c.fetch_add(1, Ordering.SeqCst())\n\n\
                   @explore\n\
                   def test_bump() uses nondet:\n    \
                   c = Atomic[int](0)\n    \
                   par concurrent:\n        \
                   bump(c)\n        \
                   bump(c)\n    \
                   assert c.load(LoadOrdering.SeqCst()) == 2\n\n\
                   def test_plain():\n    \
                   assert 1 == 1\n";
        let dir = package("bump", src);
        let r = explore(&dir, DEFAULT_BUDGET);
        assert!(r.tests.iter().all(|t| t.verdict == Verdict::Pass));
        assert_eq!(r.explore.len(), 1, "only the @explore test is explored");
        let e = &r.explore[0];
        assert_eq!(e.handler, "explore(1000)");
        assert!(e.complete && e.executions > 1 && e.found.is_none());
        // The estimate over the budget picks PCT with the budget as its runs.
        let r = explore(&dir, 1);
        assert_eq!(r.explore[0].handler, "pct(3, 1)");
    }

    #[test]
    fn a_lock_order_inversion_deadlocks_under_some_schedule() {
        let src = "def both(a: Mutex[int], b: Mutex[int]) -> None uses nondet:\n    \
                   ga = a.lock()\n    \
                   gb = b.lock()\n    \
                   gb.set(ga.get() + 1)\n\n\
                   @explore(explore(100))\n\
                   def test_order() uses nondet:\n    \
                   a = Mutex[int](0)\n    \
                   b = Mutex[int](0)\n    \
                   par concurrent:\n        \
                   both(a, b)\n        \
                   both(b, a)\n";
        let dir = package("locks", src);
        assert!(
            run_sim(&dir, None, false, None, None, None, None)
                .unwrap()
                .tests[0]
                .verdict
                == Verdict::Pass
        );
        let r = explore(&dir, DEFAULT_BUDGET);
        assert!(matches!(&r.tests[0].verdict, Verdict::Fail(k) if k.contains("deadlock")));
    }

    fn d(chosen: u32, options: &[u32]) -> Decision {
        Decision {
            chosen,
            options: options.to_vec(),
            continuing: true,
        }
    }

    #[test]
    fn backtracking_moves_the_deepest_open_decision() {
        let ds = [d(0, &[0, 1]), d(1, &[1, 0]), d(0, &[0])];
        assert_eq!(backtrack(&ds, None), Some(vec![0, 0]));
        let ds = [d(1, &[0, 1]), d(0, &[1, 0])];
        assert_eq!(backtrack(&ds, None), None);
    }

    #[test]
    fn a_preemption_bound_skips_schedules_with_more() {
        // The second decision already follows one preemption, so within one it stays.
        let ds = [d(1, &[0, 1]), d(0, &[0, 1])];
        assert_eq!(backtrack(&ds, Some(1)), None);
        assert_eq!(backtrack(&ds, Some(2)), Some(vec![1, 1]));
        let ds = [d(0, &[0, 1]), d(0, &[0, 1])];
        assert_eq!(backtrack(&ds, Some(0)), None);
        assert_eq!(backtrack(&ds, Some(1)), Some(vec![0, 1]));
    }
}
