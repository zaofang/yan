//! `yan test --bench` (R307, R309, R449): run the `bench_` functions of a package on the
//! interpreter. Each bench gates on its abstract-step count, which is deterministic, against its
//! baseline in `.yan/bench/`; wall time and its confidence interval are reported beside it and
//! never gate.

use std::path::{Path, PathBuf};
use std::time::Duration;

use yan_core::ast::Module;
use yan_interp::Limits;

use crate::test::{Record, Verdict, verdict_of};

/// What `--bench` changes besides running the benches.
#[derive(Clone, Copy, Default)]
pub struct Opts {
    /// `--update`: record this run's counts as the baselines.
    pub update: bool,
}

/// The counter a baseline holds: the interpreter's abstract steps, each executed call and loop
/// iteration (10.4). A baseline of another counter is not compared and is replaced.
pub const COUNTER: &str = "interp steps 1";

/// The timed runs aim at this much wall time in all (Go's default `-benchtime`), with at least
/// [`MIN_RUNS`] for a confidence interval and at most [`MAX_RUNS`] (Criterion's sample size).
const TARGET: Duration = Duration::from_secs(1);
const MIN_RUNS: u32 = 5;
const MAX_RUNS: u32 = 100;

/// How a bench's count compares with its baseline.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Change {
    /// No baseline, or one for another version of the bench or another counter: this count is
    /// recorded as the baseline.
    New,
    Same,
    /// Fewer steps; the baseline stays until `--update`.
    Improved,
    /// More steps: the bench fails.
    Regressed,
    /// `--update` recorded a count that differed from the baseline.
    Updated,
}

impl Change {
    pub fn name(self) -> &'static str {
        match self {
            Change::New => "new",
            Change::Same => "same",
            Change::Improved => "improved",
            Change::Regressed => "regressed",
            Change::Updated => "updated",
        }
    }
}

/// The mean wall time of the timed runs and the half-width of its 95% confidence interval
/// (Student's t), in nanoseconds.
#[derive(Clone, Copy, Debug)]
pub struct Wall {
    pub mean: f64,
    pub half: f64,
    pub runs: usize,
}

/// One bench's measurement, reported beside its test record.
pub struct Benched {
    pub id: String,
    pub steps: u64,
    pub baseline: Option<u64>,
    pub change: Change,
    pub wall: Option<Wall>,
}

impl Benched {
    pub fn json(&self) -> serde_json::Value {
        serde_json::json!({
            "kind": "bench",
            "id": self.id,
            "instructions": self.steps,
            "counter": COUNTER,
            "baseline": self.baseline,
            "change": self.change.name(),
            "wall": self.wall.map(|w| serde_json::json!({
                "mean_ns": w.mean,
                "ci95_ns": [w.mean - w.half, w.mean + w.half],
                "runs": w.runs,
            })),
        })
    }

    pub fn line(&self) -> String {
        let delta = |b: u64| percent(self.steps, b);
        let against = match (self.change, self.baseline) {
            (Change::New, _) | (_, None) => "new baseline".to_owned(),
            (Change::Same, _) => "same as baseline".to_owned(),
            (Change::Improved, Some(b)) => format!(
                "baseline {b}, {}; `yan test --bench --update` records it",
                delta(b)
            ),
            (Change::Regressed, Some(b)) => format!("baseline {b}, {}", delta(b)),
            (Change::Updated, Some(b)) => format!("baseline {b} updated, {}", delta(b)),
        };
        let wall = match self.wall {
            Some(w) => format!(
                " | wall {} ± {} (95% CI, {} runs)",
                duration(w.mean),
                duration(w.half),
                w.runs
            ),
            None => String::new(),
        };
        format!("bench {}: {} steps ({against}){wall}", self.id, self.steps)
    }
}

/// `+2.5%` or `-0.3%`: the change from `base` to `now`.
fn percent(now: u64, base: u64) -> String {
    let d = (now as f64 - base as f64) * 100.0 / (base.max(1) as f64);
    format!("{d:+.1}%")
}

/// Nanoseconds in the largest unit that keeps them at 1 or more.
fn duration(ns: f64) -> String {
    let (v, unit) = match ns.abs() {
        n if n >= 1e9 => (ns / 1e9, "s"),
        n if n >= 1e6 => (ns / 1e6, "ms"),
        n if n >= 1e3 => (ns / 1e3, "µs"),
        _ => (ns, "ns"),
    };
    format!("{v:.2} {unit}")
}

/// How many timed runs follow a first run that took `first`.
pub fn runs_for(first: Duration) -> u32 {
    let first = first.as_nanos().max(1);
    let n = TARGET.as_nanos().div_ceil(first);
    u32::try_from(n)
        .unwrap_or(MAX_RUNS)
        .clamp(MIN_RUNS, MAX_RUNS)
}

/// The 0.975 quantile of Student's t with `df` degrees of freedom: tabled to 30, then the
/// Cornish-Fisher expansion, which is within 0.001 of it there.
fn t975(df: usize) -> f64 {
    const T: [f64; 30] = [
        12.706, 4.303, 3.182, 2.776, 2.571, 2.447, 2.365, 2.306, 2.262, 2.228, 2.201, 2.179, 2.160,
        2.145, 2.131, 2.120, 2.110, 2.101, 2.093, 2.086, 2.080, 2.074, 2.069, 2.064, 2.060, 2.056,
        2.052, 2.048, 2.045, 2.042,
    ];
    if (1..=30).contains(&df) {
        return T[df - 1];
    }
    let (z, v): (f64, f64) = (1.959_963_985, df as f64);
    z + (z.powi(3) + z) / (4.0 * v)
        + (5.0 * z.powi(5) + 16.0 * z.powi(3) + 3.0 * z) / (96.0 * v * v)
}

/// The mean of `times` with its 95% confidence interval; `None` for fewer than two.
pub fn wall(times: &[Duration]) -> Option<Wall> {
    let n = times.len();
    if n < 2 {
        return None;
    }
    let xs: Vec<f64> = times.iter().map(|t| t.as_nanos() as f64).collect();
    let mean = xs.iter().sum::<f64>() / n as f64;
    let var = xs.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / (n - 1) as f64;
    Some(Wall {
        mean,
        half: t975(n - 1) * (var / n as f64).sqrt(),
        runs: n,
    })
}

/// `.yan/bench/<id>.toml`: the baseline of bench `id`.
pub fn baseline_file(root: &Path, id: &str) -> PathBuf {
    root.join(".yan/bench").join(format!("{id}.toml"))
}

/// A stored baseline: the bench's test hash, the counter and the count.
struct Baseline {
    hash: String,
    counter: String,
    steps: u64,
}

fn read_baseline(file: &Path, shown: &str) -> Result<Option<Baseline>, String> {
    let Ok(text) = std::fs::read_to_string(file) else {
        return Ok(None);
    };
    let doc: toml::Table = text.parse().map_err(|e| format!("{shown}: {e}"))?;
    let field = |k: &str| {
        doc.get(k)
            .and_then(toml::Value::as_str)
            .map(str::to_owned)
            .ok_or(format!("{shown}: no `{k}`"))
    };
    let steps = doc
        .get("steps")
        .and_then(toml::Value::as_integer)
        .and_then(|n| u64::try_from(n).ok())
        .ok_or(format!("{shown}: no `steps`"))?;
    Ok(Some(Baseline {
        hash: field("hash")?,
        counter: field("counter")?,
        steps,
    }))
}

fn write_baseline(
    root: &Path,
    file: &Path,
    id: &str,
    hash: &str,
    steps: u64,
) -> Result<(), String> {
    let steps = i64::try_from(steps).map_err(|_| format!("{id}: {steps} steps do not fit"))?;
    let text = format!(
        "# The baseline of a `bench_` function (R307): `yan test --bench` fails when its count of\n\
         # abstract steps rises above `steps`, and `yan test --bench --update` records a new one.\n\
         bench = {}\nhash = {}\ncounter = {}\nsteps = {steps}\n",
        toml::Value::from(id),
        toml::Value::from(hash),
        toml::Value::from(COUNTER),
    );
    crate::artifact::write(root, file, &text)
}

/// One bench to run: `fn fname` of `m`, test `id` with test hash `hash`, from file `shown`
/// whose source is `text`.
pub struct Target<'a> {
    pub m: &'a Module,
    /// The checked module `m` was rewritten from, whose item hashes a failing check names (R796).
    pub written: &'a Module,
    pub fname: &'a str,
    pub id: String,
    pub hash: String,
    pub shown: &'a str,
    pub text: &'a str,
    /// Whether the function takes value parameters, which a bench may not.
    pub params: bool,
    pub reach: Vec<String>,
}

/// Run bench `t`: count its steps, time it, and hold the count to its baseline under `root`.
pub fn run(root: &Path, t: Target, opts: Opts) -> Result<(Record, Option<Benched>), String> {
    let record = |verdict: Verdict, output: String, steps: Option<u64>| Record {
        id: t.id.clone(),
        hash: t.hash.clone(),
        approved: false,
        verdict,
        output,
        cached: false,
        reach: t.reach.clone(),
        sim: None,
        counterexample: None,
        instructions: steps,
        snapshots: Vec::new(),
        trace: None,
        repro: None,
        backend: None,
    };
    if t.params {
        let why = "a `bench_` function takes no parameters (R307)".to_owned();
        return Ok((record(Verdict::Fail(why), String::new(), None), None));
    }
    let mut out = Vec::new();
    let b = yan_interp::bench(
        t.m,
        t.written,
        t.fname,
        Limits::default(),
        &mut out,
        &runs_for,
    );
    let out = String::from_utf8_lossy(&out).into_owned();
    let steps = b.steps.first().copied();
    let verdict = verdict_of(b.result, None, None, t.shown, t.text, &t.id)?;
    let (Verdict::Pass, Some(steps)) = (&verdict, steps) else {
        return Ok((record(verdict, out, steps), None));
    };
    let (lo, hi) = (
        b.steps.iter().min().copied().unwrap_or(steps),
        b.steps.iter().max().copied().unwrap_or(steps),
    );
    if lo != hi {
        let why = format!(
            "the step count varies between runs ({lo} to {hi}); a bench gates on a \
             deterministic count (R307)"
        );
        return Ok((record(Verdict::Fail(why), out, Some(steps)), None));
    }
    let file = baseline_file(root, &t.id);
    let shown = file
        .strip_prefix(root)
        .unwrap_or(&file)
        .display()
        .to_string();
    let base = read_baseline(&file, &shown)?.filter(|b| b.hash == t.hash && b.counter == COUNTER);
    let change = match &base {
        None => Change::New,
        Some(b) if b.steps == steps => Change::Same,
        Some(_) if opts.update => Change::Updated,
        Some(b) if steps < b.steps => Change::Improved,
        Some(_) => Change::Regressed,
    };
    if matches!(change, Change::New | Change::Updated) {
        write_baseline(root, &file, &t.id, &t.hash, steps)?;
    }
    let baseline = base.map(|b| b.steps);
    let verdict = match (change, baseline) {
        (Change::Regressed, Some(b)) => Verdict::Fail(format!(
            "regressed: {steps} steps, baseline {b} ({})",
            percent(steps, b)
        )),
        _ => Verdict::Pass,
    };
    let benched = Benched {
        id: t.id.clone(),
        steps,
        baseline,
        change,
        wall: wall(&b.times),
    };
    Ok((record(verdict, out, Some(steps)), Some(benched)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_t_quantile_matches_the_table_past_thirty() {
        assert_eq!(t975(4), 2.776);
        // Tabled values: df 40 is 2.021, df 60 is 2.000, df 120 is 1.980.
        for (df, want) in [(40, 2.021), (60, 2.000), (120, 1.980)] {
            assert!((t975(df) - want).abs() < 0.001, "{df}: {}", t975(df));
        }
    }

    #[test]
    fn the_interval_of_equal_times_is_empty_and_of_one_time_absent() {
        let ms = Duration::from_millis;
        let w = wall(&[ms(2), ms(2), ms(2)]).unwrap();
        assert_eq!((w.mean, w.half, w.runs), (2e6, 0.0, 3));
        assert!(wall(&[ms(1)]).is_none());
        // 1, 2, 3 ms: mean 2 ms, s = 1 ms, t(2) = 4.303, half = 4.303 / sqrt(3) ms.
        let w = wall(&[ms(1), ms(2), ms(3)]).unwrap();
        assert!((w.half - 4.303e6 / 3f64.sqrt()).abs() < 1.0);
    }

    #[test]
    fn the_run_count_aims_at_one_second_within_its_bounds() {
        assert_eq!(runs_for(Duration::from_millis(100)), 10);
        assert_eq!(runs_for(Duration::from_secs(3)), MIN_RUNS);
        assert_eq!(runs_for(Duration::from_nanos(1)), MAX_RUNS);
        assert_eq!(runs_for(Duration::ZERO), MAX_RUNS);
    }

    #[test]
    fn lines_name_the_count_the_baseline_and_the_change() {
        let b = |change, baseline| Benched {
            id: "m.bench_a".into(),
            steps: 110,
            baseline,
            change,
            wall: None,
        };
        assert_eq!(
            b(Change::Regressed, Some(100)).line(),
            "bench m.bench_a: 110 steps (baseline 100, +10.0%)"
        );
        assert_eq!(
            b(Change::New, None).line(),
            "bench m.bench_a: 110 steps (new baseline)"
        );
        assert_eq!(duration(1_234_567.0), "1.23 ms");
        assert_eq!(duration(999.0), "999.00 ns");
    }
}
