//! `yan test --fuzz NAME [--for D] [--ub]` (18.4, R303): coverage-guided fuzzing of property
//! tests on the interpreter, or with `--ub` on the checked interpreter (#4093). The loop is
//! `yan_interp::fuzz_prop`, or `crate::ubtest::fuzz` over the machine; this module seeds it from the saved inputs,
//! round-robins the selected tests, keeps the corpus in `.yan/corpus/<test hash>/`, and writes a
//! shrunk failure to `.yan/found/` as a proposed regression test (R300) and to
//! `.yan/examples/<test hash>`, so plain `yan test` replays it first (R301).

use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, Instant};

use yan_core::ast as y;
use yan_interp::{Fuzz, Limits, Prop};

use crate::test::{Record, Verdict, examples_file, read_examples, verdict_of, write_examples};

/// Cases per test when no `--for` is given.
pub const DEFAULT_CASES: u64 = 10_000;
/// Cases a test runs before the next selected test takes its turn.
const SLICE: u64 = 1_000;

/// What `--fuzz` asked for.
pub struct Opts {
    /// The test id or prefix, or `None` for `all`.
    pub name: Option<String>,
    /// `--for`: how long to fuzz in all, else `DEFAULT_CASES` per test.
    pub time: Option<Duration>,
}

/// A selected property test.
pub(crate) struct Target {
    pub id: String,
    pub hash: String,
    /// The build a trace the test records names (`crate::tracebuild`).
    pub build: yan_rt::tracewire::Build,
    pub fname: String,
    pub m: Rc<y::Module>,
    /// The checked module `m` was rewritten from, whose item hashes a failing check names (R796).
    pub written: Rc<y::Module>,
    /// The file the test is in, as shown, and the source it was loaded from.
    pub shown: String,
    pub text: Rc<str>,
    pub reach: Vec<String>,
    /// Under `--ub`, how the test runs on the checked interpreter instead.
    pub ub: Option<Ub>,
}

/// A target of `--fuzz NAME --ub` (R303, #4093): the test lowered once for the machine, the
/// machine's seed of every case (R1486), `--seed N` when one pinned it, and where the test is,
/// for an E017.
pub(crate) struct Ub {
    pub prepared: crate::ubtest::Prepared,
    pub seed: u64,
    pub pinned: Option<u64>,
    pub at: yan_diag::Span,
}

impl Ub {
    /// The command that repeats a failure the fuzzer saved: `--ub` replays the saved input first.
    fn repro(&self, id: &str) -> String {
        match self.pinned {
            Some(n) => format!("yan test --ub --only {id} --seed {n}"),
            None => format!("yan test --ub --only {id}"),
        }
    }
}

/// One test's fuzzing, for the report.
pub struct Fuzzed {
    pub id: String,
    pub execs: u64,
    pub corpus: usize,
    pub edges: u32,
    /// The proposed test written to `.yan/found/`, if a failure was found.
    pub found: Option<PathBuf>,
}

impl Fuzzed {
    pub fn line(&self) -> String {
        format!(
            "fuzz {}: {} executions, corpus {}, {} edges",
            self.id, self.execs, self.corpus, self.edges
        )
    }

    pub fn json(&self) -> serde_json::Value {
        serde_json::json!({
            "kind": "fuzz",
            "id": self.id,
            "executions": self.execs,
            "corpus": self.corpus,
            "edges": self.edges,
            "found": self.found.as_ref().map(|p| p.display().to_string()),
        })
    }
}

/// `30s`, `5m`, `1h` or `250ms`; a bare number is seconds.
pub fn parse_duration(s: &str) -> Result<Duration, String> {
    let at = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
    let (n, unit) = s.split_at(at);
    let n: u64 = n
        .parse()
        .map_err(|_| format!("`{s}` is not a duration such as 30s or 5m"))?;
    let secs = match unit {
        "ms" => return Ok(Duration::from_millis(n)),
        "" | "s" => 1,
        "m" => 60,
        "h" => 3600,
        _ => return Err(format!("`{s}` is not a duration such as 30s or 5m")),
    };
    Ok(Duration::from_secs(n.saturating_mul(secs)))
}

fn hex(test_hash: &str) -> &str {
    test_hash.strip_prefix("blake3:").unwrap_or(test_hash)
}

/// `.yan/corpus/<test hash>/`: one input per file, named by its content's hash.
fn corpus_dir(root: &Path, test_hash: &str) -> PathBuf {
    root.join(".yan/corpus").join(hex(test_hash))
}

/// A choice sequence as text: decimal choices separated by spaces, as `.yan/examples` keeps them.
fn line(choices: &[u64]) -> String {
    let words: Vec<String> = choices.iter().map(u64::to_string).collect();
    words.join(" ")
}

/// The saved inputs of a test, replayed first: its examples, then its corpus by file name.
fn seeds(root: &Path, test_hash: &str, remaining: &mut u64) -> Result<Vec<Vec<u64>>, String> {
    let mut seeds = read_examples(root, &examples_file(root, test_hash), remaining)?;
    let dir = corpus_dir(root, test_hash);
    let mut files =
        yan_rt::beneath::list_regular_dir(root, dir.strip_prefix(root).expect("corpus under root"))
            .map_err(|e| format!("{}: {e}", dir.display()))?;
    // Only published inputs: a staging file left by an interrupted save is not one.
    files.retain(|f| f.len() == 16 && f.as_encoded_bytes().iter().all(u8::is_ascii_hexdigit));
    files.sort();
    for f in files {
        seeds.extend(read_examples(root, &dir.join(f), remaining)?);
    }
    Ok(seeds)
}

fn save_corpus(root: &Path, test_hash: &str, added: Vec<Vec<u64>>) -> Result<(), String> {
    if added.is_empty() {
        return Ok(());
    }
    let dir = corpus_dir(root, test_hash);
    for c in added {
        let text = line(&c) + "\n";
        let name = blake3::hash(text.as_bytes()).to_hex()[..16].to_owned();
        crate::artifact::write(root, &dir.join(name), &text)?;
    }
    Ok(())
}

/// Write the shrunk failure of `t` to `.yan/found/` as a proposed regression test (R300): the
/// test, its hash, the failure, the arguments and choices, and the command that repeats it.
fn write_found(
    root: &Path,
    t: &Target,
    (args, choices): (&[String], &[u64]),
    failure: &str,
    output: &str,
) -> Result<PathBuf, String> {
    let choices = line(choices);
    let input = blake3::hash(choices.as_bytes()).to_hex();
    let file = root
        .join(".yan/found")
        .join(format!("{}-{}.toml", hex(&t.hash), &input[..16]));
    let mut fields: Vec<(&str, toml::Value)> = vec![
        ("test", t.id.clone().into()),
        ("hash", t.hash.clone().into()),
        ("found_by", "fuzz".into()),
        ("failure", failure.into()),
        (
            "args",
            toml::Value::Array(args.iter().map(|a| a.clone().into()).collect()),
        ),
        ("choices", choices.into()),
    ];
    if !output.is_empty() {
        fields.push(("output", output.into()));
    }
    let repro = match &t.ub {
        Some(u) => u.repro(&t.id),
        None => format!("yan test --only {}", t.id),
    };
    fields.push(("repro", repro.into()));
    let mut text = "# A proposed regression test (R300): a failing input `yan test --fuzz` found \
                    and shrunk (R303).\n"
        .to_owned();
    for (k, v) in fields {
        text += &format!("{k} = {v}\n");
    }
    crate::artifact::write(root, &file, &text)?;
    Ok(file)
}

/// The allocations a test's reported case left live under `--ub` (6.9), as
/// [`crate::ubtest::Ran::leaks`] has them.
type Leaks = Vec<(usize, String)>;

/// What fuzzing came to: a record per test that ran, each test's statistics, and under `--ub` an
/// E017 for each test the checked interpreter could not run and a W862 for each allocation the
/// reported case of a test left live (R1380).
pub(crate) type Outcome = (Vec<Record>, Vec<Fuzzed>, Vec<yan_diag::Diagnostic>);

/// Fuzz `targets` in turns of `SLICE` cases until each has failed or run its budget, or `--for`
/// has passed. Each test's seed is a function of its hash and the toolchain's (R301). A target
/// with `ub` runs on the checked interpreter, from the same seed, saved inputs and corpus.
pub(crate) fn run(
    root: &Path,
    targets: Vec<Target>,
    opts: &Opts,
    limits: Limits,
    seed_of: impl Fn(&str) -> u64,
) -> Result<Outcome, String> {
    let until = opts.time.map(|d| Instant::now() + d);
    let budget = if until.is_some() {
        u64::MAX
    } else {
        DEFAULT_CASES
    };
    let mut seed_bytes = crate::test::SEED_BYTES;
    let mut states: Vec<(Fuzz, Option<Prop>, Vec<u8>, Leaks)> = targets
        .iter()
        .map(|t| {
            Ok((
                Fuzz::new(seed_of(&t.hash), seeds(root, &t.hash, &mut seed_bytes)?),
                None,
                Vec::new(),
                Vec::new(),
            ))
        })
        .collect::<Result<_, String>>()?;
    let over = || until.is_some_and(|t| Instant::now() >= t);
    loop {
        let mut turned = false;
        for (t, (fuzz, found, out, leaks)) in targets.iter().zip(&mut states) {
            if found.is_some() || fuzz.execs() >= budget || (fuzz.execs() > 0 && over()) {
                continue;
            }
            turned = true;
            let n = SLICE.min(budget - fuzz.execs());
            yan_rt::tracewire::set_build(t.build.clone());
            *found = match &t.ub {
                None => yan_interp::fuzz_prop(
                    &t.m, &t.written, &t.fname, limits, out, &mut 0, None, fuzz, n, until,
                ),
                Some(u) => crate::ubtest::fuzz(
                    &u.prepared,
                    &t.written,
                    &t.fname,
                    u.seed,
                    fuzz,
                    n,
                    until,
                    out,
                    limits,
                )
                .map_err(|e| format!("{}: {e}", t.id))?
                .map(|(p, l)| {
                    *leaks = l;
                    p
                }),
            };
            save_corpus(root, &t.hash, fuzz.take_added())?;
        }
        if !turned {
            break;
        }
    }
    let mut records = Vec::new();
    let mut fuzzed = Vec::new();
    let mut diags = Vec::new();
    for (t, (fuzz, found, out, mut leaks)) in targets.into_iter().zip(states) {
        let output = String::from_utf8_lossy(&out).into_owned();
        // Under `--ub` a test that found no failure reports its simplest case, as a plain
        // `--ub` run of it does, and the leaks of that case are its W862s (R1380).
        if let (None, Some(u)) = (&found, &t.ub) {
            leaks = crate::ubtest::passing_leaks(&u.prepared, &t.written, &t.fname, u.seed, limits)
                .map_err(|e| format!("{}: {e}", t.id))?;
        }
        let (verdict, counterexample, file) = match found {
            None => (Verdict::Pass, None, None),
            Some(Prop {
                result,
                args,
                choices,
                ub,
                ..
            }) => {
                let v = match (ub, &t.ub, result) {
                    // A UB fails the case whatever the test returned (6.7, R1496).
                    (Some((item, what)), _, _) => Verdict::Fail(format!("ub({item}): {what}")),
                    // A construct the checked interpreter cannot run: the test's E017 (R1381).
                    (None, Some(u), Err(yan_interp::Stop::Unsupported(what))) => {
                        let what = match what.ends_with("under `--ub`") {
                            true => what,
                            false => format!("{what} under `--ub`"),
                        };
                        diags.push(
                            yan_db::unsupported_record(&t.shown, &t.text, &what, Some(u.at))
                                .with_item(&t.id),
                        );
                        continue;
                    }
                    (None, _, result) => verdict_of(result, None, None, &t.shown, &t.text, &t.id)?,
                };
                let why = match &v {
                    Verdict::Pass | Verdict::Budget => None,
                    Verdict::Fail(why) | Verdict::Incomplete(why) => Some(why.as_str()),
                };
                match why {
                    None => (v, None, None),
                    Some(why) => {
                        write_examples(root, &examples_file(root, &t.hash), Some(&choices))?;
                        let file = write_found(root, &t, (&args, &choices), why, &output)?;
                        (v, Some(args.join(", ")), Some(file))
                    }
                }
            }
        };
        fuzzed.push(Fuzzed {
            id: t.id.clone(),
            execs: fuzz.execs(),
            corpus: fuzz.corpus(),
            edges: fuzz.edges(),
            found: file.map(|f| f.strip_prefix(root).map(Path::to_path_buf).unwrap_or(f)),
        });
        if let Some(u) = &t.ub {
            diags.extend(crate::ubtest::leak_warnings(
                &leaks,
                (&t.shown, u.at),
                (&t.fname, &t.id),
            ));
        }
        let repro = t.ub.as_ref().map(|u| u.repro(&t.id));
        records.push(Record {
            id: t.id,
            hash: t.hash,
            approved: false,
            verdict,
            output,
            cached: false,
            reach: t.reach,
            sim: None,
            counterexample,
            instructions: None,
            snapshots: Vec::new(),
            trace: None,
            repro,
            backend: None,
        });
    }
    Ok((records, fuzzed, diags))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::path::{Path, PathBuf};
    use std::time::Duration;

    use super::{DEFAULT_CASES, Opts, parse_duration};
    use crate::test::{Verdict, run_fuzz, run_sim};

    /// A staging file that an interrupted save left in the corpus is not replayed.
    #[cfg(unix)]
    #[test]
    fn seeds_skip_a_left_staging_file() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = super::corpus_dir(tmp.path(), "blake3:00ff");
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("0123456789abcdef"), "1 2\n").unwrap();
        std::fs::write(dir.join(".yan-0123456789abcdef.tmp"), "3 4\n").unwrap();
        let mut remaining = 100;
        let seeds = super::seeds(tmp.path(), "blake3:00ff", &mut remaining).unwrap();
        assert_eq!(seeds, [vec![1, 2]]);
    }

    /// Fails only when `a` lands in ten values and `b` in five out of the whole `int` range.
    const RARE: &str = "def test_rare(a: int, b: int, c: int):\n    \
                        if a >= 1000 and a < 1010:\n        \
                        if b >= 5000 and b < 5005:\n            \
                        assert c != 4321\n\n\
                        def test_wide(a: int, xs: list[int]):\n    \
                        if a > 10:\n        \
                        if len(xs) > 3:\n            \
                        assert len(xs) > 0\n\n\
                        def test_plain():\n    \
                        assert 1 == 1\n";

    /// A package directory, removed with its contents when dropped, also when the test that
    /// holds it panics (#2613).
    struct Package(PathBuf);

    impl std::ops::Deref for Package {
        type Target = Path;

        fn deref(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for Package {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn package(name: &str, src: &str) -> Package {
        let dir = std::env::temp_dir().join(format!("yan-fuzz-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), src).unwrap();
        Package(dir)
    }

    #[test]
    fn a_package_directory_is_removed_when_dropped() {
        let dir = package("drop", RARE);
        let path = dir.to_path_buf();
        assert!(path.join("m.yag").is_file());
        drop(dir);
        assert!(!path.exists(), "{} is left behind", path.display());
    }

    fn opts(name: &str) -> Opts {
        Opts {
            name: (name != "all").then(|| name.to_owned()),
            time: None,
        }
    }

    fn files(dir: &Path) -> BTreeSet<String> {
        std::fs::read_dir(dir)
            .map(|d| {
                d.map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                    .collect()
            })
            .unwrap_or_default()
    }

    #[test]
    fn limited_fuzzing_does_not_publish_a_witness() {
        let dir = package("limited", "def test_pass():\n    pass\n");
        let (m, notes) =
            yan_core::parse("test.yir", "module t\nfn check() -> Unit {\n ret ()\n}\n");
        assert!(notes.is_empty(), "{notes:?}");
        let m = std::rc::Rc::new(m.unwrap());
        let target = super::Target {
            id: "t.check".into(),
            hash: "test".into(),
            build: yan_rt::tracewire::build(),
            fname: "check".into(),
            m: m.clone(),
            written: m,
            shown: "test.yir".into(),
            text: "".into(),
            reach: vec![],
            ub: None,
        };
        let example = super::examples_file(&dir, "test");
        super::write_examples(&dir, &example, Some(&[1])).unwrap();
        let limits = yan_interp::Limits {
            steps: 0,
            ..yan_interp::Limits::default()
        };
        let (records, stats, _) =
            super::run(&dir, vec![target], &opts("all"), limits, |_| 0).unwrap();
        assert_eq!(records[0].verdict, Verdict::Budget);
        assert!(stats[0].found.is_none());
        assert!(!dir.join(".yan/found").exists());
        assert_eq!(std::fs::read_to_string(example).unwrap(), "1\n");
    }

    #[test]
    fn fuzzing_finds_a_rare_branch_plain_cases_miss_and_saves_it_for_replay() {
        let dir = package("rare", RARE);
        let plain = run_sim(&dir, Some("m.test_rare"), false, None, None, None, None).unwrap();
        assert!(
            plain.tests[0].verdict == Verdict::Pass,
            "100 random cases miss it"
        );

        let r = run_fuzz(&dir, &opts("m.test_rare")).unwrap();
        assert_eq!(r.tests.len(), 1);
        let t = &r.tests[0];
        assert!(matches!(&t.verdict, Verdict::Fail(w) if w.contains("c != 4321")));
        assert_eq!(
            t.counterexample.as_deref(),
            Some("a = 1000, b = 5000, c = 4321")
        );
        let f = &r.fuzz[0];
        assert!(f.execs <= DEFAULT_CASES && f.corpus > 0 && f.edges > 0);
        let line = r.lines()[0].clone();
        assert!(
            line.ends_with("| repro: yan test --only m.test_rare"),
            "{line}"
        );
        assert_eq!(
            r.lines()[1],
            format!(
                "fuzz m.test_rare: {} executions, corpus {}, {} edges",
                f.execs, f.corpus, f.edges
            )
        );

        // The proposed test in `.yan/found/`, and its input in `.yan/examples/`.
        let found = std::fs::read_to_string(dir.join(f.found.as_ref().unwrap())).unwrap();
        let hex = t.hash.trim_start_matches("blake3:");
        assert!(f.found.as_ref().unwrap().starts_with(".yan/found"));
        for want in [
            "test = \"m.test_rare\"",
            "found_by = \"fuzz\"",
            "args = [\"a = 1000\", \"b = 5000\", \"c = 4321\"]",
            "choices = \"0 1000 0 5000 0 4321\"",
            "repro = \"yan test --only m.test_rare\"",
        ] {
            assert!(found.contains(want), "{want} in {found}");
        }
        let example = std::fs::read_to_string(dir.join(".yan/examples").join(hex)).unwrap();
        assert_eq!(example, "0 1000 0 5000 0 4321\n");
        assert!(!files(&dir.join(".yan/corpus").join(hex)).is_empty());

        // Plain `yan test` replays the saved input first and fails the same way.
        let again = run_sim(&dir, Some("m.test_rare"), false, None, None, None, None).unwrap();
        assert_eq!(again.tests[0].counterexample, t.counterexample);
    }

    #[test]
    fn a_fuzz_run_is_deterministic_for_its_seed() {
        let run = |name: &str| {
            let dir = package(name, RARE);
            let r = run_fuzz(&dir, &opts("m.test_wide")).unwrap();
            let hex = r.tests[0].hash.trim_start_matches("blake3:").to_owned();
            let f = &r.fuzz[0];
            let corpus = files(&dir.join(".yan/corpus").join(hex));
            (
                r.tests[0].verdict == Verdict::Pass,
                f.execs,
                f.corpus,
                f.edges,
                corpus,
            )
        };
        let a = run("det-a");
        assert_eq!(a, run("det-b"));
        assert!(a.0 && a.1 == DEFAULT_CASES && a.2 == a.4.len());
        // A second run starts from the saved corpus and adds nothing it already had.
        let dir = package("det-c", RARE);
        let first = run_fuzz(&dir, &opts("m.test_wide")).unwrap();
        let second = run_fuzz(&dir, &opts("m.test_wide")).unwrap();
        assert!(second.fuzz[0].edges >= first.fuzz[0].edges);
    }

    #[test]
    fn fuzz_all_takes_every_property_test_in_turn() {
        let dir = package("all", RARE);
        let r = run_fuzz(&dir, &opts("all")).unwrap();
        let ids: Vec<&str> = r.fuzz.iter().map(|f| f.id.as_str()).collect();
        assert_eq!(ids, ["m.test_rare", "m.test_wide"]);
        assert!(r.fuzz[0].found.is_some() && r.fuzz[1].found.is_none());
        assert!(r.fuzz[1].execs == DEFAULT_CASES);
    }

    #[test]
    fn fuzz_names_a_property_test() {
        let dir = package("names", RARE);
        let err = |n: &str| run_fuzz(&dir, &opts(n)).err().unwrap();
        assert_eq!(
            err("m.test_plain"),
            "`m.test_plain` is not a property test; `--fuzz` takes property tests (R303)"
        );
        assert_eq!(err("m.test_none"), "no property test matches `m.test_none`");
        let timed = Opts {
            name: Some("m.test_wide".into()),
            time: Some(Duration::from_millis(200)),
        };
        let r = run_fuzz(&dir, &timed).unwrap();
        assert!(r.tests[0].verdict == Verdict::Pass && r.fuzz[0].execs > 0);
    }

    /// A property of std code with no branch of its own is guided by the std operations it calls
    /// (#2597): these four reached no edge when only the VM's conditional ops counted.
    #[test]
    fn properties_of_std_code_reach_edges() {
        let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/props-std");
        let dir = std::env::temp_dir().join(format!("yan-fuzz-std-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for f in std::fs::read_dir(&src).unwrap() {
            let f = f.unwrap().path();
            if f.extension().is_some_and(|e| e == "yag") {
                std::fs::copy(&f, dir.join(f.file_name().unwrap())).unwrap();
            }
        }
        for id in [
            "collections.test_reverse_twice",
            "collections.test_append_pop",
            "numbers.test_bit_identities",
            "strings.test_upper_lower_idempotent",
        ] {
            let timed = Opts {
                name: Some(id.into()),
                time: Some(Duration::from_millis(300)),
            };
            let r = run_fuzz(&dir, &timed).unwrap();
            assert!(r.tests[0].verdict == Verdict::Pass, "{id}");
            let f = &r.fuzz[0];
            assert!(f.edges > 0 && f.corpus > 0, "{}", f.line());
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn durations_take_a_unit() {
        assert_eq!(parse_duration("30s"), Ok(Duration::from_secs(30)));
        assert_eq!(parse_duration("5m"), Ok(Duration::from_secs(300)));
        assert_eq!(parse_duration("1h"), Ok(Duration::from_secs(3600)));
        assert_eq!(parse_duration("250ms"), Ok(Duration::from_millis(250)));
        assert_eq!(parse_duration("12"), Ok(Duration::from_secs(12)));
        assert!(parse_duration("5 minutes").is_err() && parse_duration("s").is_err());
    }
}
