//! `yan test --bench` from the command line (R307, R309, R449): `bench_` functions run only under
//! `--bench`, each gates on its abstract-step count against its baseline in `.yan/bench/`, wall
//! time is reported beside it, and the native backends refuse. Nothing here asserts wall time.

use std::path::{Path, PathBuf};
use std::process::Command;

const SUM: &str = "def sum_to(n: int) -> int:
    var s = 0
    for i in range(n):
        s = s + i
    return s

def bench_sum():
    assert sum_to(1000) == 499500

def test_sum():
    assert sum_to(4) == 6
";

fn package(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-bench-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }
    dir
}

fn yan(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_yan"))
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

fn json(dir: &Path, args: &[&str]) -> (Option<i32>, Vec<serde_json::Value>) {
    let (code, out, err) = yan(dir, args);
    let v: serde_json::Value = serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {err}"));
    (code, v.as_array().unwrap().clone())
}

fn kind<'a>(records: &'a [serde_json::Value], kind: &str, id: &str) -> &'a serde_json::Value {
    records
        .iter()
        .find(|r| r["kind"] == kind && r["id"] == id)
        .unwrap_or_else(|| panic!("no {kind} record for {id}: {records:?}"))
}

fn baseline(dir: &Path) -> String {
    std::fs::read_to_string(dir.join(".yan/bench/m.bench_sum.toml")).unwrap()
}

#[test]
fn benches_run_only_under_the_flag_and_record_a_baseline() {
    let dir = package("flag", &[("m.yag", SUM)]);
    let (code, out, _) = yan(&dir, &["test"]);
    assert_eq!((code, out.as_str()), (Some(0), "1 of 1 tests passed\n"));
    assert!(!dir.join(".yan/bench").exists());

    let (code, records) = json(&dir, &["test", "--bench", "--format", "json"]);
    assert_eq!(code, Some(0));
    let test = kind(&records, "test", "m.bench_sum");
    assert_eq!(test["verdict"], "pass");
    assert_eq!(test["repro"], "yan test --bench --only m.bench_sum");
    let bench = kind(&records, "bench", "m.bench_sum");
    let steps = bench["instructions"].as_u64().unwrap();
    assert_eq!(test["instructions"].as_u64(), Some(steps));
    assert_eq!(bench["change"], "new");
    assert_eq!(bench["counter"], "interp steps 1");
    let wall = &bench["wall"];
    let (lo, mean, hi) = (
        wall["ci95_ns"][0].as_f64().unwrap(),
        wall["mean_ns"].as_f64().unwrap(),
        wall["ci95_ns"][1].as_f64().unwrap(),
    );
    assert!(lo <= mean && mean <= hi && wall["runs"].as_u64().unwrap() >= 5);
    assert!(baseline(&dir).contains(&format!("\nsteps = {steps}\n")));

    // The count is deterministic: a second run is the same as the baseline.
    let (code, out, _) = yan(&dir, &["test", "--bench"]);
    assert_eq!(code, Some(0));
    assert!(
        out.contains(&format!(
            "bench m.bench_sum: {steps} steps (same as baseline) | wall "
        )),
        "{out}"
    );
}

#[test]
fn a_rise_in_the_count_fails_until_update_records_it() {
    let dir = package("regress", &[("m.yag", SUM)]);
    assert_eq!(yan(&dir, &["test", "--bench"]).0, Some(0));
    let before = baseline(&dir);
    // Ten more loop iterations in the code under test, the bench unchanged: ten more steps.
    let slower = SUM.replace(
        "    return s\n",
        "    for j in range(10):\n        s = s + 0\n    return s\n",
    );
    std::fs::write(dir.join("m.yag"), slower).unwrap();
    let (code, records) = json(&dir, &["test", "--bench", "--format", "json"]);
    assert_eq!(code, Some(1));
    let bench = kind(&records, "bench", "m.bench_sum");
    let (now, base) = (
        bench["instructions"].as_u64().unwrap(),
        bench["baseline"].as_u64().unwrap(),
    );
    assert_eq!(
        (now - base, bench["change"].as_str()),
        (10, Some("regressed"))
    );
    let test = kind(&records, "test", "m.bench_sum");
    assert_eq!(test["verdict"], "fail");
    assert!(test["panic"].as_str().unwrap().starts_with("regressed: "));
    assert_eq!(baseline(&dir), before, "a regression leaves the baseline");

    let (code, out, _) = yan(&dir, &["test", "--bench"]);
    assert_eq!(code, Some(1));
    assert!(out.contains(&format!(
        "FAIL m.bench_sum (proposed) failed: regressed: {now} steps, baseline {base} (+"
    )));
    assert!(
        out.contains("| repro: yan test --bench --only m.bench_sum\n"),
        "{out}"
    );

    let (code, out, _) = yan(&dir, &["test", "--bench", "--update"]);
    assert_eq!(code, Some(0), "{out}");
    assert!(
        out.contains(&format!("{now} steps (baseline {base} updated, +")),
        "{out}"
    );
    assert!(baseline(&dir).contains(&format!("\nsteps = {now}\n")));
    assert_eq!(yan(&dir, &["test", "--bench"]).0, Some(0));
}

#[test]
fn a_fall_in_the_count_passes_and_keeps_the_baseline() {
    let dir = package("improve", &[("m.yag", SUM)]);
    assert_eq!(yan(&dir, &["test", "--bench"]).0, Some(0));
    let before = baseline(&dir);
    std::fs::write(
        dir.join("m.yag"),
        SUM.replace(
            "    var s = 0\n    for i in range(n):\n        s = s + i\n    return s\n",
            "    return n * (n - 1) // 2\n",
        ),
    )
    .unwrap();
    let (code, records) = json(&dir, &["test", "--bench", "--format", "json"]);
    assert_eq!(code, Some(0));
    assert_eq!(kind(&records, "bench", "m.bench_sum")["change"], "improved");
    assert_eq!(baseline(&dir), before);
}

#[test]
fn a_changed_bench_takes_a_new_baseline() {
    let dir = package("changed", &[("m.yag", SUM)]);
    assert_eq!(yan(&dir, &["test", "--bench"]).0, Some(0));
    // The bench itself changes, so its test hash does: the old count is not comparable.
    let other = SUM.replace("sum_to(1000) == 499500", "sum_to(2000) == 1999000");
    std::fs::write(dir.join("m.yag"), other).unwrap();
    let (code, records) = json(&dir, &["test", "--bench", "--format", "json"]);
    assert_eq!(code, Some(0));
    let bench = kind(&records, "bench", "m.bench_sum");
    assert_eq!(bench["change"], "new");
    assert_eq!(bench["baseline"], serde_json::Value::Null);
}

#[test]
fn benches_are_found_under_benches_and_take_no_parameters() {
    let dir = package(
        "roots",
        &[
            (
                "package.yag",
                "package: Package = Package(\n    name=\"@conf/demo\",\n    version=\"0.1.0\",\n    \
                 yan=\"1.x\",\n    platform=\"cli\",\n    capabilities=[\"io\"],\n    edition=\"next\",\n)\n",
            ),
            (
                "src/lib.yag",
                "pub def twice(n: int) -> int:\n    return n * 2\n",
            ),
            (
                "benches/b.yag",
                "def bench_twice():\n    assert demo.twice(21) == 42\n\n\
                 def bench_args(n: int):\n    assert n == n\n",
            ),
        ],
    );
    let (code, records) = json(&dir, &["test", "--bench", "--format", "json"]);
    assert_eq!(code, Some(1));
    assert_eq!(
        kind(&records, "test", "benches.b.bench_twice")["verdict"],
        "pass"
    );
    let args = kind(&records, "test", "benches.b.bench_args");
    assert_eq!(
        args["panic"],
        "a `bench_` function takes no parameters (R307)"
    );
    assert!(dir.join(".yan/bench/benches.b.bench_twice.toml").is_file());
}

#[test]
fn a_failing_bench_fails_and_records_no_baseline() {
    let dir = package(
        "fails",
        &[("m.yag", "def bench_bad():\n    assert 1 == 2\n")],
    );
    let (code, out, _) = yan(&dir, &["test", "--bench"]);
    assert_eq!(code, Some(1));
    assert!(
        out.starts_with("FAIL m.bench_bad (proposed) failed: assert failed at m.yag:2"),
        "{out}"
    );
    assert!(!dir.join(".yan/bench").exists());
}

#[test]
fn native_backends_refuse_and_flags_that_measure_otherwise_conflict() {
    let dir = package("native", &[("m.yag", SUM)]);
    for backend in ["cranelift", "machine"] {
        let (code, _, err) = yan(&dir, &["--backend", backend, "test", "--bench"]);
        assert_eq!(code, Some(2));
        assert!(
            err.contains("not supported yet: `yan test --bench` on a native backend"),
            "{err}"
        );
    }
    assert_eq!(yan(&dir, &["test", "--bench", "--coverage"]).0, Some(2));
    assert_eq!(yan(&dir, &["test", "--update"]).0, Some(2));
    assert!(!dir.join(".yan/bench").exists());
}

#[test]
fn every_test_record_carries_its_instruction_count_cached_or_not() {
    let dir = package("count", &[("m.yag", SUM)]);
    let (_, first) = json(&dir, &["test", "--format", "json"]);
    let (_, again) = json(&dir, &["test", "--format", "json"]);
    let (a, b) = (
        kind(&first, "test", "m.test_sum"),
        kind(&again, "test", "m.test_sum"),
    );
    assert_eq!(
        (a["cached"].as_bool(), b["cached"].as_bool()),
        (Some(false), Some(true))
    );
    assert!(a["instructions"].as_u64().unwrap() > 0);
    assert_eq!(a["instructions"], b["instructions"]);
}

#[test]
fn a_test_that_reaches_a_typed_hole_is_incomplete() {
    let dir = package(
        "hole",
        &[(
            "m.yag",
            "trait Get:\n    def get(self: Self) -> int: ...\n\nclass P:\n    x: int\n\n\
             impl Get for P:\n    def get(self: Self) -> int:\n        ...\n\n\
             def f(x: int) -> int:\n    ...\n\n\
             def g(x: int) -> int:\n    return x + 1\n\n\
             def test_f():\n    assert f(1) == 2\n\n\
             def test_g():\n    assert g(1) == 2\n\n\
             def test_p():\n    assert P(x=1).get() == 1\n",
        )],
    );
    let (code, out, _) = yan(&dir, &["test"]);
    assert_eq!(code, Some(1));
    assert_eq!(
        out,
        "INCOMPLETE m.test_f (proposed) reaches the typed hole in `f` at m.yag:12 | repro: yan test --only m.test_f\n\
         INCOMPLETE m.test_p (proposed) reaches the typed hole in `get` at m.yag:9 | repro: yan test --only m.test_p\n\
         1 of 3 tests passed\n"
    );
    let (_, records) = json(&dir, &["test", "--format", "json"]);
    assert_eq!(kind(&records, "test", "m.test_f")["verdict"], "incomplete");
}

#[test]
fn a_changed_method_invalidates_the_cached_verdict_of_a_test_of_its_type() {
    let src = "trait Get:\n    def get(self: Self) -> int: ...\n\nclass P:\n    x: int\n\n\
               impl Get for P:\n    def get(self: Self) -> int:\n        return self.x\n\n\
               def test_p():\n    assert P(x=1).get() == 1\n";
    let dir = package("impl-cache", &[("m.yag", src)]);
    assert_eq!(yan(&dir, &["test"]).0, Some(0));
    std::fs::write(dir.join("m.yag"), src.replace("self.x\n", "self.x + 1\n")).unwrap();
    let (code, out, _) = yan(&dir, &["test"]);
    assert_eq!(code, Some(1), "a stale cached pass: {out}");
}
