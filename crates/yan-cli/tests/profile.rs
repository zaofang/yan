//! `yan profile` from the command line (R307): `--count` reports abstract steps by item and task,
//! the count `yan test --bench` gates on; `--diff REV` reruns the program at REV; the wall-clock
//! profile splits off-CPU time by capability operation and call site; native code and `--causal`
//! are refused. Nothing here asserts wall time.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

const SUM: &str = "def sum_to(n: int) -> int:
    var s = 0
    for i in range(n):
        s = s + i
    return s

def bench_sum():
    assert sum_to(1000) == 499500

pub def main() uses io:
    io.print(sum_to(10))
";

fn package(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-profile-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }
    dir
}

fn yan(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

fn report(dir: &Path, args: &[&str]) -> serde_json::Value {
    let (code, _, err) = yan(dir, args);
    assert_eq!(code, Some(0), "{err}");
    serde_json::from_str(&err).unwrap_or_else(|e| panic!("{e}: {err}"))
}

fn item<'a>(r: &'a serde_json::Value, name: &str) -> &'a serde_json::Value {
    r["items"]
        .as_array()
        .unwrap()
        .iter()
        .find(|i| i["item"] == name)
        .unwrap_or_else(|| panic!("no {name}: {r}"))
}

#[test]
fn a_bench_profile_totals_the_count_the_bench_gates_on() {
    let dir = package("bench", &[("m.yag", SUM)]);
    let (code, out, err) = yan(&dir, &["test", "--bench", "--format", "json"]);
    assert_eq!(code, Some(0), "{err}");
    let records: serde_json::Value = serde_json::from_str(&out).unwrap();
    let bench = records
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["kind"] == "bench")
        .unwrap();
    let r = report(
        &dir,
        &[
            "profile",
            "--count",
            "--bench",
            "bench_sum",
            "--format",
            "json",
            "m.yag",
        ],
    );
    assert_eq!(r["total"], bench["instructions"]);
    assert_eq!(r["counter"], bench["counter"]);
    let sum = item(&r, "sum_to");
    assert_eq!((&sum["self"], &sum["calls"]), (&1000.into(), &1.into()));
    let (code, _, err) = yan(&dir, &["profile", "--count", "--bench", "main", "m.yag"]);
    assert_eq!(code, Some(2));
    assert!(err.contains("no `bench_` function `main`"), "{err}");
}

#[test]
fn main_runs_with_its_output_on_stdout_and_the_report_on_stderr() {
    let dir = package("main", &[("m.yag", SUM)]);
    let (code, out, err) = yan(&dir, &["profile", "--count", "m.yag"]);
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(out, "45\n");
    assert!(
        err.starts_with("profile of `main`: 11 steps (interp steps 1)\n"),
        "{err}"
    );
    let (code, out, err) = yan(&dir, &["profile", "--count", "-o", "p.txt", "m.yag"]);
    assert_eq!((code, out.as_str(), err.as_str()), (Some(0), "45\n", ""));
    assert!(
        std::fs::read_to_string(dir.join("p.txt"))
            .unwrap()
            .contains("sum_to m.yag:1:5")
    );
}

#[test]
fn a_diff_against_a_git_revision_reports_per_item_deltas() {
    let dir = package("diff", &[("m.yag", SUM)]);
    let git = |args: &[&str]| {
        let ok = Command::new("git")
            .args(["-c", "user.name=t", "-c", "user.email=t@t"])
            .args(args)
            .current_dir(&dir)
            .output()
            .unwrap()
            .status
            .success();
        assert!(ok, "git {args:?}");
    };
    git(&["init", "-q"]);
    git(&["add", "m.yag"]);
    git(&["commit", "-qm", "base"]);
    std::fs::write(dir.join("m.yag"), SUM.replace("sum_to(10)", "sum_to(20)")).unwrap();
    let r = report(
        &dir,
        &[
            "profile", "--count", "--diff", "HEAD", "--format", "json", "m.yag",
        ],
    );
    let d = &r["diff"];
    assert_eq!(
        (&d["base"], &d["base_total"], &r["total"]),
        (&"HEAD".into(), &11.into(), &21.into())
    );
    let changed = &d["items"][0];
    assert_eq!(changed["item"], "sum_to");
    assert_eq!(changed["before"]["self"], 10);
    assert_eq!(changed["after"]["self"], 20);
    // A revision that reads as an option never reaches git, and nothing runs.
    let (code, out, err) = yan(&dir, &["profile", "--count", "--diff=--help", "m.yag"]);
    assert_eq!((code, out.as_str()), (Some(2), ""));
    assert!(
        err.contains("`--help` is neither a file nor a git revision"),
        "{err}"
    );
    let (code, _, err) = yan(&dir, &["profile", "--count", "--diff", "nosuch", "m.yag"]);
    assert_eq!(code, Some(2));
    assert!(
        err.contains("neither a file nor a git revision of m.yag"),
        "{err}"
    );
    // `--diff` needs `--count`.
    assert_eq!(
        yan(&dir, &["profile", "--diff", "HEAD", "m.yag"]).0,
        Some(2)
    );
}

#[test]
fn the_wall_profile_times_capability_operations_by_call_site() {
    let dir = package("wall", &[("m.yag", SUM)]);
    let r = report(&dir, &["profile", "--format", "json", "m.yag"]);
    assert_eq!((&r["mode"], &r["steps"]), (&"wall".into(), &11.into()));
    let ops = r["ops"].as_array().unwrap();
    assert_eq!(ops.len(), 1, "{r}");
    assert_eq!(
        (&ops[0]["op"], &ops[0]["at"]),
        (&"io.print".into(), &"m.yag:11:5".into())
    );
    assert!(ops[0]["wall_ns"].as_u64().unwrap() <= r["wall_ns"].as_u64().unwrap());
}

#[test]
fn native_code_and_causal_profiles_are_refused() {
    let dir = package("refused", &[("m.yag", SUM)]);
    for backend in ["cranelift", "machine"] {
        let (code, out, err) = yan(&dir, &["--backend", backend, "profile", "--count", "m.yag"]);
        assert_eq!((code, out.as_str()), (Some(2), ""));
        assert!(
            err.contains("not supported yet: `yan profile` on native code"),
            "{err}"
        );
    }
    let (code, out, err) = yan(&dir, &["profile", "--causal", "m.yag"]);
    assert_eq!((code, out.as_str()), (Some(2), ""));
    assert!(
        err.contains("not supported yet: `yan profile --causal`"),
        "{err}"
    );
}
