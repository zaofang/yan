//! `yan test --fuzz` from the command line (R303): one line per failure ending in its repro
//! command (R309), then each fuzzed test's executions, corpus and edges, on the interpreter or with
//! `--ub` on the checked interpreter (#4093).

mod common;

use common::TempDir;
use std::path::Path;
use std::process::Command;

/// The package, in a directory removed when the test ends (#2613).
fn package(name: &str) -> TempDir {
    let dir = TempDir::new(&format!("yan-fuzz-cli-{name}"));
    std::fs::write(
        dir.join("m.yag"),
        "def test_rare(a: int, b: int):\n    if a >= 1000 and a < 1010:\n        \
         assert b != 77\n",
    )
    .unwrap();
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

#[test]
fn fuzz_reports_the_failure_and_its_statistics() {
    let dir = package("lines");
    let (code, out, err) = yan(&dir, &["test", "--no-cache"]);
    assert_eq!(
        (code, out.as_str()),
        (Some(0), "1 of 1 tests passed\n"),
        "{err}"
    );
    let (code, out, err) = yan(&dir, &["test", "--fuzz", "m.test_rare", "--for", "30s"]);
    assert_eq!(code, Some(1), "{err}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 3, "{out}");
    assert!(
        lines[0].starts_with("FAIL m.test_rare (proposed) failed: "),
        "{out}"
    );
    assert!(
        lines[0].contains("| counterexample: a = 1000, b = 77 |"),
        "{out}"
    );
    assert!(
        lines[0].ends_with("| repro: yan test --only m.test_rare"),
        "{out}"
    );
    assert!(lines[1].starts_with("fuzz m.test_rare: ") && lines[1].ends_with(" edges"));
    assert_eq!(lines[2], "0 of 1 tests passed");
    // The repro command fails the same way.
    let (code, again, _) = yan(&dir, &["test", "--only", "m.test_rare"]);
    assert_eq!((code, again.lines().next()), (Some(1), Some(lines[0])));
}

#[test]
fn fuzz_with_ub_runs_on_the_checked_interpreter_and_for_needs_fuzz() {
    let dir = package("ub");
    let (code, out, err) = yan(&dir, &["test", "--fuzz", "all", "--ub"]);
    assert_eq!(code, Some(1), "{err}");
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 3, "{out}");
    assert!(
        lines[0].contains("| counterexample: a = 1000, b = 77 |"),
        "{out}"
    );
    assert!(
        lines[0].ends_with("| repro: yan test --ub --only m.test_rare"),
        "{out}"
    );
    assert!(lines[1].starts_with("fuzz m.test_rare: ") && lines[1].ends_with(" edges"));
    // `--ub` refuses a native backend with `--fuzz` too (R1381).
    let (code, _, err) = yan(
        &dir,
        &["--backend", "cranelift", "test", "--fuzz", "all", "--ub"],
    );
    assert_eq!(code, Some(2), "{err}");
    assert!(err.contains("`yan test --ub --backend`"), "{err}");
    let (code, _, err) = yan(&dir, &["test", "--for", "5s"]);
    assert_eq!(code, Some(2), "{err}");
    assert!(err.contains("--fuzz"), "{err}");
}

#[test]
fn fuzz_on_a_native_backend_is_refused_not_run_on_the_interpreter() {
    let dir = package("native");
    for backend in ["cranelift", "machine"] {
        let (code, out, err) = yan(&dir, &["--backend", backend, "test", "--fuzz", "all"]);
        assert_eq!((code, out.as_str()), (Some(2), ""), "{err}");
        assert!(
            err.contains("not supported yet: `yan test --fuzz` on a native backend"),
            "{err}"
        );
    }
    assert!(!dir.join(".yan/corpus").exists());
}

#[test]
fn the_package_directory_is_removed_when_the_test_ends() {
    let dir = package("drop");
    let path = dir.to_path_buf();
    assert!(path.join("m.yag").is_file());
    drop(dir);
    assert!(!path.exists(), "{} is left behind", path.display());
}
