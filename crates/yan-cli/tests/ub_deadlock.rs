//! A deadlock under `--ub` is the run's `deadlock` panic, as on the interpreter (R377, #4225):
//! `yan test --ub` reports the deadlocked test's FAIL line and goes on to the next test, a
//! property test's deadlocked case is its counterexample, and `yan run --ub` reports the panic
//! and exits 101. The runtime used to end the whole process from inside the wait that found
//! every task blocked, so `yan test --ub` printed the panic and no verdict.

mod common;

use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use common::TempDir;

const PACKAGE: &str = r#"package: Package = Package(
    name="@ub/deadlock",
    version="0.1.0",
    yan="1.x",
    platform="cli",
    capabilities=["io", "nondet", "fault", "time"],
    edition="next",
)
"#;

/// The #4225 repro (an actor call whose handler waits on a channel nothing sends to), a plain
/// wait on such a channel, a property test that waits so, and a test that passes after them.
const TESTS: &str = "class A:
    n: int

def hold(var self: A, var rx: Receiver[int]) -> int fail Cancelled | Timeout:
    return rx.recv()? else 0

def test_call_t() uses nondet, time:
    a = actor.spawn(A(n=0))
    tx, rx = Channel[int](1)
    r = f\"{a.hold(&rx) else e -> -1}\"
    assert r == \"-1\"
    tx.send(1) else e -> None

def test_recv():
    tx, rx = Channel[int](1)
    v = rx.recv() else 0
    assert v == 0
    tx.send(1) else e -> None

def test_prop(a: int):
    tx, rx = Channel[int](1)
    v = rx.recv() else 0
    assert v == a
    tx.send(1) else e -> None

def test_after():
    assert 1 + 1 == 2
";

const MAIN: &str = "def main() uses io:
    tx, rx = Channel[int](1)
    v = rx.recv() else 0
    print(v)
    tx.send(1) else e -> None
";

/// How long one run may take before it counts as a hang.
const LIMIT: Duration = Duration::from_secs(120);

/// The package with [`TESTS`] as `tests/b.yag`, and [`MAIN`] as `main.yag` beside it.
fn package(name: &str) -> TempDir {
    let dir = TempDir::new(&format!("yan-ub-deadlock-{name}"));
    std::fs::write(dir.join("package.yag"), PACKAGE).unwrap();
    std::fs::create_dir(dir.join("tests")).unwrap();
    std::fs::write(dir.join("tests").join("b.yag"), TESTS).unwrap();
    std::fs::write(dir.join("main.yag"), MAIN).unwrap();
    dir
}

/// `yan args` in `dir`, killed after [`LIMIT`]: the exit code, stdout and stderr.
fn yan(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let mut child = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > LIMIT {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("`yan {}` still ran after {LIMIT:?}", args.join(" "));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let out = child.wait_with_output().unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

#[test]
fn a_deadlocked_test_fails_under_ub_with_the_interpreters_verdict() {
    let dir = package("test");
    let (code, plain, err) = yan(&dir, &["test", "--no-cache"]);
    assert_eq!(code, Some(1), "{plain}{err}");
    for t in ["test_call_t", "test_recv", "test_prop"] {
        assert!(
            plain.contains(&format!(
                "FAIL tests.b.{t} (proposed) failed: panic(deadlock): every task is blocked"
            )),
            "{plain}"
        );
    }
    assert!(plain.ends_with("1 of 4 tests passed\n"), "{plain}");
    let (code, ub, err) = yan(&dir, &["test", "--no-cache", "--ub"]);
    assert_eq!(
        (code, ub.as_str(), err.as_str()),
        (
            Some(1),
            plain
                .replace("repro: yan test --only", "repro: yan test --ub --only")
                .as_str(),
            ""
        )
    );
}

#[test]
fn the_repro_of_a_deadlocked_test_under_ub_fails_the_same_way() {
    let dir = package("only");
    for t in ["test_call_t", "test_prop"] {
        let only = format!("tests.b.{t}");
        let (code, plain, _) = yan(&dir, &["test", "--no-cache", "--only", &only]);
        let (ub_code, ub, err) = yan(&dir, &["test", "--no-cache", "--ub", "--only", &only]);
        assert_eq!((code, ub_code), (Some(1), Some(1)), "{t}: {ub}{err}");
        assert_eq!(
            ub,
            plain.replace("repro: yan test --only", "repro: yan test --ub --only"),
            "{t}: {err}"
        );
    }
}

#[test]
fn fuzzing_a_deadlocking_property_test_under_ub_reports_its_failure() {
    let dir = package("fuzz");
    let (code, out, err) = yan(
        &dir,
        &[
            "test",
            "--no-cache",
            "--fuzz",
            "tests.b.test_prop",
            "--ub",
            "--for",
            "5s",
        ],
    );
    assert_eq!(code, Some(1), "{out}{err}");
    let first = out.lines().next().unwrap_or_default();
    assert!(
        first.starts_with(
            "FAIL tests.b.test_prop (proposed) failed: panic(deadlock): every task is blocked"
        ),
        "{out}{err}"
    );
    assert!(
        first.ends_with("| repro: yan test --ub --only tests.b.test_prop"),
        "{out}"
    );
}

#[test]
fn a_deadlocked_main_under_ub_is_the_same_runtime_panic() {
    let dir = package("run");
    let (code, out, err) = yan(&dir, &["run", "main.yag"]);
    let (ub_code, ub_out, ub_err) = yan(&dir, &["run", "--ub", "main.yag"]);
    assert_eq!((code, ub_code), (Some(101), Some(101)), "{err}{ub_err}");
    assert_eq!((out.as_str(), ub_out.as_str()), ("", ""));
    // `yan run --ub` prints no `at` lines for any panic; the panic line itself agrees.
    assert_eq!(
        err.lines().next(),
        Some("panic(deadlock): every task is blocked")
    );
    assert_eq!(ub_err, "panic(deadlock): every task is blocked\n");
}
