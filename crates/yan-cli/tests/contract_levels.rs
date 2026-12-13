//! The build mode decides which contracts run (8.5), on every backend: `check` runs them all,
//! `release` runs `requires` and skips `ensures`, `invariant` and `decreases` (#3596). A failed
//! clause says which kind it is.

mod common;

use std::process::Command;

const BACKENDS: [&str; 3] = ["interp", "machine", "cranelift"];

/// The stdout, stderr and status of `src` run at `level` on each backend.
fn run(name: &str, src: &str, level: &str) -> Vec<(String, String, Option<i32>)> {
    let dir = std::env::temp_dir().join(format!(
        "yan-contract-levels-{}-{name}-{level}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.yir");
    std::fs::write(&file, src).unwrap();
    let out = BACKENDS
        .iter()
        .map(|backend| {
            let r = Command::new(common::yan())
                .args(["run", "--level", level, "--backend", backend])
                .arg(&file)
                .output()
                .unwrap();
            (
                String::from_utf8_lossy(&r.stdout).into_owned(),
                String::from_utf8_lossy(&r.stderr).into_owned(),
                r.status.code(),
            )
        })
        .collect();
    std::fs::remove_dir_all(dir).unwrap();
    out
}

fn panics(name: &str, src: &str, level: &str, stdout: &str, message: &str) {
    for ((out, err, code), backend) in run(name, src, level).into_iter().zip(BACKENDS) {
        assert_eq!(code, Some(101), "{name} {level} {backend}: {err}");
        assert_eq!(out, stdout, "{name} {level} {backend}");
        let first = err.lines().next().unwrap_or("");
        assert_eq!(first, format!("panic(contract): {message}"), "{backend}");
    }
}

fn prints(name: &str, src: &str, level: &str, stdout: &str) {
    for ((out, err, code), backend) in run(name, src, level).into_iter().zip(BACKENDS) {
        assert_eq!(code, Some(0), "{name} {level} {backend}: {err}");
        assert_eq!(out, stdout, "{name} {level} {backend}");
    }
}

/// `f` with a `requires`, an `ensures` that 3 breaks and a second `requires` that 7 breaks.
const CLAUSES: &str = r#"module t
fn f(let n: i64) -> i64
    requires ge_i64(let n, let 0)
    ensures gt_i64(let out, let 100)
    requires lt_i64(let n, let 5)
{
    ret n
}
fn main(cap io: Io) -> Unit {
    let a: i64 = f(let 3)
    let s: Str = std.fmt.show[i64](let a)
    std.io.print(cap io, let s)
    let b: i64 = f(let 7)
    ret ()
}"#;

/// A loop whose `invariant` fails when `i` reaches 3.
const INVARIANT: &str = r#"module t
fn main(cap io: Io) -> Unit {
    var i: i64 = 0
    loop 'l invariant lt_i64(let i, let 3) {
        let done: bool = ge_i64(let i, let 5)
        if done {
            break 'l
        }
        i = add_checked_i64(let i, let 1)
    }
    let s: Str = std.fmt.show[i64](let i)
    std.io.print(cap io, let s)
    ret ()
}"#;

/// A loop whose `decreases` grows at the first edge back.
const LOOP_MEASURE: &str = r#"module t
fn main(cap io: Io) -> Unit {
    var i: i64 = 0
    loop 'l decreases i {
        let done: bool = ge_i64(let i, let 5)
        if done {
            break 'l
        }
        i = add_checked_i64(let i, let 1)
    }
    let s: Str = std.fmt.show[i64](let i)
    std.io.print(cap io, let s)
    ret ()
}"#;

/// A recursive function whose `decreases` does not fall at the call.
const CALL_MEASURE: &str = r#"module t
fn up(let n: i64) -> i64
    decreases n
{
    let done: bool = ge_i64(let n, let 3)
    if done {
        ret n
    }
    let m: i64 = add_checked_i64(let n, let 1)
    let r: i64 = up(let m)
    ret r
}
fn main(cap io: Io) -> Unit {
    let r: i64 = up(let 0)
    let s: Str = std.fmt.show[i64](let r)
    std.io.print(cap io, let s)
    ret ()
}"#;

#[test]
fn check_level_names_the_kind_of_the_failed_clause() {
    panics("clauses", CLAUSES, "check", "", "postcondition failed");
    panics("invariant", INVARIANT, "check", "", "loop invariant failed");
    panics(
        "loop",
        LOOP_MEASURE,
        "check",
        "",
        "decreases measure failed",
    );
    panics(
        "call",
        CALL_MEASURE,
        "check",
        "",
        "decreases measure failed",
    );
}

#[test]
fn release_runs_requires_and_skips_ensures_invariant_and_decreases() {
    panics("clauses", CLAUSES, "release", "3\n", "precondition failed");
    prints("invariant", INVARIANT, "release", "5\n");
    prints("loop", LOOP_MEASURE, "release", "5\n");
    prints("call", CALL_MEASURE, "release", "3\n");
}

/// `f`'s `ensures` fails, and `main` writes through a pointer, so `yan run` picks the machine.
const RAW: &str = r#"module raw
fn f(let n: i64) -> i64
    ensures gt_i64(let out, let 100)
{
    ret n
}
fn main(cap io: Io) -> Unit {
    var x: i64 = 3
    let p: Ptr[i64] = std.ptr.of[i64](inout x)
    unsafe {
        let a: i64 = f(let x)
        std.ptr.write[i64](let p, let a)
    }
    let s: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let s)
    ret ()
}"#;

/// `yan run` with `extra` on `src`, written as `ffi/raw.yir` under a fresh directory.
fn run_default(name: &str, src: &str, extra: &[&str]) -> std::process::Output {
    let dir =
        std::env::temp_dir().join(format!("yan-contract-levels-{}-{name}", std::process::id()));
    std::fs::create_dir_all(dir.join("ffi")).unwrap();
    let file = dir.join("ffi").join("raw.yir");
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .arg("run")
        .args(extra)
        .arg(&file)
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    out
}

#[test]
fn a_program_routed_to_the_machine_runs_in_the_selected_mode() {
    let check = run_default("raw-check", RAW, &["--level", "check"]);
    assert_eq!(check.status.code(), Some(101));
    let err = String::from_utf8_lossy(&check.stderr);
    assert_eq!(
        err.lines().next(),
        Some("panic(contract): postcondition failed")
    );
    let release = run_default("raw-release", RAW, &["--level", "release"]);
    assert_eq!(release.status.code(), Some(0), "{release:?}");
    assert_eq!(String::from_utf8_lossy(&release.stdout), "3\n");
}

#[test]
fn recording_at_release_is_refused() {
    let dir = std::env::temp_dir().join(format!("yan-contract-levels-{}-rec", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let trace = dir.join("t.trace");
    let file = dir.join("main.yir");
    std::fs::write(&file, CLAUSES).unwrap();
    let out = Command::new(common::yan())
        .args(["run", "--level", "release", "--record"])
        .arg(&trace)
        .arg(&file)
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert_ne!(out.status.code(), Some(0));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("`--record` at `--level release`"),
        "{out:?}"
    );
    assert!(out.stdout.is_empty());
}
