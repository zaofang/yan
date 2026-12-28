//! A spelling mark on an argument of a call that a `with` statement lowers is read by raise
//! (#2860). `with timeout(60 * s)` lowers to a deadline of `time.monotonic() + 60 * s`, and
//! `60 * s` to `Duration.seconds(60)`: the inserted `time.monotonic()` call and its capability
//! argument share the span of `60 * s`, as do the `Duration.seconds` call and its one argument.
//! The `Positional` mark of that argument landed on the capability argument, which raise never
//! reads, so `yan view --as yag --strict` stopped with E279. The mark now joins only a value or
//! place argument.

mod common;

use std::path::Path;
use std::process::Command;

/// A `timeout` and a `shield` scope, each opened on a unit product, and a log span opened by a
/// `with` binding. `log.debug("open")` lowers to `log.event(cap log, DebugLevel(), "open", [])`,
/// whose inserted arguments share the call's span, so its message's `Positional` mark met the
/// capability argument first too.
const SRC: &str = r#"def inner() -> bool fail Timeout uses time:
    with timeout(60 * s):
        return scope.current().is_draining()

def held() -> int fail Cancelled | Timeout | ShieldTimeout uses time, shield:
    with shield(1 * s):
        time.sleep(1 * ms)?
        return 1

def load(path: str) -> None uses log:
    with log = log.span("load", file=path):
        log.debug("open")
        log.info("parsed", rows=3)

pub def main() uses io, time, shield:
    inside = inner() else e -> True
    io.print(f"draining {inside}")
    io.print(f"held {held() else e -> 0}")
    with log = log_stdout():
        load("a.csv")
"#;

const OUT: &str = "draining False\nheld 1\nlevel=debug msg=open span=load file=a.csv\nlevel=info msg=parsed span=load file=a.csv rows=3\n";

fn yan_in(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.success(), text(out.stdout), text(out.stderr))
}

fn ok_in(dir: &Path, args: &[&str]) -> String {
    let (ok, out, err) = yan_in(dir, args);
    assert!(ok, "{args:?}: {err}");
    out
}

/// The timeout scope alone, whose strict raise also elaborates back to the module's items. The
/// shield and log forms raise to text that does not load yet, which is not this mark's matter.
const TIMEOUT: &str = r#"def inner() -> bool fail Timeout uses time:
    with timeout(60 * s):
        return scope.current().is_draining()

pub def main() uses io, time:
    inside = inner() else e -> True
    io.print(f"draining {inside}")
"#;

#[test]
fn with_handler_argument_marks_are_read_by_raise() {
    let dir = common::TempDir::new("yan-with-handler-marks");
    std::fs::write(dir.join("m.yag"), SRC).unwrap();
    let (ok, _, err) = yan_in(&dir, &["view", "--as", "yag", "--strict", "m.yag"]);
    assert!(ok && !err.contains("E279"), "{err}");
    std::fs::write(dir.join("t.yag"), TIMEOUT).unwrap();
    let raised = ok_in(&dir, &["view", "--as", "yag", "--strict", "t.yag"]);
    std::fs::write(dir.join("r.yag"), &raised).unwrap();
    let hashes = |f: &str| {
        ok_in(&dir, &["hash", f])
            .lines()
            .map(|l| l.split('\t').take(2).collect::<Vec<_>>().join("\t"))
            .collect::<Vec<_>>()
    };
    assert_eq!(hashes("t.yag"), hashes("r.yag"), "{raised}");
}

#[test]
fn with_handler_scopes_run_alike_on_the_interpreter_and_native_code() {
    let dir = common::TempDir::new("yan-with-handler-run");
    std::fs::write(dir.join("m.yag"), SRC).unwrap();
    for backend in ["interp", "cranelift"] {
        assert_eq!(
            ok_in(&dir, &["run", "--backend", backend, "m.yag"]),
            OUT,
            "{backend}"
        );
    }
}
