//! A handler constructor's defaulted parameters are typed where it is called, whether or not the
//! module names the capability elsewhere: `with rand = seeded(1)` on an `ex` line of a function
//! without `uses rand`, or in a body, binds a handler nothing uses, which 7.3 and R210 accept
//! (#3417). Before the fix the default `ChaCha8()` was reported as E200 naming an internal.

mod common;

use std::process::Command;

fn run(name: &str, files: &[(&str, &str)], args: &[&str]) -> (bool, String) {
    let dir = std::env::temp_dir().join(format!(
        "yan-handler-defaults-{}-{name}",
        std::process::id()
    ));
    for (path, src) in files {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, src).unwrap();
    }
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(&dir)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.success(), text)
}

const UNUSED: &str = "def double(n: int) -> int:\n    ex 1 + double(2) == 5 with rand = seeded(1)\n    ex double(4) == 8 with log = log_stderr()\n    ex double(1) == 2 with rand = seeded(1, Pcg64Dxsm())\n    return n * 2\n";

#[test]
fn an_ex_handler_for_an_unused_capability_checks_clean() {
    let (ok, out) = run(
        "ex",
        &[("m.yag", UNUSED)],
        &["check", "--format", "line", "m.yag"],
    );
    assert!(ok, "{out}");
    assert!(
        !out.contains("ChaCha8") && !out.contains("InfoLevel"),
        "{out}"
    );
}

#[test]
fn an_ex_handler_for_an_unused_capability_runs_as_a_no_op() {
    let pkg = "package: Package = Package(name=\"@t/handler_defaults\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\")\n";
    for backend in ["interp", "cranelift"] {
        let (ok, out) = run(
            &format!("test-{backend}"),
            &[("package.yag", pkg), ("src/m.yag", UNUSED)],
            &["test", "--no-cache", "--backend", backend],
        );
        assert!(ok, "{backend}: {out}");
        assert!(out.contains("3 of 3 tests passed"), "{backend}: {out}");
    }
}

#[test]
fn a_body_handler_needs_no_capability_named_elsewhere() {
    let src = "def double(n: int) -> int:\n    with rand = seeded(1):\n        x = n * 2\n    with log = log_stdout():\n        y = x\n    return y\n\npub def main() uses io:\n    print(double(21))\n";
    let (ok, out) = run("body", &[("m.yag", src)], &["run", "m.yag"]);
    assert!(ok, "{out}");
    assert_eq!(out.trim(), "42", "{out}");
}

#[test]
fn a_handler_of_another_capability_is_still_e201() {
    let src = "def double(n: int) -> int:\n    ex double(2) == 4 with rand = log_stderr()\n    return n * 2\n";
    let (ok, out) = run(
        "wrong",
        &[("m.yag", src)],
        &["check", "--format", "line", "m.yag"],
    );
    assert!(!ok, "{out}");
    assert!(out.starts_with("E201 m.yag:2:8"), "{out}");
}
