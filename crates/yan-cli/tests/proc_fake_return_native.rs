//! A `return` inside `with proc = fake_proc(..)` runs on native code and the checked machine as
//! on the interpreter: the handler's `Output` type is declared though the program never names it
//! (17.3, R691, #4068), and an early exit from the body drops the handler.

mod common;

use std::process::Command;

#[test]
fn fake_proc_return_from_the_with_body_runs_on_every_backend() {
    let dir = std::env::temp_dir().join(format!("yan-proc-return-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("m.yag"),
        "def f() -> int uses io:\n    with proc = fake_proc({}):\n        return 1\n    return 0\n\n\
         pub def main() uses io:\n    io.print(f\"{f()}\")\n",
    )
    .unwrap();
    let run = |backend: &str| {
        let out = Command::new(common::yan())
            .args(["run", "--backend", backend, "m.yag"])
            .current_dir(&dir)
            .output()
            .unwrap();
        (
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let reference = run("interp");
    assert_eq!(reference.0, "1\n", "{}", reference.1);
    for backend in ["cranelift", "machine"] {
        let (out, err) = run(backend);
        assert_eq!(out, reference.0, "{backend}: {err}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A `return`, `break`, `continue` or `?` out of the body drops the `fake_proc` dict the `with`
/// owns: the checked machine reports no leak (#4068 item 2).
#[test]
fn fake_proc_exits_from_the_with_body_drop_the_handler() {
    let dir = std::env::temp_dir().join(format!("yan-proc-exits-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("m.yag"),
        "def f(n: int) -> int uses io:\n    with proc = fake_proc({}):\n        if n > 0:\n            \
         return 1\n    return 0\n\n\
         def g() -> int uses io:\n    total = 0\n    for i in range(3):\n        \
         with proc = fake_proc({}):\n            if i == 1:\n                continue\n            \
         if i == 2:\n                break\n            total += 1\n    return total\n\n\
         def h() -> int fail ProcError uses io:\n    with proc = fake_proc({}):\n        \
         out = proc.run(Command(\"git\"))?\n        return 2\n    return 0\n\n\
         pub def main() uses io:\n    io.print(f\"{f(1)} {f(0)} {g()}\")\n    \
         io.print(f\"{h() else e -> 9}\")\n",
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(common::yan())
            .args(args)
            .current_dir(&dir)
            .output()
            .unwrap();
        (
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let (out, err) = run(&["run", "m.yag"]);
    assert_eq!(out, "1 0 1\n9\n", "{err}");
    for backend in ["cranelift", "machine"] {
        let (o, e) = run(&["run", "--backend", backend, "m.yag"]);
        assert_eq!(o, out, "{backend}: {e}");
    }
    let (o, e) = run(&["run", "--ub", "m.yag"]);
    assert_eq!(o, out, "{e}");
    assert!(!e.contains("W862"), "{e}");
    std::fs::remove_dir_all(&dir).unwrap();
}
