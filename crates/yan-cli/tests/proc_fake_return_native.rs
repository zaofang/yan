//! A `return` inside `with proc = fake_proc(..)` runs on native code and the checked machine as
//! on the interpreter: the handler's `Output` type is declared though the program never names it
//! (17.3, R691, #4068).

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
