//! `list.get` is `Some` of a copy of the element in range and `None` outside it, negative indices
//! included, alike on the interpreter and both native backends (#3651).

mod common;

use std::process::Command;

const PROGRAM: &str = "def main() uses io:
    xs = [1, 2]
    io.print(f\"{xs.get(5) else 0} {xs.get(1) else 0} {xs.get(-1) else 0} {xs.get(0) else 0}\")
    ss = [\"a\", \"bc\"]
    a = ss.get(1) else \"none\"
    b = ss.get(2) else \"none\"
    io.print(f\"{a} {b}\")
    ys: list[int] = []
    io.print(f\"{ys.get(0) else 7}\")
    ls = [[1], [2, 3]]
    l = ls.get(1) else []
    m = ls.get(9) else []
    io.print(f\"{len(l)} {len(m)} {len(ls)}\")
";

const OUT: &str = "0 2 0 1\nbc none\n7\n2 0 2\n";

#[test]
fn get_agrees_on_every_backend_and_leaks_nothing_natively() {
    let dir = common::TempDir::new("yan-list-get");
    let file = dir.join("get.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    let run = |args: &[&str]| {
        Command::new(common::yan())
            .args(args)
            .arg(&file)
            .output()
            .unwrap()
    };
    let interp = run(&["run"]);
    assert_eq!(String::from_utf8_lossy(&interp.stdout), OUT, "{interp:?}");
    for backend in ["cranelift", "machine"] {
        // The machine keeps its own heap, which only `--ub=deny-leaks` checks.
        let mut args = vec!["run", "--backend", backend, "--report-live"];
        if backend == "machine" {
            args.push("--ub=deny-leaks");
        }
        let o = run(&args);
        let err = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.success(), "{backend}: {err}");
        assert_eq!(String::from_utf8_lossy(&o.stdout), OUT, "{backend}: {err}");
        assert!(err.contains("live: 0"), "{backend}: {err}");
    }
}
