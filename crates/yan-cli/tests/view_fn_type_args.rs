//! `yan view --as yn` prints `list[Callable[[str], None]]` as `List[(str) -> ()]` and
//! `dict[str, Callable[[int], int]]` as `Map[str, (int) -> int]`, which 15.2 reads back
//! (`targ = type`, R374, R464). The lexer read every `[...]` as a grid, so the spaced `(` of the
//! unit result or the second argument was SPLPAREN and the printed Yan was E100, which broke the
//! view round-trip law (R564, #4317). The printed Yan now checks and runs as the source does,
//! on the interpreter and on Cranelift.

mod common;

use std::process::{Command, Output};

const PROGRAM: &str = "def run_all(xs: list[Callable[[str], None]], s: str) -> None:
    for f in xs:
        f(s)

def compose(fs: list[Callable[[int], int]], x: int) -> int:
    acc = x
    for f in fs:
        acc = f(acc)
    return acc

def table() -> dict[str, Callable[[int], int]]:
    d: dict[str, Callable[[int], int]] = {}
    d[\"double\"] = lambda v: v * 2
    d[\"inc\"] = lambda v: v + 1
    return d

def main() -> None uses io:
    hs: list[Callable[[str], None]] = [lambda s: None, lambda s: None]
    run_all(hs, \"x\")
    print(len(hs))
    print(compose([lambda v: v + 1, lambda v: v * 10], 4))
    t = table()
    print(t[\"double\"](21))
    print(t[\"inc\"](41))
";

fn yan(args: &[&str], file: &std::path::Path) -> Output {
    Command::new(common::yan())
        .args(args)
        .arg(file)
        .output()
        .unwrap()
}

#[test]
fn function_type_arguments_view_as_yan_that_checks_and_runs() {
    let dir = common::TempDir::new("yan-view-fn-type-args");
    let yag = dir.join("m.yag");
    std::fs::write(&yag, PROGRAM).unwrap();
    let view = yan(&["view", "--as", "yn"], &yag);
    let err = String::from_utf8_lossy(&view.stderr);
    assert!(view.status.success(), "{err}");
    let text = String::from_utf8_lossy(&view.stdout).into_owned();
    for t in [
        "xs: List[(str) -> ()]",
        "-> Map[str, (int) -> int]",
        "let hs: List[(str) -> ()]",
    ] {
        assert!(text.contains(t), "{t}:\n{text}");
    }
    let yn = dir.join("m.yn");
    std::fs::write(&yn, &text).unwrap();
    let check = yan(&["check"], &yn);
    let err = String::from_utf8_lossy(&check.stderr);
    assert!(check.status.success(), "{err}\n{text}");
    assert!(!err.contains("E100"), "{err}");
    for file in [&yag, &yn] {
        for backend in ["interp", "cranelift"] {
            let o = yan(&["run", "--backend", backend], file);
            let err = String::from_utf8_lossy(&o.stderr);
            assert!(o.status.success(), "{} {backend}: {err}", file.display());
            assert_eq!(
                String::from_utf8_lossy(&o.stdout),
                "2\n50\n42\n42\n",
                "{} {backend}: {err}",
                file.display()
            );
        }
    }
}
