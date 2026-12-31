//! `use m as a` names everything of `m` by `a` (15.2), a sum's constructors too (#4738).

mod common;

use std::process::Command;

const MANIFEST: &str = "package: Package = Package(name=\"@t/p\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\", capabilities=[\"io\"])\n";

const OPS: &str = "\
pkg type Op = Up() | Down(n: int)

pkg twice(n: int) -> int uses none = n * 2
";

const MAIN: &str = "\
use ops as o

pub main() uses io =
  io.print(\"\\(o.twice(2)) \\(step(o.Up())) \\(step(o.Down(n: 3)))\")

step(x: o.Op) -> int uses none =
  match x
    o.Up() -> 1
    o.Down(n) -> -n
";

#[test]
fn an_alias_reaches_constructors() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("src")).unwrap();
    for (rel, text) in [
        ("package.yag", MANIFEST),
        ("src/ops.yn", OPS),
        ("src/main.yn", MAIN),
    ] {
        std::fs::write(dir.path().join(rel), text).unwrap();
    }
    let out = Command::new(common::yan())
        .args(["run", "src/main.yn"])
        .current_dir(dir.path())
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "4 1 -3\n",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
