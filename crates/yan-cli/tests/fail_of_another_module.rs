//! A `fail` in a package's module of that module's own record or variant is of its function's
//! declared fail type (8.1, R1111), and reaches the caller in another module. The interpreter
//! compared the record's name with its module's path before it (`lib.Refused`) and panicked
//! `contract`, where native code passed the failure up (#4728).

mod common;

use std::process::Command;

const MANIFEST: &str = "package: Package = Package(name=\"@t/p\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\", capabilities=[\"io\"])\n";

const LIB: &str = "\
pkg type Refused = { pkg line: int }

pkg type Bad = Low(n: int) | High(n: int)

pkg record(n: int) -> int fail Refused uses none =
  if n == 0
    fail Refused(line: 2)
  n

pkg passed(n: int) -> int fail Refused uses none = record(n)? + 1

pkg variant(n: int) -> int fail Bad uses none =
  if n == 0
    fail Low(n: 3)
  n
";

const MAIN: &str = "\
pub main() uses io =
  io.print(\"\\(line(0)) \\(line(4)) \\(number(0)) \\(number(5))\")

line(n: int) -> int uses none =
  let v = lib.passed(n) else e ->
    return e.line
  v

number(n: int) -> int uses none =
  let v = lib.variant(n) else e ->
    return code(e)
  v

code(e: lib.Bad) -> int uses none =
  match e
    lib.Low(k) -> k
    lib.High(k) -> -k
";

#[test]
fn a_failure_of_the_modules_own_type_reaches_another_module() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("src")).unwrap();
    for (rel, text) in [
        ("package.yag", MANIFEST),
        ("src/lib.yn", LIB),
        ("src/main.yn", MAIN),
    ] {
        std::fs::write(dir.path().join(rel), text).unwrap();
    }
    let yan = |args: &[&str]| {
        Command::new(common::yan())
            .args(args)
            .current_dir(dir.path())
            .output()
            .unwrap()
    };
    let built = yan(&["build", "src/main.yn", "-o", "p"]);
    assert!(built.status.success(), "{built:?}");
    let native = Command::new(dir.path().join("p")).output().unwrap();
    for out in [
        native,
        yan(&["run", "src/main.yn"]),
        yan(&["run", "--ub", "src/main.yn"]),
    ] {
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "2 5 3 5\n",
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
