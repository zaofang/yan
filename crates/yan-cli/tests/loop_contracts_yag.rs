//! A Yan Agent loop's `invariant` and `decreases` reach Yan Core and are checked at run time on
//! every backend at `check`, and skipped at `release` (8.5, R1454, R1455, #3519).

mod common;

use std::process::Command;

const BACKENDS: [&str; 3] = ["interp", "machine", "cranelift"];

/// The stdout, the first line of stderr and the status of `src` run at `level` on `backend`.
fn run(name: &str, src: &str, level: &str, backend: &str) -> (String, String, Option<i32>) {
    let dir = std::env::temp_dir().join(format!(
        "yan-loop-contracts-{}-{name}-{level}-{backend}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.yag");
    std::fs::write(&file, src).unwrap();
    let r = Command::new(common::yan())
        .args(["run", "--level", level, "--backend", backend])
        .arg(&file)
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    let err = String::from_utf8_lossy(&r.stderr);
    let first = err.lines().next().unwrap_or("").to_owned();
    (
        String::from_utf8_lossy(&r.stdout).into_owned(),
        first,
        r.status.code(),
    )
}

/// `src` panics with `message` at `check` and prints `released` at `release`, on every backend.
fn checked_then_skipped(name: &str, src: &str, message: &str, released: &str) {
    for backend in BACKENDS {
        let (out, err, code) = run(name, src, "check", backend);
        assert_eq!(code, Some(101), "{name} check {backend}: {err}");
        assert_eq!(out, "", "{name} check {backend}");
        assert_eq!(
            err,
            format!("panic(contract): {message}"),
            "{name} {backend}"
        );
        let (out, err, code) = run(name, src, "release", backend);
        assert_eq!(code, Some(0), "{name} release {backend}: {err}");
        assert_eq!(out, released, "{name} release {backend}");
    }
}

#[test]
fn a_while_invariant_is_checked() {
    let src = "pub def main() uses io:
    var i = 0
    while i < 5:
        invariant i < 3
        i = i + 1
    io.print(str(i))
";
    checked_then_skipped("while-invariant", src, "loop invariant failed", "5\n");
}

#[test]
fn a_while_decreases_is_checked() {
    let src = "pub def main() uses io:
    var i = 0
    while i < 5:
        decreases i
        i = i + 1
    io.print(str(i))
";
    checked_then_skipped("while-decreases", src, "decreases measure failed", "5\n");
}

#[test]
fn a_for_invariant_is_checked() {
    let src = "pub def main() uses io:
    var t = 0
    for x in range(5):
        invariant t < 3
        t = t + x
    io.print(str(t))
";
    checked_then_skipped("for-invariant", src, "loop invariant failed", "10\n");
}

#[test]
fn clauses_that_hold_run_clean() {
    let src = "pub def main() uses io:
    var i = 0
    var n = 5
    while i < n:
        invariant i >= 0
        invariant i <= n
        decreases n - i
        i = i + 1
    io.print(str(i))
";
    for backend in BACKENDS {
        assert_eq!(
            run("hold", src, "check", backend),
            ("5\n".into(), String::new(), Some(0)),
            "{backend}"
        );
    }
}

/// `yan check` of `src` in `file` (in a directory of its own, `name`) fails with E017 whose message contains `what`.
fn unsupported(name: &str, file: &str, src: &str, what: &str) {
    let dir = std::env::temp_dir().join(format!(
        "yan-loop-contracts-{}-{name}-{file}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(file);
    std::fs::write(&path, src).unwrap();
    let r = Command::new(common::yan())
        .arg("check")
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    let all = format!(
        "{}{}",
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    );
    assert_ne!(r.status.code(), Some(0), "{all}");
    assert!(
        all.contains("E017") && all.contains(what) && !all.contains("E201"),
        "{all}"
    );
}

#[test]
fn a_for_clause_reading_the_target_is_not_supported_yet() {
    let src = "pub def main() uses io:
    var t = 0
    for x in range(5):
        invariant x < 3
        t = t + 1
    io.print(str(t))
";
    unsupported("for", "main.yag", src, "reads the loop target");
}

/// `for var x in xs` loops over an index, so a clause naming `x` would read an outer `x`.
#[test]
fn a_for_var_clause_reading_the_element_is_not_supported_yet() {
    let src = "main() -> () uses io =
  var x = 100
  var xs = [1, 2, 3]
  for var x in xs
    invariant x < 50
    x += 1
  io.print(str(xs.len()))
";
    unsupported("for-var", "main.yn", src, "reads the loop target");
}

/// A literal compared with a sized integer takes its type, as in any comparison.
#[test]
fn a_literal_takes_the_sized_type() {
    let src = "def f(x: uint8) -> int:
    var i = 0
    while i < 3:
        invariant x >= 0
        invariant x < 4
        i = i + 1
    return i

pub def main() uses io:
    io.print(str(f(4)))
";
    checked_then_skipped("sized", src, "loop invariant failed", "3\n");
}

/// A `var` that shadows a ghost of an ended block is checked, not taken for the ghost.
#[test]
fn a_var_named_as_an_ended_ghost_is_checked() {
    let src = "pub def main() uses io:
    if True:
        ghost x = 0
    var x = 0
    while x < 2:
        invariant x < 1
        x = x + 1
    io.print(str(x))
";
    checked_then_skipped("ghost-shadow", src, "loop invariant failed", "2\n");
}

/// A literal compared with a sized float is not typed as an integer, so it is not out of range.
#[test]
fn a_literal_beside_a_sized_float_is_not_an_integer() {
    let src = "main() -> () uses io =
  let y: f128 = 2.0
  var i = 0
  while i < 3
    invariant y < 18446744073709551616
    i += 1
  io.print(str(i))
";
    unsupported("float", "main.yn", src, "not one comparison");
}
