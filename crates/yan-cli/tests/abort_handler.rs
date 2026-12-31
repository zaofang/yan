//! The function that `abort` names in `package.yag` runs in place of the report of a panic of a
//! program for platform `freestanding` (17.1, R1617 to R1619, RFC 0251).

mod common;

use std::path::Path;
use std::process::{Command, Output};

const MANIFEST: &str = r#"package: Package = Package(
    name="@test/board",
    version="0.1.0",
    yan="1.x",
    platform="freestanding",
    abort="ffi.board.stop",
    allow_ffi=["@test/board"],
    edition="next",
)
"#;

/// Prints a line of its own for each of the two texts it is given.
const BOARD: &str = r#"unsafe extern "C" lib c link "c"
  safe puts(s: CStr) -> c_int

--- Says what stopped the program.
pkg stop(kind: str, message: str) uses c =
  let _ = puts(if kind == "overflow" then c"overflow" else c"another kind")
  let _ = puts(if message.startswith("4611686018427387904 * 4") then c"by 4" else c"another text")
"#;

fn yan(dir: &Path, args: &[&str]) -> Output {
    let mut c = Command::new(common::yan());
    c.args(args).current_dir(dir).output().unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// The status and the output of a program with this `main.yn`, in the interpreter and native code.
/// The machine has no `puts`; the conformance cases run it with a handler that prints nothing.
fn ends(main: &str, status: i32, stdout: &str) {
    let dir = tempfile::tempdir().unwrap();
    let at = |f: &str| dir.path().join(f);
    std::fs::create_dir(at("src")).unwrap();
    std::fs::create_dir(at("ffi")).unwrap();
    std::fs::write(at("package.yag"), MANIFEST).unwrap();
    std::fs::write(at("ffi/board.yn"), BOARD).unwrap();
    std::fs::write(at("src/main.yn"), main).unwrap();
    for backend in ["interp", "cranelift"] {
        let out = yan(dir.path(), &["run", "--backend", backend, "src/main.yn"]);
        assert_eq!(text(&out.stdout), stdout, "{backend}: {out:?}");
        assert_eq!(text(&out.stderr), "", "{backend}: {out:?}");
        assert_eq!(out.status.code(), Some(status), "{backend}: {out:?}");
    }
}

#[test]
fn a_panic_of_main_calls_the_handler() {
    ends(
        "times(n: int, by: int) -> int = n * by\n\nmain() uses c =\n  assert times(4611686018427387904, 4) == 0\n",
        101,
        "overflow\nby 4\n",
    );
}

#[test]
fn a_panic_of_a_task_calls_the_handler_once() {
    ends(
        "times(n: int, by: int) -> int = n * by\n\nmain() uses c =\n  par\n    let a = times(4611686018427387904, 4)\n    let b = times(4611686018427387904, 4)\n  assert a == b\n",
        101,
        "overflow\nby 4\n",
    );
}

#[test]
fn a_stack_overflow_ends_the_program_without_the_handler() {
    ends(
        "deep(n: int) -> int = if n == -1 then 0 else deep(n + 1) + 1\n\nmain() uses c =\n  assert deep(0) == 0\n",
        101,
        "",
    );
}

#[test]
fn a_function_that_exceeds_its_cost_calls_the_handler() {
    ends(
        "steps(n: int) -> int =\n  cost steps <= 2000\n  var s = 0\n  for i in range(n)\n    s = s + i\n  s\n\nmain() uses c =\n  assert steps(9999) == 36\n",
        101,
        "another kind\nanother text\n",
    );
}

#[test]
fn a_test_that_calls_main_has_no_handler() {
    let dir = tempfile::tempdir().unwrap();
    let at = |f: &str| dir.path().join(f);
    std::fs::create_dir(at("src")).unwrap();
    let manifest = MANIFEST.replace("ffi.board.stop", "board.stop");
    let manifest = manifest.replace("    allow_ffi=[\"@test/board\"],\n", "");
    std::fs::write(at("package.yag"), manifest).unwrap();
    let stop = "--- Stops.\npkg stop(kind: str, message: str) =\n  assert kind != message\n";
    std::fs::write(at("src/board.yn"), stop).unwrap();
    let main = "two() -> int = 2\n\nmain() =\n  assert two() == 2\n\n\
                test_passes() =\n  main()\n  assert two() == 2\n\n\
                test_panics() =\n  main()\n  assert two() == 3\n";
    std::fs::write(at("src/main.yn"), main).unwrap();
    for ub in [&[][..], &["--ub"]] {
        let out = yan(dir.path(), &[&["test", "--no-cache"], ub].concat());
        let report = text(&out.stdout);
        assert!(report.contains("1 of 2 tests passed"), "{ub:?}: {out:?}");
        assert!(report.contains("left is 2, right is 3"), "{ub:?}: {out:?}");
        assert!(!report.contains("leak"), "{ub:?}: {out:?}");
        assert_eq!(out.status.code(), Some(1), "{ub:?}: {out:?}");
    }
}
