//! Tests run as native code (R1653, RFC 0128 D6): what a conformance case cannot hold, the JSON
//! record, a process that dies and the same verdicts as the interpreter's on one package.

mod common;

use std::path::Path;
use std::process::Command;

use common::TempDir;

fn yan(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

fn package(name: &str, file: &str, text: &str) -> TempDir {
    let dir = TempDir::new(&format!("yan-native-tests-{name}"));
    let file = dir.join(file);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
    dir
}

/// Each record of `yan test --format json`, by id.
fn records(dir: &Path, backend: &str) -> Vec<serde_json::Value> {
    let args = [
        "--backend",
        backend,
        "test",
        "--no-cache",
        "--format",
        "json",
    ];
    let (_, out, err) = yan(dir, &args);
    serde_json::from_str(&out).unwrap_or_else(|e| panic!("{e}: {out}{err}"))
}

#[test]
fn a_record_is_the_interpreters_but_for_its_backend_and_repro() {
    let dir = package(
        "same",
        "m.yag",
        "def test_note() uses io:\n    print(\"a\")\n    note(3)\n    assert False\n\n\
         def test_rand() uses rand:\n    assert rand.below(1000000) == 5\n\n\
         def test_even(n: int, xs: list[int]):\n    assume(n % 2 == 0)\n    assert n < 10\n\n\
         def test_never(n: int):\n    assume(False)\n\n\
         def test_climb(n: int):\n    if n >= 0 and n < 100000:\n        target(float(n))\n    \
         assert n < 99990 or n >= 100000\n\n\
         def test_str(s: str):\n    assert len(s) < 3\n",
    );
    let (interp, native) = (records(&dir, "interp"), records(&dir, "cranelift"));
    assert_eq!(native.len(), 6);
    for (a, b) in interp.iter().zip(&native) {
        assert_eq!(a.get("backend"), None);
        assert_eq!(b["backend"], "cranelift");
        let id = b["id"].as_str().unwrap();
        let repro = format!("yan --backend cranelift test --only {id}");
        assert_eq!(b["repro"], repro.as_str());
        for key in ["id", "hash", "verdict", "panic", "counterexample", "cached"] {
            assert_eq!(a[key], b[key], "{id}: {key}");
        }
    }
}

#[test]
fn a_process_that_dies_fails_its_test_alone() {
    let dir = package(
        "dies",
        "ub/m.yn",
        "-- safety: none; the write faults on purpose\n\
         test_dead() =\n  let xs = [1]\n  let p = xs.as_ptr()\n  unsafe\n    \
         p.offset(72057594037927936).write(1)\n\n\
         test_alive() =\n  assert 1 + 1 == 2\n",
    );
    let (code, out, err) = yan(&dir, &["--backend", "cranelift", "test"]);
    assert_eq!(code, Some(1), "{out}{err}");
    assert!(
        out.contains("FAIL ub.m.test_dead (proposed) failed: its process ended with signal: 11"),
        "{out}{err}"
    );
    assert!(out.ends_with("1 of 2 tests passed\n"), "{out}{err}");
}

/// C code that leaves, writes to the runner's channel or leaves a process behind costs its own
/// test the verdict, and no other test.
#[test]
fn c_code_of_a_test_ends_no_other_test_and_never_passes_it() {
    let dir = package(
        "c",
        "src/m.yn",
        "test_exit() =\n  let _ = ffi.e.quit(0)\n  assert False\n\n\
         test_exit_case(n: int) =\n  if n > 5\n    let _ = ffi.e.quit(0)\n  assert n < 100\n\n\
         test_discard() =\n  for fd in range(3, 10)\n    let _ = ffi.e.say(wrap_as[i32](fd))\n  \
         assert False\n\n\
         test_junk() =\n  for fd in range(3, 10)\n    let _ = ffi.e.junk(wrap_as[i32](fd))\n  \
         assert False\n\n\
         test_leaves_a_process() =\n  if ffi.e.child() == 0\n    let _ = ffi.e.nap(30)\n\n\
         test_exit_leaves_a_process() =\n  if ffi.e.child() == 0\n    \
         let _ = ffi.e.nap(30)\n  let _ = ffi.e.quit(0)\n\n\
         test_child_returns() =\n  if ffi.e.child() != 0\n    let _ = ffi.e.nap(1)\n    \
         assert False\n\n\
         test_dies_at_exit() =\n  assert ffi.e.abort_at_exit() == 0\n\n\
         test_alive() =\n  assert ffi.e.nap(0) == 0\n",
    );
    std::fs::create_dir(dir.join("ffi")).unwrap();
    std::fs::write(
        dir.join("package.yag"),
        "package: Package = Package(name=\"@t/p\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", \
         capabilities=[\"io\", \"c\"], allow_ffi=[\"@t/p\"])\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("ffi/e.yn"),
        "unsafe extern \"C\" lib c link \"c\"\n  \
         safe exit(code: c_int) -> c_int uses none\n  \
         safe write(fd: c_int, p: CStr, n: c_ulong) -> c_long uses none\n  \
         safe fork() -> c_int uses none\n  \
         safe sleep(n: c_uint) -> c_uint uses none\n  \
         safe dlsym(of: c_ulong, name: CStr) -> c_ulong uses none\n  \
         safe on_exit(f: c_ulong, arg: c_ulong) -> c_int uses none\n\n\
         pkg abort_at_exit() -> i32 = (on_exit(dlsym(0, c\"abort\"), 0))\n\n\
         pkg quit(n: i32) -> i32 = (exit(n))\n\n\
         pkg say(fd: i32) -> i64 = (write(fd, c\"d\", 1))\n\n\
         pkg junk(fd: i32) -> i64 = (write(fd, c\"zzz\", 3))\n\n\
         pkg child() -> i32 = fork()\n\n\
         pkg nap(n: u32) -> u32 = sleep(n)\n",
    )
    .unwrap();
    let start = std::time::Instant::now();
    let (code, out, err) = yan(&dir, &["--backend", "cranelift", "test"]);
    assert_eq!(code, Some(1), "{out}{err}");
    for (test, how) in [
        ("exit", "its process ended with exit status: 0"),
        ("exit_case", "its process ended with exit status: 0"),
        (
            "discard",
            "panic assert: assume(False) outside a property test",
        ),
        (
            "exit_leaves_a_process",
            "its process ended with exit status: 0",
        ),
        ("child_returns", "assert failed at src/m.yn:"),
        ("dies_at_exit", "its process ended with signal: 6"),
        (
            "junk",
            "its process wrote to the channel of the test runner",
        ),
    ] {
        let want = format!("FAIL m.test_{test} (proposed) failed: {how}");
        assert!(out.contains(&want), "{want}: {out}{err}");
    }
    assert!(out.ends_with("2 of 9 tests passed\n"), "{out}{err}");
    assert!(start.elapsed().as_secs() < 25, "waited for a test's child");
}
