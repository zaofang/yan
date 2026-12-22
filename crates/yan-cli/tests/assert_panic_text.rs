//! A failing `assert` panics with the same message on every backend (R885, #3087 item 1): its
//! line, and when the asserted bool was bound by a comparison both sides as `repr` shows them
//! inside a container. Native code printed a bare `assertion failed`.

mod common;

use std::path::PathBuf;
use std::process::Command;

const PROGRAM: &str = "def check(name: str, n: float) -> int:
    assert name == \"al\\\"ice\"
    assert n > 1.0
    return 1

pub def main() uses io:
    io.print(\"a\")
    r = check(\"al\\\"ice\", 0.5)
    io.print(f\"{r}\")
";

fn file() -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-assert-panic-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("assert.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    file
}

/// The `panic(...)` line of a run on `backend`, with its stdout and exit status.
fn run(backend: &str) -> (String, String, Option<i32>) {
    let out = Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(file())
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let panic = stderr
        .lines()
        .find(|l| l.starts_with("panic("))
        .unwrap_or_else(|| panic!("no panic line on {backend}: {stderr}"))
        .to_owned();
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        panic,
        out.status.code(),
    )
}

#[test]
fn assert_names_the_line_and_both_sides_on_every_backend() {
    let want = "panic(assert): line 3: left is 0.5, right is 1.0";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run(backend),
            ("a\n".to_owned(), want.to_owned(), Some(101)),
            "{backend}"
        );
    }
}

#[test]
fn a_text_side_is_quoted_as_repr_on_native_backends() {
    let text = PROGRAM.replace("check(\"al\\\"ice\", 0.5)", "check(\"bob\", 2.0)");
    let dir = std::env::temp_dir().join(format!("yan-assert-text-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("assert.yag");
    std::fs::write(&file, text).unwrap();
    for backend in ["interp", "cranelift", "machine"] {
        let out = Command::new(common::yan())
            .args(["run", "--backend", backend])
            .arg(&file)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("panic(assert): line 2: left is 'bob', right is 'al\"ice'\n"),
            "{backend}: {stderr}"
        );
        assert_eq!(out.status.code(), Some(101), "{backend}");
    }
}

/// `name` holding `src` under a fresh directory, run on `backend`: its stdout, the `panic(...)`
/// line if any, and the exit status.
fn run_src(name: &str, src: &str, backend: &str) -> (String, Option<String>, Option<i32>) {
    let dir = std::env::temp_dir().join(format!(
        "yan-assert-{}-{}",
        name.replace('.', "-"),
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(&file)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let panic = stderr
        .lines()
        .find(|l| l.starts_with("panic("))
        .map(str::to_owned);
    assert!(
        panic.is_some() || out.status.success(),
        "{backend}: {stderr}"
    );
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        panic,
        out.status.code(),
    )
}

/// Both sides are bare variants (`std.cmp.ne[Color](let Red, let Blue)`): the type comes from the
/// call, as the comparison itself takes it. Native code refused the `assert` (`unbound name`).
#[test]
fn bare_variant_sides_are_shown_on_every_backend() {
    let src = "type Color = Red | Blue

pub def main() uses io:
    assert Color.Red != Color.Blue
    io.print(\"a\")
    assert Color.Red == Color.Blue
    io.print(\"b\")
";
    let want = "panic(assert): line 6: left is Red(), right is Blue()";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("variants.yag", src, backend),
            ("a\n".to_owned(), Some(want.to_owned()), Some(101)),
            "{backend}"
        );
    }
}

/// `Ptr` sides show as the interpreter shows them, `Ptr(0x8)` (#4079). Native `show` had no
/// `Ptr` lowering, so Cranelift and the machine printed the line alone. No other side native `show`
/// refuses (a channel end, an actor handle, ...) has a native `==` or order, so the message without sides
/// has no program left to reach it.
#[test]
fn ptr_sides_are_shown_on_every_backend() {
    let src = "module ptrs
fn main(cap io: Io) -> Unit {
    let p: Ptr[i64] = std.ptr.without_provenance[i64](let 8)
    let q: Ptr[i64] = std.ptr.without_provenance[i64](let 16)
    let same: bool = std.cmp.eq[Ptr[i64]](let p, let p)
    assert same
    let s: Str = \"a\"
    std.io.print(cap io, let s)
    let c: bool = std.cmp.eq[Ptr[i64]](let p, let q)
    assert c
    ret ()
}
";
    let want = "panic(assert): line 10: left is Ptr(0x8), right is Ptr(0x10)";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("ptrs.yir", src, backend),
            ("a\n".to_owned(), Some(want.to_owned()), Some(101)),
            "{backend}"
        );
    }
}

/// `assume(False)` outside a property test names itself on every backend (#4077): native code
/// printed the generic `assertion failed`.
#[test]
fn assume_false_outside_a_property_test_names_itself_on_every_backend() {
    let src = "import std.test

pub def main() uses io:
    test.assume(1 < 2)
    io.print(\"a\")
    test.assume(len(\"ab\") > 3)
    io.print(\"b\")
";
    let want = "panic(assert): assume(False) outside a property test";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("assume.yag", src, backend),
            ("a\n".to_owned(), Some(want.to_owned()), Some(101)),
            "{backend}"
        );
    }
}
