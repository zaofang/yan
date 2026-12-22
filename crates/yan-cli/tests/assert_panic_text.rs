//! A failing `assert` panics with the same message on every backend (R885, #3087 item 1): its
//! line, and when the asserted bool was bound by a comparison both sides. A number shows as
//! `repr` shows it inside a container and any other side as its type name, except that a local
//! debug run (`yan run` at level `check`, `yan test`) shows an escaped excerpt of a text side, cut
//! at 64 chars (8.3, #4078). Native code printed a bare `assertion failed`.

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

/// A short text side shows whole in a local debug run, quoted as `repr` quotes it.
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
/// call, as the comparison itself takes it, and a sum shows only its type name (R796). Native
/// code refused the `assert` (`unbound name`).
#[test]
fn bare_variant_sides_are_shown_on_every_backend() {
    let src = "type Color = Red | Blue

pub def main() uses io:
    assert Color.Red != Color.Blue
    io.print(\"a\")
    assert Color.Red == Color.Blue
    io.print(\"b\")
";
    let want = "panic(assert): line 6: left is Color, right is Color";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("variants.yag", src, backend),
            ("a\n".to_owned(), Some(want.to_owned()), Some(101)),
            "{backend}"
        );
    }
}

/// A `Ptr` side shows its type name on every backend, never its address (R796, #4078): the
/// interpreter showed `Ptr(0x8)` and native code left the message without sides.
#[test]
fn a_pointer_side_shows_its_type_name() {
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
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            run_src("ptrs.yir", src, backend),
            (
                "a\n".to_owned(),
                Some("panic(assert): line 10: left is Ptr[i64], right is Ptr[i64]".to_owned()),
                Some(101)
            ),
            "{backend}"
        );
    }
}

/// `check(a, b)` asserting `a == b` on two sides of type `ty`, called with `x` and `y`.
fn sides(ty: &str, x: &str, y: &str) -> String {
    format!(
        "def check(a: {ty}, b: {ty}) -> int:
    assert a == b
    return 1

pub def main() uses io:
    r = check({x}, {y})
    io.print(f\"{{r}}\")
"
    )
}

/// The `panic(...)` line of `src` run as `name` with `args` before the file.
fn panic_line(name: &str, src: &str, args: &[&str]) -> String {
    let dir = std::env::temp_dir().join(format!(
        "yan-assert-{}-{}",
        name.replace('.', "-"),
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(name);
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .args(args)
        .arg(&file)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(101), "{args:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    stderr
        .lines()
        .find(|l| l.starts_with("panic("))
        .unwrap_or_else(|| panic!("no panic line: {stderr}"))
        .to_owned()
}

/// A text side longer than the bound is cut at 64 chars and names its length (8.3, #4078).
#[test]
fn a_long_text_side_is_cut_at_64_chars() {
    let src = sides("str", "\"x\" * 100", "\"y\"");
    let want = format!(
        "panic(assert): line 2: left is '{}'... (100 chars), right is 'y'",
        "x".repeat(64)
    );
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            panic_line("long.yag", &src, &["run", "--backend", backend]),
            want,
            "{backend}"
        );
    }
}

/// Control characters and bidirectional controls in a text side print as escapes, never raw, so
/// a panic line cannot move the cursor, colour the terminal or reorder itself (8.3, R1444).
#[test]
fn a_text_side_escapes_control_characters() {
    let src = sides("str", "\"a\\tb\\n\\u{1b}[31mred\\u{202e}\"", "\"ab\"");
    let want = "panic(assert): line 2: left is 'a\\tb\\n\\u{1b}[31mred\\u{202e}', right is 'ab'";
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            panic_line("ctrl.yag", &src, &["run", "--backend", backend]),
            want,
            "{backend}"
        );
    }
}

/// A collection side shows its type name in every run (R796).
#[test]
fn a_list_side_shows_its_type_name() {
    let src = sides("list[int]", "[1, 2]", "[1, 3]");
    for backend in ["interp", "cranelift", "machine"] {
        assert_eq!(
            panic_line("list.yag", &src, &["run", "--backend", backend]),
            "panic(assert): line 2: left is List[i64], right is List[i64]",
            "{backend}"
        );
    }
}

/// Outside a local debug run a text side shows its type name only: at `--level release`, and in
/// an executable `yan build` wrote, which runs wherever it is copied (8.3, #4078).
#[test]
fn a_text_side_outside_a_local_debug_run_shows_its_type_name() {
    let src = sides("str", "\"bob\"", "\"al\\\"ice\"");
    let want = "panic(assert): line 2: left is Str, right is Str";
    assert_eq!(
        panic_line("release.yag", &src, &["run", "--level", "release"]),
        want
    );
    let dir = std::env::temp_dir().join(format!("yan-assert-exe-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (file, exe) = (dir.join("exe.yag"), dir.join("exe"));
    std::fs::write(&file, &src).unwrap();
    let built = Command::new(common::yan())
        .args(["build", "-o"])
        .arg(&exe)
        .arg(&file)
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");
    let out = Command::new(&exe).output().unwrap();
    assert_eq!(out.status.code(), Some(101));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains(&format!("{want}\n")),
        "{out:?}"
    );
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
