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
