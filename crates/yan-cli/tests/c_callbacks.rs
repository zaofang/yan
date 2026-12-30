//! Closures passed to a C library (12.5, 12.7, RFC 0240). The library is built here, since libc
//! has no function that keeps a callback and drops its context.
#![cfg(unix)]

mod common;

use std::path::Path;
use std::process::{Command, Output};

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c_callbacks/ffi");

/// Runs `name` on `backend` with the C library in reach.
fn run(name: &str, backend: &str) -> Output {
    static LIB: std::sync::OnceLock<tempfile::TempDir> = std::sync::OnceLock::new();
    let lib = LIB.get_or_init(|| {
        let dir = tempfile::tempdir().unwrap();
        let built = Command::new("cc")
            .args(["-shared", "-fPIC", "-pthread", "-o"])
            .arg(dir.path().join("libyanhooks.so"))
            .arg(Path::new(DIR).join("hooks.c"))
            .status();
        assert!(built.unwrap().success());
        dir
    });
    Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(Path::new(DIR).join(name))
        .env("LD_LIBRARY_PATH", lib.path())
        .env("DYLD_LIBRARY_PATH", lib.path())
        .output()
        .unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn c_calls_closures_alike_on_both_backends() {
    let src = std::fs::read_to_string(Path::new(DIR).join("hooks.yn")).unwrap();
    let want: String = (src.lines().skip_while(|l| *l != "-- stdout:").skip(1))
        .map_while(|l| l.strip_prefix("-- "))
        .flat_map(|l| [l, "\n"])
        .collect();
    for backend in ["interp", "cranelift"] {
        let out = run("hooks.yn", backend);
        assert_eq!(text(&out.stdout), want, "{backend}: {}", text(&out.stderr));
    }
}

#[test]
fn a_panic_in_a_callback_ends_the_program() {
    for backend in ["interp", "cranelift"] {
        let out = run("panics.yn", backend);
        assert_eq!(text(&out.stdout), "before\n", "{backend}");
        let err = text(&out.stderr);
        assert!(err.starts_with("panic(div_zero): "), "{backend}: {err}");
        assert_eq!(out.status.code(), Some(101), "{backend}");
    }
}

/// Native code runs a callback on any thread. The machine has no second thread to run it on and
/// says so.
#[test]
fn c_calls_from_a_thread_it_started() {
    let out = run("thread.yn", "cranelift");
    assert_eq!(
        text(&out.stdout),
        "7 ['one', 'two', 'three']\n",
        "{}",
        text(&out.stderr)
    );
    let err = text(&run("thread.yn", "interp").stderr);
    assert!(
        err.contains("C called back into the program from outside"),
        "{err}"
    );
}
