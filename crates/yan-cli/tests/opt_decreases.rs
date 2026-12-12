//! Optimized Yan Core (`yan run --opt`) checks a function's `decreases` across the instances
//! monomorphization makes (RFC 0195 D1, R1456): a call to another instance of the same function
//! is checked against that instance's own measure, in the instance's own types, and a measure
//! over a `comptime` value is checked with the value in place. A contract that calls a
//! `comptime` function parameter, which specialization binds in the body, is refused (#3607).

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

// g[B] measures size[B](b) = 1 on entry; its call g[A](a) measures size[A](a) = 5, not smaller.
const SIBLING: &str = "module t.sibling

trait Sz {
    fn sz(let self: Self) -> i64
}

record A { v: i64 }
record B { v: i64 }

impl Sz for A {
    fn sz(let self: A) -> i64 {
        ret 5
    }
}

impl Sz for B {
    fn sz(let self: B) -> i64 {
        ret 1
    }
}

fn size[T: Type is Sz](let x: T) -> i64 {
    let r: i64 = Sz.sz(let x)
    ret r
}

fn g[T: Type is Sz](let x: T, let stop: bool) -> Unit
    decreases size[T](let x)
{
    if stop {
        ret ()
    }
    let a2: A = A { v: 0 }
    g[A](let a2, let true)
    ret ()
}

fn main() -> Unit {
    let b0: B = B { v: 0 }
    g[B](let b0, let false)
    ret ()
}
";

fn case(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/yir/run")
        .join(name)
}

fn run_opt(file: &Path) -> Output {
    Command::new(common::yan())
        .args(["run", "--opt"])
        .arg(file)
        .output()
        .unwrap()
}

#[test]
fn a_call_to_another_instance_is_checked_against_its_own_measure() {
    let out = run_opt(&case("fn_decreases_cross_instance.yir"));
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "ok\n");

    let dir = std::env::temp_dir().join(format!("yan-opt-decreases-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("sibling.yir");
    std::fs::write(&file, SIBLING).unwrap();
    let out = run_opt(&file);
    assert_eq!(out.status.code(), Some(101), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).starts_with("panic(contract)"),
        "{out:?}"
    );
}

#[test]
fn instance_measures_take_their_own_types_and_values() {
    for (name, stdout) in [
        ("fn_decreases_instance_dispatch.yir", "ok\n"),
        ("fn_decreases_generic_const_shadow.yir", "ok\n"),
        ("fn_decreases_comptime_mixed_bool.yir", "3\n"),
        ("fn_decreases_comptime_bool_call.yir", "3\n"),
        ("fn_decreases_comptime_predicate.yir", "3\n"),
        ("fn_decreases_comptime_u64.yir", "ok\n"),
        ("fn_decreases_comptime_generic_u64.yir", "ok\n"),
    ] {
        let out = run_opt(&case(name));
        assert_eq!(out.status.code(), Some(0), "{name}: {out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), stdout, "{name}");
    }
    let out = run_opt(&case("fn_decreases_comptime_param.yir"));
    assert_eq!(out.status.code(), Some(101), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).starts_with("panic(contract)"),
        "{out:?}"
    );
}

#[test]
fn a_contract_calling_a_comptime_function_is_refused() {
    for name in [
        "fn_decreases_comptime_fn_head.yir",
        "fn_decreases_comptime_generic_head.yir",
    ] {
        let out = run_opt(&case(name));
        assert_eq!(out.status.code(), Some(2), "{name}: {out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr)
                .contains("calls its `comptime` function parameter"),
            "{name}: {out:?}"
        );
    }
}
