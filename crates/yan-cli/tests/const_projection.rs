//! A field, element or tuple part of a module constant, and a projection through several of
//! them, reads that part of the constant's value (#4565). On main the interpreter and optimized
//! Yan Core read the whole constant for any projection rooted at one: `R.y` of a record
//! `P { x: 4, y: 5 }` bound `P(x=4, y=5)` at `i64`. Native code refuses a compound constant
//! (E017), so each program here runs on the two engines that take one.

mod common;

use std::process::Command;

/// A record's field, a list's element (by a literal and by a local), a tuple's part, nested
/// projections through a record and a list, and a closure body's read of a constant.
const PROJECTIONS: &str = r#"module t

record P { x: i64, y: i64 }

record Q { p: P, ps: List[P] }

const R: P = P { x: 4, y: 5 }

const XS: List[i64] = [10, 20]

const T: Tuple(i64, Str) = (7, "eight")

const S: Q = Q { p: P { x: 1, y: 2 }, ps: [P { x: 3, y: 4 }, P { x: 5, y: 6 }] }

fn main(cap io: Io) -> Unit {
    let a: i64 = R.y
    let a1: Str = std.fmt.show[i64](let a)
    std.io.print(cap io, let a1)
    let b: i64 = XS[1]
    let b1: Str = std.fmt.show[i64](let b)
    std.io.print(cap io, let b1)
    let i: i64 = 0
    let c: i64 = XS[i]
    let c1: Str = std.fmt.show[i64](let c)
    std.io.print(cap io, let c1)
    let d: Str = copy T._1
    std.io.print(cap io, let d)
    let e: i64 = S.p.y
    let e1: Str = std.fmt.show[i64](let e)
    std.io.print(cap io, let e1)
    let j: i64 = 1
    let f: i64 = S.ps[j].x
    let f1: Str = std.fmt.show[i64](let f)
    std.io.print(cap io, let f1)
    let g: P = S.ps[0]
    let g1: Str = std.fmt.show[P](let g)
    std.io.print(cap io, let g1)
    let h: Fn() -> i64 = fn []() -> i64 {
        let v: i64 = R.x
        ret v
    }
    let k: i64 = h()
    let k1: Str = std.fmt.show[i64](let k)
    std.io.print(cap io, let k1)
    ret ()
}
"#;

/// A local that shadows a constant is read from where it is bound; before then the name is the
/// constant's.
const SHADOWED: &str = r#"module t

record P { x: i64, y: i64 }

const R: P = P { x: 4, y: 5 }

fn main(cap io: Io) -> Unit {
    let a: i64 = R.y
    let a1: Str = std.fmt.show[i64](let a)
    std.io.print(cap io, let a1)
    let R: P = P { x: 1, y: 2 }
    let b: i64 = R.y
    let b1: Str = std.fmt.show[i64](let b)
    std.io.print(cap io, let b1)
    ret ()
}
"#;

fn run(dir: &std::path::Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// `src` checks clean and prints `expected` on the interpreter and on optimized Yan Core.
fn reads(name: &str, src: &str, expected: &str) {
    let dir = common::TempDir::new(name);
    std::fs::write(dir.join("m.yir"), src).unwrap();
    let (code, _, err) = run(&dir, &["check", "--strict", "m.yir"]);
    assert_eq!(code, Some(0), "{err}");
    for args in [&["run", "m.yir"][..], &["run", "--opt", "m.yir"]] {
        let (code, out, err) = run(&dir, args);
        assert_eq!((code, out.as_str()), (Some(0), expected), "{args:?}: {err}");
    }
}

#[test]
fn a_projection_of_a_module_constant_reads_that_part_of_it() {
    reads(
        "yan-const-projection",
        PROJECTIONS,
        "5\n20\n10\neight\n2\n5\nP(x=3, y=4)\n4\n",
    );
}

#[test]
fn a_local_shadowing_a_constant_is_projected_from_where_it_is_bound() {
    reads("yan-const-projection-shadowed", SHADOWED, "5\n2\n");
}
