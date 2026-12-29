//! A literal or range pattern's literals are of the scrutinee's type (R1558): a float literal at
//! `f32` is its decimal value rounded once to binary32 (R1383), and an integer range at `f64`
//! holds the floats between its exact bounds (R656). The interpreter and `--opt` compared the
//! binary64 `1.5` with the `f32` `1.5`, and read a range only at an integer scrutinee, so
//! neither matched (#4559). Native code refuses `f32` and a range at a float (E017).

mod common;

use std::process::Command;

const F32_LITERAL: &str = r#"module h

fn pick(let v: f32) -> i64 {
    match v {
        1.5 => { ret 1 }
        _ => { ret 2 }
    }
}

fn main(cap io: Io) -> Unit {
    let n: f32 = 1.5
    let r: i64 = pick(let n)
    let t: Str = std.fmt.show[i64](let r)
    std.io.print(cap io, let t)
    ret ()
}
"#;

const F64_RANGE: &str = r#"module h

fn pick(let v: f64) -> i64 {
    match v {
        0..=3 => { ret 1 }
        _ => { ret 2 }
    }
}

fn show(cap io: Io, let x: i64) -> Unit {
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let n: f64 = 1.0
    let r1: i64 = pick(let n)
    show(cap io, let r1)
    let z: f64 = 0.0
    let nz: f64 = neg_f64(let z)
    let r2: i64 = pick(let nz)
    show(cap io, let r2)
    let nan: f64 = div_f64(let z, let z)
    let r3: i64 = pick(let nan)
    show(cap io, let r3)
    let four: f64 = 4.0
    let r4: i64 = pick(let four)
    show(cap io, let r4)
    ret ()
}
"#;

/// A type parameter's scrutinee takes any pattern (R1558), and meets it at the type it has.
const GENERIC: &str = r#"module h

fn lit[T: Type](let v: T) -> i64 {
    match v {
        1.0000000596046448 => { ret 1 }
        _ => { ret 2 }
    }
}

fn rng[T: Type](let v: T) -> i64 {
    match v {
        0..=3 => { ret 1 }
        _ => { ret 2 }
    }
}

fn show(cap io: Io, let x: i64) -> Unit {
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let up: f32 = 1.0000001
    let r1: i64 = lit[f32](let up)
    show(cap io, let r1)
    let one: f32 = 1.0
    let r2: i64 = lit[f32](let one)
    show(cap io, let r2)
    let three: f32 = 3.0
    let r3: i64 = rng[f32](let three)
    show(cap io, let r3)
    let d: f64 = 2.5
    let r4: i64 = rng[f64](let d)
    show(cap io, let r4)
    ret ()
}
"#;

const ENGINES: [&[&str]; 2] = [&["--backend", "interp"], &["--opt"]];

/// Checks `src` strictly, then runs it on the interpreter and `--opt` and expects `want`.
fn on_engines(name: &str, src: &str, want: &str) {
    let dir = common::TempDir::new(&format!("yan-float-patterns-at-type-{name}"));
    let file = dir.join("m.yir");
    std::fs::write(&file, src).unwrap();
    let check = Command::new(common::yan())
        .args(["check", "--strict"])
        .arg(&file)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&check.stdout);
    assert!(check.status.success(), "check: {text}");
    for flags in ENGINES {
        let out = Command::new(common::yan())
            .arg("run")
            .args(flags)
            .arg(&file)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {err}");
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            want,
            "{flags:?}: {err}"
        );
    }
}

#[test]
fn a_float_literal_pattern_at_f32_is_that_f32() {
    on_engines("f32", F32_LITERAL, "1\n");
}

#[test]
fn an_int_range_pattern_at_f64_holds_the_floats_between_its_bounds() {
    on_engines("range", F64_RANGE, "1\n1\n2\n2\n");
}

#[test]
fn a_type_parameter_scrutinee_meets_a_pattern_at_its_type() {
    on_engines("generic", GENERIC, "1\n2\n1\n1\n");
}
