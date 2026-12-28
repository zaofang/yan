//! An integer literal pattern at a binary float type (R1558, R1560) is the float of its value,
//! as an integer literal bound at that type is (R656), and tests IEEE 754 equality as a float
//! literal pattern does: `0` matches `0.0` and `-0.0`, no literal matches a NaN or an infinity,
//! and a large literal exact as a float matches that float. The interpreter compared the
//! literal's integer with the float by variant, so it never matched (#4549). Native code does
//! not lower a float literal pattern yet and refuses it with E017.

mod common;

use std::process::Command;

const REPRO: &str = r#"module h

fn pick(let v: f64) -> i64 {
    match v {
        1 => { ret 1 }
        _ => { ret 2 }
    }
}

fn main(cap io: Io) -> Unit {
    let n: f64 = 1.0
    let r: i64 = pick(let n)
    let t: Str = std.fmt.show[i64](let r)
    std.io.print(cap io, let t)
    ret ()
}
"#;

/// Edge values at `f64` and `f32`, and a literal over a type parameter at `T = f64`.
const EDGES: &str = r#"module h

fn pick(let v: f64) -> i64 {
    match v {
        1 => { ret 1 }
        0 => { ret 0 }
        -3 => { ret 3 }
        9007199254740992 => { ret 53 }
        170141183460469231731687303715884105728 => { ret 127 }
        -170141183460469231731687303715884105728 => { ret 126 }
        _ => { ret 2 }
    }
}

fn small(let v: f32) -> i64 {
    match v {
        1 => { ret 1 }
        16777216 => { ret 24 }
        _ => { ret 2 }
    }
}

fn any[T: Type](let v: T) -> i64 {
    match v {
        1 => { ret 1 }
        _ => { ret 2 }
    }
}

fn show(cap io: Io, let x: i64) -> Unit {
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let a: f64 = 1.0
    let r1: i64 = pick(let a)
    show(cap io, let r1)
    let z: f64 = 0.0
    let r2: i64 = pick(let z)
    show(cap io, let r2)
    let nz: f64 = neg_f64(let z)
    let r3: i64 = pick(let nz)
    show(cap io, let r3)
    let nan: f64 = div_f64(let z, let z)
    let r4: i64 = pick(let nan)
    show(cap io, let r4)
    let m: f64 = -3.0
    let r5: i64 = pick(let m)
    show(cap io, let r5)
    let half: f64 = 1.5
    let r6: i64 = pick(let half)
    show(cap io, let r6)
    let p53: f64 = 9007199254740992.0
    let r7: i64 = pick(let p53)
    show(cap io, let r7)
    let p127: f64 = 1.7014118346046923e38
    let r8: i64 = pick(let p127)
    show(cap io, let r8)
    let n127: f64 = neg_f64(let p127)
    let r9: i64 = pick(let n127)
    show(cap io, let r9)
    let inf: f64 = div_f64(let a, let z)
    let r10: i64 = pick(let inf)
    show(cap io, let r10)
    let p53b: f64 = 9007199254740994.0
    let r11: i64 = pick(let p53b)
    show(cap io, let r11)
    let s1: f32 = 1.0
    let r12: i64 = small(let s1)
    show(cap io, let r12)
    let s24: f32 = 16777216.0
    let r13: i64 = small(let s24)
    show(cap io, let r13)
    let r14: i64 = any[f64](let a)
    show(cap io, let r14)
    let r15: i64 = any[f64](let half)
    show(cap io, let r15)
    ret ()
}
"#;

const INTERPRETED: [&[&str]; 2] = [&["--backend", "interp"], &["--opt"]];

const NATIVE: [&[&str]; 3] = [
    &["--ub"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
];

/// Checks `src` under `--strict`, then runs it: the interpreter and `--opt` print `want`, and
/// native code prints it too or refuses the program with E017, never another answer.
fn engines_agree(name: &str, src: &str, want: &str) {
    let dir = common::TempDir::new(&format!("yan-int-pat-float-{name}"));
    let file = dir.join("m.yir");
    std::fs::write(&file, src).unwrap();
    let check = Command::new(common::yan())
        .args(["check", "--strict"])
        .arg(&file)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&check.stdout);
    assert!(check.status.success(), "check: {text}");
    assert!(!text.contains(" N"), "check notes: {text}");
    for flags in INTERPRETED.iter().chain(&NATIVE) {
        let out = Command::new(common::yan())
            .arg("run")
            .args(*flags)
            .arg(&file)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        let refused = out.status.code() == Some(1) && err.starts_with("E017 ");
        if NATIVE.contains(flags) && refused {
            continue;
        }
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {err}");
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            want,
            "{flags:?}: {err}"
        );
    }
}

#[test]
fn an_int_literal_pattern_matches_an_equal_f64() {
    engines_agree("repro", REPRO, "1\n");
}

#[test]
fn an_int_literal_pattern_at_a_float_tests_ieee_equality() {
    engines_agree(
        "edges",
        EDGES,
        "1\n0\n0\n2\n3\n2\n53\n127\n126\n2\n2\n1\n24\n1\n2\n",
    );
}
