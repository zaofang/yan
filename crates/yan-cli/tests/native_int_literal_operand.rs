//! An integer literal written as an operand of a float intrinsic, or at a std parameter of type
//! `f64`, is that float in native code (3.4, R656): MIR lowered it as an `i64` constant, so `--ub`
//! and machine code read its integer bits as the float (`eq_f64(1.0, 1)` was `False`) and
//! Cranelift's verifier refused the call (#4558). Each site: an `<op>_f64` operand, in either
//! place, `neg_f64`, `trunc_f64_<int>` at 64 and 128 bits and at `bigint` (#4574), `std.cmp` at
//! `T = f64` with the literal first and with two literals (each exact: one that is not is E201
//! at check, #4560), `total_cmp` and `abs` at `f64`, and a `std.math` and `std.prelude`
//! parameter written `float`.
//! The interpreter refuses these calls on main, so the native engines only.

mod common;

use std::process::Command;

const EQ: &str = r#"module h

fn main(cap io: Io) -> Unit {
    let a: f64 = 1.0
    let b: bool = eq_f64(let a, let 1)
    let t: Str = std.fmt.show[bool](let b)
    std.io.print(cap io, let t)
    ret ()
}
"#;

const OPERANDS: &str = r#"module h

fn main(cap io: Io) -> Unit {
    let x: f64 = 5.0
    let h: f64 = div_f64(let x, let 2)
    let a: f64 = add_f64(let 1, let h)
    let s: Str = std.fmt.show[f64](let a)
    std.io.print(cap io, let s)
    let c: bool = std.cmp.eq[f64](let x, let 1)
    let u: Str = std.fmt.show[bool](let c)
    std.io.print(cap io, let u)
    ret ()
}
"#;

const SITES: &str = r#"module h

fn show(cap io: Io, let v: f64) -> Unit {
    let s: Str = std.fmt.show[f64](let v)
    std.io.print(cap io, let s)
    ret ()
}

fn yes(cap io: Io, let b: bool) -> Unit {
    let s: Str = std.fmt.show[bool](let b)
    std.io.print(cap io, let s)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let x: f64 = 0.5
    let n: f64 = neg_f64(let 3)
    show(cap io, let n)
    let a: f64 = sub_f64(let 3, let x)
    let b: f64 = mul_f64(let a, let 2)
    show(cap io, let b)
    let c: bool = lt_f64(let 1, let b)
    yes(cap io, let c)
    let d: bool = ne_f64(let b, let 5)
    yes(cap io, let d)
    let e: i64 = trunc_f64_i64(let 3)
    let es: Str = std.fmt.show[i64](let e)
    std.io.print(cap io, let es)
    let w: i128 = trunc_f64_i128(let -4)
    let ws: Str = std.fmt.show[i128](let w)
    std.io.print(cap io, let ws)
    let f: bool = std.cmp.eq[f64](let 1, let x)
    yes(cap io, let f)
    let g: bool = std.cmp.lt[f64](let 1, let x)
    yes(cap io, let g)
    let r: bool = std.cmp.eq[f64](let 9007199254740992, let 9007199254740992)
    yes(cap io, let r)
    let o: i64 = std.prelude.total_cmp[f64](let 1, let x)
    let os: Str = std.fmt.show[i64](let o)
    std.io.print(cap io, let os)
    let m: f64 = std.prelude.abs[f64](let -3)
    show(cap io, let m)
    let fl: f64 = std.math.floor(let 3)
    show(cap io, let fl)
    let y: f64 = 7.5
    let fm: f64 = std.math.fmod(let y, let 2)
    show(cap io, let fm)
    let ro: i64 = std.prelude.round(let 6)
    let rs: Str = std.fmt.show[i64](let ro)
    std.io.print(cap io, let rs)
    let i: i64 = std.prelude.int(let 2)
    let is: Str = std.fmt.show[i64](let i)
    std.io.print(cap io, let is)
    ret ()
}
"#;

/// `trunc_f64_bigint`'s operand is an `f64` too, as `intrinsics.toml` types it and the lowering
/// reads it (#4574): before, `--ub` and machine code read the literal's integer bits as the float
/// and printed `0`, and Cranelift's verifier refused the call.
const BIGINT: &str = r#"module h

fn main(cap io: Io) -> Unit {
    let n: bigint = trunc_f64_bigint(let 3)
    let t: Str = std.fmt.show[bigint](let n)
    std.io.print(cap io, let t)
    let m: bigint = trunc_f64_bigint(let -4)
    let u: Str = std.fmt.show[bigint](let m)
    std.io.print(cap io, let u)
    ret ()
}
"#;

const ENGINES: [&[&str]; 3] = [
    &["--ub"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
];

/// Checks `src` strictly, then runs it on each native engine and expects `want` on each.
fn on_engines(name: &str, src: &str, want: &str) {
    let dir = common::TempDir::new(&format!("yan-native-int-literal-operand-{name}"));
    let file = dir.join("m.yir");
    std::fs::write(&file, src).unwrap();
    let check = Command::new(common::yan())
        .args(["check", "--strict"])
        .arg(&file)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&check.stdout);
    assert!(check.status.success() && text.is_empty(), "check: {text}");
    for flags in ENGINES {
        let out = Command::new(common::yan())
            .arg("run")
            .args(flags)
            .arg(&file)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {err}");
        assert_eq!(String::from_utf8(out.stdout).unwrap(), want, "{flags:?}");
    }
}

#[test]
fn eq_f64_of_an_int_literal_is_its_float() {
    on_engines("eq", EQ, "True\n");
}

#[test]
fn f64_operands_and_std_cmp_take_an_int_literal_as_its_float() {
    on_engines("operands", OPERANDS, "3.5\nFalse\n");
}

#[test]
fn every_f64_operand_site_takes_an_int_literal_as_its_float() {
    on_engines(
        "sites",
        SITES,
        "-3.0\n5.0\nTrue\nFalse\n3\n-4\nFalse\nFalse\nTrue\n1\n3.0\n3.0\n1.5\n6\n2\n",
    );
}

#[test]
fn trunc_f64_bigint_takes_an_int_literal_as_its_float() {
    on_engines("bigint", BIGINT, "3\n-4\n");
}
