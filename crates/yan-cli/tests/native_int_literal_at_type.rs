//! An integer literal at a std parameter over a type parameter takes the type the call names
//! (3.4, R656) in native code, as in the interpreter: MIR typed it `int` wherever an arm lowered
//! it by itself, so `std.cmp.eq[i128](let 12, let a)` compared an `i64` with one word of `a`,
//! `std.cmp.lt[u64]` of two literals compared them signed and `abs[i128](let -3)` wrote `3` into
//! the high word (#4567). `abs` and `float` of a bound fixed-width integer other than `int` are
//! covered too: native code refused `abs` and `float[i128]` and converted a `u64` signed. Each
//! program runs on the interpreter, `--opt`, `--ub`, machine code and Cranelift, which all agree.

mod common;

use std::process::Command;

const CMP: &str = r#"module h

fn yes(cap io: Io, let b: bool) -> Unit {
    let s: Str = std.fmt.show[bool](let b)
    std.io.print(cap io, let s)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let a: i128 = 12
    let e: bool = std.cmp.eq[i128](let 12, let a)
    yes(cap io, let e)
    let w: u128 = 300000000000000000000000000000000000000
    let n: bool = std.cmp.ne[u128](let 12, let w)
    yes(cap io, let n)
    let l: bool = std.cmp.lt[i128](let 1, let a)
    yes(cap io, let l)
    let g: bool = std.cmp.lt[u128](let 1, let w)
    yes(cap io, let g)
    let u: bool = std.cmp.lt[u64](let 1, let 18446744073709551000)
    yes(cap io, let u)
    let b: u8 = 200
    let q: bool = std.cmp.eq[u8](let 200, let b)
    yes(cap io, let q)
    let five: i128 = 5
    let o: i64 = std.prelude.total_cmp[i128](let 1, let five)
    let os: Str = std.fmt.show[i64](let o)
    std.io.print(cap io, let os)
    let p: i64 = std.prelude.total_cmp[u64](let 1, let 18446744073709551000)
    let ps: Str = std.fmt.show[i64](let p)
    std.io.print(cap io, let ps)
    ret ()
}
"#;

const ABS_FLOAT: &str = r#"module h

fn show(cap io: Io, let x: f64) -> Unit {
    let s: Str = std.fmt.show[f64](let x)
    std.io.print(cap io, let s)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let a: i128 = std.prelude.abs[i128](let -3)
    let at: Str = std.fmt.show[i128](let a)
    std.io.print(cap io, let at)
    let d: i128 = -12
    let d2: i128 = std.prelude.abs[i128](let d)
    let dt: Str = std.fmt.show[i128](let d2)
    std.io.print(cap io, let dt)
    let b: i32 = -40000
    let b2: i32 = std.prelude.abs[i32](let b)
    let bt: Str = std.fmt.show[i32](let b2)
    std.io.print(cap io, let bt)
    let c: u16 = std.prelude.abs[u16](let 65000)
    let ct: Str = std.fmt.show[u16](let c)
    std.io.print(cap io, let ct)
    let g: i64 = std.prelude.abs[i64](let -9)
    let gt: Str = std.fmt.show[i64](let g)
    std.io.print(cap io, let gt)
    let f1: f64 = std.prelude.float[u64](let 18446744073709551615)
    show(cap io, let f1)
    let big: u64 = 18446744073709551000
    let f2: f64 = std.prelude.float[u64](let big)
    show(cap io, let f2)
    let f3: f64 = std.prelude.float[i128](let -5)
    show(cap io, let f3)
    let s: i8 = -3
    let f4: f64 = std.prelude.float[i8](let s)
    show(cap io, let f4)
    let f5: f64 = std.prelude.float[i64](let 9007199254740993)
    show(cap io, let f5)
    ret ()
}
"#;

/// `abs` at a type wider than `int` or unsigned beyond it: the magnitude at that type (#4571).
const ABS_WIDE: &str = r#"module h

fn main(cap io: Io) -> Unit {
    let x: i128 = -100000000000000000000
    let a: i128 = std.prelude.abs[i128](let x)
    let at: Str = std.fmt.show[i128](let a)
    std.io.print(cap io, let at)
    let y: i128 = -170141183460469231731687303715884105727
    let b: i128 = std.prelude.abs[i128](let y)
    let bt: Str = std.fmt.show[i128](let b)
    std.io.print(cap io, let bt)
    let c: u64 = std.prelude.abs[u64](let 18446744073709551615)
    let ct: Str = std.fmt.show[u64](let c)
    std.io.print(cap io, let ct)
    let d: u128 = std.prelude.abs[u128](let 340282366920938463463374607431768211455)
    let dt: Str = std.fmt.show[u128](let d)
    std.io.print(cap io, let dt)
    let e: i8 = std.prelude.abs[i8](let -127)
    let et: Str = std.fmt.show[i8](let e)
    std.io.print(cap io, let et)
    ret ()
}
"#;

/// `abs` of the minimum of signed type `t`, written `min`, which has no magnitude in `t`.
fn abs_of_min(t: &str, min: &str) -> String {
    format!(
        "module h\n\nfn main(cap io: Io) -> Unit {{\n    let x: {t} = {min}\n    \
         let a: {t} = std.prelude.abs[{t}](let x)\n    let s: Str = std.fmt.show[{t}](let a)\n    \
         std.io.print(cap io, let s)\n    ret ()\n}}\n"
    )
}

const ENGINES: [&[&str]; 5] = [
    &[],
    &["--opt"],
    &["--ub"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
];

/// Checks `src` strictly, then runs it on each engine and expects `want` on stdout and exit
/// status `code` from each.
fn on_engines(name: &str, src: &str, want: &str, code: i32) {
    let dir = common::TempDir::new(&format!("yan-native-int-literal-at-type-{name}"));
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
        assert_eq!(out.status.code(), Some(code), "{flags:?}: {err}");
        assert_eq!(String::from_utf8(out.stdout).unwrap(), want, "{flags:?}");
        if code != 0 {
            assert!(err.contains("panic(overflow)"), "{flags:?}: {err}");
        }
    }
}

#[test]
fn a_literal_at_a_type_parameter_compares_at_that_type() {
    on_engines(
        "cmp",
        CMP,
        "True\nTrue\nTrue\nTrue\nTrue\nTrue\n-1\n-1\n",
        0,
    );
}

#[test]
fn abs_and_float_take_every_fixed_width_integer() {
    on_engines(
        "abs-float",
        ABS_FLOAT,
        "3\n12\n40000\n65000\n9\n1.8446744073709552e+19\n1.8446744073709552e+19\n-5.0\n-3.0\n\
         9007199254740992.0\n",
        0,
    );
}

#[test]
fn abs_is_the_magnitude_at_its_type() {
    on_engines(
        "abs-wide",
        ABS_WIDE,
        "100000000000000000000\n170141183460469231731687303715884105727\n18446744073709551615\n\
         340282366920938463463374607431768211455\n127\n",
        0,
    );
}

#[test]
fn abs_of_a_signed_minimum_panics_overflow() {
    // #4571: the interpreter and `--opt` gave 128 for `abs[i8](-128)`.
    for (t, min) in [
        ("i8", i128::from(i8::MIN)),
        ("i16", i16::MIN.into()),
        ("i32", i32::MIN.into()),
        ("i64", i64::MIN.into()),
        ("i128", i128::MIN),
    ] {
        on_engines(
            &format!("abs-min-{t}"),
            &abs_of_min(t, &min.to_string()),
            "",
            101,
        );
    }
}
