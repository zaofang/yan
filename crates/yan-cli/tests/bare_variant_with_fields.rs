//! A bare name in a pattern that names a variant with fields tests for that variant, as one of a
//! variant without fields does (R1558): `B` there is `B { .. }`. The interpreter, `--opt`,
//! ownership, the item hash and `unshadow` read it as a binder that matches every value, from a
//! set of the variants without fields, while the checker's coverage and native code read the
//! variant, so `yan check` accepted a program the engines ran differently (#4522).

mod common;

use std::process::Command;

const REPRO: &str = r#"module h

sum S { A, B { x: i64 } }

fn f(let s: S) -> i64 {
    match s {
        B => { ret 1 }
        A => { ret 2 }
    }
}

fn main(cap io: Io) -> Unit {
    let b: S = A
    let x: i64 = f(let b)
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}
"#;

/// Bare names of a variant with fields at the top of an arm, nested in a field, in an
/// or-pattern, in a tuple, and a std one (`Some`), against values of each variant.
const PATTERNS: &str = r#"module h

sum S { A, B { x: i64 } }

sum T { P { s: S }, Q }

fn top(let s: S) -> i64 {
    match s {
        B => { ret 1 }
        A => { ret 2 }
    }
}

fn nested(let t: T) -> i64 {
    match t {
        P { s: B } => { ret 1 }
        P { s: A } => { ret 2 }
        Q => { ret 3 }
    }
}

fn either(let t: T) -> i64 {
    match t {
        Q | P { s: B } => { ret 1 }
        P { s: A } => { ret 2 }
    }
}

fn pair(let p: Tuple(S, i64)) -> i64 {
    match p {
        (B, n) => { ret n }
        (A, n) => { ret 10 }
    }
}

fn opt(let o: Option[i64]) -> i64 {
    match o {
        Some => { ret 1 }
        None => { ret 2 }
    }
}

fn show(cap io: Io, let x: i64) -> Unit {
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let a: S = A
    let r1: i64 = top(let a)
    show(cap io, let r1)
    let b: S = B { x: 7 }
    let r2: i64 = top(let b)
    show(cap io, let r2)
    let a2: S = A
    let pa: T = P { s: a2 }
    let r3: i64 = nested(let pa)
    show(cap io, let r3)
    let b2: S = B { x: 1 }
    let pb: T = P { s: b2 }
    let r4: i64 = nested(let pb)
    show(cap io, let r4)
    let q: T = Q
    let r5: i64 = nested(let q)
    show(cap io, let r5)
    let a3: S = A
    let pa2: T = P { s: a3 }
    let r6: i64 = either(let pa2)
    show(cap io, let r6)
    let b3: S = B { x: 2 }
    let pb2: T = P { s: b3 }
    let r7: i64 = either(let pb2)
    show(cap io, let r7)
    let a4: S = A
    let p1: Tuple(S, i64) = (a4, 5)
    let r8: i64 = pair(let p1)
    show(cap io, let r8)
    let b4: S = B { x: 3 }
    let p2: Tuple(S, i64) = (b4, 5)
    let r9: i64 = pair(let p2)
    show(cap io, let r9)
    let n: Option[i64] = None
    let r10: i64 = opt(let n)
    show(cap io, let r10)
    let s1: Option[i64] = Some { value: 4 }
    let r11: i64 = opt(let s1)
    show(cap io, let r11)
    ret ()
}
"#;

const ENGINES: [&[&str]; 5] = [
    &["--backend", "interp"],
    &["--opt"],
    &["--ub"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
];

/// Runs `src` on every engine and expects `want` on each.
fn on_every_engine(name: &str, src: &str, want: &str) {
    let dir = common::TempDir::new(&format!("yan-bare-variant-fields-{name}"));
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
fn a_bare_variant_with_fields_tests_for_it() {
    on_every_engine("repro", REPRO, "2\n");
}

#[test]
fn bare_variants_with_fields_match_alike_on_every_engine() {
    on_every_engine("patterns", PATTERNS, "2\n1\n2\n1\n3\n2\n1\n10\n5\n2\n1\n");
}

/// Coverage reads the bare name as the variant too: an arm `B` alone leaves `A` unhandled.
#[test]
fn a_bare_variant_with_fields_covers_only_that_variant() {
    let src = REPRO.replace("        A => { ret 2 }\n", "");
    let dir = common::TempDir::new("yan-bare-variant-fields-cover");
    let file = dir.join("m.yir");
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .arg("check")
        .arg(&file)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("E503"), "{text}");
}
