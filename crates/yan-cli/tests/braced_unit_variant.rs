//! A variant declared with empty braces, `A {}`, has no fields (`bindings::is_unit_variant`), so a
//! bare `A` in a pattern tests for it and binds nothing (R1558), and a bare `A` as a value is it.
//! The interpreter kept its own set of such variants, those declared without braces, so it read
//! `A` in a pattern as a binder that matches every value, and `A` as a value as unbound, while
//! the checker and native code read the variant (#4519).

mod common;

use std::process::Command;

const REPRO: &str = r#"module h

sum S { A {}, B }

fn f(let s: S) -> i64 {
    match s {
        A => { ret 1 }
        B => { ret 2 }
    }
}

fn main(cap io: Io) -> Unit {
    let b: S = B
    let x: i64 = f(let b)
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}
"#;

/// Bare and braced construction, bare patterns at the top, nested in a field, in an
/// or-pattern, in a tuple and in a `let` tuple pattern.
const PATTERNS: &str = r#"module h

sum S { A {}, B }

sum T { P { s: S }, Q {} }

sum U { Only {} }

fn bare(let s: S) -> i64 {
    match s {
        A => { ret 1 }
        B => { ret 2 }
    }
}

fn nested(let t: T) -> i64 {
    match t {
        P { s: A } => { ret 1 }
        P { s: B } => { ret 2 }
        Q => { ret 3 }
    }
}

fn either(let t: T) -> i64 {
    match t {
        Q | P { s: A } => { ret 1 }
        P { s: B } => { ret 2 }
    }
}

fn pair(let p: Tuple(S, i64)) -> i64 {
    match p {
        (A, n) => { ret n }
        (B, n) => { ret 10 }
    }
}

fn whole(let u: Tuple(i64, U)) -> i64 {
    let (n, Only): Tuple(i64, U) = u
    ret n
}

fn show(cap io: Io, let x: i64) -> Unit {
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let b: S = B
    let r1: i64 = bare(let b)
    show(cap io, let r1)
    let a: S = A {}
    let r2: i64 = bare(let a)
    show(cap io, let r2)
    let a2: S = A
    let r3: i64 = bare(let a2)
    show(cap io, let r3)
    let b2: S = B
    let pb: T = P { s: b2 }
    let r4: i64 = nested(let pb)
    show(cap io, let r4)
    let a3: S = A {}
    let pa: T = P { s: a3 }
    let r5: i64 = nested(let pa)
    show(cap io, let r5)
    let q: T = Q {}
    let r6: i64 = nested(let q)
    show(cap io, let r6)
    let b3: S = B
    let pb2: T = P { s: b3 }
    let r7: i64 = either(let pb2)
    show(cap io, let r7)
    let q2: T = Q
    let r8: i64 = either(let q2)
    show(cap io, let r8)
    let b4: S = B
    let p: Tuple(S, i64) = (b4, 5)
    let r9: i64 = pair(let p)
    show(cap io, let r9)
    let a4: S = A
    let p2: Tuple(S, i64) = (a4, 5)
    let r10: i64 = pair(let p2)
    show(cap io, let r10)
    let o: U = Only
    let u: Tuple(i64, U) = (7, o)
    let r11: i64 = whole(let u)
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
    let dir = common::TempDir::new(&format!("yan-braced-unit-variant-{name}"));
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
fn a_bare_braced_variant_pattern_tests_for_it() {
    on_every_engine("repro", REPRO, "2\n");
}

#[test]
fn braced_variants_match_alike_on_every_engine() {
    on_every_engine("patterns", PATTERNS, "2\n1\n1\n2\n1\n3\n2\n1\n10\n5\n7\n");
}
