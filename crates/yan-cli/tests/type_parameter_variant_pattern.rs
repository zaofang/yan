//! A bare variant name in a pattern over a type parameter's scrutinee tests for that variant at
//! every instance (R1558, decision #4525): it matches the variant where the instance's type has
//! it and no value where it does not. The interpreter tested for the variant, while native code
//! looked the name up among the variants of the instance's type and, finding none, bound it as a
//! catch-all, so `g[i64]` took the arm the interpreter skipped (#4520).

mod common;

use std::process::Command;

/// The issue's program: no arm fits `5`, which is `unreachable` (R1338).
const NO_ARM: &str = r#"module h

sum S { A, B }

fn g[T: Type](let x: T) -> i64 {
    match x {
        A => { ret 1 }
    }
}

fn main(cap io: Io) -> Unit {
    let n: i64 = g[i64](let 5)
    let t: Str = std.fmt.show[i64](let n)
    std.io.print(cap io, let t)
    ret ()
}
"#;

/// The issue's second program: `None` matches no `i64`, so the wildcard arm runs.
const WILDCARD: &str = r#"module h

sum S { A, B { x: i64 } }

fn g[T: Type](let v: T) -> i64 {
    match v {
        None => { ret 1 }
        _ => { ret 2 }
    }
}

fn main(cap io: Io) -> Unit {
    let n: i64 = 5
    let r: i64 = g[i64](let n)
    let t: Str = std.fmt.show[i64](let r)
    std.io.print(cap io, let t)
    ret ()
}
"#;

/// Bare and braced variants at the top of an arm, in a tuple part and in an or-pattern, over
/// instances whose type has the variant, a sum without it, `i64`, a record and `Str`.
const PATTERNS: &str = r#"module h

sum S { A, B { x: i64 } }

sum U { A2, C { y: i64 } }

record R { v: i64 }

fn bare[T: Type](let v: T) -> i64 {
    match v {
        A => { ret 1 }
        B => { ret 2 }
        _ => { ret 3 }
    }
}

fn braced[T: Type](let v: T) -> i64 {
    match v {
        Some { value: _ } => { ret 1 }
        None => { ret 2 }
        _ => { ret 3 }
    }
}

fn nested[T: Type](let p: Tuple(T, i64)) -> i64 {
    match p {
        (None, n) => { ret n }
        (_, n) => { ret 100 }
    }
}

fn either[T: Type](let v: T) -> i64 {
    match v {
        A | None => { ret 1 }
        _ => { ret 2 }
    }
}

fn show(cap io: Io, let x: i64) -> Unit {
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let a: S = A
    let r1: i64 = bare[S](let a)
    show(cap io, let r1)
    let b: S = B { x: 1 }
    let r2: i64 = bare[S](let b)
    show(cap io, let r2)
    let ub: U = C { y: 1 }
    let r3: i64 = bare[U](let ub)
    show(cap io, let r3)
    let ua: U = A2
    let r4: i64 = bare[U](let ua)
    show(cap io, let r4)
    let r5: i64 = bare[i64](let 5)
    show(cap io, let r5)
    let rr: R = R { v: 1 }
    let r6: i64 = bare[R](let rr)
    show(cap io, let r6)
    let o: Option[i64] = None
    let r7: i64 = braced[Option[i64]](let o)
    show(cap io, let r7)
    let o2: Option[i64] = Some { value: 3 }
    let r8: i64 = braced[Option[i64]](let o2)
    show(cap io, let r8)
    let r9: i64 = braced[i64](let 4)
    show(cap io, let r9)
    let rr2: R = R { v: 1 }
    let r10: i64 = braced[R](let rr2)
    show(cap io, let r10)
    let s1: Str = "s"
    let r11: i64 = braced[Str](let s1)
    show(cap io, let r11)
    let p1: Tuple(i64, i64) = (1, 7)
    let r12: i64 = nested[i64](let p1)
    show(cap io, let r12)
    let o3: Option[i64] = None
    let p2: Tuple(Option[i64], i64) = (o3, 7)
    let r13: i64 = nested[Option[i64]](let p2)
    show(cap io, let r13)
    let r14: i64 = either[i64](let 1)
    show(cap io, let r14)
    let a5: S = A
    let r15: i64 = either[S](let a5)
    show(cap io, let r15)
    let o4: Option[i64] = None
    let r16: i64 = either[Option[i64]](let o4)
    show(cap io, let r16)
    ret ()
}
"#;

/// A bare variant as a `let` tuple part over a type parameter: it matches at `One` and fails
/// at `i64`.
const LET_PART: &str = r#"module h

sum One { A1 }

fn part[T: Type](let p: Tuple(T, i64)) -> i64 {
    let (A1, x): Tuple(T, i64) = p
    ret x
}

fn show(cap io: Io, let x: i64) -> Unit {
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let a: One = A1
    let p: Tuple(One, i64) = (a, 4)
    let r1: i64 = part[One](let p)
    show(cap io, let r1)
    let q: Tuple(i64, i64) = (1, 5)
    let r2: i64 = part[i64](let q)
    show(cap io, let r2)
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

/// Runs `src` on every engine and expects `want` on stdout and exit status `code` on each,
/// with an `unreachable` panic when it is 101.
fn on_every_engine(name: &str, src: &str, want: &str, code: i32) {
    let dir = common::TempDir::new(&format!("yan-tparam-variant-{name}"));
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
        assert_eq!(out.status.code(), Some(code), "{flags:?}: {err}");
        if code == 101 {
            assert!(err.starts_with("panic(unreachable)"), "{flags:?}: {err}");
        }
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            want,
            "{flags:?}: {err}"
        );
    }
}

#[test]
fn a_bare_variant_no_instance_has_fits_no_arm() {
    on_every_engine("no-arm", NO_ARM, "", 101);
}

#[test]
fn a_bare_variant_the_instance_lacks_leaves_the_wildcard() {
    on_every_engine("wildcard", WILDCARD, "2\n", 0);
}

#[test]
fn bare_and_braced_variants_over_a_type_parameter_match_alike() {
    on_every_engine(
        "patterns",
        PATTERNS,
        "1\n2\n3\n3\n3\n3\n2\n1\n3\n3\n3\n100\n7\n2\n1\n1\n",
        0,
    );
}

#[test]
fn a_bare_variant_let_part_over_a_type_parameter_tests() {
    on_every_engine("let-part", LET_PART, "4\n", 101);
}

/// Coverage reads a bare variant as its braced form too: over a type parameter's part it is a
/// test, not a wildcard, so that part is not checked (R1545), bare or braced alike. Read as a
/// wildcard, the bare `None` made the match report `(_, B)` where `Some { .. }` reported nothing.
#[test]
fn coverage_reads_a_bare_variant_over_a_type_parameter_as_braced() {
    let src = |head: &str| {
        format!(
            "module h\n\nsum S {{ A, B }}\n\nfn g[T: Type](let p: Tuple(T, S)) -> i64 {{\n    \
             match p {{\n        ({head}, A) => {{ ret 1 }}\n    }}\n}}\n\nfn main(cap io: Io) \
             -> Unit {{\n    ret ()\n}}\n"
        )
    };
    let dir = common::TempDir::new("yan-tparam-variant-cover");
    let mut texts = Vec::new();
    for (k, head) in ["None", "Some { .. }"].into_iter().enumerate() {
        let file = dir.join(format!("m{k}.yir"));
        std::fs::write(&file, src(head)).unwrap();
        let out = Command::new(common::yan())
            .args(["check", "--strict"])
            .arg(&file)
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        assert!(out.status.success(), "{head}: {text}");
        texts.push(text);
    }
    assert_eq!(texts[0], texts[1]);
}
