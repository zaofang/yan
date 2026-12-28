//! A bare name of a variant with fields in a surface pattern tests for that variant, as Yan Core
//! reads it (R1558) and as N25 says of `case B:` (normalized to `case B():`). Both surfaces read
//! it as a binder that caught every value, so `case B:` took `A()`; and `yan view` printed Yan
//! Core's `B => ..` as `case B:` and `B ->`, which then ran the other way (#4526).

mod common;

use std::path::Path;
use std::process::Command;

/// The repro of #4526 in Yan Agent, with the bare name nested in a class pattern and under a
/// guard too.
const YAG: &str = "type S = A() | B(x: int)

type T = P(s: S) | Q()

def top(s: S) -> int:
    match s:
        case B:
            return 1
        case A():
            return 2

def nested(t: T) -> int:
    match t:
        case P(B):
            return 1
        case P(A()):
            return 2
        case Q():
            return 3

def guarded(s: S, k: int) -> int:
    match s:
        case B if k > 0:
            return 1
        case B():
            return 3
        case A():
            return 2

def main() -> None uses io:
    print(str(top(A())))
    print(str(top(B(7))))
    print(str(nested(P(A()))))
    print(str(nested(P(B(1)))))
    print(str(nested(Q())))
    print(str(guarded(A(), 1)))
    print(str(guarded(B(1), 1)))
    print(str(guarded(B(1), 0)))
";

/// The same program in Yan.
const YN: &str = "type S = A() | B(x: int)

type T = P(s: S) | Q()

top(s: S) -> int =
  match s
    B -> 1
    A() -> 2

nested(t: T) -> int =
  match t
    P(B) -> 1
    P(A()) -> 2
    Q() -> 3

guarded(s: S, k: int) -> int =
  match s
    B if k > 0 -> 1
    B() -> 3
    A() -> 2

main() uses io =
  io.print(\"\\(top(A()))\")
  io.print(\"\\(top(B(7)))\")
  io.print(\"\\(nested(P(A())))\")
  io.print(\"\\(nested(P(B(1))))\")
  io.print(\"\\(nested(Q()))\")
  io.print(\"\\(guarded(A(), 1))\")
  io.print(\"\\(guarded(B(1), 1))\")
  io.print(\"\\(guarded(B(1), 0))\")
";

const WANT: &str = "2\n1\n2\n1\n3\n2\n1\n3\n";

/// Yan Core's `B => ..` on a variant with fields, which `yan view` raises to each surface.
const CORE: &str = r#"module m

sum S { A, B { x: i64 } }

fn f(let s: S) -> i64 {
    match s {
        B => {
            ret 1
        }
        A => {
            ret 2
        }
    }
}

fn main(cap io: Io) -> Unit {
    let _t1: i64 = f(let A)
    let _t2: Str = std.fmt.show[i64](let _t1)
    std.io.print(cap io, let _t2)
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

/// Runs `file` on every engine and expects `want` on each.
fn on_every_engine(file: &Path, want: &str) {
    for flags in ENGINES {
        let out = Command::new(common::yan())
            .arg("run")
            .args(flags)
            .arg(file)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {err}");
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            want,
            "{}: {flags:?}: {err}",
            file.display()
        );
    }
}

/// `yan check` output on `file`, which must pass.
fn check(file: &Path) -> String {
    let out = Command::new(common::yan())
        .arg("check")
        .arg(file)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "{}: {text}", file.display());
    text
}

#[test]
fn a_bare_variant_with_fields_tests_for_it_in_yan_agent() {
    let dir = common::TempDir::new("yan-bare-variant-surfaces-yag");
    let file = dir.join("m.yag");
    std::fs::write(&file, YAG).unwrap();
    // N25 reads `case B:` as `case B():`, and the run does so too.
    let notes = check(&file);
    assert!(notes.contains("N25"), "{notes}");
    on_every_engine(&file, WANT);
}

#[test]
fn a_bare_variant_with_fields_tests_for_it_in_yan() {
    let dir = common::TempDir::new("yan-bare-variant-surfaces-yn");
    let file = dir.join("m.yn");
    std::fs::write(&file, YN).unwrap();
    check(&file);
    on_every_engine(&file, WANT);
}

/// The surfaces' coverage reads the bare name as the variant: `case B:` alone leaves `A()`.
#[test]
fn a_bare_variant_with_fields_covers_only_that_variant() {
    let dir = common::TempDir::new("yan-bare-variant-surfaces-cover");
    let file = dir.join("m.yag");
    let src = "type S = A() | B(x: int)

type T = P(s: S) | Q()

def nested(t: T) -> int:
    match t:
        case P(B):
            return 1
        case Q():
            return 3
";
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

/// Yan Core's bare `B` raises to a test in each surface, `case B():` and `B() ->`, and the
/// printed program runs as the Yan Core one does on every engine.
#[test]
fn yan_view_keeps_a_bare_variant_with_fields_a_test() {
    let dir = common::TempDir::new("yan-bare-variant-surfaces-view");
    let core = dir.join("m.yir");
    std::fs::write(&core, CORE).unwrap();
    check(&core);
    on_every_engine(&core, "2\n");
    for (ext, test) in [("yag", "case B():"), ("yn", "B() ->")] {
        let out = Command::new(common::yan())
            .args(["view", "--strict", "--as", ext])
            .arg(&core)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "view --as {ext}: {err}");
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(text.contains(test), "view --as {ext}:\n{text}");
        let file = dir.join(format!("view.{ext}"));
        std::fs::write(&file, &text).unwrap();
        check(&file);
        on_every_engine(&file, "2\n");
    }
}
