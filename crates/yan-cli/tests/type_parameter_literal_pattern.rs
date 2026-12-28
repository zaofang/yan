//! A literal pattern over a type-parameter scrutinee (R1558) tests for its value at each
//! instance: where the instance's type is not the literal's (`()` at `T = i64`) no value
//! matches it, and `()` at `T = Unit` matches the one value there is. MIR pattern lowering
//! read such a head as never the same test as itself, so its decision tree recursed until the
//! compiler's stack overflowed on every engine, and `()` at `Unit` was not supported natively
//! (#4545).

mod common;

use std::process::Command;

const REPRO: &str = r#"module h

fn opt[T: Type](let v: T) -> i64 {
    match v {
        () => { ret 1 }
        _ => { ret 2 }
    }
}

fn main(cap io: Io) -> Unit {
    let n: i64 = 5
    let r: i64 = opt[i64](let n)
    let t: Str = std.fmt.show[i64](let r)
    std.io.print(cap io, let t)
    let u: Unit = ()
    let s: i64 = opt[Unit](let u)
    let w: Str = std.fmt.show[i64](let s)
    std.io.print(cap io, let w)
    ret ()
}
"#;

/// Literals of each kind over `T`, repeated, in an or-pattern and in a tuple part, at
/// `T = i64`, `Unit`, `bool` and `Str`.
const PATTERNS: &str = r#"module h

fn mix[T: Type](let v: T) -> i64 {
    match v {
        5 => { ret 5 }
        () => { ret 1 }
        true => { ret 7 }
        'c' => { ret 8 }
        1.5 => { ret 9 }
        "s" => { ret 6 }
        () => { ret 3 }
        _ => { ret 2 }
    }
}

fn either[T: Type](let v: T) -> i64 {
    match v {
        () | 5 => { ret 1 }
        _ => { ret 2 }
    }
}

fn part[T: Type](let v: T) -> i64 {
    let p: Tuple(T, i64) = (v, 1)
    match p {
        ((), 1) => { ret 1 }
        (_, 1) => { ret 3 }
        _ => { ret 2 }
    }
}

fn show(cap io: Io, let x: i64) -> Unit {
    let t: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let t)
    ret ()
}

fn main(cap io: Io) -> Unit {
    let a: i64 = 5
    let r1: i64 = mix[i64](let a)
    show(cap io, let r1)
    let b: i64 = 4
    let r2: i64 = mix[i64](let b)
    show(cap io, let r2)
    let u: Unit = ()
    let r3: i64 = mix[Unit](let u)
    show(cap io, let r3)
    let t: bool = true
    let r4: i64 = mix[bool](let t)
    show(cap io, let r4)
    let f: bool = false
    let r5: i64 = mix[bool](let f)
    show(cap io, let r5)
    let s: Str = "s"
    let r6: i64 = mix[Str](let s)
    show(cap io, let r6)
    let c: i64 = 5
    let r7: i64 = either[i64](let c)
    show(cap io, let r7)
    let d: i64 = 6
    let r8: i64 = either[i64](let d)
    show(cap io, let r8)
    let u2: Unit = ()
    let r9: i64 = either[Unit](let u2)
    show(cap io, let r9)
    let e: i64 = 5
    let r10: i64 = part[i64](let e)
    show(cap io, let r10)
    let u3: Unit = ()
    let r11: i64 = part[Unit](let u3)
    show(cap io, let r11)
    ret ()
}
"#;

/// Yan Agent's `case None:` over a `T` is `()` (#4545).
const AGENT: &str = r#"def opt[T](v: T) -> int:
    match v:
        case None:
            return 1
        case _:
            return 2

def main() uses io:
    io.print(f"{opt(5)}")
"#;

const ENGINES: [&[&str]; 5] = [
    &["--backend", "interp"],
    &["--opt"],
    &["--ub"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
];

/// Runs `src`, written to `m.<ext>`, on every engine and expects `want` on each.
fn on_every_engine(name: &str, ext: &str, src: &str, want: &str) {
    let dir = common::TempDir::new(&format!("yan-tparam-literal-{name}"));
    let file = dir.join(format!("m.{ext}"));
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
fn a_unit_pattern_over_a_type_parameter_tests_for_unit() {
    on_every_engine("repro", "yir", REPRO, "2\n1\n");
}

#[test]
fn literal_patterns_over_a_type_parameter_agree_on_every_engine() {
    on_every_engine(
        "patterns",
        "yir",
        PATTERNS,
        "5\n2\n1\n7\n2\n6\n1\n2\n1\n3\n1\n",
    );
}

#[test]
fn an_agent_none_case_over_a_type_parameter_does_not_match_an_int() {
    on_every_engine("agent", "yag", AGENT, "2\n");
}

/// The MIR of the repro is printed, where the compiler's stack overflowed before.
#[test]
fn the_mir_of_a_unit_pattern_over_a_type_parameter_is_finite() {
    let dir = common::TempDir::new("yan-tparam-literal-mir");
    let file = dir.join("m.yir");
    std::fs::write(&file, REPRO).unwrap();
    let out = Command::new(common::yan())
        .args(["view", "--as", "mir", "--check"])
        .arg(&file)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("\"opt"),
        "{err}"
    );
}
