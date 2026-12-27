//! A class or trait is declared by a type name (13.2 `TYPENAME`), which 13.1 shapes as
//! PascalCase, so a name that does not start with a capital is E100 at the declaration, as Yan's
//! reader already reports `type u128 = ...` (#4190). Every built-in type that Yan Agent, Yan
//! Core or Yan spells in lowercase is such a name. The Yan Agent parser respells those names in
//! a type before name resolution (`uint128` is `u128`), so a module's own `class uint128` could
//! be built but every `uint128` written as a type was the built-in: `E201 expected uint128,
//! found uint128` and `E203 uint128 has no field v`, and `class i128` was E200 in a type. A
//! built-in type word is a keyword at the start of a type (R460) and the scalars have no module
//! path by which a shadowed one could be reached (R1274), so the declaration is what is refused.
//! The built-in `int128` and `uint128`, and a module's own PascalCase `Uint128`, work as before.

mod common;

use std::process::{Command, Output};

const ENGINES: [&[&str]; 4] = [
    &["--backend", "interp"],
    &["--backend", "machine"],
    &["--backend", "cranelift", "--report-live"],
    &["--ub"],
];

/// The run's output, its diagnostics naming the file `m.yag` wherever it was written.
fn run(name: &str, flags: &[&str], src: &str) -> Output {
    let tag: String = flags
        .concat()
        .chars()
        .filter(char::is_ascii_alphanumeric)
        .collect();
    // Per process, so concurrent test runs never share a file.
    let dir = common::TempDir::new(&format!("yan-built-in-name-{name}-{tag}"));
    let file = dir.join("m.yag");
    std::fs::write(&file, src).unwrap();
    let mut out = Command::new(common::yan())
        .arg("run")
        .args(flags)
        .arg(&file)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr).replace(&*file.to_string_lossy(), "m.yag");
    out.stderr = err.into_bytes();
    out
}

/// Runs `src` on every engine and checks each refuses it with the interpreter's diagnostics,
/// which hold `want`.
fn refused(name: &str, src: &str, want: &str) {
    let interp = run(name, ENGINES[0], src);
    let first = String::from_utf8_lossy(&interp.stderr).into_owned();
    assert!(!interp.status.success(), "{name}: accepted");
    assert!(first.contains(want), "{name}: {first}");
    for flags in &ENGINES[1..] {
        let out = run(name, flags, src);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{name} {flags:?}: accepted");
        // `--report-live` reports that nothing ran and so nothing leaked.
        let err = if flags.contains(&"--report-live") {
            err.strip_suffix("live: 0\n")
                .unwrap_or_else(|| panic!("{name}: {err}"))
        } else {
            &err
        };
        assert_eq!(err, first, "{name} {flags:?}");
        assert!(out.stdout.is_empty(), "{name} {flags:?}");
    }
}

/// Runs `src` on every engine and checks each prints `want`.
fn agree(name: &str, src: &str, want: &str) {
    for flags in ENGINES {
        let out = run(name, flags, src);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{name} {flags:?}: {err}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            want,
            "{name} {flags:?}: {err}"
        );
        if flags.contains(&"--report-live") {
            assert!(err.contains("live: 0"), "{name}: {err}");
        }
    }
}

/// The issue's repro, for a built-in name `n`.
fn repro(n: &str) -> String {
    format!(
        "class {n}:
    v: int

def get(x: {n}) -> int:
    return x.v

pub def main() uses io:
    a = {n}(v=3)
    io.print(f\"{{get(a)}} {{a}}\")
"
    )
}

fn built_in_message(n: &str, what: &str) -> String {
    format!(
        "E100 m.yag:1:{col} `{n}` unexpected `{n}`; expected a type name: `{n}` spells a \
         built-in type, and a {what} is named in PascalCase (13.1)",
        col = what.len() + 2
    )
}

#[test]
fn issue_repros_are_e100_at_the_class_on_every_engine() {
    for n in ["uint128", "int128", "i128", "u128"] {
        let src = repro(n);
        refused(n, &src, &built_in_message(n, "class"));
        let out = run(n, ENGINES[0], &src);
        let err = String::from_utf8_lossy(&out.stderr);
        let lines: Vec<&str> = err.lines().collect();
        // At the declaration, and no E201 or E203 at the uses. A Yan Core spelling in a Yan
        // Agent type stays E200 there, as it is in a module that declares nothing.
        match n {
            "uint128" | "int128" => assert_eq!(lines.len(), 1, "{n}: {err}"),
            _ => assert_eq!(
                lines[1..],
                [format!("E200 m.yag:4:12 `{n}` cannot find type `{n}`").as_str()],
                "{n}: {err}"
            ),
        }
    }
}

/// Every lowercase spelling of a built-in type in the 16.3 table, on any surface, the names
/// Yan Agent reads besides (`int64`, `float64`, arbitrary widths) and the 13.2 type words the
/// table leaves out (`bool`, `char`, `tuple`).
#[test]
fn every_lowercase_built_in_type_name_is_e100_at_the_class() {
    let mut names: Vec<&str> = yan_names::TYPES
        .iter()
        .flat_map(|r| [r.yag, r.yir, r.yn])
        .filter(|n| n.starts_with(|c: char| c.is_ascii_lowercase()))
        .collect();
    names.extend([
        "int64", "float64", "bool", "char", "tuple", "uint3", "int12", "uint63", "i7", "u9",
    ]);
    names.sort_unstable();
    names.dedup();
    assert!(names.len() > 50, "{names:?}");
    for n in names {
        let src = format!(
            "class {n}:
    v: int

pub def main() uses io:
    io.print(\"ok\")
"
        );
        refused(n, &src, &built_in_message(n, "class"));
    }
}

#[test]
fn a_lowercase_trait_or_other_class_name_is_e100() {
    let src = "trait uint8:
    def f(self: Self) -> int: ...

pub def main() uses io:
    io.print(\"ok\")
";
    refused("trait", src, &built_in_message("uint8", "trait"));
    let src = "class point:
    x: int

pub def main() uses io:
    io.print(\"ok\")
";
    refused(
        "point",
        src,
        "E100 m.yag:1:7 `point` unexpected `point`; expected a type name",
    );
}

/// The built-in `int128` and `uint128` in a module that declares no type of its own.
const STD: &str = "def big(x: uint128) -> uint128:
    return x * x

def neg(x: int128) -> int128:
    return -x

pub def main() uses io:
    a: uint128 = 18446744073709551616
    b: int128 = 170141183460469231731687303715884105727
    io.print(f\"{big(a - 1)} {neg(b)} {a > 5} {[neg(3), neg(-4)]}\")
";

const STD_OUT: &str =
    "340282366920938463426481119284349108225 -170141183460469231731687303715884105727 True [-3, 4]
";

/// A module's own `Uint128`, a type name, beside the built-in `uint128`.
const OWN: &str = "class Uint128:
    v: uint128

def own(u: Uint128) -> uint128:
    return u.v + 1

pub def main() uses io:
    a: uint128 = 18446744073709551616
    io.print(f\"{own(Uint128(v=a))} {Uint128(v=a)}\")
";

const OWN_OUT: &str = "18446744073709551617 Uint128(v=18446744073709551616)
";

#[test]
fn built_in_wide_integers_still_work() {
    agree("std", STD, STD_OUT);
}

#[test]
fn an_own_pascal_case_type_beside_the_built_in_works() {
    agree("own", OWN, OWN_OUT);
}
