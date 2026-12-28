//! A bare name of a variant without fields in a pattern is that variant (R1558), not a binder.
//! The item hash read every such name as a binder and named it by order (R519), so two functions
//! that differ only in which arm returns what had one identity hash, and monomorphization, which
//! keys a `comptime` closure argument by such a hash, ran the first closure for the second on
//! every engine but the plain interpreter (#4512).

mod common;

use std::process::Command;

const SUM: &str = "module h\n\nsum S { A, B }\n\n";

/// `f` matching on `S`, with `first` in the arm that returns 1.
fn matcher(first: &str, second: &str) -> String {
    format!(
        "{SUM}fn f(let s: S) -> i64 {{\n    match s {{\n        {first} => {{\n            ret 1\n        \
         }}\n        {second} => {{\n            ret 2\n        }}\n    }}\n}}\n"
    )
}

/// The identity hash `yan hash` prints for `f` in the module `src`.
fn identity_of_f(name: &str, src: &str) -> String {
    let dir = common::TempDir::new(&format!("yan-unit-variant-identity-{name}"));
    let file = dir.join("m.yir");
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .arg("hash")
        .arg(&file)
        .output()
        .unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(out.status.success(), "{text}");
    let line = text.lines().find(|l| l.starts_with("f\t")).expect("f");
    line.split('\t').nth(2).expect("identity").to_owned()
}

#[test]
fn swapped_arms_hash_apart() {
    let ab = identity_of_f("ab", &matcher("A", "B"));
    let ba = identity_of_f("ba", &matcher("B", "A"));
    assert_ne!(ab, ba);
}

const CLOSURES: &str = "fn ap(comptime let k: Fn(let S) -> i64, let s: S) -> i64 {
    let r: i64 = k(let s)
    ret r
}

fn main(cap io: Io) -> Unit {
    let g: Fn(let S) -> i64 = fn [](let s: S) -> i64 {
        match s {
            A => { ret 1 }
            B => { ret 2 }
        }
    }
    let h: Fn(let S) -> i64 = fn [](let s: S) -> i64 {
        match s {
            B => { ret 1 }
            A => { ret 2 }
        }
    }
    let a: S = A
    let x: i64 = ap(let g, let a)
    let y: i64 = ap(let h, let a)
    let sx: Str = std.fmt.show[i64](let x)
    std.io.print(cap io, let sx)
    let sy: Str = std.fmt.show[i64](let y)
    std.io.print(cap io, let sy)
    ret ()
}
";

#[test]
fn comptime_closures_with_swapped_arms_are_two_instances() {
    let dir = common::TempDir::new("yan-unit-variant-identity-closures");
    let file = dir.join("m.yir");
    std::fs::write(&file, format!("{SUM}{CLOSURES}")).unwrap();
    for flags in [
        &["--backend", "interp"][..],
        &["--opt"],
        &["--ub"],
        &["--backend", "machine"],
        &["--backend", "cranelift"],
    ] {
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
            "1\n2\n",
            "{flags:?}: {err}"
        );
    }
}
