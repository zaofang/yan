//! Yan Core's type words `Str`, `CStr` and `Unit` beside a module's own type of their name (17.2,
//! R1274, R1498, RFC 0234, #4447, #4450). Yan Core spells the built-in by its full path there,
//! `std.text.Str`, `std.ffi.CStr` and `std.prelude.Unit`, so:
//! - a std result or parameter, a string literal and the unit literal never fit the module's own
//!   type, nor its value the built-in (E201): before, `yan check` took each, and the native
//!   backends read the string's memory as the record or stopped on an aggregate operand;
//! - a Yan Agent `class Unit` or `class CStr` program keeps its output on every engine, and
//!   cranelift lays out a module's own `Unit` as the record it is (it took it for the unit);
//! - hand-written Yan Core names the built-in by its full path on every engine;
//! - `yan view` writes the module's own `Unit` return type and a `c"..."` literal back.

mod common;

use std::path::Path;
use std::process::{Command, Output};

const ENGINES: [&[&str]; 4] = [
    &["--backend", "interp"],
    &["--backend", "machine"],
    &["--backend", "cranelift", "--report-live"],
    &["--ub"],
];

fn yan(args: &[&str], file: &Path) -> Output {
    Command::new(common::yan())
        .args(args)
        .arg(file)
        .output()
        .unwrap()
}

/// `src` written to `name` in a new directory of its own.
fn file(dir: &common::TempDir, name: &str, src: &str) -> std::path::PathBuf {
    let f = dir.join(name);
    std::fs::write(&f, src).unwrap();
    f
}

/// `src` runs on every engine and prints `want`.
fn agree(tag: &str, name: &str, src: &str, want: &str) {
    let dir = common::TempDir::new(&format!("yan-words-{tag}"));
    let f = file(&dir, name, src);
    for flags in ENGINES {
        let out = yan(&[&["run"], flags].concat(), &f);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{tag} {flags:?}: {err}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            want,
            "{tag} {flags:?}"
        );
        if flags.contains(&"--report-live") {
            assert!(err.contains("live: 0"), "{tag}: {err}");
        }
    }
}

/// The diagnostics `yan check` prints for Yan Core `src`, which must fail.
fn refused(tag: &str, src: &str) -> String {
    let dir = common::TempDir::new(&format!("yan-words-{tag}"));
    let f = file(&dir, "m.yir", src);
    let out = yan(&["check"], &f);
    assert!(!out.status.success(), "{tag} was accepted");
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}

#[test]
fn the_four_holes_of_4447_are_e201() {
    let cases = [
        (
            "std-result",
            "module m\n\nrecord Str { n: i64 }\n\nfn main(cap io: Io) -> Unit {\n    \
             let w: Str = std.text.concat(let \"a\", let \"b\")\n    let t: i64 = w.n\n    \
             ret ()\n}\n",
            "m.yir:6:18",
        ),
        (
            "std-param",
            "module m\n\nrecord Str { n: i64 }\n\nfn main(cap io: Io) -> Unit {\n    \
             let s: Str = Str { n: 7 }\n    std.io.print(cap io, let s)\n    ret ()\n}\n",
            "m.yir:7:30",
        ),
        (
            "cstr-literal",
            "module m\n\nrecord CStr { n: i64 }\n\nfn f() -> CStr {\n    ret \"x\"\n}\n",
            "m.yir:6:9",
        ),
        (
            "unit-literal",
            "module m\n\nrecord Unit { n: i64 }\n\nfn f() -> Unit {\n    ret ()\n}\n",
            "m.yir:6:9",
        ),
    ];
    for (tag, src, want) in cases {
        let out = refused(tag, src);
        assert!(
            out.starts_with("E201 ") && out.contains(want),
            "{tag}: {out}"
        );
    }
}

#[test]
fn a_class_unit_program_keeps_its_output_on_every_engine() {
    let src = "class Unit:\n    n: int\n\ndef f() -> Unit:\n    return Unit(n=1)\n\n\
               def main() -> None uses io:\n    print(f().n)\n    u = Unit(n=3)\n    \
               print(u)\n    print(u == Unit(n=3))\n";
    agree("unit", "m.yag", src, "1\nUnit(n=3)\nTrue\n");
}

#[test]
fn a_class_cstr_program_keeps_its_output_on_every_engine() {
    let src = "class CStr:\n    n: int\n\ndef main() uses io:\n    s = c\"abc\"\n    \
               t = c\"a\\tb\"\n    _ = s\n    _ = t\n    io.print(f\"ok {CStr(n=2).n}\")\n";
    agree("cstr", "m.yag", src, "ok 2\n");
}

#[test]
fn the_full_paths_name_the_built_ins_in_yan_core_on_every_engine() {
    let src = "module m

record Str { n: i64 }

record CStr { n: i64 }

record Unit { n: i64 }

fn pick(let s: std.text.Str) -> i64 {
    match s {
        \"ab\" => { ret 1 }
        _ => { ret 0 }
    }
}

fn main(cap io: Io) -> std.prelude.Unit {
    let w: std.text.Str = std.text.concat(let \"a\", let \"b\")
    let c: std.ffi.CStr = \"c\"
    let _: std.prelude.Unit = std.io.print(cap io, let w)
    let own: Str = Str { n: 7 }
    let k: i64 = pick(let w)
    let n: i64 = own.n
    let u: Unit = Unit { n: n }
    let un: i64 = u.n
    let t: i64 = add_checked_i64(let un, let k)
    let x: std.text.Str = std.fmt.show[i64](let t)
    std.io.print(cap io, let x)
    ret ()
}
";
    agree("full", "m.yir", src, "ab\n8\n");
}

/// `yan view` to Yan Core and back to Yan Agent, and the result's output.
fn round_trip(tag: &str, src: &str) -> (String, String) {
    let dir = common::TempDir::new(&format!("yan-words-view-{tag}"));
    let f = file(&dir, "m.yag", src);
    let core = yan(&["view", "--as", "yir"], &f);
    assert!(core.status.success(), "{tag}");
    let core = file(&dir, "m.yir", &String::from_utf8_lossy(&core.stdout));
    let back = yan(&["view", "--as", "yag"], &core);
    assert!(back.status.success(), "{tag}");
    let back_text = String::from_utf8_lossy(&back.stdout).into_owned();
    let again = file(&dir, "back.yag", &back_text);
    let out = yan(&["run"], &again);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{tag}: {err}\n{back_text}");
    (back_text, String::from_utf8_lossy(&out.stdout).into_owned())
}

#[test]
fn the_view_back_keeps_an_own_unit_return_type_and_a_c_prefix() {
    let unit = "class Unit:\n    n: int\n\ndef f() -> Unit:\n    return Unit(n=1)\n\n\
                def main() -> None uses io:\n    x = f()\n    print(x.n)\n";
    let (back, out) = round_trip("unit", unit);
    assert!(back.contains("def f() -> Unit:"), "{back}");
    assert!(back.contains("def main() uses io:"), "{back}");
    assert_eq!(out, "1\n");
    let cstr = "def main() uses io:\n    s = c\"abc\"\n    _ = s\n    io.print(\"ok\")\n";
    let (back, out) = round_trip("cstr", cstr);
    assert_eq!(back, cstr);
    assert_eq!(out, "ok\n");
}
