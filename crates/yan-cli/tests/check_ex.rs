//! `yan check` types `ex` lines as `yan test` does, so a clean check means the examples compile
//! (R210, #3183).

mod common;

use std::process::Command;

fn run(name: &str, file: &str, src: &str, args: &[&str]) -> (bool, String) {
    let dir = std::env::temp_dir().join(format!("yan-check-ex-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join(file), src).unwrap();
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(&dir)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.success(), text)
}

/// The `code file:line:col` heads of the error lines.
fn heads(out: &str) -> Vec<String> {
    out.lines()
        .filter(|l| l.starts_with('E'))
        .map(|l| {
            let mut w = l.split_whitespace();
            let code = w.next().unwrap();
            let at = w.next().unwrap().trim_start_matches("./");
            format!("{code} {at}")
        })
        .collect()
}

const YN: &str = "fact(n: int) -> bigint =\n  ex fact(0) == bigint(1)\n  ex fact(25) == bigint(15511210043330985984000000)\n  ex fact(2)\n  ex nosuch(3) == bigint(1)\n  var acc = bigint(1)\n  var i = 2\n  while i <= n\n    acc *= bigint(i)\n    i += 1\n  return acc\n";

#[test]
fn check_reports_the_errors_test_reports_in_ex_lines() {
    let (ok, check) = run(
        "yn-check",
        "m.yn",
        YN,
        &["check", "--format", "line", "m.yn"],
    );
    let (_, test) = run("yn-test", "m.yn", YN, &["test", "--format", "line"]);
    assert!(!ok, "{check}");
    let found = heads(&check);
    assert_eq!(
        found,
        ["E201 m.yn:3:6", "E201 m.yn:4:6", "E200 m.yn:5:6"],
        "{check}"
    );
    assert_eq!(found, heads(&test), "check:\n{check}\ntest:\n{test}");
    assert!(check.contains("in `ex` of `fact`"), "{check}");
}

#[test]
fn check_types_yag_ex_lines() {
    let src = "def f(n: int) -> int:\n    ex f(1) == \"a\"\n    return n\n";
    let (ok, out) = run("yag", "m.yag", src, &["check", "--format", "line", "m.yag"]);
    assert!(!ok, "{out}");
    assert_eq!(heads(&out), ["E201 m.yag:2:8"], "{out}");
}

#[test]
fn well_typed_ex_lines_stay_clean_under_strict() {
    let src = "pub def f(n: int) -> int:\n    \"\"\"Doubles n.\"\"\"\n    ex f(1) == 2\n    ex f(0) == 0\n    return n * 2\n";
    let (ok, out) = run(
        "strict",
        "m.yag",
        src,
        &["check", "--strict", "--format", "line", "m.yag"],
    );
    assert!(ok, "{out}");
}

/// An error in an `ex` line quotes and fixes the written text, not the appended function: no
/// quote holds the generated `assert`, and no fix edits a line past the end of the file.
#[test]
fn ex_errors_quote_and_fix_the_written_text() {
    let src = "def double(n: int) -> int:\n    ex doubel(2) == 4\n    return n * 2\n";
    let lines = src.lines().count() as u64;
    for cmd in ["check", "test"] {
        let mut args = vec![cmd, "--format", "json"];
        if cmd == "check" {
            args.push("m.yag");
        }
        let (_, out) = run(&format!("quote-{cmd}"), "m.yag", src, &args);
        let diags: Vec<serde_json::Value> = out
            .lines()
            .filter_map(|l| serde_json::from_str(l).ok())
            .flat_map(|v: serde_json::Value| match v {
                serde_json::Value::Array(a) => a,
                v => v["diagnostics"]
                    .as_array()
                    .cloned()
                    .unwrap_or_else(|| vec![v]),
            })
            .filter(|d| d["code"] == "E200")
            .collect();
        assert_eq!(diags.len(), 1, "{cmd}: {out}");
        assert_eq!(diags[0]["quote"], "doubel", "{cmd}: {out}");
        for e in diags[0]["fixes"].as_array().into_iter().flatten() {
            for e in e["edits"].as_array().into_iter().flatten() {
                assert!(e["span"]["line"].as_u64().unwrap() <= lines, "{cmd}: {out}");
            }
        }
    }
}

/// A written function named as an appended one would be does not clash with it.
#[test]
fn a_written_ex_of_name_does_not_clash() {
    let src = "def f(n: int) -> int:\n    ex f(1) == 1\n    return n\n\ndef ex_of_f_1() -> int:\n    return 0\n";
    let (ok, out) = run(
        "clash",
        "m.yag",
        src,
        &["check", "--format", "line", "m.yag"],
    );
    assert!(ok, "{out}");
}

/// A quote holds written text only: `'a'` is appended printed as `"a"`, which the file lacks.
#[test]
fn ex_quotes_never_hold_printed_spelling() {
    let src = "def f(xs: list[int]) -> int:\n    ex f([1, 'a']) == 0\n    return len(xs)\n";
    let (ok, out) = run(
        "spelling",
        "m.yag",
        src,
        &["check", "--format", "json", "m.yag"],
    );
    assert!(!ok, "{out}");
    let diags: Vec<serde_json::Value> = serde_json::from_str(&out).unwrap();
    let e = diags.iter().find(|d| d["code"] == "E201").expect(&out);
    assert!(src.contains(e["quote"].as_str().unwrap()), "{out}");
}
