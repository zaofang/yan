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
        ["E201 m.yn:3:25", "E201 m.yn:4:6", "E200 m.yn:5:6"],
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
    assert_eq!(heads(&out), ["E201 m.yag:2:16"], "{out}");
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
        let diags = json_diags(&out, "E200");
        assert_eq!(diags.len(), 1, "{cmd}: {out}");
        assert_eq!(diags[0]["quote"], "doubel", "{cmd}: {out}");
        for e in diags[0]["fixes"].as_array().into_iter().flatten() {
            for e in e["edits"].as_array().into_iter().flatten() {
                assert!(e["span"]["line"].as_u64().unwrap() <= lines, "{cmd}: {out}");
            }
        }
    }
}

/// The diagnostics of code `code` in `yan check` or `yan test` JSON output.
fn json_diags(out: &str, code: &str) -> Vec<serde_json::Value> {
    out.lines()
        .filter_map(|l| serde_json::from_str(l).ok())
        .flat_map(|v: serde_json::Value| match v {
            serde_json::Value::Array(a) => a,
            v => v["diagnostics"]
                .as_array()
                .cloned()
                .unwrap_or_else(|| vec![v]),
        })
        .filter(|d| d["code"] == code)
        .collect()
}

/// An `ex` line spelled as it prints keeps the fix the same mistake gets in a function body, on the
/// written token; one spelled otherwise has none. Both report at the expression's start (#3217).
#[test]
fn ex_errors_keep_their_fixes_when_written_as_printed() {
    let spans = |e: &serde_json::Value| -> Vec<(u64, u64)> {
        e["fixes"]
            .as_array()
            .into_iter()
            .flatten()
            .flat_map(|f| f["edits"].as_array().cloned().unwrap_or_default())
            .map(|e| {
                (
                    e["span"]["line"].as_u64().unwrap(),
                    e["span"]["col"].as_u64().unwrap(),
                )
            })
            .collect()
    };
    for cmd in ["check", "test"] {
        let mut args = vec![cmd, "--format", "json"];
        if cmd == "check" {
            args.push("m.yag");
        }
        let src = "def double(n: int) -> int:\n    ex 1 + doubel(2) == 5\n    return n * 2\n";
        let (_, out) = run(&format!("fix-{cmd}"), "m.yag", src, &args);
        let d = json_diags(&out, "E200");
        assert_eq!(d.len(), 1, "{cmd}: {out}");
        assert_eq!(
            (&d[0]["span"]["line"], &d[0]["span"]["col"]),
            (&2.into(), &12.into()),
            "{cmd}: {out}"
        );
        assert_eq!(spans(&d[0]), [(2, 12)], "{cmd}: {out}");
        // A comment or a clause after the expression is not part of its spelling (#3264).
        // A `with` clause binds a handler for a capability the function uses.
        for (i, (ex, uses)) in [
            ("1 + doubel(2) == 5  # five", ""),
            ("1 + doubel(2) == 5#five", ""),
            ("1 + doubel(2) panics overflow", ""),
            ("1 + doubel(2) == 5 with rand = seeded(1)", " uses rand"),
        ]
        .iter()
        .enumerate()
        {
            let src = format!("def double(n: int) -> int{uses}:\n    ex {ex}\n    return n * 2\n");
            let (_, out) = run(&format!("tail-{i}-{cmd}"), "m.yag", &src, &args);
            let d = json_diags(&out, "E200");
            assert_eq!(d.len(), 1, "{cmd} {ex}: {out}");
            assert_eq!(spans(&d[0]), [(2, 12)], "{cmd} {ex}: {out}");
        }
        let src =
            "def double(n: int) -> int:\n    ex 1 + doubel( 2 ) == 5  # five\n    return n * 2\n";
        let (_, out) = run(&format!("nofix-{cmd}"), "m.yag", src, &args);
        let d = json_diags(&out, "E200");
        assert_eq!(d.len(), 1, "{cmd}: {out}");
        assert_eq!(
            (&d[0]["span"]["line"], &d[0]["span"]["col"]),
            (&2.into(), &8.into()),
            "{cmd}: {out}"
        );
        assert!(spans(&d[0]).is_empty(), "{cmd}: {out}");
    }
    let src = "double(n: int) -> int =\n  ex 1 + doubel(2) == 5 -- five\n  return n * 2\n";
    let (_, out) = run(
        "tail-yn",
        "m.yn",
        src,
        &["check", "--format", "json", "m.yn"],
    );
    let d = json_diags(&out, "E200");
    assert_eq!(d.len(), 1, "{out}");
    // A `.yn` call's span is its callee's, so the near-name fix replaces the name alone and
    // verifies (#3414).
    assert_eq!(spans(&d[0]), [(2, 10)], "{out}");
    assert_eq!(d[0]["fixes"][0]["verified"], true, "{out}");
    assert_eq!(d[0]["fixes"][0]["edits"][0]["text"], "double", "{out}");
}

/// An `ex` error in a module that stops at elaboration keeps a fix only once it is verified
/// (R292): the unwrap fix wraps the whole call (#3401), so it verifies and stays.
#[test]
fn a_stopped_modules_ex_fixes_are_verified() {
    let src = "def g(n: int) -> int | None:\n    ex g(1) + 1 == 2\n    return n\n";
    let (_, out) = run(
        "verified",
        "m.yag",
        src,
        &["check", "--format", "json", "m.yag"],
    );
    let d = json_diags(&out, "E201");
    assert_eq!(d.len(), 1, "{out}");
    assert_eq!(d[0]["fixes"][0]["verified"], true, "{out}");
    assert_eq!(
        d[0]["fixes"][0]["edits"][0]["text"], "(g(1) else 0)",
        "{out}"
    );
}

/// An `ex` pass over its fix budget still leaves the written diagnostics in the report.
#[test]
fn an_ex_pass_over_its_budget_keeps_the_report() {
    let mut src = String::from("def g(n: int) -> int | None:\n");
    for k in 0..65 {
        src += &format!("    ex g({k}) + 1 == 2\n");
    }
    src += "    return n\n\ndef h() -> int:\n    return \"a\"\n";
    let dir = std::env::temp_dir().join(format!("yan-check-ex-{}-budget", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("m.yag"), &src).unwrap();
    let out = Command::new(common::yan())
        .args(["check", "--format", "json", "m.yag"])
        .current_dir(&dir)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let (stdout, stderr) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert_eq!(out.status.code(), Some(2), "{stdout}{stderr}");
    assert_eq!(json_diags(&stdout, "E201").len(), 1, "{stdout}");
    assert!(
        stderr.contains("`ex` lines not checked") && stderr.contains("budget"),
        "{stderr}"
    );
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

/// A stopped import's error on a line that an appended `ex` function also takes stays in the
/// import, in `yan test` as in `yan check` (#3218).
#[test]
fn a_stopped_imports_errors_stay_in_the_import() {
    let dir = std::env::temp_dir().join(format!("yan-check-ex-{}-stopped", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("package.yag"),
        "package: Package = Package(\n    name=\"@t/stopped\",\n    version=\"0.1.0\",\n    yan=\"1.x\",\n    platform=\"cli\",\n    capabilities=[\"io\"],\n    edition=\"next\",\n)\n",
    )
    .unwrap();
    // `ex_of_f_1` is appended at lines 5 and 6 of main.yag, where bad.yag stops.
    std::fs::write(
        dir.join("src/main.yag"),
        "pub def f(n: int) -> int:\n    ex f(1) == 1\n    return bad.g(n)\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/bad.yag"),
        "pub def g(n: int) -> int:\n    return n\n\n\ndef broken(:\n    return 0\n",
    )
    .unwrap();
    let out = |args: &[&str]| {
        let o = Command::new(common::yan())
            .args(args)
            .current_dir(&dir)
            .output()
            .unwrap();
        String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr)
    };
    let test = out(&["test", "--format", "line"]);
    let check = out(&["check", "--format", "line"]);
    std::fs::remove_dir_all(&dir).unwrap();
    for text in [&test, &check] {
        assert!(
            heads(text).iter().all(|h| h == "E102 src/bad.yag:5:11"),
            "{text}"
        );
        assert!(!heads(text).is_empty(), "{text}");
        assert!(!text.contains("in `ex` of"), "{text}");
    }
}
