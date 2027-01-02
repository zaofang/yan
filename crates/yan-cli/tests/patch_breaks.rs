//! A checked patch is refused for the errors it causes in other files (18.3 rule 5, #4853).

mod common;

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

const LIB: &str = "pub def tot(a: int, b: int) -> int:\n    return a + b\n";
const THIRD: &str =
    r#""replace": ["pub def tot(a: int, b: int, c: int) -> int:\n    return a + b + c"]"#;

/// A package `app` with a caller in `src/` and one in `tests/`, and a member `shop` that calls it.
fn workspace() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let manifest = |name: &str, more: &str| {
        format!(
            "package: Package = Package(name=\"@a/{name}\", version=\"1.0.0\", edition=\"2026\", yan=\"1.x\"{more})\n"
        )
    };
    let files = [
        ("package.yag", &manifest("app", ", members=[\"shop\"]")[..]),
        ("src/pricing.yag", LIB),
        (
            "src/lib.yag",
            "pub def two() -> int:\n    return pricing.tot(1, 1)\n",
        ),
        (
            "tests/api.yag",
            "def test_tot() -> bool:\n    return app.pricing.tot(1, 2) == 3\n",
        ),
        (
            "shop/package.yag",
            &manifest("shop", ", dependencies=[\"@a/app 1.0\"]"),
        ),
        (
            "shop/src/lib.yag",
            "pub def three() -> int:\n    return app.pricing.tot(1, 2)\n",
        ),
    ];
    for (file, text) in files {
        write(dir.path(), file, text);
    }
    dir
}

fn write(dir: &Path, file: &str, text: &str) {
    let file = dir.join(file);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(file, text).unwrap();
}

/// What `yan patch --check` prints for `patch` to `module`.
fn patch(dir: &Path, module: &str, patch: &str) -> Vec<String> {
    let text = format!("{{\"module\": \"{module}\", {patch}}}");
    write(dir, "p.json", &text);
    let out = Command::new(common::yan())
        .args(["patch", "p.json", "--check", "--format", "line"])
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(out.stderr.is_empty(), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.success(), text.is_empty(), "{text}");
    text.lines().map(str::to_owned).collect()
}

/// The code and the place of each line.
fn places(lines: &[String]) -> Vec<String> {
    let place = |l: &String| l.split(' ').take(2).collect::<Vec<_>>().join(" ");
    lines.iter().map(place).collect()
}

#[test]
fn every_call_that_a_patch_breaks_is_named() {
    let dir = workspace();
    let want = [
        "P003 src/pricing.yag:1:1",
        "E202 src/lib.yag:2:12",
        "E202 tests/api.yag:2:12",
        "E202 shop/src/lib.yag:2:12",
    ];
    let got = patch(dir.path(), "src.pricing", THIRD);
    assert_eq!(places(&got), want, "{got:#?}");
    let got = patch(dir.path(), "src.pricing", r#""delete": ["tot"]"#);
    assert_eq!(got.len(), 4, "{got:#?}");
    let file = dir.path().join("src/pricing.yag");
    assert_eq!(std::fs::read_to_string(file).unwrap(), LIB);
}

/// A package does not depend on the member that uses it, and a new item breaks nothing.
#[test]
fn a_patch_that_breaks_no_other_file_applies() {
    let dir = workspace();
    let three = r#""replace": ["pub def three(x: int) -> int:\n    return x"]"#;
    assert_eq!(patch(dir.path(), "shop.src.lib", three), [""; 0]);
    let more = r#""add": ["pub def one() -> int:\n    return 1"]"#;
    assert_eq!(patch(dir.path(), "src.pricing", more), [""; 0]);
}

#[test]
fn an_error_from_before_the_patch_is_not_its_own() {
    let dir = workspace();
    let lib = "pub def two() -> int:\n    x = pricing.tot(1)\n    return x + pricing.tot(1, 1)\n";
    write(dir.path(), "src/lib.yag", lib);
    let more = r#""add": ["pub def one() -> int:\n    return 1"]"#;
    assert_eq!(patch(dir.path(), "src.pricing", more), [""; 0]);
    let got = places(&patch(dir.path(), "src.pricing", THIRD));
    assert!(
        got.contains(&"E202 src/lib.yag:3:16".to_owned()),
        "{got:#?}"
    );
    assert!(!got.iter().any(|l| l.contains("lib.yag:2:9")), "{got:#?}");
}

/// A refused patch leaves the session as it was: the next call is judged by the old text.
#[test]
fn the_agent_server_refuses_it_too() {
    let dir = workspace();
    let call = |id: u32, tool: &str, patch: &str| {
        format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"tools/call","params":{{"name":"{tool}","arguments":{{"patch":{{"module":"src.pricing",{patch}}}}}}}}}"#
        )
    };
    let ok = r#""add": ["pub def one() -> int:\n    return 1"]"#;
    let session = [
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#.to_owned(),
        call(2, "check_patch", THIRD),
        call(3, "apply_patch", THIRD),
        call(4, "check_patch", ok),
    ];
    let mut child = Command::new(common::yan())
        .arg("mcp")
        .current_dir(dir.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    stdin
        .write_all((session.join("\n") + "\n").as_bytes())
        .unwrap();
    drop(stdin);
    let out = child.wait_with_output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    for refused in &lines[1..3] {
        assert!(refused.contains("P003"), "{refused}");
        for file in ["src/lib.yag", "tests/api.yag", "shop/src/lib.yag"] {
            assert!(
                refused.contains(&format!("E202 ./{file}:2:12")),
                "{refused}"
            );
        }
    }
    assert!(lines[3].contains("the patch applies"), "{}", lines[3]);
}
