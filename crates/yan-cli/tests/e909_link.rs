//! E909 across modules and packages of one linked program (12.8, #2048).

mod common;

use std::process::Command;

const ROOT: &str = "package: Package = Package(name=\"@t/root\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", capabilities=[\"io\"], members=[\"http\"], dependencies={\"web\": \"@t/http 1.2\"})\n";
const HTTP: &str = "package: Package = Package(name=\"@t/http\", version=\"1.2.0\", yan=\"1.x\", platform=\"cli\", capabilities=[])\n";
const MAIN: &str = "@export\npub def add(a: int, b: int) -> int:\n    \"\"\"Adds.\"\"\"\n    return a + b\n\npub def main() -> None uses io:\n    io.print(str(web.helper(4)))\n";

fn linked(cmd: &str, dep_export: &str, tag: &str) -> String {
    let dir = std::env::temp_dir().join(format!("yan-e909-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |rel: &str, text: &str| {
        let file = dir.join(rel);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("package.yag", ROOT);
    write("http/package.yag", HTTP);
    write("src/main.yag", MAIN);
    write(
        "http/src/lib.yag",
        &format!(
            "{dep_export}\npub def get(n: int) -> int:\n    \"\"\"Gets.\"\"\"\n    return n + 1\n\npub def helper(n: int) -> int:\n    \"\"\"Helps.\"\"\"\n    return n * 2\n"
        ),
    );
    let out = Command::new(common::yan())
        .args([cmd, "src/main.yag"])
        .current_dir(&dir)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}

#[test]
fn a_dependency_exporting_the_entry_symbol_is_e909() {
    let out = linked("run", "@export(name=\"add\")", "dup");
    let line = out.lines().find(|l| l.starts_with("E909")).expect(&out);
    assert!(
        line.contains("http/src/lib.yag") && line.contains("src/main.yag"),
        "{out}"
    );
}

#[test]
fn distinct_symbols_link() {
    let out = linked("run", "@export(name=\"get\")", "ok");
    assert!(!out.contains("E909"), "{out}");
}

#[test]
fn check_reports_it_too() {
    let out = linked("check", "@export(name=\"add\")", "check");
    assert!(out.lines().any(|l| l.starts_with("E909")), "{out}");
}

/// What frees the result of `add` is `add_free` (RFC 0265).
#[test]
fn what_frees_a_result_has_its_own_name() {
    for cmd in ["check", "run"] {
        let out = linked(cmd, "@export(name=\"add_free\")", &format!("free-{cmd}"));
        let line = out.lines().find(|l| l.starts_with("E909")).expect(&out);
        assert!(
            line.contains("http/src/lib.yag") && line.contains("`add`"),
            "{out}"
        );
    }
}
