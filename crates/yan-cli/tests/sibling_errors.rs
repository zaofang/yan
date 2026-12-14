//! `yan run FILE` and `yan check FILE` stop on errors in a module of the same package that the
//! file names, directly or through another module (#2785 item 4).

mod common;

use std::process::{Command, Output};

const ROOT: &str = "package: Package = Package(name=\"@t/p\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", capabilities=[\"io\"])\n";
const MAIN: &str = "pub def main() uses io:\n    io.print(str(mid.g()))\n";
const MID: &str = "pub def g() -> int:\n    \"\"\"Calls f.\"\"\"\n    return sib.f()\n";

fn linked(cmd: &str, sib: &str, tag: &str) -> (Output, String) {
    let dir = std::env::temp_dir().join(format!("yan-sib-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let write = |rel: &str, text: &str| {
        let file = dir.join(rel);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("package.yag", ROOT);
    write("src/main.yag", MAIN);
    write("src/mid.yag", MID);
    write("src/sib.yag", sib);
    let out = Command::new(common::yan())
        .args([cmd, "src/main.yag"])
        .current_dir(&dir)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out, text)
}

const BAD: &str = "pub def f() -> int:\n    \"\"\"One.\"\"\"\n    return 1 + \"a\"\n";
const GOOD: &str = "pub def f() -> int:\n    \"\"\"One.\"\"\"\n    return 1\n";

#[test]
fn run_stops_on_an_error_in_a_module_it_links() {
    let (out, text) = linked("run", BAD, "run");
    assert!(!out.status.success(), "{text}");
    let line = text.lines().find(|l| l.starts_with("E201")).expect(&text);
    assert!(line.contains("src/sib.yag"), "{text}");
    assert!(!text.lines().any(|l| l == "1"), "{text}");
}

#[test]
fn check_of_the_file_reports_it() {
    let (out, text) = linked("check", BAD, "check");
    assert!(!out.status.success(), "{text}");
    assert!(
        text.lines()
            .any(|l| l.starts_with("E201") && l.contains("src/sib.yag")),
        "{text}"
    );
}

#[test]
fn a_clean_linked_module_runs() {
    let (out, text) = linked("run", GOOD, "ok");
    assert!(out.status.success(), "{text}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "1\n");
}
