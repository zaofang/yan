//! `yan check` on a package's unit (RFC 0187 D3): named files are checked with the closure they
//! reach, a copy of an `ffi/` item is reported as each module's own closure reports it, and a
//! fix is judged by what its file reports, and a name an attribute application adds is one of
//! its module's names in a copy too (#3460).

mod common;

use std::process::Command;

const MANIFEST: &str = "package: Package = Package(name=\"@t/unit\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\", capabilities=[\"io\", \"c\"], allow_ffi=[\"@t/unit\"])\n";

/// The line output of `yan check` with `args` in a package of `files`.
fn check(files: &[(&str, &str)], args: &[&str], tag: &str) -> String {
    let mut all = vec!["check", "--format", "line"];
    all.extend(args);
    yan(files, &all, tag)
}

/// The output of `yan` with `args` in a package of `files`.
fn yan(files: &[(&str, &str)], args: &[&str], tag: &str) -> String {
    let dir = std::env::temp_dir().join(format!("yan-check-unit-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (rel, text) in [("package.yag", MANIFEST)].iter().chain(files) {
        let file = dir.join(rel);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(&dir)
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}

const FFI: &str = "--- Twice.\npkg twice(x: int) -> int =\n  var y = 3\n  x * 2\n\n--- Thrice.\npkg thrice(x: int) -> int =\n  var z = 3\n  x * 3\n";

#[test]
fn a_named_module_reports_the_ffi_copies_its_closure_makes() {
    let files = [
        ("ffi/c.yn", FFI),
        ("src/a.yn", "--- A.\npkg four() -> int = ffi.c.twice(2)\n"),
        ("src/b.yn", "--- B.\npkg six() -> int = ffi.c.thrice(2)\n"),
        (
            "src/main.yn",
            "pub main() uses io =\n  io.print(a.four() + b.six())\n",
        ),
    ];
    let main = check(&files, &["src/main.yn"], "main");
    assert!(
        main.contains("ffi/c.yn:3:7") && main.contains("ffi/c.yn:8:7"),
        "{main}"
    );
    // `a` alone copies `twice`, not `thrice`.
    let a = check(&files, &["src/a.yn", "src/main.yn"], "a");
    assert!(
        a.contains("ffi/c.yn:3:7") && a.contains("ffi/c.yn:8:7"),
        "{a}"
    );
    let leaf = check(&files, &["src/a.yn"], "leaf");
    assert!(
        leaf.contains("ffi/c.yn:3:7") && !leaf.contains("ffi/c.yn:8:7"),
        "{leaf}"
    );
}

#[test]
fn a_fix_is_kept_beside_a_sibling_copy_warning() {
    let files = [
        ("src/b.yn", "--- B.\npkg six() -> int =\n  var q = 1\n  6\n"),
        (
            "src/main.yn",
            "pub main() uses io =\n  var r = 2\n  io.print(b.six())\n",
        ),
    ];
    let out = check(&files, &[], "fix");
    let line = out
        .lines()
        .find(|l| l.starts_with("W812 src/main.yn:2:7"))
        .expect(&out);
    assert!(line.contains("maybe: r -> _"), "{out}");
}

#[test]
fn a_name_an_attribute_adds_is_its_module_s_in_a_copy() {
    let module = "@attribute\nlisted(d: DeclInfo) -> List[Decl] =\n  match d.subject\n    Type(ty:) -> [meta.const_item(\"facts\", \"hello\")]\n    _ -> []\n\n@listed\ntype Pair = { a: int }\n\npkg say() -> str = facts\n";
    let files = [
        ("src/gen.yn", module),
        (
            "src/main.yn",
            "pub main() uses io =\n  io.print(gen.say())\n",
        ),
    ];
    let out = check(&files, &[], "names");
    assert!(!out.contains("E200"), "{out}");
    let run = yan(&files, &["run", "src/main.yn"], "names-run");
    assert_eq!(run.trim(), "hello", "{run}");
}
