//! A release build does not depend on where its sources lie (19.5, #4783): the line tables name each
//! file relative to its package, a file of a dependency after the dependency's name. A build
//! without `--release` keeps full paths, by which a debugger finds the sources from anywhere.
#![cfg(target_os = "linux")]

mod common;

use std::path::Path;
use std::process::Command;

const FILES: [(&str, &str); 5] = [
    (
        "package.yag",
        "package: Package = Package(name=\"@t/app\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\", capabilities=[\"io\"], dependencies={\"lib\": \"@t/lib 1.0\"}, members=[\"lib\"])\n",
    ),
    (
        "lib/package.yag",
        "package: Package = Package(name=\"@t/lib\", version=\"1.0.0\", yan=\"1.x\", platform=\"cli\", edition=\"next\")\n",
    ),
    (
        "lib/src/far.yag",
        "pub def third(xs: list[int]) -> int:\n    \"\"\"The third.\"\"\"\n    ex third([1, 2, 3]) == 3\n    return xs[2]\n",
    ),
    (
        "src/near.yag",
        "pkg def second(xs: list[int]) -> int:\n    return xs[1]\n",
    ),
    (
        "src/main.yag",
        "pub def main() uses io:\n    xs = [1, 2, 3]\n    io.print(f\"{near.second(xs) + lib.far.third(xs)}\")\n",
    ),
];

/// The bytes that `yan build` with `flags` gives for the package, copied to `root`.
fn built(root: &Path, flags: &[&str]) -> Vec<u8> {
    for (rel, text) in FILES {
        let file = root.join(rel);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }
    let out = Command::new(common::yan())
        .arg("build")
        .args(flags)
        .args(["src/main.yag", "-o", "app"])
        .current_dir(root)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::fs::read(root.join("app")).unwrap()
}

fn holds(bytes: &[u8], text: &str) -> bool {
    bytes.windows(text.len()).any(|w| w == text.as_bytes())
}

#[test]
fn a_release_build_is_the_same_in_another_directory() {
    let dir = tempfile::tempdir().unwrap();
    let (a, b) = (dir.path().join("a"), dir.path().join("elsewhere/b"));
    let first = built(&a, &["--release"]);
    assert!(first == built(&b, &["--release"]));
    for name in ["src/main.yag", "near.yag", "@t/lib/src"] {
        assert!(holds(&first, name), "{name}");
    }
    let a = a.to_str().unwrap();
    assert!(!holds(&first, a));
    assert!(holds(&built(Path::new(a), &[]), a));
}
