//! A missing-key panic and a failed `int(s)` or `float(s)` show their text operand as a failed
//! `assert` shows a text side (8.3, R796, R1492, #4085): its type name, and in a local debug run
//! an escaped excerpt cut at 64 chars, the same on the interpreter, Cranelift and the machine. A
//! numeric key shows its value and any other key its type name. Before, every run printed the
//! whole text, bidirectional controls raw.

mod common;

use std::path::PathBuf;
use std::process::Command;

const BACKENDS: [&str; 3] = ["interp", "cranelift", "machine"];

/// A fresh empty directory for test `tag`.
fn fresh(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-text-operand-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn panic_of(stderr: &[u8]) -> String {
    let stderr = String::from_utf8_lossy(stderr);
    stderr
        .lines()
        .find(|l| l.starts_with("panic("))
        .unwrap_or_else(|| panic!("no panic line: {stderr}"))
        .to_owned()
}

/// The `panic(...)` line of `src`, run with `args` before the file.
fn panic_line(tag: &str, src: &str, args: &[&str]) -> String {
    let file = fresh(tag).join("m.yag");
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .args(args)
        .arg(&file)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(101), "{args:?}: {out:?}");
    panic_of(&out.stderr)
}

/// The `panic(...)` line of the executable `yan build` writes for `src`.
fn built_panic_line(tag: &str, src: &str) -> String {
    let dir = fresh(tag);
    let (file, exe) = (dir.join("m.yag"), dir.join("m"));
    std::fs::write(&file, src).unwrap();
    let built = Command::new(common::yan())
        .args(["build", "-o"])
        .arg(&exe)
        .arg(&file)
        .output()
        .unwrap();
    assert!(built.status.success(), "{built:?}");
    let out = Command::new(&exe).output().unwrap();
    assert_eq!(out.status.code(), Some(101), "{out:?}");
    panic_of(&out.stderr)
}

/// `src` panics with `local` on every backend in a local debug run, and with `outside` at
/// `--level release` and in a `yan build` executable.
fn shows(tag: &str, src: &str, local: &str, outside: &str) {
    for backend in BACKENDS {
        assert_eq!(
            panic_line(tag, src, &["run", "--backend", backend]),
            local,
            "{tag} on {backend}"
        );
        assert_eq!(
            panic_line(
                tag,
                src,
                &["run", "--level", "release", "--backend", backend]
            ),
            outside,
            "{tag} on {backend} at release"
        );
    }
    assert_eq!(built_panic_line(tag, src), outside, "{tag} built");
}

#[test]
fn a_missing_text_key_shows_as_a_text_side() {
    let src = "pub def main() uses io:
    d = {\"a\": 1}
    io.print(f\"{d['al\\u{202e}ice\\t']}\")
";
    shows(
        "dict",
        src,
        "panic(bounds): key 'al\\u{202e}ice\\t' is not in the dict",
        "panic(bounds): key Str is not in the dict",
    );
}

#[test]
fn a_missing_sorted_dict_key_shows_as_a_text_side() {
    let src = "pub def main() uses io:
    d: sorted_dict[str, int] = sorted_dict()
    d[\"a\"] = 1
    k = \"k\" * 100
    v = d[k]
    io.print(f\"{v}\")
";
    shows(
        "sorted",
        src,
        &format!(
            "panic(bounds): key '{}'... (100 chars) is not in the sorted dict",
            "k".repeat(64)
        ),
        "panic(bounds): key Str is not in the sorted dict",
    );
}

#[test]
fn a_missing_number_key_shows_its_value_and_a_tuple_key_its_type() {
    let int = "pub def main() uses io:
    d = {1: 1}
    io.print(f\"{d[7]}\")
";
    let want = "panic(bounds): key 7 is not in the dict";
    shows("int-key", int, want, want);
    let tuple = "pub def main() uses io:
    d = {(1, \"a\"): 1}
    io.print(f\"{d[(2, 'secret')]}\")
";
    let want = "panic(bounds): key Tuple(i64, Str) is not in the dict";
    shows("tuple-key", tuple, want, want);
}

/// A key indexed at a type parameter shows as the instance's key type says: the interpreter runs
/// such a module monomorphized, as native code does.
#[test]
fn a_generic_key_shows_as_its_instance_says() {
    let src = "def at[K: Hash](d: dict[K, int], k: K) -> int:
    return d[k]

pub def main() uses io:
    r = at({\"a\": 1}, \"zz\")
    io.print(f\"{r}\")
";
    shows(
        "generic-key",
        src,
        "panic(bounds): key 'zz' is not in the dict",
        "panic(bounds): key Str is not in the dict",
    );
}

#[test]
fn a_failed_conversion_shows_its_input_as_a_text_side() {
    let int = "pub def main() uses io:
    x = int(\"4x\\u{1b}[31m\")
    io.print(f\"{x}\")
";
    shows(
        "int",
        int,
        "panic(conversion): invalid literal for int(): '4x\\u{1b}[31m'",
        "panic(conversion): invalid literal for int(): Str",
    );
    let float = "pub def main() uses io:
    y = float(\"it's\")
    io.print(f\"{y}\")
";
    shows(
        "float",
        float,
        "panic(conversion): could not convert string to float: \"it's\"",
        "panic(conversion): could not convert string to float: Str",
    );
}
