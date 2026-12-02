//! A construct native code cannot lower yet is E017 at the construct, a diagnostic record with
//! exit 1, on every path that lowers for the native backends (R649, #2587).

mod common;

use std::path::PathBuf;
use std::process::Command;

// `[0] * 64` is `std.list.repeat`, which native code does not lower yet.
const PROGRAM: &str = "def helper() -> int:
    return 1

pub def main() uses io:
    n = helper()
    xs = [0] * 64
    io.print(f\"{len(xs)} {n}\")
";

fn file() -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-native-refusal-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("refusal.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    file
}

#[test]
fn a_native_refusal_is_e017_at_the_construct() {
    let file = file();
    let interp = Command::new(common::yan())
        .arg("run")
        .arg(&file)
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&interp.stdout), "64 1\n");
    let want = format!(
        "E017 {}:6:10 main: `[` call of `std.list.repeat` in native code: not supported by this \
         toolchain yet\n",
        file.display()
    );
    for args in [
        &["run", "--backend", "cranelift"][..],
        &["run", "--backend", "machine"],
        &["view", "--as", "mir"],
    ] {
        let out = Command::new(common::yan())
            .args(args)
            .arg(&file)
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stderr), want, "{args:?}");
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert!(out.stdout.is_empty(), "{args:?}");
    }
    std::fs::remove_dir_all(file.parent().unwrap()).unwrap();
}
