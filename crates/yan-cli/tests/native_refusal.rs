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

#[test]
fn a_refusal_in_an_imported_module_names_its_own_line() {
    let dir = std::env::temp_dir().join(format!("yan-native-refusal-at-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let manifest = "package: Package = Package(name=\"@yan/rows\", version=\"0.1.0\", edition=\"next\", \
                    yan=\"1.x\", platform=\"cli\", capabilities=[\"io\"])\n";
    std::fs::write(dir.join("package.yag"), manifest).unwrap();
    let main = "main() uses io =\n  io.print(\"\\(rows.zeros())\")\n";
    std::fs::write(dir.join("src/main.yn"), main).unwrap();
    let rows = "\npkg zeros() -> int =\n  let xs = [0].repeat(64)\n  len(xs)\n";
    std::fs::write(dir.join("src/rows.yn"), rows).unwrap();
    let out = Command::new(common::yan())
        .args(["run", "--backend", "cranelift"])
        .arg(dir.join("src/main.yn"))
        .output()
        .unwrap();
    let want = format!("E017 {}:3:12 ", dir.join("src/rows.yn").display());
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(said.starts_with(&want), "{said}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// What a native test run does not take, and the machine backend, are refused rather than left to
/// the interpreter unsaid (R1653, #4193).
#[test]
fn a_native_test_run_refuses_what_runs_on_the_interpreter() {
    let dir = common::TempDir::new("yan-native-refusal-test");
    std::fs::write(dir.join("m.yag"), "def test_one():\n    assert 1 == 1\n").unwrap();
    for (backend, flags, want) in [
        ("machine", &[][..], "`yan test` on the machine backend"),
        ("machine", &["--sim"], "`yan test` on the machine backend"),
        ("cranelift", &["--sim", "3"], "`yan test --sim` on a native"),
        (
            "cranelift",
            &["--coverage"],
            "`yan test --coverage` on a native",
        ),
        (
            "cranelift",
            &["--update"],
            "`yan test --update` on a native",
        ),
    ] {
        let out = Command::new(common::yan())
            .args(["--backend", backend, "test"])
            .args(flags)
            .current_dir(&*dir)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(want), "{backend} {flags:?}: {err}");
        assert_eq!(out.status.code(), Some(2), "{backend} {flags:?}");
        assert!(out.stdout.is_empty(), "{backend} {flags:?}");
    }
}
