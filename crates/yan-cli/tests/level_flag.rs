//! `--level` takes one of the levels of 8.5, `check`, `release` or `prove` (18.1): any other
//! value is a usage error naming them, exit 2, and nothing is checked, built or run (#4215).

mod common;

use std::path::Path;
use std::process::Command;

/// The status, stdout and stderr of `yan ARGS` in `dir`.
fn yan(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let r = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    (
        r.status.code(),
        String::from_utf8_lossy(&r.stdout).into_owned(),
        String::from_utf8_lossy(&r.stderr).into_owned(),
    )
}

fn package(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-level-flag-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("m.yag"),
        "def main() uses io:\n    io.print(\"ran\")\n",
    )
    .unwrap();
    dir
}

/// Each command that takes `--level`, with the value spelled at `{}`.
const COMMANDS: [&[&str]; 3] = [
    &["check", "{}", "m.yag"],
    &["run", "{}", "m.yag"],
    &["build", "{}", "-o", "out", "m.yag"],
];

fn with_level<'a>(command: &[&'a str], level: &'a [&'a str]) -> Vec<&'a str> {
    command
        .iter()
        .flat_map(|a| if *a == "{}" { level.to_vec() } else { vec![*a] })
        .collect()
}

#[test]
fn an_unknown_level_is_refused_on_every_command() {
    let dir = package("unknown");
    for command in COMMANDS {
        for level in [
            &["--level", "foo"][..],
            &["--level", "relase"],
            &["--level=foo"],
            &["--level", ""],
            &["--level", "Release"],
        ] {
            let args = with_level(command, level);
            let (code, out, err) = yan(&dir, &args);
            assert_eq!((code, out.as_str()), (Some(2), ""), "{args:?}: {err}");
            assert!(err.starts_with("error: "), "{args:?}: {err}");
            assert!(
                err.contains("[possible values: check, release, prove]"),
                "{args:?}: {err}"
            );
            assert!(!dir.join("out").exists(), "{args:?} wrote an executable");
        }
    }
    // `yan test` takes no `--level` and refuses it as a usage error too.
    let (code, out, err) = yan(&dir, &["test", "--level", "foo"]);
    assert_eq!((code, out.as_str()), (Some(2), ""), "{err}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn each_level_of_8_5_is_taken() {
    let dir = package("known");
    for level in ["check", "release", "prove"] {
        let joined = format!("--level={level}");
        for spelled in [&["--level", level][..], &[joined.as_str()]] {
            let run = with_level(COMMANDS[1], spelled);
            let (code, out, err) = yan(&dir, &run);
            assert_eq!((code, out.as_str()), (Some(0), "ran\n"), "{run:?}: {err}");
            let check = with_level(COMMANDS[0], spelled);
            let (code, _, err) = yan(&dir, &check);
            assert_eq!(code, Some(0), "{check:?}: {err}");
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}
