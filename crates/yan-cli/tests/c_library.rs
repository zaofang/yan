//! `yan build --emit staticlib` and `cdylib`: C links the library and calls its `@export`
//! functions (12.7, RFC 0254).
#![cfg(unix)]

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/c_library");
const EXPORTS: [&str; 8] = [
    "yan_both",
    "yan_deep",
    "yan_mix",
    "yan_natural",
    "yan_neg",
    "yan_say",
    "yan_six",
    "yan_start",
];

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

fn build(file: &str, args: &[&str], out: &Path) -> Output {
    Command::new(common::yan())
        .args(["build", "-o"])
        .arg(out)
        .args(args)
        .arg(Path::new(DIR).join("src").join(file))
        .output()
        .unwrap()
}

/// The program of `host.c`, linked with the library of `src/lib.yn` that `kind` names.
fn host(dir: &Path, kind: &str) -> (PathBuf, PathBuf) {
    linked("host.c", "lib.yn", dir, kind)
}

fn linked(c: &str, yn: &str, dir: &Path, kind: &str) -> (PathBuf, PathBuf) {
    let lib = dir.join(if kind == "cdylib" { "l.so" } else { "l.a" });
    let built = build(yn, &["--emit", kind], &lib);
    assert!(built.status.success(), "{kind}: {}", text(&built.stderr));
    let exe = dir.join("host");
    let linked = Command::new("cc")
        .arg(Path::new(DIR).join(c))
        .arg(&lib)
        .args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(linked.status.success(), "{kind}: {}", text(&linked.stderr));
    (lib, exe)
}

/// The names of `file` that `nm` prints as defined functions.
fn functions(file: &Path, args: &[&str]) -> Vec<String> {
    let out = Command::new("nm").args(args).arg(file).output().unwrap();
    assert!(out.status.success(), "{}", text(&out.stderr));
    let text = text(&out.stdout);
    let of = |l: &str| {
        l.split_once(" T ")
            .map(|(_, n)| n.trim_start_matches('_').into())
    };
    text.lines().filter_map(of).collect()
}

/// Eight threads make the first call at once, and a failed `pre` ends the process.
#[test]
fn c_calls_the_exports_of_every_module() {
    for kind in ["staticlib", "cdylib"] {
        let dir = tempfile::tempdir().unwrap();
        let (_, exe) = host(dir.path(), kind);
        let want = include_str!("c_library/host.out");
        let ran = Command::new(&exe).output().unwrap();
        assert_eq!(text(&ran.stdout), want, "{kind}: {ran:?}");
        assert!(ran.status.success(), "{kind}: {ran:?}");
        let ran = Command::new(&exe).arg("pre").output().unwrap();
        assert_eq!(format!("{}end\n", text(&ran.stdout)), want, "{kind}");
        assert_eq!(ran.status.code(), Some(101), "{kind}: {ran:?}");
        assert!(text(&ran.stderr).starts_with("panic(contract"), "{ran:?}");
    }
}

/// Views, texts, lists, options, records, tuples, sums and failures, to C and back (RFC 0265).
#[test]
fn values_cross_in_memory() {
    for kind in ["staticlib", "cdylib"] {
        let dir = tempfile::tempdir().unwrap();
        let (_, exe) = linked("values.c", "values.yn", dir.path(), kind);
        let want = include_str!("c_library/values.out");
        let ran = Command::new(&exe).output().unwrap();
        assert_eq!(text(&ran.stdout), want, "{kind}: {ran:?}");
        assert!(ran.status.success(), "{kind}: {ran:?}");
        // What C passes and no value of Yan is.
        for (wrong, says) in [
            ("text", "text that C passed is not UTF-8"),
            ("length", "length that C passed is below 0"),
            ("list", "length that C passed is below 0"),
            ("char", "`char` that C passed is no Unicode scalar value"),
            ("tag", "tag that C passed names no variant"),
            ("union", "tag that C passed names no variant"),
        ] {
            let ran = Command::new(&exe).arg(wrong).output().unwrap();
            assert_eq!(text(&ran.stdout), want, "{kind} {wrong}");
            assert_eq!(ran.status.code(), Some(101), "{kind} {wrong}: {ran:?}");
            let said = text(&ran.stderr);
            assert!(
                said.starts_with("panic(conversion") && said.contains(says),
                "{wrong}: {said}"
            );
        }
    }
}

/// The signal handlers are the host's, so an overflow of the stack is a signal, not a panic.
#[test]
fn a_library_handles_no_signal() {
    use std::os::unix::process::ExitStatusExt;
    let dir = tempfile::tempdir().unwrap();
    let (_, exe) = host(dir.path(), "staticlib");
    let ran = Command::new(&exe).arg("deep").output().unwrap();
    assert!(ran.status.signal().is_some(), "{ran:?}");
    assert_eq!(text(&ran.stderr), "");
}

/// Two Yan libraries in one process must not take each other's runtime.
#[test]
#[cfg(target_os = "linux")]
fn a_shared_library_shows_its_exports_alone() {
    let dir = tempfile::tempdir().unwrap();
    let (lib, _) = host(dir.path(), "cdylib");
    assert_eq!(functions(&lib, &["-D", "--defined-only"]), EXPORTS);
}

#[test]
fn an_executable_has_none_of_the_names() {
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("app");
    let built = build("app.yn", &[], &exe);
    assert!(built.status.success(), "{}", text(&built.stderr));
    let ran = Command::new(&exe).output().unwrap();
    assert_eq!(text(&ran.stdout), "14\n");
    assert!(!functions(&exe, &[]).iter().any(|f| f == "yan_six"));
}

/// An export with one of these names would take its place in each library (R1656).
#[test]
fn no_export_takes_a_name_of_the_runtime() {
    let archive = common::yan().with_file_name("libyan_rt.a");
    let out = Command::new("nm").arg("-g").arg(&archive).output().unwrap();
    assert!(out.status.success(), "{}", text(&out.stderr));
    let listed = text(&out.stdout);
    let names: Vec<&str> = (listed.lines())
        .filter_map(|l| l.rsplit_once(' '))
        .filter(|(l, _)| l.trim_end().ends_with(|c: char| c.is_ascii_alphabetic()))
        .map(|(_, n)| match cfg!(target_os = "macos") {
            true => n.strip_prefix('_').unwrap_or(n),
            false => n,
        })
        .collect();
    assert!(names.contains(&"malloc"), "{}", names.len());
    let taken = (names.into_iter()).filter(|n| yan_core::attrs::is_c_name(n));
    assert_eq!(
        taken.collect::<Vec<_>>(),
        Vec::<&str>::new(),
        "add these with tools/c_names.py"
    );
}

#[test]
fn a_library_of_nothing_is_not_built() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("m.yn");
    std::fs::write(&file, "main() uses io =\n  io.print(\"x\")\n").unwrap();
    let out = dir.path().join("l.a");
    let built = build(file.to_str().unwrap(), &["--emit", "staticlib"], &out);
    assert_eq!(built.status.code(), Some(2), "{built:?}");
    let said = text(&built.stderr);
    assert!(said.contains("needs an `@export` function"), "{said}");
    assert!(!out.exists());
}
