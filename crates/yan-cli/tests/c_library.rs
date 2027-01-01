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

/// Writes the header of `src/yn` as `lib.h` in `dir`.
fn bound(yn: &str, dir: &Path) -> Output {
    Command::new(common::yan())
        .args(["bind", "--lang", "c", "-o"])
        .arg(dir.join("lib.h"))
        .arg(Path::new(DIR).join("src").join(yn))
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
    let header = bound(yn, dir);
    assert!(header.status.success(), "{}", text(&header.stderr));
    let exe = dir.join("host");
    let linked = Command::new("cc")
        .args(["-std=gnu11", "-Wall", "-Werror", "-I"])
        .arg(dir)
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

/// Each header that `yan bind` writes is C99, C11 and C++, and its types lie as its asserts say.
#[test]
fn a_header_is_of_c_and_of_cpp() {
    for yn in ["lib.yn", "values.yn", "world.yn"] {
        let dir = tempfile::tempdir().unwrap();
        let header = bound(yn, dir.path());
        assert!(header.status.success(), "{}", text(&header.stderr));
        let twice = "#include \"lib.h\"\n#include \"lib.h\"\nint one;\n";
        for (file, standard) in [("a.c", "c99"), ("a.c", "c11"), ("a.cc", "c++11")] {
            std::fs::write(dir.path().join(file), twice).unwrap();
            let out = Command::new("cc")
                .arg(format!("-std={standard}"))
                .args([
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-pedantic",
                    "-c",
                    file,
                    "-o",
                    "a.o",
                ])
                .current_dir(dir.path())
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{yn} {standard}: {}",
                text(&out.stderr)
            );
        }
    }
}

/// What an export reaches is what C granted the world that it passes (R672, RFC 0266).
#[test]
fn an_export_reaches_what_its_world_grants() {
    for kind in ["staticlib", "cdylib"] {
        let dir = tempfile::tempdir().unwrap();
        let (_, exe) = linked("world.c", "world.yn", dir.path(), kind);
        std::fs::create_dir(dir.path().join("in")).unwrap();
        std::fs::write(dir.path().join("in/a"), "abc").unwrap();
        std::fs::write(dir.path().join("out"), "wxyz").unwrap();
        let host = |args: &[&str]| {
            let mut host = Command::new(&exe);
            host.args(args).current_dir(dir.path()).output().unwrap()
        };
        let want = include_str!("c_library/world.out");
        let ran = host(&[]);
        assert_eq!(text(&ran.stdout), want, "{kind}: {ran:?}");
        assert!(ran.status.success(), "{kind}: {ran:?}");
        for (wrong, says) in [
            ("none", "does not grant `io`"),
            ("null", "does not grant `io`"),
            ("part", "does not grant `io`"),
            ("grant", "no text or an empty one"),
            ("made", "of a library that another yan built"),
        ] {
            let ran = host(&[wrong]);
            assert_eq!(text(&ran.stdout), want, "{kind} {wrong}");
            assert_eq!(ran.status.code(), Some(101), "{kind} {wrong}: {ran:?}");
            assert!(text(&ran.stderr).contains(says), "{kind} {wrong}: {ran:?}");
        }
    }
}

/// A world owns its handlers: many worlds, and one world on many threads that end, take no more memory (RFC 0266 D3).
#[test]
#[cfg(target_os = "linux")]
fn worlds_and_threads_that_end_leave_nothing() {
    let dir = tempfile::tempdir().unwrap();
    let (_, exe) = linked("worlds.c", "world.yn", dir.path(), "cdylib");
    std::fs::write(dir.path().join("a"), "abc").unwrap();
    let ran = Command::new(&exe).current_dir(dir.path()).output().unwrap();
    assert_eq!(text(&ran.stdout), "no more\n", "{ran:?}");
}

/// C passes a world to every export with a capability, so the library has the functions that make one, also where
/// no grant is asked (R1679).
#[test]
#[cfg(target_os = "linux")]
fn a_library_that_asks_for_no_grant_has_the_worlds() {
    for cap in ["nondet", "alloc"] {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("one.yn");
        let text_of = format!(
            "--- One more.\n@export\npub one_more(n: int) -> int uses {cap} =\n  ex one_more(1) == 2\n  n + 1\n"
        );
        std::fs::write(&src, text_of).unwrap();
        let lib = dir.path().join("l.so");
        let built = build(src.to_str().unwrap(), &["--emit", "cdylib"], &lib);
        assert!(built.status.success(), "{cap}: {}", text(&built.stderr));
        let mut want: Vec<String> = yan_rt::world::SYMBOLS.map(str::to_owned).into();
        want.insert(0, "one_more".to_owned());
        assert_eq!(functions(&lib, &["-D", "--defined-only"]), want, "{cap}");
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
