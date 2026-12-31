//! Reading an extern static (12.1, RFC 0243): each read loads what C has there then, on both
//! backends, from the module that declares it or another.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

fn write(dir: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(dir);
    for (rel, text) in files {
        let file = dir.join(rel);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }
    dir
}

fn yan(dir: &Path, args: &[&str]) -> String {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}

/// glibc's `clearenv` sets `environ` to NULL.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn a_read_sees_what_c_wrote() {
    let src = "unsafe extern \"C\" lib c link \"c\"
  safe static environ: Ptr[Ptr[c_char]]?
  unsafe clearenv() -> c_int

main() uses io, c =
  io.print(\"\\(environ is None)\")
  unsafe  -- safety: the program has one thread and keeps no environment pointer (6.8: targets live)
    let _ = clearenv()
  io.print(\"\\(environ is None)\")
";
    let dir = write("extern_static_changes", &[("ffi/t.yn", src)]);
    for backend in ["interp", "cranelift"] {
        let got = yan(&dir, &["run", "--backend", backend, "ffi/t.yn"]);
        assert_eq!(got, "False\nTrue\n", "{backend}");
    }
}

#[test]
fn another_module_reads_a_static() {
    let dir = write(
        "extern_static_modules",
        &[
            (
                "package.yag",
                "package: Package = Package(name=\"@t/s\", version=\"1.0.0\", yan=\"1.x\", \
                 platform=\"cli\", capabilities=[\"io\", \"c\"], allow_ffi=[\"@t/s\"])\n",
            ),
            (
                "ffi/clib.yn",
                "pub unsafe extern \"C\" lib c link \"c\"\n  safe static optind: c_int\n",
            ),
            (
                "src/main.yn",
                "use ffi.clib\n\nmain() uses io, c =\n  io.print(\"\\(clib.optind)\")\n",
            ),
        ],
    );
    for backend in ["interp", "cranelift"] {
        let got = yan(&dir, &["run", "--backend", backend, "src/main.yn"]);
        assert_eq!(got, "1\n", "{backend}");
    }
}

#[test]
fn yan_core_reads_a_static_by_a_call() {
    let src = "unsafe extern \"C\" lib c link \"c\"\n  safe static optind: c_int\n\n\
               next() -> c_int uses c = optind + 1\n";
    let dir = write("extern_static_core", &[("ffi/t.yn", src)]);
    let core = yan(&dir, &["view", "--as", "yir", "ffi/t.yn"]);
    assert!(core.contains("i32 = optind(cap c)"), "{core}");
}

/// A trace holds nothing of C yet (#4779), so a replay stops at the read and names it.
#[test]
fn a_replay_refuses_a_static_by_name() {
    let src = "unsafe extern \"C\" lib c link \"c\"\n  safe static optind: c_int\n\n\
               main() uses io, c =\n  io.print(\"\\(optind)\")\n";
    let dir = write("extern_static_replay", &[("ffi/t.yn", src)]);
    assert_eq!(
        yan(&dir, &["run", "--record", "t.trace", "ffi/t.yn"]),
        "1\n"
    );
    let said = yan(&dir, &["replay", "t.trace", "ffi/t.yn"]);
    assert!(said.contains("foreign call of `optind`"), "{said}");
}
