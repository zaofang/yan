//! `fs.read_dir` on the host gives every entry, a name that is not UTF-8 included, and
//! `fs.read_os` reads it, on every backend; `fs.list_dir` still fails `NotUnicode` there (R591).

mod common;

use std::process::Command;

#[test]
#[cfg(target_os = "linux")]
fn read_dir_reaches_a_name_that_is_not_utf8_on_every_backend() {
    use std::os::unix::ffi::OsStrExt;

    let dir = std::env::temp_dir().join(format!("yan-fs-read-dir-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("box")).unwrap();
    std::fs::create_dir_all(dir.join("inner/sub")).unwrap();
    std::fs::write(dir.join("box/a"), "A").unwrap();
    let odd = std::ffi::OsStr::from_bytes(b"b\xff");
    std::fs::write(dir.join("box").join(odd), "B").unwrap();
    std::fs::write(dir.join("inner/sub").join(odd), "S").unwrap();
    std::fs::write(
        dir.join("m.yag"),
        "pub def main() uses io, fs:\n    for e in fs.read_dir(\"box\") else []:\n        \
         io.print(f\"{e.name_os.bytes} {e.path_os.bytes} \
         {fs.read_os(e.path_os) else err -> err.reason}\")\n    \
         for p in fs.list_dir(\"box\") else err -> [Path(err.reason)]:\n        io.print(p.text())\n    \
         with fs = fs.sub(\"inner\"):\n        \
         io.print(fs.read_os(OsStr(bytes=b\"sub/b\\xff\")) else err -> err.reason)\n",
    )
    .unwrap();
    let run = |backend: &str| {
        let out = Command::new(common::yan())
            .args(["run", "--backend", backend, "m.yag"])
            .current_dir(&dir)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{backend}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    for backend in ["interp", "machine", "cranelift"] {
        assert_eq!(
            run(backend),
            "b'a' b'box/a' A\nb'b\\xff' b'box/b\\xff' B\nNotUnicode\nS\n",
            "{backend}"
        );
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
