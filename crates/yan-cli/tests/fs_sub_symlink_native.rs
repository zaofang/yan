//! `fs.sub` and `fs.only` in native code do not follow a symlink out of their directory (R674).

mod common;

use std::process::Command;

#[test]
#[cfg(unix)]
fn native_fs_derived_handlers_refuse_symlink_out_of_the_grant() {
    let dir = std::env::temp_dir().join(format!("yan-fs-native-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("box")).unwrap();
    std::fs::write(dir.join("secret"), "SECRET").unwrap();
    std::fs::write(dir.join("box/ok"), "fine").unwrap();
    std::os::unix::fs::symlink(dir.join("secret"), dir.join("box/link")).unwrap();
    std::fs::write(
        dir.join("m.yag"),
        "pub def main() uses io, fs:\n    with fs = fs.sub(\"box\"):\n        io.print(fs.read(\"link\") else e -> e.reason)\n        io.print(fs.read(\"ok\") else e -> e.reason)\n    with fs = fs.only(read=[\"box\"]):\n        io.print(fs.read(\"box/link\") else e -> e.reason)\n        io.print(fs.read(\"box/ok\") else e -> e.reason)\n",
    )
    .unwrap();
    let run = |backend: &str| {
        let out = Command::new(common::yan())
            .args(["run", "--backend", backend, "m.yag"])
            .current_dir(&dir)
            .output()
            .unwrap();
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let reference = run("interp");
    assert_eq!(reference, "not granted\nfine\nnot granted\nfine\n");
    assert_eq!(run("cranelift"), reference);
    std::fs::remove_dir_all(&dir).unwrap();
}
