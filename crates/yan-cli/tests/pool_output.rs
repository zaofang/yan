//! Plain `par` arms that print on stdout and stderr run on the native worker pool (RFC 0086,
//! #1632 item 5): the arms are outlined, and at every thread count native code writes both
//! streams as the interpreter does, in arm order.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

const PROGRAM: &str = "def busy(n: int) -> int:
    s = 0
    for i in range(n):
        s = (s + i * 7) % 1000003
    return s

def say(tag: str, n: int) uses io:
    i = 0
    while i < n:
        io.eprint(f\"err {tag}{i} {busy(20000 - 9000 * i)}\")
        io.print(f\"{tag}{i}\")
        i += 1

pub def main() uses io:
    par:
        say(\"a\", 2)
        io.eprint(\"b\")
        say(\"c\", 2)
        io.print(\"d\")
    io.eprint(\"end\")
";

fn file(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-pool-output-{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("pool_output.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    file
}

fn yan(name: &str, args: &[&str], threads: &str) -> Output {
    Command::new(common::yan())
        .args(args)
        .arg(file(name))
        .env("YAN_THREADS", threads)
        .output()
        .unwrap()
}

#[test]
fn printing_arms_are_outlined_for_the_pool() {
    let out = yan("view", &["view", "--as", "mir"], "1");
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("rt.pool_run("));
}

#[test]
fn pooled_arms_write_stdout_and_stderr_in_arm_order() {
    let interp = yan("run", &["run"], "1");
    assert!(interp.status.success());
    assert_eq!(
        String::from_utf8_lossy(&interp.stdout),
        "a0\na1\nc0\nc1\nd\n"
    );
    for threads in ["1", "2", "4"] {
        let native = yan("run", &["run", "--backend", "cranelift"], threads);
        assert_eq!(
            native.status.code(),
            interp.status.code(),
            "YAN_THREADS={threads}"
        );
        assert_eq!(native.stdout, interp.stdout, "YAN_THREADS={threads}");
        assert_eq!(native.stderr, interp.stderr, "YAN_THREADS={threads}");
    }
}
