//! A `par` arm that overflows its stack ends the program with the `stack` panic, and what the
//! block held for arms it had not joined is not written (RFC 0210 D4, R1515, #4260): the
//! interpreter and the machine hold a plain `par`'s output to its join, as native code's pool
//! does. Any other panic writes what the arms up to it wrote (R1088), and a block left by
//! `return` writes what it held when its frame ends.

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};

const DOWN: &str = "def down(n: int) -> int:
    if n == 0:
        return 0
    return down(n - 1) + 1

def at(xs: list[int], i: int) -> int:
    return xs[i]

def say(tag: str) uses io:
    io.print(tag)
    io.eprint(f\"e{tag}\")
";

/// How each engine runs: the interpreter, the machine, the checked machine, and native code on
/// the pool (more than one worker; one worker runs the arms inline, #4260 item 1).
const ENGINES: [(&[&str], &str); 4] = [
    (&[], "1"),
    (&["--backend", "machine"], "1"),
    (&["--ub"], "1"),
    (&["--backend", "cranelift"], "4"),
];

fn file(name: &str, main: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-par-stack-overflow-{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("m.yag");
    std::fs::write(&file, format!("{DOWN}\n{main}")).unwrap();
    file
}

fn run(file: &PathBuf, flags: &[&str], threads: &str) -> Output {
    Command::new(common::yan())
        .arg("run")
        .args(flags)
        .arg(file)
        .env("YAN_THREADS", threads)
        .output()
        .unwrap()
}

/// Every engine exits 101 with `stdout` and a stderr whose first line is `panic` and whose
/// lines before it are `before`.
fn agree(name: &str, main: &str, stdout: &str, before: &str, panic: &str) {
    let f = file(name, main);
    for (flags, threads) in ENGINES {
        let out = run(&f, flags, threads);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(101), "{flags:?}: {err}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), stdout, "{flags:?}");
        let (head, rest) = err.split_at(err.find("panic(").expect("a panic line"));
        assert_eq!(head, before, "{flags:?}");
        assert_eq!(rest.lines().next(), Some(panic), "{flags:?}");
    }
}

#[test]
fn an_overflowing_arm_writes_nothing_the_block_held() {
    agree(
        "overflow",
        "pub def main() uses io:
    io.print(\"start\")
    par:
        say(\"a\")
        x = down(1000000000)
        say(\"c\")
    io.print(f\"{x}\")
",
        "start\n",
        "",
        "panic(stack): the stack overflowed",
    );
}

#[test]
fn another_panic_writes_the_arms_up_to_it() {
    agree(
        "bounds",
        "pub def main() uses io:
    io.print(\"start\")
    par:
        say(\"a\")
        x = at([1, 2, 3], 5)
        say(\"c\")
    io.print(f\"{x}\")
",
        "start\na\n",
        "ea\n",
        "panic(bounds): index 5 is out of range for length 3",
    );
}

#[test]
fn a_block_left_by_return_writes_what_it_held() {
    agree(
        "return",
        "def early() -> int uses io:
    par:
        say(\"x\")
        return 1
    return 0

pub def main() uses io:
    io.print(f\"{early()}\")
    io.print(f\"{down(1000000000)}\")
",
        "x\n1\n",
        "ex\n",
        "panic(stack): the stack overflowed",
    );
}
