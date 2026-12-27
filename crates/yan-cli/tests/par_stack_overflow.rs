//! A `par` arm that overflows its stack ends the program with the `stack` panic, and what the
//! block held for arms it had not joined is not written (RFC 0210 D4, R1515, #4260, #4270):
//! every engine holds a plain `par`'s output to its join, whether native code runs its arms on
//! the pool or inline (one worker, one arm, a `par` nested in a pool arm), and log and metrics
//! lines with it. Any other panic writes what the arms up to it wrote (R1088), a block left by
//! `return` writes what it held, and a `par concurrent` task's writes go out at once (9.2).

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
/// the pool (more than one worker) and inline (one worker, #4270).
const ENGINES: [(&[&str], &str); 5] = [
    (&[], "1"),
    (&["--backend", "machine"], "1"),
    (&["--ub"], "1"),
    (&["--backend", "cranelift"], "4"),
    (&["--backend", "cranelift"], "1"),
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

#[test]
fn an_overflow_in_a_one_arm_par_writes_nothing_it_held() {
    // One arm runs inline at every worker count (#4270).
    agree(
        "one-arm",
        "def one() -> int uses io:
    say(\"a\")
    return down(1000000000)

pub def main() uses io:
    io.print(\"start\")
    par:
        x = one()
    io.print(f\"{x}\")
",
        "start\n",
        "",
        "panic(stack): the stack overflowed",
    );
}

#[test]
fn a_par_nested_in_a_pool_arm_writes_nothing_after_an_overflow() {
    agree(
        "nested",
        "def inner() -> int uses io:
    par:
        say(\"a\")
        y = down(1000000000)
    return y

pub def main() uses io:
    io.print(\"start\")
    par:
        x = inner()
        say(\"b\")
    io.print(f\"{x}\")
",
        "start\n",
        "",
        "panic(stack): the stack overflowed",
    );
}

#[test]
fn log_and_metrics_lines_are_held_with_print() {
    agree(
        "log",
        "pub def main() uses io:
    io.print(\"start\")
    with log = log_stdout():
        with metrics = metrics_stdout():
            par:
                log.info(\"a\")
                metrics.counter(\"n\", 1)
                x = down(1000000000)
            io.print(f\"{x}\")
",
        "start\n",
        "",
        "panic(stack): the stack overflowed",
    );
}

#[test]
fn a_task_writes_at_once_while_another_task_s_par_holds() {
    // Task 0's `par` waits on task 1, whose writes go out before the `par` joins (9.2).
    let f = file(
        "task",
        "pub def main() uses io:
    with sched = sequential():
        tx, rx = Channel[int](0)
        par concurrent:
            for i in range(1):
                par:
                    say(\"a\")
                    v = rx.recv() else e -> -1
                io.print(f\"got {v}\")
            for j in range(1):
                say(\"b\")
                tx.send(5) else e -> io.print(\"send cancelled\")
                say(\"c\")
",
    );
    for (flags, threads) in ENGINES {
        let out = run(&f, flags, threads);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {err}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            "b\nc\na\ngot 5\n",
            "{flags:?}"
        );
        assert_eq!(err, "eb\nec\nea\n", "{flags:?}");
    }
}
