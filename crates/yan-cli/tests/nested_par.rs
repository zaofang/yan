//! A `par concurrent` in a function that a task calls waits as one in the task's own frame does
//! (9.1, R390, #5131): it gives way to the block around it, and the function keeps its parameters.

mod common;

use std::process::Command;

use common::TempDir;

/// The output of `text` on each engine, which must be `want`.
fn prints(name: &str, text: &str, want: &str) {
    let dir = TempDir::new(&format!("yan-nested-par-{name}"));
    std::fs::write(dir.join("m.yag"), text).unwrap();
    let run = |mut c: Command| {
        let out = c.current_dir(&*dir).output().unwrap();
        let all = [out.stdout, out.stderr].concat();
        String::from_utf8_lossy(&all).into_owned()
    };
    let yan = |args: &[&str]| {
        let mut c = Command::new(common::yan());
        c.args(args);
        c
    };
    for backend in ["interp", "cranelift", "machine"] {
        let args = ["run", "--backend", backend, "m.yag"];
        assert_eq!(run(yan(&args)), want, "{backend}");
    }
    assert_eq!(run(yan(&["run", "--ub", "m.yag"])), want);
    run(yan(&["build", "-o", "m", "m.yag"]));
    assert_eq!(run(Command::new(dir.join("m"))), want, "built");
}

#[test]
fn a_receiver_and_a_number_lent_to_the_function() {
    prints(
        "lent",
        r#"
def get(var rx: Receiver[int]) -> int:
    return (rx.recv() else e -> None) else -1

def inner(var rx: Receiver[int], var n: int) -> None uses io:
    par concurrent:
        for i in range(2):
            io.print(f"got {get(&rx)}")
        io.print("idle")
    n += 1

pub def main() uses io:
    with sched = sequential():
        tx, rx = Channel[int](0)
        n = 40
        par concurrent:
            inner(&rx, &n)
            for i in range(2):
                tx.send(i) else e -> None
        io.print(f"{n}")
"#,
        "idle\ngot 0\ngot 1\n41\n",
    );
}

#[test]
fn an_atomic_two_functions_deep() {
    prints(
        "deep",
        r#"
def low(a: Atomic[uint32], name: str) -> int uses io, nondet:
    par concurrent:
        a.wait(0, LoadOrdering.SeqCst()) else e -> None
        io.print(name)
    return len(name)

def mid(a: Atomic[uint32], name: str) -> int uses io, nondet:
    n = 0
    par concurrent:
        n = low(a, name + "!")
        io.print("mid")
    return n

pub def main() uses io, nondet:
    with sched = sequential():
        a = Atomic[uint32](0)
        n = 0
        par concurrent:
            n = mid(a, "low")
            for i in range(1):
                a.store(1, StoreOrdering.SeqCst())
                a.notify_all()
        io.print(f"{n}")
"#,
        "low!\nmid\n4\n",
    );
}

/// The branch that fails comes last, so the shield is held when the cancellation arrives.
#[test]
fn a_shield_in_the_function_holds_the_cancellation() {
    prints(
        "shield",
        r#"
@derive(Show)
class Bad:
    n: int

def hold(a: Atomic[uint32]) -> None fail Cancelled | Timeout | ShieldTimeout uses io, nondet, shield, time:
    with shield(1 * s):
        a.wait(0, LoadOrdering.Acquire()) else e -> io.print(f"caught {e}")
    a.wait(0, LoadOrdering.Acquire())?
    io.print("unreachable")

def boom(n: int) -> None fail Bad:
    fail Bad(n=n)

def idle() -> None:
    pass

def inner(a: Atomic[uint32]) -> None fail Cancelled | Timeout | ShieldTimeout uses io, nondet, shield, time:
    par concurrent:
        hold(a)?
        idle()

def run() -> str fail Cancelled | Timeout | ShieldTimeout | Bad uses io, nondet, shield, time:
    a = Atomic[uint32](0)
    par concurrent:
        inner(a)?
        boom(7)?
    return "ok"

pub def main() uses io, nondet, shield, time:
    with time = virtual(time.now()):
        with sched = sequential():
            io.print(run() else err -> f"{err}")
"#,
        "caught Timeout()\nBad(n=7)\n",
    );
}
