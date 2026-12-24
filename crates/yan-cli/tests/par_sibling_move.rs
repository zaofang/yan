//! A `par concurrent` arm that moves an actor handle while a sibling arm calls it (#4239). The
//! arms may run in either order or at once (9.2), so the arm's move reaches the sibling's call
//! whatever their source order: `yan check` reports E401 for both orders, as it does after the
//! block, and every engine refuses the program instead of running a use of a moved-from local.
//! With no sibling use the move is accepted and every engine prints what the interpreter does.

mod common;

use std::process::Command;

/// The program of #4239: the second arm moves `a` into a message to `b` while the first calls
/// a handler of `a`. `ARMS` is the block's two arms.
const PROGRAM: &str = "class A:
    n: int

def get(var self: A) -> int:
    return self.n

def hold(var self: A, var rx: Receiver[int]) -> int fail Cancelled | Timeout:
    return rx.recv()? else 0

def add(var self: A, v: int):
    self.n += v

class B:
    n: int

def poke(var self: B, a: Actor[A], take tx: Sender[int]):
    out = tx
    v = a.get() else e -> -1
    out.send(v) else e -> None

def nudge(var self: B, a: Actor[A, Block], take tx: Sender[int]):
    out = tx
    actor.send(a).add(1) else e -> None
    out.send(2) else e -> None

def busy_dl() -> int fail Timeout uses nondet, time:
    a = actor.spawn(A(n=0))
    b = actor.spawn(B(n=0))
    tx, rx = Channel[int](1)
    r = -3
    with timeout(1 * s):
        par concurrent:
ARMS    return r

def main() uses io, nondet, time:
    print(busy_dl() else e -> -9)
";

const CALL: &str = "            r = a.hold(&rx) else e -> -2\n";
const MOVE: &str = "            actor.send(b).poke(a, tx) else e -> None\n";
const RECV: &str = "            r = take_one(&rx) else e -> -2\n";
const TAKE_ONE: &str = "def take_one(var rx: Receiver[int]) -> int fail Cancelled | Timeout:\n    return rx.recv()? else 0\n\n";

fn run(dir: &std::path::Path, args: &[&str]) -> (Option<i32>, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.code(), text)
}

fn program(name: &str, arms: &str, extra: &str) -> common::TempDir {
    let dir = common::TempDir::new(name);
    let src = format!("{extra}{}", PROGRAM.replace("ARMS", arms));
    std::fs::write(dir.join("m.yag"), src).unwrap();
    dir
}

/// The arm that moves `a` comes after the arm that calls it: on main `yan check` accepted it,
/// the interpreter printed `-1` and `--ub` reported ub(8).
#[test]
fn a_move_in_a_later_arm_reaches_the_call_in_an_earlier_one() {
    let dir = program("yan-par-move-later", &format!("{CALL}{MOVE}"), "");
    let (code, text) = run(&dir, &["check", "m.yag"]);
    assert_eq!(code, Some(1), "{text}");
    assert!(
        text.contains("E401 m.yag:33:17") && text.contains("moved at 34:32"),
        "{text}"
    );
    for args in [&["run", "m.yag"][..], &["run", "--ub", "m.yag"]] {
        let (code, text) = run(&dir, args);
        assert_eq!(code, Some(1), "{args:?}: {text}");
        assert!(text.contains("E401"), "{args:?}: {text}");
    }
}

/// The source order the walk already saw: the same E401.
#[test]
fn a_move_in_an_earlier_arm_reaches_the_call_in_a_later_one() {
    let dir = program("yan-par-move-earlier", &format!("{MOVE}{CALL}"), "");
    let (code, text) = run(&dir, &["check", "m.yag"]);
    assert_eq!(code, Some(1), "{text}");
    assert!(
        text.contains("E401 m.yag:34:17") && text.contains("moved at 33:32"),
        "{text}"
    );
}

/// An arm may move a handle no sibling uses; every engine prints the interpreter's result.
#[test]
fn a_move_no_sibling_uses_is_accepted_and_runs_alike() {
    let dir = program("yan-par-move-alone", &format!("{RECV}{MOVE}"), TAKE_ONE);
    let (code, text) = run(&dir, &["check", "m.yag"]);
    assert_eq!(code, Some(0), "{text}");
    for args in [
        &["run", "m.yag"][..],
        &["run", "--ub", "m.yag"],
        &["run", "--backend", "machine", "m.yag"],
        &["run", "--backend", "cranelift", "m.yag"],
    ] {
        let (code, text) = run(&dir, args);
        assert_eq!((code, text.as_str()), (Some(0), "0\n"), "{args:?}");
    }
}
