//! `yan --backend cranelift test --explore` (R1657, RFC 0255 D1): the schedules that the explorer
//! tries on native code are those it tries on the interpreter, with the same verdicts.

mod common;

use std::process::Command;

use common::TempDir;

const PACKAGE: &str = "package: Package = Package(name=\"@t/explore\", version=\"1.0.0\", yan=\"1.x\", \
                       platform=\"cli\", edition=\"next\", capabilities=[\"io\", \"nondet\"])\n";

/// A rendezvous and a buffer, a lock, a `par` inside a task, a branch that ends by a failure, and
/// priorities.
const TESTS: &str = r#"
@explore(explore(400))
def test_rendezvous() uses nondet:
    tx, rx = Channel[int](0)
    par concurrent:
        for i in range(2):
            tx.send(i) else e -> None
        for j in range(2):
            assert (rx.recv() else e -> None) == j

@explore(explore(400))
def test_buffer() uses nondet:
    tx, rx = Channel[int](1)
    par concurrent:
        for i in range(3):
            tx.send(i) else e -> None
        for j in range(3):
            assert (rx.recv() else e -> None) == j

def bump(m: Mutex[int]) -> int uses nondet:
    g = m.lock()
    g.set(g.get() + 1)
    return g.get()

def add(m: Mutex[int], var tx: Sender[int]) -> None uses nondet:
    n = bump(m)
    tx.send(n) else e -> None

@explore(explore(400))
def test_lock_and_channel() uses nondet:
    m = Mutex[int](0)
    tx, rx = Channel[int](1)
    other, second = Channel[int](1)
    par concurrent:
        add(m, &tx)
        add(m, &other)
    assert (rx.recv() else e -> None) == 1
    assert (second.recv() else e -> None) == 2

def read_then_write(c: Atomic[int], by: int) -> None uses nondet:
    v = c.load(LoadOrdering.SeqCst())
    c.store(v + by, StoreOrdering.SeqCst())

@explore(explore(400))
def test_nested() uses nondet:
    c = Atomic[int](0)
    par concurrent:
        read_then_write(c, 1)
        for i in range(1):
            par concurrent:
                _ = c.fetch_add(2, Ordering.SeqCst())
                _ = c.fetch_add(4, Ordering.SeqCst())
    assert c.load(LoadOrdering.SeqCst()) != 5

@derive(Show)
class Bad:
    n: int

def leave(c: Atomic[int]) -> int fail Bad uses nondet:
    par concurrent:
        fail Bad(n=c.fetch_add(1, Ordering.SeqCst()))
        _ = c.fetch_add(10, Ordering.SeqCst())
    return 0

@explore(explore(400))
def test_failing_branch() uses nondet:
    c = Atomic[int](0)
    n = leave(c) else e -> e.n
    assert n == 0

@explore(pct(3, 60))
def test_pct() uses nondet:
    c = Atomic[int](0)
    par concurrent:
        read_then_write(c, 1)
        read_then_write(c, 2)
        read_then_write(c, 4)
    assert c.load(LoadOrdering.SeqCst()) == 7
"#;

fn explored(dir: &std::path::Path, backend: &str) -> (String, String) {
    let out = Command::new(common::yan())
        .args(["--backend", backend, "test", "--explore", "--no-cache"])
        .current_dir(dir)
        .output()
        .unwrap();
    let text = |b| String::from_utf8(b).unwrap();
    (text(out.stdout), text(out.stderr))
}

#[test]
fn native_code_is_explored_as_the_interpreter_is() {
    let dir = TempDir::new("yan-native-explore");
    std::fs::create_dir(dir.join("tests")).unwrap();
    std::fs::write(dir.join("package.yag"), PACKAGE).unwrap();
    std::fs::write(dir.join("tests/e.yag"), TESTS).unwrap();
    let (interp, err) = explored(&dir, "interp");
    assert!(interp.contains("explore tests.e.test_pct"), "{interp}{err}");
    assert!(interp.contains("counterexample: schedule"), "{interp}{err}");
    let (native, err) = explored(&dir, "cranelift");
    assert_eq!(native.replace("--backend cranelift ", ""), interp, "{err}");
}
