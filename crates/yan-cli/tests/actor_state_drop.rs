//! An actor's state is dropped when the actor stops (9.6, #4219): at a scope's end, at `main`'s
//! or a test's return, and when a crash stops it before a restart. The checked machine reports
//! no W862 for a state that holds a list or a string (R1098, R1380), native code ends with no
//! runtime block live, and every backend prints what the interpreter does.

mod common;

use std::process::Command;

/// A sim cluster actor whose state is a generic record holding a `list[int]`, in a group (the
/// program of #4219).
const CLUSTER: &str = "class Cell[T]:
    v: T

@remote
def make(start: int) -> Cell[list[int]]:
    return Cell(v=[start, start, start])

pub def main() -> None uses io, cluster:
    with cluster = sim(2, 3):
        a = cluster.spawn(ChildSpec(make, (1,), restart=temporary), placement=On(cluster.nodes()[1]))
        g: Group[Remote[Actor[Cell[list[int]]]]] = cluster.group(\"w\")
        g.join(a)
        io.print(f\"{len(g.members())}\")
";

/// Local actors: `one_for_all` restarts drop each stopped child's state, and a root child's
/// state is dropped when `main` returns.
const LOCAL: &str = "class Bag:
    xs: list[int]
    name: str

def bag(n: int) -> Bag:
    return Bag(xs=[n, n], name=f\"b{n}\")

def add(var self: Bag, by: int) -> int fail str:
    if by < 0:
        fail \"negative\"
    self.xs.append(by)
    return len(self.xs)

def main() uses io:
    with supervisor(actor.one_for_all()):
        a = actor.start(ChildSpec(bag, (0,)))
        b = actor.start(ChildSpec(bag, (100,)))
        print(b.add(5) else -1)
        print(a.add(-1) else -1)
        print(b.add(0) else -1)
    c = actor.spawn(Bag(xs=[1], name=\"c\"))
    print(c.add(2) else -1)
";

fn run(dir: &std::path::Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn check(name: &str, src: &str, expect: &str) {
    let dir = common::TempDir::new(name);
    std::fs::write(dir.join("m.yag"), src).unwrap();
    let (code, out, err) = run(&dir, &["run", "m.yag"]);
    assert_eq!((code, out.as_str()), (Some(0), expect), "interp: {err}");
    let (code, o, e) = run(&dir, &["run", "--ub", "m.yag"]);
    assert_eq!((code, o.as_str()), (Some(0), expect), "--ub: {e}");
    assert!(!e.contains("W862"), "--ub reports a leak: {e}");
    let (code, o, e) = run(&dir, &["run", "--ub=deny-leaks", "m.yag"]);
    assert_eq!(
        (code, o.as_str()),
        (Some(0), expect),
        "--ub=deny-leaks: {e}"
    );
    let (code, o, e) = run(&dir, &["run", "--backend", "machine", "m.yag"]);
    assert_eq!((code, o.as_str()), (Some(0), expect), "machine: {e}");
    let (code, o, e) = run(
        &dir,
        &["run", "--backend", "cranelift", "--report-live", "m.yag"],
    );
    assert_eq!((code, o.as_str()), (Some(0), expect), "cranelift: {e}");
    assert!(e.contains("live: 0"), "cranelift leaves blocks live: {e}");
}

#[test]
fn a_sim_cluster_actor_drops_its_list_state_when_the_cluster_ends() {
    check("yan-actor-drop-cluster", CLUSTER, "1\n");
}

#[test]
fn local_actors_drop_their_state_at_restart_scope_end_and_main_return() {
    check("yan-actor-drop-local", LOCAL, "3\n-1\n3\n2\n");
}

/// `yan test --ub` reports no W862 on a test whose actor's state holds a list (R1380).
#[test]
fn a_ub_test_whose_actor_holds_a_list_reports_no_leak() {
    let dir = common::TempDir::new("yan-actor-drop-test");
    std::fs::write(
        dir.join("m.yag"),
        "class Box:
    v: list[int]

def size(var self: Box) -> int:
    return len(self.v)

def test_actor_list_state():
    c = actor.spawn(Box(v=[1, 2, 3]))
    assert (c.size() else -1) == 3
",
    )
    .unwrap();
    let (code, out, err) = run(&dir, &["test", "--ub", "--no-cache"]);
    let text = out + &err;
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("1 of 1 tests passed"), "{text}");
    assert!(!text.contains("W862"), "{text}");
}
