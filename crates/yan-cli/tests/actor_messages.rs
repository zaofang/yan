//! A message that runs inside another one's wait leaves the outer one's actor as it found it (9.6,
//! R813, #5134).

mod common;

use std::process::Command;

use common::TempDir;

fn prints(name: &str, text: &str, want: &str) {
    let dir = TempDir::new(&format!("yan-actor-messages-{name}"));
    std::fs::write(dir.join("m.yag"), text).unwrap();
    for args in [
        &["run", "m.yag"][..],
        &["run", "--backend", "cranelift", "m.yag"],
        &["run", "--ub=deny-leaks", "m.yag"],
    ] {
        let out = Command::new(common::yan())
            .args(args)
            .current_dir(&*dir)
            .output()
            .unwrap();
        let all = [out.stdout, out.stderr].concat();
        assert_eq!(String::from_utf8_lossy(&all), want, "{args:?}");
    }
}

/// `slow` waits for the channel, so the message of `b`, which sends, runs inside it.
#[test]
fn an_actor_whose_message_waited_runs_the_next_one() {
    prints(
        "waits",
        r#"
class A:
    n: int

def slow(var self: A, take rx: Receiver[int]):
    own = rx
    _ = own.recv() else e -> None
    self.n += 1

def add(var self: A, v: int):
    self.n += v

def total(var self: A) -> int:
    return self.n

class B:
    n: int

def nudge(var self: B, take tx: Sender[int]):
    own = tx
    own.send(2) else e -> None

pub def main() uses io, nondet:
    a = actor.spawn(A(n=0))
    b = actor.spawn(B(n=0))
    tx, rx = Channel[int](1)
    actor.send(a).slow(rx) else e -> None
    actor.send(b).nudge(tx) else e -> None
    actor.send(a).add(10) else e -> None
    io.print(f"{a.total() else e -> -1}")
    actor.send(a).add(10) else e -> None
    io.print(f"{a.total() else e -> -1}")
"#,
        "11\n21\n",
    );
}

/// The call in `note` crashes its actor, so the supervisor's restart runs inside the message.
#[test]
fn an_actor_whose_message_restarted_another_runs_the_next_one() {
    prints(
        "restarts",
        r#"
class Counter:
    n: int

def counter(n: int) -> Counter:
    return Counter(n=n)

def add(var self: Counter, by: int) -> int fail str:
    if by < 0:
        fail "negative"
    self.n += by
    return self.n

class Log:
    n: int

def note(var self: Log, c: Actor[Counter]):
    self.n += c.add(-1) else -5

def more(var self: Log, v: int):
    self.n += v

def total(var self: Log) -> int:
    return self.n

def main() uses io:
    with supervisor(actor.one_for_one(intensity=3)):
        first = actor.spawn(Log(n=0))
        c = actor.start(ChildSpec(counter, (10,), restart=permanent))
        b = actor.spawn(Log(n=100))
        actor.send(b).note(c) else e -> None
        print(b.total() else -1)
        actor.send(b).more(10) else e -> None
        print(b.total() else -1)
        actor.send(first).more(7) else e -> None
        print(first.total() else -1)
"#,
        "95\n105\n7\n",
    );
}
