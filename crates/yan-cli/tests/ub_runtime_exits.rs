//! A runtime failure the checked interpreter reaches ends the run as the interpreter's does
//! (#4232), never the `yan` process from inside the runtime: under `yan test --ub` a task that
//! outlives a drain's cancel grace is the test's `shutdown` panic and the run goes on, a wait on
//! a busy actor inside a deadline scope times out there, and one that can neither park nor time
//! out is refused as not supported yet (E017) while the other tests still run. `yan run --ub`
//! ends as the interpreter does, and native code times out the wait as the interpreter does
//! rather than ending the run as not supported.

mod common;

use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use common::TempDir;

const PACKAGE: &str = r#"package: Package = Package(
    name="@ub/exits",
    version="0.1.0",
    yan="1.x",
    platform="cli",
    capabilities=["io", "nondet", "fault", "time"],
    edition="next",
)
"#;

/// Actors `A` and `H`, whose `hold` and `wait` keep their state while they wait on a channel,
/// and actor `B`, whose messages reach them while a task holds them: they run at `par concurrent`
/// quiescence, where no task can suspend. A message reaches `A` through send-only handles, and
/// `H` through a `Remote` handle shared before the block (R442), because a handle is move-only
/// and a sibling branch may not move the one a branch calls (E401, 9.2).
const ACTORS: &str = "class A:
    n: int

def get(var self: A) -> int:
    return self.n

def hold(var self: A, var rx: Receiver[int]) -> int fail Cancelled | Timeout:
    return rx.recv()? else 0

def add(var self: A, v: int):
    self.n += v

def total(var self: A) -> int:
    return self.n

class B:
    n: int

def pull(var rx: Receiver[int]) -> int fail Cancelled | Timeout:
    return rx.recv()? else 0

class H:
    rx: Receiver[int]

def wait(var self: H) -> int fail Cancelled | Timeout:
    return pull(&self.rx)?

def peek(var self: H) -> int:
    return 7

def poke(var self: B, h: Remote[Actor[H]], take tx: Sender[int]):
    out = tx
    v = -1
    with cluster = sim(1, 1):
        v = h.peek() else e -> -1
    out.send(v) else e -> None

def nudge(var self: B, s: SendOnly[A, Block], take tx: Sender[int]):
    out = tx
    actor.send(s).add(1) else e -> None
    out.send(2) else e -> None

def fill(s: SendOnly[A, Block], b: Actor[B], t: SendOnly[A, Block], take tx: Sender[int]):
    actor.send(s).add(10) else e -> None
    actor.send(b).nudge(t, tx) else e -> None

def stuck(var rx: Receiver[int]) -> None fail Timeout uses io, time, nondet:
    with timeout(60 * s):
        scope.current().drain(1 * s)
        r = rx.recv() else e -> -1
        io.print(f\"stuck {r}\")

def slow() -> None uses io, time:
    time.sleep(20 * s) else e -> None
    io.print(\"slow done\")

def abort() uses io, time, nondet:
    with time = virtual(time.now()):
        with sched = sequential():
            _, rx = Channel[int](1)
            par concurrent:
                stuck(&rx) else e -> None
                slow()

def send_in_scope() -> int fail Timeout uses nondet, time:
    a: Actor[A, Block] = actor.spawn(A(n=0), capacity=1)
    u = actor.send_only(a)
    t = actor.send_only(a)
    b = actor.spawn(B(n=0))
    tx, rx = Channel[int](1)
    r = -3
    with timeout(1 * s):
        par concurrent:
            r = a.hold(&rx) else e -> -2
            fill(u, b, t, tx)
    return r * 100 + (a.total() else e -> -1)

def send_busy() -> int uses nondet, time:
    a: Actor[A, Block] = actor.spawn(A(n=0), capacity=1)
    u = actor.send_only(a)
    t = actor.send_only(a)
    b = actor.spawn(B(n=0))
    tx, rx = Channel[int](1)
    r = -3
    par concurrent:
        r = a.hold(&rx) else e -> -2
        fill(u, b, t, tx)
    return r * 100 + (a.total() else e -> -1)

def call_busy() -> int uses nondet, time:
    tx, rx = Channel[int](1)
    h = actor.spawn(H(rx=rx))
    rh = h.share()
    b = actor.spawn(B(n=0))
    r = -3
    par concurrent:
        r = h.wait() else e -> -2
        actor.send(b).poke(rh, tx) else e -> None
    return r
";

/// Tests the interpreter gives a verdict: a `shutdown` panic, a send that times out at its
/// deadline scope's end (the message's send fails `Timeout`, so `A` adds 10 and not 11), and a
/// test after them.
const VERDICTS: &str = "def test_abort() uses io, time, nondet:
    abort()

def test_send_in_scope() uses nondet, time:
    assert (send_in_scope() else e -> -9) == 210

def test_after():
    assert 1 + 1 == 2
";

/// Tests the interpreter refuses as not supported yet: a wait on a busy actor that can neither
/// park nor time out, by a send and by a handler call.
const REFUSED: &str = "def test_send_busy() uses nondet, time:
    assert send_busy() == 210

def test_call_busy() uses nondet, time:
    assert call_busy() == -1

def test_after():
    assert 1 + 1 == 2
";

/// How long one run may take before it counts as a hang.
const LIMIT: Duration = Duration::from_secs(120);

/// The package: `tests/b.yag` ([`VERDICTS`]), `tests/c.yag` ([`REFUSED`]), and a `main` file
/// for each of `abort`, `send_in_scope` and `call_busy`, each after [`ACTORS`].
fn package(name: &str) -> TempDir {
    let dir = TempDir::new(&format!("yan-ub-exits-{name}"));
    std::fs::write(dir.join("package.yag"), PACKAGE).unwrap();
    std::fs::create_dir(dir.join("tests")).unwrap();
    let tests = dir.join("tests");
    std::fs::write(tests.join("b.yag"), format!("{ACTORS}\n{VERDICTS}")).unwrap();
    std::fs::write(tests.join("c.yag"), format!("{ACTORS}\n{REFUSED}")).unwrap();
    for (file, body) in [
        ("m_abort.yag", "    abort()\n"),
        ("m_send.yag", "    print(send_in_scope() else e -> -9)\n"),
        (
            "m_call.yag",
            "    with sched = sequential():\n        print(call_busy())\n",
        ),
    ] {
        let main = format!("{ACTORS}\ndef main() uses io, nondet, time:\n{body}");
        std::fs::write(dir.join(file), main).unwrap();
    }
    dir
}

/// `yan args` in `dir`, killed after [`LIMIT`]: the exit code, stdout and stderr.
fn yan(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let mut child = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > LIMIT {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("`yan {}` still ran after {LIMIT:?}", args.join(" "));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let out = child.wait_with_output().unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

#[test]
fn a_runtime_failure_under_ub_is_the_tests_verdict_as_on_the_interpreter() {
    let dir = package("test");
    let (code, plain, err) = yan(&dir, &["test", "--no-cache", "--only", "tests.b"]);
    assert_eq!(code, Some(1), "{plain}{err}");
    assert!(
        plain.contains(
            "FAIL tests.b.test_abort (proposed) failed: panic(shutdown): a task outlived the \
             cancel grace of a drained scope | output: slow done"
        ),
        "{plain}"
    );
    assert!(plain.ends_with("2 of 3 tests passed\n"), "{plain}");
    let (code, ub, err) = yan(&dir, &["test", "--no-cache", "--ub", "--only", "tests.b"]);
    assert_eq!(
        (code, ub.as_str(), err.as_str()),
        (
            Some(1),
            plain
                .replace("repro: yan test --only", "repro: yan test --ub --only")
                .as_str(),
            ""
        )
    );
}

#[test]
fn a_wait_on_a_busy_actor_that_cannot_wait_is_refused_under_ub_and_the_run_goes_on() {
    let dir = package("refused");
    // The interpreter refuses the run as not supported yet.
    let (code, _, err) = yan(
        &dir,
        &["test", "--no-cache", "--only", "tests.c.test_send_busy"],
    );
    assert_eq!(code, Some(2), "{err}");
    assert!(
        err.contains("not supported yet: a send that waits on a busy actor, in the interpreter"),
        "{err}"
    );
    // The checked interpreter refuses each such test (E017) and runs the next.
    let (code, out, err) = yan(&dir, &["test", "--no-cache", "--ub", "--only", "tests.c"]);
    assert_eq!(code, Some(1), "{out}{err}");
    for (t, what) in [
        ("test_send_busy", "a send"),
        ("test_call_busy", "a handler call"),
    ] {
        assert!(
            out.contains(&format!(
                "tests.c.{t}: `def` {what} that waits on a busy actor under `--ub`: not \
                 supported by this toolchain yet"
            )),
            "{out}"
        );
    }
    assert!(out.ends_with("1 of 1 tests passed\n"), "{out}");
}

#[test]
fn a_run_under_ub_and_native_code_end_as_the_interpreter() {
    let dir = package("run");
    // A task past a drain's cancel grace: the `shutdown` panic, exit 134, on every engine.
    let panic = "panic(shutdown): a task outlived the cancel grace of a drained scope";
    for engine in [
        &["run"][..],
        &["run", "--backend", "cranelift"],
        &["run", "--ub"],
    ] {
        let args = [engine, &["m_abort.yag"]].concat();
        let (code, out, err) = yan(&dir, &args);
        assert_eq!(
            (code, out.as_str()),
            (Some(134), "slow done\n"),
            "{args:?}: {err}"
        );
        assert_eq!(err.lines().next(), Some(panic), "{args:?}");
    }
    // A send that waits on a busy actor inside a deadline scope fails `Timeout` there, natively
    // too: it used to end native code as not supported.
    for engine in [
        &["run"][..],
        &["run", "--backend", "cranelift"],
        &["run", "--ub"],
    ] {
        let args = [engine, &["m_send.yag"]].concat();
        let (code, out, err) = yan(&dir, &args);
        assert_eq!(
            (code, out.as_str(), err.as_str()),
            (Some(0), "210\n", ""),
            "{args:?}"
        );
    }
    // A handler call that can neither wait nor time out is not supported, on every engine.
    for (engine, tail) in [
        (&["run"][..], ", in the interpreter"),
        (&["run", "--backend", "cranelift"], " in native code"),
        (&["run", "--ub"], ""),
    ] {
        let args = [engine, &["m_call.yag"]].concat();
        let (code, out, err) = yan(&dir, &args);
        assert_eq!(
            (code, out.as_str(), err.as_str()),
            (
                Some(2),
                "",
                format!(
                    "yan: not supported yet: a handler call that waits on a busy actor{tail}\n"
                )
                .as_str()
            ),
            "{args:?}"
        );
    }
}
