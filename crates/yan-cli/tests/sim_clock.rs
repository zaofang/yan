//! A `std.sim` cluster test runs on the test's virtual clock whether or not it names `time` (7.3,
//! R960, R1082, RFC 0063 D3; #4194): its message delays advance the clock and never wait on the
//! host, and its partitions and heals are read from that clock, so one seed gives one outcome
//! and one fault plan on every run.
//!
//! `yan test --ub` binds the same clock (#4210): a time-free test whose drain grace ends runs it
//! on the virtual clock and never waits on the host.

mod common;

use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use common::TempDir;

const PACKAGE: &str = r#"package: Package = Package(
    name="@sim/clock",
    version="0.1.0",
    yan="1.x",
    platform="cli",
    capabilities=["io", "nondet", "fault", "cluster", "time"],
    edition="next",
)
"#;

/// The #4194 repro: a cluster test that uses `cluster` and `io` but not `time`, with seeded
/// partitions over its 400 calls. It fails on purpose, so its failure line carries the seed's
/// outcome and fault plan hash. Nothing in it waits, so its virtual clock stays at the binding
/// and no partition has begun: no call is lost.
const PARTITIONED: &str = "class Box:
    n: int

def put(var self: Box, v: int) -> int:
    self.n = v
    return v

@remote
def make(start: int) -> Box:
    return Box(n=start)

def test_count() uses cluster, io:
    with cluster = sim(2, 0, Faults(partition=2 * ms, heal=3 * ms)):
        a = cluster.spawn(ChildSpec(make, (0,)), placement=On(cluster.nodes()[1]))
        lost = 0
        for i in range(400):
            if (a.put(i) else e -> -1) != i:
                lost += 1
        print(f\"lost {lost}\")
        assert lost == -1
";

/// [`PARTITIONED`] with every message delayed up to 1 ms: the delays move the virtual clock
/// through the seeded partitions, so some calls are lost.
const PARTITIONED_DELAYED: &str = "class Box:
    n: int

def put(var self: Box, v: int) -> int:
    self.n = v
    return v

@remote
def make(start: int) -> Box:
    return Box(n=start)

def test_count() uses cluster, io:
    with cluster = sim(2, 0, Faults(delay=1 * ms, partition=20 * ms, heal=30 * ms)):
        a = cluster.spawn(ChildSpec(make, (0,)), placement=On(cluster.nodes()[1]))
        lost = 0
        for i in range(400):
            if (a.put(i) else e -> -1) != i:
                lost += 1
        print(f\"lost {lost}\")
        assert lost == -1
";

/// Ten calls across a cluster whose every message waits up to 2 s, in a test that does not name
/// `time`.
const DELAYED: &str = "class Box:
    n: int

def put(var self: Box, v: int) -> int:
    self.n = v
    return v

@remote
def make(start: int) -> Box:
    return Box(n=start)

def test_delays() uses cluster:
    with cluster = sim(2, 0, Faults(delay=2 * s)):
        a = cluster.spawn(ChildSpec(make, (0,)), placement=On(cluster.nodes()[1]))
        for i in range(10):
            assert (a.put(i) else e -> -1) == i
";

/// The same calls in a test that names `time`, failing with how far they moved the virtual clock:
/// the delays are drawn from the seed, pair and message number alone, so this is the sum
/// [`DELAYED`] would wait on a host clock.
const DELAYED_TIMED: &str = "class Box:
    n: int

def put(var self: Box, v: int) -> int:
    self.n = v
    return v

@remote
def make(start: int) -> Box:
    return Box(n=start)

def test_delays() uses cluster, time:
    t0 = time.monotonic()
    with cluster = sim(2, 0, Faults(delay=2 * s)):
        a = cluster.spawn(ChildSpec(make, (0,)), placement=On(cluster.nodes()[1]))
        for i in range(10):
            assert (a.put(i) else e -> -1) == i
    waited = time.monotonic().since(t0).nanos()
    assert waited == -1
";

/// Runs `yan test --no-cache` plus `flags` on `source` as `tests/<name>.yag`; the exit code,
/// the output and the wall time the run took.
fn run(name: &str, source: &str, flags: &[&str]) -> (Option<i32>, String, Duration) {
    // Tests run in parallel in one process, so each run gets a directory of its own.
    static RUNS: AtomicUsize = AtomicUsize::new(0);
    let run = RUNS.fetch_add(1, Ordering::Relaxed);
    let dir = TempDir::new(&format!("yan-sim-clock-{name}-{run}"));
    std::fs::write(dir.join("package.yag"), PACKAGE).unwrap();
    std::fs::create_dir(dir.join("tests")).unwrap();
    std::fs::write(dir.join("tests").join(format!("{name}.yag")), source).unwrap();
    let start = Instant::now();
    let out = Command::new(common::yan())
        .args(["test", "--no-cache"])
        .args(flags)
        .current_dir(&*dir)
        .output()
        .unwrap();
    let took = start.elapsed();
    let text = String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap();
    (out.status.code(), text, took)
}

/// The failure line of `yan test --sim --seed 7` on `source`, the same on each of five runs.
fn one_line(source: &str) -> String {
    let line = |text: &str| {
        text.lines()
            .find(|l| l.starts_with("FAIL tests.p.test_count "))
            .unwrap_or_else(|| panic!("no failure line\n{text}"))
            .to_owned()
    };
    let (code, text, _) = run("p", source, &["--sim", "--seed", "7"]);
    assert_eq!(code, Some(1), "{text}");
    let first = line(&text);
    assert!(first.contains("| seed: 7 | faults: "), "{first}");
    for _ in 0..4 {
        let (code, text, _) = run("p", source, &["--sim", "--seed", "7"]);
        assert_eq!(code, Some(1), "{text}");
        assert_eq!(line(&text), first, "seed 7 gave another outcome or plan");
    }
    first
}

#[test]
fn a_seed_gives_one_outcome_and_plan_without_time() {
    let line = one_line(PARTITIONED);
    assert!(line.contains("left is 0, right is -1"), "{line}");
    assert!(line.contains("| faults: af1349b9f5f9a1a6 |"), "{line}");
}

#[test]
fn delays_move_a_time_free_test_through_its_partitions() {
    let line = one_line(PARTITIONED_DELAYED);
    assert!(line.contains("left is 348, right is -1"), "{line}");
    assert!(line.contains("| faults: 6fd23b2000502518 |"), "{line}");
}

#[test]
fn sim_delays_do_not_wait_on_the_host() {
    let (code, text, _) = run("d", DELAYED_TIMED, &[]);
    assert_eq!(code, Some(1), "{text}");
    let waited: i128 = text
        .split("left is ")
        .nth(1)
        .and_then(|t| t.split(',').next())
        .unwrap_or_else(|| panic!("no waited figure\n{text}"))
        .parse()
        .unwrap();
    // Twenty messages, each delayed up to 2 s.
    assert!(waited >= 5_000_000_000, "the delays sum to {waited} ns");
    let (code, text, took) = run("d", DELAYED, &[]);
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("1 of 1 tests passed"), "{text}");
    assert!(
        took.as_nanos() * 4 < waited as u128,
        "the run took {took:?} for {waited} ns of delays\n{text}"
    );
}

/// Tests that do not name `time` and block on a channel nobody sends on after draining their
/// scope: the receive fails `Cancelled` when the drain's 30 s grace ends (R1126, R1127), which
/// the test's virtual clock reaches at once and a host clock only after 30 s. The property test
/// does so in each of its cases.
const DRAINED: &str = "def wait(var rx: Receiver[int]) -> str fail Cancelled | Timeout:
    return f\"{rx.recv()? else 0}\"

def drained() -> str uses nondet:
    tx, rx = Channel[int](1)
    scope.current().drain()
    r = wait(&rx) else e -> f\"{e}\"
    tx.send(1) else e -> None
    return r

def test_drained() uses nondet:
    assert drained() == \"Cancelled()\"

def test_drained_cases(n: int) uses nondet:
    assert drained() == \"Cancelled()\"
";

/// [`run`] on `source` as `tests/<name>.yag`, killed after `limit`: the exit code and output,
/// or `None` when the run was still going at `limit`.
fn run_within(
    name: &str,
    source: &str,
    flags: &[&str],
    limit: Duration,
) -> Option<(Option<i32>, String)> {
    static RUNS: AtomicUsize = AtomicUsize::new(0);
    let run = RUNS.fetch_add(1, Ordering::Relaxed);
    let dir = TempDir::new(&format!("yan-ub-clock-{name}-{run}"));
    std::fs::write(dir.join("package.yag"), PACKAGE).unwrap();
    std::fs::create_dir(dir.join("tests")).unwrap();
    std::fs::write(dir.join("tests").join(format!("{name}.yag")), source).unwrap();
    let mut child = Command::new(common::yan())
        .args(["test", "--no-cache"])
        .args(flags)
        .current_dir(&*dir)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > limit {
            child.kill().unwrap();
            child.wait().unwrap();
            return None;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let out = child.wait_with_output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap();
    Some((out.status.code(), text))
}

#[test]
fn a_time_free_ub_test_runs_its_drain_grace_on_the_virtual_clock() {
    let report = |flags: &[&str]| {
        let (code, text) = run_within("g", DRAINED, flags, Duration::from_secs(10))
            .unwrap_or_else(|| panic!("`yan test {flags:?}` waited on the host clock"));
        assert_eq!(code, Some(0), "{text}");
        assert!(text.contains("2 of 2 tests passed"), "{text}");
        text
    };
    let ub = report(&["--ub"]);
    for _ in 0..2 {
        assert_eq!(report(&["--ub"]), ub, "`--ub` gave another result");
    }
    // The interpreter binds the same clock (#4194), so both engines give one result.
    assert_eq!(report(&[]), ub);
}
