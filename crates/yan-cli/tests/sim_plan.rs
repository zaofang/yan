//! The fault plan hash of a failing `yan test --sim` run names the faults that fired (18.4, R1083,
//! RFC 0070 D2; #4128): the drops, partitions and delays a `std.sim` cluster puts on its messages
//! are in the plan beside the `fault.maybe` points, so failures under different cluster faults
//! print different hashes, and one seed prints one hash on every run. The programs are the
//! cluster planted bugs of #4114 (`tests/planted/`).

mod common;

use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use common::TempDir;

const PACKAGE: &str = r#"package: Package = Package(
    name="@planted/bugs",
    version="0.1.0",
    yan="1.x",
    platform="cli",
    capabilities=["io", "nondet", "fault", "cluster", "time"],
    edition="next",
)
"#;

/// The hash of a plan in which nothing fired: the BLAKE3 prefix of empty input.
const EMPTY_PLAN: &str = "af1349b9f5f9a1a6";

/// The cluster planted bugs: fixture name, source and the test the bug fails.
const CLUSTER: [(&str, &str, &str); 3] = [
    (
        "cluster_drop",
        include_str!("planted/cluster_drop.yag"),
        "test_one_bump",
    ),
    (
        "cluster_delay",
        include_str!("planted/cluster_delay.yag"),
        "test_read_sees_value",
    ),
    (
        "cluster_partition",
        include_str!("planted/cluster_partition.yag"),
        "test_write_lands",
    ),
];

/// The failure line `yan test --sim=32` prints for the planted bug, and its seed and plan hash.
fn swept(name: &str, source: &str, test: &str, flags: &[&str]) -> (String, String, String) {
    // Tests run in parallel in one process, so each run gets a directory of its own.
    static RUNS: AtomicUsize = AtomicUsize::new(0);
    let run = RUNS.fetch_add(1, Ordering::Relaxed);
    let dir = TempDir::new(&format!("yan-sim-plan-{name}-{run}"));
    std::fs::write(dir.join("package.yag"), PACKAGE).unwrap();
    std::fs::create_dir(dir.join("tests")).unwrap();
    std::fs::write(dir.join("tests").join(format!("{name}.yag")), source).unwrap();
    let id = format!("tests.{name}.{test}");
    let out = Command::new(common::yan())
        .args(["test", "--no-cache", "--only", &id])
        .args(flags)
        .current_dir(&*dir)
        .output()
        .unwrap();
    let text = String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap();
    assert_eq!(
        out.status.code(),
        Some(1),
        "{name}: the sweep must fail\n{text}"
    );
    let line = text
        .lines()
        .find(|l| l.starts_with(&format!("FAIL {id} ")))
        .unwrap_or_else(|| panic!("{name}: no failure line\n{text}"))
        .to_owned();
    let field = |key: &str| {
        line.split(" | ")
            .find_map(|f| f.strip_prefix(key))
            .unwrap_or_else(|| panic!("{name}: no `{key}` in {line}"))
            .to_owned()
    };
    let (seed, plan) = (field("seed: "), field("faults: "));
    (line, seed, plan)
}

#[test]
fn cluster_failures_print_the_faults_that_fired() {
    let plans: Vec<(&str, String)> = CLUSTER
        .iter()
        .map(|(name, source, test)| (*name, swept(name, source, test, &["--sim=32"]).2))
        .collect();
    for (name, plan) in &plans {
        assert_ne!(
            plan, EMPTY_PLAN,
            "{name}: the cluster faults of the failing run are not in its plan"
        );
    }
    for (i, (a, pa)) in plans.iter().enumerate() {
        for (b, pb) in &plans[i + 1..] {
            assert_ne!(pa, pb, "{a} and {b} fail under different faults");
        }
    }
}

#[test]
fn a_seed_prints_one_plan_hash_on_every_run() {
    for (name, source, test) in CLUSTER {
        let (line, seed, plan) = swept(name, source, test, &["--sim=32"]);
        for _ in 0..2 {
            assert_eq!(
                swept(name, source, test, &["--sim=32"]).0,
                line,
                "{name}: the sweep reports another failure"
            );
        }
        // The repro runs the one seed, with the same faults.
        let (_, s, p) = swept(name, source, test, &["--sim", "--seed", &seed]);
        assert_eq!((s, p), (seed, plan), "{name}: the repro names other faults");
    }
}

/// A monitor told that a partitioned node is down (RFC 0063 D7) has met a fault, though no
/// message crossed the cut: the plan names it.
#[test]
fn a_node_down_from_a_partition_is_in_the_plan() {
    let source = r#"class Box:
    n: int

@remote
def make(start: int) -> Box:
    return Box(n=start)

def test_watch() uses cluster, time:
    with cluster = sim(2, 3, Faults(cuts=[Cut(at=2 * s, heal=5 * s, side=set([0]))])):
        a = cluster.spawn(ChildSpec(make, (0,)), placement=On(cluster.nodes()[1]))
        rx = cluster.monitor(a)
        time.sleep(3 * s) else e -> None
        d = rx.recv() else e -> Stopped(reason=Normal())
        assert f"{d}" == "Stopped(reason=Normal())"
"#;
    let (line, _, plan) = swept("cluster_down", source, "test_watch", &["--sim"]);
    assert!(line.contains("NodeDown"), "{line}");
    assert_ne!(plan, EMPTY_PLAN, "the node-down is not in the plan: {line}");
    let others: Vec<String> = CLUSTER
        .iter()
        .map(|(name, source, test)| swept(name, source, test, &["--sim=32"]).2)
        .collect();
    assert!(!others.contains(&plan), "{plan} names another plan");
}
