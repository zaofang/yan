//! Planted-bug tests (18.4, R304, R1083; #4114): a check that passes does not show it can fail. Each
//! std concurrency primitive and each simulated service keeps a program with a planted bug under
//! `tests/planted/`, and its check, `yan test --explore` for a primitive and `yan test --sim=N` for
//! a service, must report that bug's failure. A pass, a run that stopped at its bound with no
//! failure, or any other failure means the bug survived, and the test fails with "survived".
//!
//! Each test also checks the two runs either side of the bug: the plain `yan test` passes, so the
//! check is what finds it, and the program with the bug removed survives the check, so what the
//! check reports is the planted bug and nothing else. A fixture marks its bug in place: a line
//! ending in `# planted` is the bug, and a `# fix: CODE` line is the code that replaces it.

mod common;

use std::path::Path;
use std::process::Command;

use common::TempDir;

/// The package each fixture runs in, as `tests/<name>.yag`.
const PACKAGE: &str = r#"package: Package = Package(
    name="@planted/bugs",
    version="0.1.0",
    yan="1.x",
    platform="cli",
    capabilities=["io", "nondet", "fault", "cluster", "time"],
    edition="next",
)
"#;

/// Seeds per simulated test. A planted bug fires under about a third of the seeds or more, so a
/// sweep this long misses it with a probability below 1e-5 whatever seeds the test hash gives.
const SEEDS: &str = "--sim=32";

#[derive(Clone, Copy)]
enum Check {
    /// `yan test --explore`: the failure carries the shrunk schedule that found it.
    Explore,
    /// `yan test --sim=N`: the failure carries the seed that found it.
    Sim,
}

impl Check {
    fn flag(self) -> &'static str {
        match self {
            Check::Explore => "--explore",
            Check::Sim => SEEDS,
        }
    }

    /// What a failure line holds when the check, not a plain run, found it.
    fn found_by(self) -> &'static str {
        match self {
            Check::Explore => "| counterexample: schedule = ",
            Check::Sim => "| seed: ",
        }
    }
}

struct Planted {
    /// The fixture `tests/planted/<name>.yag`.
    name: &'static str,
    source: &'static str,
    /// The test function that the bug fails.
    test: &'static str,
    check: Check,
    /// The failure the bug must produce, as it follows `failed: ` on the test's line.
    failure: &'static str,
}

impl Planted {
    fn id(&self) -> String {
        format!("tests.{}.{}", self.name, self.test)
    }

    /// The fixture with its bug removed: `# planted` lines dropped, `# fix:` lines restored at
    /// their indentation.
    fn fixed(&self) -> String {
        let mut out = String::new();
        for line in self.source.lines() {
            if line.trim_end().ends_with("# planted") {
                continue;
            }
            match line.trim_start().strip_prefix("# fix: ") {
                Some(code) => {
                    out += &line[..line.len() - line.trim_start().len()];
                    out += code;
                }
                None => out += line,
            }
            out.push('\n');
        }
        out
    }
}

/// Runs `yan test` with `flags` on `source` as the package's `tests/<name>.yag`: the exit code and
/// the output.
fn yan_test(p: &Planted, variant: &str, source: &str, flags: &[&str]) -> (Option<i32>, String) {
    let dir = TempDir::new(&format!("yan-planted-{}-{variant}", p.name));
    std::fs::write(dir.join("package.yag"), PACKAGE).unwrap();
    std::fs::create_dir(dir.join("tests")).unwrap();
    std::fs::write(dir.join("tests").join(format!("{}.yag", p.name)), source).unwrap();
    let id = p.id();
    let out = run(
        &dir,
        &[&["test", "--no-cache", "--only", &id], flags].concat(),
    );
    (out.0, format!("{}{}", out.1, out.2))
}

fn run(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

/// Whether the check reports the planted failure in `source`, or why the bug survived.
fn caught(p: &Planted, variant: &str, source: &str) -> Result<(), String> {
    let (code, out) = yan_test(p, variant, source, &[p.check.flag()]);
    let id = p.id();
    let reported = out.lines().find_map(|l| {
        let rest = l
            .strip_prefix("FAIL ")
            .or_else(|| l.strip_prefix("INCOMPLETE "))?;
        rest.strip_prefix(id.as_str())?.strip_prefix(" (proposed) ")
    });
    let found = reported
        .and_then(|r| r.strip_prefix("failed: "))
        .is_some_and(|r| r.starts_with(p.failure) && r.contains(p.check.found_by()));
    if code == Some(1) && found {
        return Ok(());
    }
    let bounded = out.contains("stopped at the budget")
        || out.contains("past the bound")
        || reported.is_some_and(|r| r.starts_with("ran out of its step budget"));
    let how = match reported {
        _ if bounded => "the run stopped at its bound with no failure".to_owned(),
        None if code == Some(0) => "the check passed".to_owned(),
        None => "the check reported no failure of the test".to_owned(),
        Some(r) => format!(
            "the check failed otherwise than the planted bug\n  expected: {}... {}\n  got: {r}",
            p.failure,
            p.check.found_by()
        ),
    };
    Err(format!(
        "survived: {how} (`yan test {}`, exit {code:?})\n{out}",
        p.check.flag()
    ))
}

fn planted(p: &Planted) {
    let (code, out) = yan_test(p, "plain", p.source, &[]);
    assert_eq!(
        code,
        Some(0),
        "{}: the plain `yan test` already fails, so the bug does not need `yan test {}`\n{out}",
        p.name,
        p.check.flag()
    );
    if let Err(why) = caught(p, "planted", p.source) {
        panic!("{}: {why}", p.name);
    }
    // Checked after the run, so a fixture whose bug was removed fails as "survived".
    let marked = p
        .source
        .lines()
        .any(|l| l.trim_end().ends_with("# planted") || l.trim_start().starts_with("# fix: "));
    assert!(marked, "{}: the fixture marks no planted bug", p.name);
    match caught(p, "fixed", &p.fixed()) {
        Err(why) if why.starts_with("survived: the check passed") => {}
        Err(why) => panic!(
            "{}: the program without the bug does not pass: {why}",
            p.name
        ),
        Ok(()) => panic!(
            "{}: the program without the bug still fails as planted, so the check does not catch \
             the planted bug",
            p.name
        ),
    }
}

#[test]
fn mutex_lock_released_between_read_and_write() {
    planted(&Planted {
        name: "mutex",
        source: include_str!("planted/mutex.yag"),
        test: "test_mutex_bumps",
        check: Check::Explore,
        failure: "assert failed at tests/mutex.yag:24: `m.lock().get() == 2`; left is 1, right is 2",
    });
}

#[test]
fn once_initialized_twice() {
    planted(&Planted {
        name: "once",
        source: include_str!("planted/once.yag"),
        test: "test_once_runs_once",
        check: Check::Explore,
        failure: "assert failed at tests/once.yag:21: `runs.load(LoadOrdering.SeqCst()) == 1`; \
                  left is 2, right is 1",
    });
}

#[test]
fn channel_message_lost() {
    planted(&Planted {
        name: "chan",
        source: include_str!("planted/chan.yag"),
        test: "test_chan_delivers_all",
        check: Check::Explore,
        failure: "assert failed at tests/chan.yag:31: `got.load(LoadOrdering.SeqCst()) == 3`; \
                  left is 0, right is 3",
    });
}

#[test]
fn atomic_increment_not_atomic() {
    planted(&Planted {
        name: "atomic",
        source: include_str!("planted/atomic.yag"),
        test: "test_atomic_bumps",
        check: Check::Explore,
        failure: "assert failed at tests/atomic.yag:15: `c.load(LoadOrdering.SeqCst()) == 2`; \
                  left is 1, right is 2",
    });
}

#[test]
fn actor_mailbox_drops_a_message() {
    planted(&Planted {
        name: "actor",
        source: include_str!("planted/actor.yag"),
        test: "test_actor_keeps_messages",
        check: Check::Explore,
        // Depth first, explore first preempts `add_and_check` at its `total` call, after its
        // message filled the mailbox, so the dropped message is `add_only`'s 2 (#4127).
        failure: "assert failed at tests/actor.yag:30: `(a.total() else 0) == 3`; left is 1, \
                  right is 3",
    });
}

#[test]
fn actor_increment_split_across_calls() {
    planted(&Planted {
        name: "actor_race",
        source: include_str!("planted/actor_race.yag"),
        test: "test_actor_bumps",
        check: Check::Explore,
        failure: "assert failed at tests/actor_race.yag:29: `(a.get() else 0) == 2`; left is 1, \
                  right is 2",
    });
}

#[test]
fn fault_point_ignored() {
    planted(&Planted {
        name: "fault_sim",
        source: include_str!("planted/fault_sim.yag"),
        test: "test_saved_means_stored",
        check: Check::Sim,
        failure: "assert failed at tests/fault_sim.yag:15: `ok == (len(log) == 1)`; left is True, \
                  right is False",
    });
}

#[test]
fn cluster_drop_retried_twice() {
    planted(&Planted {
        name: "cluster_drop",
        source: include_str!("planted/cluster_drop.yag"),
        test: "test_one_bump",
        check: Check::Sim,
        failure: "assert failed at tests/cluster_drop.yag:39: `read(a) == 1`; left is 2, right is 1",
    });
}

#[test]
fn cluster_delay_past_deadline() {
    planted(&Planted {
        name: "cluster_delay",
        source: include_str!("planted/cluster_delay.yag"),
        test: "test_read_sees_value",
        check: Check::Sim,
        failure: "assert failed at tests/cluster_delay.yag:22: `(fetch(a) else e -> -1) == 5`; \
                  left is 0, right is 5",
    });
}

#[test]
fn cluster_partition_retry_without_backoff() {
    planted(&Planted {
        name: "cluster_partition",
        source: include_str!("planted/cluster_partition.yag"),
        test: "test_write_lands",
        check: Check::Sim,
        failure: "assert failed at tests/cluster_partition.yag:26: `write(a, 7)` |",
    });
}
