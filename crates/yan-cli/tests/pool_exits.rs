//! What the arms of a `par` made when one of them leaves (9.1, R1620): nobody owns what an arm after
//! it made, so the join frees it, and the drops of the way out run after every arm.

mod common;

const FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/pool_exits.yag");
const PRINTS: &str = "0 0\n1 0\n2 0\n3 0\n['n1', 'm1']\n";

fn run(args: &[&str], threads: &str) -> (String, String) {
    run_file(FILE, args, threads)
}

fn run_file(file: &str, args: &[&str], threads: &str) -> (String, String) {
    let out = std::process::Command::new(common::yan())
        .args(["run", "--backend"])
        .args(args)
        .arg(file)
        .env("YAN_THREADS", threads)
        .output()
        .unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    (text(&out.stdout), text(&out.stderr))
}

#[test]
fn what_a_later_arm_made_is_freed() {
    for threads in ["1", "2", "4", "8"] {
        let (out, err) = run(&["cranelift", "--report-live"], threads);
        assert_eq!(out, PRINTS, "{threads} threads: {err}");
        assert!(err.contains("live: 0"), "{threads} threads: {err}");
    }
}

#[test]
fn the_way_out_of_an_arm_does_not_race_with_the_arms() {
    let (out, err) = run(&["machine", "--ub"], "1");
    assert_eq!(out, PRINTS, "{err}");
}

/// An arm that never ends does not keep the program from ending in the panic of one before it, after
/// what the arms up to that one printed (R1631).
#[test]
fn a_panic_does_not_wait_for_a_later_arm() {
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/pool_panics.yag");
    for threads in ["1", "2", "8"] {
        let (out, err) = run_file(file, &["cranelift"], threads);
        assert_eq!(out, "first\nsecond\n", "{threads} threads: {err}");
        assert!(
            err.contains("index 6 is out of range for length 2"),
            "{threads} threads: {err}"
        );
    }
}
