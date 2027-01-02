//! The items of a collecting `par for` run on the pool in native code (R1706, RFC 0278).

mod common;

const FILE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/par_for.yag");

fn yan(args: &[&str], threads: &str) -> (String, String) {
    let out = std::process::Command::new(common::yan())
        .args(args)
        .arg(FILE)
        .env("YAN_THREADS", threads)
        .output()
        .unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    (text(&out.stdout), text(&out.stderr))
}

/// The item that fails is the last one that prints, and the items after it, which never end, are stopped.
#[test]
fn the_items_do_what_they_do_one_after_the_other() {
    let printed: String = (20..=30).map(|n| format!("at {n}\n")).collect();
    let want =
        format!("b1b2\n100 n0 n6 n99\n['s0'] []\n17 ['160', '161', '162']\n{printed}-6\n50\n");
    for threads in ["1", "2", "4", "16"] {
        let run = ["run", "--backend", "cranelift", "--report-live"];
        let (out, err) = yan(&run, threads);
        assert_eq!(out, want, "{threads} threads: {err}");
        assert!(err.contains("live: 0"), "{threads} threads: {err}");
    }
}

/// Each `par for` of the program is code for workers, and no W864 says that one is not, nor that `swap` is not,
/// which only its copies run.
#[test]
fn the_items_are_arms_of_the_pool() {
    let dir = tempfile::tempdir().unwrap();
    let mir = dir.path().join("p.mir");
    let (_, err) = yan(
        &["build", "--emit", "mir", "-o", mir.to_str().unwrap()],
        "4",
    );
    assert!(!err.contains("W864"), "{err}");
    let text = std::fs::read_to_string(&mir).unwrap();
    let last_arms = text.matches("$arm15\"(").count();
    assert_eq!(last_arms, 6, "{text}");
}
