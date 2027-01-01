//! An arm of a `par` that looks up a dict runs on a worker: the key lies in the frame of the
//! function that looks it up, and only the runtime has its address (#375).

mod common;

use std::process::Command;

#[test]
fn arms_that_look_up_dicts_run_on_workers() {
    let src = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/difftest/par_dict_arms.yn"
    );
    let mut said = Vec::new();
    for (flags, threads) in [(&[][..], "1"), (&["--backend", "cranelift"][..], "4")] {
        let out = Command::new(common::yan())
            .arg("run")
            .args(flags)
            .arg(src)
            .env("YAN_THREADS", threads)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && !err.contains("W864"),
            "{flags:?}: {err}"
        );
        said.push(out.stdout);
    }
    assert_eq!(said[0], said[1]);
}
