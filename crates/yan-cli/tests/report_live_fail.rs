//! `yan run --backend cranelift --report-live` prints `live: N` when `main` fails (#1500 item 5):
//! the failing `main` exits from the runtime, so the caller never prints it, and the native leak
//! gate (`tools/nativelive.py`) skipped every failing program.

mod common;

use std::path::Path;
use std::process::Command;

#[test]
fn failing_main_reports_live_blocks() {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/yag/run/failure/main_fails.yag");
    let out = Command::new(common::yan())
        .args(["run", "--backend", "cranelift", "--report-live"])
        .arg(&file)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert_eq!(stderr.matches("live: ").count(), 1, "{stderr}");
    assert!(stderr.contains("live: 0"), "{stderr}");
}
