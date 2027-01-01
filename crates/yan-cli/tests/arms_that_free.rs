//! An arm of a `par` that frees what its caller made, and makes nothing, runs on a thread of its own each time. What it
//! frees is used again: the program makes 400 MB of texts, 1 MB at a time (#5183).
#![cfg(target_os = "linux")]

mod common;

use std::process::{Command, Stdio};

#[test]
fn what_arms_free_is_used_again() {
    let dir = common::TempDir::new("yan-arms-that-free");
    let exe = dir.join("arms");
    let src = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/arms_that_free.yn");
    let built = Command::new(common::yan())
        .args(["build", src, "-o"])
        .arg(&exe)
        .status()
        .unwrap();
    assert!(built.success());
    let mut runs = Command::new(&exe)
        .env("YAN_THREADS", "4")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let status = format!("/proc/{}/status", runs.id());
    let mut most = 0;
    while runs.try_wait().unwrap().is_none() {
        most = most.max(peak(&status).unwrap_or(0));
        std::thread::sleep(std::time::Duration::from_millis(2));
    }
    let out = runs.wait_with_output().unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    assert_eq!(String::from_utf8_lossy(&out.stdout), "8159600\n");
    // It is about 12 MB, and is over 40 MB when each thread keeps what it frees.
    assert!((1..30_000).contains(&most), "{most} KB at the peak");
}

/// The most memory that a process had at once, in KB.
fn peak(status: &str) -> Option<u64> {
    let text = std::fs::read_to_string(status).ok()?;
    let line = text.lines().find_map(|l| l.strip_prefix("VmHWM:"))?;
    line.split_whitespace().next()?.parse().ok()
}
