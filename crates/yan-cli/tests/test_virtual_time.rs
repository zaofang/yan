//! `yan test` binds `time = virtual(2000-01-01T00:00Z)` for a test that uses `time` without
//! binding it (7.3, #3520): the clock starts at 2000-01-01 and a sleep advances it without
//! waiting, so the verdict does not depend on the wall clock.

mod common;

use std::process::Command;

const SRC: &str = "def test_clock_starts_in_2000() uses time:
    assert time.now().unix_seconds() == 946684800
    time.sleep(3600 * s) else return
    assert time.now().unix_seconds() == 946688400
";

#[test]
fn a_test_reads_virtual_time_from_2000() {
    let dir = common::TempDir::new("yan-test-virtual-time");
    std::fs::write(dir.join("m.yag"), SRC).unwrap();
    let out = Command::new(common::yan())
        .args(["test", "--no-cache"])
        .current_dir(&*dir)
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("1 of 1 tests passed"), "{text}");
}
