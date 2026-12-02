//! The tests run a `yan` and a `libyan_rt.a` pinned for their process, so a build into the same
//! target directory while they run changes neither (#2550, #2531).

mod common;

use std::path::Path;
use std::process::Command;

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-pin-test-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn the_tests_run_a_pinned_yan_with_its_runtime() {
    let yan = common::yan();
    let target = Path::new(env!("CARGO_BIN_EXE_yan"));
    assert_ne!(yan, target);
    assert!(
        !yan.starts_with(target.parent().unwrap()),
        "{}",
        yan.display()
    );
    let runtime = yan.with_file_name("libyan_rt.a");
    assert_eq!(
        std::fs::read(&runtime).unwrap(),
        std::fs::read(target.with_file_name("libyan_rt.a")).unwrap()
    );
    let out = Command::new(yan).arg("--version").output().unwrap();
    assert!(out.status.success());
}

/// A rebuild removes the old output and writes a new file in its place, as cargo does; the pinned
/// file keeps the bytes it was made from.
#[test]
fn a_rebuild_leaves_a_pinned_file_alone() {
    let dir = scratch("rebuild");
    let (built, pinned) = (dir.join("yan"), dir.join("pinned"));
    std::fs::write(&built, "first build").unwrap();
    common::pin_file(&built, &pinned);
    std::fs::remove_file(&built).unwrap();
    std::fs::write(&built, "second build").unwrap();
    assert_eq!(std::fs::read_to_string(&pinned).unwrap(), "first build");
    let _ = std::fs::remove_dir_all(dir);
}

/// A pin directory whose lock no process holds is removed; one in use, or still being made (no
/// `lock` yet), is kept.
#[test]
fn only_pins_of_ended_processes_are_removed() {
    let tmp = scratch("stale");
    let pin = |name: &str| {
        let d = tmp.join(format!("yan-cli-pin-{name}"));
        std::fs::create_dir(&d).unwrap();
        d
    };
    let ended = pin("ended");
    std::fs::write(ended.join("lock"), "").unwrap();
    let live = pin("live");
    let held = std::fs::File::create(live.join("lock")).unwrap();
    held.lock().unwrap();
    let making = pin("making");
    common::remove_stale(&tmp);
    assert!(!ended.exists());
    assert!(live.exists());
    assert!(making.exists());
    drop(held);
    let _ = std::fs::remove_dir_all(tmp);
}
