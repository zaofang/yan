//! The `yan` executable and the runtime archive `yan build` links, pinned for one test process
//! (#2550).
//!
//! The tests here run `yan` for minutes, and `yan build` links the `libyan_rt.a` beside the
//! executable it runs from. A build into the same target directory meanwhile replaces both, so a
//! test could run one version of `yan` against another, or link a newer runtime (the suspected
//! cause of #2531). So each test process makes its own hard link (or copy) of the two files in a
//! private directory, once, at its first use, and runs only those. A rebuild writes new files at
//! the target paths and leaves the pinned ones alone.
//!
//! The directory lives as long as the process holds the lock on its lock file; the first use in a
//! later process removes every directory whose lock it can take.

#![allow(dead_code)] // each test binary uses part of this module

use std::fs::{File, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

const PREFIX: &str = "yan-cli-pin-";
const RUNTIME: &str = "libyan_rt.a";

struct Pin {
    yan: PathBuf,
    /// Held for the life of the process: the directory is in use while it is locked.
    _lock: File,
}

/// The pinned `yan`; `libyan_rt.a` sits beside it, so `yan build` links the pinned runtime.
pub fn yan() -> &'static Path {
    static PIN: OnceLock<Pin> = OnceLock::new();
    &PIN.get_or_init(|| {
        let target = Path::new(env!("CARGO_BIN_EXE_yan"));
        runtime_built(target.parent().unwrap());
        let tmp = std::env::temp_dir();
        remove_stale(&tmp);
        let (dir, lock) = claim(&tmp);
        let yan = dir.join(target.file_name().unwrap());
        pin_file(target, &yan);
        pin_file(&target.with_file_name(RUNTIME), &dir.join(RUNTIME));
        Pin { yan, _lock: lock }
    })
    .yan
}

/// Links `from` to `to`, or copies it where a link cannot be made (another file system). A
/// rebuild replaces a file rather than writing into it (cargo removes the old output and links
/// the new one in its place, and a running executable cannot be written), so the link keeps the
/// bytes it was made from.
pub fn pin_file(from: &Path, to: &Path) {
    if std::fs::hard_link(from, to).is_err() {
        std::fs::copy(from, to)
            .unwrap_or_else(|e| panic!("pin {} to {}: {e}", from.display(), to.display()));
    }
}

/// Builds the runtime archive into `dir` (`target/<profile>`) unless it is there: a test process
/// that pinned `yan` before the archive existed could not build a program (#2531).
fn runtime_built(dir: &Path) {
    if dir.join(RUNTIME).exists() {
        return;
    }
    let mut build = Command::new(env!("CARGO"));
    build.args(["build", "-q", "-p", "yan-rt"]);
    if dir.file_name().unwrap() == "release" {
        build.arg("--release");
    }
    assert!(build.status().unwrap().success(), "building {RUNTIME}");
}

/// A new directory under `tmp` and its lock file, locked. The lock is taken under another name
/// and the file renamed to `lock` once held, so `remove_stale` in another process never finds the
/// lock of a directory still being made free.
fn claim(tmp: &Path) -> (PathBuf, File) {
    let base = format!("{PREFIX}{}", std::process::id());
    for n in 0.. {
        let dir = tmp.join(format!("{base}-{n}"));
        match std::fs::create_dir(&dir) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => panic!("{}: {e}", dir.display()),
        }
        let taking = dir.join("lock.new");
        let lock = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&taking)
            .unwrap();
        lock.lock().unwrap();
        std::fs::rename(&taking, dir.join("lock")).unwrap();
        return (dir, lock);
    }
    unreachable!()
}

/// Removes every pin directory under `tmp` whose lock is free, so whose process has ended. A
/// directory with no `lock` yet is being made, and is left alone.
pub fn remove_stale(tmp: &Path) {
    let Ok(entries) = std::fs::read_dir(tmp) else {
        return;
    };
    for e in entries.flatten() {
        let dir = e.path();
        if !e.file_name().to_string_lossy().starts_with(PREFIX) {
            continue;
        }
        let Ok(lock) = File::open(dir.join("lock")) else {
            continue;
        };
        if lock.try_lock().is_ok() {
            let _ = std::fs::remove_dir_all(&dir);
        }
    }
}

/// A directory `<temp>/<name>-<pid>`, emptied when made and removed with its contents when
/// dropped, also when the test that holds it panics (#2613).
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("create {}: {e}", dir.display()));
        TempDir(dir)
    }
}

impl std::ops::Deref for TempDir {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
