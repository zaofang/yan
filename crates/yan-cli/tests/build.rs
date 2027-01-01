//! `yan build` (T11c): every `run` case it can compile gives the interpreter's stdout and exit
//! code, and frees every runtime block.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

fn cases(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            cases(&p, out);
        } else if p.extension().is_some_and(|e| e == "yag") {
            out.push(p);
        }
    }
}

/// A run's exit status, stdout and stderr, for a failure message (#2531).
fn shown(who: &str, o: &Output) -> String {
    format!(
        "--- {who}: {}\n--- stdout\n{}--- stderr\n{}",
        o.status,
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// Whether `file` builds. A built program must then do what the interpreter does, and one that
/// does not build must be refused as a construct native code lacks.
fn matches_the_interpreter(yan: &Path, file: &Path, exe: &Path) -> bool {
    let build = Command::new(yan)
        .arg("build")
        .arg(file)
        .arg("-o")
        .arg(exe)
        .output()
        .unwrap();
    if !build.status.success() {
        let said = String::from_utf8_lossy(&build.stderr);
        assert!(
            said.contains("not supported by this toolchain yet")
                || said.contains("not supported yet"),
            "{}: does not build\n{said}",
            file.display()
        );
        return false;
    }
    let expect = Command::new(yan)
        .arg("run")
        .arg(file)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let run = Command::new(exe)
        .env("YAN_REPORT_LIVE", "1")
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let case = file.display();
    assert!(
        run.stdout == expect.stdout && run.status.code() == expect.status.code(),
        "{case}: the built program differs from the interpreter\n{}{}",
        shown("interpreter", &expect),
        shown("built", &run)
    );
    let stderr = String::from_utf8_lossy(&run.stderr);
    if run.status.success() {
        assert!(stderr.contains("live: 0\n"), "{case}: leaked\n{stderr}");
    }
    let _ = std::fs::remove_file(exe);
    true
}

#[test]
fn built_programs_match_the_interpreter() {
    let yan = common::yan();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/yag/run");
    let mut files = Vec::new();
    cases(&root, &mut files);
    // Each built program is removed once compared: a debug build is about 50 MB, and keeping
    // all of them held about 20 GB of the temp directory at the end of a run (#2613).
    let dir = common::TempDir::new("yan-build-test");

    let next = AtomicUsize::new(0);
    let built = AtomicUsize::new(0);
    // `.config/nextest.toml` gives this test every slot, so it runs beside no other.
    let workers = std::thread::available_parallelism().map_or(2, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| {
                while let Some(file) = files.get(next.fetch_add(1, Relaxed)) {
                    let name = file.strip_prefix(&root).unwrap().with_extension("");
                    let exe = dir.join(name.to_string_lossy().replace('/', "."));
                    if matches_the_interpreter(yan, file, &exe) {
                        built.fetch_add(1, Relaxed);
                    }
                }
            });
        }
    });
    let built = built.into_inner();
    eprintln!("built {built}, not yet native {}", files.len() - built);
    assert!(built >= 20, "only {built} run cases build");
}

#[test]
fn a_matched_result_payload_is_freed_once() {
    let yan = common::yan();
    let dir = common::TempDir::new("yan-result-match");
    let src = dir.join("r.yag");
    std::fs::write(
        &src,
        "class Bad:\n    code: int\n\n\
         def mk(x: int) -> str fail Bad:\n    if x < 0:\n        fail Bad(code=x)\n    return f\"v{x}\"\n\n\
         pub def main() uses io:\n    a = mk(5) else err -> \"e\"\n    io.print(a)\n\
         \x20   b = mk(-1) else err -> \"e\"\n    io.print(b)\n",
    )
    .unwrap();
    let exe = dir.join("r");
    let build = Command::new(yan)
        .arg("build")
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&exe)
        .env("YAN_REPORT_LIVE", "1")
        .output()
        .unwrap();
    assert!(run.status.success(), "{:?}", run.status);
    assert_eq!(String::from_utf8_lossy(&run.stdout), "v5\ne\n");
    assert!(String::from_utf8_lossy(&run.stderr).contains("live: 0\n"));
}

#[test]
fn a_field_read_out_of_a_dropped_owner_is_not_freed() {
    let yan = common::yan();
    let dir = common::TempDir::new("yan-field-move");
    let src = dir.join("r.yag");
    std::fs::write(
        &src,
        "class E:\n    line: int\n    why: str\n\n\
         class P:\n    name: str\n\n\
         def mk(bad: bool) -> P fail E:\n    if bad:\n        fail E(line=1, why=\"p\" + \"q\")\n    return P(name=\"ok\")\n\n\
         def f(bad: bool) -> str:\n    p = mk(bad) else err -> P(name=f\"{err.why}\")\n    return p.name\n\n\
         pub def main() uses io:\n    io.print(f(True))\n    io.print(f(False))\n",
    )
    .unwrap();
    let exe = dir.join("r");
    let build = Command::new(yan)
        .arg("build")
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&exe)
        .env("YAN_REPORT_LIVE", "1")
        .output()
        .unwrap();
    assert!(run.status.success(), "{:?}", run.status);
    assert_eq!(String::from_utf8_lossy(&run.stdout), "pq\nok\n");
    assert!(String::from_utf8_lossy(&run.stderr).contains("live: 0\n"));
}

/// The board that a program with the profile `embedded` is built for has no C library (R1659).
#[test]
fn a_program_for_the_board_calls_no_foreign_function() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../conformance/cli/embedded-runs-on-the-host/root");
    let exe = std::env::temp_dir().join(format!("yan-board-{}", std::process::id()));
    let build = Command::new(common::yan())
        .current_dir(root)
        .args(["build", "src/main.yn", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert_eq!(build.status.code(), Some(2), "{}", shown("build", &build));
    assert_eq!(
        String::from_utf8_lossy(&build.stderr),
        "yan: not supported yet: a call of a foreign function in a program with the profile \
         `embedded` (`ffi.c.size`)\n"
    );
    assert!(!exe.exists());
}
