//! Object emission (T11b): each object defines C `main`, links with `libyan_rt.a` and behaves
//! like the interpreter.

use std::path::{Path, PathBuf};
use std::process::Command;

use yan_db::{Database, Loaded};

const CASES: usize = 20;

fn static_lib() -> PathBuf {
    // The test binary lives in `target/<profile>/deps`; the archive is one level up.
    let exe = std::env::current_exe().unwrap();
    let lib = exe.parent().unwrap().parent().unwrap().join("libyan_rt.a");
    if !lib.exists() {
        let release = lib.parent().unwrap().file_name().unwrap() == "release";
        let mut build = Command::new(env!("CARGO"));
        build.args(["build", "-q", "-p", "yan-rt"]);
        if release {
            build.arg("--release");
        }
        assert!(build.status().unwrap().success());
    }
    assert!(lib.exists(), "missing {}", lib.display());
    lib
}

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

/// The checked module of `file`, or `None` if it does not load clean.
fn load(file: &Path) -> Option<yan_core::ast::Module> {
    let mut db = Database::new(false, false);
    let f = db.open(file).ok()?;
    match yan_db::load(&db, f) {
        Ok(Loaded::Ready(m, ..)) if yan_ide::diagnostics(&db, f).ok()?.is_empty() => {
            Some(m.clone())
        }
        _ => None,
    }
}

fn interpreted(m: &yan_core::ast::Module) -> Option<(Vec<u8>, i32)> {
    let mut out = Vec::new();
    let code = match yan_interp::run_with(m, &mut out, Vec::new()) {
        Ok(status) => status,
        Err(yan_interp::Stop::Panic(_)) => yan_interp::EXIT_PANIC,
        Err(_) => return None,
    };
    Some((out, code))
}

#[test]
fn objects_link_and_match_the_interpreter() {
    let lib = static_lib();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../conformance/yag/run");
    let mut files = Vec::new();
    cases(&root, &mut files);
    let dir = std::env::temp_dir().join(format!("yan-object-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();

    let mut done = 0;
    for file in files {
        if done == CASES {
            break;
        }
        let Some(m) = load(&file) else { continue };
        let Some(m) = yan_opt::optimize(&file.display().to_string(), &m).ok() else {
            continue;
        };
        let Ok(program) = yan_mir::lower(&m) else {
            continue;
        };
        let Some(expect) = interpreted(&m) else {
            continue;
        };
        let name = file.file_stem().unwrap().to_string_lossy().into_owned();
        let object =
            yan_cg_cranelift::compile_object(&program).unwrap_or_else(|e| panic!("{name}: {e}"));
        let o = dir.join(format!("{name}.o"));
        std::fs::write(&o, object).unwrap();

        let syms = Command::new("objdump").arg("-t").arg(&o).output().unwrap();
        let syms = String::from_utf8_lossy(&syms.stdout);
        assert!(
            syms.lines()
                // Mach-O prefixes symbols with an underscore and names the section `__text`.
                .any(|l| l.contains("text") && (l.ends_with(" main") || l.ends_with(" _main"))),
            "{name}: no defined main\n{syms}"
        );
        assert!(
            syms.contains("yan_rt_exit"),
            "{name}: no runtime import\n{syms}"
        );

        let exe = dir.join(&name);
        let cc = Command::new("cc")
            .arg(&o)
            .arg(&lib)
            .args(["-lpthread", "-ldl", "-lm", "-o"])
            .arg(&exe)
            .output()
            .unwrap();
        assert!(
            cc.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(&exe).output().unwrap();
        assert_eq!(run.stdout, expect.0, "{name}: stdout");
        assert_eq!(run.status.code(), Some(expect.1), "{name}: exit code");
        done += 1;
    }
    let _ = std::fs::remove_dir_all(dir);
    assert_eq!(
        done, CASES,
        "fewer than {CASES} run cases compile to objects"
    );
}

/// The stdout of `src` built to a native executable, and of `src` on the interpreter.
fn native_and_interpreted(name: &str, src: &str) -> (String, String) {
    let lib = static_lib();
    let dir = std::env::temp_dir().join(format!("yan-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join(format!("{name}.yag"));
    std::fs::write(&file, src).unwrap();
    let m = load(&file).expect("the program loads clean");
    let m = yan_opt::optimize(name, &m).unwrap();
    let program = yan_mir::lower(&m).unwrap();
    let o = dir.join(format!("{name}.o"));
    std::fs::write(&o, yan_cg_cranelift::compile_object(&program).unwrap()).unwrap();
    let exe = dir.join(name);
    let cc = Command::new("cc")
        .arg(&o)
        .arg(&lib)
        .args(["-lpthread", "-ldl", "-lm", "-o"])
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&exe).output().unwrap();
    let _ = std::fs::remove_dir_all(dir);
    let interp = interpreted(&m).expect("the interpreter runs it").0;
    (
        String::from_utf8_lossy(&run.stdout).into_owned(),
        String::from_utf8_lossy(&interp).into_owned(),
    )
}

/// `f()?` as a statement, with `f` returning `None fail E`, returns the failure (#649).
#[test]
fn a_discarded_propagation_returns_the_failure() {
    let (native, _) = native_and_interpreted(
        "propagate_none",
        "class Bad:\n    n: int\n\n\
         def boom(n: int) -> None fail Bad:\n    fail Bad(n=n)\n\n\
         def run() -> int fail Bad:\n    boom(2)?\n    return 5\n\n\
         pub def main() uses io:\n    r = run() else err -> err.n\n    io.print(f\"{r}\")\n",
    );
    assert_eq!(native, "2\n");
}

/// `Fault` handlers run in native code as on the interpreter (#2513): the ambient handler and
/// `never()` never fire, `sim(seed)` fires the points the interpreter fires, a `Fault`
/// parameter carries its handler, and a trace names each binding and the sim seed and replays.
#[test]
fn faults_fire_and_trace_as_on_the_interpreter() {
    let (native, interp) = native_and_interpreted(
        "faults",
        "def flaky(n: int) -> int uses fault:\n    if fault.maybe(f\"step{n}\"):\n        return 0\n    return n\n\n\
         pub def main() uses io, fault:\n    r = record([fault])\n    a = fault.maybe(\"disk\")\n\
         \x20   with fault = never():\n        b = fault.maybe(\"disk\")\n\
         \x20   with fault = sim(3):\n        s = record([fault])\n        c = fault.maybe(\"disk\")\n\
         \x20       d = flaky(4)\n        u = trace(s)\n        t = trace(r)\n\
         \x20       io.print(f\"{a} {b} {c} {d} {t.header.bindings} {u.header.bindings} {u.header.seeds} {len(t.entries)} {len(u.entries)}\")\n\
         \x20       with fault = replay(t):\n            a2 = fault.maybe(\"disk\")\n\
         \x20       with fault = replay(u):\n            c2 = fault.maybe(\"disk\")\n            d2 = flaky(4)\n\
         \x20       io.print(f\"{a2} {c2} {d2}\")\n",
    );
    assert_eq!(native, interp);
    assert_eq!(
        native,
        "False False True 0 ['fault=live'] ['fault=FaultHandler'] [3] 1 2\nFalse True 0\n"
    );
}
