//! The canonical MIR text is the backend's interface (RFC 0097 D2, #1513 acceptance 1 and 2): for
//! every runnable conformance and example program that lowers, print, parse, print is a fixed
//! point, the parsed program is the lowered one, and Cranelift emits byte-identical objects (with
//! and without line tables) from the in-memory MIR and from the parsed text.

use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use yan_db::{Database, Loaded};
use yan_diag::Severity;
use yan_mir::Program;

/// Fewer programs reaching both checks means the corpus or lowering regressed (531 of 534 lower
/// on main at 0fccc55, 2026-11-30).
const FLOOR: usize = 500;

const SOURCES: [&str; 3] = ["yag", "yn", "yir"];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<_> = entries.map(|e| e.unwrap().path()).collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            walk(&p, out);
        } else if p
            .extension()
            .is_some_and(|e| SOURCES.iter().any(|s| e == *s))
        {
            out.push(p);
        }
    }
}

/// The corpus `tools/nativelive.py` runs: conformance `run` cases of every surface, the golden
/// programs, the benchmarks and the examples.
fn corpus() -> Vec<PathBuf> {
    let root = root();
    let mut out = Vec::new();
    for s in SOURCES {
        walk(&root.join("conformance").join(s).join("run"), &mut out);
    }
    walk(&root.join("conformance/golden"), &mut out);
    // The top of each example directory only: `tally/package` is a package, not a program, and
    // `real/gaps` holds programs that do not run yet.
    for dir in ["examples/tally", "examples/real"] {
        let dir = root.join(dir);
        let mut v = Vec::new();
        walk(&dir, &mut v);
        out.extend(v.into_iter().filter(|p| p.parent() == Some(&dir)));
    }
    for b in std::fs::read_dir(root.join("bench/programs")).unwrap() {
        let main = b.unwrap().path().join("main.yir");
        if main.is_file() {
            out.push(main);
        }
    }
    out.sort();
    out
}

/// The program `yan view --as mir` prints for `file`, or why there is none.
fn lowered(file: &Path) -> Result<Program, String> {
    let mut db = Database::new(false, false);
    let f = db.open(file)?;
    let m = match yan_db::load(&db, f) {
        Ok(Loaded::Ready(m, ..)) => m.clone(),
        _ => return Err("does not load".into()),
    };
    let diags = yan_ide::diagnostics(&db, f).map_err(|_| "does not check".to_string())?;
    if diags.iter().any(|d| d.severity == Severity::Error) {
        return Err("does not check".into());
    }
    let m = yan_opt::optimize(&file.display().to_string(), &m).map_err(|e| format!("{e:?}"))?;
    yan_mir::lower(&m)
}

/// Every way the text and the in-memory program disagree for `file`.
fn disagreements(file: &Path, p: &Program) -> Vec<String> {
    let mut out = Vec::new();
    let text = p.to_string();
    let back = match Program::parse(&text) {
        Ok(b) => b,
        Err(e) => return vec![format!("does not parse: {e}")],
    };
    if back.to_string() != text {
        out.push("print, parse, print is not a fixed point".into());
    }
    if back != *p {
        out.push("the parsed program is not the lowered one".into());
    }
    let objects = |q: &Program| {
        (
            yan_cg_cranelift::compile_object(q),
            yan_cg_cranelift::compile_object_debug(q, file),
        )
    };
    let (plain, debug) = objects(p);
    let (plain_text, debug_text) = objects(&back);
    if plain != plain_text {
        out.push("the object from the text differs".into());
    }
    if debug != debug_text {
        out.push("the object with line tables from the text differs".into());
    }
    out
}

#[test]
fn text_round_trips_and_compiles_to_the_same_objects() {
    let files = corpus();
    let next = AtomicUsize::new(0);
    let checked = AtomicUsize::new(0);
    let unlowered = Mutex::new(Vec::new());
    let failures = Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(2, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(file) = files.get(i) else { break };
                    let name = file.strip_prefix(root()).unwrap_or(file).display();
                    match lowered(file) {
                        Err(why) => unlowered.lock().unwrap().push(format!("{name}: {why}")),
                        Ok(p) => {
                            for d in disagreements(file, &p) {
                                failures.lock().unwrap().push(format!("{name}: {d}"));
                            }
                            checked.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    let unlowered = unlowered.into_inner().unwrap();
    let checked = checked.into_inner();
    eprintln!(
        "{} programs: {checked} checked, {} do not lower:\n  {}",
        files.len(),
        unlowered.len(),
        unlowered.join("\n  ")
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(checked >= FLOOR, "only {checked} programs lower");
}
