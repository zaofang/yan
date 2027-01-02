//! `yan debug` (18.4, R306): the interpreter's debugger. One trace query engine
//! ([`yan_interp::debug`]) answers the command line, the MCP `debug` tool and the DAP server.
//!
//! A run is recorded once, replaying a capability trace when one is given (7.6), and queries are
//! answered from the record: `at`, `why`, `last_write`, `diverge` and the cursor motions. With no
//! query, a session reads commands from stdin. Native fork checkpoints are M2a and refused.

use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use yan_interp::debug::{self, Answer, Db, Query, Run, Session};

/// What to record.
pub(crate) struct Target<'a> {
    pub file: &'a Path,
    /// A trace file's bytes to replay.
    pub trace: Option<Vec<u8>>,
    /// A test function to run instead of `main`.
    pub test: Option<String>,
    pub args: Vec<String>,
    pub max_ops: usize,
}

/// `yan replay TRACE [FILE]` (7.6, R305): re-run the program on the trace's capability results
/// and report the first operation that differs, with its source line. Without `file` the
/// program is the module of the package at the working directory that holds every root item
/// the trace names; none is a refusal naming the first root no module holds.
pub(crate) fn replay(
    trace: &Path,
    file: Option<&Path>,
    against: Option<&str>,
    args: Vec<String>,
    to_test: bool,
    max_ops: usize,
    native: bool,
) -> ExitCode {
    if to_test {
        return match proposed_test(trace, file) {
            Ok(msg) => {
                println!("{msg}");
                ExitCode::SUCCESS
            }
            Err(msg) => {
                eprintln!("yan replay: {msg}");
                ExitCode::from(1)
            }
        };
    }
    match replayed(trace, file, against, args, max_ops, native) {
        Ok((true, msg)) => {
            println!("{msg}");
            ExitCode::SUCCESS
        }
        Ok((false, msg)) | Err(msg) => {
            eprintln!("yan replay: {msg}");
            ExitCode::from(1)
        }
    }
}

fn replayed(
    trace: &Path,
    file: Option<&Path>,
    against: Option<&str>,
    args: Vec<String>,
    max_ops: usize,
    native: bool,
) -> Result<(bool, String), String> {
    let bytes = std::fs::read(trace).map_err(|e| format!("{}: {e}", trace.display()))?;
    let roots = yan_interp::trace_roots(&bytes)?;
    let found;
    let file = match file {
        Some(f) => f,
        None => {
            found = program_of(&roots)?;
            found.as_path()
        }
    };
    // `--against REV`: the same trace on the program at another revision (7.6).
    let rev = against.map(|r| rev_file(file, r)).transpose()?;
    let run = rev.as_ref().map_or(file, |r| r.path.as_path());
    let on = against.map(|r| format!(" against {r}")).unwrap_or_default();
    let end = native.then(|| natively(trace, run, &args)).transpose()?;
    if let Some(end) = end.as_ref().filter(|e| !e.starts_with(DIVERGED)) {
        return Ok((true, replays(trace, &on, end)));
    }
    let t = Target {
        file: run,
        trace: Some(bytes),
        test: None,
        args,
        max_ops,
    };
    let diverges = |at: &str, p: &str| {
        let at = if at.is_empty() {
            at.to_owned()
        } else {
            format!(" at {at}")
        };
        format!("{}{on} diverges{at}: {p}", trace.display())
    };
    let mut rec = match (record(&t), &end) {
        (Ok(r), _) => r,
        (Err(_), Some(p)) => return Ok((false, diverges("", p))),
        (Err(e), None) => return Err(e),
    };
    if let Some(dir) = rev.as_ref().and_then(Revision::dir) {
        rec.relative_to(dir);
    }
    // Native code names no place, and the interpreter diverges at the same operation.
    if let Some(p) = &end {
        let same = matches!(rec.end(), debug::End::Panicked(q) if q == p);
        let at = rec.last_at().filter(|_| same).unwrap_or_default();
        return Ok((false, diverges(&at, p)));
    }
    match rec.end() {
        debug::End::Panicked(p) if p.starts_with(DIVERGED) => {
            Ok((false, diverges(&rec.last_at().unwrap_or_default(), p)))
        }
        debug::End::Stopped(n) => Ok((
            false,
            format!(
                "{} stopped after {n} ops before the run ended",
                trace.display()
            ),
        )),
        debug::End::Unsupported(w) => Err(format!("not supported yet: {w}")),
        end => Ok((true, replays(trace, &on, &end.render()))),
    }
}

/// What the panic of a divergence starts with (R1202).
const DIVERGED: &str = "panic(diverged)";

fn replays(trace: &Path, on: &str, end: &str) -> String {
    format!(
        "{}{on} replays without a divergence ({end})",
        trace.display()
    )
}

/// How the program `file` ends in native code under `trace`. The run is a process of its own, since
/// a panic of native code ends one: its exit status and what it writes to stderr say how it ended.
fn natively(trace: &Path, file: &Path, args: &[String]) -> Result<String, String> {
    let yan = std::env::current_exe().map_err(|e| e.to_string())?;
    let out = std::process::Command::new(yan)
        .args(["run", "--backend", "cranelift", "--replaying"])
        .args([trace, file])
        .arg("--")
        .args(args)
        .output()
        .map_err(|e| e.to_string())?;
    let text = String::from_utf8_lossy(&out.stderr);
    let text = text.trim_end();
    let first = text.lines().next().unwrap_or_default();
    let said = String::from_utf8_lossy(&out.stdout);
    let ran = said.starts_with(STARTED);
    // A run says last whether it ended before its trace did.
    let last = said.lines().last().unwrap_or_default();
    let left = Some(last).filter(|l| l.starts_with(DIVERGED));
    match out.status.code() {
        _ if !ran || first.starts_with("yan: ") => Err(text.trim_start_matches("yan: ").to_owned()),
        _ if first.starts_with(DIVERGED) => Ok(first.to_owned()),
        _ if let Some(l) = left => Ok(l.to_owned()),
        Some(_) if last != yan_rt::replay::USED_UP => Err(format!(
            "the program ended where its trace could not be looked at: {text}"
        )),
        Some(0) => Ok("returned".into()),
        Some(_) if first.starts_with("panic(") => Ok(first.to_owned()),
        Some(_) => Ok(format!("failed: {text}")),
        None => Err(format!("the program was killed ({})", out.status)),
    }
}

/// What the run of [`natively`] writes to stdout when the program starts. The program itself
/// writes nothing under a trace, and a `main` that fails ends with any exit status (R430).
pub(crate) const STARTED: &str = "started";

/// `yan replay f.trace --to-test` (7.6): store the trace under `tests/traces/` and write a
/// proposed test (R300) beside it that binds it with `@replay` and calls the trace's root
/// function by its black-box path. The package is the one at the working directory; it needs
/// `src/`, since a `tests/` module sees only the package's `src/` modules.
fn proposed_test(trace: &Path, file: Option<&Path>) -> Result<String, String> {
    let bytes = std::fs::read(trace).map_err(|e| format!("{}: {e}", trace.display()))?;
    let roots = yan_interp::trace_roots(&bytes)?;
    let root = std::env::current_dir().map_err(|e| e.to_string())?;
    if !root.join("src").is_dir() {
        return Err("--to-test writes a black-box test under tests/, which needs a package with src/ (18.4)".into());
    }
    let found;
    let file = match file {
        Some(f) => f,
        None => {
            found = program_of(&roots)?;
            found.as_path()
        }
    };
    let same = |p: &Path| p.canonicalize().ok() == file.canonicalize().ok();
    let src = root.join("src").canonicalize().ok();
    let in_src = |p: &Path| {
        p.canonicalize()
            .ok()
            .zip(src.as_ref())
            .is_some_and(|(p, s)| p.starts_with(s))
    };
    let module = crate::test::modules(&root)?
        .into_iter()
        .find(|(_, p)| same(p) && in_src(p))
        .map(|(name, _)| name)
        .ok_or_else(|| format!("{} is not a module of this package's src/", file.display()))?;
    let mut db = yan_db::Database::new(false, false);
    let m = crate::checked_or(&mut db, file).map_err(|e| match e {
        Ok(diags) => diags
            .iter()
            .map(|d| d.render_line(None))
            .collect::<Vec<_>>()
            .join("\n"),
        Err(msg) => msg,
    })?;
    let hashes = yan_core::hash::hash_module(m).map_err(|e| e.to_string())?;
    let name = hashes
        .iter()
        .find(|h| roots.contains(&h.identity.to_string()))
        .map(|h| h.key.clone())
        .ok_or_else(|| format!("{} holds no root item of the trace", file.display()))?;
    let Some(f) = m.items.iter().find_map(|i| match &i.kind {
        yan_core::ast::ItemKind::Fn(d) if d.path.join(".") == name => Some(d),
        _ => None,
    }) else {
        return Err(format!("the trace's root item `{name}` is not a function"));
    };
    if f.vis != yan_core::ast::Vis::Pub {
        return Err(format!(
            "the trace's root function `{name}` is not `pub`, so a test under tests/ cannot call it"
        ));
    }
    if f.params
        .iter()
        .any(|p| matches!(p, yan_core::ast::Param::Value { .. }))
    {
        return Err(format!(
            "the trace's root function `{name}` takes parameters, which a test cannot pass"
        ));
    }
    let manifest = crate::lock::manifest_at(&root).and_then(|m| m.name);
    let pkg = manifest
        .as_deref()
        .map(|n| n.rsplit('/').next().unwrap_or(n))
        .ok_or("--to-test needs the package's name in package.yag")?;
    let call = match module.as_str() {
        "lib" => format!("{pkg}.{name}"),
        m => format!("{pkg}.{m}.{name}"),
    };
    let stem: String = trace
        .file_stem()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default()
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() {
                c.to_ascii_lowercase()
            } else {
                '_'
            }
        })
        .collect();
    let stored = format!("tests/traces/{stem}.trace");
    let test = format!("tests/replay_{stem}.yag");
    for p in [&stored, &test] {
        if root.join(p).exists() {
            return Err(format!("{p} exists; remove it or rename the trace"));
        }
    }
    let caps: Vec<&str> = f
        .params
        .iter()
        .filter_map(|p| match p {
            yan_core::ast::Param::Cap { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect();
    let uses = match caps.as_slice() {
        [] => String::new(),
        caps => format!(" uses {}", caps.join(", ")),
    };
    let text = format!("@replay(\"{stored}\")\ndef test_replay_{stem}(){uses}:\n    {call}()\n");
    crate::artifact::write_bytes(&root, &root.join(&stored), &bytes)?;
    if let Err(e) = crate::artifact::write(&root, &root.join(&test), &text) {
        // The pair is written together or not at all: the trace stored above is this run's.
        let _ = crate::artifact::remove(&root, &root.join(&stored), true);
        return Err(e);
    }
    Ok(format!(
        "wrote {test}, a proposed test that replays {stored} and passes without a panic"
    ))
}

/// The module of the package at the working directory whose items hold every root of a trace,
/// by identity hash (R305).
fn program_of(roots: &[String]) -> Result<PathBuf, String> {
    let here = std::env::current_dir().map_err(|e| e.to_string())?;
    let modules = crate::test::modules(&here)?;
    let mut held = Vec::new();
    for path in modules.values() {
        let mut db = yan_db::Database::new(false, false);
        let Ok(m) = crate::checked_or(&mut db, path) else {
            continue;
        };
        let hashes = yan_core::hash::hash_module(m).map_err(|e| e.to_string())?;
        let ids: Vec<String> = hashes.iter().map(|h| h.identity.to_string()).collect();
        if roots.iter().all(|r| ids.contains(r)) {
            return Ok(path.clone());
        }
        held.extend(ids);
    }
    match roots.iter().find(|r| !held.contains(r)) {
        Some(r) => Err(format!(
            "no module of this package holds the trace's root item {r}; name the program"
        )),
        None => Err("no one module holds every root item of the trace; name the program".into()),
    }
}

/// Check `t.file` and record its run under the debugger.
pub(crate) fn record(t: &Target) -> Result<Db, String> {
    record_with(t, None, None, &mut 0)
}

pub(crate) fn record_with(
    t: &Target,
    root: Option<&Path>,
    limits: Option<yan_interp::Limits>,
    spent: &mut u64,
) -> Result<Db, String> {
    let mut db = yan_db::Database::new(false, false);
    if let Some(root) = root {
        db = db.confined(root);
    }
    let files = db
        .open(t.file)
        .map(|f| yan_db::module_files(&db, f))
        .unwrap_or_default();
    let edition = crate::tracebuild::edition(&mut db, t.file);
    let module = crate::checked_or(&mut db, t.file).map_err(|e| match e {
        Ok(diags) => diags
            .iter()
            .map(|d| d.render_line(None))
            .collect::<Vec<_>>()
            .join("\n"),
        Err(msg) => msg,
    })?;
    crate::tracebuild::set(edition, module, &[t.test.as_deref().unwrap_or("main")])?;
    let name = t.file.display().to_string();
    if let Ok(m) = yan_opt::optimize(&name, module)
        && let Ok(p) = yan_mir::lower(&m)
        && crate::touches_raw_memory(&p)
    {
        return Err("not supported yet: debugging a program that touches raw memory, which runs on the machine backend (R306)".into());
    }
    let m = yan_opt::interp_module(&name, module).map_err(|e| match e {
        yan_opt::Error::Diag(d) => d.render_line(None),
        yan_opt::Error::Unsupported(w) => format!("not supported yet: {w} in drop elaboration"),
    })?;
    let f = t.test.as_deref().unwrap_or("main");
    let defined = m
        .items
        .iter()
        .any(|i| matches!(&i.kind, yan_core::ast::ItemKind::Fn(d) if d.path.join(".") == f));
    if !defined {
        return Err(format!("{}: no function `{f}` to debug", t.file.display()));
    }
    let run = Run {
        trace: t.trace.as_deref(),
        max_ops: t.max_ops,
    };
    let mut rec = debug::record_with_usage(
        &m,
        module,
        f,
        t.test.is_some(),
        t.args.clone(),
        run,
        limits,
        spent,
    )?;
    if rec.steps() == 0
        && let debug::End::Unsupported(w) = rec.end()
    {
        return Err(format!("not supported yet: {w}"));
    }
    rec.set_files(&name, &|item| {
        yan_db::file_of_item(&files, item).map(|f| f.display().to_string())
    });
    Ok(rec)
}

/// A revision's file, with its temporary workspace kept alive while consumers read it.
pub(crate) struct Revision {
    pub path: PathBuf,
    _scratch: Option<tempfile::TempDir>,
}

impl Revision {
    /// The temporary directory a git revision's file was written to; none for a file.
    fn dir(&self) -> Option<&Path> {
        self._scratch.as_ref().map(tempfile::TempDir::path)
    }
}

/// The program as it is at `rev`: a file, or a git revision of `file`. A
/// revision is never passed to git as an option. `yan profile --diff` reads its revision here too.
pub(crate) fn rev_file(file: &Path, rev: &str) -> Result<Revision, String> {
    if Path::new(rev).is_file() {
        return Ok(Revision {
            path: PathBuf::from(rev),
            _scratch: None,
        });
    }
    if rev.starts_with('-') {
        return Err(format!("`{rev}` is neither a file nor a git revision"));
    }
    let dir = file.parent().filter(|d| !d.as_os_str().is_empty());
    let name = file
        .file_name()
        .ok_or_else(|| format!("{}: not a file", file.display()))?;
    let out = std::process::Command::new("git")
        .arg("-C")
        .arg(dir.unwrap_or(Path::new(".")))
        .arg("show")
        .arg(format!("{rev}:./{}", name.to_string_lossy()))
        .output()
        .map_err(|e| format!("`{rev}` is not a file, and git cannot run: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "`{rev}` is neither a file nor a git revision of {}: {}",
            file.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    let scratch =
        crate::scratch::private("yan-rev-").map_err(|e| format!("revision scratch: {e}"))?;
    let path = scratch.path().join(name);
    std::fs::File::create_new(&path)
        .and_then(|mut f| f.write_all(&out.stdout))
        .map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(Revision {
        path,
        _scratch: Some(scratch),
    })
}

/// Answer one query over the record `db` of `t`; `diverge` records `t` again at the revision,
/// replaying the same trace.
pub(crate) fn answer(db: &Db, t: &Target, text: &str) -> Result<Answer, String> {
    answer_with(db, t, text, None, None, &mut 0)
}

fn answer_with(
    db: &Db,
    t: &Target,
    text: &str,
    root: Option<&Path>,
    limits: Option<yan_interp::Limits>,
    spent: &mut u64,
) -> Result<Answer, String> {
    match Query::parse(text)? {
        Query::Diverge(rev) => {
            let base = yan_rt::heap::live();
            let mut record_other = |path: &Path| {
                record_with(
                    &Target {
                        file: path,
                        // A test runs under the test handler set, so it needs no trace.
                        trace: t.test.is_none().then(|| db.trace().to_vec()),
                        test: t.test.clone(),
                        args: t.args.clone(),
                        max_ops: t.max_ops,
                    },
                    root,
                    limits,
                    spent,
                )
            };
            let other = if let Some(root) = root {
                record_other(&beneath_path(root, &rev, "diverge")?)?
            } else {
                record_other(&rev_file(t.file, &rev)?.path)?
            };
            let left = limits.map_or(usize::MAX, |l| {
                l.heap
                    .saturating_sub(yan_rt::heap::live().saturating_sub(base))
            });
            debug::diverge_with_heap(db, &other, &rev, left)
        }
        q => db.answer_with_heap(&q, limits.map_or(usize::MAX, |l| l.heap)),
    }
}

/// Print an answer as text, or as one JSON object per line.
fn print(a: Answer, json: bool, max_tokens: Option<usize>, out: &mut dyn Write) {
    let (j, text) = a.render(max_tokens);
    let _ = if json {
        writeln!(out, "{j}")
    } else {
        writeln!(out, "{text}")
    };
}

/// `yan debug FILE [QUERY...]`.
pub(crate) fn command(
    t: &Target,
    queries: &[String],
    json: bool,
    max_tokens: Option<usize>,
) -> ExitCode {
    let db = match record(t) {
        Ok(db) => db,
        Err(msg) => {
            eprintln!("yan: {msg}");
            return ExitCode::from(2);
        }
    };
    let mut out = std::io::stdout().lock();
    if !queries.is_empty() {
        for q in queries {
            match answer(&db, t, q) {
                Ok(a) => print(a, json, max_tokens, &mut out),
                Err(msg) => {
                    eprintln!("error: {msg}");
                    return ExitCode::FAILURE;
                }
            }
        }
        return ExitCode::SUCCESS;
    }
    session(
        &db,
        t,
        json,
        max_tokens,
        &mut std::io::stdin().lock(),
        &mut out,
    );
    ExitCode::SUCCESS
}

/// A session: one command per line until `quit` or the end of input.
fn session(
    db: &Db,
    t: &Target,
    json: bool,
    max_tokens: Option<usize>,
    input: &mut dyn BufRead,
    out: &mut dyn Write,
) {
    let mut s = Session::new(db);
    let last = db
        .last()
        .map_or(String::new(), |s| format!(" (last op {})", db.describe(s)));
    let _ = writeln!(
        out,
        "recorded {} ops; the run {}{last}",
        db.steps(),
        db.end().render()
    );
    print(
        db.answer_state("state", s.cursor, Some(s.cursor)),
        json,
        max_tokens,
        out,
    );
    for line in input.lines() {
        let Ok(line) = line else { break };
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if matches!(line, "quit" | "q" | "exit") {
            break;
        }
        let r = match Query::parse(line) {
            Ok(Query::Diverge(_)) => answer(db, t, line),
            _ => s.command(line),
        };
        match r {
            Ok(a) => print(a, json, max_tokens, out),
            Err(msg) => {
                let _ = writeln!(out, "error: {msg}");
            }
        }
        let _ = out.flush();
    }
}

/// The MCP `debug` tool (21.4): stateless, so each call records the run again, and
/// token-budgeted. `file` and `trace` resolve beneath the served root (R676).
/// `p`, a relative path that stays beneath `root` (the MCP server's served root).
fn beneath_path(root: &Path, p: &str, key: &str) -> Result<PathBuf, String> {
    let rel = Path::new(p);
    if rel.is_absolute()
        || rel
            .components()
            .any(|c| !matches!(c, std::path::Component::Normal(_)))
    {
        return Err(format!(
            "`{key}`: `{p}` is not a path beneath the served root"
        ));
    }
    let full = root.join(rel);
    let (Ok(r), Ok(f)) = (root.canonicalize(), full.canonicalize()) else {
        return Err(format!("`{key}`: no file `{p}`"));
    };
    if !f.starts_with(&r) {
        return Err(format!("`{key}`: `{p}` leaves the served root"));
    }
    Ok(f)
}

pub(crate) fn tool(
    root: &Path,
    args: &serde_json::Value,
    max_ops: usize,
    limits: yan_interp::Limits,
    ops: &mut u64,
) -> Result<serde_json::Value, String> {
    let root = &root
        .canonicalize()
        .map_err(|e| format!("{}: {e}", root.display()))?;
    let beneath = |key: &str| -> Result<Option<PathBuf>, String> {
        args[key]
            .as_str()
            .map(|p| beneath_path(root, p, key))
            .transpose()
    };
    let file = beneath("file")?.ok_or("missing `file`")?;
    let query = args["query"].as_str().ok_or("missing `query`")?;
    if query.trim_start().starts_with("set") {
        return Err("MCP queries are stateless: setting a variable is allowed only in a live session (R306)".into());
    }
    let trace = match beneath("trace")? {
        Some(p) => Some(std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?),
        None => None,
    };
    let test = args["test"].as_str().map(str::to_owned);
    if trace.is_none() && test.is_none() {
        return Err("the debug tool replays a `trace` or runs a `test`; it never binds a live capability (R306)".into());
    }
    let t = Target {
        file: &file,
        trace,
        test,
        args: Vec::new(),
        max_ops,
    };
    let base = yan_rt::heap::live();
    let mut db = record_with(&t, Some(root), Some(limits), ops)?;
    if let Ok(r) = root.canonicalize() {
        db.relative_to(&r);
    }
    let left = yan_interp::Limits {
        heap: limits
            .heap
            .saturating_sub(yan_rt::heap::live().saturating_sub(base)),
        steps: limits.steps.saturating_sub(*ops),
        ..limits
    };
    let a = answer_with(&db, &t, query, Some(root), Some(left), ops)?;
    let budget = args["max_tokens"].as_u64().map_or(2000, |n| n as usize);
    let (j, text) = a.render(Some(budget));
    Ok(serde_json::json!({
        "content": [{"type": "text", "text": text}],
        "structuredContent": j,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn program(name: &str, src: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("yan-debug-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("m.yag");
        std::fs::write(&p, src).unwrap();
        p
    }

    #[cfg(unix)]
    #[test]
    fn revision_files_have_independent_private_lifetimes() {
        use std::os::unix::fs::PermissionsExt;

        let repo = tempfile::tempdir().unwrap();
        let git = |args: &[&str]| {
            let output = std::process::Command::new("git")
                .current_dir(repo.path())
                .args(args)
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
        };
        git(&["init", "-q"]);
        let file = repo.path().join("m.yag");
        std::fs::write(&file, "revision source").unwrap();
        git(&["add", "m.yag"]);
        git(&[
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
            "-c",
            "commit.gpgsign=false",
            "commit",
            "-qm",
            "test revision",
        ]);
        let first = rev_file(&file, "HEAD").unwrap();
        let second = rev_file(&file, "HEAD").unwrap();
        assert_ne!(first.path.parent(), second.path.parent());
        let parent = first.path.parent().unwrap();
        assert_eq!(
            parent.metadata().unwrap().permissions().mode() & 0o777,
            0o700
        );
        let path = first.path.clone();
        drop(first);
        assert!(!path.exists());
        assert_eq!(
            std::fs::read_to_string(second.path.as_path()).unwrap(),
            "revision source"
        );
    }

    const SRC: &str = "def scale(x: int, k: int) -> int:\n    y = x * k\n    return y + 1\n\npub def main() uses io:\n    total = 0\n    xs = [1, 2, 3]\n    for x in xs:\n        total += scale(x, 2)\n    io.print(total)\n";

    fn target(p: &Path) -> Target<'_> {
        Target {
            file: p,
            trace: None,
            test: None,
            args: Vec::new(),
            max_ops: debug::MAX_OPS,
        }
    }

    fn text(db: &Db, t: &Target, q: &str) -> String {
        answer(db, t, q).unwrap().render(None).1
    }

    #[test]
    fn limited_recording_reports_work_without_returning_a_trace() {
        let p = program(
            "limited",
            "def test_grow():\n    xs = [0]\n    while True:\n        xs = xs + xs\n",
        );
        let t = Target {
            test: Some("test_grow".into()),
            ..target(&p)
        };
        let mut spent = 0;
        let limits = yan_interp::Limits {
            steps: 100,
            heap: 1 << 20,
            ..yan_interp::Limits::default()
        };
        let Err(error) = record_with(&t, None, Some(limits), &mut spent) else {
            panic!("the recording exceeded its heap allowance");
        };
        assert!(error.contains("heap budget"), "{error}");
        assert!((1..limits.steps).contains(&spent), "{spent}");
    }

    #[test]
    fn recorded_queries_apply_one_heap_allowance() {
        let p = program("heap-query", SRC);
        let t = target(&p);
        let db = record(&t).unwrap();
        for q in [
            "at(9, total)",
            "last_write(10, total)",
            "state(9)",
            "why(10, total)",
        ] {
            let q = Query::parse(q).unwrap();
            assert!(db.answer_with_heap(&q, 1 << 20).is_ok(), "{q:?}");
            assert!(db.answer_with_heap(&q, 700).is_err(), "{q:?}");
        }
    }

    #[test]
    fn answers_at_why_and_last_write_over_one_run() {
        let p = program("q", SRC);
        let t = target(&p);
        let db = record(&t).unwrap();
        assert_eq!(db.end(), &debug::End::Returned);
        let at = text(&db, &t, "at(9, total)");
        assert!(at.contains("#1") && at.contains("total = 0"), "{at}");
        assert!(at.contains("#3") && at.contains("total = 8"), "{at}");
        let at = text(&db, &t, "at(3, y * 2)");
        assert!(
            at.contains("y * 2 = 4") && at.contains("y * 2 = 12"),
            "{at}"
        );
        let why = text(&db, &t, "why(10, total)");
        assert!(why.starts_with("total = 15 at"), "{why}");
        assert!(why.contains("total = 8"), "{why}");
        assert!(why.contains("y = 6"), "{why}");
        assert!(why.contains("x = 3 (argument)"), "{why}");
        let lw = text(&db, &t, "last_write(10, total)");
        assert!(lw.contains("last written at") && lw.contains(":9:"), "{lw}");
        assert!(lw.contains("(was 8)"), "{lw}");
    }

    #[test]
    fn a_rebinding_that_ends_with_its_block_is_not_read_after_it() {
        let p = program(
            "shadow",
            "def f(c: bool) -> int:\n    p = 3\n    if c:\n        for p in [5, 6]:\n            _ = p\n    return p\n\npub def main() uses io:\n    io.print(f(True))\n",
        );
        let t = target(&p);
        let db = record(&t).unwrap();
        let inside = text(&db, &t, "at(5, p)");
        assert!(
            inside.contains("p = 5") && inside.contains("p = 6"),
            "{inside}"
        );
        let after = text(&db, &t, "at(6, p)");
        assert!(
            after.contains("p = 3") && !after.contains("p = 6"),
            "{after}"
        );
    }

    #[test]
    fn steps_forward_and_back_through_calls() {
        let p = program("m", SRC);
        let t = target(&p);
        let db = record(&t).unwrap();
        let mut s = Session::new(&db);
        let first = s.cursor;
        assert!(s.command("where").unwrap().render(None).1.contains(":6:"));
        s.command("break 2").unwrap();
        let c = s.command("continue").unwrap().render(None).1;
        assert!(c.contains("in scale") && c.contains("x = 1"), "{c}");
        let o = s.command("out").unwrap().render(None).1;
        assert!(o.contains("in main"), "{o}");
        let rc = s.command("reverse_continue").unwrap().render(None).1;
        assert!(rc.contains("in scale"), "{rc}");
        while s.command("back").unwrap().render(None).1.starts_with('@') && s.cursor != first {}
        assert_eq!(s.cursor, first);
        assert!(
            s.command("set total = 1")
                .unwrap_err()
                .starts_with("not supported yet")
        );
    }

    #[test]
    fn a_trace_replays_capabilities_and_diverge_finds_the_changed_write() {
        let p = program(
            "d",
            "pub def main() uses io, env:\n    n = len(env.args())\n    m = n * 10\n    io.print(m)\n",
        );
        // Record a live run's trace with two arguments, then replay it.
        let mut t = target(&p);
        t.args = vec!["a".into(), "b".into()];
        let live = record(&t).unwrap();
        let trace = live.trace().to_vec();
        let t2 = Target {
            trace: Some(trace),
            args: Vec::new(),
            ..target(&p)
        };
        let db = record(&t2).unwrap();
        let why = text(&db, &t2, "why(4, m)");
        assert!(why.contains("m = 20"), "{why}");
        assert!(why.contains("capability env.args"), "{why}");
        let other = p.with_file_name("rev.yag");
        std::fs::write(&other, "pub def main() uses io, env:\n    n = len(env.args())\n    m = n * 100\n    io.print(m)\n").unwrap();
        let d = text(&db, &t2, &format!("diverge({})", other.display()));
        assert!(d.contains("m = 20") && d.contains("m = 200"), "{d}");
        assert!(d.starts_with("the runs diverge"), "{d}");
    }
}
