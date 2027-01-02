//! `yan test` (18.4, R300, R309, R315): run the `test_` functions, `ex` lines and doc fences of a
//! package, and with `--bench` its `bench_` functions (R307), and with `--gate` hold the approved
//! tests and snapshot files in `tests.lock` to their hashes. Verdicts are cached as 18.4 allows;
//! a test's snapshots (R302) are cached with its verdict and compared with the stored files on
//! every run.

use yan_core::discovery::{is_file, kind};

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use yan_core::ast::{self as y, ItemKind};
use yan_core::hash::Hashed;
use yan_db::{Database, Loaded};
use yan_diag::{DEFAULT_MAX_ERRORS, Diagnostic, Severity, Span, finish};
use yan_interp::{Limits, Stop};
use yan_rt::fault::{Fired, plan_hash};

use crate::mcp::Budget;

use crate::examples;
use crate::snapshot;

/// What a run does with snapshots that differ from their stored files (R302).
#[derive(Clone, Copy, PartialEq)]
pub enum Snapshots {
    /// Fail the test and write each `<file>.new`.
    Propose,
    /// Apply them, for the tests that otherwise pass, as one patch (`yan test --update`).
    Update,
    /// Fail the test and write nothing.
    Compare,
}

/// One test's outcome.
pub struct Record {
    /// `module.test_name`.
    pub id: String,
    pub hash: String,
    pub approved: bool,
    pub verdict: Verdict,
    /// What the test printed, shown when it fails.
    pub output: String,
    pub cached: bool,
    /// Review keys of the module's items the test reaches, itself included.
    pub reach: Vec<String>,
    /// The seed and fault plan hash of a failing simulated run (RFC 0070 D3).
    pub sim: Option<(i128, String)>,
    /// The shrunk arguments of a failing property test (R301), `name = value` each.
    pub counterexample: Option<String>,
    /// The abstract steps the test took on the interpreter (R307, R309), all its cases and
    /// seeds together; `None` when it did not run or its cached verdict holds no count.
    pub instructions: Option<u64>,
    /// The test's snapshot files against what it took (R302).
    pub snapshots: Vec<snapshot::Outcome>,
    /// The stored trace a `@replay` test replays, under the package root (R1485).
    pub trace: Option<String>,
    /// The command that repeats a failure, where `yan test --only <id>` does not: a schedule
    /// `yan test --explore` found (R304).
    pub repro: Option<String>,
    /// The backend that ran the test, where it is not the interpreter.
    pub backend: Option<&'static str>,
}

impl Record {
    /// A test that fails without running, for `why`.
    fn failed(id: String, why: String) -> Self {
        Record {
            id,
            hash: String::new(),
            approved: false,
            verdict: Verdict::Fail(why),
            output: String::new(),
            cached: false,
            reach: Vec::new(),
            sim: None,
            counterexample: None,
            instructions: None,
            snapshots: Vec::new(),
            trace: None,
            repro: None,
            backend: None,
        }
    }
}

/// The doc fences of module `module` that do not compile, by test id, each with its first
/// error: such a fence fails (R315) rather than being left without a verdict (#2637 item 2).
fn uncompiled_fences(
    path: &str,
    module: &str,
    raw: &[Diagnostic],
    exs: &[examples::Example],
) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = Vec::new();
    for d in raw.iter().filter(|d| d.severity == Severity::Error) {
        if let Some(x) =
            examples::owner(path, d, exs).filter(|x| matches!(x.kind, examples::Kind::Fence))
        {
            let id = x.id(module);
            if !out.iter().any(|(i, _)| *i == id) {
                out.push((id, format!("{} {}", d.code, d.message)));
            }
        }
    }
    out
}

/// `yan test --sim[=N]` (RFC 0070): `sweep` seeds per simulated test, or exactly `seed`.
#[derive(Clone, Copy)]
pub struct Sim {
    pub sweep: u32,
    pub seed: Option<i128>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    Pass,
    /// The test returned a failure or panicked with this kind.
    Fail(String),
    /// The deterministic step budget ran out (R309).
    Budget,
    /// The test reaches a typed hole (R309, 21.2), so it was not run; why, with the hole.
    Incomplete(String),
}

impl Verdict {
    pub fn name(&self) -> &'static str {
        match self {
            Verdict::Pass => "pass",
            Verdict::Fail(_) => "fail",
            Verdict::Budget => "budget",
            Verdict::Incomplete(_) => "incomplete",
        }
    }

    fn json(&self) -> serde_json::Value {
        match self {
            Verdict::Fail(k) => serde_json::json!({"verdict": "fail", "panic": k}),
            v => serde_json::json!({"verdict": v.name()}),
        }
    }

    fn from_json(v: &serde_json::Value) -> Option<Verdict> {
        match v.get("verdict")?.as_str()? {
            "pass" => Some(Verdict::Pass),
            "budget" => Some(Verdict::Budget),
            "fail" => Some(Verdict::Fail(v.get("panic")?.as_str()?.to_owned())),
            _ => None,
        }
    }
}

pub struct Report {
    pub diags: Vec<Diagnostic>,
    pub tests: Vec<Record>,
    /// Under `--fuzz`, each fuzzed test's executions, corpus and edges (R303).
    pub fuzz: Vec<crate::fuzz::Fuzzed>,
    /// Under `--coverage`, the package totals; the reports are written (R303).
    pub coverage: Option<crate::coverage::Summary>,
    /// Under `--bench`, each bench that ran to the end, with its count and wall time (R307).
    pub bench: Vec<crate::bench::Benched>,
    /// Under `--update`, the snapshot files written, as one patch (R302).
    pub updated: Vec<String>,
    /// Under `--explore`, each explored test's handler and executions (R304).
    pub explore: Vec<crate::explore::Explored>,
}

impl Report {
    /// Whether the run failed: an error, or under `--gate` a failing approved test, else any
    /// failing test.
    pub fn failed(&self, gate: bool) -> bool {
        self.diags.iter().any(|d| d.severity == Severity::Error)
            || self
                .tests
                .iter()
                .any(|t| t.verdict != Verdict::Pass && (t.approved || !gate))
    }

    pub fn json(&self) -> serde_json::Value {
        let mut out: Vec<serde_json::Value> = self
            .diags
            .iter()
            .map(|d| serde_json::to_value(d).expect("records serialize"))
            .collect();
        out.extend(self.tests.iter().map(|t| {
            let mut test = serde_json::json!({
                "kind": "test",
                "id": t.id,
                "hash": t.hash,
                "approved": t.approved,
                "verdict": t.verdict.name(),
                "panic": match &t.verdict {
                    Verdict::Fail(k) => Some(k.as_str()),
                    _ => None,
                },
                "cached": t.cached,
                "instructions": t.instructions,
                "counterexample": t.counterexample,
                "repro": t.repro.clone().unwrap_or_else(|| repro(&t.id, t.sim.as_ref())),
                "snapshots": t.snapshots.iter().map(snapshot::Outcome::json).collect::<Vec<_>>(),
            });
            if let Some(b) = t.backend {
                test["backend"] = b.into();
            }
            test
        }));
        out.extend(self.bench.iter().map(crate::bench::Benched::json));
        out.extend(self.explore.iter().map(crate::explore::Explored::json));
        out.extend(self.fuzz.iter().map(crate::fuzz::Fuzzed::json));
        out.extend(self.coverage.iter().map(crate::coverage::Summary::json));
        serde_json::Value::Array(out)
    }

    pub fn lines(&self) -> Vec<String> {
        let mut out = yan_diag::render_lines(&self.diags);
        for t in &self.tests {
            let status = if t.approved { "approved" } else { "proposed" };
            let why = match &t.verdict {
                Verdict::Pass => continue,
                Verdict::Fail(k) => match &t.sim {
                    Some((seed, plan)) => format!("failed: {k} | seed: {seed} | faults: {plan}"),
                    None => format!("failed: {k}"),
                },
                Verdict::Budget => "ran out of its step budget".to_owned(),
                Verdict::Incomplete(why) => {
                    out.push(format!(
                        "INCOMPLETE {} ({status}) {why} | repro: {}",
                        t.id,
                        repro(&t.id, t.sim.as_ref())
                    ));
                    continue;
                }
            };
            let why = match &t.counterexample {
                Some(c) => format!("{why} | counterexample: {c}"),
                None => why,
            };
            out.push(format!(
                "FAIL {} ({status}) {why}{} | repro: {}",
                t.id,
                if t.output.is_empty() {
                    String::new()
                } else {
                    format!(" | output: {}", t.output.trim_end().replace('\n', "\\n"))
                },
                t.repro
                    .clone()
                    .unwrap_or_else(|| repro(&t.id, t.sim.as_ref()))
            ));
        }
        out.extend(self.bench.iter().map(crate::bench::Benched::line));
        out.extend(self.explore.iter().map(crate::explore::Explored::line));
        out.extend(self.fuzz.iter().map(crate::fuzz::Fuzzed::line));
        out.extend(self.coverage.iter().map(crate::coverage::Summary::line));
        let updated = self.tests.iter().flat_map(|t| &t.snapshots);
        out.extend(
            updated
                .filter(|o| o.updated)
                .map(|o| format!("UPDATED {}", o.line())),
        );
        if !self.updated.is_empty() {
            let n = self.updated.len();
            out.push(format!(
                "{n} snapshot file{} updated as one patch, proposed until tests.lock approves {} \
                 (R300); `yan undo {n}` reverts it",
                if n == 1 { "" } else { "s" },
                if n == 1 { "it" } else { "them" },
            ));
        }
        let passed = self.tests.iter().filter(|t| t.verdict == Verdict::Pass);
        out.push(format!(
            "{} of {} tests passed",
            passed.count(),
            self.tests.len()
        ));
        out
    }
}

fn repro(id: &str, sim: Option<&(i128, String)>) -> String {
    match sim {
        Some((seed, _)) => format!("yan test --sim --seed {seed} --only {id}"),
        None if is_bench(id) => format!("yan test --bench --only {id}"),
        None => format!("yan test --only {id}"),
    }
}

/// Whether test `id` names a `bench_` function (R309).
fn is_bench(id: &str) -> bool {
    id.rsplit('.')
        .next()
        .is_some_and(|f| f.starts_with("bench_"))
}

/// The wall-clock timeout of an I/O test, which gets no step budget (R309): Bazel's default for
/// a test of no declared size (`moderate`).
const IO_TIMEOUT: Duration = Duration::from_secs(300);

/// The modules of the package at `root`: every `.yag` and `.yn` file under `src/`, or under
/// `root` when it has no `src/`, keyed by module path, then the black-box roots `tests/`,
/// `examples/` and `benches/` keyed with the root's name leading (RFC 0084 D8).
pub fn modules(root: &Path) -> Result<BTreeMap<String, PathBuf>, String> {
    discover_modules(root, false)
}

pub(crate) fn confined_modules(root: &Path) -> Result<BTreeMap<String, PathBuf>, String> {
    discover_modules(root, true)
}

fn discover_modules(root: &Path, confined: bool) -> Result<BTreeMap<String, PathBuf>, String> {
    let has_src = kind(&root.join("src")).is_ok_and(|ty| ty.is_dir());
    let base = if has_src {
        root.join("src")
    } else {
        root.to_path_buf()
    };
    let mut out = BTreeMap::new();
    collect(root, &base, "", confined, &mut out)?;
    if has_src {
        for black_box in ["tests", "examples", "benches"] {
            collect(root, &root.join(black_box), black_box, confined, &mut out)?;
        }
    }
    Ok(out)
}

fn collect(
    root: &Path,
    base: &Path,
    lead: &str,
    confined: bool,
    out: &mut BTreeMap<String, PathBuf>,
) -> Result<(), String> {
    if !lead.is_empty() && !kind(base).is_ok_and(|ty| ty.is_dir()) {
        return Ok(());
    }
    let mut dirs = vec![base.to_path_buf()];
    while let Some(d) = dirs.pop() {
        let entries = if confined {
            let rel = d.strip_prefix(root).expect("under the root");
            yan_rt::beneath::list_regular_dir(root, rel)
        } else {
            std::fs::read_dir(&d)
                .and_then(|entries| entries.map(|e| e.map(|e| e.file_name())).collect())
        };
        let entries = match entries {
            Ok(entries) => entries,
            Err(e)
                if d == base
                    && !lead.is_empty()
                    && (!confined || e.kind() == std::io::ErrorKind::NotFound) =>
            {
                return Ok(());
            }
            Err(e) => return Err(format!("{}: {e}", d.display())),
        };
        for entry in entries {
            let p = d.join(entry);
            let ty = kind(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            // Discovery skips links to directories (#3211), but under a served root every link stays
            // listed so that listing or reading it is refused rather than silently skipped.
            if ty.is_dir() || (confined && ty.is_symlink() && p.is_dir()) {
                if p.file_name().is_some_and(|n| n != ".yir") {
                    dirs.push(p);
                }
                continue;
            }
            let Some(ext) = p.extension().and_then(|e| e.to_str()) else {
                continue;
            };
            if !(is_file(&p, ty) || confined)
                || !matches!(ext, "yag" | "yn")
                || p == root.join(format!("package.{ext}"))
            {
                continue;
            }
            let rel = p
                .strip_prefix(base)
                .expect("under the base")
                .with_extension("");
            let name: Vec<String> = (!lead.is_empty())
                .then(|| lead.to_owned())
                .into_iter()
                .chain(
                    rel.components()
                        .map(|c| c.as_os_str().to_string_lossy().into_owned()),
                )
                .collect();
            out.insert(name.join("."), p);
        }
    }
    Ok(())
}

/// A locked test: its path, hash and the line of `tests.lock` that names it.
pub struct Locked {
    pub path: String,
    pub hash: String,
    line: u32,
}

pub fn lock(root: &Path) -> Result<Vec<Locked>, String> {
    let file = root.join("tests.lock");
    let Ok(text) = std::fs::read_to_string(&file) else {
        return Ok(Vec::new());
    };
    let doc: toml::Table = text.parse().map_err(|e| format!("tests.lock: {e}"))?;
    if doc.get("format").and_then(toml::Value::as_integer) != Some(1) {
        return Err("tests.lock: expected `format = 1`".into());
    }
    let Some(tests) = doc.get("test") else {
        return Ok(Vec::new());
    };
    let tests = tests
        .as_array()
        .ok_or("tests.lock: `test` is not an array of tables")?;
    let mut out = Vec::new();
    for t in tests {
        let field = |k: &str| {
            t.get(k)
                .and_then(toml::Value::as_str)
                .map(str::to_owned)
                .ok_or(format!("tests.lock: a test without `{k}`"))
        };
        let path = field("path")?;
        let line = text
            .lines()
            .position(|l| l.contains(&format!("\"{path}\"")))
            .map_or(1, |k| k as u32 + 1);
        out.push(Locked {
            hash: field("hash")?,
            path,
            line,
        });
    }
    Ok(out)
}

/// The canonical Yan Core text of one item of `m`.
pub fn yan_text(m: &y::Module, it: &y::Item) -> String {
    yan_core::print(&y::Module {
        header: Vec::new(),
        path: m.path.clone(),
        items: vec![it.clone()],
    })
}

/// Strip bodies for the interface contribution to a test approval (R300).
fn interface_text(m: &y::Module, it: &y::Item) -> String {
    let mut it = it.clone();
    let signature = |f: &mut y::FnDef| f.body = None;
    match &mut it.kind {
        ItemKind::Fn(f) | ItemKind::Gen(f) => signature(f),
        ItemKind::Inst(i) => signature(&mut i.def),
        ItemKind::Impl(i) => i.fns.iter_mut().for_each(signature),
        ItemKind::Trait(t) => {
            t.sigs.iter_mut().for_each(signature);
            t.derived.iter_mut().flatten().for_each(signature);
        }
        ItemKind::Test(t) => t.body.stmts.clear(),
        _ => {}
    }
    yan_text(m, &it)
}

/// The item's canonical hash input, shared by test approvals and benchmark counters.
fn test_key(m: &y::Module, it: &y::Item, ex: Option<&examples::Example>) -> String {
    let text = yan_text(m, it);
    let mut key = format!("yan test hash 1\0{text}");
    if let Some(want) = ex.and_then(|x| x.panics.as_ref()) {
        let message = want.message.as_deref().unwrap_or("");
        use std::fmt::Write;
        write!(
            key,
            "\0panics\0{}\0{}\0{message}",
            want.kind,
            u8::from(want.message.is_some())
        )
        .expect("writing to String");
    }
    key
}

fn digest_test_key(key: &str) -> String {
    format!("blake3:{}", blake3::hash(key.as_bytes()).to_hex())
}

/// R300: walk the resolved Core references through test support only. A sorted set of
/// contributions binds the whole helper closure, including cycles, without hashing
/// implementation bodies behind an ordinary interface.
fn test_hash(
    m: &y::Module,
    hashes: &[Hashed],
    support: &[bool],
    start: usize,
    ex: Option<&examples::Example>,
) -> String {
    let mut key = test_key(m, &m.items[start], ex);
    let mut seen = vec![false; hashes.len()];
    seen[start] = true;
    let mut todo = hashes[start].refs.clone();
    let mut refs = Vec::new();
    while let Some(i) = todo.pop() {
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        let item = &m.items[i];
        let text = if support[i] {
            todo.extend(&hashes[i].refs);
            yan_text(m, item)
        } else {
            interface_text(m, item)
        };
        refs.push((&hashes[i].key, support[i], blake3::hash(text.as_bytes())));
    }
    refs.sort_unstable_by(|a, b| (a.0, a.1, a.2.as_bytes()).cmp(&(b.0, b.1, b.2.as_bytes())));
    for (path, helper, hash) in refs {
        use std::fmt::Write;
        write!(
            key,
            "\0ref\0{path}\0{}\0{}",
            u8::from(helper),
            hash.to_hex()
        )
        .expect("writing to String");
    }
    digest_test_key(&key)
}

/// `assert failed at f.yag:7: \`x == 1\`; left is 0, right is 1`, from the panic's
/// `line N[: values]` message.
fn assert_failed(file: &str, src: &str, msg: &str, at: impl Fn(usize) -> usize) -> String {
    let (line, values) = msg.split_once(": ").unwrap_or((msg, ""));
    let Some(n) = line
        .strip_prefix("line ")
        .and_then(|n| n.parse::<usize>().ok())
    else {
        return format!("panic assert: {msg}");
    };
    let text = src.lines().nth(n - 1).unwrap_or("").trim();
    let text = text.strip_prefix("assert ").unwrap_or(text);
    let mut out = format!("assert failed at {file}:{}: `{text}`", at(n));
    if !values.is_empty() {
        out += &format!("; {values}");
    }
    out
}

/// The files under `docs/fixtures/` by their path there, which the file system of a doc fence
/// holds (R315); `None` without the directory.
fn fixtures(root: &Path) -> Result<Option<BTreeMap<String, String>>, String> {
    let files = yan_rt::beneath::read_tree_confined(root, Path::new("docs/fixtures"))?;
    Ok(files.map(|files| {
        files
            .into_iter()
            .map(|(path, text)| {
                let key: Vec<_> = path
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy())
                    .collect();
                (key.join("/"), text)
            })
            .collect()
    }))
}

/// Whether test `id` is selected by `filter`: the id itself, or a module or function prefix.
fn selected(id: &str, filter: Option<&str>) -> bool {
    filter.is_none_or(|f| {
        id == f
            || id
                .strip_prefix(f)
                .is_some_and(|rest| rest.starts_with(['.', '#']))
    })
}

/// BLAKE3 of the running `yan` binary.
fn toolchain_hash() -> &'static str {
    static H: OnceLock<String> = OnceLock::new();
    H.get_or_init(|| {
        let exe = std::env::current_exe().and_then(std::fs::read);
        exe.map_or_else(|_| String::new(), |b| blake3::hash(&b).to_hex().to_string())
    })
}

/// Indices of the items of `m` that `start` reaches through references, itself included, in
/// order. A method call names no `impl`, so an `impl` is reached with the type or trait it
/// implements: a test of `P` reaches every `impl ... for P` (18.4).
fn reach(m: &y::Module, hashes: &[Hashed], start: usize) -> Vec<usize> {
    let mut seen = vec![false; hashes.len()];
    let mut todo = vec![start];
    loop {
        while let Some(i) = todo.pop() {
            if !std::mem::replace(&mut seen[i], true) {
                todo.extend(&hashes[i].refs);
            }
        }
        todo.extend((0..hashes.len()).filter(|&j| {
            !seen[j]
                && matches!(m.items[j].kind, ItemKind::Impl(_))
                && hashes[j].refs.iter().any(|&r| seen[r])
        }));
        if todo.is_empty() {
            break;
        }
    }
    (0..hashes.len()).filter(|&i| seen[i]).collect()
}

/// Constructors of handlers that are pure functions of their arguments: the test handler set
/// of 7.3 and the `std.sim` hosts (RFC 0070 D1).
const SIM_HANDLERS: &[&str] = &[
    "sim",
    "mem_net",
    "fake_fs",
    "fake_env",
    "fake_proc",
    "virtual",
    "seeded",
    "never",
];

/// How a test binds capabilities.
enum Binds {
    /// No `with` in anything it reaches.
    None,
    /// Only simulated handlers, as sorted `name = constructor` bindings.
    Sim(Vec<String>),
    /// At least one other handler: an I/O test (R309).
    Real,
}

fn binds(m: &y::Module, reached: &[usize]) -> Binds {
    let mut sim = Vec::new();
    for &i in reached {
        let text = yan_text(m, &m.items[i]);
        // Canonical Core binds a handler built on an earlier `let _tN: T = path(...)` line.
        let built = |name: &str| {
            text.lines().find_map(|l| {
                let (lhs, rhs) = l.trim_start().strip_prefix("let ")?.split_once(" = ")?;
                (lhs.split(':').next() == Some(name)).then_some(rhs)
            })
        };
        for l in text.lines() {
            let Some(rest) = l.trim_start().strip_prefix("with ") else {
                continue;
            };
            let (name, rhs) = rest.split_once(" = ").unwrap_or((rest, ""));
            let rhs = rhs.trim_end_matches('{').trim();
            let call = built(rhs).unwrap_or(rhs);
            let ctor = call.split('(').next().unwrap_or("").trim();
            if !SIM_HANDLERS.contains(&ctor.rsplit('.').next().unwrap_or("")) {
                return Binds::Real;
            }
            sim.push(format!("{} = {ctor}", name.trim()));
        }
    }
    if sim.is_empty() {
        return Binds::None;
    }
    sim.sort();
    sim.dedup();
    Binds::Sim(sim)
}

/// The verdict cache key of 18.4, or None for an I/O test. A simulated test's key also holds
/// its handler bindings and the seed override (RFC 0070 D1).
fn cache_key(
    m: &y::Module,
    hashes: &[Hashed],
    reached: &[usize],
    test: &str,
    seed: Option<i128>,
    cases: Option<u32>,
) -> Option<String> {
    let bound = match binds(m, reached) {
        Binds::Real => return None,
        Binds::None => Vec::new(),
        Binds::Sim(b) => b,
    };
    if toolchain_hash().is_empty() {
        return None;
    }
    let mut h = blake3::Hasher::new();
    h.update(b"yan verdict key 1\0");
    h.update(test.as_bytes());
    for &i in reached {
        h.update(b"\0");
        h.update(hashes[i].identity.to_string().as_bytes());
    }
    for b in &bound {
        h.update(b"\0with\0");
        h.update(b.as_bytes());
    }
    if let Some(s) = seed {
        h.update(b"\0seed\0");
        h.update(&s.to_le_bytes());
    }
    if let Some(n) = cases {
        h.update(b"\0cases\0");
        h.update(&n.to_le_bytes());
    }
    h.update(b"\0");
    h.update(toolchain_hash().as_bytes());
    Some(h.finalize().to_hex().to_string())
}

const CACHE_FILE: &str = ".yan/cache/verdicts.json";

/// The verdict cache: key to `{verdict, panic?, output, instructions?, snaps?}`, `snaps` the
/// snapshots the run took as `[text, raw]` pairs (R302).
struct Cache {
    root: PathBuf,
    entries: serde_json::Map<String, serde_json::Value>,
    dirty: bool,
}

impl Cache {
    fn open(root: &Path) -> Cache {
        let entries = std::fs::read_to_string(root.join(CACHE_FILE))
            .ok()
            .and_then(|t| serde_json::from_str(&t).ok())
            .unwrap_or_default();
        Cache {
            root: root.to_path_buf(),
            entries,
            dirty: false,
        }
    }

    fn get(&self, key: &str) -> Option<(Verdict, String, Option<u64>, Vec<yan_interp::Snap>)> {
        let e = self.entries.get(key)?;
        let output = e.get("output")?.as_str()?.to_owned();
        let steps = e.get("instructions").and_then(serde_json::Value::as_u64);
        let snaps = match e.get("snaps") {
            None => Vec::new(),
            Some(v) => v
                .as_array()?
                .iter()
                .map(|s| {
                    Some(yan_interp::Snap {
                        text: s.get(0)?.as_str()?.to_owned(),
                        raw: s.get(1)?.as_bool()?,
                    })
                })
                .collect::<Option<_>>()?,
        };
        Some((Verdict::from_json(e)?, output, steps, snaps))
    }

    fn put(
        &mut self,
        key: String,
        v: &Verdict,
        output: &str,
        steps: u64,
        snaps: &[yan_interp::Snap],
    ) {
        let mut e = v.json();
        e["output"] = output.into();
        e["instructions"] = steps.into();
        if !snaps.is_empty() {
            e["snaps"] = snaps
                .iter()
                .map(|s| serde_json::json!([s.text, s.raw]))
                .collect();
        }
        self.entries.insert(key, e);
        self.dirty = true;
    }

    fn save(&self) -> Result<(), String> {
        if !self.dirty {
            return Ok(());
        }
        let text = serde_json::to_string(&self.entries).expect("records serialize");
        crate::artifact::write(&self.root, &self.root.join(CACHE_FILE), &text)
    }
}

/// Run every test of the package at `root` that `filter` selects: `test_` functions, `ex` lines
/// (R309) and doc fences (R315), reusing verdicts from `cache`.
pub fn run(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache_root: Option<&Path>,
    budget: Option<&mut Budget>,
) -> Result<Report, String> {
    run_sim(root, filter, gate, cache_root, budget, None, None)
}

/// The stored trace a test's `@replay(path)` binds (7.6), relative to the package root.
fn stored_trace(it: &y::Item) -> Option<&str> {
    match it
        .attrs
        .iter()
        .find(|a| a.name == "replay")?
        .args
        .as_deref()?
    {
        [
            y::AttrArg {
                value: y::ConstVal::Lit(y::Literal::Str(p)),
                ..
            },
        ] => Some(p),
        _ => None,
    }
}

/// Where a replay test runs: the package root, whether reads stay beneath it (an MCP run), and
/// the allowance an MCP run charges.
struct Replaying<'a> {
    root: &'a Path,
    confined: bool,
    budget: Option<&'a mut Budget>,
}

/// Run test `fname` of `file` on the interpreter under replay of the stored `trace` (7.6): it
/// passes when the run ends without a panic, a divergence being the panic `diverged`. Its verdict
/// depends on the trace file, so it is never cached. The trace is read beneath the package root
/// without following a link, and an MCP run's allowance bounds the run and pays for it.
fn replay_test(
    at: Replaying,
    file: &Path,
    fname: &str,
    trace: &str,
    id: String,
    hash: String,
) -> Record {
    let Replaying {
        root,
        confined,
        budget,
    } = at;
    let (start, mut steps) = (Instant::now(), 0u64);
    let verdict = match yan_rt::beneath::read_artifact(root, Path::new(trace)) {
        Err(e) => Verdict::Fail(format!("{trace}: {e}")),
        Ok(bytes) => {
            let t = crate::debug::Target {
                file,
                trace: Some(bytes),
                test: Some(fname.to_owned()),
                args: Vec::new(),
                max_ops: yan_interp::debug::MAX_OPS,
            };
            let limits = budget.as_ref().map(|b| b.limits(Limits::default()));
            let recorded =
                crate::debug::record_with(&t, confined.then_some(root), limits, &mut steps);
            match recorded.map(|db| db.end().clone()) {
                Err(e) => Verdict::Fail(e),
                Ok(yan_interp::debug::End::Panicked(p) | yan_interp::debug::End::Failed(p)) => {
                    Verdict::Fail(p)
                }
                Ok(yan_interp::debug::End::Stopped(n)) => Verdict::Fail(format!(
                    "{trace} stopped after {n} ops before the run ended"
                )),
                Ok(yan_interp::debug::End::Unsupported(w)) => {
                    Verdict::Fail(format!("not supported yet: {w}"))
                }
                Ok(_) => Verdict::Pass,
            }
        }
    };
    if let Some(b) = budget {
        b.spend(steps, start.elapsed());
    }
    Record {
        repro: Some(format!("yan test --only {id}")),
        id,
        hash,
        approved: false,
        verdict,
        output: String::new(),
        cached: false,
        reach: Vec::new(),
        sim: None,
        counterexample: None,
        instructions: Some(steps),
        snapshots: Vec::new(),
        trace: Some(trace.to_owned()),
        backend: None,
    }
}

/// The case budget of a property test (R301): its `@cases(n)`, else `--cases N`, else 100.
fn case_budget(it: &y::Item, run: Option<u32>) -> u32 {
    let attr = it
        .attrs
        .iter()
        .find(|a| a.name == "cases")
        .and_then(|a| match a.args.as_deref() {
            Some(
                [
                    y::AttrArg {
                        value: y::ConstVal::Lit(y::Literal::Int(n)),
                        ..
                    },
                ],
            ) => n.parse().ok(),
            _ => None,
        });
    attr.or(run).unwrap_or(100)
}

/// The generator seed of a property test: a function of its hash and the toolchain's (R301).
fn prop_seed(test_hash: &str) -> u64 {
    let mut h = blake3::Hasher::new();
    h.update(b"yan prop seed 1\0");
    h.update(test_hash.as_bytes());
    h.update(b"\0");
    h.update(toolchain_hash().as_bytes());
    u64::from_le_bytes(h.finalize().as_bytes()[..8].try_into().expect("8 bytes"))
}

/// The fuzzing seed of a property test: a function of its hash and the toolchain's, as its
/// generator seed is (R301, R303), apart from it.
fn fuzz_seed(test_hash: &str) -> u64 {
    let mut h = blake3::Hasher::new();
    h.update(b"yan fuzz seed 1\0");
    h.update(test_hash.as_bytes());
    h.update(b"\0");
    h.update(toolchain_hash().as_bytes());
    u64::from_le_bytes(h.finalize().as_bytes()[..8].try_into().expect("8 bytes"))
}

/// `.yan/examples/<test hash>`: the failing or best-target choice sequences of a property test,
/// one per line, replayed before new cases (R301).
pub(crate) fn examples_file(root: &Path, test_hash: &str) -> PathBuf {
    let hex = test_hash.strip_prefix("blake3:").unwrap_or(test_hash);
    root.join(".yan/examples").join(hex)
}

const SEED_FILE_BYTES: u64 = 1 << 20;
pub(crate) const SEED_BYTES: u64 = 16 << 20;

pub(crate) fn read_examples(
    root: &Path,
    file: &Path,
    remaining: &mut u64,
) -> Result<Vec<Vec<u64>>, String> {
    let rel = file.strip_prefix(root).map_err(|e| e.to_string())?;
    let bytes = match yan_rt::beneath::read_regular(root, rel, SEED_FILE_BYTES.min(*remaining)) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", file.display())),
    };
    *remaining -= bytes.len() as u64;
    let text = String::from_utf8(bytes).map_err(|e| format!("{}: {e}", file.display()))?;
    Ok(text
        .lines()
        .filter_map(|l| l.split_whitespace().map(|n| n.parse().ok()).collect())
        .collect())
}

/// Keep `choices` as the test's failing or best-target example, or drop the file.
pub(crate) fn write_examples(
    root: &Path,
    file: &Path,
    choices: Option<&[u64]>,
) -> Result<(), String> {
    match choices {
        Some(c) => {
            let line: Vec<String> = c.iter().map(u64::to_string).collect();
            crate::artifact::write(root, file, &(line.join(" ") + "\n"))
        }
        None => crate::artifact::remove(root, file, true),
    }
}

/// The sweep seeds of a test are a function of its hash and an index, the same on every
/// machine (RFC 0070 D3).
type PropertyResult = (Result<bool, Stop>, Vec<Fired>, Option<String>);

fn finish_property(
    root: &Path,
    file: &Path,
    p: yan_interp::Prop,
) -> Result<PropertyResult, String> {
    if !matches!(p.result, Err(Stop::Limit(_) | Stop::Unsupported(_))) {
        let failed = !p.choices.is_empty() || p.gave_up;
        let keep = if failed { &p.choices } else { &p.best };
        let keep = (failed || !keep.is_empty()).then_some(&keep[..]);
        write_examples(root, file, keep)?;
    }
    Ok(property_result(p))
}

/// What a property test's outcome comes to (R301): its result, `Ok(false)` when it gave up on
/// discards, the fault plan, and the counterexample, `name = value` for each
/// argument of the failing case.
pub(crate) fn property_result(p: yan_interp::Prop) -> PropertyResult {
    if matches!(p.result, Err(Stop::Limit(_))) {
        return (p.result, p.fired, None);
    }
    if p.gave_up {
        (Ok(false), p.fired, None)
    } else {
        let witness = (!p.args.is_empty()).then(|| p.args.join(", "));
        (p.result, p.fired, witness)
    }
}

#[cfg(test)]
#[test]
fn property_limits_preserve_saved_examples_and_budget_verdict() {
    let temp = tempfile::tempdir().unwrap();
    let file = examples_file(temp.path(), "test");
    write_examples(temp.path(), &file, Some(&[1])).unwrap();
    for gave_up in [false, true] {
        let p = yan_interp::Prop {
            result: Err(Stop::Limit("steps")),
            fired: vec![],
            args: vec![],
            choices: vec![],
            cases: 0,
            gave_up,
            best: vec![],
            ub: None,
        };
        let (result, _, witness) = finish_property(temp.path(), &file, p).unwrap();
        assert!(matches!(result, Err(Stop::Limit("steps"))));
        assert!(witness.is_none());
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "1\n");
    }
}

fn derive_seed(test_hash: &str, index: u32) -> i128 {
    let mut h = blake3::Hasher::new();
    h.update(b"yan sim seed 1\0");
    h.update(test_hash.as_bytes());
    h.update(&index.to_le_bytes());
    let b = h.finalize();
    i128::from(u64::from_le_bytes(b.as_bytes()[..8].try_into().expect("8 bytes")) >> 1)
}

/// The checked interpreter's seed for a test under `yan test --ub` without `--seed`: a function
/// of its hash, so each test reaches its own weak-memory outcomes and repeats them (R1104).
fn ub_seed(test_hash: &str) -> u64 {
    let mut h = blake3::Hasher::new();
    h.update(b"yan ub seed 1\0");
    h.update(test_hash.as_bytes());
    u64::from_le_bytes(h.finalize().as_bytes()[..8].try_into().expect("8 bytes"))
}

pub fn run_sim(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache_root: Option<&Path>,
    budget: Option<&mut Budget>,
    sim: Option<Sim>,
    cases: Option<u32>,
) -> Result<Report, String> {
    run_all(
        root,
        filter,
        gate,
        cache_root,
        budget,
        sim,
        cases,
        false,
        None,
        false,
        Snapshots::Propose,
        None,
        None,
        None,
    )
}

/// `yan test --update` (R302): run every selected test and apply the snapshots that differ from
/// their stored files, for the tests that otherwise pass, as one patch.
pub fn run_update(
    root: &Path,
    filter: Option<&str>,
    cache_root: Option<&Path>,
    sim: Option<Sim>,
    cases: Option<u32>,
) -> Result<Report, String> {
    run_all(
        root,
        filter,
        false,
        cache_root,
        None,
        sim,
        cases,
        false,
        None,
        false,
        Snapshots::Update,
        None,
        None,
        None,
    )
}

/// `yan test --bench` (R307, R309): `run_sim`, and the `bench_` functions `filter` selects, each
/// counted, timed and held to its baseline in `.yan/bench/`. With `opts.update` the baselines are
/// rewritten and the snapshots applied as `yan test --update` does (R302).
pub fn run_bench(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache_root: Option<&Path>,
    sim: Option<Sim>,
    cases: Option<u32>,
    opts: crate::bench::Opts,
) -> Result<Report, String> {
    run_all(
        root,
        filter,
        gate,
        cache_root,
        None,
        sim,
        cases,
        false,
        None,
        false,
        if opts.update {
            Snapshots::Update
        } else {
            Snapshots::Propose
        },
        Some(opts),
        None,
        None,
    )
}

/// `yan test --coverage` (R303): run every selected test, none from the cache, under the
/// interpreter's exact coverage sink, and write the LCOV and JSON reports.
pub fn run_coverage(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    sim: Option<Sim>,
    cases: Option<u32>,
) -> Result<Report, String> {
    run_all(
        root,
        filter,
        gate,
        None,
        None,
        sim,
        cases,
        false,
        None,
        true,
        Snapshots::Propose,
        None,
        None,
        None,
    )
}

/// `yan test --explore[=N]` (R304): run every selected test as `run_sim` does, and explore the
/// schedules of the `@explore` tests, none of them from the cache.
pub fn run_explore(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache_root: Option<&Path>,
    cases: Option<u32>,
    opts: &crate::explore::Opts,
) -> Result<Report, String> {
    run_all(
        root,
        filter,
        gate,
        cache_root,
        None,
        None,
        cases,
        false,
        None,
        false,
        Snapshots::Propose,
        None,
        Some(opts),
        opts.native.then_some(Engine::Native),
    )
}

/// `yan test --fuzz` (R303): fuzz the property tests `opts` selects, on the interpreter.
pub fn run_fuzz(root: &Path, opts: &crate::fuzz::Opts) -> Result<Report, String> {
    run_all(
        root,
        opts.name.as_deref(),
        false,
        None,
        None,
        None,
        None,
        false,
        Some(opts),
        false,
        Snapshots::Propose,
        None,
        None,
        None,
    )
}

/// `yan test --fuzz NAME --ub` (R303, #4093): fuzz the property tests `opts` selects on the
/// checked interpreter, from the seeds, saved inputs and corpus of `run_fuzz`, each case under
/// the test's machine seed or `seed`.
pub fn run_fuzz_ub(
    root: &Path,
    opts: &crate::fuzz::Opts,
    seed: Option<u64>,
) -> Result<Report, String> {
    run_all(
        root,
        opts.name.as_deref(),
        false,
        None,
        None,
        None,
        None,
        false,
        Some(opts),
        false,
        Snapshots::Propose,
        None,
        None,
        Some(Engine::Ub(seed)),
    )
}

/// `yan test --ub` (6.7): run every selected test in the checked interpreter, none from the
/// cache, and report a UB as the test's failure.
pub fn run_ub(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    seed: Option<u64>,
) -> Result<Report, String> {
    run_all(
        root,
        filter,
        gate,
        None,
        None,
        None,
        None,
        false,
        None,
        false,
        Snapshots::Propose,
        None,
        None,
        Some(Engine::Ub(seed)),
    )
}

/// `yan --backend cranelift test` (RFC 0128 D6): run every selected test as native code, each in
/// a process of its own, none from the cache.
pub fn run_native(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cases: Option<u32>,
) -> Result<Report, String> {
    run_all(
        root,
        filter,
        gate,
        None,
        None,
        None,
        cases,
        false,
        None,
        false,
        Snapshots::Propose,
        None,
        None,
        Some(Engine::Native),
    )
}

/// The name of [`Engine::Native`] as `--backend` has it.
pub(crate) const NATIVE: &str = "cranelift";

/// What runs the tests in place of the interpreter.
#[derive(Clone, Copy)]
enum Engine {
    /// The checked interpreter (6.7), under the seed of `--seed`, if any.
    Ub(Option<u64>),
    /// Native code (RFC 0128 D6).
    Native,
}

/// One test `id` (function `fname` of `m`, written in `shown` as `text`, at `at`) that `ran` on
/// another engine than the interpreter, which `repro` repeats: its record without its hash and
/// reach, and a W862 leak report for each allocation still live when it returned (6.9, R1380). A
/// test the engine cannot run has no record and an E017 record at the test instead (R1381); a
/// fault of the engine is a tool failure.
#[allow(clippy::too_many_arguments)]
fn engine_record(
    ran: Result<crate::ubtest::Ran, crate::ubtest::Refused>,
    (fname, id): (&str, &str),
    (shown, text): (&str, &str),
    ex: Option<&examples::Example>,
    exs: &[examples::Example],
    at: Span,
    repro: String,
) -> Result<(Option<Record>, Vec<Diagnostic>), String> {
    let ran = match ran {
        Ok(ran) => ran,
        Err(crate::ubtest::Refused::Unsupported(what)) => {
            let d = yan_db::unsupported_record(shown, text, &what, Some(at)).with_item(id);
            return Ok((None, examples::remap(shown, vec![d], exs)));
        }
        Err(crate::ubtest::Refused::Diag(d)) => {
            return Ok((None, examples::remap(shown, vec![*d], exs)));
        }
        Err(crate::ubtest::Refused::Fault(why)) => return Err(format!("{id}: {why}")),
    };
    let verdict = match (ran.ub, ran.died) {
        (Some((item, what)), _) => Verdict::Fail(format!("ub({item}): {what}")),
        (None, Some(how)) => Verdict::Fail(format!("its process {how}")),
        (None, None) => verdict_of(ran.result, ran.gave_up, ex, shown, text, id)?,
    };
    let counterexample = ran.counterexample.filter(|_| verdict != Verdict::Pass);
    let leaks = crate::ubtest::leak_warnings(&ran.leaks, (shown, at), (fname, id));
    let record = Record {
        id: id.to_owned(),
        hash: String::new(),
        approved: false,
        verdict,
        output: ran.output,
        cached: false,
        reach: Vec::new(),
        sim: None,
        counterexample,
        instructions: None,
        snapshots: Vec::new(),
        trace: None,
        repro: Some(repro),
        backend: None,
    };
    Ok((Some(record), examples::remap(shown, leaks, exs)))
}

/// The tests of the package at `root` whose current code has a verdict in the cache, with that
/// verdict and the output that run printed; nothing is run, and without a cache there are none
/// (R314, R315, RFC 0163).
pub fn cached(root: &Path) -> Result<BTreeMap<String, (Verdict, String)>, String> {
    if !root.join(CACHE_FILE).is_file() {
        return Ok(BTreeMap::new());
    }
    let r = run_all(
        root,
        None,
        false,
        Some(root),
        None,
        None,
        None,
        true,
        None,
        false,
        Snapshots::Compare,
        None,
        None,
        None,
    )?;
    Ok(r.tests
        .into_iter()
        .map(|t| (t.id, (t.verdict, t.output)))
        .collect())
}

/// `run_sim`, or with `replay` only the tests the cache holds a verdict for, without running
/// any, or with `fuzz` the property tests `filter` selects, fuzzed (R303). With `coverage`
/// every test runs under the exact coverage sink and the reports are written (R303). `snapshots`
/// says what becomes of snapshots that differ from their files (R302). With `bench` the `bench_`
/// functions run too (R307). With `engine` every test runs on it, none from the cache.
#[allow(clippy::too_many_arguments)]
fn run_all(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache_root: Option<&Path>,
    mut budget: Option<&mut Budget>,
    sim: Option<Sim>,
    cases: Option<u32>,
    replay: bool,
    fuzz: Option<&crate::fuzz::Opts>,
    coverage: bool,
    snapshots: Snapshots,
    bench: Option<crate::bench::Opts>,
    explore: Option<&crate::explore::Opts>,
    engine: Option<Engine>,
) -> Result<Report, String> {
    // Every test run is a local debug run (8.3): a failed `assert` shows an excerpt of a text
    // side, so a verdict reads the same whichever command ran the tests. The mode is this
    // thread's, and the threads the run starts take it (`panic_text::Mode`); it ends with the
    // run, on every exit: the MCP server's `run_tests` runs here, and its next request (`query`)
    // is no test run, nor is a run on another thread while this one goes on (#4091).
    let _local_debug = yan_rt::panic_text::LocalDebugRun::start();
    let mut seed_bytes = SEED_BYTES;
    let mut targets = Vec::new();
    let mut explored = Vec::new();
    let mut benched = Vec::new();
    let mut not_prop = Vec::new();
    let locked = lock(root)?;
    let mut cache = cache_root.map(Cache::open);
    let mut diags = Vec::new();
    let mut tests = Vec::new();
    let mut found = BTreeMap::new();
    let mut updated = Vec::new();
    let fixtures = fixtures(root)?;
    let ceiling = crate::lock::manifest_at(root).and_then(|m| m.capabilities);
    // A tool-supplied budget marks an MCP run; direct CLI tests keep their package lookup.
    let confined = budget.is_some();
    let mut units = Vec::new();
    for (name, file) in discover_modules(root, confined)? {
        let shown = file
            .strip_prefix(root)
            .unwrap_or(&file)
            .display()
            .to_string();
        let src = if confined {
            yan_rt::beneath::read_source(root, &file)?
        } else {
            std::fs::read_to_string(&file).map_err(|e| format!("{shown}: {e}"))?
        };
        let (text, mut exs) = examples::augment(&shown, &src, false);
        let (text, fenced, elsewhere) = examples::fences(
            &shown,
            &src,
            text,
            &name,
            fixtures.as_ref(),
            ceiling.as_deref(),
        );
        exs.extend(fenced);
        units.push((name, file, shown, text, exs, elsewhere, false, src));
    }
    let yag = !root.join("package.yn").is_file();
    for page in crate::doc_site::guides(&root.join("docs"))? {
        let (text, exs, elsewhere) = examples::guide(
            &page.stem,
            &page.text,
            yag,
            fixtures.as_ref(),
            ceiling.as_deref(),
        );
        let ext = if yag { "yag" } else { "yn" };
        let file = root
            .join("examples/.docs")
            .join(format!("{}.{ext}", page.stem));
        let shown = format!("docs/{}.md", page.stem);
        units.push((
            "docs".into(),
            file,
            shown,
            text,
            exs,
            elsewhere,
            true,
            String::new(),
        ));
    }
    let mut collector = coverage.then(|| {
        crate::coverage::Collector::new(
            units
                .iter()
                .filter(|u| !u.6)
                .map(|u| (u.0.as_str(), u.2.as_str(), u.7.as_str(), u.1.as_path())),
        )
    });
    for (name, file, shown, text, exs, elsewhere, page, written) in units {
        if page && exs.is_empty() && elsewhere.is_empty() {
            continue;
        }
        let mut db = Database::new(false, false);
        if confined {
            db = db.confined(root);
        }
        for (id, why) in elsewhere
            .into_iter()
            .filter(|(id, _)| fuzz.is_none() && selected(id, filter))
        {
            tests.push(Record::failed(id, why));
        }
        // A guide page's diagnostics name the page, not the module it was run as.
        let named = |mut d: Diagnostic| {
            if page {
                d.file.clone_from(&shown);
            }
            d
        };
        // Each module runs as the root of its own closure, as `yan run` runs it (RFC 0187 D3).
        db.check_named(std::slice::from_ref(&file));
        let f = db.file(&file, &text);
        let path = file.display().to_string();
        for d in db.graph_diagnostics() {
            if !diags.contains(&d) {
                diags.push(d);
            }
        }
        // Items holding a typed hole (H701): a test that reaches one is incomplete (R309).
        let mut holes = Vec::new();
        let (m, trivia) = match yan_db::program_loaded(&db, f) {
            Ok(Loaded::Ready(m, trivia, _)) => {
                let raw = yan_ide::diagnostics(&db, f)?;
                for (id, why) in uncompiled_fences(&path, &name, &raw, &exs) {
                    if fuzz.is_none() && selected(&id, filter) {
                        tests.push(Record::failed(id, why));
                    }
                }
                let d = examples::remap(&path, raw, &exs);
                for h in d.iter().filter(|d| d.code == "H701") {
                    let at = format!("{shown}:{}", h.span.line);
                    holes.push((h.item.clone(), h.span.line, at));
                }
                let errors = d.iter().any(|d| d.severity == Severity::Error);
                for d in d.into_iter().filter(|d| d.severity == Severity::Error) {
                    let d = named(d);
                    if !diags.contains(&d) {
                        diags.push(d);
                    }
                }
                if errors {
                    continue;
                }
                (m.clone(), trivia)
            }
            Ok(Loaded::Stopped(d)) => {
                for (id, why) in uncompiled_fences(&path, &name, d, &exs) {
                    if fuzz.is_none() && selected(&id, filter) {
                        tests.push(Record::failed(id, why));
                    }
                }
                for d in examples::remap(&path, d.clone(), &exs) {
                    let d = named(d);
                    if d.severity == Severity::Error && !diags.contains(&d) {
                        diags.push(d);
                    }
                }
                continue;
            }
            Err(msg) => return Err(msg),
        };
        let hashes = yan_core::hash::hash_module(&m).map_err(|e| e.to_string())?;
        let module_files = yan_db::module_files(&db, f);
        let tests_root = root.join("tests");
        let support: Vec<bool> = hashes
            .iter()
            .map(|h| {
                yan_db::file_of_item(&module_files, &h.key)
                    .unwrap_or(&file)
                    .starts_with(&tests_root)
                    || yan_elab::test_support(trivia, h)
            })
            .collect();

        let edition = crate::tracebuild::edition_of(&db, f);
        let holes = hole_items(&m, &holes);
        // Tests run the module `yan run` and `yan debug` run: its instances made and its drops
        // elaborated, so a `MutexGuard` unlocks and a `Sender` closes where it goes out of scope.
        let run_m = yan_opt::interp_module(&name, &m).map_err(|e| match e {
            yan_opt::Error::Diag(d) => d.render_line(None),
            yan_opt::Error::Unsupported(w) => {
                format!("{shown}: not supported yet: {w} in drop elaboration")
            }
        })?;
        // A guide page's fences are not package code.
        let covered = collector.is_some() && !page;
        if covered {
            yan_interp::cov::collect_begin();
        }
        let (shared, source) = match fuzz {
            Some(_) => (
                Some((std::rc::Rc::new(run_m.clone()), std::rc::Rc::new(m.clone()))),
                Some(std::rc::Rc::<str>::from(&*text)),
            ),
            None => (None, None),
        };
        let mut native = match engine {
            Some(Engine::Native) => {
                let named = m.items.iter().enumerate().filter_map(|(i, it)| {
                    let ItemKind::Fn(fd) = &it.kind else {
                        return None;
                    };
                    let fname = fd.path.join(".");
                    let id = match exs.iter().find(|x| x.name == fname) {
                        Some(x) => x.id(&name),
                        None => {
                            format!("{name}.{}", fname.strip_prefix("test_").and(Some(&fname))?)
                        }
                    };
                    let whole = || !reach(&m, &hashes, i).iter().any(|j| holes.contains_key(j));
                    (selected(&id, filter) && whole()).then_some(fname)
                });
                let names: Vec<String> = named.collect();
                match names.is_empty() {
                    true => None,
                    false => Some(crate::nativetest::build(
                        &m,
                        &names,
                        &shown,
                        explore.is_some(),
                    )?),
                }
            }
            _ => None,
        };
        for (i, it) in m.items.iter().enumerate() {
            let ItemKind::Fn(fd) = &it.kind else {
                continue;
            };
            let fname = fd.path.join(".");
            let ex = exs.iter().find(|x| x.name == fname);
            let id = match ex {
                Some(x) => x.id(&name),
                None if yan_core::arbitrary::is_draw(&fname) => continue,
                None if fname.starts_with("test_") => format!("{name}.{fname}"),
                None if bench.is_some() && fuzz.is_none() && fname.starts_with("bench_") => {
                    format!("{name}.{fname}")
                }
                None => continue,
            };
            let hash = if is_bench(&id) {
                // R307 compares step counts for an unchanged benchmark item.
                digest_test_key(&test_key(&m, it, ex))
            } else {
                test_hash(&m, &hashes, &support, i, ex)
            };
            found.insert(id.clone(), (hash.clone(), shown.clone(), it.span));
            if !selected(&id, filter) {
                continue;
            }
            // A trace the test records names its package's edition and the test as its root.
            let build = crate::tracebuild::build(edition.clone(), &hashes, &[&fname]);
            yan_rt::tracewire::set_build(build.clone());
            let reached = reach(&m, &hashes, i);
            let hole = reached.iter().find_map(|&j| holes.get(&j));
            if let (Some((item, at)), None) = (hole, &shared) {
                tests.push(Record {
                    id,
                    hash,
                    approved: false,
                    verdict: Verdict::Incomplete(format!(
                        "reaches the typed hole in `{item}` at {at}"
                    )),
                    output: String::new(),
                    cached: false,
                    reach: reached.iter().map(|&j| hashes[j].review_key()).collect(),
                    sim: None,
                    counterexample: None,
                    instructions: None,
                    snapshots: Vec::new(),
                    trace: None,
                    repro: None,
                    backend: None,
                });
                continue;
            }
            // One that native code does not run is refused below, as in a plain run.
            let explored_by = match engine {
                Some(Engine::Native) => native.as_ref().filter(|n| n.has(&fname)).map(Some),
                _ => Some(None),
            };
            if let (Some(opts), Some(pinned), Some(native)) =
                (explore, crate::explore::pinned(it), explored_by)
            {
                let prop = (fd.params.iter()).any(|p| matches!(p, y::Param::Value { .. }));
                if let Some(why) = crate::explore::refused(prop) {
                    return Err(format!("{id}: {why}"));
                }
                let t = crate::explore::Target {
                    m: &run_m,
                    written: &m,
                    fname: &fname,
                    id: &id,
                    hash: &hash,
                    shown: &shown,
                    text: &text,
                    native,
                };
                let o = crate::explore::run(root, &t, pinned, opts)?;
                explored.push(o.explored);
                tests.push(Record {
                    reach: reached.iter().map(|&j| hashes[j].review_key()).collect(),
                    id,
                    hash,
                    approved: false,
                    verdict: o.verdict,
                    output: o.output,
                    cached: false,
                    sim: None,
                    counterexample: o.schedule,
                    instructions: Some(o.steps),
                    snapshots: Vec::new(),
                    trace: None,
                    repro: o.repro,
                    backend: native.map(|_| NATIVE),
                });
                continue;
            }
            // Under `--fuzz` a property test is fuzzed on the checked interpreter, below.
            if let (Some(engine), None) = (engine, fuzz) {
                // A property test draws its cases as in a plain run, from the same seed and saved
                // examples, which another engine's run reads and leaves as they are (R301).
                let replay = match fd
                    .params
                    .iter()
                    .any(|p| matches!(p, y::Param::Value { .. }))
                {
                    true => Some(read_examples(
                        root,
                        &examples_file(root, &hash),
                        &mut seed_bytes,
                    )?),
                    false => None,
                };
                let cases = replay.as_deref().map(|replay| crate::ubtest::Cases {
                    seed: prop_seed(&hash),
                    budget: case_budget(it, cases),
                    replay,
                });
                let (ran, repro) = match engine {
                    Engine::Ub(pinned) => {
                        let seed = pinned.unwrap_or_else(|| ub_seed(&hash));
                        // The budget that the interpreter gives a test that is not an I/O test
                        // (R309).
                        let limits = Limits::default();
                        let limits = budget.as_ref().map_or(limits, |b| b.limits(limits));
                        (
                            crate::ubtest::run(&m, &fname, &shown, seed, cases, limits),
                            match pinned {
                                Some(n) => format!("yan test --ub --only {id} --seed {n}"),
                                None => format!("yan test --ub --only {id}"),
                            },
                        )
                    }
                    Engine::Native => {
                        let limit = match binds(&m, &reached) {
                            Binds::Real => IO_TIMEOUT,
                            _ => crate::nativetest::LIMIT,
                        };
                        let ran = match ex.is_none() && stored_trace(it).is_some() {
                            true => Err(crate::ubtest::Refused::Unsupported(
                                "a test that replays a trace in native code".into(),
                            )),
                            false => native
                                .as_mut()
                                .expect("built for these tests")
                                .run(&m, &fname, cases, limit),
                        };
                        (ran, format!("yan --backend {NATIVE} test --only {id}"))
                    }
                };
                let (record, ds) = engine_record(
                    ran,
                    (&fname, &id),
                    (&shown, &text),
                    ex,
                    &exs,
                    it.span,
                    repro,
                )?;
                diags.extend(ds.into_iter().map(&named));
                tests.extend(record.map(|r| Record {
                    reach: reached.iter().map(|&j| hashes[j].review_key()).collect(),
                    hash,
                    backend: matches!(engine, Engine::Native).then_some(NATIVE),
                    ..r
                }));
                continue;
            }
            if let (Some(opts), true) = (bench, ex.is_none() && fname.starts_with("bench_")) {
                let target = crate::bench::Target {
                    m: &run_m,
                    written: &m,
                    fname: &fname,
                    id,
                    hash,
                    shown: &shown,
                    text: &text,
                    params: fd
                        .params
                        .iter()
                        .any(|p| matches!(p, y::Param::Value { .. })),
                    reach: reached.iter().map(|&j| hashes[j].review_key()).collect(),
                };
                let (record, b) = crate::bench::run(root, target, opts)?;
                tests.push(record);
                benched.extend(b);
                continue;
            }
            // A replay test runs only in a plain run: it is never cached, and fuzzing reads
            // property tests alone.
            let plain = !replay && fuzz.is_none();
            if let Some(trace) = (plain && ex.is_none()).then(|| stored_trace(it)).flatten() {
                tests.push(Record {
                    reach: reached.iter().map(|&j| hashes[j].review_key()).collect(),
                    ..replay_test(
                        Replaying {
                            root,
                            confined,
                            budget: budget.as_deref_mut(),
                        },
                        &file,
                        &fname,
                        trace,
                        id,
                        hash,
                    )
                });
                continue;
            }
            let bound = binds(&m, &reached);
            let io = matches!(bound, Binds::Real);
            let simulated = matches!(bound, Binds::Sim(_));
            let prop = fd
                .params
                .iter()
                .any(|p| matches!(p, y::Param::Value { .. }))
                .then(|| case_budget(it, cases));
            if let (Some((m, written)), Some(text)) = (&shared, &source) {
                if prop.is_none() {
                    not_prop.push(id);
                    continue;
                }
                // `--fuzz NAME --ub`: lowered once for the machine, which runs every case under
                // the test's seed (R1486); a test it cannot run is an E017 (R1381).
                let ub = match engine {
                    None | Some(Engine::Native) => None,
                    Some(Engine::Ub(pinned)) => {
                        match crate::ubtest::prepare(written, &fname, &shown, true) {
                            Ok(prepared) => Some(crate::fuzz::Ub {
                                prepared,
                                seed: pinned.unwrap_or_else(|| ub_seed(&hash)),
                                pinned,
                                at: it.span,
                            }),
                            Err(crate::ubtest::Refused::Unsupported(what)) => {
                                let d =
                                    yan_db::unsupported_record(&shown, text, &what, Some(it.span))
                                        .with_item(&id);
                                diags.push(named(d));
                                continue;
                            }
                            Err(crate::ubtest::Refused::Diag(d)) => {
                                diags.push(named(*d));
                                continue;
                            }
                            Err(crate::ubtest::Refused::Fault(why)) => {
                                return Err(format!("{id}: {why}"));
                            }
                        }
                    }
                };
                targets.push(crate::fuzz::Target {
                    id,
                    hash,
                    build,
                    fname,
                    m: m.clone(),
                    written: written.clone(),
                    shown: shown.clone(),
                    text: text.clone(),
                    reach: reached.iter().map(|&j| hashes[j].review_key()).collect(),
                    ub,
                });
                continue;
            }
            let mut counterexample = None;
            let seeds: Vec<Option<i128>> = match sim {
                Some(Sim { seed: Some(s), .. }) if simulated => vec![Some(s)],
                Some(Sim { sweep, .. }) if simulated => {
                    (0..sweep).map(|n| Some(derive_seed(&hash, n))).collect()
                }
                _ => vec![None],
            };
            let (mut verdict, mut output, mut cached, mut failed_run) =
                (Verdict::Pass, String::new(), true, None);
            let mut instructions = Some(0u64);
            // The snapshots of the first seed's run, and what they are against their files.
            let (mut first, mut outcomes): (Option<(Option<i128>, Vec<yan_interp::Snap>)>, _) =
                (None, Vec::new());
            for seed in seeds {
                let key = cache
                    .as_ref()
                    .and_then(|_| cache_key(&m, &hashes, &reached, &hash, seed, prop));
                let hit = key
                    .as_ref()
                    .and_then(|k| cache.as_ref().and_then(|c| c.get(k)))
                    // A failing simulated run reruns so its fault plan can be printed, and a
                    // failing property test so its counterexample can.
                    .filter(|(v, _, _, _)| *v == Verdict::Pass || !(simulated || prop.is_some()));
                let (v, out, snaps) = match hit {
                    Some((v, out, steps, snaps)) => {
                        instructions = instructions.zip(steps).map(|(a, b)| a + b);
                        (v, out, snaps)
                    }
                    None if replay => {
                        cached = false;
                        break;
                    }
                    None => {
                        cached = false;
                        let mut out = Vec::new();
                        // An I/O test gets a wall-clock timeout instead of the step budget (R309).
                        let base = if io {
                            Limits {
                                steps: u64::MAX,
                                deadline: Some(Instant::now() + IO_TIMEOUT),
                                ..Limits::default()
                            }
                        } else {
                            Limits::default()
                        };
                        let limits = budget.as_ref().map_or(base, |b| b.limits(base));
                        let (start, mut steps) = (Instant::now(), 0);
                        let (r, fired, snaps) = match prop {
                            Some(n) => {
                                let file = examples_file(root, &hash);
                                let p = yan_interp::test_prop(
                                    &run_m,
                                    &m,
                                    &fname,
                                    limits,
                                    &mut out,
                                    &mut steps,
                                    seed,
                                    prop_seed(&hash),
                                    n,
                                    &read_examples(root, &file, &mut seed_bytes)?,
                                );
                                let (result, fired, witness) = finish_property(root, &file, p)?;
                                counterexample = witness;
                                (result, fired, Vec::new())
                            }
                            None => {
                                let t = yan_interp::test_sim(
                                    &run_m, &m, &fname, limits, &mut out, &mut steps, seed,
                                );
                                (t.result, t.fired, t.snaps)
                            }
                        };
                        if let Some(b) = budget.as_mut() {
                            b.spend(steps, start.elapsed());
                        }
                        instructions = instructions.map(|n| n + steps);
                        let gave_up = prop.filter(|_| counterexample.is_none());
                        let timed_out =
                            io && budget.is_none() && matches!(r, Err(Stop::Limit("time")));
                        let v = match verdict_of(r, gave_up, ex, &shown, &text, &id)? {
                            Verdict::Budget if timed_out => Verdict::Fail(format!(
                                "timed out after {} s, the limit of an I/O test (R309)",
                                IO_TIMEOUT.as_secs()
                            )),
                            v => v,
                        };
                        let out = String::from_utf8_lossy(&out).into_owned();
                        if v != Verdict::Pass && simulated {
                            failed_run = Some((seed, plan_hash(&fired)));
                        }
                        // A budget verdict depends on the session, not only the code (R676).
                        let metered = budget.is_some() && matches!(v, Verdict::Budget);
                        if let (Some(c), Some(k), false) = (cache.as_mut(), key, metered) {
                            c.put(k, &v, &out, steps, &snaps);
                        }
                        (v, out, snaps)
                    }
                };
                // Every seed of a sweep is held to the same files, so each must take the same
                // snapshots.
                let v = match &first {
                    Some((s, taken)) if v == Verdict::Pass && *taken != snaps => {
                        let shown = |s: Option<i128>| s.map_or("none".into(), |s| s.to_string());
                        Verdict::Fail(format!(
                            "seeds {} and {} take different snapshots; a snapshot must not \
                             depend on the seed (R302)",
                            shown(*s),
                            shown(seed),
                        ))
                    }
                    _ => v,
                };
                if first.is_none() {
                    first = Some((seed, snaps.clone()));
                }
                let (v, o) = judge(root, &name, &fname, &id, ex.is_some(), v, &snaps, snapshots)?;
                outcomes = o;
                if v != Verdict::Pass {
                    (verdict, output) = (v, out);
                    break;
                }
                output = out;
            }
            if snapshots == Snapshots::Update
                && verdict == Verdict::Pass
                && outcomes.iter().any(snapshot::Outcome::differs)
            {
                updated.extend(snapshot::apply(root, &mut outcomes)?);
            }
            if replay && !cached {
                continue;
            }
            let sim_fail = failed_run.and_then(|(s, p)| s.map(|s| (s, p)));
            let counterexample = counterexample.filter(|_| verdict != Verdict::Pass);
            tests.push(Record {
                counterexample,
                approved: false,
                hash,
                id,
                verdict,
                output,
                cached,
                reach: reached.iter().map(|&j| hashes[j].review_key()).collect(),
                sim: sim_fail,
                instructions,
                snapshots: outcomes,
                trace: None,
                repro: None,
                backend: None,
            });
        }
        if let (true, Some(c)) = (covered, collector.as_mut()) {
            let mut got = yan_interp::cov::collect_end();
            got.merge(yan_interp::cov::baseline(&run_m).map_err(|e| e.to_string())?);
            let files = yan_db::module_files(&db, f);
            let unit = crate::coverage::Unit {
                module: &name,
                src: &written,
                exs: &exs,
                front: yan_db::front(&db, f).as_ref().ok(),
                files: &files,
            };
            c.add(&unit, got);
        }
    }
    let coverage = match &collector {
        Some(c) => Some(c.write(root)?),
        None => None,
    };
    let mut fuzzed = Vec::new();
    if let Some(opts) = fuzz {
        let name = opts.name.as_deref().unwrap_or("all");
        if targets.is_empty() && diags.is_empty() {
            return Err(match not_prop.iter().find(|id| *id == name) {
                Some(id) => {
                    format!("`{id}` is not a property test; `--fuzz` takes property tests (R303)")
                }
                None => format!("no property test matches `{name}`"),
            });
        }
        let limits = Limits::default();
        let (records, stats, refused) = crate::fuzz::run(root, targets, opts, limits, fuzz_seed)?;
        diags.extend(refused);
        tests.extend(records);
        fuzzed = stats;
    }
    // Snapshot files and stored traces are approved by their path and hash, as tests are (R300,
    // R302, R1485); the gate reads only the ones `tests.lock` lists.
    if gate {
        for l in &locked {
            if found.contains_key(&l.path) {
                continue;
            }
            if let Some(Some(hash)) = snapshot::artifact_hash(root, &l.path)? {
                let at = Span {
                    line: 1,
                    col: 1,
                    end_line: 1,
                    end_col: 1,
                };
                found.insert(l.path.clone(), (hash, l.path.clone(), at));
            }
        }
    }
    for l in &locked {
        match found.get(&l.path) {
            None if gate => diags.push(
                Diagnostic::error(
                    "E015",
                    "tests.lock",
                    line_span(l.line),
                    &l.path,
                    yan_diag::message("E015", &[("path", &l.path)]),
                )
                .with_item(&l.path),
            ),
            Some((hash, file, span)) if gate && *hash != l.hash => diags.push(
                Diagnostic::error(
                    "E014",
                    file,
                    Span {
                        line: span.line,
                        col: span.col,
                        end_line: span.line,
                        end_col: span.col,
                    },
                    &l.path,
                    yan_diag::message("E014", &[("path", &l.path)]),
                )
                .with_item(&l.path)
                .with_note(yan_diag::message(
                    "E014.note_locked_now",
                    &[("hash", &l.hash.to_string()), ("hash2", &hash.to_string())],
                )),
            ),
            _ => {}
        }
        if let Some(t) = tests
            .iter_mut()
            .find(|t| t.id == l.path && t.hash == l.hash)
        {
            t.approved = true;
        }
    }
    // An approved test reads only approved artifacts: a snapshot file or stored trace that
    // `tests.lock` does not list would change its verdict without breaking its approval (R300).
    if gate {
        for t in tests.iter().filter(|t| t.approved) {
            let reads = t
                .snapshots
                .iter()
                .filter(|o| matches!(o.state, snapshot::State::Same | snapshot::State::Changed(_)))
                .map(|o| o.path.as_str())
                .chain(t.trace.as_deref());
            for path in reads.filter(|p| !locked.iter().any(|l| l.path == *p)) {
                let Some((_, file, span)) = found.get(&t.id) else {
                    continue;
                };
                diags.push(
                    Diagnostic::error(
                        "E028",
                        file,
                        Span {
                            line: span.line,
                            col: span.col,
                            end_line: span.line,
                            end_col: span.col,
                        },
                        &t.id,
                        yan_diag::message("E028", &[("test", &t.id), ("path", path)]),
                    )
                    .with_item(&t.id),
                );
            }
        }
    }
    if let Some(c) = &cache {
        c.save()?;
    }
    Ok(Report {
        diags: finish(diags, DEFAULT_MAX_ERRORS),
        tests,
        fuzz: fuzzed,
        coverage,
        bench: benched,
        updated,
        explore: explored,
    })
}

/// The verdict of test `test` of `module` (`id`), whose own verdict is `v`, given the snapshots
/// `snaps` it took (R302), and its snapshot files against them. `ex` is an `ex` line or doc
/// fence, which takes no snapshot. Under [`Snapshots::Update`] nothing is applied here, since a
/// later seed may still fail.
#[allow(clippy::too_many_arguments)]
fn judge(
    root: &Path,
    module: &str,
    test: &str,
    id: &str,
    ex: bool,
    v: Verdict,
    snaps: &[yan_interp::Snap],
    mode: Snapshots,
) -> Result<(Verdict, Vec<snapshot::Outcome>), String> {
    if ex {
        return Ok(match v {
            Verdict::Pass if !snaps.is_empty() => (
                Verdict::Fail(
                    "an `ex` line or doc fence takes no snapshot: `snap` is for `test_` \
                     functions (R302)"
                        .into(),
                ),
                Vec::new(),
            ),
            v => (v, Vec::new()),
        });
    }
    let mut outcomes = snapshot::check(root, module, test, snaps)?;
    if v != Verdict::Pass {
        // A test that stopped early took none of the snapshots after the stop.
        outcomes.retain(|o| o.state != snapshot::State::NotTaken);
    }
    if mode != Snapshots::Compare && !(mode == Snapshots::Update && v == Verdict::Pass) {
        snapshot::propose(root, module, test, &outcomes)?;
    }
    Ok(match (v, mode) {
        (Verdict::Pass, Snapshots::Update) => (Verdict::Pass, outcomes),
        (Verdict::Pass, _) => match snapshot::failure(&outcomes, id) {
            Some(why) => (Verdict::Fail(why), outcomes),
            None => (Verdict::Pass, outcomes),
        },
        (v, _) => (v, outcomes),
    })
}

/// The verdict of test `id`, from file `shown` with source `text`, that ran to `r`. `gave_up` is
/// the case budget of a property test whose `Ok(false)` means it gave up on discards; `ex` is
/// the `ex` line or fence the test is, if any.
pub(crate) fn verdict_of(
    r: Result<bool, Stop>,
    gave_up: Option<u32>,
    ex: Option<&examples::Example>,
    shown: &str,
    text: &str,
    id: &str,
) -> Result<Verdict, String> {
    // An `ex ... panics` line passes when its run ended in the panic it names (RFC 0128 D1).
    if let Some((x, want)) = ex.and_then(|x| Some((x, x.panics.as_ref()?))) {
        return Ok(match r {
            Err(Stop::Panic(p)) if want.met_by(&p.kind, &p.message) => Verdict::Pass,
            Err(Stop::Panic(p)) => Verdict::Fail(format!(
                "expected {want}, got panic({}): {}",
                p.kind, p.message
            )),
            Ok(_) => Verdict::Fail(format!("expected {want}, but `{}` did not panic", x.text)),
            Err(Stop::Limit(_)) => Verdict::Budget,
            Err(Stop::Unsupported(what)) => return Err(format!("{id}: not supported yet: {what}")),
        });
    }
    Ok(match r {
        Ok(true) => Verdict::Pass,
        Ok(false) => match gave_up {
            Some(n) => Verdict::Fail(format!(
                "gave up: more than {} cases discarded",
                n.saturating_mul(10)
            )),
            None => Verdict::Fail("returned a failure".into()),
        },
        Err(Stop::Panic(p)) if p.kind == "assert" && ex.is_some_and(|x| !x.is_fence()) => {
            Verdict::Fail(format!("`{}` does not hold", ex.expect("an ex line").text))
        }
        Err(Stop::Panic(p)) if p.kind == "assert" => {
            let at = |n: usize| {
                ex.and_then(|x| x.source_line(n as u32))
                    .map_or(n, |l| l as usize)
            };
            Verdict::Fail(assert_failed(shown, text, &p.message, at))
        }
        Err(Stop::Panic(p)) => Verdict::Fail(format!("panic({}): {}", p.kind, p.message)),
        Err(Stop::Limit(_)) => Verdict::Budget,
        Err(Stop::Unsupported(what)) => return Err(format!("{id}: not supported yet: {what}")),
    })
}

/// The items of `m` that hold a typed hole, by index, each with the function holding it and
/// where: a hole `(name, line, at)` is in the last function named `name`, top level or in an
/// `impl`, that starts at or before `line`.
fn hole_items(m: &y::Module, holes: &[(String, u32, String)]) -> BTreeMap<usize, (String, String)> {
    let mut out = BTreeMap::new();
    for (name, line, at) in holes {
        let fns = m.items.iter().enumerate().flat_map(|(j, it)| {
            let fns: Vec<&y::FnDef> = match &it.kind {
                ItemKind::Fn(d) => vec![d],
                ItemKind::Impl(i) => i.fns.iter().collect(),
                _ => Vec::new(),
            };
            fns.into_iter().map(move |d| (j, d))
        });
        let holder = fns
            .filter(|(_, d)| d.path.join(".") == *name && d.name_span.line <= *line)
            .max_by_key(|(_, d)| d.name_span.line);
        if let Some((j, _)) = holder {
            out.entry(j).or_insert_with(|| (name.clone(), at.clone()));
        }
    }
    out
}

fn line_span(line: u32) -> Span {
    Span {
        line,
        col: 1,
        end_line: line,
        end_col: 1,
    }
}

#[cfg(test)]
mod tests {
    use super::{Report, Verdict, run_sim, run_update, snapshot};

    fn package(name: &str, src: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("yan-prop-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), src).unwrap();
        dir
    }

    #[cfg(unix)]
    #[test]
    fn test_discovery_skips_nested_and_top_level_aliases() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("src/real")).unwrap();
        std::fs::write(root.join("src/real/m.yag"), "").unwrap();
        std::os::unix::fs::symlink("real", root.join("src/alias")).unwrap();
        std::os::unix::fs::symlink("src", root.join("tests")).unwrap();
        assert_eq!(
            super::modules(root)
                .unwrap()
                .into_keys()
                .collect::<Vec<_>>(),
            ["real.m"]
        );
    }

    #[cfg(unix)]
    #[test]
    fn saved_seeds_reject_links_and_charge_actual_bytes() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let seed = root.join("seed");
        std::fs::write(&seed, "1 2\n").unwrap();
        std::os::unix::fs::symlink("seed", root.join("alias")).unwrap();
        let mut left = 6;
        assert!(super::read_examples(root, &root.join("alias"), &mut left).is_err());
        assert_eq!(
            super::read_examples(root, &seed, &mut left).unwrap(),
            [vec![1, 2]]
        );
        assert_eq!(left, 2);
        assert!(super::read_examples(root, &seed, &mut left).is_err());
    }

    #[cfg(unix)]
    #[test]
    fn fixtures_refuse_symlinks_at_each_level() {
        use std::fs;
        use std::os::unix::fs::symlink;

        let root = package("fixture-links", "");
        assert_eq!(super::fixtures(&root), Ok(None));
        fs::create_dir_all(root.join("docs/fixtures/sub")).unwrap();
        fs::write(root.join("docs/fixtures/sub/data.txt"), "fixture").unwrap();
        let files = super::fixtures(&root).unwrap().unwrap();
        assert_eq!(files["sub/data.txt"], "fixture");

        for (path, target) in [
            ("docs/fixtures/sub/alias.txt", "data.txt"),
            ("docs/fixtures/alias", "sub"),
            ("docs/fixtures", "real-fixtures"),
            ("docs", "real-docs"),
        ] {
            let link = root.join(path);
            let saved = link.with_file_name(target);
            let is_root_component = link.exists();
            if is_root_component {
                fs::rename(&link, &saved).unwrap();
            }
            symlink(target, &link).unwrap();
            let error = super::fixtures(&root).unwrap_err();
            assert!(
                error.starts_with(&format!("{}:", link.display())),
                "{error}"
            );
            fs::remove_file(&link).unwrap();
            if is_root_component {
                fs::rename(&saved, &link).unwrap();
            }
        }
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn tests_run_with_drops_elaborated_as_yan_run_does() {
        // The guard of the first `add` unlocks at its end, so the second can lock (6.3).
        let dir = package(
            "drops",
            "def add(m: Mutex[int]) -> None:\n    \
             g = m.lock()\n    \
             g.set(g.get() + 1)\n\n\
             def test_twice():\n    \
             m = Mutex[int](0)\n    \
             add(m)\n    \
             add(m)\n    \
             g = m.lock()\n    \
             assert g.get() == 2\n",
        );
        let r = run_sim(&dir, None, false, None, None, None, None).unwrap();
        assert!(r.tests[0].verdict == Verdict::Pass);
    }

    #[test]
    fn a_property_failure_shrinks_to_the_least_counterexample() {
        let dir = package(
            "shrink",
            "def test_bound(a: int, xs: list[int]):\n    assert a < 1000 or len(xs) < 2\n",
        );
        let r = run_sim(&dir, None, false, None, None, None, None).unwrap();
        let t = &r.tests[0];
        assert!(matches!(&t.verdict, Verdict::Fail(_)), "{:?}", t.id);
        assert_eq!(t.counterexample.as_deref(), Some("a = 1000, xs = [0, 0]"));
        let saved = std::fs::read_dir(dir.join(".yan/examples"))
            .unwrap()
            .count();
        assert_eq!(saved, 1);
    }

    #[test]
    fn a_passing_property_runs_its_budget_and_drops_its_example() {
        let dir = package(
            "pass",
            "@cases(7)\ndef test_rev(xs: list[int]):\n    assert len(xs) >= 0\n",
        );
        let ex = dir.join(".yan/examples");
        std::fs::create_dir_all(&ex).unwrap();
        let r = run_sim(&dir, None, false, None, None, None, Some(3)).unwrap();
        assert!(r.tests[0].verdict == Verdict::Pass);
        assert_eq!(r.tests[0].counterexample, None);
        let hex = r.tests[0].hash.trim_start_matches("blake3:").to_owned();
        std::fs::write(ex.join(&hex), "1 2 3\n").unwrap();
        run_sim(&dir, None, false, None, None, None, None).unwrap();
        assert!(!ex.join(hex).exists());
    }

    #[test]
    fn assume_discards_cases_and_note_shows_with_the_failure() {
        let dir = package(
            "assume",
            "def test_even(n: int, xs: list[int]):\n    assume(n % 2 == 0)\n    note(f\"n is {n}\")\n    note(xs)\n    assert n < 10\n\n\
             def test_never(n: int):\n    assume(False)\n\n\
             def test_pos(n: int):\n    assume(n > 0)\n    assert n > 0\n",
        );
        let r = run_sim(&dir, None, false, None, None, None, None).unwrap();
        let by = |id: &str| r.tests.iter().find(|t| t.id == id).unwrap();
        let even = by("m.test_even");
        assert_eq!(even.counterexample.as_deref(), Some("n = 10, xs = []"));
        assert_eq!(even.output, "n is 10\n[]\n");
        let never = by("m.test_never");
        assert!(never.verdict == Verdict::Fail("gave up: more than 1000 cases discarded".into()));
        // The simplest case, n = 0, is discarded; the test still passes.
        assert!(by("m.test_pos").verdict == Verdict::Pass);
    }

    #[test]
    fn target_climbs_to_a_failure_and_a_pass_keeps_its_best_case() {
        let dir = package(
            "target",
            "def test_climb(n: int):\n    if n >= 0 and n < 100000:\n        target(float(n))\n    \
             assert n < 99990 or n >= 100000\n\n\
             def test_flat(n: int):\n    target(1.0)\n\n\
             def test_inf(n: int):\n    target(float(\"inf\"))\n",
        );
        let r = run_sim(&dir, None, false, None, None, None, None).unwrap();
        let by = |id: &str| r.tests.iter().find(|t| t.id == id).unwrap();
        // Random draws almost never land in 99990..100000; climbing on the score does.
        assert_eq!(
            by("m.test_climb").counterexample.as_deref(),
            Some("n = 99990")
        );
        let flat = by("m.test_flat");
        assert!(flat.verdict == Verdict::Pass);
        let hex = flat.hash.trim_start_matches("blake3:");
        assert!(dir.join(".yan/examples").join(hex).exists());
        assert!(
            by("m.test_inf").verdict
                == Verdict::Fail("panic(contract): target score inf is not finite".into())
        );
    }

    #[test]
    fn std_collections_and_results_generate_and_shrink() {
        let dir = package(
            "colls",
            "def test_d(d: deque[int]):\n    assert len(d) < 3\n\n\
             def test_sd(s: sorted_dict[int, str]):\n    assert len(s) < 2\n\n\
             def test_r(r: Result[int, str]):\n    match r:\n        case Ok(v):\n            \
             assert v < 50\n        case Err(e):\n            pass\n",
        );
        let r = run_sim(&dir, None, false, None, None, None, None).unwrap();
        let cx = |id: &str| {
            let t = r.tests.iter().find(|t| t.id == id).unwrap();
            t.counterexample.clone().unwrap_or_default()
        };
        assert_eq!(cx("m.test_d"), "d = deque([0, 0, 0])");
        assert_eq!(cx("m.test_sd"), "s = sorted_dict({0: '', 1: ''})");
        assert_eq!(cx("m.test_r"), "r = Ok(value=50)");
    }

    #[test]
    fn test_hash_binds_transitive_helpers_but_only_the_interface_of_normal_code() {
        let source = "def ordinary() -> int:\n    return 1\n\n\
                      @test_support\ndef leaf() -> int:\n    return ordinary() + 2\n\n\
                      @test_support\ndef helper() -> int:\n    return leaf()\n\n\
                      def test_a():\n    assert helper() > 0\n";
        let dir = package("approval-helpers", source);
        let hash = |src: &str| {
            std::fs::write(dir.join("m.yag"), src).unwrap();
            let report = super::run(&dir, None, false, None, None).unwrap();
            assert!(report.diags.is_empty(), "{:?}", report.diags);
            report.tests[0].hash.clone()
        };
        let original = hash(source);
        assert_ne!(original, hash(&source.replace("+ 2", "+ 3")));
        assert_eq!(original, hash(&source.replace("return 1", "return 2")));
    }

    #[test]
    fn the_cases_attribute_is_part_of_the_test_hash() {
        let it = |src: &str| {
            let dir = package("cases", src);
            let r = run_sim(&dir, None, false, None, None, None, Some(5)).unwrap();
            r.tests[0].hash.clone()
        };
        // `@cases` is part of the test, so it changes the test hash (R300).
        assert_ne!(
            it("def test_a(n: int):\n    assert n == n\n"),
            it("@cases(9)\ndef test_a(n: int):\n    assert n == n\n")
        );
    }

    fn snap_states(r: &Report, id: &str) -> Vec<(String, snapshot::State)> {
        let t = r.tests.iter().find(|t| t.id == id).unwrap();
        t.snapshots
            .iter()
            .map(|o| (o.path.clone(), o.state.clone()))
            .collect()
    }

    #[test]
    fn snapshots_fail_until_updated_then_report_changed_field_paths() {
        let src = "class P:\n    x: int\n    tags: list[str]\n\n\
                   def test_p():\n    snap(P(x=1, tags=[\"a\"]))\n    snap_text(\"one\\n\")\n";
        let dir = package("snap", src);
        // New snapshots fail the test and are proposed as `.new` files (R302).
        let r = run_sim(&dir, None, false, Some(&dir), None, None, None).unwrap();
        assert!(r.failed(false));
        let new = dir.join("snapshots/m/test_p.1.yir.new");
        assert_eq!(
            std::fs::read_to_string(&new).unwrap(),
            "P { x: 1, tags: [\"a\"] }\n"
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("snapshots/m/test_p.2.txt.new")).unwrap(),
            "one\n"
        );
        // `--update` applies them as one patch and the test passes, from the cache too.
        let r = run_update(&dir, None, Some(&dir), None, None).unwrap();
        assert!(!r.failed(false));
        assert_eq!(
            r.updated,
            ["snapshots/m/test_p.1.yir", "snapshots/m/test_p.2.txt"]
        );
        assert!(!new.exists());
        let r = run_sim(&dir, None, false, Some(&dir), None, None, None).unwrap();
        assert!(!r.failed(false) && r.tests[0].cached);
        // A change is reported by the field paths it touches.
        std::fs::write(
            dir.join("m.yag"),
            src.replace("x=1, tags=[\"a\"]", "x=2, tags=[\"a\", \"b\"]"),
        )
        .unwrap();
        let r = run_sim(&dir, None, false, Some(&dir), None, None, None).unwrap();
        assert_eq!(
            snap_states(&r, "m.test_p"),
            [
                (
                    "snapshots/m/test_p.1.yir".into(),
                    snapshot::State::Changed(vec![".x".into(), ".tags[1] (added)".into()])
                ),
                ("snapshots/m/test_p.2.txt".into(), snapshot::State::Same),
            ]
        );
        // Undoing the patch restores what was there before it: no files.
        crate::patch::undo(&dir, 2).unwrap();
        assert!(!dir.join("snapshots/m/test_p.1.yir").exists());
    }

    #[test]
    fn a_stored_snapshot_the_test_no_longer_takes_fails_it_and_update_removes_it() {
        let dir = package("snapgone", "def test_a():\n    snap(1)\n    snap(2)\n");
        run_update(&dir, None, None, None, None).unwrap();
        std::fs::write(dir.join("m.yag"), "def test_a():\n    snap(1)\n").unwrap();
        let r = run_sim(&dir, None, false, None, None, None, None).unwrap();
        assert_eq!(
            snap_states(&r, "m.test_a")[1],
            ("snapshots/m/test_a.2.yir".into(), snapshot::State::NotTaken)
        );
        assert!(r.failed(false));
        let r = run_update(&dir, None, None, None, None).unwrap();
        assert!(!r.failed(false));
        assert!(!dir.join("snapshots/m/test_a.2.yir").exists());
        assert!(dir.join("snapshots/m/test_a.1.yir").exists());
    }

    #[test]
    fn update_leaves_the_snapshots_of_a_failing_test_proposed() {
        let dir = package(
            "snapfail",
            "def test_a():\n    snap([1, 2])\n    assert False\n",
        );
        let r = run_update(&dir, None, None, None, None).unwrap();
        assert!(r.failed(false) && r.updated.is_empty());
        assert!(dir.join("snapshots/m/test_a.1.yir.new").exists());
        assert!(!dir.join("snapshots/m/test_a.1.yir").exists());
    }

    #[test]
    fn a_locked_snapshot_file_is_held_to_its_hash_under_the_gate() {
        let dir = package("snaplock", "def test_a():\n    snap(1)\n");
        run_update(&dir, None, None, None, None).unwrap();
        let file = "snapshots/m/test_a.1.yir";
        let hash = snapshot::hash(&std::fs::read(dir.join(file)).unwrap());
        std::fs::write(
            dir.join("tests.lock"),
            format!("format = 1\n\n[[test]]\npath = \"{file}\"\nhash = \"{hash}\"\n"),
        )
        .unwrap();
        let r = run_sim(&dir, None, true, None, None, None, None).unwrap();
        assert!(r.diags.is_empty() && !r.failed(true));
        // An update rewrites the file, which is then proposed: the gate fails until it is
        // approved again (R300).
        std::fs::write(dir.join("m.yag"), "def test_a():\n    snap(2)\n").unwrap();
        run_update(&dir, None, None, None, None).unwrap();
        let r = run_sim(&dir, None, true, None, None, None, None).unwrap();
        assert_eq!(
            r.diags.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
            ["E014"]
        );
        std::fs::remove_file(dir.join(file)).unwrap();
        let r = run_sim(&dir, None, true, None, None, None, None).unwrap();
        assert_eq!(
            r.diags.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
            ["E015"]
        );
    }

    #[test]
    fn a_locked_stored_trace_is_held_to_its_hash_under_the_gate() {
        let dir = package("tracelock", "def test_a():\n    pass\n");
        let file = "tests/traces/t.trace";
        std::fs::create_dir_all(dir.join("tests/traces")).unwrap();
        std::fs::write(dir.join(file), b"one").unwrap();
        let hash = snapshot::trace_hash(b"one");
        std::fs::write(
            dir.join("tests.lock"),
            format!("format = 1\n\n[[test]]\npath = \"{file}\"\nhash = \"{hash}\"\n"),
        )
        .unwrap();
        let r = run_sim(&dir, None, true, None, None, None, None).unwrap();
        assert!(r.diags.is_empty() && !r.failed(true), "{:?}", r.diags);
        // Another recording at the same path is not the approved one (R300).
        std::fs::write(dir.join(file), b"two").unwrap();
        let r = run_sim(&dir, None, true, None, None, None, None).unwrap();
        assert_eq!(
            r.diags.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
            ["E014"]
        );
        std::fs::remove_file(dir.join(file)).unwrap();
        let r = run_sim(&dir, None, true, None, None, None, None).unwrap();
        assert_eq!(
            r.diags.iter().map(|d| d.code.as_str()).collect::<Vec<_>>(),
            ["E015"]
        );
    }

    #[test]
    fn an_approved_test_reading_an_unlisted_snapshot_fails_the_gate() {
        let dir = package("snapunlisted", "def test_a():\n    snap_text(\"one\\n\")\n");
        std::fs::create_dir_all(dir.join("snapshots/m")).unwrap();
        std::fs::write(dir.join("snapshots/m/test_a.1.txt"), "one\n").unwrap();
        let r = run_sim(&dir, None, false, None, None, None, None).unwrap();
        let t = r.tests.iter().find(|t| t.id == "m.test_a").unwrap();
        assert_eq!(t.verdict, Verdict::Pass);
        let test = format!("[[test]]\npath = \"m.test_a\"\nhash = \"{}\"\n", t.hash);
        std::fs::write(dir.join("tests.lock"), format!("format = 1\n\n{test}")).unwrap();
        let codes = |r: &Report| r.diags.iter().map(|d| d.code.clone()).collect::<Vec<_>>();
        let r = run_sim(&dir, None, true, None, None, None, None).unwrap();
        assert_eq!(codes(&r), ["E028"], "{:?}", r.diags);
        // A stray file nobody lists is never read.
        std::fs::write(dir.join("snapshots/m/other.1.txt"), [0xff]).unwrap();
        let snap = snapshot::hash(b"one\n");
        std::fs::write(
            dir.join("tests.lock"),
            format!("format = 1\n\n{test}\n[[test]]\npath = \"snapshots/m/test_a.1.txt\"\nhash = \"{snap}\"\n"),
        )
        .unwrap();
        let r = run_sim(&dir, None, true, None, None, None, None).unwrap();
        assert!(r.diags.is_empty() && !r.failed(true), "{:?}", r.diags);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn snap_is_refused_in_property_tests_and_ex_lines() {
        let dir = package(
            "snaprefuse",
            "def f(n: int) -> int:\n    ex g(1) == 1\n    return n\n\n\
             def g(n: int) -> int:\n    snap(n)\n    return n\n\n\
             def test_p(n: int):\n    snap(n)\n",
        );
        let r = run_sim(&dir, None, false, None, None, None, None).unwrap();
        let why = |id: &str| match &r.tests.iter().find(|t| t.id == id).unwrap().verdict {
            Verdict::Fail(k) => k.clone(),
            _ => String::new(),
        };
        assert!(
            why("m.test_p").contains("in a property test"),
            "{}",
            why("m.test_p")
        );
        assert!(
            why("m.f#ex1").contains("takes no snapshot"),
            "{}",
            why("m.f#ex1")
        );
        assert!(!dir.join("snapshots").exists());
    }
}
