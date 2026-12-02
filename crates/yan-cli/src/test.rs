//! `yan test` (18.4, R300, R309, R315): run the `test_` functions, `ex` lines and doc fences of a
//! package, and with `--bench` its `bench_` functions (R307), and with `--gate` hold the approved
//! tests in `tests.lock` to their hashes. Verdicts are cached as 18.4 allows.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use yan_core::ast::{self as y, ItemKind};
use yan_core::hash::Hashed;
use yan_db::{Database, Loaded};
use yan_diag::{DEFAULT_MAX_ERRORS, Diagnostic, Severity, Span, finish};
use yan_interp::{Limits, Stop};

use crate::mcp::Budget;

use crate::examples;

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
    /// Keys of the module's items the test reaches, itself included.
    pub reach: Vec<String>,
    /// The seed and fault plan hash of a failing simulated run (RFC 0070 D3).
    pub sim: Option<(i128, String)>,
    /// The shrunk arguments of a failing property test (R301), `name = value` each.
    pub counterexample: Option<String>,
    /// The abstract steps the test took on the interpreter (R307, R309), all its cases and
    /// seeds together; `None` when it did not run or its cached verdict holds no count.
    pub instructions: Option<u64>,
}

/// `yan test --sim[=N]` (RFC 0070): `sweep` seeds per simulated test, or exactly `seed`.
#[derive(Clone, Copy)]
pub struct Sim {
    pub sweep: u32,
    pub seed: Option<i128>,
}

#[derive(Clone, PartialEq)]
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
            serde_json::json!({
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
                "repro": repro(&t.id, t.sim.as_ref()),
            })
        }));
        out.extend(self.bench.iter().map(crate::bench::Benched::json));
        out.extend(self.fuzz.iter().map(crate::fuzz::Fuzzed::json));
        out.extend(self.coverage.iter().map(crate::coverage::Summary::json));
        serde_json::Value::Array(out)
    }

    pub fn lines(&self) -> Vec<String> {
        let mut out: Vec<String> = self.diags.iter().map(|d| d.render_line(None)).collect();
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
                repro(&t.id, t.sim.as_ref())
            ));
        }
        out.extend(self.bench.iter().map(crate::bench::Benched::line));
        out.extend(self.fuzz.iter().map(crate::fuzz::Fuzzed::line));
        out.extend(self.coverage.iter().map(crate::coverage::Summary::line));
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
    let has_src = root.join("src").is_dir();
    let base = if has_src {
        root.join("src")
    } else {
        root.to_path_buf()
    };
    let mut out = BTreeMap::new();
    collect(root, &base, "", &mut out)?;
    if has_src {
        for black_box in ["tests", "examples", "benches"] {
            collect(root, &root.join(black_box), black_box, &mut out)?;
        }
    }
    Ok(out)
}

fn collect(
    root: &Path,
    base: &Path,
    lead: &str,
    out: &mut BTreeMap<String, PathBuf>,
) -> Result<(), String> {
    let mut dirs = vec![base.to_path_buf()];
    while let Some(d) = dirs.pop() {
        let Ok(entries) = std::fs::read_dir(&d) else {
            if d == base && !lead.is_empty() {
                return Ok(());
            }
            return Err(format!("{}: cannot read", d.display()));
        };
        for e in entries {
            let p = e.map_err(|e| e.to_string())?.path();
            if p.is_dir() {
                if p.file_name().is_some_and(|n| n != ".yir") {
                    dirs.push(p);
                }
                continue;
            }
            let Some(ext) = p.extension().and_then(|e| e.to_str()) else {
                continue;
            };
            if !matches!(ext, "yag" | "yn") || p == root.join(format!("package.{ext}")) {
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

/// The test hash (R300): the test function's canonical Yan Core text, hashed.
fn test_hash(m: &y::Module, it: &y::Item) -> String {
    let text = yan_text(m, it);
    format!(
        "blake3:{}",
        blake3::hash(format!("yan test hash 1\0{text}").as_bytes()).to_hex()
    )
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
    fn walk(dir: &Path, at: &Path, out: &mut BTreeMap<String, String>) -> Result<(), String> {
        let err = |e: std::io::Error| format!("{}: {e}", dir.display());
        for e in std::fs::read_dir(dir).map_err(err)? {
            let p = e.map_err(err)?.path();
            if p.is_dir() {
                walk(&p, at, out)?;
                continue;
            }
            let rel = p.strip_prefix(at).unwrap_or(&p);
            let key: Vec<String> = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect();
            let text = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            out.insert(key.join("/"), text);
        }
        Ok(())
    }
    let dir = root.join("docs/fixtures");
    if !dir.is_dir() {
        return Ok(None);
    }
    let mut out = BTreeMap::new();
    walk(&dir, &dir, &mut out)?;
    Ok(Some(out))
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

/// The verdict cache: key to `{verdict, panic?, output, instructions?}`.
struct Cache {
    file: PathBuf,
    entries: serde_json::Map<String, serde_json::Value>,
    dirty: bool,
}

impl Cache {
    fn open(file: &Path) -> Cache {
        let entries = std::fs::read_to_string(file)
            .ok()
            .and_then(|t| serde_json::from_str(&t).ok())
            .unwrap_or_default();
        Cache {
            file: file.to_path_buf(),
            entries,
            dirty: false,
        }
    }

    fn get(&self, key: &str) -> Option<(Verdict, String, Option<u64>)> {
        let e = self.entries.get(key)?;
        let output = e.get("output")?.as_str()?.to_owned();
        let steps = e.get("instructions").and_then(serde_json::Value::as_u64);
        Some((Verdict::from_json(e)?, output, steps))
    }

    fn put(&mut self, key: String, v: &Verdict, output: &str, steps: u64) {
        let mut e = v.json();
        e["output"] = output.into();
        e["instructions"] = steps.into();
        self.entries.insert(key, e);
        self.dirty = true;
    }

    fn save(&self) -> Result<(), String> {
        if !self.dirty {
            return Ok(());
        }
        let err = |e: std::io::Error| format!("{}: {e}", self.file.display());
        if let Some(d) = self.file.parent() {
            std::fs::create_dir_all(d).map_err(err)?;
        }
        let text = serde_json::to_string(&self.entries).expect("records serialize");
        std::fs::write(&self.file, text).map_err(err)
    }
}

/// The cache file of the package at `root`.
pub fn cache_file(root: &Path) -> PathBuf {
    root.join(".yan/cache/verdicts.json")
}

/// Run every test of the package at `root` that `filter` selects: `test_` functions, `ex` lines
/// (R309) and doc fences (R315), reusing verdicts from `cache`.
pub fn run(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache: Option<&Path>,
    budget: Option<&mut Budget>,
) -> Result<Report, String> {
    run_sim(root, filter, gate, cache, budget, None, None)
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

pub(crate) fn read_examples(file: &Path) -> Vec<Vec<u64>> {
    std::fs::read_to_string(file)
        .unwrap_or_default()
        .lines()
        .filter_map(|l| l.split_whitespace().map(|n| n.parse().ok()).collect())
        .collect()
}

/// Keep `choices` as the test's failing or best-target example, or drop the file.
pub(crate) fn write_examples(file: &Path, choices: Option<&[u64]>) -> Result<(), String> {
    let err = |e: std::io::Error| format!("{}: {e}", file.display());
    match choices {
        Some(c) => {
            if let Some(d) = file.parent() {
                std::fs::create_dir_all(d).map_err(err)?;
            }
            let line: Vec<String> = c.iter().map(u64::to_string).collect();
            std::fs::write(file, line.join(" ") + "\n").map_err(err)
        }
        None if file.exists() => std::fs::remove_file(file).map_err(err),
        None => Ok(()),
    }
}

/// The sweep seeds of a test are a function of its hash and an index, the same on every
/// machine (RFC 0070 D3).
fn derive_seed(test_hash: &str, index: u32) -> i128 {
    let mut h = blake3::Hasher::new();
    h.update(b"yan sim seed 1\0");
    h.update(test_hash.as_bytes());
    h.update(&index.to_le_bytes());
    let b = h.finalize();
    i128::from(u64::from_le_bytes(b.as_bytes()[..8].try_into().expect("8 bytes")) >> 1)
}

/// BLAKE3 prefix of a fault plan: the fired points, each as name and occurrence.
fn plan_hash(fired: &[(String, u64)]) -> String {
    let mut h = blake3::Hasher::new();
    for (n, k) in fired {
        h.update(format!("{n}#{k}\n").as_bytes());
    }
    h.finalize().to_hex()[..16].to_owned()
}

pub fn run_sim(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache: Option<&Path>,
    budget: Option<&mut Budget>,
    sim: Option<Sim>,
    cases: Option<u32>,
) -> Result<Report, String> {
    run_all(
        root, filter, gate, cache, budget, sim, cases, false, None, false, None,
    )
}

/// `yan test --bench` (R307, R309): `run_sim`, and the `bench_` functions `filter` selects, each
/// counted, timed and held to its baseline in `.yan/bench/`.
pub fn run_bench(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache: Option<&Path>,
    sim: Option<Sim>,
    cases: Option<u32>,
    opts: crate::bench::Opts,
) -> Result<Report, String> {
    run_all(
        root,
        filter,
        gate,
        cache,
        None,
        sim,
        cases,
        false,
        None,
        false,
        Some(opts),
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
        root, filter, gate, None, None, sim, cases, false, None, true, None,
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
        None,
    )
}

/// The tests of the package at `root` whose current code has a passing verdict in the cache,
/// with the output that run printed; nothing is run (R314, R315).
pub fn checked(root: &Path) -> Result<BTreeMap<String, String>, String> {
    let file = cache_file(root);
    let r = run_all(
        root,
        None,
        false,
        Some(&file),
        None,
        None,
        None,
        true,
        None,
        false,
        None,
    )?;
    Ok(r.tests
        .into_iter()
        .filter(|t| t.verdict == Verdict::Pass)
        .map(|t| (t.id, t.output))
        .collect())
}

/// `run_sim`, or with `replay` only the tests the cache holds a verdict for, without running
/// any, or with `fuzz` the property tests `filter` selects, fuzzed (R303). With `coverage`
/// every test runs under the exact coverage sink and the reports are written (R303). With
/// `bench` the `bench_` functions run too (R307).
#[allow(clippy::too_many_arguments)]
fn run_all(
    root: &Path,
    filter: Option<&str>,
    gate: bool,
    cache: Option<&Path>,
    mut budget: Option<&mut Budget>,
    sim: Option<Sim>,
    cases: Option<u32>,
    replay: bool,
    fuzz: Option<&crate::fuzz::Opts>,
    coverage: bool,
    bench: Option<crate::bench::Opts>,
) -> Result<Report, String> {
    let mut targets = Vec::new();
    let mut benched = Vec::new();
    let mut not_prop = Vec::new();
    let locked = lock(root)?;
    let mut cache = cache.map(Cache::open);
    let mut diags = Vec::new();
    let mut tests = Vec::new();
    let mut found = BTreeMap::new();
    let fixtures = fixtures(root)?;
    let ceiling = crate::lock::manifest_at(root).and_then(|m| m.capabilities);
    let mut units = Vec::new();
    for (name, file) in modules(root)? {
        let shown = file
            .strip_prefix(root)
            .unwrap_or(&file)
            .display()
            .to_string();
        let src = std::fs::read_to_string(&file).map_err(|e| format!("{shown}: {e}"))?;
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
        for (id, why) in elsewhere
            .into_iter()
            .filter(|(id, _)| fuzz.is_none() && selected(id, filter))
        {
            tests.push(Record {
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
            });
        }
        // A guide page's diagnostics name the page, not the module it was run as.
        let named = |mut d: Diagnostic| {
            if page {
                d.file.clone_from(&shown);
            }
            d
        };
        let f = db.file(&file, &text);
        for d in db.graph_diagnostics() {
            if !diags.contains(&d) {
                diags.push(d);
            }
        }
        // Items holding a typed hole (H701): a test that reaches one is incomplete (R309).
        let mut holes = Vec::new();
        let m = match yan_db::load(&db, f) {
            Ok(Loaded::Ready(m, _, _)) => {
                let d = examples::remap(yan_ide::diagnostics(&db, f)?, &exs);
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
                m.clone()
            }
            Ok(Loaded::Stopped(d)) => {
                for d in examples::remap(d.clone(), &exs) {
                    let d = named(d);
                    if d.severity == Severity::Error && !diags.contains(&d) {
                        diags.push(d);
                    }
                }
                continue;
            }
            Err(msg) => return Err(msg.clone()),
        };
        let hashes = yan_core::hash::hash_module(&m);
        let holes = hole_items(&m, &holes);
        // A guide page's fences are not package code.
        let covered = collector.is_some() && !page;
        if covered {
            yan_interp::cov::collect_begin();
        }
        let (shared, source) = match fuzz {
            Some(_) => (
                Some(std::rc::Rc::new(m.clone())),
                Some(std::rc::Rc::<str>::from(&*text)),
            ),
            None => (None, None),
        };
        for (i, it) in m.items.iter().enumerate() {
            let ItemKind::Fn(fd) = &it.kind else {
                continue;
            };
            let fname = fd.path.join(".");
            let ex = exs.iter().find(|x| x.name == fname);
            let id = match ex {
                Some(x) => x.id(&name),
                None if fname.starts_with("test_") => format!("{name}.{fname}"),
                None if bench.is_some() && fuzz.is_none() && fname.starts_with("bench_") => {
                    format!("{name}.{fname}")
                }
                None => continue,
            };
            found.insert(id.clone(), (test_hash(&m, it), shown.clone(), it.span));
            if !selected(&id, filter) {
                continue;
            }
            let hash = found[&id].0.clone();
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
                    reach: reached.iter().map(|&j| hashes[j].key.clone()).collect(),
                    sim: None,
                    counterexample: None,
                    instructions: None,
                });
                continue;
            }
            if let (Some(opts), true) = (bench, ex.is_none() && fname.starts_with("bench_")) {
                let target = crate::bench::Target {
                    m: &m,
                    fname: &fname,
                    id,
                    hash,
                    shown: &shown,
                    text: &text,
                    params: fd
                        .params
                        .iter()
                        .any(|p| matches!(p, y::Param::Value { .. })),
                    reach: reached.iter().map(|&j| hashes[j].key.clone()).collect(),
                };
                let (record, b) = crate::bench::run(root, target, opts)?;
                tests.push(record);
                benched.extend(b);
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
            if let (Some(m), Some(text)) = (&shared, &source) {
                match prop {
                    Some(_) => targets.push(crate::fuzz::Target {
                        id,
                        hash,
                        fname,
                        m: m.clone(),
                        shown: shown.clone(),
                        text: text.clone(),
                        reach: reached.iter().map(|&j| hashes[j].key.clone()).collect(),
                    }),
                    None => not_prop.push(id),
                }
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
            for seed in seeds {
                let key = cache
                    .as_ref()
                    .and_then(|_| cache_key(&m, &hashes, &reached, &hash, seed, prop));
                let hit = key
                    .as_ref()
                    .and_then(|k| cache.as_ref().and_then(|c| c.get(k)))
                    // A failing simulated run reruns so its fault plan can be printed, and a
                    // failing property test so its counterexample can.
                    .filter(|(v, _, _)| *v == Verdict::Pass || !(simulated || prop.is_some()));
                let (v, out) = match hit {
                    Some((v, out, steps)) => {
                        instructions = instructions.zip(steps).map(|(a, b)| a + b);
                        (v, out)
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
                        let (r, fired) = match prop {
                            Some(n) => {
                                let file = examples_file(root, &hash);
                                let p = yan_interp::test_prop(
                                    &m,
                                    &fname,
                                    limits,
                                    &mut out,
                                    &mut steps,
                                    seed,
                                    prop_seed(&hash),
                                    n,
                                    &read_examples(&file),
                                );
                                if !matches!(p.result, Err(Stop::Unsupported(_))) {
                                    let failed = !p.choices.is_empty() || p.gave_up;
                                    let keep = if failed { &p.choices } else { &p.best };
                                    let keep = (failed || !keep.is_empty()).then_some(&keep[..]);
                                    write_examples(&file, keep)?;
                                }
                                if p.gave_up {
                                    counterexample = None;
                                    (Ok(false), p.fired)
                                } else {
                                    counterexample =
                                        (!p.args.is_empty()).then(|| p.args.join(", "));
                                    (p.result, p.fired)
                                }
                            }
                            None => {
                                yan_interp::test_sim(&m, &fname, limits, &mut out, &mut steps, seed)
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
                            c.put(k, &v, &out, steps);
                        }
                        (v, out)
                    }
                };
                if v != Verdict::Pass {
                    (verdict, output) = (v, out);
                    break;
                }
                output = out;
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
                reach: reached.iter().map(|&j| hashes[j].key.clone()).collect(),
                sim: sim_fail,
                instructions,
            });
        }
        if let (true, Some(c)) = (covered, collector.as_mut()) {
            let mut got = yan_interp::cov::collect_end();
            got.merge(yan_interp::cov::baseline(&m));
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
        let (records, stats) = crate::fuzz::run(root, targets, opts, limits, fuzz_seed)?;
        tests.extend(records);
        fuzzed = stats;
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
    if let Some(c) = &cache {
        c.save()?;
    }
    Ok(Report {
        diags: finish(diags, DEFAULT_MAX_ERRORS),
        tests,
        fuzz: fuzzed,
        coverage,
        bench: benched,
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
    use super::{Verdict, run_sim};

    fn package(name: &str, src: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("yan-prop-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), src).unwrap();
        dir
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
}
