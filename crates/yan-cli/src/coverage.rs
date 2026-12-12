//! `yan test --coverage` (18.4, R303): run the tests with the interpreter's exact coverage sink
//! and report line, region, branch and contract-clause coverage per item, as LCOV
//! (`.yan/coverage/lcov.info`) and JSON (`.yan/coverage/coverage.json`).
//!
//! The interpreter reports per compiled code and op ([`yan_interp::cov::Coverage`]); each op
//! carries the span of the statement it came from. This module only places codes in files: a
//! module's own code is in its own file, and a copy pulled into another module's tests (its
//! spans `PULLED` lines down, its name qualified) is in the file `yan_db::file_of_item` names, as
//! a panic trace's frame is. A code is the package's only where its file's front end declares a
//! function of its name at its declaration span; std and dependency code is left out. Functions
//! `yan test` appends for `ex` lines and doc fences are not source lines: they report as their
//! `ex` clause, evaluated or not.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use serde_json::{Value as Json, json};
use yan_diag::Span;
use yan_interp::cov::{ClauseKind, CodeCov, Coverage, OpKind};

use crate::examples::{Example, Kind};

/// Where the reports go, under the package root.
pub const LCOV: &str = ".yan/coverage/lcov.info";
pub const JSON: &str = ".yan/coverage/coverage.json";

/// A package module's file, as the reports name it, its written line count and its path.
struct Source {
    shown: String,
    lines: u32,
    path: PathBuf,
}

/// One module's tests, as `yan test` ran them.
pub struct Unit<'a> {
    /// The module path (`m`, `pkg.sub`).
    pub module: &'a str,
    /// The written source, before `ex` lines and fences were appended.
    pub src: &'a str,
    pub exs: &'a [Example],
    /// The module as its front end reads it: its functions as declared, and their `pre` and
    /// `post` clauses as written.
    pub front: Option<&'a yan_db::Front>,
    /// The modules the module can name, with their files (`yan_db::module_files`).
    pub files: &'a [(String, PathBuf)],
}

/// A declared function: its name's line and column, and its last name segment.
type Decl = (u32, u32, String);

/// The functions the front end declares, wherever written: items, impl methods, trait defaults.
fn declared(front: &yan_db::Front) -> BTreeSet<Decl> {
    let mut out = BTreeSet::new();
    let mut put = |s: Span, name: &str| {
        let last = name.rsplit('.').next().unwrap_or(name);
        out.insert((s.line, s.col, last.to_owned()));
    };
    match front {
        yan_db::Front::Hir(h, _) => {
            for it in &h.items {
                match &it.kind {
                    yan_hir::ItemKind::Func(f)
                    | yan_hir::ItemKind::Lemma(f)
                    | yan_hir::ItemKind::Sub(f) => put(f.name_span, &f.name),
                    yan_hir::ItemKind::Impl(i) => {
                        for (_, f) in &i.fns {
                            put(f.name_span, &f.name);
                        }
                    }
                    yan_hir::ItemKind::Trait(t) => {
                        for (_, f) in &t.sigs {
                            put(f.name_span, &f.name);
                        }
                    }
                    _ => {}
                }
            }
        }
        yan_db::Front::Yir(m) => {
            for it in &m.items {
                match &it.kind {
                    yan_core::ast::ItemKind::Fn(f)
                    | yan_core::ast::ItemKind::Gen(f)
                    | yan_core::ast::ItemKind::Inst(yan_core::ast::Inst { def: f, .. }) => {
                        put(f.name_span, &f.path.join("."));
                    }
                    yan_core::ast::ItemKind::Impl(i) => {
                        for f in &i.fns {
                            put(f.name_span, &f.path.join("."));
                        }
                    }
                    _ => {}
                }
            }
        }
        yan_db::Front::Stopped(_) => {}
    }
    out
}

/// A written `pre` or `post` clause: which, and where its predicate is.
type Written = (Side, Span);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Side {
    Pre,
    Post,
}

/// The `pre` and `post` clauses of each function of `h`, in order.
fn written(h: &yan_hir::Module) -> BTreeMap<String, Vec<Written>> {
    let mut out = BTreeMap::new();
    for it in &h.items {
        let yan_hir::ItemKind::Func(f) = &it.kind else {
            continue;
        };
        let Some(b) = &f.body else { continue };
        let cs: Vec<Written> = b
            .contracts
            .iter()
            .filter_map(|c| match c {
                yan_hir::Contract::Pre(e) => Some((Side::Pre, e.span)),
                yan_hir::Contract::Post(e) => Some((Side::Post, e.span)),
                _ => None,
            })
            .collect();
        if !cs.is_empty() {
            out.insert(f.name.clone(), cs);
        }
    }
    out
}

/// An `ex` line's evaluations: (file, item, k) to (line, times run).
type Exs = BTreeMap<(String, String, usize), (u32, u64)>;

/// Coverage of a package, gathered module by module.
#[derive(Default)]
pub struct Collector {
    /// Package modules by path, for code pulled into another module's tests.
    modules: BTreeMap<String, Source>,
    /// Codes by file, their names qualified by module and their spans in their own file.
    files: BTreeMap<String, Coverage>,
    exs: Exs,
    /// Written `pre` and `post` clauses by file and item.
    written: BTreeMap<(String, String), Vec<Written>>,
    /// The functions each file declares.
    declared: BTreeMap<String, BTreeSet<Decl>>,
}

/// Counts of what ran out of what could.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Count {
    pub hit: u64,
    pub total: u64,
}

impl Count {
    fn add(&mut self, hit: bool) {
        self.total += 1;
        self.hit += u64::from(hit);
    }

    fn plus(&mut self, o: Count) {
        self.hit += o.hit;
        self.total += o.total;
    }

    fn json(self) -> Json {
        json!({"covered": self.hit, "total": self.total})
    }

    fn text(self) -> String {
        format!("{} of {}", self.hit, self.total)
    }
}

/// The package totals of a coverage run, and where its reports are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Summary {
    pub lines: Count,
    pub functions: Count,
    pub regions: Count,
    pub branches: Count,
    pub clauses: Count,
}

impl Summary {
    pub fn line(&self) -> String {
        format!(
            "coverage: lines {}, functions {}, regions {}, branches {}, clauses {} | lcov: {LCOV} | json: {JSON}",
            self.lines.text(),
            self.functions.text(),
            self.regions.text(),
            self.branches.text(),
            self.clauses.text()
        )
    }

    pub fn json(&self) -> Json {
        json!({
            "kind": "coverage",
            "lcov": LCOV,
            "json": JSON,
            "totals": self.totals(),
        })
    }

    fn totals(&self) -> Json {
        json!({
            "lines": self.lines.json(),
            "functions": self.functions.json(),
            "regions": self.regions.json(),
            "branches": self.branches.json(),
            "clauses": self.clauses.json(),
        })
    }
}

/// `closure in closure in f` is (`f`, 2).
fn owner(name: &str) -> (&str, usize) {
    let mut n = name;
    let mut depth = 0;
    while let Some(rest) = n.strip_prefix("closure in ") {
        n = rest;
        depth += 1;
    }
    (n, depth)
}

impl Collector {
    /// A collector for the package whose modules are `(path, shown file, written source, file)`.
    pub fn new<'s>(
        modules: impl IntoIterator<Item = (&'s str, &'s str, &'s str, &'s Path)>,
    ) -> Collector {
        Collector {
            modules: modules
                .into_iter()
                .map(|(m, shown, src, path)| {
                    let s = Source {
                        shown: shown.to_owned(),
                        lines: src.lines().count() as u32,
                        path: canonical(path),
                    };
                    (m.to_owned(), s)
                })
                .collect(),
            ..Collector::default()
        }
    }

    /// The package module whose item a pulled copy named `name` is, and its name there: the
    /// module `yan_db::file_of_item` finds among the modules `files` lists.
    fn home<'n>(&self, files: &[(String, PathBuf)], name: &'n str) -> Option<(String, &'n str)> {
        let found = yan_db::file_of_item(files, name)?;
        // The entry `file_of_item` chose, whose module path prefixes `name`.
        let (prefix, _) = files
            .iter()
            .find(|(_, p)| std::ptr::eq(p.as_path(), found))?;
        let path = canonical(found);
        let (module, _) = self.modules.iter().find(|(_, s)| s.path == path)?;
        Some((module.clone(), &name[prefix.len() + 1..]))
    }

    /// Add what the tests of `unit` covered, with every code of its module (`cov` holds the
    /// zero-count baseline too, so code no test reached is reported as missed).
    pub fn add(&mut self, unit: &Unit, cov: Coverage) {
        if let (Some(front), Some(src)) = (unit.front, self.modules.get(unit.module)) {
            let file = src.shown.clone();
            if let yan_db::Front::Hir(h, _) = front {
                for (f, cs) in written(h) {
                    let key = (file.clone(), format!("{}.{f}", unit.module));
                    self.written.insert(key, cs);
                }
            }
            self.declared.insert(file, declared(front));
        }
        let written = unit.src.lines().count() as u32;
        for c in cov.codes {
            let (item, depth) = owner(&c.name);
            let decl = c.decl;
            let (module, local, shift) = if decl.is_pulled() {
                match self.home(unit.files, item) {
                    Some((m, l)) => (m, l.to_owned(), true),
                    // std or a dependency: not the package's code.
                    None => continue,
                }
            } else {
                (unit.module.to_owned(), item.to_owned(), false)
            };
            let Some(src) = self.modules.get(&module) else {
                continue;
            };
            let file = src.shown.clone();
            if !shift && decl.line > written {
                // A function `yan test` appended: an `ex` line is its clause's evaluation.
                if depth == 0
                    && let Some(x) = unit
                        .exs
                        .iter()
                        .find(|x| x.name == item && matches!(x.kind, Kind::Holds))
                {
                    let key = (file, format!("{module}.{}", x.func), x.k);
                    let e = self.exs.entry(key).or_insert((x.span.line, 0));
                    e.1 += c.calls;
                }
                continue;
            }
            let lines = src.lines;
            let place = |s: Span| {
                let s = if shift { s.unlinked() } else { s };
                // A span outside the written file (none, or an appended line) is no place.
                if s.line == 0 || s.line > lines {
                    Span::default()
                } else {
                    s
                }
            };
            let named = format!("{}{module}.{local}", "closure in ".repeat(depth));
            let ops = c
                .ops
                .into_iter()
                .map(|mut o| {
                    o.span = place(o.span);
                    o
                })
                .collect();
            self.files.entry(file).or_default().add(CodeCov {
                name: named,
                decl: place(decl),
                calls: c.calls,
                ops,
            });
        }
    }

    /// Write both reports under `root` and return the totals.
    pub fn write(&self, root: &Path) -> Result<Summary, String> {
        let files = self.report();
        let mut sum = Summary {
            lines: Count::default(),
            functions: Count::default(),
            regions: Count::default(),
            branches: Count::default(),
            clauses: Count::default(),
        };
        let mut lcov = String::new();
        let mut json_files = Vec::new();
        for f in &files {
            sum.lines.plus(f.lines());
            sum.functions.plus(f.functions());
            sum.regions.plus(f.count(|i| i.regions()));
            sum.branches.plus(f.count(|i| i.branches()));
            sum.clauses.plus(f.count(|i| i.clauses_count()));
            lcov += &f.lcov();
            json_files.push(f.json());
        }
        let doc = json!({
            "format": 1,
            "totals": sum.totals(),
            "files": json_files,
        });
        crate::artifact::write(root, &root.join(LCOV), &lcov)?;
        let text = serde_json::to_string_pretty(&doc).expect("records serialize") + "\n";
        crate::artifact::write(root, &root.join(JSON), &text)?;
        Ok(sum)
    }

    fn report(&self) -> Vec<FileReport> {
        let mut out: BTreeMap<&str, FileReport> = self
            .modules
            .values()
            .map(|s| (s.shown.as_str(), FileReport::new(&s.shown)))
            .collect();
        let none = BTreeSet::new();
        for (file, cov) in &self.files {
            let f = out
                .get_mut(file.as_str())
                .expect("a file of a package module");
            let declared = self.declared.get(file).unwrap_or(&none);
            // The package's own items here: a std copy keeps its own file's spans, so a name and
            // a declaration span the file has are both needed.
            let own: BTreeSet<&str> = cov
                .codes
                .iter()
                .filter(|c| owner(&c.name).1 == 0)
                .filter(|c| {
                    let last = c.name.rsplit('.').next().unwrap_or(&c.name);
                    declared.contains(&(c.decl.line, c.decl.col, last.to_owned()))
                })
                .map(|c| c.name.as_str())
                .collect();
            for c in &cov.codes {
                let (item, depth) = owner(&c.name);
                // Code no statement wrote, as a declaration without a body compiles to.
                if !own.contains(item) || c.ops.iter().all(|o| o.span.line == 0 || !o.reachable) {
                    continue;
                }
                let it = f.item(item);
                if depth == 0 {
                    it.line = it.line.min(c.decl.line).max(1);
                    it.calls += c.calls;
                    it.declared = true;
                }
                for (pc, o) in c.ops.iter().enumerate() {
                    if o.span.line == 0 || !o.reachable {
                        continue;
                    }
                    let r = it.regions.entry(o.span).or_default();
                    *r = (*r).max(o.ran);
                    match &o.kind {
                        OpKind::Plain => {}
                        OpKind::Branch { taken } => it.branches.push(Branch {
                            span: o.span,
                            code: c.name.clone(),
                            pc,
                            ran: o.ran,
                            taken: *taken,
                        }),
                        OpKind::Clause {
                            kind,
                            clause,
                            taken,
                        } if depth == 0 => {
                            let e = it.core.entry(*clause).or_insert((*kind, 0, 0));
                            match kind {
                                ClauseKind::Cost => e.1 += o.ran,
                                _ => {
                                    e.1 += taken[0] + taken[1];
                                    e.2 += taken[1];
                                }
                            }
                        }
                        OpKind::Assert { taken } if depth == 0 => {
                            let e = it.asserts.entry((o.span.line, o.span.col)).or_default();
                            e[0] += taken[0];
                            e[1] += taken[1];
                        }
                        OpKind::Clause { .. } | OpKind::Assert { .. } => {}
                    }
                }
            }
        }
        for ((file, item, k), (line, n)) in &self.exs {
            if let Some(f) = out.get_mut(file.as_str()) {
                f.item(item).exs.push((*k, *line, *n));
            }
        }
        for ((file, item), cs) in &self.written {
            if let Some(f) = out.get_mut(file.as_str())
                && let Some(it) = f.items.get_mut(item)
            {
                it.written = Some(cs.clone());
            }
        }
        out.into_values().collect()
    }
}

/// `p` resolved, or as given where it cannot be.
fn canonical(p: &Path) -> PathBuf {
    std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
}

struct Branch {
    span: Span,
    /// The code and op, which keep apart conditional ops of one statement.
    code: String,
    pc: usize,
    ran: u64,
    /// Times it went false, and true.
    taken: [u64; 2],
}

#[derive(Default)]
struct ItemReport {
    /// Its declaration line.
    line: u32,
    calls: u64,
    /// Whether its own code was compiled, not only a closure of it.
    declared: bool,
    /// Each statement span, with the most times any of its ops ran.
    regions: BTreeMap<Span, u64>,
    branches: Vec<Branch>,
    /// Core `requires`, `ensures` and `cost` clauses by their R874 position: kind,
    /// evaluations, and times held.
    core: BTreeMap<u32, (ClauseKind, u64, u64)>,
    /// `assert`s by where their predicate starts: times failed and held.
    asserts: BTreeMap<(u32, u32), [u64; 2]>,
    /// The `pre` and `post` clauses as written, where the front end kept them.
    written: Option<Vec<Written>>,
    /// `ex` lines: k, written line, times run.
    exs: Vec<(usize, u32, u64)>,
}

/// One contract clause of an item and how often it was checked; `evaluated` is none for a
/// clause with no run-time check (a ghost contract, 8.7).
struct ClauseRow {
    kind: &'static str,
    /// 1 for the item's first clause of the kind.
    index: usize,
    /// The Core clause position (R874), for a `requires`, `ensures` or `cost` clause.
    clause: Option<u32>,
    line: Option<u32>,
    evaluated: Option<u64>,
    held: Option<u64>,
}

impl ItemReport {
    fn regions(&self) -> Count {
        let mut c = Count::default();
        for n in self.regions.values() {
            c.add(*n > 0);
        }
        c
    }

    fn branches(&self) -> Count {
        let mut c = Count::default();
        for b in &self.branches {
            c.add(b.taken[1] > 0);
            c.add(b.taken[0] > 0);
        }
        c
    }

    fn clauses_count(&self) -> Count {
        let mut c = Count::default();
        for r in self.clauses() {
            if let Some(n) = r.evaluated {
                c.add(n > 0);
            }
        }
        c
    }

    /// The item's clauses. A written `pre` or `post` is checked by `assert`s at its predicate,
    /// or, a `pre` that is a pure predicate, by a Core `requires`: those are the written
    /// `pre`s with no `assert`, in order, when the counts agree.
    fn clauses(&self) -> Vec<ClauseRow> {
        let mut out = Vec::new();
        let mut nth: BTreeMap<&str, usize> = BTreeMap::new();
        let mut row = |kind: &'static str, clause, line, evaluated, held| {
            let k = nth.entry(kind).or_default();
            *k += 1;
            ClauseRow {
                kind,
                index: *k,
                clause,
                line,
                evaluated,
                held,
            }
        };
        let name = |k: ClauseKind| match k {
            ClauseKind::Requires => "pre",
            ClauseKind::Ensures => "post",
            ClauseKind::Cost => "cost",
            ClauseKind::Invariant => "invariant",
            ClauseKind::Decreases => "decreases",
        };
        let at = |s: &Span| self.asserts.get(&(s.line, s.col));
        match &self.written {
            Some(ws) => {
                let requires: Vec<(&u32, &(ClauseKind, u64, u64))> = self
                    .core
                    .iter()
                    .filter(|(_, c)| c.0 == ClauseKind::Requires)
                    .collect();
                let pure = ws
                    .iter()
                    .filter(|(side, s)| *side == Side::Pre && at(s).is_none())
                    .count();
                // A ghost `pre` has no check; with one, which `requires` is which is unknown.
                let mut requires = if pure == requires.len() {
                    requires.into_iter()
                } else {
                    Vec::new().into_iter()
                };
                for (side, s) in ws {
                    let kind = match side {
                        Side::Pre => "pre",
                        Side::Post => "post",
                    };
                    let r = match (at(s), side) {
                        (Some(t), _) => {
                            row(kind, None, Some(s.line), Some(t[0] + t[1]), Some(t[1]))
                        }
                        (None, Side::Pre) => match requires.next() {
                            Some((k, c)) => row(kind, Some(*k), Some(s.line), Some(c.1), Some(c.2)),
                            None => row(kind, None, Some(s.line), None, None),
                        },
                        (None, Side::Post) => row(kind, None, Some(s.line), None, None),
                    };
                    out.push(r);
                }
                // The written pre and post above stand for Core's requires and ensures.
                let rest = (self.core.iter())
                    .filter(|(_, c)| !matches!(c.0, ClauseKind::Requires | ClauseKind::Ensures));
                for (k, (kind, n, held)) in rest {
                    let held = (*kind != ClauseKind::Cost).then_some(*held);
                    out.push(row(name(*kind), Some(*k), None, Some(*n), held));
                }
            }
            None => {
                for (k, (kind, n, held)) in &self.core {
                    let held = (*kind != ClauseKind::Cost).then_some(*held);
                    out.push(row(name(*kind), Some(*k), None, Some(*n), held));
                }
            }
        }
        for (k, line, n) in &self.exs {
            let mut r = row("ex", None, Some(*line), Some(*n), None);
            r.index = *k;
            out.push(r);
        }
        out
    }

    fn json(&self, name: &str) -> Json {
        let span = |s: &Span| json!([s.line, s.col, s.end_line, s.end_col]);
        let regions: Vec<Json> = self
            .regions
            .iter()
            .map(|(s, n)| json!({"span": span(s), "count": n}))
            .collect();
        let branches: Vec<Json> = self
            .branches
            .iter()
            .map(|b| json!({"span": span(&b.span), "ran": b.ran, "true": b.taken[1], "false": b.taken[0]}))
            .collect();
        let clauses: Vec<Json> = self
            .clauses()
            .into_iter()
            .map(|r| {
                let mut j = json!({"kind": r.kind, "index": r.index, "evaluated": r.evaluated});
                if let Some(c) = r.clause {
                    j["clause"] = json!(c);
                }
                if let Some(l) = r.line {
                    j["line"] = json!(l);
                }
                if let Some(h) = r.held {
                    j["held"] = json!(h);
                }
                j
            })
            .collect();
        json!({
            "item": name,
            "line": self.line,
            "calls": self.calls,
            "regions": {"covered": self.regions().hit, "total": self.regions().total, "list": regions},
            "branches": {"covered": self.branches().hit, "total": self.branches().total, "list": branches},
            "clauses": clauses,
        })
    }
}

struct FileReport {
    file: String,
    items: BTreeMap<String, ItemReport>,
}

impl FileReport {
    fn new(file: &str) -> FileReport {
        FileReport {
            file: file.to_owned(),
            items: BTreeMap::new(),
        }
    }

    fn item(&mut self, name: &str) -> &mut ItemReport {
        self.items
            .entry(name.to_owned())
            .or_insert_with(|| ItemReport {
                line: u32::MAX,
                ..ItemReport::default()
            })
    }

    /// Items in declaration order.
    fn ordered(&self) -> Vec<(&String, &ItemReport)> {
        let mut v: Vec<_> = self.items.iter().collect();
        v.sort_by_key(|(n, i)| (i.line, *n));
        v
    }

    /// Each line with code, and the most times any op on it ran. LCOV has no record for a
    /// contract clause, so a written `pre`, `post` or `ex` line is a line, run as often as the
    /// clause was evaluated.
    fn line_hits(&self) -> BTreeMap<u32, u64> {
        let mut out = BTreeMap::new();
        for it in self.items.values() {
            let clauses = it
                .clauses()
                .into_iter()
                .filter_map(|r| Some((r.line?, r.evaluated?)));
            let regions = it.regions.iter().map(|(s, n)| (s.line, *n));
            for (line, n) in regions.chain(clauses) {
                let e = out.entry(line).or_insert(0);
                *e = (*e).max(n);
            }
        }
        out
    }

    fn lines(&self) -> Count {
        let mut c = Count::default();
        for n in self.line_hits().values() {
            c.add(*n > 0);
        }
        c
    }

    fn functions(&self) -> Count {
        let mut c = Count::default();
        for it in self.items.values().filter(|i| i.declared) {
            c.add(it.calls > 0);
        }
        c
    }

    fn count(&self, f: impl Fn(&ItemReport) -> Count) -> Count {
        let mut c = Count::default();
        for it in self.items.values() {
            c.plus(f(it));
        }
        c
    }

    /// The file's LCOV record (`geninfo(1)` tracefile format).
    fn lcov(&self) -> String {
        let mut out = format!("TN:\nSF:{}\n", self.file);
        let items = self.ordered();
        for (name, it) in items.iter().filter(|(_, i)| i.declared) {
            out += &format!("FN:{},{name}\n", it.line);
        }
        for (name, it) in items.iter().filter(|(_, i)| i.declared) {
            out += &format!("FNDA:{},{name}\n", it.calls);
        }
        let fns = self.functions();
        out += &format!("FNF:{}\nFNH:{}\n", fns.total, fns.hit);
        // Block numbers count the conditional ops of a line in order.
        let mut by_line: BTreeMap<u32, Vec<&Branch>> = BTreeMap::new();
        for (_, it) in &items {
            for b in &it.branches {
                by_line.entry(b.span.line).or_default().push(b);
            }
        }
        let mut brs = Count::default();
        for (line, bs) in &mut by_line {
            bs.sort_by(|a, b| (a.span, &a.code, a.pc).cmp(&(b.span, &b.code, b.pc)));
            for (block, b) in bs.iter().enumerate() {
                for (branch, n) in [b.taken[1], b.taken[0]].into_iter().enumerate() {
                    let taken = if b.ran == 0 {
                        "-".to_owned()
                    } else {
                        n.to_string()
                    };
                    out += &format!("BRDA:{line},{block},{branch},{taken}\n");
                    brs.add(n > 0);
                }
            }
        }
        out += &format!("BRF:{}\nBRH:{}\n", brs.total, brs.hit);
        let hits = self.line_hits();
        for (line, n) in &hits {
            out += &format!("DA:{line},{n}\n");
        }
        let lines = self.lines();
        out += &format!("LF:{}\nLH:{}\nend_of_record\n", lines.total, lines.hit);
        out
    }

    fn json(&self) -> Json {
        let items: Vec<Json> = self
            .ordered()
            .into_iter()
            .map(|(n, it)| it.json(n))
            .collect();
        json!({
            "file": self.file,
            "lines": self.lines().json(),
            "functions": self.functions().json(),
            "regions": self.count(|i| i.regions()).json(),
            "branches": self.count(|i| i.branches()).json(),
            "clauses": self.count(|i| i.clauses_count()).json(),
            "items": items,
        })
    }
}
