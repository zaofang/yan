//! The query database (22.2): salsa queries over source files, keyed by file and by item hash.
//! Each driver (`yan check`, `run`, `hash`, `patch`, `mcp`) asks it for a module's front end,
//! its elaborated Yan Core, its diagnostics and its items. Std's Yan Agent sources are parsed here too,
//! since the elaborator depends on no surface crate (R560).

pub mod closure;
mod dep_libraries;
mod dependents;
pub mod docs;
mod foreign;
mod graph;
pub mod ice;
mod layout;
mod link;
mod unit;
mod variants;
pub use dependents::dependents;
#[cfg(test)]
use foreign::is_ffi_module;
pub use foreign::{ForeignLib, ForeignSet, foreign_set, foreign_set_scoped};
pub use graph::{
    GraphBuilder, Package, PackageGraph, Refused, Role, consented, dependency_roots,
    dependency_roots_in, graph_diagnostics, install_graph_builder, owner, refusal_diagnostics,
    same_dir,
};
pub use layout::{
    Issue as LayoutIssue, Located, Module as PackageModule, Root, dependency_issues,
    diagnostics as layout_diagnostics, for_target, is_overlay, locate, path_issue,
    scan as scan_layout, scan_scoped as scan_layout_scoped,
};
pub use link::export_collisions;
pub use unit::{
    Unit, file_diagnostics as unit_diagnostics, linked_of, unit_loaded, unit_of, unit_program,
};
pub use variants::issues as system_issues;

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Once;

use yan_core::ast as y;
use yan_core::hash::Hashed;
use yan_core::target::Target;
use yan_diag::{Diagnostic, Severity, Span};
use yan_surface::TriviaTable;

/// Each std module: its path below `std.`, its file name, its source and its HIR.
pub fn std_modules() -> Vec<(&'static str, String, &'static str, yan_hir::Module)> {
    std_modules_until(None).expect("parsing std without a deadline")
}

type StdModule = (&'static str, String, &'static str, yan_hir::Module);

/// Parse embedded std modules, stopping if the request deadline expires.
pub fn std_modules_until(
    deadline: Option<std::time::Instant>,
) -> Result<Vec<StdModule>, StdDeadline> {
    let check = || {
        if deadline.is_some_and(|at| std::time::Instant::now() >= at) {
            Err(StdDeadline)
        } else {
            Ok(())
        }
    };
    yan_std::SOURCES
        .iter()
        .zip(yan_std::TIERS)
        .map(|(&(module, src), tier)| {
            let file = format!("{}/{}.yag", tier.dir(), module.replace('.', "/"));
            check()?;
            let (m, diags) = match deadline {
                Some(at) => yan_yag::parse_until(&file, src, true, at),
                None => yan_yag::parse(&file, src, true),
            };
            check()?;
            assert!(diags.is_empty(), "std.{module}: {diags:?}");
            Ok((module, file, src, m.expect("std parses")))
        })
        .collect()
}

/// The deadline expired while preparing the embedded std modules.
#[derive(Debug)]
pub struct StdDeadline;

#[cfg(test)]
mod std_deadline_tests {
    #[test]
    fn expired_deadline_refuses_std_parsing() {
        assert!(super::std_modules_until(Some(std::time::Instant::now())).is_err());
    }
}

/// The std items written in Yan (RFC 0150), as HIR whose spans are `PULLED` lines down: the
/// elaborator copies them into a module that names them.
pub fn std_yn_modules() -> Vec<(&'static str, yan_hir::Module)> {
    // The text lasts as long as the process, which has one target.
    let target: &'static str = Target::current().in_yan().leak();
    (yan_std::YN_SOURCES.iter().copied())
        .chain([("meta", "alloc/meta.yn", target)])
        .map(|(module, file, src)| {
            let (ast, diags) = yan_yn::parse_pulled(file, src);
            assert!(diags.is_empty(), "std.{module}: {diags:?}");
            let (m, diags) = yan_yn::lower(file, src, &ast).expect("std lowers");
            assert!(diags.is_empty(), "std.{module}: {diags:?}");
            (module, m)
        })
        .collect()
}

/// A source file: its path and its text.
#[salsa::input(debug)]
pub struct SourceFile {
    #[returns(ref)]
    pub path: PathBuf,
    #[returns(ref)]
    pub text: String,
}

/// Every source file the database knows, by path: a module reads its siblings through it.
#[salsa::input(singleton, debug)]
pub struct FileIndex {
    #[returns(ref)]
    pub by_path: HashMap<PathBuf, SourceFile>,
    #[returns(ref)]
    pub read_errors: HashMap<PathBuf, String>,
}

/// How every file is checked: `--strict` (14.4) and `--level release` (8.5).
#[salsa::input(singleton, debug)]
pub struct Settings {
    #[returns(copy)]
    pub strict: bool,
    #[returns(copy)]
    pub release: bool,
    /// Stage 0 does not run (R676).
    #[returns(copy)]
    pub untrusted: bool,
    #[returns(copy)]
    pub analysis: yan_elab::Analysis,
    /// Public functions carry tool schemas for `yan mcp package` (RFC 0062).
    #[returns(copy)]
    pub tools: bool,
    /// `--level prove` (8.5).
    #[returns(copy)]
    pub prove: bool,
    #[returns(ref)]
    pub served_root: Option<PathBuf>,
}

/// The files `yan check FILE...` names (RFC 0187 D3): a package's unit is then the closure of
/// the named files among its modules. `None` for the whole package: `yan check` with no files,
/// the IDE and the MCP diagnostics tool.
#[salsa::input(singleton, debug)]
pub struct Scope {
    #[returns(ref)]
    pub named: Option<Vec<PathBuf>>,
}

/// An item of a module, keyed by its file, its name and its salted hash (3.6): an edited item
/// is a new key, an unchanged one keeps its cached results.
#[salsa::interned(debug)]
pub struct Item<'db> {
    #[returns(copy)]
    pub file: SourceFile,
    #[returns(ref)]
    pub key: String,
    #[returns(ref)]
    pub hash: String,
}

pub use salsa::Database as Db;
pub use yan_elab::Analysis;

#[salsa::db]
#[derive(Clone, Default)]
pub struct Database {
    storage: salsa::Storage<Self>,
    files: HashMap<PathBuf, SourceFile>,
    /// Directories the graph builder has already been asked about.
    probed: HashSet<PathBuf>,
    /// The paths the session was asked about and the `package.yag` of each package it found other
    /// than as a lock's pin, in the order first met, from which a refresh builds the graph again as
    /// a fresh session asked about the same would. A package whose workspace's manifest goes is so
    /// found again from its own directory (#3433), and one only a lock pinned leaves with the pin.
    entries: Vec<PathBuf>,
    entered: HashSet<PathBuf>,
    /// Each file the graph is built from as it stood before the build read it, so a change to one
    /// builds the graph again. A file not stamped yet builds it again at the next check (#3433).
    stamped: HashMap<PathBuf, Stamp>,
}

/// A package file as it stands, or `None` while it is absent; read without following a link, so a
/// file that becomes a link changes its stamp. On Unix the inode and status-change time are part of
/// it, so a rewrite that keeps the size and sets the modification time back is still seen.
type Stamp = Option<FileStamp>;

#[derive(Clone, Debug, PartialEq)]
struct FileStamp {
    len: u64,
    modified: Option<std::time::SystemTime>,
    link: bool,
    #[cfg(unix)]
    changed: (u64, i64, i64),
}

fn file_stamp(file: &Path) -> Stamp {
    let m = std::fs::symlink_metadata(file).ok()?;
    Some(FileStamp {
        len: m.len(),
        modified: m.modified().ok(),
        link: m.file_type().is_symlink(),
        #[cfg(unix)]
        changed: {
            use std::os::unix::fs::MetadataExt;
            (m.ino(), m.ctime(), m.ctime_nsec())
        },
    })
}

#[salsa::db]
impl salsa::Database for Database {}

impl Database {
    pub fn new(strict: bool, release: bool) -> Self {
        static STD: Once = Once::new();
        STD.call_once(|| {
            yan_elab::install_std(std_modules);
            yan_elab::install_std_src(std_yn_modules);
        });
        let db = Self::default();
        Settings::new(
            &db,
            strict,
            release,
            false,
            yan_elab::Analysis::Batch,
            false,
            false,
            None,
        );
        PackageGraph::new(&db, Vec::new());
        FileIndex::new(&db, HashMap::new(), HashMap::new());
        Scope::new(&db, None);
        db
    }

    /// Check only `files` and what they reach (RFC 0187 D3): each package's unit is the closure
    /// of the named files among its `src/` modules.
    pub fn check_named(&mut self, files: &[PathBuf]) {
        use salsa::Setter;
        Scope::get(self).set_named(self).to(Some(files.to_vec()));
    }

    /// Select the stage-zero budget enforced for interactive analysis.
    pub fn with_analysis(mut self, analysis: yan_elab::Analysis) -> Self {
        use salsa::Setter;
        Settings::get(&self).set_analysis(&mut self).to(analysis);
        self
    }

    /// Configure a fresh database to read source only beneath the served root.
    pub fn confined(mut self, root: &Path) -> Self {
        use salsa::Setter;
        Settings::get(&self)
            .set_served_root(&mut self)
            .to(Some(root.to_owned()));
        self
    }

    /// Stop stage 0 from running, for a repository the user has not trusted (R676).
    pub fn untrusted(mut self) -> Self {
        use salsa::Setter;
        Settings::get(&self).set_untrusted(&mut self).to(true);
        self
    }

    /// `--level prove` (8.5).
    pub fn prove(mut self, on: bool) -> Self {
        use salsa::Setter;
        Settings::get(&self).set_prove(&mut self).to(on);
        self
    }

    /// The build mode its programs run in: `unchecked-proven` at `--level release` (8.5).
    pub fn build_mode(&self) -> yan_core::build_mode::BuildMode {
        if Settings::get(self).release(self) {
            yan_core::build_mode::BuildMode::UncheckedProven
        } else {
            yan_core::build_mode::BuildMode::CheckedAll
        }
    }

    /// Elaborate public functions as tools (RFC 0062).
    pub fn tools(mut self) -> Self {
        use salsa::Setter;
        Settings::get(&self).set_tools(&mut self).to(true);
        self
    }

    /// E023 and E314 of every workspace package seen so far, on their `package.yag` (RFC 0079 D3).
    pub fn graph_diagnostics(&self) -> Vec<Diagnostic> {
        graph::graph_diagnostics(self, PackageGraph::get(self)).clone()
    }

    /// The file at `path` with text `text`: the existing input, updated if the text changed.
    /// Other files whose read was refused earlier, and packages whose `package.yag` or `yan.lock`
    /// was refused or has changed since it was read, are read again first, so neither a refusal
    /// that no longer holds nor a package file read before an edit outlives its cause.
    pub fn file(&mut self, path: &Path, text: &str) -> SourceFile {
        self.rebuild_stale();
        self.enter(path);
        let refused: Vec<PathBuf> = FileIndex::get(self)
            .read_errors(self)
            .keys()
            .filter(|p| *p != path)
            .cloned()
            .collect();
        for p in refused {
            if let Ok(text) = self.read(&p) {
                self.load(&p, &text);
            }
        }
        self.load(path, text)
    }

    /// [`Database::file`] without reading refused files again.
    fn load(&mut self, path: &Path, text: &str) -> SourceFile {
        use salsa::Setter;
        self.cover(path);
        let index = FileIndex::get(self);
        if index.read_errors(self).contains_key(path) {
            let mut errors = index.read_errors(self).clone();
            errors.remove(path);
            index.set_read_errors(self).to(errors);
        }
        if let Some(&f) = self.files.get(path) {
            if f.text(self) != text {
                f.set_text(self).to(text.to_owned());
            }
            return f;
        }
        let f = SourceFile::new(self, path.to_owned(), text.to_owned());
        self.files.insert(path.to_owned(), f);
        let index = FileIndex::get(self);
        let all = self.files.clone();
        index.set_by_path(self).to(all);
        f
    }

    /// Add the packages around `path` to the graph, once per directory. The files above `path` that
    /// the build reads are stamped first, so an edit made while it reads them is seen; the package
    /// files of what it adds are not, so the next check builds the graph again (#3433).
    fn cover(&mut self, path: &Path) {
        let dir = path.parent().unwrap_or(Path::new("")).to_owned();
        if !self.probed.insert(dir.clone()) {
            return;
        }
        let served = Settings::get(self).served_root(self).clone();
        for f in above(&dir, served.as_deref()) {
            self.stamped.entry(f).or_insert_with_key(|f| file_stamp(f));
        }
        let mut packages = PackageGraph::get(self).packages(self).clone();
        if nothing_new(&dir, served.as_deref(), &packages) {
            return;
        }
        let before = packages.len();
        for p in graph::build(path, served.as_deref()) {
            if !packages.iter().any(|q| q.root == p.root) {
                packages.push(p);
            }
        }
        if packages.len() != before {
            let fresh = package_modules(&packages[before..]);
            self.set_packages(packages, fresh);
            self.enter_found();
        }
    }

    /// The files the graph is built from: the `package.yag` and `yan.toml` of each directory above
    /// one the builder was asked about, the `package.yag` and `yan.lock` of each package, and the
    /// `package.yag` of each member a workspace root lists and of each source root its lock pins,
    /// found or not; beneath a served root, only those the confined reader may read.
    fn sources(&self, served: Option<&Path>) -> Vec<PathBuf> {
        let packages = PackageGraph::get(self).packages(self);
        let mut files: Vec<PathBuf> = self
            .probed
            .iter()
            .flat_map(|d| above(d, served))
            .chain(
                packages
                    .iter()
                    .flat_map(|p| [p.root.join("package.yag"), p.root.join("yan.lock")]),
            )
            .chain(
                packages
                    .iter()
                    .filter(|p| p.role == Role::Root)
                    .flat_map(|p| {
                        let members = p.manifest.members.iter().map(|m| p.root.join(m));
                        members.chain(p.pins.iter().cloned())
                    })
                    // Beneath a served root, the directory the builder reads, and none outside it.
                    .filter_map(|d| match served {
                        Some(root) => Some(lexical(&d)).filter(|d| d.starts_with(root)),
                        None => Some(d),
                    })
                    .map(|d| d.join("package.yag")),
            )
            .collect();
        files.sort();
        files.dedup();
        files
    }

    /// Build the graph again when one of the files it is built from has changed since the build
    /// read it, so an edit made during a session is seen (21.4), or when a package of it is
    /// refused: beneath a served root a `package.yag` or `yan.lock` the confined reader refused
    /// (RFC 0173 D1, R1414), so its E027 goes once the file is readable and a package the
    /// refusal hid joins the graph, and in an editor session a lock entry whose stored archive
    /// fails verification. The stamps are taken before the build reads the files, so an edit
    /// made while it reads them builds the graph again at the next check.
    fn rebuild_stale(&mut self) {
        let served = Settings::get(self).served_root(self).clone();
        let refused = PackageGraph::get(self)
            .packages(self)
            .iter()
            .any(|p| !p.refused.is_empty());
        let now: Vec<(PathBuf, Stamp)> = self
            .sources(served.as_deref())
            .into_iter()
            .map(|f| {
                let stamp = file_stamp(&f);
                (f, stamp)
            })
            .collect();
        if !refused && now.iter().all(|(f, s)| self.stamped.get(f) == Some(s)) {
            return;
        }
        self.rebuild(served.as_deref());
        self.stamped = now.into_iter().collect();
    }

    /// Build the graph again from the paths the session was asked about, in the order first asked,
    /// as a fresh session asked the same would build it: a workspace whose manifest is back takes
    /// in the ones inside it, a member its root lists again joins it, and a package its lock no
    /// longer pins leaves. A graph built the same as before is left as it is. Beneath a served
    /// root, a refused package the build no longer finds is kept with those of its refusals the
    /// confined reader still makes, as only a read the reader accepts ends a refusal (R1414); it
    /// stays in its workspace, or goes to the one that has taken in that workspace's root.
    fn rebuild(&mut self, served: Option<&Path>) {
        let old = PackageGraph::get(self).packages(self).clone();
        let mut packages: Vec<Package> = Vec::new();
        let mut probed = HashSet::new();
        for e in &self.entries {
            replay(e, served, &mut packages, &mut probed);
        }
        let kept: Vec<Package> = old
            .iter()
            .filter(|p| !packages.iter().any(|q| q.root == p.root))
            .filter_map(|p| {
                let still: Vec<_> = p
                    .refused
                    .iter()
                    .filter(|r| served.is_some_and(|s| still_refused(s, &r.file)))
                    .cloned()
                    .collect();
                let workspace = packages
                    .iter()
                    .find(|q| q.root == p.workspace)
                    .map_or_else(|| p.workspace.clone(), |q| q.workspace.clone());
                (!still.is_empty()).then(|| Package {
                    refused: still,
                    workspace,
                    ..p.clone()
                })
            })
            .collect();
        packages.extend(kept);
        self.probed = probed;
        if packages == old {
            return;
        }
        let fresh = package_modules(&packages)
            .into_iter()
            .filter(|f| !self.files.contains_key(f))
            .collect();
        self.set_packages(packages, fresh);
        self.enter_found();
    }

    /// Ask about `path` at each later refresh, after the paths asked about before it.
    fn enter(&mut self, path: &Path) {
        if self.entered.insert(path.to_owned()) {
            self.entries.push(path.to_owned());
        }
    }

    /// Ask about the `package.yag` of each package in the graph that no lock pins.
    fn enter_found(&mut self) {
        let found: Vec<PathBuf> = PackageGraph::get(self)
            .packages(self)
            .iter()
            .filter(|p| p.role != Role::Locked)
            .map(|p| p.root.join("package.yag"))
            .collect();
        for f in found {
            self.enter(&f);
        }
    }

    /// Set the graph to `packages` and read `fresh`, the modules it adds, so a sibling can be
    /// resolved by name.
    fn set_packages(&mut self, packages: Vec<Package>, fresh: Vec<PathBuf>) {
        use salsa::Setter;
        PackageGraph::get(self).set_packages(self).to(packages);
        for f in fresh {
            if let Err(e) = self.read(&f).map(|text| self.load(&f, &text))
                && Settings::get(self).served_root(self).is_some()
            {
                // Keep the refusal with the input so checking an importing module
                // can report why its sibling could not be loaded.
                self.set_read_error(f, e);
            }
        }
    }

    fn set_read_error(&mut self, path: PathBuf, error: String) {
        use salsa::Setter;
        let index = FileIndex::get(self);
        let mut errors = index.read_errors(self).clone();
        errors.insert(path, error);
        index.set_read_errors(self).to(errors);
    }

    /// The file at `path`, read from disk.
    pub fn open(&mut self, path: &Path) -> Result<SourceFile, String> {
        let text = self.read(path)?;
        Ok(self.file(path, &text))
    }

    /// The text of the file at `path`, beneath the served root when there is one.
    fn read(&self, path: &Path) -> Result<String, String> {
        match Settings::get(self).served_root(self) {
            Some(root) => yan_rt::beneath::read_source(root, path),
            None => std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display())),
        }
    }
}

/// Add to `packages` what a fresh session asked about `path` adds: the packages around it, then
/// those around each module of the packages that adds, each directory once.
fn replay(
    path: &Path,
    served: Option<&Path>,
    packages: &mut Vec<Package>,
    probed: &mut HashSet<PathBuf>,
) {
    let dir = path.parent().unwrap_or(Path::new(""));
    if !probed.insert(dir.to_owned()) || nothing_new(dir, served, packages) {
        return;
    }
    let before = packages.len();
    for p in graph::build(path, served) {
        if !packages.iter().any(|q| q.root == p.root) {
            packages.push(p);
        }
    }
    for m in package_modules(&packages[before..]) {
        replay(&m, served, packages, probed);
    }
}

/// The directories at and above `dir` that the graph builder looks in, as it looks for the
/// outermost `package.yag`, not leaving the served root.
fn ancestors<'a>(dir: &'a Path, served: Option<&'a Path>) -> impl Iterator<Item = &'a Path> {
    dir.ancestors()
        .take_while(move |d| served.is_none_or(|root| d.starts_with(root)))
}

/// `path` with `.` and `..` resolved without reading the filesystem. A path written from `.`
/// keeps that start while it stays beneath it, so it still lies under a served root of `.`; one
/// that climbs above it starts with `..` and is refused by the confined reads.
pub fn lexical(path: &Path) -> PathBuf {
    use std::path::Component;
    let mut out = PathBuf::new();
    let mut names = 0usize;
    for c in path.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir if names > 0 => {
                out.pop();
                names -= 1;
            }
            Component::Normal(_) => {
                out.push(c);
                names += 1;
            }
            c => out.push(c),
        }
    }
    let here = path.components().next() == Some(Component::CurDir);
    if here && !out.starts_with("..") {
        return Path::new(".").join(out.as_path()).components().collect();
    }
    out
}

/// The `package.yag` and `yan.toml` the graph builder reads at and above `dir`.
fn above(dir: &Path, served: Option<&Path>) -> Vec<PathBuf> {
    ancestors(dir, served)
        .flat_map(|d| [d.join("package.yag"), d.join("yan.toml")])
        .collect()
}

/// Whether a build from `dir` would add nothing to `packages`. It adds the workspace of the
/// outermost directory above `dir` that holds a `package.yag`, with that root's members and pins,
/// and the packages of the directories between, so it adds nothing when no directory there holds
/// one, or when that outermost one is known as a workspace root and each between is known. An
/// entry there of any kind, a link or one that cannot be read included, counts as one.
fn nothing_new(dir: &Path, served: Option<&Path>, packages: &[Package]) -> bool {
    let holding: Vec<&Path> = ancestors(dir, served)
        .filter(|d| std::fs::symlink_metadata(d.join("package.yag")).is_ok())
        .collect();
    let known = |d: &Path| packages.iter().find(|p| p.root == d);
    holding.last().is_none_or(|top| {
        known(top).is_some_and(|p| p.role == Role::Root && p.workspace == *top)
            && holding.iter().all(|d| known(d).is_some())
    })
}

/// Whether the confined reader beneath `served` still refuses `file`: a file that is gone, or that
/// it now reads, ends the refusal.
fn still_refused(served: &Path, file: &Path) -> bool {
    file.strip_prefix(served).is_ok_and(|rel| {
        yan_rt::beneath::read_file(served, rel)
            .is_err_and(|e| e.kind() != std::io::ErrorKind::NotFound)
    })
}

/// The modules of `packages` the database reads: those under `src/`, `ffi/` and `tests/`.
fn package_modules(packages: &[Package]) -> Vec<PathBuf> {
    packages
        .iter()
        .flat_map(|p| p.modules.iter())
        .filter(|m| {
            matches!(
                m.root,
                layout::Root::Src | layout::Root::Ffi | layout::Root::Tests
            )
        })
        .map(|m| m.file.clone())
        .collect()
}

/// A module's front end: parsed and, for Yan Agent and Yan, lowered to the HIR.
#[derive(Clone, Debug, PartialEq)]
pub enum Front {
    Yir(y::Module),
    /// The HIR and the front end's warnings.
    Hir(yan_hir::Module, Vec<Diagnostic>),
    /// Front-end errors.
    Stopped(Vec<Diagnostic>),
}

/// A module ready to check or run: parsed and, for Yan Agent and Yan, elaborated to Yan Core.
#[derive(Clone, Debug, PartialEq)]
pub enum Loaded {
    Ready(y::Module, TriviaTable, Vec<Diagnostic>),
    /// Front-end diagnostics that stop before the Yan Core checker, E017 among them (R649).
    Stopped(Vec<Diagnostic>),
}

pub fn has_error(diags: &[Diagnostic]) -> bool {
    diags.iter().any(|d| d.severity == Severity::Error)
}

/// The surface a file is written in, by extension.
pub fn surface(path: &Path) -> Option<yan_names::Surface> {
    match path.extension().and_then(|e| e.to_str()) {
        Some("yir") => Some(yan_names::Surface::Yir),
        Some("yag") => Some(yan_names::Surface::Yag),
        Some("yn") => Some(yan_names::Surface::Yn),
        _ => None,
    }
}

#[salsa::tracked(returns(ref))]
pub fn front(db: &dyn Db, file: SourceFile) -> Result<Front, String> {
    let path = file.path(db);
    let name = path.display().to_string();
    let src = file.text(db);
    Ok(match surface(path) {
        Some(yan_names::Surface::Yir) => match yan_core::parse(&name, src) {
            (Some(m), d) if d.is_empty() => Front::Yir(m),
            (_, d) => Front::Stopped(d),
        },
        Some(yan_names::Surface::Yag) => {
            let (m, diags) = yan_yag::parse(&name, src, Settings::get(db).strict(db));
            match m.filter(|_| !has_error(&diags)) {
                Some(m) => Front::Hir(m, diags),
                None => Front::Stopped(diags),
            }
        }
        Some(yan_names::Surface::Yn) => {
            let (m, diags) = yn_syntax(db, file).clone();
            if has_error(&diags) {
                return Ok(Front::Stopped(diags));
            }
            let packages = PackageGraph::get(db).packages(db);
            let placed = layout::locate(packages, path).filter(|l| l.root.is_package_code());
            let modules: Vec<String> = owner(packages, path)
                .map(|p| {
                    visible_modules(packages, p, path)
                        .into_iter()
                        .map(|(n, _)| n)
                        .collect()
                })
                .unwrap_or_default();
            let ctx = placed.map(|l| (l.module[..l.module.len() - 1].to_vec(), modules));
            let pkg = ctx
                .as_ref()
                .map(|(dir, modules)| yan_yn::PackageCtx { dir, modules });
            match yan_yn::lower_in(&name, src, &m, pkg.as_ref()) {
                Err(u) => Front::Stopped(unsupported(&name, src, &u.what, u.at, None, diags)),
                Ok((_, mut errs)) if has_error(&errs) => {
                    errs.extend(diags);
                    Front::Stopped(errs)
                }
                Ok((h, mut errs)) => {
                    errs.extend(diags);
                    Front::Hir(h, errs)
                }
            }
        }
        None => {
            let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
            return Err(format!("no front end for .{ext} files yet: {name}"));
        }
    })
}

/// [`front`] of `file` as it is elaborated and linked: the `main` of a program for platform
/// `freestanding` names the `abort` handler of its manifest (17.1, RFC 0251).
#[salsa::tracked(returns(ref))]
pub fn program_front(db: &dyn Db, file: SourceFile) -> Result<Front, String> {
    let mut f = front(db, file).clone()?;
    let packages = PackageGraph::get(db).packages(db);
    if let Front::Hir(h, _) = &mut f
        && let Some(p) = owner(packages, file.path(db))
    {
        yan_elab::bind_abort(h, &p.manifest);
    }
    Ok(f)
}

/// The doc index of a Yan Agent or Yan module (RFC 0120 D6): one record per doc position, read
/// once from the HIR and the syntax tree. None for Yan Core and for a module the front end
/// stopped on.
#[salsa::tracked(returns(ref))]
pub fn doc_index(db: &dyn Db, file: SourceFile) -> Option<docs::DocIndex> {
    let Ok(Front::Hir(m, _)) = front(db, file) else {
        return None;
    };
    let s = surface(file.path(db))?;
    let cst = match s {
        yan_names::Surface::Yn => yn_syntax(db, file).0.cst.clone(),
        _ => yan_yag::syntax(file.text(db)),
    };
    Some(docs::index(m, &cst, s))
}

/// A Yan file's syntax tree and parse diagnostics; tools read what was written from it, since
/// lowering fills in inferred `uses`.
#[salsa::tracked(returns(ref))]
pub fn yn_syntax(db: &dyn Db, file: SourceFile) -> (yan_yn::ast::Module, Vec<Diagnostic>) {
    yan_yn::parse(&file.path(db).display().to_string(), file.text(db))
}

#[salsa::tracked(returns(ref))]
pub fn load(db: &dyn Db, file: SourceFile) -> Result<Loaded, String> {
    load_ordered(db, file, false)
}

/// The program a run of a module executes, or the diagnostics that stop it.
pub enum Program<'db> {
    Ready(&'db y::Module),
    Stopped(&'db [Diagnostic]),
}

/// What a run of `file` executes (`yan run`, `yan build`, `yan profile`): of a module of a
/// package's unit, the unit's items seen from it as the root of its closure (RFC 0187 D3), and
/// otherwise, or when the unit has none for it (D4), [`load`]: its own closure elaborated.
pub fn program(db: &dyn Db, file: SourceFile) -> Result<Program<'_>, String> {
    if let Some(r) = unit::unit_program(db, file)
        .as_ref()
        .map_err(Clone::clone)?
    {
        return Ok(Program::Ready(&r.module));
    }
    Ok(match load(db, file).as_ref().map_err(Clone::clone)? {
        Loaded::Ready(m, _, _) => Program::Ready(m),
        Loaded::Stopped(d) => Program::Stopped(d),
    })
}

/// [`program`] for `yan build`, whose result has the `@export` functions of every module linked
/// with `file`, called or not (12.7); `None` when [`program`] has them all.
#[salsa::tracked(returns(ref))]
pub fn exporting(db: &dyn Db, file: SourceFile) -> Result<Option<Loaded>, String> {
    let exports = link::exports_of_others(db, file)?;
    match program_front(db, file).clone()? {
        Front::Hir(h, diags) if !exports.is_empty() => {
            elaborate(db, file, &h, diags, &exports).map(Some)
        }
        _ => Ok(None),
    }
}

/// [`program`] with its trivia, as [`load`] gives a module's (`yan test`).
pub fn program_loaded(db: &dyn Db, file: SourceFile) -> Result<&Loaded, String> {
    if let Some(l) = unit::unit_loaded(db, file).as_ref().map_err(Clone::clone)? {
        return Ok(l);
    }
    load(db, file).as_ref().map_err(Clone::clone)
}

/// [`load`] with the module's items reversed before elaborating, for checking law 4 (16.5).
/// Not cached.
pub fn load_reversed(db: &dyn Db, file: SourceFile) -> Result<Loaded, String> {
    load_ordered(db, file, true)
}

fn load_ordered(db: &dyn Db, file: SourceFile, reverse: bool) -> Result<Loaded, String> {
    // A module of a package whose `package.yag` or `yan.lock` the confined reader refused is not
    // checked without them (RFC 0173 D1, R1414): it stops with E027.
    let packages = PackageGraph::get(db).packages(db);
    if let Some(pkg) = owner(packages, file.path(db)) {
        let refused = graph::stopping_refusals(packages, pkg);
        if !refused.is_empty() {
            return Ok(Loaded::Stopped(refused));
        }
    }
    Ok(match program_front(db, file).clone()? {
        Front::Yir(mut m) => {
            if reverse {
                m.items.reverse();
            }
            // Hand-written Yan Core: a `@std` declaration is the std sources' (R1351).
            let name = file.path(db).display().to_string();
            let mut d = yan_elab::check_std_declarations(&name, &m);
            d.extend(yan_elab::check_yir_capabilities(&name, &m));
            d.extend(yan_elab::check_yir_names(&name, &m));
            // The std bodies its calls reach, as the elaborator links them for Yan Agent (#3968).
            let linked = yan_elab::std_bodies(&m);
            m.items.extend(linked);
            Loaded::Ready(m, TriviaTable::default(), d)
        }
        Front::Hir(mut h, diags) => {
            if reverse {
                h.items.reverse();
            }
            elaborate(db, file, &h, diags, &[])?
        }
        Front::Stopped(d) => Loaded::Stopped(d),
    })
}

/// Whether `path` is a `src/` module of a library package: one with a `lib` module and neither a
/// `main` module nor a `bin/` root (8.1, W834).
fn is_library(p: &Package, path: &std::path::Path) -> bool {
    use layout::Root;
    let has = |name: &str| {
        p.modules
            .iter()
            .any(|m| m.root == Root::Src && m.path == [name])
    };
    has("lib")
        && !has("main")
        && p.modules.iter().all(|m| m.root != Root::Bin)
        && p.modules
            .iter()
            .any(|m| m.root == Root::Src && m.file == path)
}

/// The shared IR to Yan Core, for both surfaces; `diags` are the front end's warnings. The
/// functions `exports`, each by its module and name, are in the result though nothing names them.
fn elaborate(
    db: &dyn Db,
    file: SourceFile,
    m: &yan_hir::Module,
    diags: Vec<Diagnostic>,
    exports: &[(String, String)],
) -> Result<Loaded, String> {
    let path = file.path(db);
    let settings = Settings::get(db);
    let packages = PackageGraph::get(db).packages(db);
    let own = module_options(db, path);
    let opts = yan_elab::Options {
        strict: own.strict,
        release: settings.release(db),
        prove: settings.prove(db),
        yn: own.yn,
        ffi: own.ffi,
        untrusted: settings.untrusted(db),
        tools: settings.tools(db),
        library: own.library,
    };
    let name = path.display().to_string();
    package_env(db, file, |env, modules| {
        let elaborated: Result<Result<_, Vec<Diagnostic>>, String> = yan_elab::with_served_root(
            settings.served_root(db).as_deref(),
            || {
                yan_elab::with_analysis(settings.analysis(db), || {
                    let run = |added: &yan_elab::UnitNames| -> Result<Result<_, Vec<Diagnostic>>, String> {
                        let linking = env.map(|env| yan_elab::link_pkg_with(m, env, added, exports));
                        // A module that needs an item, impl or alias of one the front end stopped
                        // on, directly or through an item it copies, stops with that module's
                        // errors, not with follow-on errors at its uses (#2785).
                        if let Some(l) = &linking {
                            let stopped = unread_errors(db, &l.unread, modules)?;
                            if !stopped.is_empty() {
                                return Ok(Err(stopped));
                            }
                        }
                        let found = linking.as_ref().map(yan_elab::Linking::added);
                        let elaborated = yan_elab::elaborate_linking(
                            &name,
                            file.text(db),
                            m,
                            linking,
                            opts,
                            package_manifest(packages, path),
                        );
                        Ok(Ok((
                            elaborated,
                            found.map(|f| f.take()).unwrap_or_default(),
                        )))
                    };
                    // A name an attribute application of a copied module adds, which its items
                    // write bare, is one of that module's names, as in its own closure (D2).
                    let first = run(&Default::default())?;
                    let added = first.as_ref().map(|(_, a)| a.clone()).unwrap_or_default();
                    let last = if added.is_empty() {
                        first
                    } else {
                        run(&added)?
                    };
                    Ok(last.map(|(elaborated, _)| elaborated))
                })
            },
        );
        let elaborated = match elaborated? {
            Ok(e) => e,
            Err(stopped) => return Ok(Loaded::Stopped(stopped)),
        };
        Ok(match elaborated {
            Err(u) => Loaded::Stopped(unsupported(
                &name,
                file.text(db),
                &u.what,
                u.at,
                u.code,
                diags,
            )),
            Ok((y, table, errs)) => {
                // An error in a copied item stops its own module, whose check reports it, not
                // this one (RFC 0187 D2).
                let stop = errs
                    .iter()
                    .any(|x| x.severity == Severity::Error && !x.span.is_pulled());
                let files = module_files(db, file);
                let index = FileIndex::get(db).by_path(db);
                let reaches = |f: &Path| {
                    index
                        .get(f)
                        .is_some_and(|&home| linked_modules(db, home).contains(&file))
                };
                // The build reports the unread module's errors, the cause (#3862).
                let mut errs: Vec<_> = errs
                    .into_iter()
                    .filter(|x| !x.follow_on)
                    .filter_map(|x| unlink_copied(db, x, &files, reaches))
                    .collect();
                errs.iter_mut().for_each(|x| place_labels(x, &files));
                errs.extend(diags);
                errs.extend(doc_lints(db, file, m)?);
                if stop {
                    Loaded::Stopped(errs)
                } else {
                    Loaded::Ready(y, table, errs)
                }
            }
        })
    })
}

/// The doc lints of the module `m` of `file` (R1319, W861).
fn doc_lints(
    db: &dyn Db,
    file: SourceFile,
    m: &yan_hir::Module,
) -> Result<Vec<Diagnostic>, String> {
    let path = file.path(db);
    let (Some(sf), Some(index)) = (surface(path), doc_index(db, file)) else {
        return Ok(Vec::new());
    };
    let sub_item_lint = match owner(PackageGraph::get(db).packages(db), path) {
        Some(p) => p.sub_item_lint,
        None => lone_sub_item_lint(path, Settings::get(db).served_root(db).as_deref())?,
    };
    Ok(docs::lint(
        &path.display().to_string(),
        index,
        m,
        sf,
        sub_item_lint,
    ))
}

/// The front-end errors of the modules in `unread`, by dotted path, in order; a module whose file
/// could not be read is a tool failure.
fn unread_errors(
    db: &dyn Db,
    unread: &[String],
    modules: &[(String, PathBuf)],
) -> Result<Vec<Diagnostic>, String> {
    let mut errors = Vec::new();
    for used in unread {
        let Some((_, f)) = modules.iter().find(|(n, _)| n == used) else {
            continue;
        };
        if let Some(error) = FileIndex::get(db).read_errors(db).get(f) {
            return Err(error.clone());
        }
        if let Some(sf) = FileIndex::get(db).by_path(db).get(f)
            && let Ok(Front::Stopped(d)) = front(db, *sf)
        {
            errors.extend(d.iter().cloned());
        }
    }
    Ok(errors)
}

/// The package `file` is a module of, as the linker sees it: its sibling and dependency modules,
/// each loaded through the front end, with the files they stand for; `None` outside a package.
fn package_env<R>(
    db: &dyn Db,
    file: SourceFile,
    f: impl FnOnce(Option<&yan_elab::PackageEnv>, &[(String, PathBuf)]) -> R,
) -> R {
    package_env_in(db, file, false, f)
}

/// [`package_env`], as the root of the unit of `file`'s package (RFC 0187 D3) when `unit`.
fn package_env_in<R>(
    db: &dyn Db,
    file: SourceFile,
    unit: bool,
    f: impl FnOnce(Option<&yan_elab::PackageEnv>, &[(String, PathBuf)]) -> R,
) -> R {
    let path = file.path(db);
    let packages = PackageGraph::get(db).packages(db);
    let pkg = owner(packages, path);
    let modules = pkg
        .map(|p| visible_modules(packages, p, path))
        .unwrap_or_default();
    let deps = pkg
        .map(|p| dependency_packages(packages, p, path))
        .unwrap_or_default();
    let sees = pkg
        .map(|p| dependency_sees(packages, &p.workspace, &deps))
        .unwrap_or_default();
    let index = FileIndex::get(db).by_path(db);
    let sibling = |dotted: &str| {
        let (_, f) = modules.iter().find(|(n, _)| n == dotted)?;
        let sf = *index.get(f)?;
        match program_front(db, sf) {
            Ok(Front::Hir(h, _)) => Some(h.clone()),
            _ => None,
        }
    };
    let own = layout::locate(packages, path)
        .filter(|l| l.root.is_package_code())
        .map(|l| {
            if unit {
                yan_elab::UNIT.to_owned()
            } else {
                l.module.join(".")
            }
        });
    let env = own.map(|this| yan_elab::PackageEnv {
        this,
        modules: modules.iter().map(|(n, _)| n.clone()).collect(),
        options: modules
            .iter()
            .map(|(n, f)| (n.clone(), module_options(db, f)))
            .collect(),
        deps: deps
            .iter()
            .zip(sees)
            .map(|((local, dep), sees)| yan_elab::DepScope {
                local: local.clone(),
                modules: source_modules(dep)
                    .into_iter()
                    .map(|(rel, _)| rel)
                    .collect(),
                sees,
                libraries: pkg
                    .map_or_else(Vec::new, |p| dep_libraries::of(packages, &p.workspace, dep)),
            })
            .collect(),
        load: &sibling,
    });
    f(env.as_ref(), &modules)
}

/// The options the module at `path` has as its own: its surface, its package's `ffi/` directory
/// and kind, and `--strict` (RFC 0187 D2).
fn module_options(db: &dyn Db, path: &Path) -> yan_elab::ModuleOptions {
    let yn = surface(path) == Some(yan_names::Surface::Yn);
    let pkg = owner(PackageGraph::get(db).packages(db), path);
    yan_elab::ModuleOptions {
        yn,
        // Yan has no lenient reader (14.4).
        strict: yn || Settings::get(db).strict(db),
        ffi: pkg.map_or_else(
            || foreign::lone_ffi(path),
            |p| foreign::in_ffi_dir(&p.root, path),
        ),
        library: pkg.is_some_and(|p| is_library(p, path)),
    }
}

/// The other modules `file` names, directly or through each other, in its own package or another,
/// so a build of `file` reports their errors. Each is judged by its own check, under its own
/// package's manifest and ceilings (RFC 0084 D12 step 3): a linked module with errors stops the
/// build (#2785).
pub fn named_modules(db: &dyn Db, file: SourceFile) -> Vec<SourceFile> {
    linked_modules(db, file).iter().skip(1).copied().collect()
}

/// The modules `file` can name, by dotted path, with the file of each: the paths in a trace through
/// an item copied from another module.
pub fn module_files(db: &dyn Db, file: SourceFile) -> Vec<(String, PathBuf)> {
    let packages = PackageGraph::get(db).packages(db);
    let path = file.path(db);
    owner(packages, path).map_or_else(Vec::new, |p| visible_modules(packages, p, path))
}

/// The file of the module that defines `item` (a dotted path), the longest module that prefixes it.
pub fn file_of_item<'a>(files: &'a [(String, PathBuf)], item: &str) -> Option<&'a Path> {
    files
        .iter()
        .filter(|(m, _)| {
            item.strip_prefix(m.as_str())
                .is_some_and(|r| r.starts_with('.'))
        })
        .max_by_key(|(m, _)| m.len())
        .map(|(_, f)| f.as_path())
}

/// The name of the package that `source` is of.
pub fn package_name(db: &dyn Db, source: &Path) -> Option<String> {
    owner(PackageGraph::get(db).packages(db), source)?
        .name
        .clone()
}

/// Whether the program at `source` has the profile `embedded` (17.1).
pub fn embedded(db: &dyn Db, source: &Path) -> bool {
    graph::embedded(PackageGraph::get(db).packages(db), source)
}

/// The path under which a release build of `source` records `file` (19.5): relative to the package
/// of `source`, after the package's name in another package, and the bare file name outside any. It
/// does not depend on where the sources lie.
pub fn recorded_path(db: &dyn Db, source: &Path, file: &Path) -> PathBuf {
    let packages = PackageGraph::get(db).packages(db);
    let bare = || PathBuf::from(file.file_name().unwrap_or(file.as_os_str()));
    let Some(p) = owner(packages, file) else {
        return bare();
    };
    let within = file
        .strip_prefix(&p.root)
        .map_or_else(|_| bare(), Into::into);
    match (&p.name, owner(packages, source)) {
        (_, Some(of)) if of.root == p.root => within,
        (Some(name), _) => Path::new(name).join(within),
        (None, _) => within,
    }
}

/// `file` and every module of any package its link copies from or names, directly or through
/// each other: a module holding an impl of a linked type counts though nothing names it.
#[salsa::tracked(returns(ref))]
pub(crate) fn linked_modules(db: &dyn Db, file: SourceFile) -> Vec<SourceFile> {
    let mut seen: Vec<SourceFile> = vec![file];
    let mut work = vec![file];
    while let Some(f) = work.pop() {
        for &sf in link_reads(db, f) {
            if !seen.contains(&sf) {
                seen.push(sf);
                work.push(sf);
            }
        }
    }
    seen
}

/// The modules a link of `file` alone reads ([`yan_elab::linked`]), as files: one link per module
/// however many closures reach it (#2422).
#[salsa::tracked(returns(ref))]
fn link_reads(db: &dyn Db, file: SourceFile) -> Vec<SourceFile> {
    let Ok(Front::Hir(h, _)) = program_front(db, file) else {
        return Vec::new();
    };
    let index = FileIndex::get(db).by_path(db);
    package_env(db, file, |env, modules| {
        let Some(env) = env else {
            return Vec::new();
        };
        yan_elab::linked(h, env)
            .iter()
            .filter_map(|used| modules.iter().find(|(n, _)| n == used))
            .filter_map(|(_, p)| index.get(p).copied())
            .collect()
    })
}

/// The names of the items the link of `file`, as its own root, copies in ([`yan_elab::copied`]).
#[salsa::tracked(returns(ref))]
fn copied_items(db: &dyn Db, file: SourceFile) -> Vec<String> {
    let Ok(Front::Hir(h, _)) = program_front(db, file) else {
        return Vec::new();
    };
    package_env(db, file, |env, _| {
        env.map_or_else(Vec::new, |env| yan_elab::copied(h, env))
    })
}

/// The modules of the package's `src/` root as (dotted path, file).
fn source_modules(p: &Package) -> Vec<(String, PathBuf)> {
    p.modules
        .iter()
        .filter(|m| m.root == Root::Src)
        .map(|m| (m.path.join("."), m.file.clone()))
        .collect()
}

/// The modules of the package's `ffi/` root as (dotted path, file): `ffi.c` for `ffi/c.yn`.
fn ffi_modules(p: &Package) -> Vec<(String, PathBuf)> {
    p.modules
        .iter()
        .filter(|m| m.root == Root::Ffi)
        .map(|m| (m.path.join("."), m.file.clone()))
        .collect()
}

/// The dependencies `pkg` reaches by local name from the file at `path`, each with its modules
/// as (path relative to its own root, file). Dev dependencies are visible outside `src/` only
/// (R636). A dependency the lock does not resolve to a package on disk is absent.
fn dependency_scopes(
    packages: &[Package],
    pkg: &Package,
    path: &Path,
) -> Vec<(String, Vec<(String, PathBuf)>)> {
    dependency_packages(packages, pkg, path)
        .into_iter()
        .map(|(local, dep)| (local, source_modules(dep)))
        .collect()
}

/// [`dependency_scopes`], with the package of each dependency.
fn dependency_packages<'a>(
    packages: &'a [Package],
    pkg: &'a Package,
    path: &Path,
) -> Vec<(String, &'a Package)> {
    let root = layout::locate(packages, path).map(|l| l.root);
    let in_src = root.is_none_or(|r| r == Root::Src);
    let mut out: Vec<(String, &Package)> = Vec::new();
    // A black-box file sees its own package exactly as a dependent does (D8).
    if root.is_some_and(Root::is_black_box)
        && let Some(local) = pkg.name.as_deref().and_then(|n| n.rsplit('/').next())
    {
        out.push((local.to_owned(), pkg));
    }
    for (d, found) in dependency_roots(packages, pkg) {
        let wanted = match d.kind {
            yan_elab::DepKind::Normal => true,
            yan_elab::DepKind::Dev => !in_src && root != Some(Root::Examples),
            yan_elab::DepKind::Tool => false,
        };
        if let Some(dep) = found.filter(|_| wanted)
            && !out.iter().any(|(l, _)| *l == d.local)
        {
            out.push((d.local.clone(), dep));
        }
    }
    out
}

/// For each of `deps`, the local names of the others that its package depends on, directly or
/// through other packages, by the pins of the workspace at `ws` that reached them.
fn dependency_sees(
    packages: &[Package],
    ws: &Path,
    deps: &[(String, &Package)],
) -> Vec<Vec<String>> {
    deps.iter()
        .map(|(_, p)| {
            let mut reached: HashSet<&Path> = HashSet::new();
            let mut work = vec![*p];
            while let Some(q) = work.pop() {
                for (d, found) in dependency_roots_in(packages, ws, q) {
                    if let Some(r) = found.filter(|_| d.kind == yan_elab::DepKind::Normal)
                        && reached.insert(&r.root)
                    {
                        work.push(r);
                    }
                }
            }
            deps.iter()
                .filter(|(_, o)| o.root != p.root && reached.contains(o.root.as_path()))
                .map(|(l, _)| l.clone())
                .collect()
        })
        .collect()
}

/// Every module the file at `path` can name: its package's own, and each dependency's under the
/// dependency's local name (`http` for its `lib`, `http.client` for its `client`).
fn visible_modules(packages: &[Package], pkg: &Package, path: &Path) -> Vec<(String, PathBuf)> {
    let root = layout::locate(packages, path).map(|l| l.root);
    // A black-box file reaches the package only through its local name (D8). Its own code also
    // names the package's `ffi` modules, as `ffi.c` (R1064); a dependent never does.
    let mut all = if root.is_some_and(Root::is_black_box) {
        Vec::new()
    } else {
        let mut own = source_modules(pkg);
        own.extend(ffi_modules(pkg));
        own
    };
    if root == Some(Root::Tests) {
        all.extend(
            pkg.modules
                .iter()
                .filter(|m| m.root == Root::Tests)
                .map(|m| (m.path.join("."), m.file.clone())),
        );
    }
    for (local, mods) in dependency_scopes(packages, pkg, path) {
        all.extend(mods.into_iter().map(|(rel, f)| {
            let global = if rel == "lib" {
                local.clone()
            } else {
                format!("{local}.{rel}")
            };
            (global, f)
        }));
    }
    all
}

/// W861 for a script outside any package: the nearest `yan.toml` above it (R848). Kept as a
/// directory walk because the `yan.toml` of a lone script belongs to no package in the graph.
fn lone_sub_item_lint(path: &Path, served: Option<&Path>) -> Result<bool, String> {
    let Some(dir) = path.parent() else {
        return Ok(false);
    };
    for dir in dir
        .ancestors()
        .take_while(|d| served.is_none_or(|root| d.starts_with(root)))
    {
        let config = dir.join("yan.toml");
        let text = if let Some(root) = served {
            let rel = config.strip_prefix(root).map_err(|e| e.to_string())?;
            match yan_rt::beneath::read_file(root, rel) {
                Ok(text) => text,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
                Err(e) => return Err(format!("{}: {e}", config.display())),
            }
        } else if config.is_file() {
            std::fs::read_to_string(config).unwrap_or_default()
        } else {
            continue;
        };
        return Ok(text
            .parse::<toml::Table>()
            .ok()
            .and_then(|t| t.get("lint")?.get("missing-sub-item-docs")?.as_bool())
            .unwrap_or(false));
    }
    Ok(false)
}

/// The edition (20.4) `file` is written in: its package's, else the one a script-form manifest in
/// the file names; `None` when no manifest names one, which is the edition in progress.
pub fn edition(db: &dyn Db, file: SourceFile) -> Option<String> {
    let packages = PackageGraph::get(db).packages(db);
    if let Some(m) = package_manifest(packages, file.path(db)) {
        return m.edition;
    }
    match front(db, file) {
        Ok(Front::Hir(h, _)) => yan_elab::manifest(h).and_then(|m| m.edition),
        _ => None,
    }
}

/// The manifest of the package that owns `path` (19.1). A `package.yag` itself carries its own.
fn package_manifest(packages: &[Package], path: &Path) -> Option<yan_elab::Manifest> {
    if path.file_name().is_some_and(|n| n == "package.yag") {
        return None;
    }
    let pkg = owner(packages, path)?;
    let mut manifest = pkg.manifest.clone();
    manifest.ffi_unconsented = !consented(packages, pkg);
    Some(manifest)
}

/// Whether the module that holds the copied item `x` is in, `x` put back on its file, stopped with
/// an error in that item: its own report is then the one diagnostic of the cause, and the copy's
/// is not reported again from the root (RFC 0187 D2, #3858).
fn home_reports(db: &dyn Db, x: &Diagnostic, files: &[(String, PathBuf)]) -> bool {
    let Some((module, f)) = files
        .iter()
        .filter(|(m, _)| {
            x.item
                .strip_prefix(m.as_str())
                .is_some_and(|r| r.starts_with('.'))
        })
        .max_by_key(|(m, _)| m.len())
    else {
        return false;
    };
    stopped_in(db, f, &own_item(&x.item, module))
}

/// Whether the module whose file is `f` stopped with an error in its item `item`: its own report
/// is then the one diagnostic of the cause, and a copy's are not reported from a root (#3858).
fn stopped_in(db: &dyn Db, f: &Path, item: &str) -> bool {
    let Some(&home) = FileIndex::get(db).by_path(db).get(f) else {
        return false;
    };
    matches!(load(db, home), Ok(Loaded::Stopped(errs))
        if errs.iter().any(|e| e.severity == Severity::Error && e.item == item))
}

/// The name `module` gives the copied item `item`: without the module, which names its own types
/// unqualified, so a copied `From[Oops]` impl's function is `i64__from_conv.Oops` here and
/// `i64__from_Oops` there (#3882).
fn own_item(item: &str, module: &str) -> String {
    item.strip_prefix(module)
        .and_then(|r| r.strip_prefix('.'))
        .unwrap_or(item)
        .replace(&format!("{module}."), "")
}

/// A diagnostic of an item copied from a module this one names, put back on that module's file and
/// lines. The item is named `<this module>.<module>.<item>`; a module that cannot be found keeps the
/// diagnostic here, at line 1, saying so.
fn unlink_pulled(mut x: Diagnostic, module: &str, files: &[(String, PathBuf)]) -> Diagnostic {
    if !x.span.is_pulled() {
        return x;
    }
    x.quote.clear();
    let item = x
        .item
        .strip_prefix(&format!("{module}."))
        .unwrap_or(&x.item);
    match file_of_item(files, item) {
        Some(f) => {
            x.file = f.display().to_string();
            x.item = item.to_owned();
            x.span = x.span.unlinked();
            for l in &mut x.labels {
                l.span = l.span.unlinked();
            }
        }
        None => {
            x.span = Span {
                line: 1,
                col: 1,
                end_line: 1,
                end_col: 1,
            };
            x.message = yan_diag::message("db.in_named_module", &[("message", &x.message)]);
        }
    }
    x
}

/// A diagnostic the elaborator found in an item copied from the module of this package that
/// `x.module` names, put back on that module's file and lines and named as that module names its
/// own items, unqualified, so it is the one its own module reports (RFC 0187 D2). Its fixes edit
/// that file, whose own check offers them. `None` when that module's own check is the one report
/// of the copy: it `reaches` this module, so it names this module's items qualified where the copy
/// has them bare (#3459), or it stopped with an error in the item (#3858). Neither asks for this
/// module's load. One the elaborator could not place stays here, at line 1, saying so.
fn unlink_copied(
    db: &dyn Db,
    mut x: Diagnostic,
    files: &[(String, PathBuf)],
    reaches: impl Fn(&Path) -> bool,
) -> Option<Diagnostic> {
    if !x.span.is_pulled() {
        return Some(x);
    }
    let module = std::mem::take(&mut x.module);
    let Some((_, f)) = files.iter().find(|(m, _)| *m == module) else {
        return Some(unlink_pulled(x, "", &[]));
    };
    let item = own_item(&x.item, &module);
    if reaches(f) || stopped_in(db, f, &item) {
        return None;
    }
    let here = std::mem::replace(&mut x.file, f.display().to_string());
    // A label at an item of this module is in this module's file.
    for l in x
        .labels
        .iter_mut()
        .filter(|l| !l.span.is_pulled() && l.file.is_empty())
    {
        l.file = here.clone();
    }
    x.item = item;
    x.message = unqualified(&x.message, &module);
    x.notes = x.notes.iter().map(|n| unqualified(n, &module)).collect();
    for c in &mut x.children {
        c.text = unqualified(&c.text, &module);
    }
    for l in &mut x.labels {
        l.text = unqualified(&l.text, &module);
    }
    x.span = x.span.unlinked();
    x.quote.clear();
    x.fixes.clear();
    Some(x)
}

/// `text` with each `module.` that starts a name taken off, as `module` writes its own names.
fn unqualified(text: &str, module: &str) -> String {
    let prefix = format!("{module}.");
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(k) = rest.find(&prefix) {
        let starts = rest[..k]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '.'));
        let named = rest[k + prefix.len()..]
            .chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_');
        out.push_str(&rest[..k]);
        if !(starts && named) {
            out.push_str(&prefix);
        }
        rest = &rest[k + prefix.len()..];
    }
    out.push_str(rest);
    out
}

/// Each label of `x` at an item copied from another module, put on that module's file and lines;
/// `file` is set when that is not `x`'s own file. A copied label whose module has no file here has
/// no position to show and is dropped (R290).
fn place_labels(x: &mut Diagnostic, files: &[(String, PathBuf)]) {
    let own = x.file.clone();
    x.labels.retain_mut(|l| {
        if !l.span.is_pulled() {
            return true;
        }
        let Some((_, f)) = files.iter().find(|(m, _)| *m == l.module) else {
            return false;
        };
        let f = f.display().to_string();
        l.span = l.span.unlinked();
        l.file = if f == own { String::new() } else { f };
        l.module.clear();
        true
    });
}

/// Every diagnostic of the module: the front end's, the elaborator's and the Yan Core checker's.
/// A module of a package's unit has those the unit finds on its own items (RFC 0187 D3), and
/// otherwise, or when the unit stops (D4), its own closure's: the same either way (D2).
#[salsa::tracked(returns(ref))]
pub fn diagnostics(db: &dyn Db, file: SourceFile) -> Result<Vec<Diagnostic>, String> {
    if let Some(d) = unit::file_diagnostics(db, file)? {
        return Ok(d);
    }
    module_diagnostics(db, file).clone()
}

/// [`diagnostics`] of the module elaborated as the root of its own closure.
#[salsa::tracked(returns(ref))]
pub fn module_diagnostics(db: &dyn Db, file: SourceFile) -> Result<Vec<Diagnostic>, String> {
    Ok(match load(db, file).clone()? {
        Loaded::Ready(m, trivia, mut d) => {
            let path = file.path(db).display().to_string();
            let module = m.path.join(".");
            let files = module_files(db, file);
            let release = Settings::get(db).release(db);
            let packages = PackageGraph::get(db).packages(db);
            let build = yan_check::Build {
                release,
                freestanding: graph::freestanding(packages, file.path(db)),
                no_abort: graph::no_abort(packages, file.path(db)),
            };
            let mut checked = yan_check::check_build(&path, file.text(db), &m, build, &d);
            written_names(&m, &trivia, &mut checked);
            for x in checked {
                let pulled = x.span.is_pulled();
                let mut x = unlink_pulled(x, &module, &files);
                if pulled && home_reports(db, &x, &files) {
                    continue;
                }
                place_labels(&mut x, &files);
                d.push(x);
            }
            one_cause(&mut d);
            d
        }
        Loaded::Stopped(d) => d,
    })
}

/// The Yan Core checker names a local by its Yan Core name. A local elaboration names otherwise
/// than it was written, one spelled like a variant (#4492), takes its written name back from the
/// name table (R519), where a diagnostic of `ds` names it as a whole word. Elaboration gives no
/// two items of `m` one such name.
pub(crate) fn written_names(m: &y::Module, table: &TriviaTable, ds: &mut [Diagnostic]) {
    if ds.is_empty() {
        return;
    }
    // Elaboration hashed this module to key its trivia, so hashing it again succeeds.
    let Ok(hashes) = yan_core::hash::hash_module(m) else {
        return;
    };
    let mut map: HashMap<String, String> = HashMap::new();
    for h in &hashes {
        let key = h.identity.to_string();
        for (k, n) in h.names.iter().enumerate() {
            if let Some(w) = table.name(&key, k).filter(|w| w != n) {
                map.insert(n.clone(), w.to_owned());
            }
        }
    }
    if map.is_empty() {
        return;
    }
    let fix = |t: &mut String| *t = written_words(t, &map);
    for d in ds {
        fix(&mut d.message);
        d.notes.iter_mut().for_each(fix);
        d.labels.iter_mut().for_each(|l| fix(&mut l.text));
        d.children.iter_mut().for_each(|c| fix(&mut c.text));
    }
}

/// `t` with each whole word that `map` keys replaced by its value; a word is a run of ASCII
/// letters, digits and `_`.
fn written_words(t: &str, map: &HashMap<String, String>) -> String {
    let mut out = String::with_capacity(t.len());
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String| {
        out.push_str(map.get(word.as_str()).map_or(word.as_str(), String::as_str));
        word.clear();
    };
    for c in t.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
        } else {
            flush(&mut word, &mut out);
            out.push(c);
        }
    }
    flush(&mut word, &mut out);
    out
}

/// One cause, one diagnostic: an unconsumed `@linear` binding is E412, not also W812.
fn one_cause(d: &mut Vec<Diagnostic>) {
    let unconsumed: Vec<_> = d
        .iter()
        .filter(|x| x.code == "E412")
        .map(|x| (x.span.line, x.span.col))
        .collect();
    d.retain(|x| !(x.code == "W812" && unconsumed.contains(&(x.span.line, x.span.col))));
}

/// E017 for a construct a later stage, such as native lowering, cannot handle yet: the record
/// at `at` in `file`, whose text is `src`; at line 1 when no span is known (R649).
pub fn unsupported_record(file: &str, src: &str, what: &str, at: Option<Span>) -> Diagnostic {
    refusal_record(file, src, what, at, None)
}

/// [`unsupported_record`] for a refusal with its own `code`, `what` its whole message, such as
/// native lowering's E275 (R772); E017 when `code` is `None`.
pub fn refusal_record(
    file: &str,
    src: &str,
    what: &str,
    at: Option<Span>,
    code: Option<&'static str>,
) -> Diagnostic {
    let mut d = unsupported(file, src, what, at, code, Vec::new());
    d.pop().expect("one record")
}

/// E017 for a construct found where lowering cannot go on with the next item, such as a type
/// declaration other items depend on; at line 1 when no span is known (R649).
fn unsupported(
    file: &str,
    src: &str,
    what: &str,
    at: Option<Span>,
    code: Option<&'static str>,
    mut diags: Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    let at = at.unwrap_or(Span {
        line: 1,
        col: 1,
        end_line: 1,
        end_col: 1,
    });
    let quote = src
        .lines()
        .nth(at.line.saturating_sub(1) as usize)
        .and_then(|l| {
            let to = if at.end_line == at.line {
                at.end_col as usize
            } else {
                l.len() + 1
            };
            l.get(at.col.saturating_sub(1) as usize..to.saturating_sub(1))
        })
        .unwrap_or("");
    let (code, message) = match code {
        Some(code) => (code, what.to_owned()),
        None => ("E017", yan_elab::unsupported_message(what)),
    };
    diags.push(Diagnostic::error(code, file, at, quote, message));
    diags
}

/// The item hashes (3.6) of a module that elaborates.
#[salsa::tracked(returns(ref))]
pub fn hashes(db: &dyn Db, file: SourceFile) -> Result<Option<Vec<Hashed>>, String> {
    match load(db, file) {
        Ok(Loaded::Ready(m, _, _)) => yan_core::hash::hash_module(m)
            .map(Some)
            .map_err(|e| e.to_string()),
        _ => Ok(None),
    }
}

/// The module's items, in item order. Each is keyed by its salted hash (3.6) when the module
/// elaborates, and otherwise, while it has errors, by the BLAKE3 hash of its written text.
#[salsa::tracked(returns(ref))]
pub fn items<'db>(db: &'db dyn Db, file: SourceFile) -> Result<Vec<Item<'db>>, String> {
    if let Some(hs) = hashes(db, file).as_ref().map_err(Clone::clone)? {
        return Ok(hs
            .iter()
            .map(|h| Item::new(db, file, h.key.clone(), h.salted.to_string()))
            .collect());
    }
    let Ok(Front::Hir(m, _)) = front(db, file) else {
        return Ok(Vec::new());
    };
    let lines: Vec<&str> = file.text(db).lines().collect();
    Ok(m.items
        .iter()
        .map(|it| {
            let from = (it.span.line as usize).saturating_sub(1).min(lines.len());
            let to = (it.span.end_line as usize).clamp(from, lines.len());
            let text = lines[from..to].join("\n");
            let hash = format!("b3:{}", blake3::hash(text.as_bytes()).to_hex());
            Item::new(db, file, it.kind.name().to_owned(), hash)
        })
        .collect())
}

/// The diagnostics reported in one item.
#[salsa::tracked(returns(ref))]
pub fn item_diagnostics<'db>(db: &'db dyn Db, item: Item<'db>) -> Vec<Diagnostic> {
    diagnostics(db, item.file(db))
        .iter()
        .flatten()
        .filter(|d| d.item == *item.key(db))
        .cloned()
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str =
        "def f(x: int) -> int:\n    return x + 1\n\n\ndef g() -> int:\n    return f(1)\n";

    /// A build adds nothing where no directory above holds a `package.yag`, or where the outermost
    /// is known as a workspace root and each one between is known; an unknown manifest, or a
    /// link, in between, or an outermost known only as a member, needs the build.
    #[cfg(unix)]
    #[test]
    fn a_directory_is_built_from_only_while_a_manifest_above_it_is_unknown() {
        let temp = tempfile::tempdir().unwrap();
        let top = temp.path().join("w");
        let member = top.join("a/src");
        std::fs::create_dir_all(&member).unwrap();
        assert!(nothing_new(&member, Some(&top), &[]));
        std::fs::write(top.join("package.yag"), "").unwrap();
        std::fs::write(top.join("a/package.yag"), "").unwrap();
        let package = |root: &Path, role| Package {
            name: None,
            role,
            root: root.to_owned(),
            workspace: top.clone(),
            manifest: Default::default(),
            foreign: Default::default(),
            layout: Vec::new(),
            modules: Vec::new(),
            deps: Default::default(),
            dev_deps: Default::default(),
            tools: Default::default(),
            sub_item_lint: false,
            refused: Vec::new(),
            pins: Vec::new(),
        };
        let known = [
            package(&top, Role::Root),
            package(&top.join("a"), Role::Member),
        ];
        assert!(!nothing_new(&member, Some(&top), &known[..1]));
        assert!(nothing_new(&member, Some(&top), &known));
        let as_member = [
            package(&top, Role::Member),
            package(&top.join("a"), Role::Member),
        ];
        assert!(!nothing_new(&member, Some(&top), &as_member));
        std::fs::create_dir_all(top.join("a/x/src")).unwrap();
        std::os::unix::fs::symlink(temp.path().join("gone"), top.join("a/x/package.yag")).unwrap();
        assert!(!nothing_new(&top.join("a/x/src"), Some(&top), &known));
    }

    #[cfg(unix)]
    #[test]
    fn confined_open_checks_every_source_path_component() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir(&root).unwrap();
        let local = root.join("local.yag");
        std::fs::write(&local, SRC).unwrap();
        std::fs::write(temp.path().join("m.yag"), SRC).unwrap();
        std::os::unix::fs::symlink(temp.path(), root.join("linked")).unwrap();

        let mut db = Database::new(false, false).confined(&root);
        assert!(db.open(&root.join("linked/m.yag")).is_err());
        assert!(db.open(&temp.path().join("m.yag")).is_err());
        let f = db.open(&local).unwrap();
        assert_eq!(f.text(&db), SRC);
    }

    #[test]
    fn an_unchanged_item_keeps_its_key() {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), SRC);
        let before: Vec<_> = items(&db, file)
            .as_ref()
            .unwrap()
            .iter()
            .map(|i| i.hash(&db).clone())
            .collect();
        assert_eq!(before.len(), 2);
        let edited = SRC.replace("f(1)", "f(2)");
        let file = db.file(Path::new("m.yag"), &edited);
        let after: Vec<_> = items(&db, file)
            .as_ref()
            .unwrap()
            .iter()
            .map(|i| i.hash(&db).clone())
            .collect();
        assert_eq!(before[0], after[0]);
        assert_ne!(before[1], after[1]);
    }

    #[test]
    fn diagnostics_follow_the_text() {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), SRC);
        assert_eq!(diagnostics(&db, file).as_ref().unwrap().len(), 0);
        let file = db.file(Path::new("m.yag"), &SRC.replace("f(1)", "f(\"a\")"));
        let d = diagnostics(&db, file).as_ref().unwrap();
        assert!(d.iter().any(|d| d.item == "g"), "{d:?}");
        let g = items(&db, file).as_ref().unwrap()[1];
        assert_eq!(item_diagnostics(&db, g).len(), d.len());
    }

    #[test]
    fn ffi_is_the_package_ffi_directory() {
        let dir = std::env::temp_dir().join(format!("yan-ffi-{}", std::process::id()));
        let pkg = dir.join("ffi").join("pkg");
        std::fs::create_dir_all(pkg.join("src")).unwrap();
        std::fs::create_dir_all(pkg.join("ffi")).unwrap();
        std::fs::write(pkg.join("package.yag"), "").unwrap();
        std::fs::create_dir_all(pkg.join("src").join("ffi")).unwrap();
        assert!(!is_ffi_module(&pkg.join("src").join("a.yn")));
        assert!(!is_ffi_module(&pkg.join("src").join("ffi").join("a.yn")));
        assert!(is_ffi_module(&pkg.join("ffi").join("a.yn")));
        assert!(is_ffi_module(Path::new("conformance/yn/pass/ffi/a.yn")));
        assert!(is_ffi_module(Path::new("conformance/ub/a.yn")));
        assert!(!is_ffi_module(Path::new("conformance/yn/fail/unsafe/a.yn")));
    }

    #[cfg(unix)]
    #[test]
    fn embed_does_not_follow_a_symlink_out_of_the_root() {
        let dir = std::env::temp_dir().join(format!("yan-embed-{}", std::process::id()));
        let root = dir.join("pkg");
        // A directory left by an earlier run whose pid was reused would make `symlink` fail.
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(root.join("yan.toml"), "").unwrap();
        std::fs::write(dir.join("secret.txt"), "s").unwrap();
        std::fs::write(root.join("ok.txt"), "o").unwrap();
        std::os::unix::fs::symlink(dir.join("secret.txt"), root.join("out")).unwrap();
        std::os::unix::fs::symlink(root.join("ok.txt"), root.join("in")).unwrap();
        let mut db = Database::new(false, false);
        let codes = |db: &mut Database, target: &str| -> Vec<String> {
            let src = format!("let t: str = #embed(\"{target}\")\n");
            let f = db.file(&root.join("m.yn"), &src);
            diagnostics(db, f)
                .as_ref()
                .unwrap()
                .iter()
                .map(|d| d.code.clone())
                .collect()
        };
        assert_eq!(codes(&mut db, "out"), ["E267"]);
        assert!(codes(&mut db, "in").is_empty());
    }

    /// Under a served root, a `yan.toml` above it does not widen what `#embed` may read.
    #[cfg(unix)]
    #[test]
    fn embed_stays_beneath_the_served_root() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("served");
        std::fs::create_dir(&root).unwrap();
        std::fs::write(temp.path().join("yan.toml"), "").unwrap();
        std::fs::write(temp.path().join("secret.txt"), "s").unwrap();
        std::fs::write(root.join("ok.txt"), "o").unwrap();
        let mut db = Database::new(false, false).confined(&root);
        let mut codes = |target: &str| -> Vec<String> {
            let src = format!("let t: str = #embed(\"{target}\")\n");
            let f = db.file(&root.join("m.yn"), &src);
            diagnostics(&db, f)
                .as_ref()
                .unwrap()
                .iter()
                .map(|d| d.code.clone())
                .collect()
        };
        assert_eq!(codes("../secret.txt"), ["E267"]);
        assert!(codes("ok.txt").is_empty());
    }
}

#[cfg(test)]
mod selftest {
    use super::*;

    fn codes(path: &str, src: &str) -> Vec<String> {
        let mut db = Database::new(false, false);
        let f = db.file(Path::new(path), src);
        diagnostics(&db, f)
            .as_ref()
            .expect("supported")
            .iter()
            .map(|d| d.code.clone())
            .collect()
    }

    fn pulled(item: &str) -> Diagnostic {
        let at = Span {
            line: yan_diag::PULLED + 5,
            col: 7,
            end_line: yan_diag::PULLED + 5,
            end_col: 8,
        };
        let mut d = Diagnostic::error("E412", "src/main.yag", at, "h", "never consumed");
        d.item = item.to_owned();
        d
    }

    #[test]
    fn a_pulled_diagnostic_returns_to_its_module_file() {
        let files = vec![("gen".to_owned(), PathBuf::from("src/gen.yn"))];
        let d = unlink_pulled(pulled("main.gen.f"), "main", &files);
        assert_eq!((d.file.as_str(), d.item.as_str()), ("src/gen.yn", "gen.f"));
        assert_eq!((d.span.line, d.span.col), (5, 7));
        assert_eq!(d.message, "never consumed");
    }

    #[test]
    fn a_label_at_a_copied_item_goes_to_its_modules_file() {
        let files = vec![
            ("main".to_owned(), PathBuf::from("src/main.yn")),
            ("traits".to_owned(), PathBuf::from("src/traits.yn")),
        ];
        let at = |line| Span {
            line,
            col: 1,
            end_line: line,
            end_col: 2,
        };
        let mut d = Diagnostic::error("E220", "src/main.yn", at(4), "impl", "again")
            .with_label(at(2), "own");
        for module in ["traits", "main", "gone", ""] {
            let mut l = yan_diag::Label::new(at(yan_diag::PULLED + 7), module);
            l.module = module.to_owned();
            d.labels.push(l);
        }
        place_labels(&mut d, &files);
        let got: Vec<_> = d
            .labels
            .iter()
            .map(|l| (l.text.as_str(), l.file.as_str(), l.span.line))
            .collect();
        assert_eq!(
            got,
            [
                ("own", "", 2),
                ("traits", "src/traits.yn", 7),
                ("main", "", 7)
            ]
        );
        assert!(d.labels.iter().all(|l| l.module.is_empty()));
    }

    #[test]
    fn a_pulled_diagnostic_of_an_unknown_module_stays_at_line_1() {
        let d = unlink_pulled(pulled("main.gen.f"), "main", &[]);
        assert_eq!((d.file.as_str(), d.span.line), ("src/main.yag", 1));
        assert!(d.message.starts_with("in an item of a module"));
    }

    #[test]
    fn a_var_method_on_a_let_parameter_is_e403() {
        let src = "def add(dst: list[int], x: int):\n    dst.append(x)\n";
        assert_eq!(codes("t.yag", src), ["E403"]);
        let ok = "def add(var dst: list[int], x: int):\n    dst.append(x)\n";
        assert!(codes("t.yag", ok).is_empty());
    }

    #[test]
    fn a_var_method_on_a_temporary_is_e403() {
        let src = "def f():\n    d = {\"a\": [1]}\n    d.setdefault(\"b\", []).append(2)\n";
        assert_eq!(codes("t.yag", src), ["E403"]);
    }

    #[test]
    fn a_sink_parameter_may_change_in_place() {
        let src = "def grow(take xs: list[int]) -> list[int]:\n    xs.append(9)\n    return xs\n";
        assert!(codes("t.yag", src).is_empty());
    }

    #[test]
    fn a_yn_let_stays_immutable() {
        let src = "main() =\n  let total = 0\n  total += 1\n";
        assert_eq!(codes("t.yn", src), ["E403"]);
        let ok = "main() =\n  var total = 0\n  total += 1\n";
        assert!(codes("t.yn", ok).is_empty());
    }

    const ARGS: &str = "def f(\n    #: the x\n    x: int,\n    y: list[int],\n) -> int:\n    \"\"\"Does f.\n\n    Args:\n        x: also x\n        y (list[str]): the y\n        q: nothing\n    \"\"\"\n    return x + len(y)\n";

    #[test]
    fn args_section_diagnostics() {
        assert_eq!(codes("t.yag", ARGS), ["E280", "E281", "W860"]);
    }

    #[test]
    fn a_uses_section_may_be_a_block() {
        let src = "def f() uses io, log:\n    \"\"\"Does f.\n\n    Uses:\n        io, log\n    \"\"\"\n    pass\n";
        assert!(!codes("t.yag", src).contains(&"W832".to_owned()));
        let wrong = src.replace("        io, log", "        io");
        assert_eq!(codes("t.yag", &wrong), ["W832"]);
    }

    #[cfg(unix)]
    #[test]
    fn standalone_lint_stops_at_served_root() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("served");
        std::fs::create_dir(&root).unwrap();
        let config = "[lint]\nmissing-sub-item-docs = true\n";
        std::fs::write(temp.path().join("yan.toml"), config).unwrap();
        let lint = || {
            let mut db = Database::new(false, false).confined(&root);
            let f = db.file(
                &root.join("m.yag"),
                "pub def f(x: int) -> int:\n    \"\"\"Does f.\"\"\"\n    return x\n",
            );
            diagnostics(&db, f)
                .as_ref()
                .unwrap()
                .iter()
                .any(|d| d.code == "W861")
        };
        assert!(!lint());
        std::fs::write(root.join("yan.toml"), config).unwrap();
        assert!(lint());
    }

    #[test]
    fn missing_sub_item_docs_are_opt_in() {
        let dir = std::env::temp_dir().join(format!("yan-w861-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let src = "pub def f(x: int) -> int:\n    \"\"\"Does f.\"\"\"\n    return x\n";
        let path = dir.join("m.yag");
        assert!(!codes(path.to_str().unwrap(), src).contains(&"W861".to_owned()));
        std::fs::write(
            dir.join("yan.toml"),
            "[lint]\nmissing-sub-item-docs = true\n",
        )
        .unwrap();
        assert!(codes(path.to_str().unwrap(), src).contains(&"W861".to_owned()));
        std::fs::remove_dir_all(&dir).ok();
    }
}

/// A package file edited while the graph builder reads it is read again at the next check (#3433).
#[cfg(all(test, unix))]
mod refresh_tests {
    use super::*;
    use std::cell::{Cell, RefCell};

    thread_local! {
        /// Whether this thread's test builds packages; other tests see no builder.
        static ACTIVE: Cell<bool> = const { Cell::new(false) };
        /// A file and the text written to it once the next build has read the manifests.
        static EDIT: RefCell<Option<(PathBuf, String)>> = const { RefCell::new(None) };
    }

    /// The served root's package, named by its `package.yag`, and `a` beneath it as a member.
    fn builder(_: &Path, served: Option<&Path>) -> Vec<Package> {
        let Some(top) = served.filter(|_| ACTIVE.with(Cell::get)) else {
            return Vec::new();
        };
        let read = |dir: PathBuf, role| {
            let name = std::fs::read_to_string(dir.join("package.yag")).ok()?;
            Some(Package {
                name: Some(name),
                role,
                root: dir,
                workspace: top.to_owned(),
                manifest: Default::default(),
                foreign: Default::default(),
                layout: Vec::new(),
                modules: Vec::new(),
                deps: Vec::new(),
                dev_deps: Vec::new(),
                tools: Vec::new(),
                sub_item_lint: false,
                pins: Vec::new(),
                refused: Vec::new(),
            })
        };
        let out = [(top.to_owned(), Role::Root), (top.join("a"), Role::Member)]
            .into_iter()
            .filter_map(|(d, r)| read(d, r))
            .collect();
        if let Some((f, text)) = EDIT.with(|e| e.borrow_mut().take()) {
            std::fs::write(f, text).unwrap();
        }
        out
    }

    fn names(db: &Database) -> Vec<String> {
        let mut n: Vec<String> = PackageGraph::get(db)
            .packages(db)
            .iter()
            .filter_map(|p| p.name.clone())
            .collect();
        n.sort();
        n
    }

    fn project() -> (tempfile::TempDir, PathBuf, PathBuf) {
        install_graph_builder(builder);
        ACTIVE.with(|a| a.set(true));
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(root.join("package.yag"), "p").unwrap();
        let entry = root.join("src/main.yag");
        std::fs::write(&entry, "").unwrap();
        (temp, root, entry)
    }

    #[test]
    fn an_edit_during_the_first_build_is_read_at_the_next_check() {
        let (_temp, root, entry) = project();
        let mut db = Database::new(false, false).confined(&root);
        EDIT.with(|e| *e.borrow_mut() = Some((root.join("package.yag"), "p-edited".into())));
        db.open(&entry).unwrap();
        assert_eq!(names(&db), ["p"]);
        db.file(&entry, "");
        assert_eq!(names(&db), ["p-edited"]);
    }

    #[test]
    fn an_edit_to_a_package_a_rebuild_finds_is_read_at_the_next_check() {
        let (_temp, root, entry) = project();
        let mut db = Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        db.file(&entry, "");
        assert_eq!(names(&db), ["p"]);
        std::fs::create_dir_all(root.join("a")).unwrap();
        std::fs::write(root.join("a/package.yag"), "a").unwrap();
        std::fs::write(root.join("package.yag"), "pp").unwrap();
        EDIT.with(|e| *e.borrow_mut() = Some((root.join("a/package.yag"), "a-edited".into())));
        db.file(&entry, "");
        assert_eq!(names(&db), ["a", "pp"]);
        db.file(&entry, "");
        assert_eq!(names(&db), ["a-edited", "pp"]);
    }
}
