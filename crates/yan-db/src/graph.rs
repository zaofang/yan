//! The package graph (RFC 0079 D5): every package the compiler can see, built by the driver from the
//! workspace, `yan.lock`, the store, `vendor/` and overrides, and read by the queries that used to
//! walk a module's ancestors.

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use yan_core::target::Target;
use yan_diag::{Diagnostic, Span};

use crate::Db;
use crate::closure::{self, Node};
use crate::foreign::ForeignSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// The outermost `package.yag` of a workspace.
    Root,
    /// A directory the root lists in `members`.
    Member,
    /// A `package.yag` inside a workspace that the root does not list.
    Nested,
    /// A package `yan.lock` pins, from the store, `vendor/` or an override.
    Locked,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Package {
    pub name: Option<String>,
    pub role: Role,
    /// The source root: the directory holding `package.yag`.
    pub root: PathBuf,
    /// The source root of the workspace root this package belongs to.
    pub workspace: PathBuf,
    pub manifest: yan_elab::Manifest,
    pub foreign: ForeignSet,
    /// Layout errors of the source roots (RFC 0084 D1, D4), found by the driver with the foreign set.
    pub layout: Vec<crate::layout::Issue>,
    /// The modules of the source roots, in path order (RFC 0084 D1).
    pub modules: Vec<crate::layout::Module>,
    /// Requirements as written in `dependencies`, `dev_dependencies` and `tools`.
    pub deps: Vec<String>,
    pub dev_deps: Vec<String>,
    pub tools: Vec<String>,
    /// `[lint] missing-sub-item-docs` of the `yan.toml` at or above the root (R848).
    pub sub_item_lint: bool,
    /// The package files the graph could not use: this package's `package.yag`, and for a
    /// workspace root its `yan.lock`. Each is reported on its file, and the modules of the
    /// package, or of the whole workspace for a root, stop with it.
    pub refused: Vec<Refused>,
    /// For a workspace root, the source roots its `yan.lock` pins. The database holds one package
    /// per source root, so an archive two workspaces pin is a member of each through this list.
    pub pins: Vec<PathBuf>,
}

/// A package file the graph could not use, with the diagnostic it is reported under: E027 when
/// the confined reader refused it beneath a served root (RFC 0173 D1, R1414), or the store's E020
/// or E022 when an archive that `yan.lock` pins fails verification, or an error of a `package.yag`
/// that leaves out a limit it names (R1717).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refused {
    pub file: PathBuf,
    /// Where in `file`; its start when the whole of it is refused.
    pub at: Span,
    pub code: String,
    pub message: String,
}

impl Refused {
    /// Where a refusal of a whole file is reported.
    pub const TOP: Span = Span {
        line: 1,
        col: 1,
        end_line: 1,
        end_col: 1,
    };
}

/// The diagnostic of each file `pkg` could not use.
pub fn refusal_diagnostics(pkg: &Package) -> Vec<Diagnostic> {
    pkg.refused
        .iter()
        .map(|r| {
            Diagnostic::error(
                &r.code,
                &r.file.display().to_string(),
                r.at,
                "",
                r.message.clone(),
            )
        })
        .collect()
}

/// The refusals a module of `pkg` stops with: its package's own and its workspace root's, since
/// the root's manifest and lock decide consent and the pinned dependencies of every member.
pub fn stopping_refusals(packages: &[Package], pkg: &Package) -> Vec<Diagnostic> {
    let mut out = refusal_diagnostics(pkg);
    if let Some(root) = packages
        .iter()
        .find(|p| p.role == Role::Root && p.root == pkg.workspace && p.root != pkg.root)
    {
        out.extend(refusal_diagnostics(root));
    }
    out
}

/// Every package known to the database. A module outside all of them is a lone script.
#[salsa::input(singleton, debug)]
pub struct PackageGraph {
    #[returns(ref)]
    pub packages: Vec<Package>,
}

/// The package whose source root is the longest prefix of `path`.
pub fn owner<'a>(packages: &'a [Package], path: &Path) -> Option<&'a Package> {
    packages
        .iter()
        .filter(|p| path.starts_with(&p.root))
        .max_by_key(|p| p.root.components().count())
}

/// Whether the program at `path` is for platform `freestanding` (17.1): its package says so, or
/// what this process compiles for has no operating system.
pub fn freestanding(packages: &[Package], path: &Path) -> bool {
    Target::current().freestanding.is_some()
        || owner(packages, path).is_some_and(|p| p.manifest.freestanding())
}

/// Whether the package of the program at `path` has the profile `embedded` (17.1).
pub fn embedded(packages: &[Package], path: &Path) -> bool {
    owner(packages, path).is_some_and(|p| p.manifest.embedded())
}

/// Whether the package of the program at `path` names platform `freestanding` and no function for a
/// panic to call (R1645). A program without a manifest may be compiled for a target that has no
/// operating system, where a panic halts it.
pub fn no_abort(packages: &[Package], path: &Path) -> bool {
    owner(packages, path).is_some_and(|p| p.manifest.freestanding() && !p.manifest.has_abort)
}

/// R1018: a package is consented to when the root of its workspace names it in `allow_ffi`. A
/// package without a name cannot be named there, so it is never consented to.
pub fn consented(packages: &[Package], pkg: &Package) -> bool {
    consented_in(packages, &pkg.workspace, pkg)
}

/// Whether the root of the workspace at `ws` names `pkg` in `allow_ffi`.
fn consented_in(packages: &[Package], ws: &Path, pkg: &Package) -> bool {
    let Some(name) = &pkg.name else {
        return false;
    };
    packages
        .iter()
        .find(|p| p.role == Role::Root && same_dir(&p.root, ws))
        .is_none_or(|root| root.manifest.allow_ffi.contains(name))
}

/// The packages of the workspace at `ws`, one per source root: the graph its requirements resolve
/// in, with each archive its lock pins though another workspace holds it. A requirement never
/// resolves into another workspace the database also holds.
pub fn workspace<'a>(packages: &'a [Package], ws: &Path) -> Vec<&'a Package> {
    let pins: Vec<&PathBuf> = packages
        .iter()
        .filter(|p| p.role == Role::Root && same_dir(&p.root, ws))
        .flat_map(|p| &p.pins)
        .collect();
    // A pin holds its source whatever role the database stored it under for another workspace.
    let member =
        |p: &Package| same_dir(&p.workspace, ws) || pins.iter().any(|r| same_dir(r, &p.root));
    let mut out: Vec<&Package> = Vec::new();
    for p in packages.iter().filter(|p| member(p)) {
        if !out.iter().any(|q| same_dir(&q.root, &p.root)) {
            out.push(p);
        }
    }
    out
}

/// Whether two spellings name one directory: the driver may give `.` for a root another path
/// spells as empty.
pub fn same_dir(a: &Path, b: &Path) -> bool {
    let parts = |p| Path::components(p).filter(|c| *c != std::path::Component::CurDir);
    parts(a).eq(parts(b))
}

/// The packages `pkg` names as dependencies, each with the package of the graph it resolves to
/// (RFC 0084 D4, R635): the one package of its workspace whose name and compatibility major the
/// requirement names, by the edge set the closure check also reads (RFC 0176 D1). `None` where
/// the lock does not pin it, its source is not on disk, or two packages hold that identity.
pub fn dependency_roots<'a>(
    packages: &'a [Package],
    pkg: &'a Package,
) -> Vec<(&'a yan_elab::DepName, Option<&'a Package>)> {
    dependency_roots_in(packages, &pkg.workspace, pkg)
}

/// [`dependency_roots`] in the workspace at `ws`, the one whose graph reached `pkg`: an archive
/// two workspaces pin is stored once, under the workspace that met it first, and its own
/// requirements resolve by the pins of the workspace that is asking (#3591).
pub fn dependency_roots_in<'a>(
    packages: &'a [Package],
    ws: &Path,
    pkg: &'a Package,
) -> Vec<(&'a yan_elab::DepName, Option<&'a Package>)> {
    let ws = workspace(packages, ws);
    let nodes: Vec<Node> = ws.iter().map(|p| closure::from_package(p)).collect();
    resolve(&ws, &nodes, pkg)
}

/// `pkg`'s requirements resolved among `ws`, the packages of one workspace, by their `nodes`.
fn resolve<'a>(
    ws: &[&'a Package],
    nodes: &[Node],
    pkg: &'a Package,
) -> Vec<(&'a yan_elab::DepName, Option<&'a Package>)> {
    let index = closure::index(nodes);
    pkg.manifest
        .dep_names
        .iter()
        .map(|d| {
            let found =
                closure::requirement(&d.requirement).and_then(|k| index.get(&k).map(|&i| ws[i]));
            (d, found)
        })
        .collect()
}

/// E345 for each package of `ws` whose name and compatibility major another one also holds
/// (RFC 0176 D1): on its `package.yag`, or for a pinned package on the root's of `w`, the
/// workspace that pins it.
fn duplicate_diagnostics(w: &Path, ws: &[&Package], nodes: &[Node], top: Span) -> Vec<Diagnostic> {
    // A source another workspace holds is pinned here, whatever role it was stored under.
    let pinned = |p: &Package| p.role == Role::Locked || !same_dir(&p.workspace, w);
    let place = |p: &Package| match pinned(p) {
        true => yan_diag::message("E345.locked", &[]),
        false => {
            let dir = p.root.strip_prefix(&p.workspace).unwrap_or(&p.root);
            yan_diag::message("E345.at", &[("dir", &format!("{}/", dir.display()))])
        }
    };
    closure::duplicates(nodes)
        .into_iter()
        .map(|(i, j)| {
            let (p, q) = (ws[i], ws[j]);
            let file = match pinned(p) {
                true => w.join("package.yag"),
                false => p.root.join("package.yag"),
            };
            let (name, major) = nodes[i].key.clone().unwrap_or_default();
            Diagnostic::error(
                "E345",
                &file.display().to_string(),
                top,
                "",
                yan_diag::message(
                    "E345",
                    &[
                        ("name", &name),
                        ("major", &major),
                        ("here", &place(p)),
                        ("other", &place(q)),
                    ],
                ),
            )
        })
        .collect()
}

/// The refusals (E027, RFC 0173 D1, or a pinned archive's E020 or E022), E023, E345, E334, E335 and
/// E314 (RFC 0079 D3, D5) for each package of the workspace, on its `package.yag`, once per
/// package rather than per module. The closure runs over every package in the graph, so a member added
/// without `yan lock` or a hand-edited lock is still checked.
#[salsa::tracked(returns(ref))]
pub fn graph_diagnostics(db: &dyn Db, graph: PackageGraph) -> Vec<Diagnostic> {
    let packages = graph.packages(db);
    let at = |p: &Package| p.root.join("package.yag").display().to_string();
    let local = |p: &Package| p.role != Role::Locked;
    let top = Span {
        line: 1,
        col: 1,
        end_line: 1,
        end_col: 1,
    };
    let mut out: Vec<Diagnostic> = packages.iter().flat_map(refusal_diagnostics).collect();
    // Consent is read from the recomputed set, so a lock whose `ffi` array was emptied by hand
    // does not grant it. A locked package is reported on the manifest of its workspace root. A
    // package whose manifest was refused has no name to consent to; E027 already stops it.
    for p in packages {
        if p.foreign.is_empty() || consented(packages, p) || !p.refused.is_empty() {
            continue;
        }
        if local(p) {
            out.push(Diagnostic::error(
                "E023",
                &at(p),
                top,
                "",
                yan_diag::message("E023.local", &[]),
            ));
        } else {
            out.push(Diagnostic::error(
                "E023",
                &p.workspace.join("package.yag").display().to_string(),
                top,
                "",
                yan_diag::message(
                    "E023.locked",
                    &[("package", p.name.as_deref().unwrap_or("."))],
                ),
            ));
        }
    }
    for p in packages.iter().filter(|p| local(p)) {
        out.extend(crate::layout::diagnostics(&p.layout));
    }
    let mut seen: Vec<&Path> = Vec::new();
    for w in packages.iter().map(|p| p.workspace.as_path()) {
        if seen.iter().any(|s| same_dir(s, w)) {
            continue;
        }
        seen.push(w);
        let ws = workspace(packages, w);
        // Local to `w`: a source another workspace holds is reported here as `w`'s pin.
        let local = |p: &Package| local(p) && same_dir(&p.workspace, w);
        let nodes: Vec<Node> = ws.iter().map(|p| closure::from_package(p)).collect();
        out.extend(duplicate_diagnostics(w, &ws, &nodes, top));
        // A foreign source another workspace holds is pinned here too, so `w`'s root consents to
        // it as well, whichever workspace the database stored it under (R1018).
        for p in ws.iter().filter(|p| {
            !same_dir(&p.workspace, w)
                && !p.foreign.is_empty()
                && p.refused.is_empty()
                && !consented_in(packages, w, p)
        }) {
            out.push(Diagnostic::error(
                "E023",
                &w.join("package.yag").display().to_string(),
                top,
                "",
                yan_diag::message(
                    "E023.locked",
                    &[("package", p.name.as_deref().unwrap_or("."))],
                ),
            ));
        }
        for (i, message) in closure::dev_cycles(&nodes) {
            if local(ws[i]) {
                out.push(Diagnostic::error("E334", &at(ws[i]), top, "", message));
            }
        }
        // A pinned package is reported on the manifest of the workspace being checked: one stored
        // archive may be pinned by several workspaces, and keeps only the first one's.
        let site = |p: &Package| match local(p) {
            true => at(p),
            false => w.join("package.yag").display().to_string(),
        };
        // Resolved in `w`, not in the workspace a shared archive was stored under.
        for p in &ws {
            for (d, found) in resolve(&ws, &nodes, p) {
                // A requirement bound to a local package, a member or the root itself, holds its
                // minimum here as `yan lock` does (E021.member_below), a pinned package's too, so
                // a stale lock is caught.
                let Some(member) = found.filter(|m| matches!(m.role, Role::Member | Role::Root))
                else {
                    continue;
                };
                let have = member.manifest.version.as_deref().unwrap_or("");
                let need = d.requirement.split_whitespace().nth(1).unwrap_or("");
                if closure::unmet(have, need) {
                    out.push(Diagnostic::error(
                        "E335",
                        &site(p),
                        top,
                        "",
                        yan_diag::message(
                            "E335",
                            &[
                                ("local", &d.local),
                                ("requirement", &d.requirement),
                                ("have", have),
                            ],
                        ),
                    ));
                }
            }
        }
        // Every package's violation is reported, a locked one's too (#3194).
        for (i, message) in closure::violations(&nodes) {
            out.push(Diagnostic::error("E314", &at(ws[i]), top, "", message));
        }
    }
    out
}

/// Builds the packages around a path: the driver's, since it knows the workspace layout.
pub type GraphBuilder = fn(&Path, Option<&Path>) -> Vec<Package>;

static BUILDER: OnceLock<GraphBuilder> = OnceLock::new();

/// Install the driver's graph builder; the database calls it for each file no package owns yet.
pub fn install_graph_builder(f: GraphBuilder) {
    let _ = BUILDER.set(f);
}

pub(crate) fn build(path: &Path, served: Option<&Path>) -> Vec<Package> {
    BUILDER.get().map_or_else(Vec::new, |f| f(path, served))
}

/// Directory entries for package discovery; scoped reads never traverse a symlinked directory.
pub(crate) fn children(dir: &Path, served: Option<&Path>) -> Vec<PathBuf> {
    match served {
        Some(root) => dir
            .strip_prefix(root)
            .ok()
            .and_then(|rel| yan_rt::beneath::list_regular_dir(root, rel).ok())
            .into_iter()
            .flatten()
            .map(|name| dir.join(name))
            .collect(),
        None => std::fs::read_dir(dir)
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.path())
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reports_locked_packages_missing_their_own_libraries() {
        let db = crate::Database::new(false, false);
        let package = Package {
            name: Some("@a/lib".into()),
            role: Role::Locked,
            root: PathBuf::from("locked-lib"),
            workspace: PathBuf::from("."),
            manifest: yan_elab::Manifest {
                capabilities: Some(vec![]),
                ..Default::default()
            },
            foreign: ForeignSet {
                modules: vec![],
                libs: vec![crate::ForeignLib {
                    name: "zlib".into(),
                    link: "z".into(),
                }],
            },
            layout: vec![],
            modules: vec![],
            deps: vec![],
            dev_deps: vec![],
            tools: vec![],
            sub_item_lint: false,
            refused: vec![],
            pins: vec![],
        };
        let graph = PackageGraph::get(&db);
        let mut db = db;
        use salsa::Setter;
        graph.set_packages(&mut db).to(vec![package]);
        let diags = graph_diagnostics(&db, graph);
        assert!(
            diags
                .iter()
                .any(|d| d.code == "E314" && d.file == "locked-lib/package.yag")
        );
    }
}
