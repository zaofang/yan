//! The package graph the compiler reads (RFC 0079 D5): the workspace around a path, its members and
//! the packages `yan.lock` pins, found in the store, `vendor/` or an override.

use std::path::{Path, PathBuf};

use yan_db::{Package, Refused, Role, lexical};
use yan_diag::Diagnostic;

use crate::lock::{checked_manifest, parse_records, records};

pub fn install() {
    yan_db::install_graph_builder(around_scoped);
}

/// The manifest at `root`, or `None` where there is none. One that cannot be used as written is
/// kept as its errors, so the package stays in the graph and its modules stop with them rather than
/// being checked without the ceiling or the consent that it names (R1717). So is a `package.yag`
/// that the confined reader refuses beneath a served root, as E027 (RFC 0173 D1, R1414).
fn manifest(
    root: &Path,
    served: Option<&Path>,
) -> Option<Result<yan_elab::Manifest, Vec<Refused>>> {
    let file = root.join("package.yag");
    let text = match served {
        Some(served) => match read_served(served, &file) {
            Ok(text) => text?,
            Err(r) => return Some(Err(vec![r])),
        },
        None => std::fs::read_to_string(&file).ok()?,
    };
    Some(checked_manifest(&text).map_err(|ds| {
        let refused = |d: Diagnostic| Refused {
            file: file.clone(),
            at: d.span,
            code: d.code,
            message: d.message,
        };
        ds.into_iter().map(refused).collect()
    }))
}

/// `file` read by the confined reader beneath `served`: `None` when there is no such file or it
/// lies outside the root (it is not read), the refusal when the reader refuses it.
fn read_served(served: &Path, file: &Path) -> Result<Option<String>, Refused> {
    let Ok(rel) = file.strip_prefix(served) else {
        return Ok(None);
    };
    match yan_rt::beneath::read_file(served, rel) {
        Ok(text) => Ok(Some(text)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(Refused {
            file: file.to_owned(),
            at: Refused::TOP,
            code: "E027".into(),
            message: yan_diag::message("E027", &[("error", &e.to_string())]),
        }),
    }
}

pub(crate) fn package(
    root: PathBuf,
    workspace: &Path,
    role: Role,
    served: Option<&Path>,
) -> Option<Package> {
    // Beneath a served root every read is relative and refuses `..` and symlinks, so a member or
    // dependency written with `..` is resolved lexically first; one that leaves the root is not
    // read.
    let root = match served {
        Some(_) => lexical(&root),
        None => root,
    };
    let (manifest, refused) = match manifest(&root, served)? {
        Ok(m) => (m, Vec::new()),
        Err(r) => (yan_elab::Manifest::default(), r),
    };
    let (modules, mut layout) = yan_db::scan_layout_scoped(&root, served);
    layout.extend(yan_db::dependency_issues(&root, &manifest, &modules));
    layout.extend(yan_db::system_issues(&root, served));
    Some(Package {
        name: manifest.name.clone(),
        role,
        foreign: yan_db::foreign_set_scoped(&root, served),
        layout,
        modules,
        deps: manifest.dependencies.clone(),
        dev_deps: manifest.dev_dependencies.clone(),
        tools: manifest.tools.clone(),
        sub_item_lint: missing_sub_item_docs(&root, served),
        refused,
        pins: Vec::new(),
        workspace: workspace.to_owned(),
        manifest,
        root,
    })
}

/// The packages of the workspace that holds `path`: every `package.yag` above it, the members of the
/// outermost, and what its lock pins. Nothing for a script outside any package.
fn around(path: &Path) -> Vec<Package> {
    around_scoped(path, None)
}

fn around_scoped(path: &Path, served: Option<&Path>) -> Vec<Package> {
    let Some(dir) = path.parent() else {
        return Vec::new();
    };
    let Some(top) = workspace_root_scoped(dir, served) else {
        return Vec::new();
    };
    let Some(root) = package(top.to_owned(), top, Role::Root, served) else {
        return Vec::new();
    };
    let mut members: Vec<PathBuf> = Vec::new();
    for m in &root.manifest.members {
        let m = match served {
            Some(_) => lexical(&top.join(m)),
            None => top.join(m),
        };
        // One directory listed under several spellings (`a`, `a/../a`) is one member.
        if !members.iter().any(|d| same_member(d, &m)) {
            members.push(m);
        }
    }
    let mut out = vec![root];
    let nested: Vec<PathBuf> = dir
        .ancestors()
        .take_while(|d| *d != top)
        .filter(|d| has_manifest(d, served))
        .map(Path::to_owned)
        .collect();
    // A member listed under another spelling than the directory its files are opened from
    // (`a/../a` for `a`) takes that directory's spelling, so it owns those files and is one
    // package with it.
    if served.is_none() {
        for m in &mut members {
            if let Some(n) = nested.iter().find(|n| same_member(m, n)) {
                m.clone_from(n);
            }
        }
    }
    for d in members.iter().cloned().chain(nested) {
        if out.iter().any(|p| p.root == d) {
            continue;
        }
        let role = if members.contains(&d) {
            Role::Member
        } else {
            Role::Nested
        };
        out.extend(package(d, top, role, served));
    }
    add_locked(&mut out, top, served);
    out
}

/// The packages around `dir` as the compiler sees them.
pub(crate) fn around_dir(dir: &Path) -> Vec<Package> {
    // Preserve a trailing dot when `around` takes the parent path.
    around(&dir.join("package.yag"))
}

pub(crate) fn workspace_root(dir: &Path) -> Option<&Path> {
    workspace_root_scoped(dir, None)
}

/// The outermost directory above `dir` with a `package.yag`, not leaving the served root.
fn workspace_root_scoped<'a>(dir: &'a Path, served: Option<&Path>) -> Option<&'a Path> {
    dir.ancestors()
        .take_while(|d| served.is_none_or(|root| d.starts_with(root)))
        .filter(|d| has_manifest(d, served))
        .last()
}

/// Whether `dir` holds a `package.yag`. Beneath a served root a link counts, even one whose target
/// is gone, so the confined reader refuses it with E027 and its package's modules stop (R1414).
fn has_manifest(dir: &Path, served: Option<&Path>) -> bool {
    let file = dir.join("package.yag");
    match served {
        Some(_) => std::fs::symlink_metadata(&file).is_ok_and(|m| !m.is_dir()),
        None => file.is_file(),
    }
}

pub(crate) fn locked_source(
    top: &Path,
    r: &toml::Value,
) -> Result<Option<PathBuf>, Box<yan_diag::Diagnostic>> {
    let store = crate::registry::checked_store(top)?;
    pinned_source(top, r, Some(&crate::store::roots(top, store.as_deref())))
}

/// An override's directory, or the unpacked archive for the digest. Without store roots (a
/// served root) only workspace and in-root path dependencies resolve: registry lookup and
/// unpacking are ordinary CLI operations, not MCP grants. A stored archive that fails
/// verification is the store's diagnostic (E020 or E022), not a missing source.
fn pinned_source(
    top: &Path,
    r: &toml::Value,
    roots: Option<&[PathBuf]>,
) -> Result<Option<PathBuf>, Box<yan_diag::Diagnostic>> {
    match r
        .get("path")
        .and_then(toml::Value::as_str)
        .filter(|p| !p.starts_with("git+"))
    {
        Some(p) => Ok(Some(top.join(p))),
        None => match (roots, r.get("digest").and_then(toml::Value::as_str)) {
            (Some(roots), Some(digest)) => crate::store::source(roots, digest),
            _ => Ok(None),
        },
    }
}

fn locked_package(
    top: &Path,
    r: &toml::Value,
    dir: PathBuf,
    served: Option<&Path>,
) -> Option<Package> {
    let mut p = package(dir, top, Role::Locked, served)?;
    // The graph uses the identity recorded in the lock: an archive that calls itself something
    // else must not drop out of the closure its dependents are checked against.
    let field = |k: &str| r.get(k).and_then(toml::Value::as_str).map(str::to_owned);
    p.name = field("name").or(p.name);
    p.manifest.version = field("version").or(p.manifest.version);
    Some(p)
}

pub(crate) fn member_package(top: &Path, member: &str) -> Option<Package> {
    package(top.join(member), top, Role::Member, None)
}

/// The source roots `yan.lock` pins, found or not, the packages among them whose source is on
/// disk, and the lock's refusals: beneath a served root a `yan.lock` the confined reader refuses
/// (RFC 0173 D1, R1414), and a pinned archive whose stored copy fails verification.
fn locked(top: &Path, served: Option<&Path>) -> (Vec<PathBuf>, Vec<Package>, Vec<Refused>) {
    let roots = served.is_none().then(|| crate::store::workspace_roots(top));
    let lock = top.join("yan.lock");
    let records = match served {
        Some(root) => match read_served(root, &lock) {
            Ok(text) => text.map_or_else(Vec::new, |s| parse_records(&s)),
            Err(r) => return (Vec::new(), Vec::new(), vec![r]),
        },
        None => records(top),
    };
    let (mut pins, mut pinned, mut refused) = (Vec::new(), Vec::new(), Vec::new());
    for r in &records {
        match pinned_source(top, r, roots.as_deref()) {
            Ok(Some(dir)) => {
                // A pin names its package by the root `package` gives it, so `workspace` matches it.
                pins.push(match served {
                    Some(_) => lexical(&dir),
                    None => dir.clone(),
                });
                pinned.extend(locked_package(top, r, dir, served));
            }
            Ok(None) => {}
            Err(d) => refused.push(Refused {
                file: lock.clone(),
                at: Refused::TOP,
                code: d.code,
                message: d.message,
            }),
        }
    }
    (pins, pinned, refused)
}

/// Add what the lock pins to `out`, whose first package is the workspace root; the lock's
/// refusals are kept on that root, whose workspace then stops with them. A pinned root whose
/// package is missing stays among the root's pins, so a session watches its manifest (#3509).
fn add_locked(out: &mut Vec<Package>, top: &Path, served: Option<&Path>) {
    let (pins, pinned, refused) = locked(top, served);
    out[0].pins = pins;
    out.extend(pinned);
    out[0].refused.extend(refused);
}

/// Whether two member directories are one: the same directory on disk (`a`, `./a`, `a/../a`),
/// or, where either is missing, the same spelling.
pub(crate) fn same_member(a: &Path, b: &Path) -> bool {
    match (a.canonicalize(), b.canonicalize()) {
        (Ok(a), Ok(b)) => a == b,
        _ => yan_db::same_dir(a, b),
    }
}

/// The root of the workspace at `top`, its members and what its lock pins: the graph a locked build
/// checks (RFC 0079 D3), without the nested packages that only a module's position adds.
pub(crate) fn packages(top: &Path) -> Vec<Package> {
    let Some(root) = package(top.to_owned(), top, Role::Root, None) else {
        return Vec::new();
    };
    let mut out = vec![root.clone()];
    // One member per directory, however often or however spelled the manifest lists it, and
    // never the root's own.
    let mut dirs: Vec<PathBuf> = vec![top.to_owned()];
    for m in &root.manifest.members {
        let dir = top.join(m);
        if dirs.iter().any(|d| same_member(d, &dir)) {
            continue;
        }
        dirs.push(dir.clone());
        out.extend(package(dir, top, Role::Member, None));
    }
    add_locked(&mut out, top, None);
    out
}

/// W861 is on when the nearest `yan.toml` sets `[lint] missing-sub-item-docs = true` (R848).
fn missing_sub_item_docs(root: &Path, served: Option<&Path>) -> bool {
    root.ancestors()
        .take_while(|d| served.is_none_or(|root| d.starts_with(root)))
        .map(|d| d.join("yan.toml"))
        .find(|p| p.is_file())
        .and_then(|p| match served {
            Some(root) => yan_rt::beneath::read_source(root, &p).ok(),
            None => std::fs::read_to_string(p).ok(),
        })
        .and_then(|t| t.parse::<toml::Table>().ok())
        .and_then(|t| t.get("lint")?.get("missing-sub-item-docs")?.as_bool())
        .unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use yan_db::foreign_set;

    fn tmp(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("yan-graph-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn manifest(name: &str, extra: &str) -> String {
        format!(
            "package: Package = Package(name=\"{name}\", version=\"0.1.0\", yan=\"1.x\", platform=\"cli\"{extra})\n"
        )
    }

    #[test]
    fn a_workspace_has_a_root_its_members_and_their_foreign_sets() {
        let d = tmp("ws");
        std::fs::create_dir_all(d.join("a/ffi")).unwrap();
        std::fs::write(
            d.join("package.yag"),
            manifest("@t/root", ", members=[\"a\"]"),
        )
        .unwrap();
        std::fs::write(d.join("a/package.yag"), manifest("@t/a", "")).unwrap();
        std::fs::write(
            d.join("a/ffi/z.yn"),
            "unsafe extern \"C\" lib z\n  safe f() -> c_int\n",
        )
        .unwrap();
        let g = around(&d.join("a/m.yn"));
        let by = |n: &str| g.iter().find(|p| p.name.as_deref() == Some(n)).unwrap();
        assert_eq!(by("@t/root").role, Role::Root);
        assert_eq!(by("@t/a").role, Role::Member);
        assert_eq!(by("@t/a").foreign.modules, ["ffi/z.yn"]);
        assert!(by("@t/root").foreign.is_empty());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// A `src/` module calls a function of the package's own `ffi` module as `ffi.c.f` (R1064),
    /// run by the interpreter; a black-box root does not see `ffi.c`, and the foreign set is
    /// still the `ffi/` directory's.
    #[test]
    fn a_src_module_calls_the_package_ffi_module() {
        install();
        let d = tmp("ffi-src");
        for dir in ["src", "ffi", "tests"] {
            std::fs::create_dir_all(d.join(dir)).unwrap();
        }
        let extra = ", edition=\"next\", capabilities=[\"io\", \"libc\"], allow_ffi=[\"@t/p\"]";
        std::fs::write(d.join("package.yag"), manifest("@t/p", extra)).unwrap();
        std::fs::write(
            d.join("ffi/c.yn"),
            "unsafe extern \"C\" lib libc link \"c\"\n  unsafe abs(x: i32) -> i32\n\n\
pub magnitude(x: i32) -> i32 uses libc =\n  unsafe\n    abs(x)\n",
        )
        .unwrap();
        std::fs::write(
            d.join("src/main.yn"),
            "main() uses io, libc =\n  io.print(str(ffi.c.magnitude(-5)))\n",
        )
        .unwrap();
        std::fs::write(d.join("tests/t.yn"), "test_t() =\n  assert 1 == 1\n").unwrap();
        let mut db = yan_db::Database::new(false, false);
        let f = db.open(&d.join("src/main.yn")).unwrap();
        let names: Vec<String> = yan_db::module_files(&db, f)
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        assert!(names.contains(&"ffi.c".to_owned()), "{names:?}");
        let diags = yan_db::diagnostics(&db, f).as_ref().unwrap();
        assert!(!yan_db::has_error(diags), "{diags:?}");
        let Ok(yan_db::Loaded::Ready(m, _, _)) = yan_db::load(&db, f) else {
            panic!("main loads");
        };
        let mut out = Vec::new();
        yan_interp::run(m, &mut out).expect("runs");
        assert_eq!(String::from_utf8(out).unwrap(), "5\n");
        let t = db.open(&d.join("tests/t.yn")).unwrap();
        let names: Vec<String> = yan_db::module_files(&db, t)
            .into_iter()
            .map(|(n, _)| n)
            .collect();
        assert!(!names.iter().any(|n| n.starts_with("ffi")), "{names:?}");
        assert_eq!(foreign_set(&d).modules, ["ffi/c.yn"]);
        let _ = std::fs::remove_dir_all(&d);
    }

    #[cfg(unix)]
    #[test]
    fn confined_graph_refuses_linked_siblings_and_outside_dependency_roots() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        let outside = temp.path().join("dep");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(outside.join("src")).unwrap();
        std::fs::write(root.join("package.yag"), manifest("@t/p", "")).unwrap();
        std::fs::write(outside.join("package.yag"), manifest("@t/dep", "")).unwrap();
        let local = root.join("local-dep");
        std::fs::create_dir_all(local.join("src")).unwrap();
        std::fs::write(local.join("package.yag"), manifest("@t/local", "")).unwrap();
        let local_module = local.join("src/lib.yag");
        std::fs::write(&local_module, "pub def f() -> int:\n    return 1\n").unwrap();
        std::fs::write(
            root.join("yan.lock"),
            "[[package]]\npath = '../dep'\n[[package]]\npath = 'local-dep'\n",
        )
        .unwrap();
        let sibling = outside.join("src/lib.yag");
        std::fs::write(&sibling, "pub def f() -> int:\n    return 7\n").unwrap();
        let linked = root.join("src/sibling.yag");
        std::os::unix::fs::symlink(&sibling, &linked).unwrap();
        let entry = root.join("src/main.yag");
        std::fs::write(
            &entry,
            "pub def main() uses io:\n    io.print(sibling.f())\n",
        )
        .unwrap();

        let mut db = yan_db::Database::new(false, false).confined(&root);
        let f = db.open(&entry).unwrap();
        let index = yan_db::FileIndex::get(&db);
        assert!(!index.by_path(&db).contains_key(&linked));
        assert!(index.read_errors(&db).contains_key(&linked));
        assert!(
            yan_db::load(&db, f)
                .as_ref()
                .unwrap_err()
                .contains("sibling.yag")
        );
        let graph = yan_db::PackageGraph::get(&db);
        assert!(index.by_path(&db).contains_key(&local_module));
        assert_eq!(graph.packages(&db).len(), 2);
        assert_eq!(around(&entry).len(), 3);
    }

    /// A locked dependency written `../dep` that stays beneath the served root is in the graph.
    #[cfg(unix)]
    #[test]
    fn confined_graph_keeps_an_in_root_dependency_written_with_dot_dot() {
        let temp = tempfile::tempdir().unwrap();
        let served = temp.path().join("served");
        let app = served.join("app");
        let dep = served.join("dep");
        std::fs::create_dir_all(app.join("src")).unwrap();
        std::fs::create_dir_all(dep.join("src")).unwrap();
        std::fs::write(app.join("package.yag"), manifest("@t/app", "")).unwrap();
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", "")).unwrap();
        std::fs::write(
            dep.join("src/lib.yag"),
            "pub def f() -> int:\n    return 1\n",
        )
        .unwrap();
        std::fs::write(app.join("yan.lock"), "[[package]]\npath = '../dep'\n").unwrap();
        let g = around_scoped(&app.join("src/main.yag"), Some(&served));
        let names: Vec<_> = g.iter().map(|p| p.name.as_deref()).collect();
        assert_eq!(names, [Some("@t/app"), Some("@t/dep")]);
        assert_eq!(g[1].root, dep);
        assert_eq!(g[1].modules.len(), 1);
    }

    /// A sibling refused once is read again when a module is checked again.
    #[cfg(unix)]
    #[test]
    fn a_refused_sibling_is_read_again_once_it_is_a_regular_file() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(root.join("package.yag"), manifest("@t/p", "")).unwrap();
        let outside = temp.path().join("lib.yag");
        let lib = "pub def f() -> int:\n    return 7\n";
        std::fs::write(&outside, lib).unwrap();
        let linked = root.join("src/sibling.yag");
        std::os::unix::fs::symlink(&outside, &linked).unwrap();
        let entry = root.join("src/main.yag");
        let main = "pub def main() uses io:\n    io.print(sibling.f())\n";
        std::fs::write(&entry, main).unwrap();

        let mut db = yan_db::Database::new(false, false).confined(&root);
        let f = db.open(&entry).unwrap();
        assert!(yan_db::load(&db, f).is_err());
        std::fs::remove_file(&linked).unwrap();
        std::fs::write(&linked, lib).unwrap();
        let f = db.file(&entry, main);
        let index = yan_db::FileIndex::get(&db);
        assert!(!index.read_errors(&db).contains_key(&linked));
        assert!(index.by_path(&db).contains_key(&linked));
        assert!(yan_db::load(&db, f).is_ok());
    }

    /// The E027 records of a module of `entry`, checked beneath `served`, and of the graph.
    #[cfg(unix)]
    fn refusals(served: &Path, entry: &Path) -> (Vec<String>, Vec<String>) {
        install();
        let mut db = yan_db::Database::new(false, false).confined(served);
        let f = db.open(entry).unwrap();
        let module = match yan_db::load(&db, f).as_ref().unwrap() {
            yan_db::Loaded::Stopped(d) => d.clone(),
            yan_db::Loaded::Ready(..) => Vec::new(),
        };
        let at = |d: Vec<yan_diag::Diagnostic>| {
            d.into_iter()
                .filter(|d| d.code == "E027")
                .map(|d| d.file)
                .collect::<Vec<_>>()
        };
        (at(module), at(db.graph_diagnostics()))
    }

    /// A `package.yag` the confined reader refuses keeps its package in the graph, is E027 on
    /// that file, and stops the package's modules instead of checking them with no manifest
    /// (RFC 0173 D1, R1414).
    #[cfg(unix)]
    #[test]
    fn a_refused_manifest_is_e027_and_stops_its_modules() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("src")).unwrap();
        let outside = temp.path().join("package.yag");
        std::fs::write(&outside, manifest("@t/p", ", capabilities=[]")).unwrap();
        let yag = root.join("package.yag");
        std::os::unix::fs::symlink(&outside, &yag).unwrap();
        let entry = root.join("src/main.yag");
        std::fs::write(&entry, "pub def main() uses io:\n    io.print(1)\n").unwrap();
        let g = around_scoped(&entry, Some(&root));
        assert_eq!(g.len(), 1);
        assert_eq!(g[0].refused.len(), 1);
        assert_eq!(g[0].refused[0].file, yag);
        let here = yag.display().to_string();
        assert_eq!(refusals(&root, &entry), (vec![here.clone()], vec![here]));
    }

    /// A refused `yan.lock` is E027 on the lock and stops every module of the workspace; a
    /// member whose own `package.yag` is refused stops alone.
    #[cfg(unix)]
    #[test]
    fn a_refused_lock_stops_the_workspace_and_a_refused_member_stops_itself() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("ws");
        for d in ["src", "a/src"] {
            std::fs::create_dir_all(root.join(d)).unwrap();
        }
        std::fs::write(
            root.join("package.yag"),
            manifest("@t/root", ", members=[\"a\"]"),
        )
        .unwrap();
        let outside = temp.path().join("a.yag");
        std::fs::write(&outside, manifest("@t/a", "")).unwrap();
        let member_yag = root.join("a/package.yag");
        std::os::unix::fs::symlink(&outside, &member_yag).unwrap();
        let main = root.join("src/main.yag");
        let member = root.join("a/src/lib.yag");
        for f in [&main, &member] {
            std::fs::write(f, "pub def f() -> int:\n    return 1\n").unwrap();
        }
        let member_at = member_yag.display().to_string();
        assert_eq!(refusals(&root, &main), (vec![], vec![member_at.clone()]));
        assert_eq!(refusals(&root, &member).0, vec![member_at]);

        std::fs::remove_file(&member_yag).unwrap();
        std::fs::write(&member_yag, manifest("@t/a", "")).unwrap();
        let lock = temp.path().join("yan.lock");
        std::fs::write(&lock, "[[package]]\npath = 'a'\n").unwrap();
        std::os::unix::fs::symlink(&lock, root.join("yan.lock")).unwrap();
        let lock_at = root.join("yan.lock").display().to_string();
        for f in [&main, &member] {
            assert_eq!(
                refusals(&root, f),
                (vec![lock_at.clone()], vec![lock_at.clone()])
            );
        }
    }

    /// A served project checked once, its entry module and its text, for the refresh tests.
    #[cfg(unix)]
    fn served_project(
        temp: &tempfile::TempDir,
    ) -> (yan_db::Database, PathBuf, PathBuf, &'static str) {
        install();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(root.join("package.yag"), manifest("@t/p", "")).unwrap();
        let entry = root.join("src/main.yag");
        let main = "pub def f() -> int:\n    return 1\n";
        std::fs::write(&entry, main).unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        (db, root, entry, main)
    }

    #[cfg(unix)]
    fn graph_names(db: &yan_db::Database) -> Vec<Option<String>> {
        yan_db::PackageGraph::get(db)
            .packages(db)
            .iter()
            .map(|p| p.name.clone())
            .collect()
    }

    #[cfg(unix)]
    fn graph_e027(db: &yan_db::Database) -> Vec<PathBuf> {
        db.graph_diagnostics()
            .into_iter()
            .filter(|d| d.code == "E027")
            .map(|d| PathBuf::from(d.file))
            .collect()
    }

    /// A workspace whose `package.yag` goes away during a session joins the graph again once the
    /// manifest is back.
    #[cfg(unix)]
    #[test]
    fn a_workspace_whose_manifest_returns_joins_the_graph_again() {
        let temp = tempfile::tempdir().unwrap();
        let (mut db, root, entry, main) = served_project(&temp);
        let yag = root.join("package.yag");
        assert_eq!(graph_names(&db), [Some("@t/p".to_owned())]);
        std::fs::remove_file(&yag).unwrap();
        db.file(&entry, main);
        assert_eq!(graph_names(&db), Vec::<Option<String>>::new());
        std::fs::write(&yag, manifest("@t/p", "")).unwrap();
        db.file(&entry, main);
        assert_eq!(graph_names(&db), [Some("@t/p".to_owned())]);
    }

    /// A workspace whose `package.yag` comes back takes back the member that stood as its own
    /// workspace while the manifest was gone (#3433).
    #[cfg(unix)]
    #[test]
    fn a_returning_workspace_takes_its_members_back() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(root.join("a/src")).unwrap();
        let yag = root.join("package.yag");
        let ws = manifest("@t/p", ", members=[\"a\"]");
        std::fs::write(&yag, &ws).unwrap();
        std::fs::write(root.join("a/package.yag"), manifest("@t/a", "")).unwrap();
        std::fs::write(
            root.join("a/src/m.yag"),
            "pub def g() -> int:\n    return 2\n",
        )
        .unwrap();
        let entry = root.join("src/main.yag");
        let main = "pub def f() -> int:\n    return 1\n";
        std::fs::write(&entry, main).unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        let roles = |db: &yan_db::Database| {
            let mut r: Vec<_> = yan_db::PackageGraph::get(db)
                .packages(db)
                .iter()
                .map(|p| (p.name.clone(), p.role, p.workspace.clone()))
                .collect();
            r.sort_by(|a, b| a.0.cmp(&b.0));
            r
        };
        let a = |role| (Some("@t/a".to_owned()), role, root.clone());
        let p = (Some("@t/p".to_owned()), yan_db::Role::Root, root.clone());
        assert_eq!(roles(&db), [a(yan_db::Role::Member), p.clone()]);
        std::fs::remove_file(&yag).unwrap();
        db.file(&entry, main);
        assert_eq!(
            roles(&db),
            [(Some("@t/a".to_owned()), yan_db::Role::Root, root.join("a"))]
        );
        std::fs::write(&yag, &ws).unwrap();
        db.file(&entry, main);
        assert_eq!(roles(&db), [a(yan_db::Role::Member), p]);
    }

    /// Two workspaces that pin one archive each resolve their requirement to it, though the
    /// database holds the archive's package once, for the workspace it met first (RFC 0176 D1).
    #[test]
    fn two_workspaces_pinning_one_archive_each_resolve_to_it() {
        install();
        let d = tmp("shared-pin");
        let dep = d.join("dep");
        std::fs::create_dir_all(dep.join("src")).unwrap();
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", "")).unwrap();
        let mut db = yan_db::Database::new(false, false);
        for w in ["one", "two"] {
            let root = d.join(w);
            std::fs::create_dir_all(root.join("src")).unwrap();
            let needs = ", dependencies={\"dep\": \"@t/dep 0.1.0\"}";
            std::fs::write(
                root.join("package.yag"),
                manifest(&format!("@t/{w}"), needs),
            )
            .unwrap();
            let lock = format!("[[package]]\npath = '{}'\n", dep.display());
            std::fs::write(root.join("yan.lock"), lock).unwrap();
            let entry = root.join("src/main.yag");
            std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
            db.open(&entry).unwrap();
        }
        let packages = yan_db::PackageGraph::get(&db).packages(&db);
        assert_eq!(packages.iter().filter(|p| p.root == dep).count(), 1);
        for w in ["one", "two"] {
            let root = packages.iter().find(|p| p.root == d.join(w)).unwrap();
            let found: Vec<_> = yan_db::dependency_roots(packages, root)
                .into_iter()
                .map(|(_, p)| p.map(|p| p.root.clone()))
                .collect();
            assert_eq!(found, [Some(dep.clone())], "{w}");
        }
    }

    /// A shared archive's own requirements resolve by the pins of the workspace that asks: two
    /// workspaces pin one archive `x` and different compatible versions of its dependency `y`,
    /// and each reaches its own `y` through `x` (#3591).
    #[test]
    fn a_shared_archive_resolves_its_dependencies_by_the_asking_workspace() {
        install();
        let d = tmp("shared-transitive");
        let x = d.join("x");
        std::fs::create_dir_all(x.join("src")).unwrap();
        let needs = ", dependencies={\"y\": \"@t/y 0.1.0\"}";
        std::fs::write(x.join("package.yag"), manifest("@t/x", needs)).unwrap();
        for (dir, version) in [("y1", "0.1.0"), ("y2", "0.1.1")] {
            let y = d.join(dir);
            std::fs::create_dir_all(y.join("src")).unwrap();
            std::fs::write(
                y.join("package.yag"),
                format!(
                    "package: Package = Package(name=\"@t/y\", version=\"{version}\", yan=\"1.x\", platform=\"cli\")\n"
                ),
            )
            .unwrap();
        }
        let mut db = yan_db::Database::new(false, false);
        for (w, y) in [("one", "y1"), ("two", "y2")] {
            let root = d.join(w);
            std::fs::create_dir_all(root.join("src")).unwrap();
            let needs = ", dependencies={\"x\": \"@t/x 0.1.0\"}";
            std::fs::write(
                root.join("package.yag"),
                manifest(&format!("@t/{w}"), needs),
            )
            .unwrap();
            let lock = format!(
                "[[package]]\npath = '{}'\n\n[[package]]\npath = '{}'\n",
                x.display(),
                d.join(y).display()
            );
            std::fs::write(root.join("yan.lock"), lock).unwrap();
            let entry = root.join("src/main.yag");
            std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
            db.open(&entry).unwrap();
        }
        let packages = yan_db::PackageGraph::get(&db).packages(&db);
        let shared = packages.iter().find(|p| p.root == x).unwrap();
        for (w, y) in [("one", "y1"), ("two", "y2")] {
            let found: Vec<_> = yan_db::dependency_roots_in(packages, &d.join(w), shared)
                .into_iter()
                .map(|(_, p)| p.map(|p| p.root.clone()))
                .collect();
            assert_eq!(found, [Some(d.join(y))], "{w}");
        }
    }

    /// Beneath a served root, a pin written with `..` resolves to the package another workspace
    /// of the session already holds (#3509).
    #[cfg(unix)]
    #[test]
    fn a_served_pin_written_with_dotdot_resolves_to_a_held_package() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let served = temp.path().join("served");
        let dep = served.join("dep");
        std::fs::create_dir_all(dep.join("src")).unwrap();
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", "")).unwrap();
        let dep_entry = dep.join("src/main.yag");
        std::fs::write(&dep_entry, "pub def g() -> int:\n    return 2\n").unwrap();
        let app = served.join("app");
        std::fs::create_dir_all(app.join("src")).unwrap();
        let needs = ", dependencies={\"dep\": \"@t/dep 0.1.0\"}";
        std::fs::write(app.join("package.yag"), manifest("@t/app", needs)).unwrap();
        std::fs::write(app.join("yan.lock"), "[[package]]\npath = '../dep'\n").unwrap();
        let entry = app.join("src/main.yag");
        std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&served);
        db.open(&dep_entry).unwrap();
        db.open(&entry).unwrap();
        let packages = yan_db::PackageGraph::get(&db).packages(&db);
        let root = packages.iter().find(|p| p.root == app).unwrap();
        let found: Vec<_> = yan_db::dependency_roots(packages, root)
            .into_iter()
            .map(|(_, p)| p.map(|p| p.root.clone()))
            .collect();
        assert_eq!(found, [Some(dep)]);
    }

    /// A member's requirement on the root binds to the root, so a root below its minimum is
    /// E335 on the member, as `yan lock` reports it.
    #[test]
    fn a_member_requiring_more_than_the_root_is_e335() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(root.join("a/src")).unwrap();
        std::fs::write(
            root.join("package.yag"),
            manifest("@t/p", ", members=[\"a\"]"),
        )
        .unwrap();
        let needs = ", dependencies={\"p\": \"@t/p 0.1.5\"}";
        std::fs::write(root.join("a/package.yag"), manifest("@t/a", needs)).unwrap();
        let entry = root.join("src/main.yag");
        std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        let e335: Vec<_> = db
            .graph_diagnostics()
            .into_iter()
            .filter(|d| d.code == "E335")
            .map(|d| PathBuf::from(d.file))
            .collect();
        assert_eq!(e335, [root.join("a/package.yag")]);
    }

    /// A pinned package's requirement on the root holds its minimum too, so a stale lock whose
    /// package needs more than the root is E335, on the manifest of the workspace that pins it.
    #[test]
    fn a_pinned_package_requiring_more_than_the_root_is_e335() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        let dep = temp.path().join("dep");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(dep.join("src")).unwrap();
        let needs = ", dependencies={\"dep\": \"@t/dep 0.1.0\"}";
        std::fs::write(root.join("package.yag"), manifest("@t/p", needs)).unwrap();
        let back = ", dependencies={\"p\": \"@t/p 0.1.5\"}";
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", back)).unwrap();
        let lock = format!("[[package]]\npath = '{}'\n", dep.display());
        std::fs::write(root.join("yan.lock"), lock).unwrap();
        let entry = root.join("src/main.yag");
        std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
        let mut db = yan_db::Database::new(false, false);
        db.open(&entry).unwrap();
        let e335: Vec<_> = db
            .graph_diagnostics()
            .into_iter()
            .filter(|d| d.code == "E335")
            .map(|d| PathBuf::from(d.file))
            .collect();
        assert_eq!(e335, [root.join("package.yag")]);
    }

    /// A foreign package that two workspaces pin is consented to by each one's own root
    /// (R1018): the one that does not name it gets E023, whichever was opened first.
    #[test]
    fn each_workspace_pinning_a_foreign_package_must_consent_to_it() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let dep = temp.path().join("dep");
        std::fs::create_dir_all(dep.join("ffi")).unwrap();
        let caps = ", capabilities=[\"io\", \"c\"]";
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", caps)).unwrap();
        let ext = "unsafe extern \"C\" lib c link \"c\"\n  safe getpid() -> c_int uses none\n";
        std::fs::write(dep.join("ffi/z.yn"), ext).unwrap();
        let lock = format!("[[package]]\npath = '{}'\n", dep.display());
        let main = "pub def f() -> int:\n    return 1\n";
        let mut entries = Vec::new();
        for (name, extra) in [("a", ", allow_ffi=[\"@t/dep\"]"), ("b", "")] {
            let root = temp.path().join(name);
            std::fs::create_dir_all(root.join("src")).unwrap();
            let needs = format!(", dependencies={{\"dep\": \"@t/dep 0.1.0\"}}{extra}");
            std::fs::write(
                root.join("package.yag"),
                manifest(&format!("@t/{name}"), &needs),
            )
            .unwrap();
            std::fs::write(root.join("yan.lock"), &lock).unwrap();
            let entry = root.join("src/main.yag");
            std::fs::write(&entry, main).unwrap();
            entries.push(entry);
        }
        let e023 = |order: &[usize]| {
            let mut db = yan_db::Database::new(false, false);
            for &i in order {
                db.open(&entries[i]).unwrap();
            }
            let mut at: Vec<_> = db
                .graph_diagnostics()
                .into_iter()
                .filter(|d| d.code == "E023")
                .map(|d| PathBuf::from(d.file))
                .collect();
            at.dedup();
            at
        };
        let b = temp.path().join("b/package.yag");
        assert_eq!(e023(&[0, 1]), std::slice::from_ref(&b));
        assert_eq!(e023(&[1, 0]), std::slice::from_ref(&b));
    }

    /// A member listed under several spellings of one directory is one member of the workspace.
    #[test]
    fn a_member_listed_under_several_spellings_is_one_package() {
        let d = tmp("twice");
        std::fs::create_dir_all(d.join("a")).unwrap();
        let members = ", members=[\"a\", \"./a\", \"a/../a\"]";
        std::fs::write(d.join("package.yag"), manifest("@t/root", members)).unwrap();
        std::fs::write(d.join("a/package.yag"), manifest("@t/a", "")).unwrap();
        let names: Vec<_> = packages(&d).into_iter().map(|p| p.name).collect();
        assert_eq!(names, [Some("@t/root".into()), Some("@t/a".into())]);
        // The compiler's graph around a file, which `yan check` reads, holds it once too.
        let around: Vec<_> = around_dir(&d).into_iter().map(|p| p.name).collect();
        assert_eq!(around, names);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// One archive pinned by two workspaces is checked against each workspace's root: the
    /// workspace whose root is below the archive's minimum has E335, the other none.
    #[test]
    fn a_shared_pinned_package_is_checked_against_each_root() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let dep = temp.path().join("dep");
        std::fs::create_dir_all(dep.join("src")).unwrap();
        let back = ", dependencies={\"p\": \"@t/p 0.1.5\"}";
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", back)).unwrap();
        let needs = ", dependencies={\"dep\": \"@t/dep 0.1.0\"}";
        let mut db = yan_db::Database::new(false, false);
        for (w, version) in [("new", "0.1.5"), ("old", "0.1.0")] {
            let root = temp.path().join(w);
            std::fs::create_dir_all(root.join("src")).unwrap();
            let text = manifest("@t/p", needs)
                .replace("version=\"0.1.0\"", &format!("version=\"{version}\""));
            std::fs::write(root.join("package.yag"), text).unwrap();
            let lock = format!("[[package]]\npath = '{}'\n", dep.display());
            std::fs::write(root.join("yan.lock"), lock).unwrap();
            let entry = root.join("src/main.yag");
            std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
            db.open(&entry).unwrap();
        }
        let e335: Vec<_> = db
            .graph_diagnostics()
            .into_iter()
            .filter(|d| d.code == "E335")
            .map(|d| PathBuf::from(d.file))
            .collect();
        assert_eq!(e335, [temp.path().join("old/package.yag")]);
    }

    /// Two members with one name and compatibility major are E345 on each `package.yag`.
    #[test]
    fn duplicate_members_are_e345_on_each_manifest() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        for m in ["a", "b"] {
            std::fs::create_dir_all(root.join(m).join("src")).unwrap();
            std::fs::write(root.join(m).join("package.yag"), manifest("@t/x", "")).unwrap();
        }
        std::fs::create_dir_all(root.join("src")).unwrap();
        let members = ", members=[\"a\", \"b\"]";
        std::fs::write(root.join("package.yag"), manifest("@t/p", members)).unwrap();
        let entry = root.join("src/main.yag");
        std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        let mut e345: Vec<_> = db
            .graph_diagnostics()
            .into_iter()
            .filter(|d| d.code == "E345")
            .map(|d| PathBuf::from(d.file))
            .collect();
        e345.sort();
        assert_eq!(
            e345,
            [root.join("a/package.yag"), root.join("b/package.yag")]
        );
    }

    /// A member listed only as `a/../a` is one package with the `a` its files are opened from,
    /// so it is not a duplicate of itself.
    #[test]
    fn a_member_spelled_through_its_parent_is_not_e345() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("a/src")).unwrap();
        std::fs::create_dir_all(root.join("src")).unwrap();
        let members = ", members=[\"a/../a\"]";
        std::fs::write(root.join("package.yag"), manifest("@t/p", members)).unwrap();
        std::fs::write(root.join("a/package.yag"), manifest("@t/a", "")).unwrap();
        let entry = root.join("a/src/lib.yag");
        std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        let codes: Vec<_> = db.graph_diagnostics().into_iter().map(|d| d.code).collect();
        assert!(!codes.iter().any(|c| c == "E345"), "{codes:?}");
    }

    #[cfg(unix)]
    #[test]
    fn a_member_through_a_symlinked_parent_is_its_own_package() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        for d in ["b/src", "x/child", "x/b/src", "src"] {
            std::fs::create_dir_all(root.join(d)).unwrap();
        }
        std::os::unix::fs::symlink(root.join("x/child"), root.join("link")).unwrap();
        let members = ", members=[\"link/../b\", \"b\"]";
        std::fs::write(root.join("package.yag"), manifest("@t/p", members)).unwrap();
        std::fs::write(root.join("b/package.yag"), manifest("@t/b", "")).unwrap();
        std::fs::write(root.join("x/b/package.yag"), manifest("@t/xb", "")).unwrap();
        let entry = root.join("b/src/lib.yag");
        std::fs::write(&entry, "pub def f() -> int:\n    return 1\n").unwrap();
        let mut db = yan_db::Database::new(false, false);
        db.open(&entry).unwrap();
        let names: Vec<_> = by_name(&db).into_iter().map(|p| p.0).collect();
        assert!(names.contains(&"@t/b".to_owned()), "{names:?}");
        assert!(names.contains(&"@t/xb".to_owned()), "{names:?}");
        let codes: Vec<_> = db.graph_diagnostics().into_iter().map(|d| d.code).collect();
        assert!(!codes.iter().any(|c| c == "E345"), "{codes:?}");
    }

    /// Each package's name, role and workspace, by name.
    fn by_name(db: &yan_db::Database) -> Vec<(String, yan_db::Role, PathBuf)> {
        let mut r: Vec<_> = yan_db::PackageGraph::get(db)
            .packages(db)
            .iter()
            .map(|p| {
                (
                    p.name.clone().unwrap_or_default(),
                    p.role,
                    p.workspace.clone(),
                )
            })
            .collect();
        r.sort_by(|a, b| a.0.cmp(&b.0));
        r
    }

    /// A served workspace at `project` with member `a`, `extra` added to its manifest; the
    /// database has its entry open.
    fn served_workspace(
        temp: &tempfile::TempDir,
        extra: &str,
    ) -> (yan_db::Database, PathBuf, PathBuf, &'static str, String) {
        install();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(root.join("a/src")).unwrap();
        let ws = manifest("@t/p", &format!(", members=[\"a\"]{extra}"));
        std::fs::write(root.join("package.yag"), &ws).unwrap();
        std::fs::write(root.join("a/package.yag"), manifest("@t/a", "")).unwrap();
        let entry = root.join("src/main.yag");
        let main = "pub def f() -> int:\n    return 1\n";
        std::fs::write(&entry, main).unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        (db, root, entry, main, ws)
    }

    /// A pin the returning workspace's lock shares with the member it takes back stays in the
    /// graph, now the returning workspace's (#3441).
    #[cfg(unix)]
    #[test]
    fn a_returning_workspace_keeps_the_pin_it_shares_with_its_member() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("dep/src")).unwrap();
        std::fs::write(root.join("dep/package.yag"), manifest("@t/dep", "")).unwrap();
        std::fs::create_dir_all(root.join("a")).unwrap();
        std::fs::write(root.join("yan.lock"), "[[package]]\npath = 'dep'\n").unwrap();
        std::fs::write(root.join("a/yan.lock"), "[[package]]\npath = '../dep'\n").unwrap();
        let (mut db, root, entry, main, ws) = served_workspace(&temp, "");
        let dep = |w: &Path| ("@t/dep".to_owned(), yan_db::Role::Locked, w.to_owned());
        assert!(by_name(&db).contains(&dep(&root)), "{:?}", by_name(&db));
        std::fs::remove_file(root.join("package.yag")).unwrap();
        db.file(&entry, main);
        assert!(
            by_name(&db).contains(&dep(&root.join("a"))),
            "{:?}",
            by_name(&db)
        );
        std::fs::write(root.join("package.yag"), &ws).unwrap();
        db.file(&entry, main);
        assert_eq!(
            by_name(&db),
            [
                ("@t/a".to_owned(), yan_db::Role::Member, root.clone()),
                dep(&root),
                ("@t/p".to_owned(), yan_db::Role::Root, root.clone()),
            ]
        );
    }

    /// A package the member that stood as its own workspace lists, which the returning
    /// workspace does not, is found again nested in it (#3441).
    #[cfg(unix)]
    #[test]
    fn a_returning_workspace_finds_again_what_its_member_listed() {
        let temp = tempfile::tempdir().unwrap();
        let (mut db, root, entry, main, ws) = served_workspace(&temp, "");
        std::fs::write(
            root.join("a/package.yag"),
            manifest("@t/a", ", members=[\"b\"]"),
        )
        .unwrap();
        std::fs::create_dir_all(root.join("a/b/src")).unwrap();
        std::fs::write(root.join("a/b/package.yag"), manifest("@t/b", "")).unwrap();
        std::fs::remove_file(root.join("package.yag")).unwrap();
        db.file(&entry, main);
        let inner = root.join("a");
        assert_eq!(
            by_name(&db),
            [
                ("@t/a".to_owned(), yan_db::Role::Root, inner.clone()),
                ("@t/b".to_owned(), yan_db::Role::Member, inner),
            ]
        );
        std::fs::write(root.join("package.yag"), &ws).unwrap();
        db.file(&entry, main);
        assert_eq!(
            by_name(&db),
            [
                ("@t/a".to_owned(), yan_db::Role::Member, root.clone()),
                ("@t/b".to_owned(), yan_db::Role::Nested, root.clone()),
                ("@t/p".to_owned(), yan_db::Role::Root, root.clone()),
            ]
        );
    }

    /// A workspace inside the returning one that it does not list is taken in too: a directory
    /// inside a workspace is not a workspace root (#3441).
    #[cfg(unix)]
    #[test]
    fn a_returning_workspace_takes_in_a_workspace_it_does_not_list() {
        let temp = tempfile::tempdir().unwrap();
        let (mut db, root, entry, main, ws) = served_workspace(&temp, "");
        std::fs::create_dir_all(root.join("c/src")).unwrap();
        std::fs::write(root.join("c/package.yag"), manifest("@t/c", "")).unwrap();
        let other = root.join("c/src/m.yag");
        let m = "pub def g() -> int:\n    return 2\n";
        std::fs::write(&other, m).unwrap();
        std::fs::remove_file(root.join("package.yag")).unwrap();
        db.open(&other).unwrap();
        db.file(&entry, main);
        assert!(
            by_name(&db).contains(&("@t/c".to_owned(), yan_db::Role::Root, root.join("c"))),
            "{:?}",
            by_name(&db)
        );
        std::fs::write(root.join("package.yag"), &ws).unwrap();
        db.file(&entry, main);
        assert_eq!(
            by_name(&db),
            [
                ("@t/a".to_owned(), yan_db::Role::Member, root.clone()),
                ("@t/c".to_owned(), yan_db::Role::Nested, root.clone()),
                ("@t/p".to_owned(), yan_db::Role::Root, root.clone()),
            ]
        );
    }

    /// Each package's root, with its workspace and whether it is refused.
    fn refused_roots(db: &yan_db::Database) -> Vec<(PathBuf, PathBuf, bool)> {
        let mut r: Vec<_> = yan_db::PackageGraph::get(db)
            .packages(db)
            .iter()
            .map(|p| (p.root.clone(), p.workspace.clone(), !p.refused.is_empty()))
            .collect();
        r.sort();
        r
    }

    /// A refused pin of the member that stood as its own workspace, which the returning workspace
    /// does not pin, stays refused under the returning workspace until the reader accepts its
    /// manifest (#3452).
    #[cfg(unix)]
    #[test]
    fn a_returning_workspace_keeps_a_refusal_it_does_not_pin() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("dep/src")).unwrap();
        let outside = temp.path().join("outside.yag");
        std::fs::write(&outside, manifest("@t/dep", "")).unwrap();
        let dep_yag = root.join("dep/package.yag");
        std::os::unix::fs::symlink(&outside, &dep_yag).unwrap();
        std::fs::create_dir_all(root.join("a")).unwrap();
        std::fs::write(root.join("a/yan.lock"), "[[package]]\npath = '../dep'\n").unwrap();
        let (mut db, root, entry, main, ws) = served_workspace(&temp, "");
        std::fs::remove_file(root.join("package.yag")).unwrap();
        db.file(&entry, main);
        let dep = |w: &Path, refused| (root.join("dep"), w.to_owned(), refused);
        assert!(
            refused_roots(&db).contains(&dep(&root.join("a"), true)),
            "{:?}",
            refused_roots(&db)
        );
        std::fs::write(root.join("package.yag"), &ws).unwrap();
        db.file(&entry, main);
        assert!(
            refused_roots(&db).contains(&dep(&root, true)),
            "{:?}",
            refused_roots(&db)
        );
        assert_eq!(graph_e027(&db), std::slice::from_ref(&dep_yag));
        std::fs::remove_file(&dep_yag).unwrap();
        std::fs::write(&dep_yag, manifest("@t/dep", "")).unwrap();
        db.file(&entry, main);
        assert_eq!(graph_e027(&db), Vec::<PathBuf>::new());
    }

    /// A workspace taken in while its manifest is gone is still watched by the one that took it,
    /// so the manifest's return finds the package again (#3452).
    #[cfg(unix)]
    #[test]
    fn a_workspace_taken_in_without_its_manifest_is_found_when_it_returns() {
        let temp = tempfile::tempdir().unwrap();
        let (mut db, root, entry, main, ws) = served_workspace(&temp, "");
        std::fs::create_dir_all(root.join("c/src")).unwrap();
        let c_yag = root.join("c/package.yag");
        std::fs::write(&c_yag, manifest("@t/c", "")).unwrap();
        let other = root.join("c/src/m.yag");
        let m = "pub def g() -> int:\n    return 2\n";
        std::fs::write(&other, m).unwrap();
        std::fs::remove_file(root.join("package.yag")).unwrap();
        db.open(&other).unwrap();
        db.file(&entry, main);
        let c = |role, w: PathBuf| ("@t/c".to_owned(), role, w);
        assert!(
            by_name(&db).contains(&c(yan_db::Role::Root, root.join("c"))),
            "{:?}",
            by_name(&db)
        );
        // A change to `a`, checked before `c`, builds `a` again first, and that build takes `c`
        // in while its manifest is gone.
        std::fs::remove_file(&c_yag).unwrap();
        std::fs::write(root.join("package.yag"), &ws).unwrap();
        std::fs::write(root.join("a/package.yag"), manifest("@t/a", "")).unwrap();
        db.file(&entry, main);
        db.file(&entry, main);
        assert!(
            !by_name(&db).iter().any(|p| p.0 == "@t/c"),
            "{:?}",
            by_name(&db)
        );
        std::fs::write(&c_yag, manifest("@t/c", "")).unwrap();
        db.file(&entry, main);
        assert!(
            by_name(&db).contains(&c(yan_db::Role::Nested, root.clone())),
            "{:?}",
            by_name(&db)
        );
    }

    /// As above, with `c` taken in before any check stamped its files: the files of its packages
    /// still go to the workspace that took it.
    #[test]
    fn a_workspace_taken_in_before_its_first_check_is_found_when_it_returns() {
        let temp = tempfile::tempdir().unwrap();
        let (mut db, root, entry, main, ws) = served_workspace(&temp, "");
        std::fs::create_dir_all(root.join("c/src")).unwrap();
        let c_yag = root.join("c/package.yag");
        std::fs::write(&c_yag, manifest("@t/c", "")).unwrap();
        let other = root.join("c/src/m.yag");
        std::fs::write(&other, "pub def g() -> int:\n    return 2\n").unwrap();
        std::fs::remove_file(root.join("package.yag")).unwrap();
        db.file(&entry, main);
        db.open(&other).unwrap();
        std::fs::remove_file(&c_yag).unwrap();
        std::fs::write(root.join("package.yag"), &ws).unwrap();
        std::fs::write(root.join("a/package.yag"), manifest("@t/a", "")).unwrap();
        db.file(&entry, main);
        db.file(&entry, main);
        assert!(
            !by_name(&db).iter().any(|p| p.0 == "@t/c"),
            "{:?}",
            by_name(&db)
        );
        std::fs::write(&c_yag, manifest("@t/c", "")).unwrap();
        db.file(&entry, main);
        assert!(
            by_name(&db).contains(&("@t/c".to_owned(), yan_db::Role::Nested, root.clone())),
            "{:?}",
            by_name(&db)
        );
    }

    /// A member listed outside its workspace root, as `../dep`, is built again as a workspace of
    /// its own when the root's manifest goes, not dropped.
    #[test]
    fn a_member_outside_its_root_stays_when_the_root_manifest_goes() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("app/src")).unwrap();
        std::fs::create_dir_all(root.join("dep/src")).unwrap();
        let app_yag = root.join("app/package.yag");
        std::fs::write(&app_yag, manifest("@t/app", ", members=[\"../dep\"]")).unwrap();
        std::fs::write(root.join("dep/package.yag"), manifest("@t/dep", "")).unwrap();
        let entry = root.join("app/src/main.yag");
        let main = "pub def f() -> int:\n    return 1\n";
        std::fs::write(&entry, main).unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        db.file(&entry, main);
        let dep = |role, w: PathBuf| ("@t/dep".to_owned(), role, w);
        assert!(
            by_name(&db).contains(&dep(yan_db::Role::Member, root.join("app"))),
            "{:?}",
            by_name(&db)
        );
        std::fs::remove_file(&app_yag).unwrap();
        db.file(&entry, main);
        assert!(
            by_name(&db).contains(&dep(yan_db::Role::Root, root.join("dep"))),
            "{:?}",
            by_name(&db)
        );
    }

    /// The graph a fresh session builds when asked about `entries` in order.
    fn fresh(
        confined: Option<&Path>,
        entries: &[(&Path, &str)],
    ) -> Vec<(String, yan_db::Role, PathBuf)> {
        let mut db = yan_db::Database::new(false, false);
        if let Some(root) = confined {
            db = db.confined(root);
        }
        for (entry, text) in entries {
            db.open(entry).unwrap();
            db.file(entry, text);
        }
        by_name(&db)
    }

    /// The root manifest's return takes back a member outside its directory, as a fresh session
    /// finds it (#3509).
    #[test]
    fn a_member_outside_its_root_rejoins_when_the_root_manifest_returns() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("app/src")).unwrap();
        std::fs::create_dir_all(root.join("dep/src")).unwrap();
        let app_yag = root.join("app/package.yag");
        let app = manifest("@t/app", ", members=[\"../dep\"]");
        std::fs::write(&app_yag, &app).unwrap();
        std::fs::write(root.join("dep/package.yag"), manifest("@t/dep", "")).unwrap();
        let entry = root.join("app/src/main.yag");
        let main = "pub def f() -> int:\n    return 1\n";
        std::fs::write(&entry, main).unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        db.file(&entry, main);
        std::fs::remove_file(&app_yag).unwrap();
        db.file(&entry, main);
        std::fs::write(&app_yag, &app).unwrap();
        db.file(&entry, main);
        let dep = ("@t/dep".to_owned(), yan_db::Role::Member, root.join("app"));
        assert!(by_name(&db).contains(&dep), "{:?}", by_name(&db));
        assert_eq!(by_name(&db), fresh(Some(&root), &[(&entry, main)]));
    }

    /// A package only the lock pinned leaves the graph once the lock no longer pins it (#3509).
    #[test]
    fn a_package_the_lock_stops_pinning_leaves_the_graph() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        let dep = temp.path().join("dep");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(dep.join("src")).unwrap();
        std::fs::write(root.join("package.yag"), manifest("@t/p", "")).unwrap();
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", "")).unwrap();
        let lock = format!("[[package]]\npath = '{}'\n", dep.display());
        std::fs::write(root.join("yan.lock"), lock).unwrap();
        let entry = root.join("src/main.yag");
        let main = "pub def f() -> int:\n    return 1\n";
        std::fs::write(&entry, main).unwrap();
        let mut db = yan_db::Database::new(false, false);
        db.open(&entry).unwrap();
        db.file(&entry, main);
        let pinned = |db: &yan_db::Database| by_name(db).iter().any(|p| p.0 == "@t/dep");
        assert!(pinned(&db), "{:?}", by_name(&db));
        std::fs::write(root.join("yan.lock"), "").unwrap();
        db.file(&entry, main);
        assert!(!pinned(&db), "{:?}", by_name(&db));
        assert_eq!(by_name(&db), fresh(None, &[(&entry, main)]));
    }

    /// A pinned package whose manifest goes and comes back under a pin the lock keeps rejoins
    /// the graph, as a fresh session finds it (#3509).
    #[test]
    fn a_pinned_package_whose_manifest_returns_rejoins_the_graph() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        let dep = temp.path().join("dep");
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(dep.join("src")).unwrap();
        std::fs::write(root.join("package.yag"), manifest("@t/p", "")).unwrap();
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", "")).unwrap();
        let lock = format!("[[package]]\npath = '{}'\n", dep.display());
        std::fs::write(root.join("yan.lock"), lock).unwrap();
        let entry = root.join("src/main.yag");
        let main = "pub def f() -> int:\n    return 1\n";
        std::fs::write(&entry, main).unwrap();
        let mut db = yan_db::Database::new(false, false);
        db.open(&entry).unwrap();
        db.file(&entry, main);
        let pinned = |db: &yan_db::Database| by_name(db).iter().any(|p| p.0 == "@t/dep");
        assert!(pinned(&db), "{:?}", by_name(&db));
        std::fs::remove_file(dep.join("package.yag")).unwrap();
        db.file(&entry, main);
        assert!(!pinned(&db), "{:?}", by_name(&db));
        std::fs::write(dep.join("package.yag"), manifest("@t/dep", "")).unwrap();
        db.file(&entry, main);
        assert!(pinned(&db), "{:?}", by_name(&db));
        assert_eq!(by_name(&db), fresh(None, &[(&entry, main)]));
    }

    /// A member whose manifest goes after its returning root took it in leaves the graph, as a
    /// fresh session finds it (#3509).
    #[test]
    fn a_member_whose_manifest_goes_after_the_root_returns_leaves_the_graph() {
        let temp = tempfile::tempdir().unwrap();
        let (mut db, root, entry, main, ws) = served_workspace(&temp, "");
        std::fs::remove_file(root.join("package.yag")).unwrap();
        db.file(&entry, main);
        std::fs::write(root.join("package.yag"), &ws).unwrap();
        db.file(&entry, main);
        std::fs::remove_file(root.join("a/package.yag")).unwrap();
        db.file(&entry, main);
        assert!(
            !by_name(&db).iter().any(|p| p.0 == "@t/a"),
            "{:?}",
            by_name(&db)
        );
        assert_eq!(by_name(&db), fresh(Some(&root), &[(&entry, main)]));
    }

    /// An edit to a member that became a workspace of its own when its root's manifest went is
    /// read at the next check (#3509).
    #[test]
    fn an_edit_to_a_member_left_on_its_own_is_read() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        std::fs::create_dir_all(root.join("app/src")).unwrap();
        std::fs::create_dir_all(root.join("dep/src")).unwrap();
        let app_yag = root.join("app/package.yag");
        std::fs::write(&app_yag, manifest("@t/app", ", members=[\"../dep\"]")).unwrap();
        std::fs::write(root.join("dep/package.yag"), manifest("@t/dep", "")).unwrap();
        let entry = root.join("app/src/main.yag");
        let main = "pub def f() -> int:\n    return 1\n";
        std::fs::write(&entry, main).unwrap();
        let mut db = yan_db::Database::new(false, false).confined(&root);
        db.open(&entry).unwrap();
        db.file(&entry, main);
        std::fs::remove_file(&app_yag).unwrap();
        db.file(&entry, main);
        std::fs::write(root.join("dep/package.yag"), manifest("@t/dep2", "")).unwrap();
        db.file(&entry, main);
        assert!(
            by_name(&db).iter().any(|p| p.0 == "@t/dep2"),
            "{:?}",
            by_name(&db)
        );
    }

    /// A `package.yag` that becomes a link whose target is gone keeps its package, as E027 on the
    /// manifest with its modules stopped (R1414).
    #[cfg(unix)]
    #[test]
    fn a_manifest_that_becomes_a_dangling_link_is_e027() {
        let temp = tempfile::tempdir().unwrap();
        let (mut db, root, entry, main) = served_project(&temp);
        let yag = root.join("package.yag");
        assert_eq!(graph_e027(&db), Vec::<PathBuf>::new());
        std::fs::remove_file(&yag).unwrap();
        std::os::unix::fs::symlink(temp.path().join("gone.yag"), &yag).unwrap();
        let f = db.file(&entry, main);
        assert_eq!(graph_e027(&db), std::slice::from_ref(&yag));
        let Ok(yan_db::Loaded::Stopped(d)) = yan_db::load(&db, f) else {
            panic!("the module stops");
        };
        assert!(d.iter().any(|d| d.code == "E027"), "{d:?}");
    }

    /// A refused `package.yag` that the reader accepts again ends its E027, even when what it now
    /// holds is no manifest and the package leaves the graph.
    #[cfg(unix)]
    #[test]
    fn a_refused_manifest_that_reads_again_as_no_manifest_ends_its_e027() {
        let temp = tempfile::tempdir().unwrap();
        let (mut db, root, entry, main) = served_project(&temp);
        let yag = root.join("package.yag");
        let outside = temp.path().join("outside.yag");
        std::fs::write(&outside, manifest("@t/p", "")).unwrap();
        std::fs::remove_file(&yag).unwrap();
        std::os::unix::fs::symlink(&outside, &yag).unwrap();
        db.file(&entry, main);
        assert_eq!(graph_e027(&db), std::slice::from_ref(&yag));
        std::fs::remove_file(&yag).unwrap();
        std::fs::write(&yag, "").unwrap();
        db.file(&entry, main);
        assert_eq!(graph_e027(&db), Vec::<PathBuf>::new());
    }

    /// A `yan.lock` rewritten to the same size with its modification time set back is still read
    /// again, so a rewrite the reader refuses is E027 from the next check.
    #[cfg(unix)]
    #[test]
    fn a_same_size_rewrite_with_its_old_time_is_read_again() {
        let temp = tempfile::tempdir().unwrap();
        let lock = temp.path().join("project/yan.lock");
        std::fs::create_dir_all(temp.path().join("project")).unwrap();
        std::fs::write(&lock, "\n\n").unwrap();
        let (mut db, _, entry, main) = served_project(&temp);
        assert_eq!(graph_e027(&db), Vec::<PathBuf>::new());
        let was = std::fs::metadata(&lock).unwrap().modified().unwrap();
        std::fs::write(&lock, [0xff, 0xfe]).unwrap();
        std::fs::File::options()
            .write(true)
            .open(&lock)
            .unwrap()
            .set_modified(was)
            .unwrap();
        db.file(&entry, main);
        assert_eq!(graph_e027(&db), [lock]);
    }

    /// Lexical resolution keeps a `./` start while the path stays beneath it.
    #[test]
    fn lexical_keeps_the_dot_root() {
        let l = |p: &str| lexical(Path::new(p));
        assert_eq!(l("."), Path::new("."));
        assert_eq!(l("./"), Path::new("."));
        assert_eq!(l("./a/../b"), Path::new("./b"));
        assert_eq!(l("./a/.."), Path::new("."));
        assert_eq!(l("./.."), Path::new(".."));
        assert_eq!(l("./../x"), Path::new("../x"));
        assert_eq!(l("a/../.."), Path::new(".."));
        assert_eq!(l("../.."), Path::new("../.."));
        assert_eq!(l("/r/a/../b"), Path::new("/r/b"));
    }

    /// A served root written from `.` (as `yan mcp` serves the working directory) keeps its
    /// package and modules in the graph.
    #[test]
    fn a_dot_form_served_root_keeps_its_package() {
        let temp = tempfile::Builder::new()
            .prefix("yan-graph-dot-")
            .tempdir_in(".")
            .unwrap();
        let served = Path::new(".").join(temp.path().file_name().unwrap());
        std::fs::create_dir_all(served.join("src")).unwrap();
        std::fs::write(served.join("package.yag"), manifest("@t/dot", "")).unwrap();
        std::fs::write(
            served.join("src/lib.yag"),
            "pub def f() -> int:\n    return 1\n",
        )
        .unwrap();
        let g = around_scoped(&served.join("src/main.yag"), Some(&served));
        let names: Vec<_> = g.iter().map(|p| p.name.as_deref()).collect();
        assert_eq!(names, [Some("@t/dot")]);
        assert_eq!(g[0].root, served);
        assert_eq!(g[0].modules.len(), 1);
    }

    #[test]
    fn a_script_outside_any_package_has_no_graph() {
        let d = tmp("lone");
        assert!(around(&d.join("s.yn")).is_empty());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// A pinned archive whose stored copy fails verification is the store's E020 on `yan.lock`,
    /// kept on the workspace root so its modules stop, not a package dropped without a word.
    #[test]
    fn a_pinned_archive_that_fails_verification_is_e020_on_the_lock() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        std::fs::write(
            root.join("package.yag"),
            manifest("@t/root", ", capabilities=[]"),
        )
        .unwrap();
        let digest = crate::store::sha256(b"the archive the lock pins");
        let archives = root.join(".yan/store/archives");
        std::fs::create_dir_all(&archives).unwrap();
        std::fs::write(archives.join(format!("{digest}.zip")), b"other bytes").unwrap();
        std::fs::write(
            root.join("yan.lock"),
            format!(
                "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.0.0\"\ndigest = \"sha256:{digest}\"\n"
            ),
        )
        .unwrap();
        let g = packages(root);
        assert_eq!(g.len(), 1);
        let codes: Vec<(String, PathBuf)> = yan_db::refusal_diagnostics(&g[0])
            .into_iter()
            .map(|d| (d.code, PathBuf::from(d.file)))
            .collect();
        assert_eq!(codes, vec![("E020".to_owned(), root.join("yan.lock"))]);
        let record = &crate::lock::records(root)[0];
        assert_eq!(locked_source(root, record).unwrap_err().code, "E020");
    }

    /// An editor session holds one database with no served root: a stored archive that fails
    /// verification stops the workspace's modules while it stays corrupt, and once it is repaired
    /// the next check goes on without a new session (#3480).
    #[test]
    fn an_editor_session_sees_a_repaired_archive() {
        install();
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        std::fs::write(
            root.join("package.yag"),
            manifest("@t/root", ", capabilities=[]"),
        )
        .unwrap();
        std::fs::write(root.join("m.yag"), "def f() -> int:\n    return 1\n").unwrap();
        let archive = crate::store::tests::zip_of(&[("package.yag", b"")]);
        let digest = crate::store::sha256(&archive);
        let stored = root.join(format!(".yan/store/archives/{digest}.zip"));
        std::fs::create_dir_all(stored.parent().unwrap()).unwrap();
        std::fs::write(&stored, b"other bytes").unwrap();
        std::fs::write(
            root.join("yan.lock"),
            format!(
                "format = 1\n\n[[package]]\nname = \"@a/b\"\nversion = \"1.0.0\"\ndigest = \"sha256:{digest}\"\n"
            ),
        )
        .unwrap();
        let module = root.join("m.yag");
        let text = std::fs::read_to_string(&module).unwrap();
        let mut db = yan_db::Database::new(false, false);
        let codes = |db: &mut yan_db::Database| -> Vec<String> {
            let f = db.file(&module, &text);
            yan_db::diagnostics(db, f)
                .as_ref()
                .unwrap()
                .iter()
                .filter(|d| d.severity == yan_diag::Severity::Error)
                .map(|d| d.code.clone())
                .collect()
        };
        assert_eq!(codes(&mut db), ["E020"]);
        assert_eq!(codes(&mut db), ["E020"], "a corrupt archive still stops");
        std::fs::write(&stored, &archive).unwrap();
        assert_eq!(codes(&mut db), Vec::<String>::new());
    }
}
