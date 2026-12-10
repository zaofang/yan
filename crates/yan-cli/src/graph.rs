//! The package graph the compiler reads (RFC 0079 D5): the workspace around a path, its members and
//! the packages `yan.lock` pins, found in the store, `vendor/` or an override.

use std::path::{Path, PathBuf};

use yan_db::{Package, Role};

use crate::lock::{manifest_at, parse_manifest, parse_records, records};

pub fn install() {
    yan_db::install_graph_builder(around_scoped);
}

fn manifest(root: &Path, served: Option<&Path>) -> Option<yan_elab::Manifest> {
    match served {
        Some(served) => {
            parse_manifest(&yan_rt::beneath::read_source(served, &root.join("package.yag")).ok()?)
        }
        None => manifest_at(root),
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
    let manifest = manifest(&root, served)?;
    let (modules, mut layout) = yan_db::scan_layout_scoped(&root, served);
    layout.extend(yan_db::dependency_issues(&root, &manifest, &modules));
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
        workspace: workspace.to_owned(),
        manifest,
        root,
    })
}

/// `path` with `.` and `..` resolved without reading the filesystem. A path written from `.`
/// keeps that start while it stays beneath it, so it still lies under a served root of `.`; one
/// that climbs above it starts with `..` and is refused by the confined reads.
fn lexical(path: &Path) -> PathBuf {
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
    let members: Vec<PathBuf> = root
        .manifest
        .members
        .iter()
        .map(|m| match served {
            Some(_) => lexical(&top.join(m)),
            None => top.join(m),
        })
        .collect();
    let mut out = vec![root];
    let nested = dir
        .ancestors()
        .take_while(|d| *d != top)
        .filter(|d| d.join("package.yag").is_file())
        .map(Path::to_owned);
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
    out.extend(locked(top, served));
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
        .filter(|d| d.join("package.yag").is_file())
        .last()
}

pub(crate) fn locked_source(
    top: &Path,
    r: &toml::Value,
) -> Result<Option<PathBuf>, Box<yan_diag::Diagnostic>> {
    let store = crate::registry::checked_store(top)?;
    Ok(pinned_source(
        top,
        r,
        Some(&crate::store::roots(top, store.as_deref())),
    ))
}

/// An override's directory, or the unpacked archive for the digest. Without store roots (a
/// served root) only workspace and in-root path dependencies resolve: registry lookup and
/// unpacking are ordinary CLI operations, not MCP grants.
fn pinned_source(top: &Path, r: &toml::Value, roots: Option<&[PathBuf]>) -> Option<PathBuf> {
    match r
        .get("path")
        .and_then(toml::Value::as_str)
        .filter(|p| !p.starts_with("git+"))
    {
        Some(p) => Some(top.join(p)),
        None => crate::store::source(roots?, r.get("digest")?.as_str()?)
            .ok()
            .flatten(),
    }
}

fn locked_package(
    top: &Path,
    r: &toml::Value,
    roots: Option<&[PathBuf]>,
    served: Option<&Path>,
) -> Option<Package> {
    let mut p = package(pinned_source(top, r, roots)?, top, Role::Locked, served)?;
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

/// The packages `yan.lock` pins whose source is on disk.
fn locked(top: &Path, served: Option<&Path>) -> Vec<Package> {
    let roots = served.is_none().then(|| {
        let store = crate::registry::configured_store(top);
        crate::store::roots(top, store.as_deref())
    });
    let records = match served {
        Some(root) => yan_rt::beneath::read_source(root, &top.join("yan.lock"))
            .map_or_else(|_| Vec::new(), |s| parse_records(&s)),
        None => records(top),
    };
    records
        .iter()
        .filter_map(|r| locked_package(top, r, roots.as_deref(), served))
        .collect()
}

/// The root of the workspace at `top`, its members and what its lock pins: the graph a locked build
/// checks (RFC 0079 D3), without the nested packages that only a module's position adds.
pub(crate) fn packages(top: &Path) -> Vec<Package> {
    let Some(root) = package(top.to_owned(), top, Role::Root, None) else {
        return Vec::new();
    };
    let mut out = vec![root.clone()];
    for m in &root.manifest.members {
        out.extend(package(top.join(m), top, Role::Member, None));
    }
    out.extend(locked(top, None));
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
}
