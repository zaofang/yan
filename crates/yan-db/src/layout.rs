//! The layout model (RFC 0084 D1, D2, D4): which directories of a package hold modules, the module
//! path of each file, and the layout errors. One function maps a path to its place, so no tool derives
//! a module name from a file stem again.

use yan_core::discovery::kind;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use yan_diag::{Diagnostic, Span};

use yan_core::target::{Os, Target};

use crate::graph::{Package, owner};

/// The files of one module, by the system that each is for.
type BySystem<'a> = BTreeMap<Option<&'a str>, Vec<PathBuf>>;

/// The source roots of a package (D2). A source root is not a namespace: `src/a.yn` is `a`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Root {
    Src,
    Bin,
    Ffi,
    Ub,
    Tests,
    Examples,
    Benches,
}

impl Root {
    /// `tests/`, `examples/` and `benches/` see the package as a dependent does (D8), and so does
    /// `bin/` (R1720).
    pub fn is_black_box(self) -> bool {
        matches!(
            self,
            Root::Bin | Root::Tests | Root::Examples | Root::Benches
        )
    }

    /// The roots whose modules are elaborated with the package's names in scope.
    pub fn is_package_code(self) -> bool {
        matches!(self, Root::Src | Root::Ffi) || self.is_black_box()
    }
}

const ROOTS: [(&str, Root); 7] = [
    ("src", Root::Src),
    ("bin", Root::Bin),
    ("ffi", Root::Ffi),
    ("ub", Root::Ub),
    ("tests", Root::Tests),
    ("examples", Root::Examples),
    ("benches", Root::Benches),
];

/// Top-level module names an own module may not take (D4); `ffi` and `ub` are the foreign roots.
const RESERVED: [&str; 5] = ["std", "core", "alloc", "ffi", "ub"];

const DEVICES: [&str; 22] = [
    "con", "prn", "aux", "nul", "com1", "com2", "com3", "com4", "com5", "com6", "com7", "com8",
    "com9", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8", "lpt9",
];

/// A file's place in its package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Located {
    /// The directory holding `package.yag`.
    pub package: PathBuf,
    pub root: Root,
    /// Directory path under the source root, then the stem. Under `bin/`, `ffi/`, `ub/`, `tests/`,
    /// `examples/` and `benches/` the root's name leads the path (`ffi.libc`), except under `src/`.
    pub module: Vec<String>,
    /// The only system the file is for (RFC 0132 D5): `ffi/libc.linux.yn` is `ffi.libc` on Linux.
    pub os: Option<Os>,
}

/// The place of `path` in the package that owns it, or `None` outside every package and outside the
/// source roots of its package.
pub fn locate(packages: &[Package], path: &Path) -> Option<Located> {
    let pkg = owner(packages, path)?;
    place(&pkg.root, path)
}

fn place(root: &Path, path: &Path) -> Option<Located> {
    let rel = path.strip_prefix(root).ok()?;
    let mut parts: Vec<String> = rel
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    let (name, kind) = {
        let first = parts.first()?;
        ROOTS.iter().find(|(n, _)| n == first).copied()?
    };
    parts.remove(0);
    let file = parts.pop()?;
    let stem = file
        .strip_suffix(".yn")
        .or_else(|| file.strip_suffix(".yag"))?;
    let (stem, os) = match stem.rsplit_once('.').map(|(s, os)| (s, Os::of_suffix(os))) {
        Some((s, Some(os))) if kind == Root::Ffi => (s, Some(os)),
        _ => (stem, None),
    };
    parts.push(stem.to_owned());
    if kind != Root::Src {
        parts.insert(0, name.to_owned());
    }
    Some(Located {
        package: root.to_owned(),
        root: kind,
        module: parts,
        os,
    })
}

/// One module of a package: its place and its file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    pub root: Root,
    pub path: Vec<String>,
    pub file: PathBuf,
}

/// A layout error, reported on the file it names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Issue {
    pub file: PathBuf,
    pub message: String,
}

/// Every module of the package rooted at `root`, in path order, and the layout errors. A module of
/// `ffi/` with files for single systems is the one for the target's, else the one without a system.
pub fn scan(root: &Path) -> (Vec<Module>, Vec<Issue>) {
    scan_scoped(root, None)
}

pub fn scan_scoped(root: &Path, served: Option<&Path>) -> (Vec<Module>, Vec<Issue>) {
    let mut files = Vec::new();
    for (name, _) in ROOTS {
        collect(&root.join(name), served, &mut files);
    }
    files.sort();
    let mut modules: BTreeMap<(Root, Vec<String>), BySystem> = BTreeMap::new();
    let mut issues = Vec::new();
    for f in files {
        let Some(at) = place(root, &f) else { continue };
        for (i, seg) in at.module.iter().enumerate() {
            if let Some(why) = bad_name(seg) {
                issues.push(Issue {
                    file: f.clone(),
                    message: yan_diag::message("E024.bad_name", &[("name", seg), ("why", &why)]),
                });
                break;
            }
            if i == 0 && at.root == Root::Src && RESERVED.contains(&seg.as_str()) {
                issues.push(Issue {
                    file: f.clone(),
                    message: yan_diag::message("E024.reserved", &[("name", seg)]),
                });
                break;
            }
        }
        (modules.entry((at.root, at.module)).or_default())
            .entry(at.os.map(Os::suffix))
            .or_default()
            .push(f);
    }
    let mut out = Vec::new();
    let here = Some(Target::current().os.suffix());
    for ((kind, path), mut by_os) in modules {
        for files in by_os.values() {
            let [first, rest @ ..] = &files[..] else {
                continue;
            };
            for f in rest {
                issues.push(Issue {
                    file: f.clone(),
                    message: yan_diag::message(
                        "E024.duplicate",
                        &[
                            ("module", &path.join(".")),
                            ("first", &first.display().to_string()),
                        ],
                    ),
                });
            }
        }
        if let Some(files) = by_os.remove(&here).or_else(|| by_os.remove(&None)) {
            out.push(Module {
                root: kind,
                path,
                file: files[0].clone(),
            });
        }
    }
    (out, issues)
}

/// The files of `files`, paths below the package's root, but those of `ffi/` whose module is another
/// file for the target.
pub fn for_target(files: Vec<PathBuf>) -> Vec<PathBuf> {
    let root = Path::new("");
    let here = Target::current().os;
    let own: BTreeSet<Vec<String>> = (files.iter())
        .filter_map(|f| place(root, f))
        .filter(|at| at.os == Some(here))
        .map(|at| at.module)
        .collect();
    (files.into_iter())
        .filter(|f| match place(root, f) {
            Some(Located { os: Some(os), .. }) => os == here,
            Some(at) => !own.contains(&at.module),
            None => true,
        })
        .collect()
}

/// The modules of `ffi/` that have more than one file, one for each of several systems, with their
/// files.
pub fn by_system(root: &Path, served: Option<&Path>) -> Vec<(Vec<String>, Vec<PathBuf>)> {
    let mut files = Vec::new();
    collect(&root.join("ffi"), served, &mut files);
    files.sort();
    let mut out: BTreeMap<Vec<String>, Vec<PathBuf>> = BTreeMap::new();
    for f in files {
        if let Some(at) = place(root, &f) {
            out.entry(at.module).or_default().push(f);
        }
    }
    out.into_iter().filter(|(_, fs)| fs.len() > 1).collect()
}

/// E024 on `package.yag` for a dependency local name that cannot be a root (D4, R635): a reserved
/// root, an own top-level module, or the name of another dependency. Each names both sides.
pub fn dependency_issues(
    root: &Path,
    manifest: &yan_elab::Manifest,
    modules: &[Module],
) -> Vec<Issue> {
    let file = root.join("package.yag");
    let mut issues = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    for d in manifest
        .dep_names
        .iter()
        .filter(|d| d.kind != yan_elab::DepKind::Tool)
    {
        let name = d.local.as_str();
        let why = if RESERVED.contains(&name) {
            Some(yan_diag::message("E024.why.reserved", &[("name", name)]))
        } else if modules
            .iter()
            .any(|m| m.root == Root::Src && m.path.first().is_some_and(|s| s == name))
        {
            Some(yan_diag::message("E024.why.module", &[("name", name)]))
        } else if seen.contains(&name) {
            Some(yan_diag::message("E024.why.dependency", &[("name", name)]))
        } else {
            None
        };
        seen.push(name);
        if let Some(why) = why {
            issues.push(Issue {
                file: file.clone(),
                message: yan_diag::message(
                    "E024.dependency",
                    &[
                        ("requirement", &d.requirement),
                        ("name", name),
                        ("why", &why),
                    ],
                ),
            });
        }
    }
    issues
}

fn collect(dir: &Path, served: Option<&Path>, out: &mut Vec<PathBuf>) {
    if !kind(dir).is_ok_and(|ty| ty.is_dir()) {
        return;
    }
    // Discovery skips links (#3211); under a served root a linked module stays listed so that
    // reading it is refused and the refusal reported.
    for p in crate::graph::children(dir, served) {
        if p.file_name()
            .is_some_and(|n| n.to_string_lossy().starts_with('.'))
        {
            continue;
        }
        let Ok(ty) = kind(&p) else { continue };
        if ty.is_dir() {
            collect(&p, served, out);
        } else if (ty.is_file() || served.is_some())
            && matches!(p.extension().and_then(|x| x.to_str()), Some("yn" | "yag"))
            && !is_overlay(&p)
        {
            out.push(p);
        }
    }
}

/// `ffi/name.overlay.yag`, which `yan ffi import` reads and no module is (12.6).
pub fn is_overlay(file: &Path) -> bool {
    (file.file_name()).is_some_and(|n| n.to_string_lossy().ends_with(".overlay.yag"))
        && (file.parent().and_then(Path::file_name)).is_some_and(|d| d == "ffi")
}

/// Why `path` cannot be the path of a module under `src/`, or `None` (D4).
pub fn path_issue(path: &[String]) -> Option<String> {
    for (i, seg) in path.iter().enumerate() {
        if let Some(why) = bad_name(seg) {
            return Some(yan_diag::message(
                "E024.bad_name",
                &[("name", seg), ("why", &why)],
            ));
        }
        if i == 0 && RESERVED.contains(&seg.as_str()) {
            return Some(yan_diag::message("E024.reserved", &[("name", seg)]));
        }
    }
    None
}

/// A value name (13.1) that is not a device name and not too long to print.
fn bad_name(s: &str) -> Option<String> {
    let mut chars = s.chars();
    let valid = chars.next().is_some_and(|c| c.is_ascii_lowercase())
        && !s.ends_with('_')
        && !s.contains("__")
        && s.chars()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_');
    if !valid {
        return Some(yan_diag::message("E024.why.lowercase", &[]));
    }
    if DEVICES.contains(&s) {
        return Some(yan_diag::message("E024.why.device", &[]));
    }
    None
}

/// E024 for each layout error of a package, on the offending file.
pub fn diagnostics(issues: &[Issue]) -> Vec<Diagnostic> {
    let top = Span {
        line: 1,
        col: 1,
        end_line: 1,
        end_col: 1,
    };
    issues
        .iter()
        .map(|i| {
            Diagnostic::error(
                "E024",
                &i.file.display().to_string(),
                top,
                "",
                i.message.clone(),
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn touch(dir: &Path, rel: &str) {
        let p = dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, "").unwrap();
    }

    fn tmp(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("yan-layout-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    #[cfg(unix)]
    #[test]
    fn layout_skips_directory_aliases() {
        let dir = tmp("real-paths");
        touch(&dir, "src/real/m.yn");
        std::os::unix::fs::symlink("real", dir.join("src/alias")).unwrap();
        std::os::unix::fs::symlink("src", dir.join("tests")).unwrap();
        let (modules, issues) = scan(&dir);
        assert!(issues.is_empty());
        assert_eq!(
            modules.into_iter().map(|m| m.file).collect::<Vec<_>>(),
            [dir.join("src/real/m.yn")]
        );
    }

    #[test]
    fn a_file_path_is_its_module_path() {
        let root = Path::new("/p");
        let at = |s: &str| place(root, Path::new(s)).map(|l| (l.root, l.module.join(".")));
        assert_eq!(at("/p/src/lib.yn"), Some((Root::Src, "lib".into())));
        assert_eq!(
            at("/p/src/billing/invoice.yag"),
            Some((Root::Src, "billing.invoice".into()))
        );
        assert_eq!(at("/p/ffi/libc.yn"), Some((Root::Ffi, "ffi.libc".into())));
        assert_eq!(
            at("/p/tests/support/db.yn"),
            Some((Root::Tests, "tests.support.db".into()))
        );
        assert_eq!(at("/p/stray.yn"), None);
        assert_eq!(at("/p/src/readme.md"), None);
    }

    #[test]
    fn a_file_and_a_directory_of_one_stem_are_a_module_and_its_child() {
        let d = tmp("sibling");
        touch(&d, "src/billing.yn");
        touch(&d, "src/billing/invoice.yag");
        let (mods, issues) = scan(&d);
        assert!(issues.is_empty(), "{issues:?}");
        let paths: Vec<String> = mods.iter().map(|m| m.path.join(".")).collect();
        assert_eq!(paths, ["billing", "billing.invoice"]);
    }

    #[test]
    fn a_module_of_ffi_is_the_file_for_the_system() {
        let here = Target::current().os.suffix();
        let other = if here == "wasi" { "bare" } else { "wasi" };
        let d = tmp("system");
        let files = [
            format!("ffi/both.{here}.yn"),
            "ffi/both.yn".to_owned(),
            format!("ffi/gone.{other}.yn"),
            format!("ffi/plain.{other}.yn"),
            "ffi/plain.yn".to_owned(),
            format!("src/not_ffi.{here}.yn"),
        ];
        files.iter().for_each(|f| touch(&d, f));
        let (mods, issues) = scan(&d);
        let found: Vec<(String, PathBuf)> = (mods.into_iter())
            .filter(|m| m.root == Root::Ffi)
            .map(|m| (m.path.join("."), m.file))
            .collect();
        assert_eq!(
            found,
            [
                ("ffi.both".to_owned(), d.join(&files[0])),
                ("ffi.plain".to_owned(), d.join("ffi/plain.yn")),
            ]
        );
        // Under `src/` the name of a system is part of a name that no module can have.
        assert_eq!(issues.len(), 1, "{issues:?}");
        assert_eq!(
            for_target(files.iter().map(PathBuf::from).collect()),
            [&files[0], "ffi/plain.yn", &files[5]].map(PathBuf::from)
        );
        assert_eq!(by_system(&d, None).len(), 2);
    }

    #[test]
    fn one_path_with_two_extensions_is_an_error() {
        let d = tmp("dup");
        touch(&d, "src/fees.yn");
        touch(&d, "src/fees.yag");
        let (_, issues) = scan(&d);
        assert_eq!(issues.len(), 1);
        assert!(issues[0].message.contains("module `fees`"));
    }

    #[test]
    fn bad_stems_and_reserved_roots_are_errors() {
        let d = tmp("names");
        touch(&d, "src/Fees.yn");
        touch(&d, "src/my-mod.yn");
        touch(&d, "src/std.yn");
        touch(&d, "src/nul.yn");
        touch(&d, "src/ok/std.yn");
        let (_, issues) = scan(&d);
        let bad: Vec<String> = issues
            .iter()
            .map(|i| i.file.file_name().unwrap().to_string_lossy().into_owned())
            .collect();
        assert_eq!(bad, ["Fees.yn", "my-mod.yn", "nul.yn", "std.yn"]);
    }

    #[test]
    fn hidden_directories_and_other_files_are_not_modules() {
        let d = tmp("hidden");
        touch(&d, "src/.cache/x.yn");
        touch(&d, "src/notes.txt");
        let (mods, issues) = scan(&d);
        assert!(mods.is_empty() && issues.is_empty());
    }

    #[test]
    fn an_overlay_is_no_module() {
        let d = tmp("overlay");
        touch(&d, "ffi/z.overlay.yag");
        let (mods, issues) = scan(&d);
        assert!(mods.is_empty() && issues.is_empty());
        touch(&d, "src/z.overlay.yag");
        assert_eq!(scan(&d).1.len(), 1);
    }
}
