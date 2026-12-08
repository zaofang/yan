//! Snapshot files (R302). `snap(v)` and `snap_text(s)` calls of test `t` in module `m` are stored
//! in `snapshots/<m>/<t>.<n>.yir` (a Yan Core literal) or `snapshots/<m>/<t>.<n>.txt` (raw text),
//! `n` counting the calls from 1. A new or changed snapshot, or a stored one the test no longer
//! takes, fails the test and writes `<file>.new`; `yan test --update` applies all of them as one
//! patch to the oplog, and the files stay proposed until `tests.lock` approves them (R300).

use std::io::{self, Read, Write};
use std::path::{Component, Path};

use cap_fs_ext::{DirExt, FollowSymlinks, OpenOptionsFollowExt};
use cap_std::fs::{Dir, OpenOptions};

use yan_core::ast::{AttrArg, ConstVal};
use yan_interp::Snap;

/// The directory of the snapshot files.
pub const DIR: &str = "snapshots";

/// Paths reported per changed snapshot before the rest is counted.
const MAX_PATHS: usize = 8;

/// What a test's snapshot is, against its stored file.
#[derive(Clone, Debug, PartialEq)]
pub enum State {
    Same,
    /// No file was stored.
    New,
    /// The stored file differs, at these field paths or lines.
    Changed(Vec<String>),
    /// A stored file the test took no snapshot for.
    NotTaken,
}

/// One snapshot file of a test.
#[derive(Clone, Debug)]
pub struct Outcome {
    /// The file under the package root, `/`-separated.
    pub path: String,
    pub state: State,
    /// The text the test took, none for a file it did not take.
    pub text: Option<String>,
    /// The stored text, none when no file is stored.
    pub stored: Option<String>,
    /// Written by `yan test --update`.
    pub updated: bool,
}

impl Outcome {
    pub fn differs(&self) -> bool {
        self.state != State::Same
    }

    fn what(&self) -> String {
        match &self.state {
            State::NotTaken if self.updated => "removed, no longer taken".into(),
            State::Same => "is unchanged".into(),
            State::New => "is new".into(),
            State::Changed(paths) => format!("changed at {}", paths.join(", ")),
            State::NotTaken => "was not taken".into(),
        }
    }

    /// `snapshots/m/t.1.yir changed at .x` and the like.
    pub fn line(&self) -> String {
        format!("{} {}", self.path, self.what())
    }

    pub fn json(&self) -> serde_json::Value {
        let (state, paths) = match &self.state {
            State::Same => ("same", Vec::new()),
            State::New => ("new", Vec::new()),
            State::Changed(p) => ("changed", p.clone()),
            State::NotTaken => ("not_taken", Vec::new()),
        };
        serde_json::json!({
            "path": self.path,
            "state": state,
            "changed": paths,
            "updated": self.updated,
            "hash": self.text.as_deref().map(|t| hash(t.as_bytes())),
        })
    }
}

/// The test hash of a snapshot file's bytes, as `tests.lock` holds it (R300).
pub fn hash(bytes: &[u8]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"yan snapshot hash 1\0");
    h.update(bytes);
    format!("blake3:{}", h.finalize().to_hex())
}

fn invalid_path() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "invalid snapshot path component",
    )
}

fn component(name: &str) -> io::Result<&str> {
    if !name.contains(['/', '\\', ':'])
        && matches!(
            Path::new(name).components().next(),
            Some(Component::Normal(_))
        )
    {
        Ok(name)
    } else {
        Err(invalid_path())
    }
}

fn optional<T>(result: io::Result<T>) -> io::Result<Option<T>> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// Open exactly one component relative to its already-open parent. If a directory is
/// created or another process creates it first, still reopen it without following links.
pub(crate) fn open_dir(parent: &Dir, name: &str, create: bool) -> io::Result<Option<Dir>> {
    let name = component(name)?;
    let dir = optional(parent.open_dir_nofollow(name))?;
    if dir.is_some() || !create {
        return Ok(dir);
    }
    match parent.create_dir(name) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
        Err(e) => return Err(e),
    }
    parent.open_dir_nofollow(name).map(Some)
}

fn module_dir(root: &Dir, module: &str, create: bool) -> io::Result<Option<Dir>> {
    match open_dir(root, DIR, create)? {
        Some(dir) => open_dir(&dir, module, create),
        None => Ok(None),
    }
}

fn package(root: &Path) -> io::Result<Dir> {
    Dir::open_ambient_dir(root, cap_std::ambient_authority())
}

fn regular(dir: &Dir, name: &str) -> io::Result<bool> {
    match optional(dir.symlink_metadata(component(name)?))? {
        None => Ok(false),
        Some(meta) if meta.is_file() => Ok(true),
        Some(_) => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("{name}: expected a regular file (symlinks are not allowed)"),
        )),
    }
}

fn read_bytes(dir: &Dir, name: &str) -> io::Result<Option<Vec<u8>>> {
    if !regular(dir, name)? {
        return Ok(None);
    }
    let mut file = dir.open_with(
        name,
        OpenOptions::new().read(true).follow(FollowSymlinks::No),
    )?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "expected a regular snapshot file",
        ));
    }
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    Ok(Some(bytes))
}

fn read(dir: &Dir, name: &str) -> io::Result<Option<String>> {
    read_bytes(dir, name)?
        .map(|bytes| {
            String::from_utf8(bytes).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
        })
        .transpose()
}

fn replace(dir: &Dir, name: &str, text: &str) -> io::Result<()> {
    regular(dir, name)?;
    // Write a new inode and rename it over the destination. A link installed after the
    // metadata check can only be replaced, never opened for writing.
    let mut file = cap_tempfile::TempFile::new(dir)?;
    file.write_all(text.as_bytes())?;
    file.replace(name)
}

fn remove(dir: &Dir, name: &str) -> io::Result<bool> {
    if !regular(dir, name)? {
        return Ok(false);
    }
    // Removal is relative to the opened directory and does not follow the final component.
    dir.remove_file(name)?;
    Ok(true)
}

fn entry_names(
    dir: &Dir,
    include: impl Fn(&str, cap_std::fs::FileType) -> bool,
) -> io::Result<Vec<String>> {
    let mut names = Vec::new();
    for entry in dir.entries()? {
        let entry = entry?;
        if let Ok(name) = entry.file_name().into_string()
            && include(&name, entry.file_type()?)
        {
            names.push(name);
        }
    }
    names.sort();
    Ok(names)
}

fn snapshot_entry(kind: cap_std::fs::FileType) -> bool {
    kind.is_file() || kind.is_symlink()
}

fn snapshot_path(path: &str) -> io::Result<(&str, &str)> {
    let (module, name) = path
        .strip_prefix("snapshots/")
        .and_then(|p| p.split_once('/'))
        .ok_or_else(invalid_path)?;
    Ok((component(module)?, component(name)?))
}

/// The `n` of a stored file `<test>.<n>.yir` or `<test>.<n>.txt`.
fn number(file: &str, test: &str) -> Option<usize> {
    let rest = file.strip_prefix(test)?.strip_prefix('.')?;
    let n = rest
        .strip_suffix(".yir")
        .or_else(|| rest.strip_suffix(".txt"))?;
    (!n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) && !n.starts_with('0'))
        .then(|| n.parse().ok())
        .flatten()
}

/// Compares the snapshots `snaps` test `test` of `module` took with its stored files, writing
/// nothing.
pub fn check(
    root: &Path,
    module: &str,
    test: &str,
    snaps: &[Snap],
) -> Result<Vec<Outcome>, String> {
    let path = root.join(DIR).join(module);
    let err = |e| format!("{}: {e}", path.display());
    let d = package(root)
        .and_then(|root| module_dir(&root, module, false))
        .map_err(err)?;
    let rel = |name: &str| format!("{DIR}/{module}/{name}");
    let mut out = Vec::new();
    let mut taken = Vec::new();
    for (i, s) in snaps.iter().enumerate() {
        let name = format!("{test}.{}.{}", i + 1, if s.raw { "txt" } else { "yir" });
        let stored = match &d {
            Some(d) => read(d, &name).map_err(err)?,
            None => None,
        };
        let state = match &stored {
            Some(old) if *old == s.text => State::Same,
            Some(old) if s.raw => State::Changed(lines(old, &s.text)),
            Some(old) => State::Changed(fields(old, &s.text)),
            None => State::New,
        };
        out.push(Outcome {
            path: rel(&name),
            state,
            text: Some(s.text.clone()),
            stored,
            updated: false,
        });
        taken.push(name);
    }
    if let Some(d) = &d {
        for name in entry_names(d, |name, kind| {
            snapshot_entry(kind) && number(name, test).is_some()
        })
        .map_err(err)?
        {
            if !taken.contains(&name) {
                out.push(Outcome {
                    path: rel(&name),
                    state: State::NotTaken,
                    text: None,
                    stored: read(d, &name).map_err(err)?,
                    updated: false,
                });
            }
        }
    }
    Ok(out)
}

/// Writes `<file>.new` beside each new or changed snapshot of test `test`, and removes the
/// `.new` files of that test it did not write.
pub fn propose(root: &Path, module: &str, test: &str, outcomes: &[Outcome]) -> Result<(), String> {
    let path = root.join(DIR).join(module);
    let err = |e| format!("{}: {e}", path.display());
    let changes = outcomes.iter().filter_map(|o| match (&o.state, &o.text) {
        (State::New | State::Changed(_), Some(text)) => Some((&o.path, text)),
        _ => None,
    });
    let Some(d) = package(root)
        .and_then(|root| module_dir(&root, module, changes.clone().next().is_some()))
        .map_err(err)?
    else {
        return Ok(());
    };
    let mut written = Vec::new();
    for (path, text) in changes {
        let (parent, name) = snapshot_path(path).map_err(err)?;
        if parent != module {
            return Err(err(invalid_path()));
        }
        let name = format!("{name}.new");
        replace(&d, &name, text).map_err(err)?;
        written.push(name);
    }
    for name in entry_names(&d, |name, kind| {
        snapshot_entry(kind)
            && name
                .strip_suffix(".new")
                .is_some_and(|f| number(f, test).is_some())
    })
    .map_err(err)?
    {
        if !written.contains(&name) {
            remove(&d, &name).map_err(err)?;
        }
    }
    Ok(())
}

/// The failure of a test whose snapshots differ, with how to accept them.
pub fn failure(outcomes: &[Outcome], id: &str) -> Option<String> {
    let differ: Vec<String> = outcomes
        .iter()
        .filter(|o| o.differs())
        .map(|o| format!("snapshot {}", o.line()))
        .collect();
    (!differ.is_empty()).then(|| {
        let wrote = outcomes
            .iter()
            .any(|o| matches!(o.state, State::New | State::Changed(_)));
        format!(
            "{}{}; accept with `yan test --update --only {id}`",
            differ.join("; "),
            if wrote { "; wrote the .new files" } else { "" },
        )
    })
}

/// Applies the differing snapshots of `outcomes` under `root` as one patch: each file is written,
/// made or removed, its `.new` file removed, and the change logged to the oplog so `yan undo`
/// reverts it (18.3 rule 7). Returns the files written.
pub fn apply(root: &Path, outcomes: &mut [Outcome]) -> Result<Vec<String>, String> {
    let package = package(root).map_err(|e| format!("{}: {e}", root.display()))?;
    let mut files = Vec::new();
    for o in outcomes.iter_mut().filter(|o| o.differs()) {
        let p = root.join(&o.path);
        let err = |e| format!("{}: {e}", p.display());
        let (module, name) = snapshot_path(&o.path).map_err(err)?;
        let missing = || err(io::Error::from(io::ErrorKind::NotFound));
        let d = module_dir(&package, module, o.text.is_some())
            .map_err(err)?
            .ok_or_else(missing)?;
        let proposal = format!("{name}.new");
        regular(&d, &proposal).map_err(err)?;
        match &o.text {
            Some(text) => replace(&d, name, text).map_err(err)?,
            None if !remove(&d, name).map_err(err)? => return Err(missing()),
            None => {}
        }
        remove(&d, &proposal).map_err(err)?;
        crate::patch::log_change(&package, &p, o.stored.as_deref(), o.text.as_deref())?;
        o.updated = true;
        files.push(o.path.clone());
    }
    Ok(files)
}

/// Every stored snapshot file under `root`, by its path there, with its hash (R300).
pub fn files(root: &Path) -> Result<Vec<(String, String)>, String> {
    let path = root.join(DIR);
    let err = |e| format!("{}: {e}", path.display());
    let mut out = Vec::new();
    if let Some(dir) = package(root)
        .and_then(|root| open_dir(&root, DIR, false))
        .map_err(err)?
    {
        for module in
            entry_names(&dir, |_, kind| kind.is_dir() || kind.is_symlink()).map_err(err)?
        {
            let Some(d) = open_dir(&dir, &module, false)
                .map_err(|e| format!("{}: {e}", path.join(&module).display()))?
            else {
                continue;
            };
            for name in entry_names(&d, |name, kind| {
                snapshot_entry(kind) && (name.ends_with(".yir") || name.ends_with(".txt"))
            })
            .map_err(err)?
            {
                if let Some(bytes) = read_bytes(&d, &name).map_err(err)? {
                    out.push((format!("{DIR}/{module}/{name}"), hash(&bytes)));
                }
            }
        }
    }
    Ok(out)
}

/// The lines where raw text `old` and `new` differ, as `line N`.
fn lines(old: &str, new: &str) -> Vec<String> {
    let (a, b): (Vec<&str>, Vec<&str>) = (old.lines().collect(), new.lines().collect());
    let changed: Vec<usize> = (0..a.len().max(b.len()))
        .filter(|&i| a.get(i) != b.get(i))
        .collect();
    let mut out: Vec<String> = changed.iter().map(|i| format!("line {}", i + 1)).collect();
    if out.is_empty() {
        // Only the line endings differ.
        out.push("the end of the text".into());
    }
    cap(out)
}

/// The field paths where literal texts `old` and `new` differ: `.name`, `.items[2]`, `.["key"]`
/// for a dict entry, `.` for the whole value.
fn fields(old: &str, new: &str) -> Vec<String> {
    let parsed = (
        yan_core::parse_const(old.trim_end()),
        yan_core::parse_const(new.trim_end()),
    );
    let (Ok(a), Ok(b)) = parsed else {
        return vec![". (the stored file is not a Yan Core literal)".into()];
    };
    let mut out = Vec::new();
    diff(&a, &b, String::new(), &mut out);
    if out.is_empty() {
        // The same value spelled otherwise, as a hand-edited file may be.
        out.push(".".into());
    }
    cap(out.into_iter().map(|p| shown(&p)).collect())
}

fn shown(path: &str) -> String {
    match path {
        "" => ".".into(),
        p if p.starts_with('[') => format!(".{p}"),
        p => p.into(),
    }
}

fn cap(mut paths: Vec<String>) -> Vec<String> {
    if paths.len() > MAX_PATHS {
        let more = paths.len() - MAX_PATHS;
        paths.truncate(MAX_PATHS);
        paths.push(format!("{more} more"));
    }
    paths
}

/// The entries of a dict or sorted dict literal by key text, or `None` for another call.
fn entries(path: &[String], args: &[AttrArg]) -> Option<Vec<(String, ConstVal)>> {
    if !matches!(path, [p] if p == "Map" || p == "SortedMap") {
        return None;
    }
    args.iter()
        .map(|a| match &a.value {
            ConstVal::Tuple(kv) if kv.len() == 2 && a.name.is_none() => {
                Some((yan_core::const_text(&kv[0]), kv[1].clone()))
            }
            _ => None,
        })
        .collect()
}

/// Adds to `out` each field path under `at` where `a` and `b` differ.
fn diff(a: &ConstVal, b: &ConstVal, at: String, out: &mut Vec<String>) {
    use ConstVal as C;
    if a == b {
        return;
    }
    let seq = |xs: &[C], ys: &[C], out: &mut Vec<String>| {
        for i in 0..xs.len().max(ys.len()) {
            let here = format!("{at}[{i}]");
            match (xs.get(i), ys.get(i)) {
                (Some(x), Some(y)) => diff(x, y, here, out),
                (None, _) => out.push(format!("{} (added)", shown(&here))),
                (_, None) => out.push(format!("{} (removed)", shown(&here))),
            }
        }
    };
    match (a, b) {
        (
            C::Path {
                path: p,
                fields: Some(fs),
            },
            C::Path {
                path: q,
                fields: Some(gs),
            },
        ) if p == q && fs.iter().map(|f| &f.0).eq(gs.iter().map(|g| &g.0)) => {
            for ((n, x), (_, y)) in fs.iter().zip(gs) {
                diff(x, y, format!("{at}.{n}"), out);
            }
        }
        (C::List(xs), C::List(ys)) => seq(xs, ys, out),
        (C::Tuple(xs), C::Tuple(ys)) if xs.len() == ys.len() => seq(xs, ys, out),
        (C::Call(p, xs), C::Call(q, ys)) if p == q => match (entries(p, xs), entries(q, ys)) {
            (Some(old), Some(new)) => {
                let before = out.len();
                for (k, x) in &old {
                    let here = format!("{at}[{k}]");
                    match new.iter().find(|(j, _)| j == k) {
                        Some((_, y)) => diff(x, y, here, out),
                        None => out.push(format!("{} (removed)", shown(&here))),
                    }
                }
                for (k, _) in new.iter().filter(|(k, _)| !old.iter().any(|(j, _)| j == k)) {
                    out.push(format!("{} (added)", shown(&format!("{at}[{k}]"))));
                }
                // The same entries in another order.
                if out.len() == before {
                    out.push(format!("{} (order)", shown(&at)));
                }
            }
            _ if xs.iter().all(|x| x.name.is_none()) && ys.iter().all(|y| y.name.is_none()) => {
                let xs: Vec<C> = xs.iter().map(|x| x.value.clone()).collect();
                let ys: Vec<C> = ys.iter().map(|y| y.value.clone()).collect();
                seq(&xs, &ys, out);
            }
            _ => out.push(at),
        },
        _ => out.push(at),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diffs_report_changed_field_paths() {
        let paths = |a: &str, b: &str| fields(a, b);
        assert_eq!(
            paths(
                "P { x: 1, items: [Q { n: 1 }, Q { n: 2 }], name: \"a\" }",
                "P { x: 1, items: [Q { n: 1 }, Q { n: 3 }], name: \"b\" }",
            ),
            [".items[1].n", ".name"]
        );
        assert_eq!(paths("[1, 2]", "[1, 2, 3]"), [".[2] (added)"]);
        assert_eq!(
            paths("Map((\"a\", 1), (\"b\", 2))", "Map((\"a\", 5), (\"c\", 2))"),
            [".[\"a\"]", ".[\"b\"] (removed)", ".[\"c\"] (added)"]
        );
        assert_eq!(
            paths("Map((\"a\", 1), (\"b\", 2))", "Map((\"b\", 2), (\"a\", 1))"),
            [". (order)"]
        );
        assert_eq!(paths("Circle { r: 1.0 }", "Dot {}"), ["."]);
        assert_eq!(paths("(1, Some { value: 2 })", "(1, None {})"), [".[1]"]);
        assert_eq!(lines("a\nb\nc\n", "a\nB\nc\nd\n"), ["line 2", "line 4"]);
    }

    #[cfg(unix)]
    #[test]
    fn snapshot_operations_reject_symlinks() -> Result<(), Box<dyn std::error::Error>> {
        use std::os::unix::fs::symlink;

        let root = std::env::temp_dir().join(format!("yan-snapshot-links-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir(&root)?;
        let dir = package(&root)?;
        let snaps = [Snap {
            raw: true,
            text: "snapshot text".into(),
        }];
        let outcomes = check(&root, "m", "test_a", &snaps)?;

        // A dangling symlink must be treated as a link, not a missing directory.
        for path in ["snapshots", "snapshots/m"] {
            symlink("absent", root.join(path))?;
            assert!(check(&root, "m", "test_a", &snaps).is_err());
            assert!(files(&root).is_err());
            assert!(propose(&root, "m", "test_a", &outcomes).is_err());
            assert!(apply(&root, &mut outcomes.clone()).is_err());
            dir.remove_file(path)?;
            dir.create_dir(path)?;
        }

        let leaf = "snapshots/m/test_a.1.txt";
        let proposal = format!("{leaf}.new");
        symlink("absent", root.join(&proposal))?;
        assert!(propose(&root, "m", "test_a", &outcomes).is_err());
        assert!(propose(&root, "m", "test_a", &[]).is_err());
        assert!(apply(&root, &mut outcomes.clone()).is_err());
        assert!(!root.join(leaf).exists());
        dir.remove_file(&proposal)?;

        symlink("absent", root.join(leaf))?;
        assert!(check(&root, "m", "test_a", &snaps).is_err());
        assert!(files(&root).is_err());
        let mut deletion = outcomes.clone();
        deletion[0].state = State::NotTaken;
        deletion[0].text = None;
        assert!(apply(&root, &mut deletion).is_err());
        assert!(apply(&root, &mut outcomes.clone()).is_err());
        std::fs::remove_dir_all(&root)?;
        Ok(())
    }

    #[test]
    fn stored_files_are_numbered_from_one() {
        assert_eq!(number("test_a.1.yir", "test_a"), Some(1));
        assert_eq!(number("test_a.12.txt", "test_a"), Some(12));
        assert_eq!(number("test_ab.1.yir", "test_a"), None);
        assert_eq!(number("test_a.01.yir", "test_a"), None);
        assert_eq!(number("test_a.1.yir.new", "test_a"), None);
    }
}
