//! Snapshot files (R302). `snap(v)` and `snap_text(s)` calls of test `t` in module `m` are stored
//! in `snapshots/<m>/<t>.<n>.yir` (a Yan Core literal) or `snapshots/<m>/<t>.<n>.txt` (raw text),
//! `n` counting the calls from 1. A new or changed snapshot, or a stored one the test no longer
//! takes, fails the test and writes `<file>.new`; `yan test --update` applies all of them as one
//! patch to the oplog, and the files stay proposed until `tests.lock` approves them (R300).

use std::path::{Path, PathBuf};

use yan_core::ast::{AttrArg, ConstVal};
use yan_interp::Snap;
use yan_rt::beneath::ArtifactKind;

use crate::artifact;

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

fn dir(root: &Path, module: &str) -> PathBuf {
    root.join(DIR).join(module)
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

fn names(root: &Path, dir: &Path, kind: ArtifactKind) -> Result<Vec<String>, String> {
    artifact::list(root, dir)?
        .into_iter()
        .filter(|(_, entry_kind)| *entry_kind == kind)
        .map(|(name, _)| {
            name.into_string()
                .map_err(|name| format!("{}: non-UTF-8 snapshot name", dir.join(name).display()))
        })
        .collect()
}

/// Compares the snapshots `snaps` test `test` of `module` took with its stored files, writing
/// nothing.
pub fn check(
    root: &Path,
    module: &str,
    test: &str,
    snaps: &[Snap],
) -> Result<Vec<Outcome>, String> {
    let d = dir(root, module);
    let rel = |name: &str| format!("{DIR}/{module}/{name}");
    let mut out = Vec::new();
    let mut taken = Vec::new();
    for (i, s) in snaps.iter().enumerate() {
        let name = format!("{test}.{}.{}", i + 1, if s.raw { "txt" } else { "yir" });
        let stored = artifact::read_text(root, &d.join(&name))?;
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
    for name in names(root, &d, ArtifactKind::File)? {
        if number(&name, test).is_some() && !taken.contains(&name) {
            out.push(Outcome {
                path: rel(&name),
                state: State::NotTaken,
                text: None,
                stored: artifact::read_text(root, &d.join(&name))?,
                updated: false,
            });
        }
    }
    Ok(out)
}

/// Writes `<file>.new` beside each new or changed snapshot of test `test`, and removes the
/// `.new` files of that test it did not write.
pub fn propose(root: &Path, module: &str, test: &str, outcomes: &[Outcome]) -> Result<(), String> {
    let mut written = Vec::new();
    for o in outcomes {
        if let (State::New | State::Changed(_), Some(text)) = (&o.state, &o.text) {
            let p = root.join(format!("{}.new", o.path));
            artifact::write(root, &p, text)?;
            written.push(format!("{}.new", o.path));
        }
    }
    let d = dir(root, module);
    for name in names(root, &d, ArtifactKind::File)? {
        let stale = name
            .strip_suffix(".new")
            .is_some_and(|f| number(f, test).is_some());
        if stale && !written.contains(&format!("{DIR}/{module}/{name}")) {
            let p = d.join(&name);
            artifact::remove(root, &p, false)?;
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
    let _guard = crate::patch::oplog_guard(root)?;
    let mut files = Vec::new();
    for o in outcomes.iter_mut().filter(|o| o.differs()) {
        let p = root.join(&o.path);
        match &o.text {
            Some(text) => artifact::write(root, &p, text)?,
            None => artifact::remove(root, &p, false)?,
        }
        let new = root.join(format!("{}.new", o.path));
        artifact::remove(root, &new, true)?;
        crate::patch::log_change(root, &p, o.stored.as_deref(), o.text.as_deref())?;
        o.updated = true;
        files.push(o.path.clone());
    }
    Ok(files)
}

/// Every stored snapshot file under `root`, by its path there, with its hash (R300).
pub fn files(root: &Path) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for module in names(root, &root.join(DIR), ArtifactKind::Directory)? {
        let d = root.join(DIR).join(&module);
        for name in names(root, &d, ArtifactKind::File)? {
            if name.ends_with(".yir") || name.ends_with(".txt") {
                let p = d.join(&name);
                let bytes = artifact::read(root, &p)?
                    .ok_or_else(|| format!("{}: snapshot disappeared", p.display()))?;
                out.push((format!("{DIR}/{module}/{name}"), hash(&bytes)));
            }
        }
    }
    Ok(out)
}

/// The stored traces under `tests/traces/` (7.6, R1485), each with the hash of its bytes as
/// `tests.lock` holds it: a stored trace is approved by its path and hash, as a snapshot file is
/// (R300).
pub fn traces(root: &Path) -> Result<Vec<(String, String)>, String> {
    let d = root.join(TRACES);
    let mut out = Vec::new();
    for name in names(root, &d, ArtifactKind::File)? {
        if name.ends_with(".trace") {
            let p = d.join(&name);
            let bytes = artifact::read(root, &p)?
                .ok_or_else(|| format!("{}: trace disappeared", p.display()))?;
            out.push((format!("{TRACES}/{name}"), trace_hash(&bytes)));
        }
    }
    Ok(out)
}

/// Where stored traces live (7.6).
const TRACES: &str = "tests/traces";

/// The test hash of a stored trace's bytes, as `tests.lock` holds it (R300).
pub fn trace_hash(bytes: &[u8]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"yan trace hash 1\0");
    h.update(bytes);
    format!("blake3:{}", h.finalize().to_hex())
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

    #[cfg(unix)]
    #[test]
    fn snapshot_reads_and_proposal_cleanup_refuse_symlinks() {
        use std::{fs, os::unix::fs::symlink};

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("project");
        let module = root.join("snapshots/m");
        fs::create_dir_all(&module).unwrap();
        let outside = tmp.path().join("outside");
        fs::write(&outside, "keep").unwrap();

        let stored = module.join("test_a.1.txt");
        symlink(&outside, &stored).unwrap();
        let snaps = [Snap {
            text: "new".into(),
            raw: true,
        }];
        assert!(check(&root, "m", "test_a", &snaps).is_err());
        assert!(files(&root).is_err());
        fs::remove_file(&stored).unwrap();

        let proposal = module.join("test_a.1.txt.new");
        symlink(&outside, &proposal).unwrap();
        assert!(propose(&root, "m", "test_a", &[]).is_err());
        assert!(proposal.is_symlink());
        fs::remove_dir_all(&module).unwrap();

        symlink(tmp.path(), &module).unwrap();
        assert!(check(&root, "m", "test_a", &[]).is_err());
        assert!(propose(&root, "m", "test_a", &[]).is_err());
        assert!(files(&root).is_err());
        assert_eq!(fs::read_to_string(outside).unwrap(), "keep");
    }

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

    #[test]
    fn stored_files_are_numbered_from_one() {
        assert_eq!(number("test_a.1.yir", "test_a"), Some(1));
        assert_eq!(number("test_a.12.txt", "test_a"), Some(12));
        assert_eq!(number("test_ab.1.yir", "test_a"), None);
        assert_eq!(number("test_a.01.yir", "test_a"), None);
        assert_eq!(number("test_a.1.yir.new", "test_a"), None);
    }
}
