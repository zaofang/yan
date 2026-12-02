//! Snapshot files (R302). `snap(v)` and `snap_text(s)` calls of test `t` in module `m` are stored
//! in `snapshots/<m>/<t>.<n>.yir` (a Yan Core literal) or `snapshots/<m>/<t>.<n>.txt` (raw text),
//! `n` counting the calls from 1. A new or changed snapshot, or a stored one the test no longer
//! takes, fails the test and writes `<file>.new`; `yan test --update` applies all of them as one
//! patch to the oplog, and the files stay proposed until `tests.lock` approves them (R300).

use std::path::{Path, PathBuf};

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

fn read(p: &Path) -> Result<Option<String>, String> {
    match std::fs::read_to_string(p) {
        Ok(t) => Ok(Some(t)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", p.display())),
    }
}

/// The names of the files in `d`, none when it does not exist.
fn names(d: &Path) -> Result<Vec<String>, String> {
    let entries = match std::fs::read_dir(d) {
        Ok(e) => e,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", d.display())),
    };
    let mut out = Vec::new();
    for e in entries {
        let e = e.map_err(|e| format!("{}: {e}", d.display()))?;
        if e.path().is_file() {
            out.push(e.file_name().to_string_lossy().into_owned());
        }
    }
    out.sort();
    Ok(out)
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
        let stored = read(&d.join(&name))?;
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
    for name in names(&d)? {
        if number(&name, test).is_some() && !taken.contains(&name) {
            out.push(Outcome {
                path: rel(&name),
                state: State::NotTaken,
                text: None,
                stored: read(&d.join(&name))?,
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
            if let Some(d) = p.parent() {
                std::fs::create_dir_all(d).map_err(|e| format!("{}: {e}", d.display()))?;
            }
            std::fs::write(&p, text).map_err(|e| format!("{}: {e}", p.display()))?;
            written.push(format!("{}.new", o.path));
        }
    }
    let d = dir(root, module);
    for name in names(&d)? {
        let stale = name
            .strip_suffix(".new")
            .is_some_and(|f| number(f, test).is_some());
        if stale && !written.contains(&format!("{DIR}/{module}/{name}")) {
            let p = d.join(&name);
            std::fs::remove_file(&p).map_err(|e| format!("{}: {e}", p.display()))?;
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
    let mut files = Vec::new();
    for o in outcomes.iter_mut().filter(|o| o.differs()) {
        let p = root.join(&o.path);
        let err = |e: std::io::Error| format!("{}: {e}", p.display());
        match &o.text {
            Some(text) => {
                if let Some(d) = p.parent() {
                    std::fs::create_dir_all(d).map_err(err)?;
                }
                std::fs::write(&p, text).map_err(err)?;
            }
            None => std::fs::remove_file(&p).map_err(err)?,
        }
        let new = root.join(format!("{}.new", o.path));
        if new.exists() {
            std::fs::remove_file(&new).map_err(|e| format!("{}: {e}", new.display()))?;
        }
        crate::patch::log_change(root, &p, o.stored.as_deref(), o.text.as_deref())?;
        o.updated = true;
        files.push(o.path.clone());
    }
    Ok(files)
}

/// Every stored snapshot file under `root`, by its path there, with its hash (R300).
pub fn files(root: &Path) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for module in names_of_dirs(&root.join(DIR))? {
        let d = root.join(DIR).join(&module);
        for name in names(&d)? {
            if name.ends_with(".yir") || name.ends_with(".txt") {
                let p = d.join(&name);
                let bytes = std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
                out.push((format!("{DIR}/{module}/{name}"), hash(&bytes)));
            }
        }
    }
    Ok(out)
}

fn names_of_dirs(d: &Path) -> Result<Vec<String>, String> {
    let entries = match std::fs::read_dir(d) {
        Ok(e) => e,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", d.display())),
    };
    let mut out = Vec::new();
    for e in entries {
        let e = e.map_err(|e| format!("{}: {e}", d.display()))?;
        if e.path().is_dir() {
            out.push(e.file_name().to_string_lossy().into_owned());
        }
    }
    out.sort();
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

    #[test]
    fn stored_files_are_numbered_from_one() {
        assert_eq!(number("test_a.1.yir", "test_a"), Some(1));
        assert_eq!(number("test_a.12.txt", "test_a"), Some(12));
        assert_eq!(number("test_ab.1.yir", "test_a"), None);
        assert_eq!(number("test_a.01.yir", "test_a"), None);
        assert_eq!(number("test_a.1.yir.new", "test_a"), None);
    }
}
