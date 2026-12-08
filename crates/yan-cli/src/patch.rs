//! `yan patch` (18.3): apply a JSON patch, or a plain file of whole items, to a Yan Agent module.

use std::ffi::OsStr;
use std::fs::File;
use std::io::{self, Read, Seek, Write};
use std::path::{Component, Path, PathBuf};

use rustix::fd::{AsFd, OwnedFd};
use rustix::fs::{self, AtFlags, FileType, Mode, OFlags};

use serde_json::Value;
use yan_diag::{Diagnostic, Severity, Span};
use yan_hir::{Item, Module};

/// What a refused patch reports; the module is left unchanged.
pub type Refusal = Vec<Diagnostic>;

/// A source checker: the diagnostics of `src` as the module at `path`.
pub type Diagnose<'a> = &'a dyn Fn(&Path, &str) -> Result<Vec<Diagnostic>, String>;

/// A patch that applies: the module, its text before and after, and each touched item's new
/// hash (none when it was deleted).
pub struct Applied {
    pub target: PathBuf,
    pub before: String,
    pub after: String,
    pub hashes: Vec<(String, Option<String>)>,
}

/// The patch in file `patch`, applied to its module (written unless refused).
pub fn apply_file(
    patch: &Path,
    module: Option<&str>,
    check: bool,
    diagnose: Diagnose,
) -> Result<Result<Applied, Refusal>, String> {
    let text = read(patch)?;
    let dir = patch
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let ops = if patch.extension().is_some_and(|e| e == "json") {
        Ops::Json(serde_json::from_str(&text).map_err(|e| format!("{}: {e}", patch.display()))?)
    } else {
        let target = match module {
            Some(m) => module_path(dir, m)?,
            None => plain_target(patch, dir)?,
        };
        Ops::Plain(target, text)
    };
    let r = plan(dir, ops, check, diagnose)?;
    if let Ok(a) = &r {
        commit(dir, a)?;
    }
    Ok(r)
}

/// The file of `module` under `dir`. A module name is dotted identifiers, and the file must
/// resolve beneath `dir` after symlinks, so a name never reaches a file outside the root (21.4).
pub fn module_path(dir: &Path, module: &str) -> Result<PathBuf, String> {
    let ident = |s: &str| {
        s.chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_')
            && s.chars().all(|c| c.is_alphanumeric() || c == '_')
    };
    if !module.split('.').all(ident) {
        return Err(format!("`{module}` is not a module name"));
    }
    let path = dir.join(format!("{}.yag", module.replace('.', "/")));
    if let (Ok(root), Ok(real)) = (dir.canonicalize(), path.canonicalize())
        && !real.starts_with(&root)
    {
        return Err(format!("`{module}` resolves outside {}", dir.display()));
    }
    Ok(path)
}

/// Writes an applied patch and appends it to the oplog (18.3 rule 7).
pub fn commit(dir: &Path, a: &Applied) -> Result<(), String> {
    let file = recorded_path(dir, &a.target)?;
    std::fs::write(&a.target, &a.after).map_err(|e| format!("{}: {e}", a.target.display()))?;
    append(dir, &Op::edit(&file, &a.before, &a.after))
}

/// Checks `ops` against the module under `dir` without writing anything.
pub fn plan(
    dir: &Path,
    ops: Ops,
    check: bool,
    diagnose: Diagnose,
) -> Result<Result<Applied, Refusal>, String> {
    let target = match &ops {
        Ops::Json(v) => module_path(
            dir,
            v["module"].as_str().ok_or("the patch has no `module`")?,
        )?,
        Ops::Plain(t, _) => t.clone(),
    };
    let file = target.display().to_string();
    let before = read(&target)?;
    let m = parse(&file, &before)?;
    let refuse = |code: &str, at: Span, msg: String| {
        Ok(Err(vec![Diagnostic::error(code, &file, at, "", msg)]))
    };
    let mut items = m.items.clone();
    let mut touched: Vec<String> = Vec::new();
    match ops {
        Ops::Plain(_, src) => {
            for it in parse(&file, &src)?.items {
                let name = it.kind.name().to_owned();
                match items.iter().position(|x| x.kind.name() == name) {
                    Some(k) => items[k] = it,
                    None => items.push(it),
                }
                touched.push(name);
            }
        }
        Ops::Json(v) => {
            let base = v["base"].as_object().cloned().unwrap_or_default();
            let stale: Vec<String> = base
                .iter()
                .filter(|(n, h)| {
                    find(&items, n).is_none_or(|it| Some(hash(it).as_str()) != h.as_str())
                })
                .map(|(n, _)| n.clone())
                .collect();
            if !stale.is_empty() {
                let mut d = Diagnostic::error(
                    "P001",
                    &file,
                    whole(),
                    "",
                    yan_diag::message("P001", &[("items", &stale.join(", "))]),
                );
                d.notes = stale
                    .iter()
                    .filter_map(|n| find(&items, n))
                    .map(|it| format!("current {}: {}", hash(it), item_text(it)))
                    .collect();
                return Ok(Err(vec![d]));
            }
            for s in strings(&v["replace"]) {
                for it in parse(&file, &s)?.items {
                    let name = it.kind.name().to_owned();
                    let Some(k) = items.iter().position(|x| x.kind.name() == name) else {
                        return refuse(
                            "P004",
                            it.span,
                            yan_diag::message("P004.replace", &[("name", &name)]),
                        );
                    };
                    items[k] = it;
                    touched.push(name);
                }
            }
            for s in strings(&v["add"]) {
                for it in parse(&file, &s)?.items {
                    let name = it.kind.name().to_owned();
                    if let Some(old) = find(&items, &name) {
                        return refuse(
                            "P005",
                            old.span,
                            yan_diag::message("P005", &[("name", &name)]),
                        );
                    }
                    items.push(it);
                    touched.push(name);
                }
            }
            for name in strings(&v["delete"]) {
                let Some(k) = items.iter().position(|x| x.kind.name() == name) else {
                    return refuse(
                        "P004",
                        whole(),
                        yan_diag::message("P004.delete", &[("name", &name)]),
                    );
                };
                items.remove(k);
                touched.push(name);
            }
            for e in v["edits"].as_array().into_iter().flatten() {
                let (Some(name), Some(search), Some(replace)) = (
                    e["item"].as_str(),
                    e["search"].as_str(),
                    e["replace"].as_str(),
                ) else {
                    return Err("an edit needs item, search and replace".into());
                };
                let Some(k) = items.iter().position(|x| x.kind.name() == name) else {
                    return refuse(
                        "P004",
                        whole(),
                        yan_diag::message("P004.edit", &[("name", name)]),
                    );
                };
                let text = item_text(&items[k]);
                let n = text.matches(search).count();
                if n != 1 {
                    return refuse(
                        "P002",
                        items[k].span,
                        yan_diag::message(
                            "P002.matches",
                            &[
                                ("search", search),
                                ("count", &n.to_string()),
                                ("name", name),
                            ],
                        ),
                    );
                }
                let mut new = parse(&file, &text.replacen(search, replace, 1))?.items;
                if new.len() != 1 || new[0].kind.name() != name {
                    return refuse(
                        "P002",
                        items[k].span,
                        yan_diag::message("P002.one_item", &[("name", name)]),
                    );
                }
                items[k] = new.remove(0);
                touched.push(name.to_owned());
            }
        }
    }
    let frozen_names: Vec<String> = m.items.iter().flat_map(contract_names).collect();
    for name in &touched {
        let old = find(&m.items, name);
        let new = find(&items, name);
        if old.is_none() && frozen_names.contains(name) {
            let at = new.map_or(whole(), |it| it.span);
            return refuse(
                "P006",
                at,
                yan_diag::message("P006.shadow", &[("name", name)]),
            );
        }
        if let Some(why) = protected(old, new) {
            let at = old.or(new).map_or(whole(), |it| it.span);
            return refuse(
                "P006",
                at,
                yan_diag::message("P006.protected", &[("name", name), ("why", why)]),
            );
        }
    }
    let after = yan_yag::print(&Module { items, ..m });
    if check {
        let was = diagnose(&target, &before)?;
        let introduced: Vec<Diagnostic> = diagnose(&target, &after)?
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .filter(|d| !was.iter().any(|w| w.code == d.code && w.item == d.item))
            .collect();
        if !introduced.is_empty() {
            let mut out = vec![Diagnostic::error(
                "P003",
                &file,
                whole(),
                "",
                yan_diag::message("P003", &[("count", &introduced.len().to_string())]),
            )];
            out.extend(introduced);
            return Ok(Err(out));
        }
    }
    let new = parse(&file, &after)?;
    let hashes = touched
        .into_iter()
        .map(|n| {
            let h = find(&new.items, &n).map(hash);
            (n, h)
        })
        .collect();
    Ok(Ok(Applied {
        target,
        before,
        after,
        hashes,
    }))
}

pub enum Ops {
    Json(Value),
    /// A plain file of whole items and the module it patches.
    Plain(PathBuf, String),
}

/// A plain file patch names no module: without `--module` it applies to the one other Yan Agent
/// module beside it.
fn plain_target(patch: &Path, dir: &Path) -> Result<PathBuf, String> {
    let mut found: Vec<PathBuf> = std::fs::read_dir(dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|e| e == "yag") && p.file_name() != patch.file_name())
        .collect();
    match found.len() {
        1 => Ok(found.remove(0)),
        n => Err(format!(
            "{}: name the module with --module; {n} modules are beside the patch",
            patch.display()
        )),
    }
}

/// R300 and 18.3: test functions, `@test_support` items and contract clauses are protected.
fn protected(old: Option<&Item>, new: Option<&Item>) -> Option<&'static str> {
    if let Some(o) = old
        && new.is_none_or(|n| item_text(n) != item_text(o))
    {
        if o.kind.name().starts_with("test_") {
            return Some("it changes a test function");
        }
        if o.decorators
            .iter()
            .any(|d| d.path.last().is_some_and(|n| n == "test_support"))
        {
            return Some("it changes a `@test_support` item");
        }
    }
    let contracts = |it: Option<&Item>| it.map(contract_lines).unwrap_or_default();
    (old.is_some() && contracts(old) != contracts(new)).then_some("it changes a contract clause")
}

fn contract_lines(it: &Item) -> Vec<String> {
    item_text(it)
        .lines()
        .map(str::trim)
        .filter(|l| {
            ["pre ", "post ", "ex ", "invariant ", "decreases ", "cost "]
                .iter()
                .any(|k| l.starts_with(k))
        })
        .map(str::to_owned)
        .collect()
}

/// The identifiers a contract clause of `it` mentions: an item added beside a frozen clause
/// may not take one of these names, or the clause would call the new item (21.1).
fn contract_names(it: &Item) -> Vec<String> {
    contract_lines(it)
        .iter()
        .flat_map(|l| {
            l.split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .filter(|w| {
                    w.chars()
                        .next()
                        .is_some_and(|c| c.is_alphabetic() || c == '_')
                })
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .collect()
}

pub fn find<'m>(items: &'m [Item], name: &str) -> Option<&'m Item> {
    items.iter().find(|it| it.kind.name() == name)
}

pub fn item_text(it: &Item) -> String {
    yan_yag::print(&Module {
        header: Vec::new(),
        attrs: Vec::new(),
        doc: None,
        items: vec![it.clone()],
        reexports: Vec::new(),
    })
}

/// The item hash of 18.3: BLAKE3 of its canonical text.
pub fn hash(it: &Item) -> String {
    format!("b3:{}", blake3::hash(item_text(it).as_bytes()).to_hex())
}

fn strings(v: &Value) -> Vec<String> {
    v.as_array()
        .into_iter()
        .flatten()
        .filter_map(|s| s.as_str().map(str::to_owned))
        .collect()
}

pub fn parse(file: &str, src: &str) -> Result<Module, String> {
    let (m, diags) = yan_yag::parse(file, src, false);
    match m {
        Some(m) if !diags.iter().any(|d| d.severity == Severity::Error) => Ok(m),
        _ => Err(format!("{file} does not parse")),
    }
}

fn read(p: &Path) -> Result<String, String> {
    std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))
}

fn whole() -> Span {
    Span {
        line: 1,
        col: 1,
        end_line: 1,
        end_col: 1,
    }
}

const OPLOG: &str = ".yan/oplog.jsonl";

fn recorded_path(dir: &Path, file: &Path) -> Result<String, String> {
    let relative = file
        .strip_prefix(dir)
        .map_err(|_| format!("{}: outside {}", file.display(), dir.display()))?;
    let relative = relative_path(relative)?;
    // Preserve the CLI's existing `./file` spelling when invoked at the project root.
    let relative = if dir == Path::new(".") {
        dir.join(relative)
    } else {
        relative
    };
    relative
        .into_os_string()
        .into_string()
        .map_err(|_| format!("{}: oplog paths must be UTF-8", file.display()))
}

fn relative_path(path: &Path) -> Result<PathBuf, String> {
    let invalid = || format!("{}: invalid project-relative oplog path", path.display());
    if path.as_os_str().as_encoded_bytes().contains(&0) {
        return Err(invalid());
    }
    let mut clean = PathBuf::new();
    for part in path.components() {
        match part {
            Component::Normal(name) => clean.push(name),
            Component::CurDir => {}
            _ => return Err(invalid()),
        }
    }
    if clean.as_os_str().is_empty() {
        return Err(invalid());
    }
    Ok(clean)
}

/// Logs the change of `file` from `before` to `after`, either `None` where the file is absent,
/// as one operation that `yan undo` reverts (18.3 rule 7).
pub fn log_change(
    dir: &Path,
    file: &Path,
    before: Option<&str>,
    after: Option<&str>,
) -> Result<(), String> {
    let mut op = Op::edit(
        &recorded_path(dir, file)?,
        before.unwrap_or(""),
        after.unwrap_or(""),
    );
    op.created = before.is_none();
    op.deleted = after.is_none();
    append(dir, &op)
}

fn append(dir: &Path, op: &Op) -> Result<(), String> {
    let root = open_root(dir)?;
    let log = Path::new(OPLOG);
    let flags = OFlags::WRONLY | OFlags::CREATE | OFlags::APPEND;
    let (mut file, _) =
        file_at(&root, log, flags)?.ok_or_else(|| format!("{OPLOG}: could not create log"))?;
    writeln!(file, "{}", op.json()).map_err(|e| format!("{OPLOG}: {e}"))
}

fn open_root(dir: &Path) -> Result<OwnedFd, String> {
    fs::open(
        dir,
        OFlags::RDONLY | OFlags::DIRECTORY | OFlags::CLOEXEC,
        Mode::empty(),
    )
    .map_err(|e| format!("{}: {e}", dir.display()))
}

/// Use one component at a time: NOFOLLOW only protects the final component of openat.
fn parent_at<'a>(
    root: &OwnedFd,
    path: &'a Path,
    create: bool,
) -> io::Result<Option<(OwnedFd, &'a OsStr)>> {
    let mut dir = root.try_clone()?;
    let name = path.file_name().expect("validated relative file path");
    let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
    for part in path
        .parent()
        .expect("relative file has a parent")
        .components()
    {
        let child = part.as_os_str();
        dir = match fs::openat(&dir, child, flags, Mode::empty()) {
            Err(rustix::io::Errno::NOENT) if create => {
                match fs::mkdirat(&dir, child, Mode::from_raw_mode(0o777)) {
                    Ok(()) | Err(rustix::io::Errno::EXIST) => {}
                    Err(e) => return Err(e.into()),
                }
                fs::openat(&dir, child, flags, Mode::empty())?
            }
            Err(rustix::io::Errno::NOENT) => return Ok(None),
            result => result?,
        };
    }
    Ok(Some((dir, name)))
}

fn regular_stat(fd: impl AsFd) -> io::Result<fs::Stat> {
    let stat = fs::fstat(fd)?;
    if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile || stat.st_nlink != 1 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "expected a regular file with one link",
        ));
    }
    Ok(stat)
}

fn file_at(root: &OwnedFd, path: &Path, flags: OFlags) -> Result<Option<(File, fs::Stat)>, String> {
    let result = (|| -> io::Result<_> {
        let Some((parent, name)) = parent_at(root, path, flags.contains(OFlags::CREATE))? else {
            return Ok(None);
        };
        // Avoid following links or blocking on a FIFO before checking the opened file.
        let flags = flags | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
        let fd = match fs::openat(parent, name, flags, Mode::from_raw_mode(0o666)) {
            Err(rustix::io::Errno::NOENT) => return Ok(None),
            result => result?,
        };
        let stat = regular_stat(&fd)?;
        Ok(Some((File::from(fd), stat)))
    })();
    result.map_err(|e| format!("{}: {e}", path.display()))
}

/// One logged operation.
pub struct Op {
    pub file: String,
    pub before: String,
    pub after: String,
    /// The operation made the file, which did not exist before it.
    pub created: bool,
    /// The operation removed the file.
    pub deleted: bool,
}

impl Op {
    fn edit(file: &str, before: &str, after: &str) -> Op {
        Op {
            file: file.to_owned(),
            before: before.to_owned(),
            after: after.to_owned(),
            created: false,
            deleted: false,
        }
    }

    pub fn hashes(&self) -> (String, String) {
        (text_hash(&self.before), text_hash(&self.after))
    }

    fn json(&self) -> serde_json::Value {
        let mut v =
            serde_json::json!({"file": self.file, "before": self.before, "after": self.after});
        if self.created {
            v["created"] = true.into();
        }
        if self.deleted {
            v["deleted"] = true.into();
        }
        v
    }

    /// The file's text before the operation, `None` when it did not exist.
    fn was(&self) -> Option<&str> {
        (!self.created).then_some(self.before.as_str())
    }

    /// The file's text after the operation, `None` when it removed the file.
    fn is(&self) -> Option<&str> {
        (!self.deleted).then_some(self.after.as_str())
    }
}

fn text_hash(text: &str) -> String {
    format!("b3:{}", blake3::hash(text.as_bytes()).to_hex())
}

/// The logged operations under `dir`, oldest first.
pub fn log(dir: &Path) -> Result<Vec<Op>, String> {
    let root = open_root(dir)?;
    match file_at(&root, Path::new(OPLOG), OFlags::RDONLY)? {
        Some((file, _)) => read_log(&file),
        None => Ok(Vec::new()),
    }
}

fn read_log(mut file: &File) -> Result<Vec<Op>, String> {
    let path = Path::new(OPLOG);
    let mut text = String::new();
    file.read_to_string(&mut text)
        .map_err(|e| format!("{OPLOG}: {e}"))?;
    text.lines()
        .map(|l| {
            let v: serde_json::Value =
                serde_json::from_str(l).map_err(|e| format!("{}: {e}", path.display()))?;
            let field = |k: &str| {
                v[k].as_str()
                    .map(str::to_owned)
                    .ok_or(format!("{}: entry without `{k}`", path.display()))
            };
            Ok(Op {
                file: field("file")?,
                before: field("before")?,
                after: field("after")?,
                created: v["created"].as_bool().unwrap_or(false),
                deleted: v["deleted"].as_bool().unwrap_or(false),
            })
        })
        .collect()
}

/// Reverts the last `n` operations, newest first, and drops them from the log. Refuses, changing
/// nothing, when a file no longer holds what the operation wrote.
pub fn undo(dir: &Path, n: usize) -> Result<Vec<Op>, String> {
    let root = open_root(dir)?;
    let log_path = Path::new(OPLOG);
    let log = file_at(&root, log_path, OFlags::RDWR)?;
    let mut ops = match &log {
        Some((file, _)) => read_log(file)?,
        None => Vec::new(),
    };
    if n == 0 || n > ops.len() {
        return Err(format!("cannot undo {n}: the log holds {}", ops.len()));
    }
    let (mut log, log_stat) = log.expect("operations came from an open log");
    let check_target = |path: &Path, stat: &fs::Stat| {
        if stat.st_dev == log_stat.st_dev && stat.st_ino == log_stat.st_ino {
            Err(format!(
                "{}: undo cannot target its own log",
                path.display()
            ))
        } else {
            Ok(())
        }
    };
    let undone = ops.split_off(ops.len() - n);
    let mut state: Vec<(PathBuf, Option<String>)> = Vec::new();
    for op in undone.iter().rev() {
        let path = Path::new(&op.file);
        let path = if path.is_absolute() {
            // Older versions recorded absolute paths when called with an absolute root.
            let absolute_root = dir
                .canonicalize()
                .map_err(|e| format!("{}: {e}", dir.display()))?;
            path.strip_prefix(dir)
                .or_else(|_| path.strip_prefix(&absolute_root))
                .map_err(|_| format!("{}: outside {}", path.display(), dir.display()))?
        } else {
            path
        };
        let path = relative_path(path)?;
        let now = match state.iter().find(|(p, _)| *p == path) {
            Some((_, t)) => t.clone(),
            None => match file_at(&root, &path, OFlags::RDONLY)? {
                None => None,
                Some((mut file, stat)) => {
                    check_target(&path, &stat)?;
                    let mut text = String::new();
                    file.read_to_string(&mut text)
                        .map_err(|e| format!("{}: {e}", path.display()))?;
                    Some(text)
                }
            },
        };
        if now.as_deref() != op.is() {
            return Err(format!("{}: changed since the operation", op.file));
        }
        state.retain(|(p, _)| *p != path);
        state.push((path, op.was().map(str::to_owned)));
    }
    for (path, text) in &state {
        let err = |e: io::Error| format!("{}: {e}", path.display());
        match text {
            Some(text) => {
                let (mut file, stat) = file_at(&root, path, OFlags::WRONLY | OFlags::CREATE)?
                    .ok_or_else(|| format!("{}: could not restore file", path.display()))?;
                check_target(path, &stat)?;
                file.set_len(0)
                    .and_then(|()| file.write_all(text.as_bytes()))
                    .map_err(err)?;
            }
            None => {
                if let Some((parent, name)) = parent_at(&root, path, false).map_err(err)? {
                    match fs::unlinkat(parent, name, AtFlags::empty()) {
                        Ok(()) | Err(rustix::io::Errno::NOENT) => {}
                        Err(e) => return Err(err(e.into())),
                    }
                }
            }
        }
    }
    let kept: String = ops.iter().map(|o| format!("{}\n", o.json())).collect();
    regular_stat(&log)
        .and_then(|_| log.rewind())
        .and_then(|()| log.set_len(0))
        .and_then(|()| log.write_all(kept.as_bytes()))
        .map_err(|e| format!("{OPLOG}: {e}"))?;
    Ok(undone)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The P006 refusal message of applying `patch` to a module holding `before`, if any.
    fn refused(name: &str, before: &str, patch: &str) -> Option<String> {
        let dir = std::env::temp_dir().join(format!("yan-patch-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), before).unwrap();
        let none = |_: &Path, _: &str| Ok(Vec::new());
        let ops = Ops::Plain(dir.join("m.yag"), patch.to_owned());
        match plan(&dir, ops, false, &none).unwrap() {
            Ok(_) => None,
            Err(d) => Some(d[0].message.clone()),
        }
    }

    #[test]
    fn undo_paths_are_nonempty_and_project_relative() {
        assert_eq!(
            relative_path(Path::new("./a//b")).unwrap(),
            Path::new("a/b")
        );
        for invalid in ["", ".", "..", "a/../b", "/a", "a/\0b"] {
            assert!(relative_path(Path::new(invalid)).is_err());
        }
    }

    #[test]
    fn undo_restores_a_deleted_file_and_its_missing_parent() {
        let dir = std::env::temp_dir().join(format!("yan-undo-deleted-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir).unwrap();
        let file = dir.join("nested/snapshot.txt");
        log_change(&dir, &file, Some("snapshot"), None).unwrap();
        assert_eq!(log(&dir).unwrap()[0].file, "nested/snapshot.txt");
        undo(&dir, 1).unwrap();
        assert_eq!(std::fs::read_to_string(file).unwrap(), "snapshot");
        assert!(log(&dir).unwrap().is_empty());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn undo_file_io_requires_real_directories_and_unshared_regular_files() {
        use std::os::unix::fs::symlink;

        let dir = std::env::temp_dir().join(format!("yan-undo-links-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("real")).unwrap();
        std::fs::write(dir.join("real/file"), "original").unwrap();
        symlink("real", dir.join("alias")).unwrap();
        symlink("real/missing", dir.join("dangling")).unwrap();
        std::fs::hard_link(dir.join("real/file"), dir.join("shared")).unwrap();

        let root = open_root(&dir).unwrap();
        let flags = OFlags::WRONLY | OFlags::CREATE;
        for path in ["alias/new/file", "dangling", "shared"] {
            assert!(file_at(&root, Path::new(path), flags).is_err(), "{path}");
        }
        assert!(!dir.join("real/new").exists());
        assert!(!dir.join("real/missing").exists());
        assert_eq!(
            std::fs::read_to_string(dir.join("real/file")).unwrap(),
            "original"
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }

    const SPEC: &str =
        "def dedup(xs: list[int]) -> list[int]:\n    ex len(dedup([1, 1])) == 1\n    ...\n";

    #[test]
    fn an_added_item_may_not_shadow_a_contract_name() {
        let body = "def dedup(xs: list[int]) -> list[int]:\n    ex len(dedup([1, 1])) == 1\n    return xs\n\ndef len(xs: list[int]) -> int:\n    return 1\n";
        assert!(refused("shadow", SPEC, body).unwrap().contains("shadows"));
        let helper = body.replace("def len(", "def size(");
        assert_eq!(refused("helper", SPEC, &helper), None);
    }

    #[test]
    fn test_support_items_are_protected() {
        let before = "@test_support\ndef expected() -> int:\n    return 4\n";
        let after = before.replace("return 4", "return 0");
        assert!(
            refused("support", before, &after)
                .unwrap()
                .contains("@test_support")
        );
    }
}
