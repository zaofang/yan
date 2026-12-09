//! `yan patch` (18.3): apply a JSON patch, or a plain file of whole items, to a Yan Agent module.

use std::path::{Path, PathBuf};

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

/// Writes the agent's accepted module, validating the existing parent at the point of creation.
pub(crate) fn write_agent_module(root: &Path, path: &Path, text: &str) -> Result<(), String> {
    use std::io::Write;

    let rel = path
        .strip_prefix(root)
        .map_err(|_| format!("{}: outside {}", path.display(), root.display()))?;
    yan_rt::beneath::open_output(root, rel, false, false)
        .and_then(|mut file| file.write_all(text.as_bytes()))
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// Writes an applied patch and appends it to the oplog (18.3 rule 7).
pub fn commit(dir: &Path, a: &Applied) -> Result<(), String> {
    std::fs::write(&a.target, &a.after).map_err(|e| format!("{}: {e}", a.target.display()))?;
    oplog(dir, &a.target.display().to_string(), &a.before, &a.after)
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

/// 18.3 rule 7: every applied patch is appended to `.yan/oplog.jsonl`.
fn oplog(dir: &Path, file: &str, before: &str, after: &str) -> Result<(), String> {
    append(dir, &Op::edit(file, before, after))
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
        &file.display().to_string(),
        before.unwrap_or(""),
        after.unwrap_or(""),
    );
    op.created = before.is_none();
    op.deleted = after.is_none();
    crate::artifact::append(dir, &dir.join(OPLOG), &format!("{}\n", op.json()))
}

fn append(dir: &Path, op: &Op) -> Result<(), String> {
    use std::io::Write;
    let log = dir.join(OPLOG);
    std::fs::create_dir_all(log.parent().expect("the log has a directory"))
        .map_err(|e| format!("{}: {e}", log.display()))?;
    std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&log)
        .and_then(|mut f| writeln!(f, "{}", op.json()))
        .map_err(|e| format!("oplog: {e}"))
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
    let path = dir.join(OPLOG);
    let text = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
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
    let mut ops = log(dir)?;
    if n == 0 || n > ops.len() {
        return Err(format!("cannot undo {n}: the log holds {}", ops.len()));
    }
    let undone = ops.split_off(ops.len() - n);
    let mut state: Vec<(PathBuf, Option<String>)> = Vec::new();
    for op in undone.iter().rev() {
        let path = PathBuf::from(&op.file);
        let now = match state.iter().find(|(p, _)| *p == path) {
            Some((_, t)) => t.clone(),
            None if !path.exists() => None,
            None => Some(read(&path)?),
        };
        if now.as_deref() != op.is() {
            return Err(format!("{}: changed since the operation", op.file));
        }
        state.retain(|(p, _)| *p != path);
        state.push((path, op.was().map(str::to_owned)));
    }
    for (path, text) in &state {
        let err = |e: std::io::Error| format!("{}: {e}", path.display());
        match text {
            Some(text) => {
                if let Some(d) = path.parent().filter(|d| !d.as_os_str().is_empty()) {
                    std::fs::create_dir_all(d).map_err(err)?;
                }
                std::fs::write(path, text).map_err(err)?;
            }
            None if path.exists() => std::fs::remove_file(path).map_err(err)?,
            None => {}
        }
    }
    let kept: String = ops.iter().map(|o| format!("{}\n", o.json())).collect();
    std::fs::write(dir.join(OPLOG), kept).map_err(|e| format!("oplog: {e}"))?;
    Ok(undone)
}

#[cfg(test)]
mod tests {
    #[cfg(unix)]
    #[test]
    fn agent_module_creation_checks_the_parent_of_a_missing_file() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        let outside = temp.path().join("other");
        std::fs::create_dir(&root).unwrap();
        std::fs::create_dir(&outside).unwrap();
        std::os::unix::fs::symlink(&outside, root.join("linked")).unwrap();
        let path = super::module_path(&root, "linked.m").unwrap();
        assert!(super::write_agent_module(&root, &path, "new").is_err());
        assert!(!outside.join("m.yag").exists());
        std::fs::create_dir(root.join("real")).unwrap();
        let path = super::module_path(&root, "real.m").unwrap();
        super::write_agent_module(&root, &path, "new").unwrap();
        assert_eq!(std::fs::read_to_string(path).unwrap(), "new");
    }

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
