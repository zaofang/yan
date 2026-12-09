//! `yan patch` (18.3): apply a JSON patch, or a plain file of whole items, to a Yan Agent module.

use std::collections::HashSet;
use std::path::{Path, PathBuf};

use serde_json::Value;
use yan_diag::{Diagnostic, Severity, Span};
use yan_hir::{FuncDef, Item, ItemKind, Module, ParBody, Stmt, StmtKind};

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
            Some(m) => module_name_path(dir, m)?,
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

/// Validate that an existing module is a regular file beneath the root (21.4).
pub fn module_path(dir: &Path, module: &str) -> Result<PathBuf, String> {
    let path = module_name_path(dir, module)?;
    let rel = relative(dir, &path)?;
    yan_rt::beneath::open_regular(dir, rel).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(path)
}

/// The relative name of a module, as a path rooted at `dir`.
pub(crate) fn module_name_path(dir: &Path, module: &str) -> Result<PathBuf, String> {
    let ident = |s: &str| {
        s.chars()
            .next()
            .is_some_and(|c| c.is_alphabetic() || c == '_')
            && s.chars().all(|c| c.is_alphanumeric() || c == '_')
    };
    if !module.split('.').all(ident) {
        return Err(format!("`{module}` is not a module name"));
    }
    Ok(dir.join(format!("{}.yag", module.replace('.', "/"))))
}

// Agent creation and spec checks can name a module that is not on disk yet.
pub(crate) fn module_create_path(dir: &Path, module: &str) -> Result<PathBuf, String> {
    let path = module_name_path(dir, module)?;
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

    yan_rt::beneath::open_output(root, relative(root, path)?, false, false)
        .and_then(|mut file| file.write_all(text.as_bytes()))
        .map_err(|e| format!("{}: {e}", path.display()))
}

fn relative<'a>(root: &Path, path: &'a Path) -> Result<&'a Path, String> {
    path.strip_prefix(root)
        .map_err(|_| format!("{} is outside {}", path.display(), root.display()))
}

pub(crate) const MODULE_BYTES: u64 = 4 << 20;

pub(crate) fn read_module(root: &Path, path: &Path, limit: u64) -> Result<String, String> {
    let raw = yan_rt::beneath::read_regular(root, relative(root, path)?, limit)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    String::from_utf8(raw).map_err(|e| format!("{}: {e}", path.display()))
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
        Ops::Json(v) => module_name_path(
            dir,
            v["module"].as_str().ok_or("the patch has no `module`")?,
        )?,
        Ops::Plain(t, _) => t.clone(),
    };
    let file = target.display().to_string();
    let before = read_module(dir, &target, MODULE_BYTES)?;
    let m = parse(&file, &before)?;
    let refuse = |code: &str, at: Span, msg: String| {
        Ok(Err(vec![Diagnostic::error(code, &file, at, "", msg)]))
    };
    let mut items = m.items.clone();
    let mut touched: Vec<String> = Vec::new();
    match ops {
        Ops::Plain(_, src) => {
            let incoming = parse(&file, &src)?;
            if let Some(it) = duplicate(&incoming.items) {
                return refuse(
                    "P005",
                    it.span,
                    yan_diag::message("P005", &[("name", it.kind.name())]),
                );
            }
            for it in incoming.items {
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
    let planned = Module { items, ..m.clone() };
    let items = &planned.items;
    let after = yan_yag::print(&planned);
    if after != before {
        let real = target.canonicalize().map_err(|e| format!("{file}: {e}"))?;
        let real_dir = dir
            .canonicalize()
            .map_err(|e| format!("{}: {e}", dir.display()))?;
        let why = protected_path(dir, &target)
            .or_else(|| protected_path(&real_dir, &real))
            .or_else(|| {
                (target.file_name().is_some_and(|n| n == "package.yag")
                    || real.file_name().is_some_and(|n| n == "package.yag"))
                .then_some(())
                .filter(|_| package_policy(&m) != package_policy(&planned))
                .map(|_| "it changes protected package policy")
            });
        if let Some(why) = why {
            return refuse(
                "P006",
                whole(),
                yan_diag::message("P006.protected", &[("name", &file), ("why", why)]),
            );
        }
    }
    let frozen_names: HashSet<String> = m.items.iter().flat_map(|it| contracts(it).1).collect();
    for name in &touched {
        let old = find(&m.items, name);
        let new = find(items, name);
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

/// §18.3 protects the package's test and FFI roots and the lockfile.
fn protected_path(dir: &Path, path: &Path) -> Option<&'static str> {
    if path.file_name().is_some_and(|n| n == "yan.lock") {
        return Some("it changes the lockfile");
    }
    let package = path
        .ancestors()
        .skip(1)
        .find(|p| p.join("package.yag").is_file())
        .unwrap_or(dir);
    match path
        .strip_prefix(package)
        .ok()?
        .components()
        .next()?
        .as_os_str()
        .to_str()?
    {
        "tests" => Some("it changes an item under `tests/`"),
        "ffi" => Some("it changes an FFI overlay"),
        _ => None,
    }
}

fn package_policy(m: &Module) -> Vec<(&str, String)> {
    yan_elab::package_args(m)
        .into_iter()
        .flatten()
        .filter_map(|a| {
            let name = a.name.as_deref()?;
            let yan_hir::ArgKind::Expr(value) = &a.kind else {
                return None;
            };
            matches!(name, "capabilities" | "approvers" | "trust")
                .then(|| (name, yan_yag::print_expr(value, 0)))
        })
        .collect()
}

/// R300 and 18.3: test functions, `@test_support` items and contract clauses are protected.
fn protected(old: Option<&Item>, new: Option<&Item>) -> Option<&'static str> {
    if let Some(o) = old
        && new.is_none_or(|n| item_text(n) != item_text(o))
    {
        if matches!(o.kind, yan_hir::ItemKind::Extern(_)) {
            return Some("it changes an extern block");
        }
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
    if old.is_none() && new.is_some_and(|n| matches!(n.kind, yan_hir::ItemKind::Extern(_))) {
        return Some("it adds an extern block");
    }
    let fingerprint = |it: Option<&Item>| it.and_then(|it| contracts(it).0);
    (old.is_some() && fingerprint(old) != fingerprint(new))
        .then_some("it changes a contract clause")
}

/// Render only parsed clauses and the scope tree that owns them. Canonical rendering
/// discards source spans without losing continuation expressions or treating docs as clauses.
fn contracts(it: &Item) -> (Option<String>, HashSet<String>) {
    let mut projected = it.clone();
    let mut names = HashSet::new();
    let mut project = |f: &mut FuncDef| {
        let Some(b) = &mut f.body else { return false };
        names.extend(yan_elab::contract_references(&b.contracts, &[]));
        b.doc = None;
        contract_scopes(&mut b.stmts, &mut names);
        !b.contracts.is_empty() || !b.stmts.is_empty()
    };
    let has_contracts = match &mut projected.kind {
        ItemKind::Func(f) | ItemKind::Lemma(f) | ItemKind::Sub(f) => project(f),
        ItemKind::Impl(i) => {
            i.fns.retain_mut(|(_, f)| project(f));
            i.subs.retain_mut(|(_, f)| project(f));
            !i.fns.is_empty() || !i.subs.is_empty()
        }
        ItemKind::Trait(t) => {
            t.sigs.retain_mut(|(_, f)| project(f));
            if let Some(derived) = &mut t.derived {
                derived.retain_mut(|(_, f)| project(f));
            }
            !t.sigs.is_empty() || t.derived.as_ref().is_some_and(|d| !d.is_empty())
        }
        _ => false,
    };
    projected.decorators.clear();
    (has_contracts.then(|| item_text(&projected)), names)
}

fn contract_scopes(stmts: &mut Vec<Stmt>, names: &mut HashSet<String>) {
    use StmtKind as K;
    let mut last = 0;
    let mut scopes = Vec::new();
    for mut stmt in std::mem::take(stmts) {
        let mut nested = |body: &mut Vec<Stmt>| {
            contract_scopes(body, names);
            !body.is_empty()
        };
        let has = match &mut stmt.kind {
            K::Unsafe(body)
            | K::StageFor { body, .. }
            | K::Par {
                body: ParBody::Block(body),
                ..
            } => nested(body),
            K::StageIf { then, els, .. } => nested(then) | els.as_mut().is_some_and(&mut nested),
            K::If { arms, els } => {
                let mut has = false;
                for (_, b) in arms {
                    has |= nested(&mut b.stmts);
                }
                has | els.as_mut().is_some_and(|b| nested(&mut b.stmts))
            }
            K::Match { cases, .. } => {
                let mut has = false;
                for c in cases {
                    has |= nested(&mut c.body_mut().stmts);
                }
                has
            }
            K::Select(arms) => {
                let mut has = false;
                for a in arms {
                    has |= nested(&mut a.body.stmts);
                }
                has
            }
            K::With { body, .. } => nested(&mut body.stmts),
            K::While {
                contracts, body, ..
            }
            | K::For {
                contracts, body, ..
            }
            | K::Par {
                body: ParBody::For {
                    contracts, body, ..
                },
                ..
            } => {
                let has = nested(body);
                names.extend(yan_elab::contract_references(&[], contracts));
                has || !contracts.is_empty()
            }
            _ => continue,
        };
        if has {
            last = scopes.len() + 1;
        } else {
            // Keep a slot for earlier sibling scopes so identical loop headers cannot
            // move a clause from one sibling to another.
            stmt.kind = K::Pass;
        }
        scopes.push(stmt);
    }
    scopes.truncate(last);
    *stmts = scopes;
}

/// Patch declarations are keyed by the same names that the planner uses for replacement.
pub(crate) fn duplicate(items: &[Item]) -> Option<&Item> {
    let mut seen = HashSet::new();
    items.iter().find(|it| !seen.insert(it.kind.name()))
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
    append(dir, &op)
}

fn append(dir: &Path, op: &Op) -> Result<(), String> {
    crate::artifact::append(dir, &dir.join(OPLOG), &format!("{}\n", op.json()))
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
    let Some(text) = crate::artifact::read_text(dir, &path)? else {
        return Ok(Vec::new());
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

/// Existing records contain the displayed target path. Accept an absolute target under the
/// selected project, a target prefixed by the original relative project path, or a bare path
/// relative to the selected project. Never resolve an untrusted component through the filesystem.
fn undo_path<'a>(dir: &Path, absolute: &Path, recorded: &'a Path) -> Result<&'a Path, String> {
    use std::path::Component;

    let invalid = || {
        format!(
            "{}: unsupported undo destination for {}",
            recorded.display(),
            dir.display()
        )
    };
    if recorded.components().any(|c| c == Component::ParentDir) {
        return Err(invalid());
    }
    let relative = if recorded.is_absolute() {
        recorded.strip_prefix(absolute).map_err(|_| invalid())?
    } else {
        let recorded = recorded.strip_prefix(".").unwrap_or(recorded);
        let dir = dir.strip_prefix(".").unwrap_or(dir);
        recorded.strip_prefix(dir).unwrap_or(recorded)
    };
    if relative.as_os_str().is_empty()
        || relative == Path::new(OPLOG)
        || relative
            .components()
            .any(|c| !matches!(c, Component::Normal(_)))
    {
        return Err(invalid());
    }
    Ok(relative)
}

/// Reverts the last `n` operations, newest first, and drops them from the log. Refuses, changing
/// nothing, when a file no longer holds what the operation wrote.
pub fn undo(dir: &Path, n: usize) -> Result<Vec<Op>, String> {
    let mut ops = log(dir)?;
    if n == 0 || n > ops.len() {
        return Err(format!("cannot undo {n}: the log holds {}", ops.len()));
    }
    let undone = ops.split_off(ops.len() - n);
    let absolute = std::path::absolute(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let mut state: Vec<(PathBuf, Option<String>)> = Vec::new();
    for op in undone.iter().rev() {
        let path = dir.join(undo_path(dir, &absolute, Path::new(&op.file))?);
        let now = match state.iter().find(|(p, _)| *p == path) {
            Some((_, t)) => t.clone(),
            None => crate::artifact::read_text(dir, &path)?,
        };
        if now.as_deref() != op.is() {
            return Err(format!("{}: changed since the operation", op.file));
        }
        state.retain(|(p, _)| *p != path);
        state.push((path, op.was().map(str::to_owned)));
    }
    for (path, text) in &state {
        match text {
            Some(text) => crate::artifact::write(dir, path, text)?,
            None => crate::artifact::remove(dir, path, true)?,
        }
    }
    let kept: String = ops.iter().map(|o| format!("{}\n", o.json())).collect();
    crate::artifact::write(dir, &dir.join(OPLOG), &kept)?;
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
        let path = super::module_create_path(&root, "linked.m").unwrap();
        assert!(super::write_agent_module(&root, &path, "new").is_err());
        assert!(!outside.join("m.yag").exists());
        std::fs::create_dir(root.join("real")).unwrap();
        let path = super::module_create_path(&root, "real.m").unwrap();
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

    #[test]
    fn protected_paths_and_package_policy_require_confirmation() {
        let dir = std::env::temp_dir().join(format!("yan-patch-policy-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("tests")).unwrap();
        let manifest = "package: Package = Package(name=\"@a/b\", capabilities=[])\n";
        let helper = "def helper() -> int:\n    return 1\n";
        let none = |_: &Path, _: &str| Ok(Vec::new());
        for (file, before, after) in [
            ("tests/helper.yag", helper, helper.replace('1', "2")),
            ("package.yag", manifest, manifest.replace("[]", "[\"io\"]")),
        ] {
            let path = dir.join(file);
            std::fs::write(&path, before).unwrap();
            let result = plan(&dir, Ops::Plain(path.clone(), after), false, &none).unwrap();
            assert_eq!(result.err().unwrap()[0].code, "P006");
            assert_eq!(std::fs::read_to_string(path).unwrap(), before);
        }
    }

    const SPEC: &str =
        "def dedup(xs: list[int]) -> list[int]:\n    ex len(dedup([1, 1])) == 1\n    ...\n";

    #[cfg(unix)]
    #[test]
    fn undo_refuses_unsafe_paths_before_reverting_any_operation() {
        use std::{fs, os::unix::fs::symlink};

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("project");
        fs::create_dir(&root).unwrap();
        fs::write(root.join("local"), "after").unwrap();
        symlink(tmp.path(), root.join("linked")).unwrap();
        symlink(tmp.path().join("missing"), root.join("dangling")).unwrap();

        for path in [
            root.join("linked/missing"),
            root.join("dangling"),
            root.join("../missing"),
            tmp.path().join("missing"),
        ] {
            let mut refused = Op::edit(path.to_str().unwrap(), "before", "");
            refused.deleted = true;
            let valid = Op::edit("local", "before", "after");
            let history = format!("{}\n{}\n", refused.json(), valid.json());
            crate::artifact::write(&root, &root.join(OPLOG), &history).unwrap();
            assert!(undo(&root, 2).is_err(), "{}", path.display());
            assert_eq!(fs::read_to_string(root.join("local")).unwrap(), "after");
            assert_eq!(fs::read_to_string(root.join(OPLOG)).unwrap(), history);
            assert!(!tmp.path().join("missing").exists());
        }

        let dest = root.join("sub/restored");
        log_change(&root, &dest, Some("before"), None).unwrap();
        undo(&root, 1).unwrap();
        assert_eq!(fs::read_to_string(dest).unwrap(), "before");
    }

    #[test]
    fn parsed_function_and_loop_contracts_stay_in_their_scopes() {
        let src = "def f() -> int:\n    pre True\n    while False:\n        invariant True\n        pass\n    while False:\n        pass\n    return 1\n";
        assert_eq!(
            refused("body-only", src, &src.replace("return 1", "return 2")),
            None
        );
        let moved = src.replace("        invariant True\n", "").replace(
            "        pass\n    return",
            "        invariant True\n        pass\n    return",
        );
        assert!(
            refused("scope", src, &moved)
                .unwrap()
                .contains("contract clause")
        );
    }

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
