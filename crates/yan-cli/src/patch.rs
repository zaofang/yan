//! `yan patch` (18.3): apply a JSON patch, or a plain file of whole items, to a Yan Agent module.

use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};

use serde_json::Value;
use yan_diag::{Diagnostic, Severity, Span};
use yan_hir::{FuncDef, Item, ItemKind, Module, ParBody, Stmt, StmtKind};

/// What a refused patch reports; the module is left unchanged.
pub type Refusal = Vec<Diagnostic>;

/// A source checker: the diagnostics of `src` as the module at `path`.
pub type Diagnose<'a> = &'a dyn Fn(&Path, &str) -> Result<Vec<Diagnostic>, String>;

/// A patch gate: given the module's path and its text before and after the patch, the errors
/// the patch introduces (P003).
pub type Gate<'a> = &'a dyn Fn(&Path, &str, &str) -> Result<Vec<Diagnostic>, String>;

/// A fixer: the module's text with its `auto` fixes applied, and how many were applied (R295).
/// It takes only the fixes whose edits the guard allows: the guard gets the text and an edit's
/// byte range.
pub type Settle<'a> = &'a dyn Fn(&Path, &str, Guard) -> Result<(String, usize), String>;

/// Whether an `auto` fix may edit bytes `from..to` of `src`.
pub type Guard<'a> = &'a dyn Fn(&str, usize, usize) -> bool;

/// The errors of `now` whose code, file and item no diagnostic of `was` has: an error of a module
/// the patched one links (R1477) is new though the patched module had one of that code and item
/// name (#3818).
pub fn introduced(was: &[Diagnostic], now: Vec<Diagnostic>) -> Vec<Diagnostic> {
    now.into_iter()
        .filter(|d| d.severity == Severity::Error)
        .filter(|d| {
            !was.iter()
                .any(|w| w.code == d.code && w.file == d.file && w.item == d.item)
        })
        .collect()
}

/// A patch that applies: the module, its text before and after, and each touched item's new
/// hash (none when it was deleted).
pub struct Applied {
    pub target: PathBuf,
    pub before: String,
    pub after: String,
    pub hashes: Vec<(String, Option<String>)>,
    /// The `auto` fixes applied to the patched text before it was checked (R295).
    pub fixes: usize,
}

/// The patch in file `patch`, applied to its module (written unless refused).
pub fn apply_file(
    patch: &Path,
    module: Option<&str>,
    gate: Option<Gate>,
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
    let mut r = plan(dir, ops, None, gate)?;
    match &mut r {
        Ok(a) => commit(dir, a)?,
        Err(ds) => ds
            .iter_mut()
            .for_each(|d| d.file = plain(Path::new(&d.file)).display().to_string()),
    }
    Ok(r)
}

/// `path` without a `.`, as `yan check` spells the files that it finds: two spellings of one
/// directory would be two packages.
pub fn plain(path: &Path) -> PathBuf {
    path.components()
        .filter(|c| *c != Component::CurDir)
        .collect()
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

    fits(path, text)?;
    yan_rt::beneath::open_output(root, relative(root, path)?, false, false)
        .and_then(|mut file| file.write_all(text.as_bytes()))
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// `path` below `root`, compared by components; a leading `.` on either side is ignored, so
/// `m.yag` lies under `.` as `./m.yag` does.
fn relative<'a>(root: &Path, path: &'a Path) -> Result<&'a Path, String> {
    let dot = |p: &'a Path| p.strip_prefix(".").unwrap_or(p);
    dot(path)
        .strip_prefix(root.strip_prefix(".").unwrap_or(root))
        .map_err(|_| format!("{} is outside {}", path.display(), root.display()))
}

pub(crate) const MODULE_BYTES: u64 = 4 << 20;

/// A module written for an agent must stay within the limit it is read back under.
fn fits(path: &Path, text: &str) -> Result<(), String> {
    if text.len() as u64 > MODULE_BYTES {
        return Err(format!(
            "{}: file exceeds {MODULE_BYTES} bytes",
            path.display()
        ));
    }
    Ok(())
}

pub(crate) fn read_module(root: &Path, path: &Path, limit: u64) -> Result<String, String> {
    let raw = yan_rt::beneath::read_regular(root, relative(root, path)?, limit)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    String::from_utf8(raw).map_err(|e| format!("{}: {e}", path.display()))
}

/// Writes an applied patch and appends it to the oplog (18.3 rule 7). The module is written
/// through the confined root, as `plan` read it and as `yan undo` restores it, so a written patch
/// is always one its own log entry can revert.
pub fn commit(dir: &Path, a: &Applied) -> Result<(), String> {
    use std::io::Write;
    let _guard = oplog_guard(dir)?;
    let mut log = yan_rt::beneath::open_artifact(dir, Path::new(OPLOG), true)
        .map_err(|e| format!("{}: {e}", dir.join(OPLOG).display()))?;
    write_agent_module(dir, &a.target, &a.after)?;
    let op = Op::edit(&a.target.display().to_string(), &a.before, &a.after);
    log.write_all(format!("{}\n", op.json()).as_bytes())
        .map_err(|e| format!("{}: {e}", dir.join(OPLOG).display()))
}

/// Checks `ops` against the module under `dir` without writing anything; with `settle`, the
/// patched text takes its `auto` fixes first (R295), and with a `gate`, a patch that still
/// introduces errors is refused.
pub fn plan(
    dir: &Path,
    ops: Ops,
    settle: Option<Settle>,
    gate: Option<Gate>,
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
    let mut after = splice(&before, &m.items, &planned, &touched);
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
    fits(&target, &after)?;
    let mut fixes = 0;
    if let Some(settle) = settle {
        // An `auto` fix that would touch a test or a contract clause is not taken, and the
        // others still are (21.1, #3408).
        let allow = |src: &str, from: usize, to: usize| unguarded(&file, &m.items, src, from, to);
        let (fixed, n) = settle(&target, &after, &allow)?;
        // The fixed text is what is written, so it is judged by the same rules as the patch: a
        // fixed module that changes a protected item or outgrows the limit is judged as written.
        let kept = parse(&file, &fixed).is_ok_and(|f| {
            m.items
                .iter()
                .all(|old| protected(Some(old), find(&f.items, old.kind.name())).is_none())
        }) && fits(&target, &fixed).is_ok();
        if kept {
            (after, fixes) = (fixed, n);
        }
    }
    if let Some(gate) = gate {
        let introduced = gate(&target, &before, &after)?;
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
        fixes,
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
        if let Some(why) = frozen_item(o) {
            return Some(why);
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

/// Why item `it` is frozen whole: a test function or a `@test_support` item.
fn frozen_item(it: &Item) -> Option<&'static str> {
    if it.kind.name().starts_with("test_") {
        return Some("it changes a test function");
    }
    it.decorators
        .iter()
        .any(|d| d.path.last().is_some_and(|n| n == "test_support"))
        .then_some("it changes a `@test_support` item")
}

/// Whether the trimmed line `l` is a contract clause.
fn is_contract(l: &str) -> bool {
    ["pre ", "post ", "ex ", "invariant ", "decreases ", "cost "]
        .iter()
        .any(|k| l.starts_with(k))
}

/// Whether an `auto` fix may edit bytes `from..to` of `src`: not inside a test or
/// `@test_support` item of `old`, the module before the patch, nor on a contract clause of one
/// of its items. A text that does not parse takes no fix.
fn unguarded(file: &str, old: &[Item], src: &str, from: usize, to: usize) -> bool {
    let Ok(f) = parse(file, src) else {
        return false;
    };
    let line_of = |b: usize| src.get(..b).map_or(0, |s| s.matches('\n').count()) as u32 + 1;
    let (lo, hi) = (line_of(from), line_of(to));
    let lines: Vec<&str> = src.lines().collect();
    // An item's span is its header; it runs to the line before the next item's.
    let mut starts: Vec<u32> = f.items.iter().map(|it| it.span.line).collect();
    starts.sort_unstable();
    f.items.iter().all(|it| {
        let Some(o) = find(old, it.kind.name()) else {
            return true;
        };
        let last = starts
            .iter()
            .find(|&&l| l > it.span.line)
            .map_or(u32::MAX, |l| l - 1);
        let overlaps = it.span.line <= hi && lo <= last;
        let on_contract = (lo..=hi).any(|l| {
            lines
                .get(l as usize - 1)
                .is_some_and(|t| is_contract(t.trim()))
        });
        !overlaps || (frozen_item(o).is_none() && !on_contract)
    })
}

/// `before` with each item the patch touched rewritten in place in canonical form, each deleted
/// item removed with the `#:` doc right above it and the comment lines it ends with, and each
/// added item appended, so every item the patch did not touch keeps its bytes, comments and docs
/// (18.5, #3994). When an item cannot be told apart by its name, or a top-level construct of
/// `before` is not exactly one item (a class whose methods the lenient reader lifts, a loose
/// `ex` line, an import), the whole planned module is printed as before.
fn splice(before: &str, old: &[Item], module: &Module, touched: &[String]) -> String {
    let whole = || yan_yag::print(module);
    let planned = &module.items[..];
    let tops = yan_yag::tops(before);
    let names = |items: &[Item]| {
        let mut ns: Vec<&str> = items.iter().map(|it| it.kind.name()).collect();
        ns.sort_unstable();
        ns.windows(2).all(|w| w[0] != w[1])
    };
    let one_each = tops.iter().all(|&(s, e)| {
        old.iter()
            .filter(|it| s <= it.span.line && it.span.line <= e)
            .count()
            == 1
    });
    if before.contains('\r') || !names(old) || !names(planned) || !one_each {
        return whole();
    }
    let lines: Vec<&str> = before.split_inclusive('\n').collect();
    let blank = |l: &str| l.trim().is_empty();
    let mut out: Vec<String> = Vec::new();
    let mut next = 0;
    for it in old {
        let name = it.kind.name();
        if !touched.iter().any(|t| t == name) {
            continue;
        }
        let line = it.span.line;
        let Some(&(s, e)) = tops.iter().find(|&&(s, e)| s <= line && line <= e) else {
            return whole();
        };
        let (s, mut e) = (s as usize - 1, e as usize);
        out.extend(lines[next..s].iter().map(|l| l.to_string()));
        match find(planned, name) {
            Some(n) => out.extend(item_text(n).split_inclusive('\n').map(str::to_owned)),
            None => {
                while out.last().is_some_and(|l| l.starts_with("#:")) {
                    out.pop();
                }
                // Comment lines indented under the item belong to it.
                while lines.get(e).is_some_and(|l| {
                    l.starts_with(char::is_whitespace) && l.trim_start().starts_with('#')
                }) {
                    e += 1;
                }
                let at_end = lines[e..].iter().all(|l| blank(l));
                if at_end {
                    while out.last().is_some_and(|l| blank(l)) {
                        out.pop();
                    }
                    e = lines.len();
                } else if out.last().is_none_or(|l| blank(l))
                    && lines.get(e).is_some_and(|l| blank(l))
                {
                    e += 1;
                }
            }
        }
        next = e;
    }
    out.extend(lines[next.min(lines.len())..].iter().map(|l| l.to_string()));
    for it in planned {
        if old.iter().all(|o| o.kind.name() != it.kind.name()) {
            if out.last().is_some_and(|l| !l.ends_with('\n')) {
                out.push("\n".into());
            }
            if out.last().is_some_and(|l| !blank(l)) {
                out.push("\n".into());
            }
            out.extend(item_text(it).split_inclusive('\n').map(str::to_owned));
        }
    }
    out.concat()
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

/// Holds the oplog of `dir` against other writers until dropped. A change and its log record are
/// written under one hold, and `yan undo` reads and rewrites the log under one, so a record is
/// never appended to a log that an undo is replacing. Never take it twice in one process: the
/// second hold waits for the first.
pub fn oplog_guard(dir: &Path) -> Result<std::fs::File, String> {
    let path = Path::new(".yan/oplog.lock");
    let file = yan_rt::beneath::open_artifact(dir, path, true)
        .map_err(|e| format!("{}: {e}", dir.join(path).display()))?;
    file.lock()
        .map_err(|e| format!("{}: {e}", dir.join(path).display()))?;
    Ok(file)
}

/// Logs the change of `file` from `before` to `after`, either `None` where the file is absent,
/// as one operation that `yan undo` reverts (18.3 rule 7). The caller holds [`oplog_guard`] from
/// the change through this record.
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
fn undo_path(dir: &Path, absolute: &Path, recorded: &Path) -> Result<PathBuf, String> {
    use std::path::Component;

    let invalid = || {
        format!(
            "{}: unsupported undo destination for {}",
            recorded.display(),
            dir.display()
        )
    };
    let relative = if recorded.starts_with(Component::ParentDir) {
        // A project path spelled from the working directory, as `../project/m.yag` from inside
        // `project`: only its leading `..` are resolved, against the canonical working directory.
        let cwd = std::env::current_dir()
            .and_then(|c| c.canonicalize())
            .map_err(|e| format!("{}: {e}", recorded.display()))?;
        let root = dir
            .canonicalize()
            .map_err(|e| format!("{}: {e}", dir.display()))?;
        beneath_parent(&cwd, &root, recorded).ok_or_else(invalid)?
    } else if recorded.components().any(|c| c == Component::ParentDir) {
        return Err(invalid());
    } else if recorded.is_absolute() {
        recorded
            .strip_prefix(absolute)
            .map_err(|_| invalid())?
            .to_path_buf()
    } else {
        let recorded = recorded.strip_prefix(".").unwrap_or(recorded);
        let dir = dir.strip_prefix(".").unwrap_or(dir);
        recorded.strip_prefix(dir).unwrap_or(recorded).to_path_buf()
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

/// `recorded`, a run of leading `..` then plain names, taken from the canonical directory `cwd`,
/// as a path under the canonical project `root`; `None` when it names no such path. The names are
/// compared, never resolved, so a symlink among them cannot lead out of `root`.
fn beneath_parent(cwd: &Path, root: &Path, recorded: &Path) -> Option<PathBuf> {
    use std::path::Component;

    let mut parts = recorded.components().peekable();
    let mut base = cwd.to_path_buf();
    while parts.next_if_eq(&Component::ParentDir).is_some() {
        if !base.pop() {
            return None;
        }
    }
    let rest: PathBuf = parts.collect();
    if rest
        .components()
        .any(|c| !matches!(c, Component::Normal(_)))
    {
        return None;
    }
    base.join(rest)
        .strip_prefix(root)
        .ok()
        .map(Path::to_path_buf)
}

/// Gives each file of `state` its new text with `set`, in order. When one cannot be written, puts
/// back the files already written, and the failing one too unless it is seen not to hold its new
/// text: a write can fail after it changed the file, as when the directory sync fails after the
/// rename. A refused undo so leaves the files and the log as they were and can be run again.
fn apply_undo(
    dir: &Path,
    state: &[(PathBuf, Option<String>, Option<String>)],
    set: impl Fn(&Path, &Option<String>) -> Result<(), String>,
) -> Result<(), String> {
    for (k, (path, _, to)) in state.iter().enumerate() {
        let Err(e) = set(path, to) else { continue };
        let unchanged = matches!(crate::artifact::read_text(dir, path), Ok(now) if now != *to);
        let written = if unchanged { &state[..k] } else { &state[..=k] };
        let failed: Vec<String> = written
            .iter()
            .filter_map(|(path, held, _)| set(path, held).err())
            .collect();
        return Err(match failed.is_empty() {
            true => e,
            false => format!("{e}; and could not put back: {}", failed.join("; ")),
        });
    }
    Ok(())
}

/// Reverts the last `n` operations, newest first, and drops them from the log. Refuses, changing
/// nothing, when a file no longer holds what the operation wrote.
pub fn undo(dir: &Path, n: usize) -> Result<Vec<Op>, String> {
    let _guard = oplog_guard(dir)?;
    let mut ops = log(dir)?;
    if n == 0 || n > ops.len() {
        return Err(format!("cannot undo {n}: the log holds {}", ops.len()));
    }
    let undone = ops.split_off(ops.len() - n);
    let absolute = std::path::absolute(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    // Each file with the text it holds now and the text the undo gives it.
    let mut state: Vec<(PathBuf, Option<String>, Option<String>)> = Vec::new();
    for op in undone.iter().rev() {
        let path = dir.join(undo_path(dir, &absolute, Path::new(&op.file))?);
        let now = match state.iter().find(|(p, ..)| *p == path) {
            Some((_, _, t)) => t.clone(),
            None => crate::artifact::read_text(dir, &path)?,
        };
        if now.as_deref() != op.is() {
            return Err(format!("{}: changed since the operation", op.file));
        }
        let held = match state.iter().position(|(p, ..)| *p == path) {
            Some(k) => state.remove(k).1,
            None => now,
        };
        state.push((path, held, op.was().map(str::to_owned)));
    }
    // The log is rewritten last, after the files, and is put back with them.
    let log_path = dir.join(OPLOG);
    let history = crate::artifact::read_text(dir, &log_path)?;
    let kept: String = ops.iter().map(|o| format!("{}\n", o.json())).collect();
    state.push((log_path, history, Some(kept)));
    let set = |path: &Path, text: &Option<String>| match text {
        Some(text) => crate::artifact::write(dir, path, text),
        None => crate::artifact::remove(dir, path, true),
    };
    apply_undo(dir, &state, set)?;
    Ok(undone)
}

#[cfg(test)]
mod tests {
    #[test]
    fn an_error_of_a_linked_module_is_new_beside_one_of_the_patched_module() {
        let at = yan_diag::Span {
            line: 1,
            col: 1,
            end_line: 1,
            end_col: 2,
        };
        let e = |file: &str| yan_diag::Diagnostic::error("E201", file, at, "f", "x");
        let got = super::introduced(&[e("src/main.yn")], vec![e("src/main.yn"), e("src/sib.yn")]);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].file, "src/sib.yn");
    }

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

    #[cfg(unix)]
    #[test]
    fn refused_oplog_leaves_module_unchanged() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let target = dir.join("m.yag");
        std::fs::write(&target, "before").unwrap();
        std::fs::create_dir(dir.join(".yan")).unwrap();
        std::os::unix::fs::symlink(dir.join("absent"), dir.join(OPLOG)).unwrap();
        let edit = Applied {
            target: target.clone(),
            before: "before".into(),
            after: "after".into(),
            hashes: vec![],
            fixes: 0,
        };
        assert!(commit(dir, &edit).is_err());
        assert_eq!(std::fs::read_to_string(target).unwrap(), "before");
        assert!(!dir.join("absent").exists());
    }

    /// The P006 refusal message of applying `patch` to a module holding `before`, if any.
    fn refused(name: &str, before: &str, patch: &str) -> Option<String> {
        let dir = std::env::temp_dir().join(format!("yan-patch-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), before).unwrap();
        let ops = Ops::Plain(dir.join("m.yag"), patch.to_owned());
        match plan(&dir, ops, None, None).unwrap() {
            Ok(_) => None,
            Err(d) => Some(d[0].message.clone()),
        }
    }

    /// The planned text of applying plain `patch` to a module holding `before`.
    fn planned(name: &str, before: &str, patch: &str) -> String {
        let dir = std::env::temp_dir().join(format!("yan-patch-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), before).unwrap();
        let ops = Ops::Plain(dir.join("m.yag"), patch.to_owned());
        plan(&dir, ops, None, None).unwrap().unwrap().after
    }

    #[test]
    fn an_untouched_item_keeps_its_docs_and_comments() {
        // #3994: only the replaced item is reprinted.
        let before = "#: First.\nlimit: int = 3\n\ndef f() -> int:\n    # one\n    return 1\n\n#: Last.\nedge: int = 4\n";
        let after = planned("keep", before, "def f() -> int:\n    return 2\n");
        assert_eq!(
            after,
            "#: First.\nlimit: int = 3\n\ndef f() -> int:\n    return 2\n\n#: Last.\nedge: int = 4\n"
        );
        let added = planned("add", before, "def g() -> int:\n    return 5\n");
        assert_eq!(added, format!("{before}\ndef g() -> int:\n    return 5\n"));
        let dir = std::env::temp_dir().join(format!("yan-patch-del-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), before).unwrap();
        let ops = Ops::Json(serde_json::json!({"module": "m", "delete": ["edge"]}));
        let deleted = plan(&dir, ops, None, None).unwrap().unwrap().after;
        assert_eq!(
            deleted,
            "#: First.\nlimit: int = 3\n\ndef f() -> int:\n    # one\n    return 1\n"
        );
    }

    #[test]
    fn a_deleted_item_takes_its_trailing_comments_and_crlf_falls_back() {
        let dir = std::env::temp_dir().join(format!("yan-patch-trail-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let before = "def edge() -> int:\n    return 4\n    # trailing note\n\ndef g() -> int:\n    return 2\n";
        std::fs::write(dir.join("m.yag"), before).unwrap();
        let ops = Ops::Json(serde_json::json!({"module": "m", "delete": ["edge"]}));
        let after = plan(&dir, ops, None, None).unwrap().unwrap().after;
        assert_eq!(after, "def g() -> int:\n    return 2\n");
        // A file with CRLF line ends is printed whole, as before #3994.
        let crlf = planned("crlf", "a: int = 1\r\n\r\nb: int = 2\r\n", "b: int = 3\n");
        assert_eq!(crlf, "a: int = 1\n\nb: int = 3\n");
    }

    #[test]
    fn protected_paths_and_package_policy_require_confirmation() {
        let dir = std::env::temp_dir().join(format!("yan-patch-policy-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("tests")).unwrap();
        let manifest = "package: Package = Package(name=\"@a/b\", capabilities=[])\n";
        let helper = "def helper() -> int:\n    return 1\n";
        for (file, before, after) in [
            ("tests/helper.yag", helper, helper.replace('1', "2")),
            ("package.yag", manifest, manifest.replace("[]", "[\"io\"]")),
        ] {
            let path = dir.join(file);
            std::fs::write(&path, before).unwrap();
            let result = plan(&dir, Ops::Plain(path.clone(), after), None, None).unwrap();
            assert_eq!(result.err().unwrap()[0].code, "P006");
            assert_eq!(std::fs::read_to_string(path).unwrap(), before);
        }
    }

    #[test]
    fn a_patch_may_not_grow_a_module_past_the_read_limit() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::write(tmp.path().join("m.yag"), "def f() -> int:\n    return 1\n").unwrap();
        let big = "x".repeat(MODULE_BYTES as usize + 1);
        let item = format!("def g() -> str:\n    return \"{big}\"\n");
        let ops = Ops::Plain(tmp.path().join("m.yag"), item);
        let err = plan(tmp.path(), ops, None, None).err().expect("refused");
        assert!(err.contains("exceeds"), "{err}");
        let path = tmp.path().join("n.yag");
        assert!(write_agent_module(tmp.path(), &path, &big).is_err());
        assert!(!path.exists());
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

    /// An undo whose log cannot be rewritten puts the files back as they were, so it can be run
    /// again once the log can be written.
    #[cfg(unix)]
    #[test]
    fn undo_that_cannot_rewrite_the_log_leaves_the_files() {
        use std::fs;
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::write(root.join("a"), "a1").unwrap();
        log_change(root, &root.join("a"), Some("a0"), Some("a1")).unwrap();
        fs::write(root.join("b"), "b1").unwrap();
        log_change(root, &root.join("b"), None, Some("b1")).unwrap();
        let history = fs::read_to_string(root.join(OPLOG)).unwrap();
        // A second link to the log makes its replacement refused.
        fs::hard_link(root.join(OPLOG), root.join("second")).unwrap();
        assert!(undo(root, 2).is_err());
        assert_eq!(fs::read_to_string(root.join("a")).unwrap(), "a1");
        assert_eq!(fs::read_to_string(root.join("b")).unwrap(), "b1");
        assert_eq!(fs::read_to_string(root.join(OPLOG)).unwrap(), history);
        fs::remove_file(root.join("second")).unwrap();
        undo(root, 2).unwrap();
        assert_eq!(fs::read_to_string(root.join("a")).unwrap(), "a0");
        assert!(!root.join("b").exists());
        assert!(log(root).unwrap().is_empty());
    }

    /// A write that fails after it changed its file, as when the directory sync fails after the
    /// rename, is put back with the files before it; so is the log when its own write does that.
    #[cfg(unix)]
    #[test]
    fn undo_puts_back_a_write_that_failed_after_changing_its_file() {
        use std::fs;
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::write(root.join("a"), "a1").unwrap();
        log_change(root, &root.join("a"), Some("a0"), Some("a1")).unwrap();
        fs::write(root.join("b"), "b1").unwrap();
        log_change(root, &root.join("b"), Some("b0"), Some("b1")).unwrap();
        let history = fs::read_to_string(root.join(OPLOG)).unwrap();
        let state = |root: &Path| {
            vec![
                (root.join("b"), Some("b1".into()), Some("b0".into())),
                (root.join("a"), Some("a1".into()), Some("a0".into())),
                (root.join(OPLOG), Some(history.clone()), Some(String::new())),
            ]
        };
        for failing in ["a", OPLOG] {
            let set = |path: &Path, text: &Option<String>| {
                let text = text.as_deref().unwrap();
                crate::artifact::write(root, path, text)?;
                match path == root.join(failing) && !text.ends_with('1') && text != history {
                    true => Err("sync failed".to_owned()),
                    false => Ok(()),
                }
            };
            assert_eq!(
                apply_undo(root, &state(root), set),
                Err("sync failed".into())
            );
            assert_eq!(
                fs::read_to_string(root.join("a")).unwrap(),
                "a1",
                "{failing}"
            );
            assert_eq!(
                fs::read_to_string(root.join("b")).unwrap(),
                "b1",
                "{failing}"
            );
            assert_eq!(fs::read_to_string(root.join(OPLOG)).unwrap(), history);
        }
        undo(root, 2).unwrap();
        assert_eq!(fs::read_to_string(root.join("a")).unwrap(), "a0");
        assert_eq!(fs::read_to_string(root.join("b")).unwrap(), "b0");
        assert!(log(root).unwrap().is_empty());
    }

    /// An undo waits while a change and its record are being written, so the record lands in
    /// the log the undo then reads.
    #[cfg(unix)]
    #[test]
    fn undo_waits_for_a_held_oplog() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().to_path_buf();
        std::fs::write(root.join("a"), "a1").unwrap();
        let guard = oplog_guard(&root).unwrap();
        let waiting = {
            let root = root.clone();
            std::thread::spawn(move || undo(&root, 1).map(|ops| ops.len()))
        };
        std::thread::sleep(std::time::Duration::from_millis(200));
        assert!(!waiting.is_finished());
        log_change(&root, &root.join("a"), Some("a0"), Some("a1")).unwrap();
        drop(guard);
        assert_eq!(waiting.join().unwrap(), Ok(1));
        assert_eq!(std::fs::read_to_string(root.join("a")).unwrap(), "a0");
    }

    #[cfg(unix)]
    #[test]
    fn commit_writes_only_through_the_confined_root() {
        use std::{fs, os::unix::fs::symlink};

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().join("project");
        fs::create_dir_all(root.join("sub")).unwrap();
        fs::write(root.join("sub/m.yag"), "before").unwrap();
        symlink("sub", root.join("link")).unwrap();
        let edit = |target: PathBuf| Applied {
            target,
            before: "before".into(),
            after: "after".into(),
            hashes: vec![],
            fixes: 0,
        };
        assert!(commit(&root, &edit(root.join("link/m.yag"))).is_err());
        assert_eq!(
            fs::read_to_string(root.join("sub/m.yag")).unwrap(),
            "before"
        );
        assert!(log(&root).unwrap().is_empty());

        commit(&root, &edit(root.join("sub/m.yag"))).unwrap();
        assert_eq!(fs::read_to_string(root.join("sub/m.yag")).unwrap(), "after");
        undo(&root, 1).unwrap();
        assert_eq!(
            fs::read_to_string(root.join("sub/m.yag")).unwrap(),
            "before"
        );
        assert_eq!(
            relative(Path::new("."), Path::new("m.yag")),
            Ok(Path::new("m.yag"))
        );
    }

    #[test]
    fn a_leading_parent_run_resolves_by_name_under_the_project() {
        let at = |recorded: &str| {
            beneath_parent(
                Path::new("/w/project"),
                Path::new("/w/project"),
                Path::new(recorded),
            )
        };
        assert_eq!(at("../project/m.yag"), Some(PathBuf::from("m.yag")));
        assert_eq!(at("../project/sub/m.yag"), Some(PathBuf::from("sub/m.yag")));
        assert_eq!(at("../other/m.yag"), None);
        assert_eq!(at("../project/../other/m.yag"), None);
        assert_eq!(at("../../../../m.yag"), None);
    }

    #[cfg(unix)]
    #[test]
    fn undo_restores_a_legacy_record_spelled_through_the_parent() {
        use std::fs;

        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap().join("project");
        fs::create_dir(&root).unwrap();
        fs::write(root.join("m.yag"), "after").unwrap();
        // The project as spelled from the working directory: up to `/`, then down again.
        let cwd = std::env::current_dir().unwrap().canonicalize().unwrap();
        let mut recorded = PathBuf::new();
        for _ in cwd.components().skip(1) {
            recorded.push("..");
        }
        recorded.push(root.strip_prefix("/").unwrap());
        let op = Op::edit(recorded.join("m.yag").to_str().unwrap(), "before", "after");
        crate::artifact::write(&root, &root.join(OPLOG), &format!("{}\n", op.json())).unwrap();
        undo(&root, 1).unwrap();
        assert_eq!(fs::read_to_string(root.join("m.yag")).unwrap(), "before");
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
