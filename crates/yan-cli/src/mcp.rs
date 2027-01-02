//! `yan mcp` (21.4): the agent server over stdio, newline-delimited JSON-RPC 2.0.
//! It serves `check`, `check_patch`, `apply_patch`, `autofix`, `doc_stub`, `sig`, `spec_check`,
//! `run_tests` and `debug`, answered from one query database that lives as long as the server. Code runs
//! only in a trusted root, under per-call and per-session budgets (R676).

use std::cell::RefCell;
use std::io::{BufRead, Write};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use serde_json::{Value, json};
use yan_db::Database;
use yan_db::Loaded;
use yan_diag::{DEFAULT_MAX_ERRORS, Diagnostic, Severity, finish};
use yan_interp::{Limits, Stop};

use crate::breaks;
use crate::examples::{self, Kind};
use crate::patch::{self, Ops};
use crate::w806::{self, Status};
use crate::{test, trust};

pub(crate) const PROTOCOL: &str = "2026-07-28";

/// What code may spend: steps (calls and loop iterations), wall-clock time and heap bytes
/// above what the process held when the code started.
#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub steps: u64,
    pub wall: Duration,
    pub heap: usize,
}

pub(crate) const PER_CALL: Budget = Budget {
    steps: 200_000_000,
    wall: Duration::from_secs(60),
    heap: 1 << 30,
};

pub(crate) const PER_SESSION: Budget = Budget {
    steps: 2_000_000_000,
    wall: Duration::from_secs(600),
    heap: 1 << 30,
};

impl Budget {
    pub(crate) fn min(self, o: Budget) -> Budget {
        Budget {
            steps: self.steps.min(o.steps),
            wall: self.wall.min(o.wall),
            heap: self.heap.min(o.heap),
        }
    }

    /// The limits of one run, at most `default`'s steps.
    pub fn limits(&self, default: Limits) -> Limits {
        Limits {
            steps: self.steps.min(default.steps),
            heap: self.heap,
            deadline: Some(Instant::now() + self.wall),
            ..default
        }
    }

    pub fn spend(&mut self, steps: u64, wall: Duration) {
        self.steps = self.steps.saturating_sub(steps);
        self.wall = self.wall.saturating_sub(wall);
    }
}

/// One `yan mcp` session over the modules under `root`.
pub struct Server {
    root: PathBuf,
    db: RefCell<Database>,
    trusted: bool,
    left: RefCell<Budget>,
    /// The agent's accepted specification, kept in process and never taken from tool arguments.
    pub(crate) frozen: Option<(PathBuf, yan_hir::Module)>,
}

impl Server {
    pub fn new(root: &Path, trusted: bool) -> Server {
        Server {
            root: root.to_path_buf(),
            db: RefCell::new(session_db(root, trusted)),
            trusted,
            left: RefCell::new(PER_SESSION),
            frozen: None,
        }
    }

    /// The budget of one call, taken from the session's; `spend` settles it.
    fn call_budget(&self) -> Budget {
        PER_CALL.min(*self.left.borrow())
    }

    fn settle(&self, given: Budget, left: Budget) {
        self.left
            .borrow_mut()
            .spend(given.steps - left.steps, given.wall - left.wall);
    }

    /// `run_tests` and `query` run repository code; refused until `yan trust` (R676).
    fn require_trust(&self, tool: &str) -> Result<(), String> {
        if self.trusted {
            return Ok(());
        }
        Err(format!(
            "`{tool}` runs repository code, and {} is not trusted; run `yan trust` there first",
            self.root.display()
        ))
    }
}

fn session_db(root: &Path, trusted: bool) -> Database {
    let db = Database::new(false, false).confined(root);
    if trusted { db } else { db.untrusted() }
}

pub fn serve(root: &Path) -> Result<(), String> {
    let server = Server::new(root, trust::is_trusted(root)?);
    serve_lines(root, |req| respond(&server, req))
}

/// Answers JSON-RPC lines from stdin with `respond` until stdin closes.
pub(crate) fn serve_lines(
    root: &Path,
    respond: impl Fn(&Value) -> Option<Value>,
) -> Result<(), String> {
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.map_err(|e| e.to_string())?;
        if let Some(r) = answer(&line, &respond, root) {
            writeln!(out, "{r}")
                .and_then(|()| out.flush())
                .map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

/// The reply to one line. A panic inside `respond` fails that request with I002, its record
/// written under `root` (#2231), and the server goes on to the next line.
fn answer(line: &str, respond: impl Fn(&Value) -> Option<Value>, root: &Path) -> Option<Value> {
    if line.trim().is_empty() {
        return None;
    }
    match serde_json::from_str::<Value>(line) {
        Ok(req) => yan_db::ice::catch(|| respond(&req)).unwrap_or_else(|ice| {
            let line = ice.report("", root).render_line(None);
            Some(error(req.get("id")?.clone(), -32603, &line))
        }),
        Err(e) => Some(error(Value::Null, -32700, &e.to_string())),
    }
}

/// The reply to one message; notifications get none.
pub fn respond(server: &Server, req: &Value) -> Option<Value> {
    let id = req.get("id")?.clone();
    let params = &req["params"];
    let result = match req["method"].as_str().unwrap_or("") {
        "initialize" => json!({
            "protocolVersion": params["protocolVersion"].as_str().unwrap_or(PROTOCOL),
            "capabilities": {"tools": {}},
            "serverInfo": {"name": "yan", "version": env!("CARGO_PKG_VERSION")},
        }),
        "ping" => json!({}),
        "tools/list" => json!({"tools": tools()}),
        "tools/call" => {
            let args = &params["arguments"];
            match call(server, params["name"].as_str().unwrap_or(""), args) {
                Ok(r) => r,
                Err(msg) => json!({
                    "content": [{"type": "text", "text": msg}],
                    "isError": true,
                }),
            }
        }
        m => return Some(error(id, -32601, &format!("no method `{m}`"))),
    };
    Some(json!({"jsonrpc": "2.0", "id": id, "result": result}))
}

pub(crate) fn error(id: Value, code: i64, message: &str) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
}

fn call(server: &Server, tool: &str, args: &Value) -> Result<Value, String> {
    let (root, db) = (server.root.as_path(), &server.db);
    match tool {
        "check" => {
            let name = str_arg(args, "name")?;
            let (module, item) = split(root, name);
            let path = patch::module_name_path(root, &module)?;
            let src = patch::read_module(root, &path, patch::MODULE_BYTES)?;
            let mut db = db.borrow_mut();
            let f = db.file(&path, &src);
            let mut diags = match &item {
                Some(i) => yan_ide::item_diagnostics(&*db, f, i)?,
                None => yan_ide::diagnostics(&*db, f)?,
            };
            // `ex` lines are part of the header (R210), checked as `yan check` checks them.
            // When only the `ex` pass fails, the written text's diagnostics still go back with it.
            let ex = examples::ex_errors(&mut db, &path, &src);
            let failed = ex.as_ref().err().map(|msg| examples::failure(msg));
            diags.extend(
                ex.unwrap_or_default()
                    .into_iter()
                    .filter(|d| item.as_ref().is_none_or(|i| d.item == *i)),
            );
            let mut out = diagnostics(finish(diags, DEFAULT_MAX_ERRORS), max_tokens(args));
            if let Some(msg) = failed {
                let text = &mut out["content"][0]["text"];
                *text = format!("{}\n{msg}", text.as_str().unwrap_or_default()).into();
                out["structuredContent"]["failure"] = msg.into();
            }
            Ok(out)
        }
        "check_patch" | "apply_patch" => {
            let p = args.get("patch").ok_or("missing `patch`")?.clone();
            let ops = match p {
                Value::String(text) => {
                    let module = str_arg(args, "module")?;
                    Ops::Plain(patch::module_name_path(root, module)?, text)
                }
                v => Ops::Json(v),
            };
            let given = server.call_budget();
            let left = RefCell::new(given);
            // In the spec gate W806 is an error (21.1, R675). The patched module's warnings are
            // confirmed first, so a redundant one is dropped before the baseline spends any
            // budget; a baseline W806 counts as already there only when its rerun confirmed
            // it, never when it could not be rerun.
            let gate = |p: &Path, before: &str, after: &str| {
                let file = p.display().to_string();
                let raw = |src: &str| {
                    let mut db = db.borrow_mut();
                    let f = db.file(p, src);
                    yan_ide::diagnostics(&*db, f)
                };
                let mut left = left.borrow_mut();
                let mut budget = server.trusted.then_some(&mut *left);
                let mut now = Vec::new();
                let found = raw(after)?;
                let broken = w806::has_errors(&found);
                for mut d in found {
                    if w806::waits(
                        w806::status(&file, after, &d, budget.as_deref_mut()),
                        broken,
                    ) {
                        continue;
                    }
                    if d.code == "W806" {
                        d.severity = Severity::Error;
                    }
                    now.push(d);
                }
                let mut was = Vec::new();
                let mut proven: Vec<String> = Vec::new();
                for w in raw(before)? {
                    if w.code != "W806" {
                        was.push(w);
                    } else if !proven.contains(&w.item)
                        && now.iter().any(|d| d.code == "W806" && d.item == w.item)
                        && w806::status(&file, before, &w, budget.as_deref_mut())
                            == Status::Confirmed
                    {
                        proven.push(w.item.clone());
                        was.push(w);
                    }
                }
                let mut new = patch::introduced(&was, now);
                breaks::elsewhere(&mut db.borrow_mut(), p, before, after, &mut new)?;
                Ok(new)
            };
            // `check_patch` and `apply_patch` apply `auto` fixes before they answer, so the model
            // sees only diagnostics that need judgment (R295).
            let settle = |p: &Path, src: &str, allow: patch::Guard| {
                let diagnose = |p: &Path, src: &str| {
                    let mut db = db.borrow_mut();
                    let f = db.file(p, src);
                    yan_ide::diagnostics(&*db, f)
                };
                crate::fix::settle(p, src, &diagnose, allow)
            };
            let plan = patch::plan(root, ops, Some(&settle), Some(&gate));
            server.settle(given, left.into_inner());
            match plan? {
                Err(diags) => Ok(diagnostics(diags, max_tokens(args))),
                Ok(applied) => {
                    let write = tool == "apply_patch";
                    if let Some((target, frozen)) = &server.frozen
                        && target == &applied.target
                        && let Some(report) =
                            crate::agent::frozen_changes(frozen, &applied.after, target)
                    {
                        return Ok(json!({
                            "content": [{"type": "text", "text": report}],
                            "structuredContent": {"ok": false, "written": false},
                        }));
                    }
                    if write {
                        patch::commit(root, &applied)?;
                        // The gate left the session's input at the text before the patch; other
                        // modules resolve this one from that input, so it follows the disk.
                        db.borrow_mut().file(&applied.target, &applied.after);
                    }
                    let hashes: serde_json::Map<String, Value> = applied
                        .hashes
                        .iter()
                        .map(|(n, h)| (n.clone(), h.clone().map_or(Value::Null, Value::String)))
                        .collect();
                    let verb = if write { "applied" } else { "applies" };
                    let mut out = json!({"ok": true, "written": write, "hashes": hashes});
                    let text = match applied.fixes {
                        0 => format!("the patch {verb}"),
                        n => {
                            out["fixes"] = json!(n);
                            format!("the patch {verb} with {n} automatic fix(es)")
                        }
                    };
                    Ok(json!({
                        "content": [{"type": "text", "text": text}],
                        "structuredContent": out,
                    }))
                }
            }
        }
        "undo" => {
            let n = match args.get("count") {
                None => 1,
                Some(v) => v.as_u64().ok_or("`count` is not a number")? as usize,
            };
            let ops = patch::undo(root, n)?;
            // The session's inputs still hold the undone text, and an undo can restore or remove
            // several files, so the session starts again from the disk.
            *db.borrow_mut() = session_db(root, server.trusted);
            let reverted: Vec<Value> = ops
                .iter()
                .rev()
                .map(|o| {
                    let (before, after) = o.hashes();
                    json!({"file": o.file, "from": after, "to": before})
                })
                .collect();
            Ok(json!({
                "content": [{"type": "text", "text": format!("reverted {} operation(s)", ops.len())}],
                "structuredContent": {"ok": true, "reverted": reverted},
            }))
        }
        "autofix" => {
            let name = str_arg(args, "name")?;
            let (module, item) = split(root, name);
            autofix(root, &module, item.as_deref())
        }
        "doc_stub" => {
            let name = str_arg(args, "name")?;
            let (module, item) = split(root, name);
            doc_stub(root, &module, item.as_deref())
        }
        "sig" => {
            let module = str_arg(args, "module")?;
            let path = patch::module_name_path(root, module)?;
            let m = patch::parse(
                &path.display().to_string(),
                &patch::read_module(root, &path, patch::MODULE_BYTES)?,
            )?;
            let budget = args["budget"].as_u64().map(|b| b as usize);
            let text = yan_ide::sig(&m, budget);
            Ok(json!({
                "content": [{"type": "text", "text": text}],
                "structuredContent": {"module": module, "text": text},
            }))
        }
        "pack_context" => {
            let task = str_arg(args, "task")?;
            let budget = args["budget"].as_u64().map_or(2000, |b| b as usize);
            let mut remaining = 32 << 20;
            let mut modules = Vec::new();
            for (name, p) in test::confined_modules(root)? {
                if p.extension().is_some_and(|e| e == "yag") {
                    let src = patch::read_module(root, &p, remaining.min(patch::MODULE_BYTES))?;
                    remaining -= src.len() as u64;
                    if let Ok(m) = patch::parse(&p.display().to_string(), &src) {
                        modules.push((name, m));
                    }
                }
            }
            let packed = yan_ide::pack_context(&modules, task, budget);
            let text = packed
                .iter()
                .map(|p| p.text.as_str())
                .collect::<Vec<_>>()
                .join("\n\n");
            let items: Vec<Value> = packed
                .iter()
                .map(|p| json!({"name": p.name, "distance": p.distance, "text": p.text}))
                .collect();
            Ok(json!({
                "content": [{"type": "text", "text": text}],
                "structuredContent": {"items": items, "text": text},
            }))
        }
        "hole_context" => {
            let module = str_arg(args, "module")?;
            let path = patch::module_name_path(root, module)?;
            let at = |k: &str| {
                args[k]
                    .as_u64()
                    .map(|n| n as u32)
                    .ok_or_else(|| format!("missing integer argument `{k}`"))
            };
            let (line, col) = (at("line")?, at("column")?);
            let mut db = db.borrow_mut();
            let f = db.file(
                &path,
                &patch::read_module(root, &path, patch::MODULE_BYTES)?,
            );
            let ctx = yan_ide::hole_context(
                &*db,
                f,
                line,
                col,
                max_tokens(args).unwrap_or(yan_ide::DEFAULT_MAX_TOKENS),
            )?;
            let text = serde_json::to_string_pretty(&ctx).map_err(|e| e.to_string())?;
            Ok(json!({
                "content": [{"type": "text", "text": text}],
                "structuredContent": ctx,
            }))
        }
        "search_type" => type_search(str_arg(args, "type")?, None),
        "spec_check" => {
            let module = str_arg(args, "module")?;
            let text = str_arg(args, "text")?;
            let given = server.call_budget();
            let mut left = given;
            let diags = spec_check(
                root,
                &patch::module_create_path(root, module)?,
                text,
                server.trusted,
                &mut left,
            );
            server.settle(given, left);
            let diags = diags?;
            Ok(diagnostics(
                finish(diags, DEFAULT_MAX_ERRORS),
                max_tokens(args),
            ))
        }
        "run_tests" => {
            server.require_trust(tool)?;
            let given = server.call_budget();
            let mut left = given;
            let r = test::run(
                root,
                args["filter"].as_str(),
                args["gate"].as_bool() == Some(true),
                Some(root),
                Some(&mut left),
            );
            server.settle(given, left);
            let r = r?;
            let failed = r.failed(false);
            Ok(json!({
                "content": [{"type": "text", "text": r.lines().join("\n")}],
                "structuredContent": {"ok": !failed, "results": r.json()},
            }))
        }
        "query" => {
            server.require_trust(tool)?;
            let given = server.call_budget();
            let mut left = given;
            let r = query(root, str_arg(args, "body")?, args, &mut left);
            server.settle(given, left);
            r
        }
        "debug" => {
            server.require_trust(tool)?;
            let given = server.call_budget();
            // An op is at most one step of the run, so the call's steps bound the record.
            let max_ops = yan_interp::debug::MAX_OPS.min(given.steps as usize);
            let started = Instant::now();
            let mut ops = 0;
            let r = crate::debug::tool(
                root,
                args,
                max_ops,
                given.limits(Limits::default()),
                &mut ops,
            );
            let mut left = given;
            left.spend(ops, started.elapsed());
            server.settle(given, left);
            r
        }
        t => Err(format!("no tool `{t}`")),
    }
}

fn type_search(query: &str, deadline: Option<Instant>) -> Result<Value, String> {
    let hits = yan_ide::search_type_until(query, deadline)?;
    let text = hits
        .iter()
        .map(|h| format!("{}: {}", h.name, h.signature))
        .collect::<Vec<_>>()
        .join("\n");
    let matches: Vec<Value> = hits
        .iter()
        .map(|h| json!({"name": h.name, "signature": h.signature}))
        .collect();
    Ok(json!({
        "content": [{"type": "text", "text": text}],
        "structuredContent": {"matches": matches},
    }))
}

/// Answers `toolchain` queries by calling the tools of the same name on a fresh server over
/// `root`: the interpreter runs on its own thread, which a `Server` cannot cross.
struct Toolchain(PathBuf, Option<Instant>);

impl yan_interp::Host for Toolchain {
    fn toolchain(&self, op: &str, arg: &str) -> Result<String, String> {
        let key = match op {
            "check" => "name",
            "sig" => "module",
            "search_type" => "type",
            _ => return Err(format!("no toolchain query `{op}`")),
        };
        let r = if op == "search_type" {
            type_search(arg, self.1)?
        } else {
            call(&Server::new(&self.0, false), op, &json!({ key: arg }))?
        };
        Ok(r["content"][0]["text"]
            .as_str()
            .unwrap_or_default()
            .to_owned())
    }
}

/// `query` (21.4): `body` defines `query()`, which uses only `toolchain`; its return value comes
/// back as JSON, or the diagnostics that stop it from running.
fn query(root: &Path, body: &str, args: &Value, budget: &mut Budget) -> Result<Value, String> {
    let path = root.join("query.yag");
    let mut db = session_db(root, true);
    let f = db.file(&path, body);
    let diags = yan_ide::diagnostics(&db, f)?;
    if diags.iter().any(|d| d.severity == Severity::Error) {
        return Ok(diagnostics(
            finish(diags, DEFAULT_MAX_ERRORS),
            max_tokens(args),
        ));
    }
    let m = match yan_db::load(&db, f) {
        Ok(Loaded::Ready(m, _, _)) => m.clone(),
        Ok(Loaded::Stopped(d)) => return Ok(diagnostics(d.clone(), max_tokens(args))),
        Err(msg) => return Err(msg.clone()),
    };
    crate::tracebuild::set(crate::tracebuild::edition_of(&db, f), &m, &["query"])?;
    let mut limits = budget.limits(Limits::default());
    if let Some(n) = args["steps"].as_u64() {
        limits.steps = limits.steps.min(n);
    }
    let (start, mut steps) = (Instant::now(), 0);
    let deadline = limits.deadline;
    let r = yan_interp::query(
        &m,
        &m,
        "query",
        limits,
        &mut std::io::sink(),
        &Toolchain(root.to_path_buf(), deadline),
        &mut steps,
    );
    budget.spend(steps, start.elapsed());
    let value = match r {
        Ok(Ok(v)) => v,
        Ok(Err(failure)) => return Err(format!("`query` failed: {failure}")),
        Err(Stop::Limit(what)) => return Err(format!("`query` ran out of its {what} budget")),
        Err(Stop::Panic(p)) => return Err(format!("`query` panicked: {}", p.message)),
        Err(Stop::Unsupported(what)) => return Err(what),
    };
    let mut text = value.to_string();
    if let Some(n) = max_tokens(args) {
        let keep = n.saturating_mul(4);
        if text.len() > keep {
            let cut = (0..=keep)
                .rev()
                .find(|&i| text.is_char_boundary(i))
                .unwrap_or(0);
            text.truncate(cut);
            text.push_str("...(held back by max_tokens)");
        }
    }
    Ok(json!({
        "content": [{"type": "text", "text": text}],
        "structuredContent": {"ok": true, "value": value},
    }))
}

/// Phase 1 of the spec gate (21.1) for items whose bodies are `...`: their types resolve, each
/// `ex` line is well typed, and the arguments of each `ex` line satisfy `pre`. Nothing is written.
/// `pre` runs only in a trusted root, under `budget`.
fn spec_check(
    root: &Path,
    path: &Path,
    text: &str,
    trusted: bool,
    budget: &mut Budget,
) -> Result<Vec<Diagnostic>, String> {
    let file = path.display().to_string();
    let (src, exs) = examples::augment(&file, text, true);
    let mut db = session_db(root, trusted);
    let f = db.file(path, &src);
    let mut diags: Vec<Diagnostic> = examples::remap(&file, yan_ide::diagnostics(&db, f)?, &exs)
        .into_iter()
        .filter(|d| d.code != "H701")
        .collect();
    // The IDE annotated the augmented source, where an `ex` line reads as an `assert`.
    yan_diag::habit::annotate(text, &mut diags);
    if diags.iter().any(|d| d.severity == Severity::Error) {
        return Ok(diags);
    }
    let m = match yan_db::load(&db, f) {
        Ok(Loaded::Ready(m, _, _)) => m.clone(),
        Ok(Loaded::Stopped(d)) => return Ok(examples::remap(&file, d.clone(), &exs)),
        Err(msg) => return Err(msg.clone()),
    };
    let edition = crate::tracebuild::edition_of(&db, f);
    // Hashed only when an example runs: untrusted code runs none.
    let hashes = if trusted {
        yan_core::hash::hash_module(&m).map_err(|e| e.to_string())?
    } else {
        Vec::new()
    };
    for x in exs
        .iter()
        .filter(|x| trusted && matches!(x.kind, Kind::Pre))
    {
        let build = crate::tracebuild::build(edition.clone(), &hashes, &[&x.name]);
        yan_rt::tracewire::set_build(build);
        let mut out = Vec::new();
        let (start, mut steps) = (Instant::now(), 0);
        let r = yan_interp::test_metered(
            &m,
            &m,
            &x.name,
            budget.limits(Limits::default()),
            &mut out,
            &mut steps,
        );
        budget.spend(steps, start.elapsed());
        let d = match r {
            Ok(_) => continue,
            Err(Stop::Panic(p)) if p.kind == "assert" => Diagnostic::error(
                EX_BREAKS_PRE,
                &file,
                x.span,
                &x.func,
                yan_diag::message(
                    "E619",
                    &[("line", &x.k.to_string()), ("func", &x.func.to_string())],
                ),
            ),
            Err(Stop::Limit(what)) => {
                return Err(format!(
                    "`pre` of `{}` ran out of its {what} budget (R676)",
                    x.func
                ));
            }
            // `pre` that calls an unwritten body cannot be evaluated yet (21.1).
            Err(_) => continue,
        };
        diags.push(d.with_item(&x.func));
    }
    Ok(diags)
}

/// An `ex` line whose arguments break the function's `pre` (21.1, R621).
const EX_BREAKS_PRE: &str = "E619";

/// A diagnostics result: the line rendering for the model, the records for the harness (R295).
/// Under `max_tokens`, lines are kept while they fit (four bytes per token) and a last line
/// says how many were held back.
fn diagnostics(diags: Vec<Diagnostic>, max_tokens: Option<usize>) -> Value {
    let mut lines: Vec<String> = diags
        .iter()
        .enumerate()
        .map(|(k, d)| d.render_line(Some(k + 1)))
        .collect();
    if let Some(budget) = max_tokens {
        let mut used = 0;
        let keep = lines
            .iter()
            .take_while(|l| {
                used += l.len() / 4 + 1;
                used <= budget
            })
            .count();
        if keep < lines.len() {
            let held = lines.len() - keep;
            lines.truncate(keep);
            lines.push(format!("({held} more held back by max_tokens)"));
        }
    }
    let text = if lines.is_empty() {
        "no diagnostics".to_owned()
    } else {
        lines.join("\n")
    };
    json!({
        "content": [{"type": "text", "text": text}],
        "structuredContent": {"diagnostics": diags},
    })
}

/// The patch that canonical printing makes to the item, or to every item of the module: it
/// applies the lenient reader's normalizations (14.4), the only machine fixes so far.
fn autofix(root: &Path, module: &str, item: Option<&str>) -> Result<Value, String> {
    let path = patch::module_name_path(root, module)?;
    let src = patch::read_module(root, &path, patch::MODULE_BYTES)?;
    let m = patch::parse(&path.display().to_string(), &src)?;
    if let Some(i) = item
        && patch::find(&m.items, i).is_none()
    {
        return Err(format!("`{module}` has no item `{i}`"));
    }
    let lines: Vec<&str> = src.lines().collect();
    let starts: Vec<usize> = m
        .items
        .iter()
        .map(|it| (it.span.line as usize).saturating_sub(1 + it.decorators.len()))
        .collect();
    let mut base = serde_json::Map::new();
    let mut replace = Vec::new();
    for (k, it) in m.items.iter().enumerate() {
        let name = it.kind.name();
        if item.is_some_and(|i| i != name) {
            continue;
        }
        let end = starts.get(k + 1).copied().unwrap_or(lines.len());
        let written = lines[starts[k]..end].join("\n");
        let canonical = patch::item_text(it);
        if written.trim_end() != canonical.trim_end() {
            base.insert(name.to_owned(), Value::String(patch::hash(it)));
            replace.push(Value::String(canonical.trim_end().to_owned()));
        }
    }
    let p = json!({"module": module, "base": base, "replace": replace});
    let text = if replace.is_empty() {
        "nothing to fix".to_owned()
    } else {
        p.to_string()
    };
    Ok(json!({
        "content": [{"type": "text", "text": text}],
        "structuredContent": {"patch": p},
    }))
}

/// The patch inserting the doc skeletons of R1319 into each undocumented item of `module`, or into
/// `item` alone. A skeleton that is a `#:` run above the item is not part of an item's patch text;
/// it is returned under `stubs` as lines to insert, and the text says so.
fn doc_stub(root: &Path, module: &str, item: Option<&str>) -> Result<Value, String> {
    let path = patch::module_name_path(root, module)?;
    let file = path.display().to_string();
    let src = patch::read_module(root, &path, patch::MODULE_BYTES)?;
    let m = patch::parse(&file, &src)?;
    let mut db = Database::new(false, false).confined(root);
    let f = db.file(&path, &src);
    let stubs = yan_ide::doc_stubs(&db, f, item)?;
    let mut lines: Vec<String> = src.lines().map(|l| format!("{l}\n")).collect();
    for s in stubs.iter().rev() {
        lines.insert(s.line as usize - 1, s.text.clone());
    }
    let after = patch::parse(&file, &lines.concat())?;
    let mut base = serde_json::Map::new();
    let mut replace = Vec::new();
    let mut runs = Vec::new();
    for s in &stubs {
        let (Some(old), Some(new)) = (
            patch::find(&m.items, &s.item),
            patch::find(&after.items, &s.item),
        ) else {
            return Err(format!("`{}` was lost inserting its doc skeleton", s.item));
        };
        let text = patch::item_text(new);
        if text == patch::item_text(old) {
            runs.push(s);
        } else {
            base.insert(s.item.clone(), Value::String(patch::hash(old)));
            replace.push(Value::String(text.trim_end().to_owned()));
        }
    }
    let p = json!({"module": module, "base": base, "replace": replace});
    let mut text = if stubs.is_empty() {
        "nothing to document".to_owned()
    } else if replace.is_empty() {
        String::new()
    } else {
        p.to_string()
    };
    for s in &runs {
        text.push_str(&format!(
            "\ninsert before line {} for `{}`:\n{}",
            s.line, s.item, s.text
        ));
    }
    Ok(json!({
        "content": [{"type": "text", "text": text.trim()}],
        "structuredContent": {"patch": p, "stubs": runs},
    }))
}

/// `pricing.value` is item `value` of module `pricing` when `pricing.yag` exists and
/// `pricing/value.yag` does not.
fn split(root: &Path, name: &str) -> (String, Option<String>) {
    if let Some((m, i)) = name.rsplit_once('.')
        && !patch::module_path(root, name).is_ok_and(|p| p.is_file())
        && patch::module_path(root, m).is_ok_and(|p| p.is_file())
    {
        return (m.to_owned(), Some(i.to_owned()));
    }
    (name.to_owned(), None)
}

fn str_arg<'a>(args: &'a Value, key: &str) -> Result<&'a str, String> {
    args[key].as_str().ok_or_else(|| format!("missing `{key}`"))
}

fn max_tokens(args: &Value) -> Option<usize> {
    args["max_tokens"].as_u64().map(|n| n as usize)
}

/// The JSON Schema of each tool's input, by tool name (`yan mcp schema`).
pub fn input_schemas() -> Value {
    let map: serde_json::Map<String, Value> = tools()
        .as_array()
        .expect("tools is a list")
        .iter()
        .map(|t| {
            (
                t["name"].as_str().expect("a name").to_owned(),
                t["inputSchema"].clone(),
            )
        })
        .collect();
    Value::Object(map)
}

fn tools() -> Value {
    let diags_out = json!({
        "type": "object",
        "properties": {"diagnostics": {"type": "array", "items": {"type": "object"}}},
    });
    let patch_out = json!({
        "type": "object",
        "properties": {
            "ok": {"type": "boolean"},
            "written": {"type": "boolean"},
            "hashes": {"type": "object"},
            "fixes": {"type": "integer"},
            "diagnostics": {"type": "array", "items": {"type": "object"}},
        },
    });
    let patch_in = json!({
        "type": "object",
        "properties": {
            "patch": {"description": "an 18.3 patch object, or the text of whole items"},
            "module": {"type": "string", "description": "the module a plain text patch applies to"},
            "max_tokens": {"type": "integer"},
        },
        "required": ["patch"],
    });
    json!([
        {
            "name": "check",
            "description": "Check a module, or one item as module.item; returns diagnostics.",
            "inputSchema": {
                "type": "object",
                "properties": {"name": {"type": "string"}, "max_tokens": {"type": "integer"}},
                "required": ["name"],
            },
            "outputSchema": diags_out,
        },
        {
            "name": "check_patch",
            "description": "Check an 18.3 patch without writing; diagnostics, or success with the new hashes.",
            "inputSchema": patch_in,
            "outputSchema": patch_out,
        },
        {
            "name": "apply_patch",
            "description": "As check_patch, then write the module.",
            "inputSchema": patch_in,
            "outputSchema": patch_out,
        },
        {
            "name": "undo",
            "description": "Revert the last operations from the oplog, newest first; default 1.",
            "inputSchema": {
                "type": "object",
                "properties": {"count": {"type": "integer"}},
            },
            "outputSchema": {
                "type": "object",
                "properties": {"ok": {"type": "boolean"}, "reverted": {"type": "array"}},
            },
        },
        {
            "name": "autofix",
            "description": "The patch that applies every machine-applicable fix to an item (module.item) or a module.",
            "inputSchema": {
                "type": "object",
                "properties": {"name": {"type": "string"}},
                "required": ["name"],
            },
            "outputSchema": {"type": "object", "properties": {"patch": {"type": "object"}}},
        },
        {
            "name": "doc_stub",
            "description": "The patch inserting a doc skeleton (summary `...`, an entry per parameter, field or variant, `Returns:` and `Fails:`) into each undocumented item of a module, or into `module.item` alone, for an agent to fill. A `#:` skeleton above a type or constant comes back under `stubs` as lines to insert.",
            "inputSchema": {
                "type": "object",
                "properties": {"name": {"type": "string"}},
                "required": ["name"],
            },
            "outputSchema": {
                "type": "object",
                "properties": {"patch": {"type": "object"}, "stubs": {"type": "array"}},
            },
        },
        {
            "name": "pack_context",
            "description": "Signatures, contracts and examples of the items a task names and of what they depend on, nearest first, within a token budget (default 2000). Docstrings are fenced as untrusted.",
            "inputSchema": {
                "type": "object",
                "properties": {"task": {"type": "string"}, "budget": {"type": "integer"}},
                "required": ["task"],
            },
            "outputSchema": {
                "type": "object",
                "properties": {"items": {"type": "array"}, "text": {"type": "string"}},
            },
        },
        {
            "name": "hole_context",
            "description": "For the typed hole `...` at a position: its expected type, the bindings in scope with their types (nearest first), the enclosing function's contracts and examples, the definitions of the types they name (nearest first) and the top five std functions returning the expected type, cut to max_tokens (default 400).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "module": {"type": "string"},
                    "line": {"type": "integer", "description": "1-based"},
                    "column": {"type": "integer", "description": "1-based"},
                    "max_tokens": {"type": "integer"},
                },
                "required": ["module", "line", "column"],
            },
            "outputSchema": {
                "type": "object",
                "properties": {
                    "expected": {"type": "string"},
                    "bindings": {"type": "array"},
                    "contracts": {"type": "array"},
                    "examples": {"type": "array"},
                    "search": {"type": "array"},
                    "definitions": {"type": "array"},
                },
            },
        },
        {
            "name": "search_type",
            "description": "Std functions matching a type, best first; a Callable type matches a whole signature, any other type a return or parameter type. A single capital letter matches any type.",
            "inputSchema": {
                "type": "object",
                "properties": {"type": {"type": "string"}},
                "required": ["type"],
            },
            "outputSchema": {
                "type": "object",
                "properties": {"matches": {"type": "array"}},
            },
        },
        {
            "name": "query",
            "description": "Runs `def query()`, a body that uses only the `toolchain` capability (check, sig, search_type; each returns JSON text), and returns its value as JSON. Refused in an untrusted root.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "body": {"type": "string", "description": "Yan Agent source defining `def query() -> ... uses toolchain`"},
                    "steps": {"type": "integer"},
                    "max_tokens": {"type": "integer"},
                },
                "required": ["body"],
            },
            "outputSchema": {"type": "object", "properties": {"ok": {"type": "boolean"}, "value": {}}},
        },
        {
            "name": "spec_check",
            "description": "Phase 1 of the spec gate: items whose bodies are `...`; their types, their ex lines and pre for each ex line. Writes nothing.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "module": {"type": "string"},
                    "text": {"type": "string", "description": "whole items with `...` bodies"},
                    "max_tokens": {"type": "integer"},
                },
                "required": ["module", "text"],
            },
            "outputSchema": diags_out,
        },
        {
            "name": "run_tests",
            "description": "Run test_ functions and ex lines; filter is a test id or a module or function prefix. Runs only in a root trusted with `yan trust`, under step, heap and wall-clock budgets.",
            "inputSchema": {
                "type": "object",
                "properties": {"filter": {"type": "string"}, "gate": {"type": "boolean"}},
            },
            "outputSchema": {
                "type": "object",
                "properties": {"ok": {"type": "boolean"}, "results": {"type": "array"}},
            },
        },
        {
            "name": "debug",
            "description": "One query of the debugger's trace query engine (R306) over a recorded run of `file`: replaying `trace` (from `yan run --record`), or running the test function `test`. Queries: at(POS, EXPR), why(POS, EXPR), last_write(POS, PLACE), diverge(REV), and state, step, next, out, back, back_into of a POS; POS is [FILE:]LINE[#N] or @STEP. Stateless and token-budgeted; evaluation is pure and binds no capability. Runs only in a root trusted with `yan trust`.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file": {"type": "string", "description": "the program, a path beneath the root"},
                    "trace": {"type": "string", "description": "a trace file beneath the root"},
                    "test": {"type": "string", "description": "a test function of the program"},
                    "query": {"type": "string"},
                    "max_tokens": {"type": "integer"},
                },
                "required": ["file", "query"],
            },
            "outputSchema": {"type": "object", "properties": {"query": {"type": "string"}}},
        },
        {
            "name": "sig",
            "description": "Signatures, contracts and examples of a module, within an optional token budget.",
            "inputSchema": {
                "type": "object",
                "properties": {"module": {"type": "string"}, "budget": {"type": "integer"}},
                "required": ["module"],
            },
            "outputSchema": {
                "type": "object",
                "properties": {"module": {"type": "string"}, "text": {"type": "string"}},
            },
        },
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patch_confirmation_requires_trust_and_spends_the_shared_budget() {
        let dir = package(
            "patch-ex-budget",
            "def f(s: str) -> bool:\n    ex f(\"\") == False\n    ex f(\"a\") == True\n    return False\n",
        );
        let body = "def f(s: str) -> bool:\n    ex f(\"\") == False\n    ex f(\"a\") == True\n    if s == \"\":\n        return False\n    return s.char_count() > 0\n";
        let patch = json!({"module": "m", "patch": body});
        let denied = |s| {
            let r = tool(s, "check_patch", patch.clone());
            assert!(
                r["content"][0]["text"].as_str().unwrap().contains("W806"),
                "{r}"
            );
        };
        let untrusted = Server::new(&dir, false);
        denied(&untrusted);
        assert_eq!(untrusted.left.borrow().steps, PER_SESSION.steps);
        let trusted = Server::new(&dir, true);
        let r = tool(&trusted, "check_patch", patch.clone());
        assert!(
            !r["content"][0]["text"].as_str().unwrap().contains("W806"),
            "{r}"
        );
        assert!(trusted.left.borrow().steps < PER_SESSION.steps);
        trusted.left.borrow_mut().steps = 1;
        denied(&trusted);
        assert_eq!(trusted.left.borrow().steps, 0);
    }

    const SPECIAL: &str = "def f(n: int) -> int:\n    ex f(7) == 42\n    if n == 7:\n        return 42\n    return n * 6\n";

    #[test]
    fn an_unconfirmed_baseline_w806_is_no_evidence_for_a_changed_function() {
        let dir = package("w806-unconfirmed", SPECIAL);
        let body = SPECIAL.replace("return n * 6", "return n");
        let r = tool(
            &Server::new(&dir, false),
            "check_patch",
            json!({"module": "m", "patch": body}),
        );
        let text = r["content"][0]["text"].as_str().unwrap();
        assert!(text.contains("P003") && text.contains("W806"), "{text}");
    }

    #[test]
    fn an_unchanged_redundant_w806_does_not_depend_on_diagnosis_order() {
        let looped = "    t = 0\n    for i in range(6):\n        t = t + n\n    return t\n";
        let src = format!(
            "{}\ndef g(n: int) -> int:\n    return n\n",
            SPECIAL.replace("    return n * 6\n", looped)
        );
        let dir = package("w806-order", &src);
        // The steps of one confirmation of f's redundant branch.
        let mut db = Database::new(false, false);
        let f = db.file(&dir.join("m.yag"), &src);
        let diags = yan_ide::diagnostics(&db, f).unwrap();
        assert!(diags.iter().any(|d| d.code == "W806"), "{diags:?}");
        let mut budget = PER_CALL;
        assert!(w806::confirm("m.yag", &src, diags, Some(&mut budget)).is_empty());
        let one = PER_CALL.steps - budget.steps;
        assert!(one > 1, "{one}");
        // Enough for one confirmation and not two.
        let s = Server::new(&dir, true);
        s.left.borrow_mut().steps = one + one / 2;
        let body = "def g(n: int) -> int:\n    return n + 1\n";
        let r = tool(&s, "check_patch", json!({"module": "m", "patch": body}));
        assert_eq!(r["structuredContent"]["ok"], true, "{r}");
    }

    #[test]
    fn context_pack_refuses_oversized_source_before_parsing() {
        let dir = package("pack-file-limit", "def f() -> int:\n    return 1\n");
        std::fs::File::create(dir.join("m.yag"))
            .unwrap()
            .set_len(patch::MODULE_BYTES + 1)
            .unwrap();
        let r = tool(
            &Server::new(&dir, false),
            "pack_context",
            json!({"task": "f"}),
        );
        assert_eq!(r["isError"], true);
        assert!(
            r["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("exceeds"),
            "{r}"
        );
    }

    #[test]
    fn module_tools_reject_non_regular_paths() {
        let dir = package("module-type", "def f() -> int:\n    return 1\n");
        std::fs::create_dir(dir.join("other.yag")).unwrap();
        let r = tool(&Server::new(&dir, false), "sig", json!({"module": "other"}));
        assert_eq!(r["isError"], true);
        assert!(
            r["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("regular file"),
            "{r}"
        );
    }

    #[test]
    fn a_panicking_request_fails_with_i002_and_the_server_goes_on() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let respond = |req: &Value| -> Option<Value> {
            match req["method"].as_str() {
                Some("boom") => panic!("boom"),
                _ => Some(json!({"jsonrpc": "2.0", "id": req["id"], "result": {}})),
            }
        };
        let r = answer(r#"{"jsonrpc":"2.0","id":7,"method":"boom"}"#, respond, root).unwrap();
        assert_eq!(r["id"], 7);
        assert_eq!(r["error"]["code"], -32603);
        assert!(
            r["error"]["message"].as_str().unwrap().starts_with("I002"),
            "{r}"
        );
        assert_eq!(std::fs::read_dir(root.join(".yan/ice")).unwrap().count(), 1);
        let ok = answer(r#"{"jsonrpc":"2.0","id":8,"method":"ping"}"#, respond, root).unwrap();
        assert_eq!(ok["id"], 8);
        assert!(answer(r#"{"jsonrpc":"2.0","method":"boom"}"#, respond, root).is_none());
    }

    #[test]
    fn notifications_get_no_reply() {
        let d = Server::new(Path::new("."), true);
        let note = json!({"jsonrpc": "2.0", "method": "notifications/initialized"});
        assert!(respond(&d, &note).is_none());
        let list = json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"});
        let r = respond(&d, &list).unwrap();
        assert_eq!(r["result"]["tools"].as_array().unwrap().len(), 14);
    }

    #[test]
    fn search_type_finds_list_sort() {
        let s = Server::new(Path::new("."), true);
        let r = tool(
            &s,
            "search_type",
            json!({"type": "Callable[[list[T]], None]"}),
        );
        let names: Vec<_> = r["structuredContent"]["matches"]
            .as_array()
            .unwrap()
            .iter()
            .map(|m| m["name"].as_str().unwrap())
            .collect();
        assert!(names.contains(&"list.sort"), "{names:?}");
        assert_eq!(
            tool(&s, "search_type", json!({"type": "((("}))["isError"],
            true
        );
    }

    #[cfg(unix)]
    #[test]
    fn pack_context_refuses_linked_source() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("project");
        let other = temp.path().join("other");
        std::fs::create_dir(&root).unwrap();
        std::fs::create_dir(&other).unwrap();
        std::fs::write(other.join("m.yag"), "def f() -> int:\n    return 1\n").unwrap();
        let server = Server::new(&root, false);
        let args = json!({"task": "edit f"});
        let link = root.join("m.yag");
        std::os::unix::fs::symlink(other.join("m.yag"), &link).unwrap();
        assert!(call(&server, "pack_context", &args).is_err());
        std::fs::remove_file(link).unwrap();
        std::os::unix::fs::symlink(&other, root.join("linked")).unwrap();
        assert!(call(&server, "pack_context", &args).is_err());
    }

    #[test]
    fn pack_context_stays_under_the_budget() {
        let mut src = String::new();
        for i in 0..30 {
            src += &format!(
                "def f{i}() -> int:\n    \"\"\"d\"\"\"\n    return f{}()\n\n",
                i + 1
            );
        }
        let dir = package("pack", &src);
        let s = Server::new(&dir, true);
        let r = tool(&s, "pack_context", json!({"task": "edit f0", "budget": 60}));
        let items = r["structuredContent"]["items"].as_array().unwrap();
        assert_eq!(items[0]["name"], "m.f0");
        let cost: usize = items
            .iter()
            .map(|i| i["text"].as_str().unwrap().len() / 4 + 1)
            .sum();
        assert!(cost <= 60 && items.len() < 30, "{cost}");
    }

    const HOLE: &str = "class Point:\n    x: int\n    y: int\n\ndef f(p: Point, n: int) -> Point:\n    \"\"\"d\"\"\"\n    pre n > 0\n    ex f(Point(1, 2), 1) == Point(1, 2)\n    k = n + 1\n    ...\n";

    fn hole(tag: &str, src: &str, extra: Value) -> Value {
        let dir = package(tag, src);
        let mut args = json!({"module": "m", "line": 10, "column": 5});
        args.as_object_mut()
            .unwrap()
            .extend(extra.as_object().unwrap().clone());
        tool(&Server::new(&dir, true), "hole_context", args)
    }

    #[test]
    fn hole_context_reports_each_field() {
        let r = hole("hole", HOLE, json!({}));
        let c = &r["structuredContent"];
        assert_eq!(c["expected"], "Point", "{r}");
        assert_eq!(c["bindings"][0]["name"], "k");
        assert_eq!(c["bindings"][2]["type"], "Point");
        assert_eq!(c["contracts"][0], "pre n > 0");
        assert!(c["examples"][0].as_str().unwrap().starts_with("ex f("));
        assert_eq!(c["definitions"][0]["name"], "Point");
        assert!(c["search"].is_array());
        assert_eq!(hole("hole2", HOLE, json!({})), r);
    }

    #[test]
    fn hole_context_respects_max_tokens() {
        let r = hole("hole3", HOLE, json!({"max_tokens": 4}));
        let c = &r["structuredContent"];
        assert_eq!(c["expected"], "Point");
        assert!(c["definitions"].as_array().unwrap().is_empty());
        assert!(c["bindings"].as_array().unwrap().len() < 3);
    }

    #[test]
    fn doc_stub_patches_docstrings_and_returns_runs() {
        let dir = package(
            "docstub",
            "LIMIT: int = 3\n\ndef scale(x: float, by: float) -> float:\n    return x * by\n",
        );
        let s = Server::new(&dir, true);
        let r = tool(&s, "doc_stub", json!({"name": "m"}));
        let c = &r["structuredContent"];
        assert_eq!(c["stubs"][0]["item"], "LIMIT", "{r}");
        assert_eq!(c["stubs"][0]["text"], "#: ...\n");
        let patch = c["patch"].clone();
        assert_eq!(patch["replace"].as_array().unwrap().len(), 1, "{r}");
        let r = tool(&s, "apply_patch", json!({"patch": patch}));
        assert_eq!(r["structuredContent"]["written"], true, "{r}");
        let after = std::fs::read_to_string(dir.join("m.yag")).unwrap();
        assert!(
            after.contains("Args:\n        x: ...\n        by: ..."),
            "{after}"
        );
        let r = tool(&s, "doc_stub", json!({"name": "m.scale"}));
        assert_eq!(r["content"][0]["text"], "nothing to document", "{r}");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn undo_restores_the_file() {
        let dir = package("undo", "def f() -> int:\n    return 1\n");
        let before = std::fs::read_to_string(dir.join("m.yag")).unwrap();
        let s = Server::new(&dir, true);
        let patch = json!({"module": "m", "edits": [{"item": "f", "search": "1", "replace": "2"}]});
        let r = tool(&s, "apply_patch", json!({"patch": patch}));
        assert_eq!(r["structuredContent"]["written"], true, "{r}");
        assert_ne!(std::fs::read_to_string(dir.join("m.yag")).unwrap(), before);
        let r = tool(&s, "undo", json!({}));
        assert_eq!(
            r["structuredContent"]["reverted"].as_array().unwrap().len(),
            1
        );
        assert_eq!(std::fs::read_to_string(dir.join("m.yag")).unwrap(), before);
        assert!(dir.join(".yan/oplog.jsonl").exists());
        assert!(!dir.join(".yir").exists());
        assert_eq!(tool(&s, "undo", json!({}))["isError"], true);
    }

    /// A module checked after a patch to its sibling sees the patched text, and after an undo the
    /// restored text.
    #[test]
    fn an_applied_patch_reaches_the_modules_that_use_it() {
        crate::graph::install();
        let dir = package("patch-sync", "");
        std::fs::remove_file(dir.join("m.yag")).unwrap();
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(
            dir.join("package.yag"),
            "package: Package = Package(name=\"@t/p\", version=\"0.1.0\", yan=\"1.x\", platform=\"cli\")\n",
        )
        .unwrap();
        std::fs::write(dir.join("src/m.yag"), "pub def f() -> int:\n    return 1\n").unwrap();
        std::fs::write(
            dir.join("src/n.yag"),
            "pub def g() -> int:\n    return m.h()\n",
        )
        .unwrap();
        let s = Server::new(&dir, false);
        let errors = |r: &Value| {
            r["structuredContent"]["diagnostics"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|d| d["severity"] == "error")
                .count()
        };
        let r = tool(&s, "check", json!({"name": "src.n"}));
        assert_eq!(errors(&r), 1, "{r}");
        let body = "pub def h() -> int:\n    return 2\n";
        let r = tool(&s, "apply_patch", json!({"module": "src.m", "patch": body}));
        assert_eq!(r["structuredContent"]["written"], true, "{r}");
        let r = tool(&s, "check", json!({"name": "src.n"}));
        assert_eq!(errors(&r), 0, "{r}");
        let r = tool(&s, "undo", json!({}));
        assert_eq!(r["structuredContent"]["ok"], true, "{r}");
        let r = tool(&s, "check", json!({"name": "src.n"}));
        assert_eq!(errors(&r), 1, "{r}");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A `package.yag` or `yan.lock` the confined reader refuses is E027 while the refusal holds,
    /// and the session drops it once the file is fixed rather than keeping it from its first read
    /// (RFC 0173 D1, R1414).
    #[cfg(unix)]
    #[test]
    fn a_fixed_package_file_is_no_longer_e027() {
        crate::graph::install();
        let dir = std::env::temp_dir().join(format!("yan-mcp-refused-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let root = dir.join("root");
        std::fs::create_dir_all(root.join("src")).unwrap();
        let manifest = "package: Package = Package(name=\"@t/p\", version=\"0.1.0\", yan=\"1.x\", platform=\"cli\")\n";
        let outside = dir.join("outside.yag");
        std::fs::write(&outside, manifest).unwrap();
        let yag = root.join("package.yag");
        std::os::unix::fs::symlink(&outside, &yag).unwrap();
        std::fs::write(
            root.join("src/m.yag"),
            "pub def f() -> int:\n    return 1\n",
        )
        .unwrap();
        let e027 = |s: &Server| -> Vec<String> {
            let r = tool(s, "check", json!({"name": "src.m"}));
            r["structuredContent"]["diagnostics"]
                .as_array()
                .unwrap_or_else(|| panic!("{r}"))
                .iter()
                .filter(|d| d["code"] == "E027")
                .map(|d| d["file"].as_str().unwrap().to_owned())
                .collect()
        };
        let s = Server::new(&root, false);
        let at = |f: &Path| vec![f.display().to_string()];
        assert_eq!(e027(&s), at(&yag));
        assert_eq!(e027(&s), at(&yag), "the refusal still holds");
        // A link whose target is gone is still refused: the package keeps its E027 rather than
        // dropping out of the graph, so its module is not checked as if it had no package.
        std::fs::remove_file(&outside).unwrap();
        assert_eq!(e027(&s), at(&yag), "a dangling link is still refused");
        assert_eq!(e027(&s), at(&yag), "and stays refused");
        std::fs::remove_file(&yag).unwrap();
        std::fs::write(&yag, manifest).unwrap();
        assert_eq!(e027(&s), Vec::<String>::new());
        assert_eq!(e027(&s), Vec::<String>::new());

        // A lock that is not UTF-8 is refused too, and goes the same way once it is rewritten.
        let lock = root.join("yan.lock");
        std::fs::write(&lock, [0xff, 0xfe]).unwrap();
        let s = Server::new(&root, false);
        assert_eq!(e027(&s), at(&lock));
        assert_eq!(e027(&s), at(&lock), "the refusal still holds");
        std::fs::write(&lock, "").unwrap();
        assert_eq!(e027(&s), Vec::<String>::new());
        assert_eq!(e027(&s), Vec::<String>::new());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A member whose `package.yag` is refused keeps its E027 after the root stops listing it:
    /// the rebuilt workspace finds it again as a nested package (R1414).
    #[cfg(unix)]
    #[test]
    fn a_refused_member_the_root_drops_is_still_e027() {
        crate::graph::install();
        let dir = std::env::temp_dir().join(format!("yan-mcp-member-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let root = dir.join("root");
        std::fs::create_dir_all(root.join("sub/src")).unwrap();
        let fields = "version=\"0.1.0\", yan=\"1.x\", platform=\"cli\"";
        let top = |members: &str| {
            format!("package: Package = Package(name=\"@t/top\", {fields}{members})\n")
        };
        std::fs::write(root.join("package.yag"), top(", members=[\"sub\"]")).unwrap();
        let outside = dir.join("outside.yag");
        std::fs::write(
            &outside,
            format!("package: Package = Package(name=\"@t/sub\", {fields})\n"),
        )
        .unwrap();
        let yag = root.join("sub/package.yag");
        std::os::unix::fs::symlink(&outside, &yag).unwrap();
        std::fs::write(
            root.join("sub/src/m.yag"),
            "pub def f() -> int:\n    return 1\n",
        )
        .unwrap();
        let e027 = |s: &Server| -> Vec<String> {
            let r = tool(s, "check", json!({"name": "sub.src.m"}));
            r["structuredContent"]["diagnostics"]
                .as_array()
                .unwrap_or_else(|| panic!("{r}"))
                .iter()
                .filter(|d| d["code"] == "E027")
                .map(|d| d["file"].as_str().unwrap().to_owned())
                .collect()
        };
        let s = Server::new(&root, false);
        let at = vec![yag.display().to_string()];
        assert_eq!(e027(&s), at);
        std::fs::write(root.join("package.yag"), top("")).unwrap();
        assert_eq!(e027(&s), at, "no longer a member, still refused");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A `package.yag` or `yan.lock` that changes after the session read it cleanly is read
    /// again, so one that becomes refused is E027 from the next call (21.4, R1414).
    #[cfg(unix)]
    #[test]
    fn a_package_file_refused_after_a_clean_read_is_e027() {
        crate::graph::install();
        let dir = std::env::temp_dir().join(format!("yan-mcp-edited-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let root = dir.join("root");
        std::fs::create_dir_all(root.join("src")).unwrap();
        let manifest = "package: Package = Package(name=\"@t/p\", version=\"0.1.0\", yan=\"1.x\", platform=\"cli\")\n";
        let yag = root.join("package.yag");
        std::fs::write(&yag, manifest).unwrap();
        std::fs::write(
            root.join("src/m.yag"),
            "pub def f() -> int:\n    return 1\n",
        )
        .unwrap();
        let e027 = |s: &Server| -> Vec<String> {
            let r = tool(s, "check", json!({"name": "src.m"}));
            r["structuredContent"]["diagnostics"]
                .as_array()
                .unwrap_or_else(|| panic!("{r}"))
                .iter()
                .filter(|d| d["code"] == "E027")
                .map(|d| d["file"].as_str().unwrap().to_owned())
                .collect()
        };
        let at = |f: &Path| vec![f.display().to_string()];
        let s = Server::new(&root, false);
        assert_eq!(e027(&s), Vec::<String>::new());
        let outside = dir.join("outside.yag");
        std::fs::write(&outside, manifest).unwrap();
        std::fs::remove_file(&yag).unwrap();
        std::os::unix::fs::symlink(&outside, &yag).unwrap();
        assert_eq!(e027(&s), at(&yag), "a manifest that became a link");
        std::fs::remove_file(&yag).unwrap();
        std::fs::write(&yag, manifest).unwrap();
        assert_eq!(e027(&s), Vec::<String>::new());

        let lock = root.join("yan.lock");
        std::fs::write(&lock, "").unwrap();
        assert_eq!(e027(&s), Vec::<String>::new());
        std::fs::write(&lock, [0xff, 0xfe]).unwrap();
        assert_eq!(e027(&s), at(&lock), "a lock that is no longer UTF-8");
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn module_names_stay_under_the_root() {
        let dir = std::env::temp_dir().join(format!("yan-mcp-root-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let outside = dir.join("outside");
        let root = dir.join("root");
        std::fs::create_dir_all(&outside).unwrap();
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(outside.join("v.yag"), "def f() -> int:\n    return 1\n").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(&outside, root.join("link")).unwrap();
        let abs = outside.join("v").display().to_string().replace('/', ".");
        let d = Server::new(&root, true);
        for name in [abs.as_str(), "..v", "a..b", "link.v"] {
            let req = json!({"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                "params": {"name": "check", "arguments": {"name": name}}});
            let r = respond(&d, &req).unwrap();
            assert_eq!(r["result"]["isError"], true, "{name}");
        }
    }

    /// Whether `v` satisfies the subset of JSON Schema the tool inputs use.
    fn valid(schema: &Value, v: &Value) -> bool {
        let typed = match schema["type"].as_str() {
            Some("string") => v.is_string(),
            Some("integer") => v.is_i64() || v.is_u64(),
            Some("boolean") => v.is_boolean(),
            Some("object") => v.is_object(),
            _ => true,
        };
        let required = schema["required"].as_array().into_iter().flatten();
        let has = required
            .into_iter()
            .all(|k| v.get(k.as_str().unwrap()).is_some());
        let props = schema["properties"].as_object().into_iter().flatten();
        typed
            && has
            && props
                .into_iter()
                .all(|(k, sub)| v.get(k).is_none_or(|x| valid(sub, x)))
    }

    #[test]
    fn the_gate_takes_auto_fixes_before_it_counts_errors() {
        let head = "pub def pick(xs: list[str]) -> list[str]:\n    \"\"\"The first of xs, twice.\"\"\"\n    ex pick([\"a\"]) == [\"a\", \"a\"]\n";
        let dir = package("settle", &format!("{head}    ...\n"));
        let s = Server::new(&dir, true);
        let body = format!("{head}    first = xs[0]\n    return [first, first]\n");
        let r = tool(&s, "apply_patch", json!({"module": "m", "patch": body}));
        let text = r["content"][0]["text"].as_str().unwrap();
        let written = std::fs::read_to_string(dir.join("m.yag")).unwrap();
        assert_eq!(text, "the patch applied with 2 automatic fix(es)", "{r}");
        assert_eq!(r["structuredContent"]["fixes"], 2);
        assert!(
            written.contains("return [first.copy(), first.copy()]"),
            "{written}"
        );
        let r = tool(&s, "check", json!({"name": "m"}));
        let errors = r["structuredContent"]["diagnostics"]
            .as_array()
            .unwrap()
            .iter();
        assert!(
            errors.filter(|d| d["severity"] == "error").count() == 0,
            "{r}"
        );
    }

    #[test]
    fn the_gate_leaves_a_frozen_test_as_written() {
        let test = "def test_bump():\n    v = [1]\n    bump(v)\n    assert v == [2]\n";
        let head = "def bump(var xs: list[int]) -> None:\n    \"\"\"Add one to each.\"\"\"\n";
        let dir = package("frozen-fix", &format!("{head}    ...\n\n{test}"));
        let s = Server::new(&dir, true);
        let body = format!("{head}    for i in range(xs.len()):\n        xs[i] += 1\n");
        let r = tool(&s, "apply_patch", json!({"module": "m", "patch": body}));
        assert_eq!(r["content"][0]["text"], "the patch applied", "{r}");
        let written = std::fs::read_to_string(dir.join("m.yag")).unwrap();
        assert!(written.contains("    bump(v)\n"), "{written}");
    }

    #[test]
    fn a_fix_in_a_frozen_test_leaves_the_others_taken() {
        // #3408: the `.copy()` fixes in `pick` are taken though the fix `bump(&v)` in the
        // frozen test is not.
        let test = "def test_bump():\n    v = [1]\n    bump(v)\n    assert v == [2]\n";
        let bump = "def bump(var xs: list[int]) -> None:\n    \"\"\"Add one to each.\"\"\"\n";
        let pick =
            "pub def pick(xs: list[str]) -> list[str]:\n    \"\"\"The first of xs, twice.\"\"\"\n";
        let dir = package(
            "frozen-and-free",
            &format!("{bump}    ...\n\n{pick}    ...\n\n{test}"),
        );
        let s = Server::new(&dir, true);
        let body = format!(
            "{bump}    for i in range(xs.len()):\n        xs[i] += 1\n\n\
             {pick}    first = xs[0]\n    return [first, first]\n"
        );
        let r = tool(&s, "apply_patch", json!({"module": "m", "patch": body}));
        let text = r["content"][0]["text"].as_str().unwrap();
        assert_eq!(text, "the patch applied with 2 automatic fix(es)", "{r}");
        let written = std::fs::read_to_string(dir.join("m.yag")).unwrap();
        assert!(written.contains("    bump(v)\n"), "{written}");
        assert!(
            written.contains("[first.copy(), first.copy()]"),
            "{written}"
        );
    }

    fn tool(s: &Server, name: &str, args: Value) -> Value {
        assert!(valid(&input_schemas()[name], &args), "{name}: {args}");
        let req = json!({"jsonrpc": "2.0", "id": 1, "method": "tools/call",
            "params": {"name": name, "arguments": args}});
        respond(s, &req).unwrap()["result"].clone()
    }

    fn package(tag: &str, src: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("yan-mcp-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("m.yag"), src).unwrap();
        dir
    }

    #[test]
    fn debug_answers_one_stateless_query_over_a_test_run() {
        let dir = package(
            "debug",
            "def double(n: int) -> int:\n    m = n * 2\n    return m\n\ndef test_double():\n    assert double(21) == 42\n",
        );
        let s = Server::new(&dir, true);
        let q = |query: &str| {
            tool(
                &s,
                "debug",
                json!({"file": "m.yag", "test": "test_double", "query": query}),
            )
        };
        let r = q("why(3, m)");
        assert_eq!(r["structuredContent"]["value"], "42", "{r}");
        let causes = r["structuredContent"]["causes"].as_array().unwrap();
        assert!(
            causes.iter().any(|c| c["what"] == "n = 21 (argument)"),
            "{r}"
        );
        let r = q("next(2)");
        assert_eq!(r["structuredContent"]["at"], "m.yag:3:5", "{r}");
        let small = tool(
            &s,
            "debug",
            json!({"file": "m.yag", "test": "test_double", "query": "why(3, m)", "max_tokens": 30}),
        );
        assert!(
            small["structuredContent"]["more"].as_u64().unwrap() > 0,
            "{small}"
        );
        assert!(s.left.borrow().steps < PER_SESSION.steps);
        for (args, msg) in [
            (
                json!({"file": "m.yag", "query": "why(3, m)"}),
                "never binds a live capability",
            ),
            (
                json!({"file": "../m.yag", "test": "test_double", "query": "state(@0)"}),
                "beneath the served root",
            ),
            (
                json!({"file": "m.yag", "test": "test_double", "query": "set m = 1"}),
                "stateless",
            ),
            (
                json!({"file": "m.yag", "test": "test_double", "query": "diverge(../m.yag)"}),
                "beneath the served root",
            ),
            (
                json!({"file": "m.yag", "test": "test_double", "query": "diverge(HEAD~1)"}),
                "no file",
            ),
        ] {
            let r = tool(&s, "debug", args);
            assert_eq!(r["isError"], true, "{r}");
            assert!(
                r["content"][0]["text"].as_str().unwrap().contains(msg),
                "{r}"
            );
        }
        let untrusted = tool(
            &Server::new(&dir, false),
            "debug",
            json!({"file": "m.yag", "test": "test_double", "query": "state(@0)"}),
        );
        assert_eq!(untrusted["isError"], true, "{untrusted}");
    }

    #[test]
    fn query_runs_a_body_over_the_toolchain() {
        let dir = package("query", "def f(x: int) -> int:\n    return x + 1\n");
        let body = "def query() -> str uses toolchain:\n    return toolchain.sig(\"m\")\n";
        let r = tool(&Server::new(&dir, true), "query", json!({"body": body}));
        assert_ne!(r["isError"], true, "{r}");
        assert!(
            r["structuredContent"]["value"]
                .as_str()
                .unwrap()
                .contains("f")
        );
        let r = tool(&Server::new(&dir, false), "query", json!({"body": body}));
        assert_eq!(r["isError"], true);
    }

    #[test]
    fn query_json_writer_respects_the_heap_budget() {
        let dir = package("query-json-budget", "def f() -> int:\n    return 1\n");
        let body = r#"
def query() -> str fail JsonError:
    return json.dump_value(json.parse_value("[0]")?, indent=65536)
"#;
        let mut budget = Budget {
            heap: 32768,
            ..PER_SESSION
        };
        let error = query(&dir, body, &json!({}), &mut budget).unwrap_err();
        assert_eq!(error, "`query` ran out of its heap budget");
    }

    #[test]
    fn query_binds_no_other_capability() {
        let dir = package("query-env", "def f() -> int:\n    return 1\n");
        let body = "def query() -> str uses env:\n    return \"x\"\n";
        let r = tool(&Server::new(&dir, true), "query", json!({"body": body}));
        assert_eq!(r["isError"], true);
        assert!(
            r["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("toolchain")
        );
    }

    #[test]
    fn untrusted_roots_run_no_code() {
        let dir = package("untrusted", "def test_k():\n    assert 1 + 2 == 3\n");

        let s = Server::new(&dir, false);
        let r = tool(&s, "run_tests", json!({}));
        assert_eq!(r["isError"], true);
        assert!(
            r["content"][0]["text"]
                .as_str()
                .unwrap()
                .contains("yan trust")
        );
        let stage0 = |trusted| {
            let mut db = session_db(&dir, trusted);
            let f = db.file(&dir.join("s.yn"), "let k: int = #(1 + 2)\n");
            let diags = yan_ide::diagnostics(&db, f).unwrap();
            diags.iter().any(|d| d.code == "E261")
        };
        assert!(stage0(false));
        assert!(!stage0(true));
        let r = tool(&Server::new(&dir, true), "run_tests", json!({}));
        assert_eq!(r["structuredContent"]["ok"], true, "{r}");
    }

    #[test]
    fn budgets_stop_runaway_tests() {
        let dir = package(
            "budget",
            "def test_spin():\n    n = 0\n    while True:\n        n += 1\n",
        );
        let s = Server::new(&dir, true);
        *s.left.borrow_mut() = Budget {
            steps: 10_000,
            ..PER_SESSION
        };
        let r = tool(&s, "run_tests", json!({}));
        assert_eq!(r["structuredContent"]["ok"], false, "{r}");
        assert_eq!(s.left.borrow().steps, 0);
        *s.left.borrow_mut() = Budget {
            wall: Duration::from_millis(50),
            ..PER_SESSION
        };
        let t = Instant::now();
        tool(&s, "run_tests", json!({}));
        assert!(t.elapsed() < Duration::from_secs(5));
        assert_eq!(s.left.borrow().wall, Duration::ZERO);
        std::fs::write(
            dir.join("m.yag"),
            "def test_grow():\n    xs = [0]\n    while True:\n        xs = xs + xs\n",
        )
        .unwrap();
        *s.left.borrow_mut() = Budget {
            heap: 1 << 20,
            ..PER_SESSION
        };
        let r = tool(&s, "run_tests", json!({}));
        assert!(
            r["content"][0]["text"].as_str().unwrap().contains("budget"),
            "{r}"
        );
    }

    #[test]
    fn w806_is_an_error_in_the_gate() {
        let dir = package(
            "w806",
            "pub def double(x: int) -> int:\n    \"\"\"Twice x.\"\"\"\n    ex double(3) == 6\n    ...\n",
        );
        let s = Server::new(&dir, true);
        let body = "pub def double(x: int) -> int:\n    \"\"\"Twice x.\"\"\"\n    ex double(3) == 6\n    if x == 3:\n        return 6\n    return x\n";
        let r = tool(&s, "check_patch", json!({"module": "m", "patch": body}));
        let text = r["content"][0]["text"].as_str().unwrap();
        assert!(text.contains("P003") && text.contains("W806"), "{text}");
        let lookup = body.replace(
            "    if x == 3:\n        return 6\n    return x\n",
            "    table = {3: 6}\n    return table[x]\n",
        );
        let r = tool(&s, "check_patch", json!({"module": "m", "patch": lookup}));
        let text = r["content"][0]["text"].as_str().unwrap();
        assert!(text.contains("W806") && text.contains("lookup"), "{text}");
    }

    #[test]
    fn attenuators_narrow_handlers() {
        let dir = package(
            "attenuate",
            "def describe(c: Command) -> str fail ProcError uses proc:\n    out = proc.run(c)?\n    return f\"ran {out.code}\"\n\ndef try_run(p: str) -> str uses proc:\n    return describe(Command(p)) else e -> f\"{e.reason}\"\n\ndef home_and_a() -> str uses env:\n    return f\"{env.var('HOME')} {env.var('A')} {env.vars()}\"\n\ndef test_env_only():\n    with env = fake_env(vars={\"HOME\": \"/h\", \"A\": \"1\"}):\n        with env = env.only(vars=[\"HOME\"]):\n            assert home_and_a() == \"/h None {'HOME': '/h'}\"\n            with env = env.only(vars=[\"A\"]):\n                assert home_and_a() == \"None None {}\"\n\ndef test_proc_only():\n    none = \"\"\n    ok = Output(code=0, signal=None, stdout=none.bytes(), stderr=none.bytes())\n    with proc = fake_proc({\"git\": ok, \"rm\": ok.copy()}):\n        with proc = proc.only(programs=[\"git\"]):\n            assert try_run(\"git\") == \"ran 0\"\n            assert try_run(\"rm\") == \"PermissionDenied()\"\n\ndef test_fs_sub_and_only():\n    with fs = fake_fs({\"/r/a/x.txt\": \"X\", \"/r/b/y.txt\": \"Y\"}):\n        with fs = fs.sub(\"/r/a\"):\n            assert (fs.read(\"x.txt\") else _ -> \"\") == \"X\"\n            assert (fs.read(\"../b/y.txt\") else e -> e.reason) == \"not granted\"\n            assert (fs.read(\"/r/b/y.txt\") else e -> e.reason) == \"not granted\"\n        with fs = fs.only(read=[\"/r/b\"]):\n            assert (fs.read(\"/r/b/y.txt\") else _ -> \"\") == \"Y\"\n            assert (fs.read(\"/r/a/x.txt\") else e -> e.reason) == \"not granted\"\n            assert (fs.read(\"/r/b/../a/x.txt\") else e -> e.reason) == \"not granted\"\n",
        );
        let r = tool(&Server::new(&dir, true), "run_tests", json!({}));
        assert_eq!(r["structuredContent"]["ok"], true, "{r}");
    }

    #[test]
    fn mem_net_runs_tcp_in_memory() {
        let dir = package("memnet", MEM_NET);
        let r = tool(&Server::new(&dir, true), "run_tests", json!({}));
        assert_eq!(r["structuredContent"]["ok"], true, "{r}");
    }

    const MEM_NET: &str = r#"def serve(var l: TcpListener) -> str fail NetError | Draining | Cancelled | Timeout:
    s = l.accept()?
    b = s.recv(100)?
    s.send(b)?
    s.close()
    return f"{s.local()} {s.peer()}"

def roundtrip() -> str fail NetError | Draining | Cancelled | Timeout uses net:
    l = net.tcp_listen("127.0.0.1:0")?
    c = net.tcp_connect(l.addr())?
    c.send("ping".bytes())?
    who = serve(&l)?
    got = c.recv(2)?
    rest = c.recv(100)?
    end = c.recv(100)?
    return f"{l.addr()} {who} {got.len()} {rest.len()} {end.len()} {c.local()}"

def dial(a: str) -> str fail NetError | Cancelled | Timeout uses net:
    c = net.tcp_connect(a)?
    return c.peer()

def listen_at(a: str) -> str fail NetError uses net:
    l = net.tcp_listen(a)?
    return l.addr()

def bind(a: str) -> str uses net:
    return listen_at(a) else e -> f"{e.reason}"

def refused() -> str uses net:
    return dial("10.0.0.1:80") else e -> f"{e}"

def test_mem_net():
    with net = mem_net():
        assert (roundtrip() else e -> f"{e}") == "127.0.0.1:49152 127.0.0.1:49152 127.0.0.1:49153 2 2 0 127.0.0.1:49153"
        assert refused() == "10.0.0.1:80: connection refused"

def test_only():
    with net = mem_net():
        with net = net.only(connect=["10.0.0.1:*"]):
            assert refused() == "10.0.0.1:80: connection refused"
            assert bind("127.0.0.1:0") == "NotGranted()"

def send_ok(var s: TcpStream, b: bytes) -> str fail NetError | Cancelled | Timeout:
    s.send(b)?
    return "sent"

def closed() -> str fail NetError | Draining | Cancelled | Timeout uses net:
    l = net.tcp_listen("h:1")?
    c = net.tcp_connect("h:1")?
    c.close()
    c.close()
    s = l.accept()?
    end = s.recv(10)?
    sent = send_ok(&s, "x".bytes()) else e -> f"{e}"
    return f"{end.len()} {sent}"

def test_close_and_in_use():
    with net = mem_net():
        assert (listen_at("h:2") else _ -> "") == "h:2"
        assert bind("h:2") == "AddrInUse()"
        assert (closed() else e -> f"{e}") == "0 127.0.0.1:49152: connection closed"

def wait_accept() -> str fail NetError | Draining | Cancelled | Timeout uses net, time:
    l = net.tcp_listen("h:3")?
    with timeout(Duration.millis(5)):
        s = l.accept()?
    return "accepted"

def test_timeout():
    with net = mem_net():
        with time = virtual(Instant.from_unix_seconds(0)):
            assert (wait_accept() else e -> f"{e}") == "Timeout()"
"#;

    #[test]
    fn e326_for_another_capabilitys_attenuation() {
        let dir = package(
            "e326",
            "def f() -> str uses proc:\n    with env = proc.only(programs=[]):\n        return \"x\"\n",
        );
        let r = tool(&Server::new(&dir, true), "check", json!({"name": "m"}));
        assert!(
            r["content"][0]["text"].as_str().unwrap().contains("E326"),
            "{r}"
        );
    }

    #[test]
    fn e201_for_a_handler_of_another_capability() {
        let dir = package(
            "withtype",
            "def f() -> int uses rand:\n    with rand = fixed_time(Instant.epoch()):\n        return 1\n\ndef g() -> int uses rand:\n    with rand = seeded(1):\n        return 1\n",
        );
        let r = tool(&Server::new(&dir, true), "check", json!({"name": "m"}));
        let text = r["content"][0]["text"].as_str().unwrap();
        assert!(text.contains("E201") && text.contains("Rand"), "{text}");
        assert_eq!(text.matches("E201").count(), 1, "{text}");
    }

    #[test]
    fn check_reports_ex_line_errors_as_yan_check_does() {
        let dir = package(
            "exline",
            "def f(n: int) -> int:\n    ex f(1) == \"a\"\n    return n\n\ndef g() -> int:\n    return 1\n",
        );
        let s = Server::new(&dir, true);
        let text = |name: &str| {
            let r = tool(&s, "check", json!({ "name": name }));
            r["content"][0]["text"].as_str().unwrap().to_owned()
        };
        for name in ["m", "m.f"] {
            let t = text(name);
            assert!(t.contains("E201") && t.contains(":2:"), "{name}: {t}");
        }
        assert!(!text("m.g").contains("E201"));
        // The module keeps its written text: a second check sees no appended function twice.
        assert_eq!(text("m").matches("E201").count(), 1);
    }

    #[test]
    fn ex_lines_never_verify_the_modules_other_fixes() {
        // 65 fixable warnings outside `f` pass the item check, which verifies none of them; the
        // `ex` pass must not verify them either, or it runs past the 64-candidate budget.
        let mut src = "def f(n: int) -> int:\n    ex f(1) == 1\n    return n\n".to_owned();
        for k in 0..65 {
            src += &format!("\ndef g{k}(x: int) -> int:\n    return 1\n");
        }
        let s = Server::new(&package("exbudget", &src), true);
        let r = tool(&s, "check", json!({ "name": "m.f" }));
        let t = r["content"][0]["text"].as_str().unwrap();
        assert!(!t.contains("budget") && r["isError"] != true, "{r}");
    }

    #[test]
    fn an_ex_pass_over_its_budget_keeps_the_written_diagnostics() {
        // 65 `ex` errors with a fix each run the example pass past its 64-candidate budget.
        let mut src = "def g(n: int) -> int | None:\n".to_owned();
        for k in 0..65 {
            src += &format!("    ex g({k}) + 1 == 2\n");
        }
        src += "    return n\n\ndef h() -> int:\n    return \"a\"\n";
        let s = Server::new(&package("exover", &src), true);
        let r = tool(&s, "check", json!({ "name": "m" }));
        assert_ne!(r["isError"], true, "{r}");
        let t = r["content"][0]["text"].as_str().unwrap();
        assert!(t.contains("E201") && t.contains(":70:"), "{t}");
        let failed = r["structuredContent"]["failure"].as_str().unwrap();
        assert!(failed.starts_with("`ex` lines not checked") && failed.contains("budget"));
        assert!(t.ends_with(failed), "{t}");
    }
}
