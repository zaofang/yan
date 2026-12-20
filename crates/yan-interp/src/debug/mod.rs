//! The debugger's trace query engine (18.4, R306): one engine serves `yan debug`, the MCP
//! `debug` tool and the DAP server.
//!
//! The design is the omniscient one of Pernosco over rr: record the inputs that make a run
//! deterministic (the capability trace of 7.6), replay the run on the interpreter while a sink
//! records every op and every value it writes ([`sink`]), and answer queries from that record,
//! so reverse steps and "where did this value come from" are lookups rather than re-execution.
//! A run with no trace records its own as it goes.
//!
//! Queries: `at(loc, expr)`, `why(loc, expr)`, `last_write(loc, place)`, the cursor motions
//! `state`, `step`, `next`, `out`, `back` and `back_into`, and `diverge` of two runs of one trace.

pub(crate) mod effects;
mod expr;
mod query;
pub(crate) mod sink;

use std::rc::Rc;

use yan_diag::Span;

use crate::Value;
use crate::compile::{Code, Reg};

pub use query::{
    Answer, FrameView, Hit, Loc, Motion, Pos, Query, Session, diverge, diverge_with_heap,
};

/// One op the run executed.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Step {
    frame: u32,
    code: u32,
    pc: u32,
    /// The first op of a statement in its frame: where a line breakpoint stops.
    hit: bool,
}

/// One call of a code.
#[derive(Debug)]
pub(crate) struct FrameRec {
    code: u32,
    parent: Option<u32>,
    depth: u32,
    /// The op that called it.
    call: Option<u32>,
    /// Its defs, in step order.
    defs: Vec<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum DefKind {
    /// An op's write.
    Op,
    /// A parameter bound by its call.
    Param,
    /// A closure's captured value.
    Capture,
}

/// A value written to a register: the dynamic definition `why` walks back from.
#[derive(Debug)]
pub(crate) struct Def {
    step: u32,
    frame: u32,
    reg: Reg,
    value: Value,
    kind: DefKind,
    deps: Vec<Dep>,
    /// The capability operation whose result this is.
    cap: Option<u32>,
}

#[derive(Clone, Debug)]
pub(crate) enum Dep {
    Def(u32),
    Const(Rc<Value>),
}

/// A capability operation, as the trace names it (7.6).
#[derive(Debug)]
pub(crate) struct CapRead {
    task: String,
    index: i128,
    capability: String,
    op: String,
}

/// How the recorded run ended.
#[derive(Clone, Debug, Default, PartialEq)]
pub enum End {
    #[default]
    Running,
    Returned,
    /// The failure value `main` returned, shown.
    Failed(String),
    /// `panic(kind): message`.
    Panicked(String),
    /// The op budget ran out after this many ops.
    Stopped(usize),
    /// A construct the interpreter does not run.
    Unsupported(String),
}

impl End {
    pub fn render(&self) -> String {
        match self {
            End::Running => "running".into(),
            End::Returned => "returned".into(),
            End::Failed(v) => format!("failed: {v}"),
            End::Panicked(p) => p.clone(),
            End::Stopped(n) => format!(
                "stopped: the debugger records at most {n} ops; raise the budget with --max-ops"
            ),
            End::Unsupported(w) => format!("not supported yet: {w}"),
        }
    }
}

/// The record of one run: every op, frame and def.
#[derive(Debug, Default)]
pub struct Db {
    codes: Vec<Rc<Code>>,
    /// The file each code is written in, by code.
    files: Vec<String>,
    steps: Vec<Step>,
    frames: Vec<FrameRec>,
    defs: Vec<Def>,
    caps: Vec<CapRead>,
    end: End,
    truncated: bool,
    /// The capability trace of the run (7.6): the one it replayed, or the one it recorded.
    trace: Vec<u8>,
}

impl Db {
    pub fn end(&self) -> &End {
        &self.end
    }

    pub fn steps(&self) -> usize {
        self.steps.len()
    }

    /// `file:line:col` of the last op the run took, where a run that stopped stopped.
    pub fn last_at(&self) -> Option<String> {
        let n = u32::try_from(self.steps.len()).ok()?.checked_sub(1)?;
        Some(self.at(n))
    }

    /// The trace file of the run, as `yan run --record` writes it.
    pub fn trace(&self) -> &[u8] {
        &self.trace
    }

    /// Name the file of each code: `file_of(item)` for an item copied from another module,
    /// `main` for the rest.
    pub fn set_files(&mut self, main: &str, file_of: &dyn Fn(&str) -> Option<String>) {
        self.files = self
            .codes
            .iter()
            .map(|c| {
                let pulled = c.decl.is_pulled() || c.spans.iter().any(|s| s.is_pulled());
                let item = c.name.rsplit("closure in ").next().unwrap_or_default();
                pulled
                    .then(|| file_of(item))
                    .flatten()
                    .unwrap_or_else(|| main.to_owned())
            })
            .collect();
    }

    /// Name files relative to `root` (the MCP server's served root), as its clients name them.
    pub fn relative_to(&mut self, root: &std::path::Path) {
        for f in &mut self.files {
            if let Ok(r) = std::path::Path::new(f.as_str()).strip_prefix(root) {
                *f = r.display().to_string();
            }
        }
    }

    fn span(&self, s: u32) -> Span {
        let st = self.steps[s as usize];
        self.codes[st.code as usize].spans[st.pc as usize].unlinked()
    }

    fn file(&self, code: u32) -> &str {
        self.files.get(code as usize).map_or("", String::as_str)
    }

    /// `file:line:col` of step `s`.
    fn at(&self, s: u32) -> String {
        let sp = self.span(s);
        format!(
            "{}:{}:{}",
            self.file(self.steps[s as usize].code),
            sp.line,
            sp.col
        )
    }

    /// The function of frame `f`.
    fn func(&self, f: u32) -> &str {
        &self.codes[self.frames[f as usize].code as usize].name
    }

    /// The name of register `r` of code `c`, none for a temporary.
    fn name(&self, c: u32, r: Reg) -> Option<&str> {
        self.codes[c as usize]
            .names
            .iter()
            .find(|b| b.reg == r)
            .map(|b| b.name.as_str())
            .filter(|n| !is_temp(n))
    }
}

/// A name the compiler made (`_t3`, `_i2`), not one the program wrote.
fn is_temp(n: &str) -> bool {
    let Some(rest) = n.strip_prefix('_') else {
        return false;
    };
    let digits = rest.trim_start_matches(|c: char| c.is_ascii_alphabetic());
    !digits.is_empty() && digits.len() < rest.len() && digits.bytes().all(|b| b.is_ascii_digit())
}

/// A value as the debugger shows it.
fn show(v: &Value) -> String {
    match v {
        Value::Cap(_) => "<capability>".into(),
        Value::Data { name, .. } if &**name == "ReplayHandler" => "<replayed capability>".into(),
        v => crate::prelude::show(v, true),
    }
}

/// Whether a value is a capability handle, which the debugger does not list as a variable.
fn is_cap(v: &Value) -> bool {
    matches!(v, Value::Cap(_))
        || matches!(v, Value::Data { name, .. } if &**name == "ReplayHandler")
}

/// What a debug run replays and how far it records.
pub struct Run<'a> {
    /// A trace file to replay (7.6); none runs the program's capabilities live and records them.
    pub trace: Option<&'a [u8]>,
    /// Ops recorded before the run stops.
    pub max_ops: usize,
}

/// Ops a debug run records unless told otherwise.
pub const MAX_OPS: usize = 1_000_000;

/// Run `f` of `m` under the debug sink: `main` as `yan run` runs it (with `args`), a test
/// function under the test handler set. With a trace, every capability `main` takes is fed from
/// it, so the run binds no live capability. `written` is the checked module `m` was rewritten
/// from, whose item hashes a failing check names (R796).
pub fn record(
    m: &yan_core::ast::Module,
    written: &yan_core::ast::Module,
    f: &str,
    test: bool,
    args: Vec<String>,
    run: Run,
) -> Result<Db, String> {
    record_with_limits(m, written, f, test, args, run, None)
}

/// Record with the host's execution limits as well as the debugger's op limit.
pub fn record_with_limits(
    m: &yan_core::ast::Module,
    written: &yan_core::ast::Module,
    f: &str,
    test: bool,
    args: Vec<String>,
    run: Run,
    limits: Option<crate::Limits>,
) -> Result<Db, String> {
    record_with_usage(m, written, f, test, args, run, limits, &mut 0)
}

/// Like [`record_with_limits`], also reports VM steps on a failed recording.
#[allow(clippy::too_many_arguments)]
pub fn record_with_usage(
    m: &yan_core::ast::Module,
    written: &yan_core::ast::Module,
    f: &str,
    test: bool,
    args: Vec<String>,
    run: Run,
    limits: Option<crate::Limits>,
    spent: &mut u64,
) -> Result<Db, String> {
    let replay = match run.trace {
        Some(t) => Some(crate::replay::from_file(t)?),
        None => None,
    };
    let mut out = Vec::new();
    let mut trace = Vec::new();
    let _mode = crate::cov::debug();
    let limits = limits.or_else(|| test.then(crate::Limits::default));
    sink::begin(
        Db::default(),
        run.max_ops,
        limits.map_or(usize::MAX, |l| l.heap),
    );
    let mut code = None;
    let r = crate::entry(
        m,
        written,
        f,
        &mut out,
        limits,
        args,
        spent,
        crate::Mode::Debug(replay, &mut trace),
        &mut code,
    );
    let end = match r {
        Ok(Ok(_)) => End::Returned,
        Ok(Err(v)) => End::Failed(crate::prelude::show(&v, false)),
        Err(crate::Stop::Panic(p)) => End::Panicked(format!("panic({}): {}", p.kind, p.message)),
        Err(crate::Stop::Limit("debug")) => End::Stopped(run.max_ops),
        Err(crate::Stop::Limit(what)) => {
            let _ = sink::end(End::Unsupported(format!("the {what} budget ran out")));
            return Err(format!("the {what} budget ran out"));
        }
        Err(crate::Stop::Unsupported(w)) => End::Unsupported(w),
    };
    let mut db = sink::end(end).unwrap_or_default();
    db.trace = match run.trace {
        Some(t) => t.to_vec(),
        None => trace,
    };
    Ok(db)
}

#[cfg(test)]
mod replay_authority_tests {
    use super::*;

    /// Replays `call` against a trace recorded from a program with no foreign call.
    fn replay_end(decl: &str) -> End {
        let src = "module t
fn main() -> i64 {
    ret 1
}
";
        let parse = |s: &str| yan_core::parse("t.yir", s).0.unwrap();
        let record_run = |m: &_, trace| {
            record(
                m,
                m,
                "main",
                false,
                vec![],
                Run {
                    trace,
                    max_ops: MAX_OPS,
                },
            )
            .unwrap()
        };
        let trace = record_run(&parse(src), None);
        let src = format!(
            "module t
unsafe extern \"C\" lib sample {{
    {decl}
}}
fn main() -> i64 {{
    let x: i64 = ping()
    ret x
}}
"
        );
        record_run(&parse(&src), Some(trace.trace())).end().clone()
    }

    #[test]
    fn trace_file_replay_refuses_a_foreign_capability_call() {
        let end = replay_end("safe fn ping() -> i64");
        assert!(
            matches!(&end, End::Unsupported(m) if m.contains("during trace-file replay")),
            "{end:?}"
        );
    }

    #[test]
    fn trace_file_replay_runs_a_pure_foreign_call_live() {
        let end = replay_end("safe fn ping() -> i64 uses none");
        assert!(
            !matches!(&end, End::Unsupported(m) if m.contains("during trace-file replay")),
            "{end:?}"
        );
    }
}
