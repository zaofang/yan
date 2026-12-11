//! The queries of the trace query engine (R306), over a recorded [`Db`].
//!
//! A position is a step, or a location `[FILE:]LINE[#N]`: the N-th time the run reached the
//! first op of a statement on that line (`#last` the last time; every time for `at`, the first
//! for the rest). A value "at" a position is the value before the statement there runs, as a
//! line breakpoint shows it. Every answer is one JSON object and the same lines of text, cut to a
//! token budget for the MCP tool.

use std::collections::{HashSet, VecDeque};

use serde_json::{Map, Value as J, json};

use super::expr::{self, Expr, HEAP_LIMIT, charge};
use super::{Db, DefKind, Dep, is_cap, show};
use crate::Value;
use crate::compile::Reg;

/// Which reaches of a line a location names.
#[derive(Clone, Debug, PartialEq)]
pub enum Hit {
    All,
    Nth(usize),
    Last,
}

/// `[FILE:]LINE[#N]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Loc {
    pub file: Option<String>,
    pub line: u32,
    pub hit: Hit,
}

impl Loc {
    pub fn parse(s: &str) -> Result<Loc, String> {
        let s = s.trim();
        let (s, hit) = match s.split_once('#') {
            Some((s, "last")) => (s, Hit::Last),
            Some((s, n)) => match n.parse::<usize>() {
                Ok(n) if n > 0 => (s, Hit::Nth(n)),
                _ => return Err(format!("`#{n}`: a hit is a number from 1, or `last`")),
            },
            None => (s, Hit::All),
        };
        let (file, line) = match s.rsplit_once(':') {
            Some((f, l)) => (Some(f.to_owned()), l),
            None => (None, s),
        };
        let line = line
            .parse()
            .map_err(|_| format!("`{s}`: a location is `[FILE:]LINE[#N]`"))?;
        Ok(Loc { file, line, hit })
    }
}

/// A step `@N`, or a location.
#[derive(Clone, Debug, PartialEq)]
pub enum Pos {
    Step(u32),
    Loc(Loc),
}

impl Pos {
    pub fn parse(s: &str) -> Result<Pos, String> {
        match s.trim().strip_prefix('@') {
            Some(n) => n
                .parse()
                .map(Pos::Step)
                .map_err(|_| format!("`@{n}`: a step is `@` and a number")),
            None => Loc::parse(s).map(Pos::Loc),
        }
    }
}

/// A move of the cursor, each to the first op of a statement.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Motion {
    /// Stay.
    State,
    /// The next statement, entering calls.
    Step,
    /// The next statement of this frame or a caller.
    Next,
    /// The next statement of a caller.
    Out,
    /// The previous statement of this frame or a caller (reverse `next`).
    Back,
    /// The previous statement, entering calls (reverse `step`).
    BackInto,
}

impl Motion {
    fn name(self) -> &'static str {
        match self {
            Motion::State => "state",
            Motion::Step => "step",
            Motion::Next => "next",
            Motion::Out => "out",
            Motion::Back => "back",
            Motion::BackInto => "back_into",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Query {
    At(Pos, String),
    Why(Pos, String),
    LastWrite(Pos, String),
    Move(Motion, Pos),
    /// Replay the same trace on another revision of the program and compare.
    Diverge(String),
}

/// Split `name(a, b)` at its first top-level comma.
fn call(s: &str) -> Option<(&str, &str, Option<&str>)> {
    let s = s.trim();
    let open = s.find('(')?;
    let inner = s.strip_suffix(')')?.get(open + 1..)?;
    let name = s[..open].trim();
    let mut depth = 0i32;
    let mut quote = None;
    for (i, c) in inner.char_indices() {
        match (quote, c) {
            (Some(q), c) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '"' | '\'') => quote = Some(c),
            (None, '(' | '[') => depth += 1,
            (None, ')' | ']') => depth -= 1,
            (None, ',') if depth == 0 => {
                return Some((name, inner[..i].trim(), Some(inner[i + 1..].trim())));
            }
            _ => {}
        }
    }
    Some((name, inner.trim(), None))
}

impl Query {
    /// `at(POS, EXPR)`, `why(POS, EXPR)`, `last_write(POS, PLACE)`, `diverge(REV)`, or a motion
    /// `step(POS)`, `next(POS)`, `out(POS)`, `back(POS)`, `back_into(POS)`, `state(POS)`.
    pub fn parse(s: &str) -> Result<Query, String> {
        let usage = "a query is at(POS, EXPR), why(POS, EXPR), last_write(POS, PLACE), diverge(REV), or step, next, out, back, back_into or state of POS; POS is [FILE:]LINE[#N] or @STEP";
        let Some((name, a, b)) = call(s) else {
            return Err(format!("`{s}`: {usage}"));
        };
        let two = |b: Option<&str>| {
            b.filter(|b| !b.is_empty())
                .map(str::to_owned)
                .ok_or_else(|| format!("`{name}` takes a position and an expression"))
        };
        Ok(match name {
            "at" => Query::At(Pos::parse(a)?, two(b)?),
            "why" => Query::Why(Pos::parse(a)?, two(b)?),
            "last_write" => Query::LastWrite(Pos::parse(a)?, two(b)?),
            "diverge" if b.is_none() && !a.is_empty() => Query::Diverge(a.to_owned()),
            m @ ("state" | "step" | "next" | "out" | "back" | "back_into") if b.is_none() => {
                let m = match m {
                    "state" => Motion::State,
                    "step" => Motion::Step,
                    "next" => Motion::Next,
                    "out" => Motion::Out,
                    "back" => Motion::Back,
                    _ => Motion::BackInto,
                };
                Query::Move(m, Pos::parse(a)?)
            }
            _ => return Err(format!("`{s}`: {usage}")),
        })
    }
}

const WHY_LIMIT: &str = "debugger explanation byte budget exceeded";

fn why_charge(left: &mut usize, bytes: usize) -> Result<(), String> {
    *left = left
        .checked_sub(bytes)
        .ok_or_else(|| WHY_LIMIT.to_owned())?;
    Ok(())
}

fn why_indent(depth: u32) -> &'static str {
    const SPACES: &str = "                                ";
    &SPACES[..(depth as usize).min(SPACES.len() / 2) * 2]
}

/// One answer: a head, then a list cut to the budget.
#[derive(Debug)]
pub struct Answer {
    head: Map<String, J>,
    title: String,
    key: &'static str,
    items: Vec<(J, String)>,
    notes: Vec<String>,
}

impl Answer {
    fn new(query: &str, title: String) -> Answer {
        let mut head = Map::new();
        head.insert("query".into(), json!(query));
        Answer {
            head,
            title,
            key: "items",
            items: Vec::new(),
            notes: Vec::new(),
        }
    }

    fn set(&mut self, k: &str, v: J) {
        self.head.insert(k.into(), v);
    }

    /// A tool error's text, for a refusal that is not an answer.
    pub fn error(msg: &str) -> Answer {
        Answer::new("error", msg.to_owned())
    }

    /// The answer as JSON and as text, keeping as many items as fit `max_tokens` (about four
    /// characters a token); what is left out is counted under `more`.
    /// Rendering consumes the answer: its values move into the result, so the bounded queries'
    /// reservation of three copies per value (JSON, line, joined text) covers it.
    pub fn render(mut self, max_tokens: Option<usize>) -> (J, String) {
        let mut used = self.title.len() / 4 + 1;
        let mut keep = 0;
        for (_, line) in &self.items {
            let cost = line.len() / 4 + 1;
            if max_tokens.is_some_and(|b| used + cost > b) {
                break;
            }
            used += cost;
            keep += 1;
        }
        let empty = self.items.is_empty();
        let more = self.items.len() - keep;
        self.items.truncate(keep);
        let (items, lines): (Vec<J>, Vec<String>) = self.items.into_iter().unzip();
        let mut j = self.head;
        if !(empty && self.key == "items") {
            j.insert(self.key.into(), J::Array(items));
        }
        if more > 0 {
            j.insert("more".into(), json!(more));
        }
        if !self.notes.is_empty() {
            j.insert("notes".into(), json!(self.notes));
        }
        let mut text = vec![self.title];
        text.extend(lines);
        if more > 0 {
            text.push(format!("... {more} more"));
        }
        text.extend(self.notes.iter().map(|n| format!("note: {n}")));
        (J::Object(j), text.join("\n"))
    }
}

/// A frame of the stack at a step.
#[derive(Clone, Debug)]
pub struct FrameView {
    pub frame: u32,
    pub func: String,
    pub file: String,
    pub line: u32,
    pub col: u32,
}

impl Db {
    fn depth(&self, s: u32) -> u32 {
        self.frames[self.steps[s as usize].frame as usize].depth
    }

    fn matches(&self, s: u32, loc: &Loc) -> bool {
        let st = self.steps[s as usize];
        st.hit
            && self.span(s).line == loc.line
            && loc.file.as_deref().is_none_or(|f| {
                let mine = self.file(st.code);
                mine == f
                    || mine.strip_suffix(f).is_some_and(|p| p.ends_with('/'))
                    || f.strip_suffix(mine).is_some_and(|p| p.ends_with('/'))
            })
    }

    /// The steps a position names.
    fn steps_at(&self, p: &Pos, left: &mut usize) -> Result<Vec<u32>, String> {
        match p {
            Pos::Step(n) if (*n as usize) < self.steps.len() => {
                charge(left, 4)?;
                Ok(vec![*n])
            }
            Pos::Step(n) => Err(format!(
                "@{n}: the run has {} steps (@0 to @{})",
                self.steps.len(),
                self.steps.len().saturating_sub(1)
            )),
            Pos::Loc(loc) => {
                let hits = || (0..self.steps.len() as u32).filter(|&s| self.matches(s, loc));
                let count = hits().count();
                if count == 0 {
                    let file = loc
                        .file
                        .as_deref()
                        .map_or(String::new(), |f| format!("{f}:"));
                    return Err(format!(
                        "the run never reaches a statement at {file}{}",
                        loc.line
                    ));
                }
                Ok(match loc.hit {
                    Hit::All => {
                        charge(left, count.saturating_mul(4))?;
                        let mut all = Vec::with_capacity(count);
                        all.extend(hits());
                        all
                    }
                    Hit::Last => {
                        charge(left, 4)?;
                        vec![hits().next_back().expect("not empty")]
                    }
                    Hit::Nth(n) => {
                        charge(left, 4)?;
                        vec![hits().nth(n - 1).ok_or_else(|| {
                            format!("line {} is reached {count} times, not {n}", loc.line)
                        })?]
                    }
                })
            }
        }
    }

    /// The one step a position names: the first, unless it names a hit.
    pub fn step_at(&self, p: &Pos) -> Result<u32, String> {
        self.step_at_bounded(p, &mut { usize::MAX })
    }

    fn step_at_bounded(&self, p: &Pos, left: &mut usize) -> Result<u32, String> {
        // The requested file name is copied into a no-match error and the answer's title.
        if let Pos::Loc(loc) = p {
            charge(
                left,
                loc.file.as_deref().map_or(0, str::len).saturating_mul(2),
            )?;
        }
        if let Pos::Loc(loc) = p
            && loc.hit == Hit::All
            && let Some(s) = (0..self.steps.len() as u32).find(|&s| self.matches(s, loc))
        {
            return Ok(s);
        }
        Ok(self.steps_at(p, left)?[0])
    }

    /// The registers frame `f`'s code binds to `name` at `pc`, or at any pc when `pc` is none,
    /// sorted, resolved once per lookup so a scan over the frame's defs does not rescan the
    /// names for each def. The list is charged to `left` before it is built.
    fn regs(
        &self,
        f: u32,
        name: &str,
        pc: Option<u32>,
        left: &mut usize,
    ) -> Result<Vec<Reg>, String> {
        let code = &self.codes[self.frames[f as usize].code as usize];
        let bound = || {
            code.names
                .iter()
                .filter(|b| b.name == name && pc.is_none_or(|pc| b.live.contains(&pc)))
        };
        charge(
            left,
            bound().count().saturating_mul(std::mem::size_of::<Reg>()),
        )?;
        let mut regs: Vec<Reg> = bound().map(|b| b.reg).collect();
        regs.sort_unstable();
        regs.dedup();
        Ok(regs)
    }

    /// The pc frame `f` is at before step `s`: that of `s` in `f`, or of the call in `f` that
    /// step `s` runs under; none when `f` is not live at `s`.
    fn pc_in(&self, f: u32, s: u32) -> Option<u32> {
        let mut st = self.steps.get(s as usize)?;
        let mut at = s;
        while st.frame != f {
            at = self.frames[st.frame as usize].call?;
            st = &self.steps[at as usize];
        }
        Some(self.steps[at as usize].pc)
    }

    /// The def of variable `name` in frame `f` before step `s`: of the register the name reads
    /// at the frame's pc there, so a binding a block ended is not read after it (R962).
    fn var(&self, f: u32, s: u32, name: &str) -> Option<u32> {
        let mut left = usize::MAX;
        let regs = self.regs(f, name, self.pc_in(f, s), &mut left).ok()?;
        if regs.is_empty() {
            return None;
        }
        let fr = &self.frames[f as usize];
        let end = fr.defs.partition_point(|&d| self.defs[d as usize].step < s);
        fr.defs[..end]
            .iter()
            .rev()
            .copied()
            .find(|&d| regs.binary_search(&self.defs[d as usize].reg).is_ok())
    }

    /// Evaluate `e` in frame `f` before step `s`.
    fn eval(&self, f: u32, s: u32, e: &Expr, left: &mut usize) -> Result<Value, String> {
        expr::eval(
            e,
            &|n| self.var(f, s, n).map(|d| &self.defs[d as usize].value),
            left,
        )
    }

    /// Evaluate a debugger expression in frame `f` before step `s`, shown.
    pub fn eval_text(&self, f: u32, s: u32, text: &str) -> Result<String, String> {
        Ok(show(
            &self.eval(f, s, &expr::parse(text)?, &mut { usize::MAX })?,
        ))
    }

    /// The frames live at step `s`, innermost first, each at the op it is running.
    pub fn stack(&self, s: u32) -> Vec<FrameView> {
        let mut out = Vec::new();
        let mut at = Some(s);
        let mut f = Some(self.steps[s as usize].frame);
        while let (Some(fr), Some(st)) = (f, at) {
            let sp = self.span(st);
            out.push(FrameView {
                frame: fr,
                func: self.func(fr).to_owned(),
                file: self.file(self.steps[st as usize].code).to_owned(),
                line: sp.line,
                col: sp.col,
            });
            at = self.frames[fr as usize].call;
            f = self.frames[fr as usize].parent;
        }
        out
    }

    /// The variables of frame `f` before step `s` with their values, in binding order.
    pub fn locals(&self, f: u32, s: u32) -> Vec<(String, String)> {
        let code = &self.codes[self.frames[f as usize].code as usize];
        let mut seen = HashSet::new();
        code.names
            .iter()
            .map(|b| &b.name)
            .filter(|n| !super::is_temp(n) && seen.insert((*n).clone()))
            .filter_map(|n| {
                let d = self.var(f, s, n)?;
                let v = &self.defs[d as usize].value;
                (!is_cap(v)).then(|| (n.clone(), show(v)))
            })
            .collect()
    }

    /// The step a motion from `s` reaches, none past either end of the run.
    pub fn motion(&self, m: Motion, s: u32) -> Option<u32> {
        let d = self.depth(s);
        let hit = |t: &u32| self.steps[*t as usize].hit;
        let n = self.steps.len() as u32;
        match m {
            Motion::State => Some(s),
            Motion::Step => (s + 1..n).find(hit),
            Motion::Next => (s + 1..n).find(|t| hit(t) && self.depth(*t) <= d),
            Motion::Out => (s + 1..n).find(|t| hit(t) && self.depth(*t) < d),
            Motion::Back => (0..s).rev().find(|t| hit(t) && self.depth(*t) <= d),
            Motion::BackInto => (0..s).rev().find(hit),
        }
    }

    /// Whether step `s` is a statement at one of `breaks`.
    pub fn at_break(&self, s: u32, breaks: &[Loc]) -> bool {
        breaks.iter().any(|b| self.matches(s, b))
    }

    /// The next (or, `back`, previous) statement from `s` at one of `breaks`.
    pub fn continue_to(&self, s: u32, breaks: &[Loc], back: bool) -> Option<u32> {
        let at = |t: &u32| breaks.iter().any(|b| self.matches(*t, b));
        if back {
            (0..s).rev().find(at)
        } else {
            (s + 1..self.steps.len() as u32).find(at)
        }
    }

    /// `@N file:line:col in fn` of step `s`.
    pub fn describe(&self, s: u32) -> String {
        format!(
            "@{s} {} in {}",
            self.at(s),
            self.func(self.steps[s as usize].frame)
        )
    }

    /// The last op the run recorded.
    pub fn last(&self) -> Option<u32> {
        self.steps.len().checked_sub(1).map(|s| s as u32)
    }

    /// The first statement the run reached.
    pub fn first(&self) -> Option<u32> {
        (0..self.steps.len() as u32).find(|t| self.steps[*t as usize].hit)
    }

    /// The text of a def: `name = value`, with where a parameter or capability value came from.
    fn what(&self, d: u32) -> String {
        let def = &self.defs[d as usize];
        let code = self.frames[def.frame as usize].code;
        let value = show(&def.value);
        let mut s = match self.name(code, def.reg) {
            Some(n) => format!("{n} = {value}"),
            None => value,
        };
        match def.kind {
            DefKind::Param => s += " (argument)",
            DefKind::Capture => s += " (captured)",
            DefKind::Op => {}
        }
        if let Some(c) = def.cap {
            let c = &self.caps[c as usize];
            let task = if c.task.is_empty() { "0" } else { &c.task };
            s += &format!(
                " <- capability {}.{} (trace task {task}, operation {})",
                c.capability, c.op, c.index
            );
        }
        s
    }

    fn def_json(&self, d: u32) -> J {
        let def = &self.defs[d as usize];
        let code = self.frames[def.frame as usize].code;
        let mut j = json!({
            "step": def.step,
            "at": self.at(def.step),
            "fn": self.func(def.frame),
            "value": show(&def.value),
            "what": self.what(d),
        });
        if let Some(n) = self.name(code, def.reg) {
            j["name"] = json!(n);
        }
        if let Some(c) = def.cap {
            let c = &self.caps[c as usize];
            j["capability"] = json!({
                "capability": c.capability, "op": c.op, "task": c.task, "index": c.index,
            });
        }
        j
    }

    /// A def a `why` answer lists: one the program names, or a capability's result.
    fn shown(&self, d: u32) -> bool {
        let def = &self.defs[d as usize];
        def.cap.is_some()
            || self
                .name(self.frames[def.frame as usize].code, def.reg)
                .is_some()
    }

    /// A capability handle: the operation it was passed to is the cause, not the handle.
    fn handle(&self, d: u32) -> bool {
        is_cap(&self.defs[d as usize].value)
    }

    /// The shown defs and constants `deps` come from, looking through temporaries.
    fn causes<'a>(
        &'a self,
        deps: &'a [Dep],
        seen: &mut HashSet<u32>,
        left: &mut usize,
    ) -> Result<Vec<&'a Dep>, String> {
        let mut out: Vec<&Dep> = Vec::new();
        let mut todo = vec![deps.iter()];
        while let Some(iter) = todo.last_mut() {
            let Some(dep) = iter.next() else {
                todo.pop();
                continue;
            };
            why_charge(left, std::mem::size_of::<&Dep>())?;
            match dep {
                Dep::Const(v) => {
                    if !out.iter().any(|o| matches!(o, Dep::Const(w) if w == v)) {
                        out.push(dep);
                    }
                }
                Dep::Def(d) if self.handle(*d) => {}
                Dep::Def(d) if self.shown(*d) => {
                    if !out.iter().any(|o| matches!(o, Dep::Def(e) if e == d)) {
                        out.push(dep);
                    }
                }
                Dep::Def(d) => {
                    if seen.insert(*d) {
                        todo.push(self.defs[*d as usize].deps.iter());
                    }
                }
            }
        }
        Ok(out)
    }

    fn notes(&self, a: &mut Answer) {
        if self.truncated {
            a.notes.push(format!(
                "the debugger stopped recording after {} ops; later steps are not in the record",
                self.steps.len()
            ));
        }
    }

    fn head_at(&self, a: &mut Answer, s: u32) {
        a.set("step", json!(s));
        a.set("at", json!(self.at(s)));
        a.set("fn", json!(self.func(self.steps[s as usize].frame)));
    }

    /// Answer a query; `diverge` needs a second run, so it is answered by [`diverge`].
    pub fn answer(&self, q: &Query) -> Result<Answer, String> {
        self.answer_with_heap(q, usize::MAX)
    }

    /// Answer a query within the host's remaining heap allowance.
    pub fn answer_with_heap(&self, q: &Query, heap: usize) -> Result<Answer, String> {
        let mut left = heap;
        charge(&mut left, 512)?;
        let mut a = match q {
            Query::At(p, e) => self.answer_at(p, e, &mut left)?,
            Query::Why(p, e) => self.answer_why(p, e, left)?,
            Query::LastWrite(p, e) => self.answer_last_write(p, e, &mut left)?,
            Query::Move(m, p) => {
                let from = self.step_at_bounded(p, &mut left)?;
                let to = self.motion(*m, from);
                self.answer_state_bounded(m.name(), from, to, &mut left)?
            }
            Query::Diverge(_) => return Err("`diverge` compares two runs".into()),
        };
        self.notes(&mut a);
        Ok(a)
    }

    /// Where the cursor is: the statement, the stack and the variables of its frame.
    pub fn answer_state(&self, query: &str, from: u32, to: Option<u32>) -> Answer {
        self.answer_state_bounded(query, from, to, &mut { usize::MAX })
            .expect("unlimited answer")
    }

    fn answer_state_bounded(
        &self,
        query: &str,
        from: u32,
        to: Option<u32>,
        left: &mut usize,
    ) -> Result<Answer, String> {
        let Some(s) = to else {
            let end = if matches!(query, "back" | "back_into") {
                "start"
            } else {
                "end"
            };
            self.charge_end(left)?;
            let mut a = Answer::new(
                query,
                format!(
                    "@{from}: no statement before the {end} of the run ({})",
                    self.end.render()
                ),
            );
            a.set("from", json!(from));
            a.set("end", json!(self.end.render()));
            return Ok(a);
        };
        let st = self.steps[s as usize];
        let mut at = Some(s);
        let mut frame = Some(st.frame);
        while let (Some(fr), Some(step)) = (frame, at) {
            self.charge_at(step, 4, left)?;
            at = self.frames[fr as usize].call;
            frame = self.frames[fr as usize].parent;
        }
        let stack = self.stack(s);
        let mut title = format!("@{s} {} in {}", self.at(s), self.func(st.frame));
        for f in &stack[1..] {
            title += &format!(
                "\n  called from {} at {}:{}:{}",
                f.func, f.file, f.line, f.col
            );
        }
        let mut a = Answer::new(query, title);
        self.head_at(&mut a, s);
        a.set(
            "stack",
            J::Array(
                stack
                    .iter()
                    .map(
                        |f| json!({"fn": f.func, "at": format!("{}:{}:{}", f.file, f.line, f.col)}),
                    )
                    .collect(),
            ),
        );
        a.key = "locals";
        let code = &self.codes[self.frames[st.frame as usize].code as usize];
        let mut seen = HashSet::new();
        for n in code.names.iter().map(|b| &b.name) {
            if super::is_temp(n) || seen.contains(n.as_str()) {
                continue;
            }
            charge(left, 4 * std::mem::size_of::<&str>())?;
            seen.insert(n.as_str());
            let Some(d) = self.var(st.frame, s, n) else {
                continue;
            };
            let v = &self.defs[d as usize].value;
            if !is_cap(v) {
                charge(left, 512usize.saturating_add(n.len().saturating_mul(3)))?;
                let v = query_show(v, 3, left)?;
                a.items
                    .push((json!({"name": n, "value": v}), format!("  {n} = {v}")));
            }
        }
        Ok(a)
    }

    fn charge_at(&self, s: u32, copies: usize, left: &mut usize) -> Result<(), String> {
        let st = self.steps[s as usize];
        let width = self
            .file(st.code)
            .len()
            .saturating_add(self.func(st.frame).len())
            .saturating_add(64);
        charge(left, 512usize.saturating_add(width.saturating_mul(copies)))
    }

    fn charge_end(&self, left: &mut usize) -> Result<(), String> {
        let len = match &self.end {
            super::End::Failed(s) | super::End::Panicked(s) | super::End::Unsupported(s) => s.len(),
            _ => 0,
        };
        charge(left, len.saturating_mul(8).saturating_add(256))
    }

    fn charge_def(&self, d: u32, left: &mut usize) -> Result<(), String> {
        let def = &self.defs[d as usize];
        self.charge_at(def.step, 3, left)?;
        let code = self.frames[def.frame as usize].code;
        let name = self.name(code, def.reg).map_or(0, str::len);
        let cap = def.cap.map_or(0, |c| {
            let c = &self.caps[c as usize];
            c.task
                .len()
                .saturating_add(c.capability.len())
                .saturating_add(c.op.len())
        });
        charge(left, name.saturating_add(cap).saturating_mul(4))?;
        let _ = query_show(&def.value, 4, left)?;
        Ok(())
    }

    fn answer_at(&self, p: &Pos, text: &str, left: &mut usize) -> Result<Answer, String> {
        charge(left, expr::parse_bytes(text.len()))?;
        if let Pos::Loc(loc) = p {
            charge(
                left,
                loc.file.as_deref().map_or(0, str::len).saturating_mul(4),
            )?;
        }
        let e = expr::parse(text)?;
        let steps = self.steps_at(p, left)?;
        let mut a = Answer::new(
            "at",
            format!("{text} at {} ({} hits)", pos_text(p), steps.len()),
        );
        a.set("expr", json!(text));
        a.key = "hits";
        for (k, s) in steps.iter().enumerate() {
            let f = self.steps[*s as usize].frame;
            self.charge_at(*s, 3, left)?;
            // The line keeps the expression, and rendering joins a second copy.
            charge(left, text.len().saturating_mul(2))?;
            let v = match self.eval(f, *s, &e, left) {
                Ok(v) => Ok(query_show(&v, 3, left)?),
                Err(e) if e == HEAP_LIMIT => return Err(e),
                Err(e) => {
                    charge(left, e.len().saturating_mul(3))?;
                    Err(e)
                }
            };
            let shown = v.clone().unwrap_or_else(|e| format!("<{e}>"));
            let mut j = json!({"hit": k + 1, "step": s, "at": self.at(*s), "fn": self.func(f)});
            match v {
                Ok(v) => j["value"] = json!(v),
                Err(e) => j["error"] = json!(e),
            }
            a.items.push((
                j,
                format!(
                    "  #{} @{s} {} in {}: {text} = {shown}",
                    k + 1,
                    self.at(*s),
                    self.func(f)
                ),
            ));
        }
        Ok(a)
    }

    fn answer_why(&self, p: &Pos, text: &str, heap: usize) -> Result<Answer, String> {
        // Bound construction as well as rendering. Keep the full depth in JSON.
        const MAX_BYTES: usize = 1 << 20;
        let mut left = MAX_BYTES.min(heap);
        why_charge(&mut left, expr::parse_bytes(text.len()))?;
        let e = expr::parse(text)?;
        let s = self.step_at_bounded(p, &mut left)?;
        self.charge_at(s, 4, &mut left)?;
        let f = self.steps[s as usize].frame;
        let value = self.eval(f, s, &e, &mut left)?;
        let value = query_show(&value, 3, &mut left)?;
        let mut names = Vec::new();
        expr::names(&e, &mut names);
        let mut a = Answer::new(
            "why",
            format!(
                "{text} = {value} at @{s} {} in {}, because:",
                self.at(s),
                self.func(f)
            ),
        );
        self.head_at(&mut a, s);
        a.set("expr", json!(text));
        a.set("value", json!(value));
        a.key = "causes";
        // Breadth first from the variables read, so the nearest causes come first under a budget.
        let mut queue: VecDeque<(u32, u32)> = names
            .iter()
            .filter_map(|n| self.var(f, s, n))
            .map(|d| (d, 1))
            .collect();
        let mut listed = HashSet::new();
        let mut temps = HashSet::new();
        while let Some((d, depth)) = queue.pop_front() {
            if !listed.insert(d) {
                continue;
            }
            let causes = self.causes(&self.defs[d as usize].deps, &mut temps, &mut left)?;
            let mut from = Vec::new();
            let mut consts = Vec::new();
            for c in causes {
                match c {
                    Dep::Def(x) => {
                        why_charge(&mut left, 32)?;
                        from.push(self.defs[*x as usize].step);
                        queue.push_back((*x, depth + 1));
                    }
                    Dep::Const(v) => {
                        why_charge(&mut left, 24)?;
                        consts.push(
                            crate::bounded_display(v, &mut left, show)
                                .map_err(|_| WHY_LIMIT.to_owned())?,
                        );
                    }
                }
            }
            self.charge_def(d, &mut left)?;
            let mut j = self.def_json(d);
            j["depth"] = json!(depth);
            j["from"] = json!(from);
            if !consts.is_empty() {
                j["literals"] = json!(consts);
            }
            let mut line = format!(
                "{}@{} {} in {}: {}",
                why_indent(depth),
                self.defs[d as usize].step,
                self.at(self.defs[d as usize].step),
                self.func(self.defs[d as usize].frame),
                self.what(d)
            );
            if !from.is_empty() || !consts.is_empty() {
                let mut steps = from.clone();
                steps.dedup();
                let mut parts: Vec<String> = steps.iter().map(|s| format!("@{s}")).collect();
                parts.extend(consts.iter().cloned());
                line += &format!("  <- {}", parts.join(", "));
            }
            why_charge(&mut left, line.len().saturating_mul(2))?;
            a.items.push((j, line));
        }
        if a.items.is_empty() {
            a.title = format!(
                "{text} = {value} at @{s} {}: a literal, no variable",
                self.at(s)
            );
        }
        Ok(a)
    }

    fn answer_last_write(&self, p: &Pos, text: &str, left: &mut usize) -> Result<Answer, String> {
        charge(left, expr::parse_bytes(text.len()))?;
        let e = expr::parse(text)?;
        let root = place_root(&e).ok_or_else(|| {
            format!("`{text}` is not a place: a variable with `.field` and `[index]` projections")
        })?;
        let s = self.step_at_bounded(p, left)?;
        self.charge_at(s, 4, left)?;
        let f = self.steps[s as usize].frame;
        let value = self.eval(f, s, &e, left)?;
        let regs = self.regs(f, root, self.pc_in(f, s), left)?;
        let fr = &self.frames[f as usize];
        let end = fr.defs.partition_point(|&d| self.defs[d as usize].step < s);
        let writes = fr.defs[..end]
            .iter()
            .rev()
            .copied()
            .filter(|&d| regs.binary_search(&self.defs[d as usize].reg).is_ok());
        // The place's value after each write to its root; the last write is the one that last
        // changed it. A projection that was invalid at an earlier write has no value.
        let project = |d: u32, left: &mut usize| match expr::eval(
            &e,
            &|n| {
                if n == root {
                    Some(&self.defs[d as usize].value)
                } else {
                    self.var(f, s, n).map(|x| &self.defs[x as usize].value)
                }
            },
            left,
        ) {
            Ok(v) => Ok(Some(v)),
            Err(e) if e == HEAP_LIMIT => Err(e),
            Err(_) => Ok(None),
        };
        let mut last = None;
        let mut writes = writes.peekable();
        while let Some(d) = writes.next() {
            let before = writes.peek().copied();
            if let Some(prev) = before
                && project(prev, left)? == project(d, left)?
            {
                continue;
            }
            last = Some((d, before));
            break;
        }
        let shown = query_show(&value, 3, left)?;
        let mut a = Answer::new("last_write", String::new());
        self.head_at(&mut a, s);
        a.set("place", json!(text));
        a.set("value", json!(shown));
        match last {
            Some((d, before)) => {
                self.charge_def(d, left)?;
                let ds = self.defs[d as usize].step;
                a.title = format!(
                    "{text} = {shown} at @{s} {}; last written at @{ds} {} in {}: {}",
                    self.at(s),
                    self.at(ds),
                    self.func(f),
                    self.what(d)
                );
                let mut j = self.def_json(d);
                if let Some(prev) = before
                    && let Some(b) = project(prev, left)?
                {
                    let b = query_show(&b, 3, left)?;
                    j["before"] = json!(b);
                    a.title += &format!(" (was {b})");
                }
                a.set("write", j);
            }
            None => {
                a.title = format!(
                    "{text} = {shown} at @{s} {}; never written before it",
                    self.at(s)
                );
            }
        }
        Ok(a)
    }
}

fn query_show(v: &Value, copies: usize, left: &mut usize) -> Result<String, String> {
    crate::check_display(v, *left / copies).map_err(|_| HEAP_LIMIT.to_owned())?;
    let shown = show(v);
    charge(left, shown.len().saturating_mul(copies))?;
    Ok(shown)
}

/// The variable a place expression projects from.
fn place_root(e: &Expr) -> Option<&str> {
    match e {
        Expr::Name(n) => Some(n),
        Expr::Field(a, _) | Expr::Index(a, _) => place_root(a),
        _ => None,
    }
}

fn pos_text(p: &Pos) -> String {
    match p {
        Pos::Step(n) => format!("@{n}"),
        Pos::Loc(l) => {
            let file = l.file.as_deref().map_or(String::new(), |f| format!("{f}:"));
            let hit = match l.hit {
                Hit::All => String::new(),
                Hit::Last => "#last".into(),
                Hit::Nth(n) => format!("#{n}"),
            };
            format!("{file}{}{hit}", l.line)
        }
    }
}

/// The named writes of a run, as (function, variable, value), in order: what two runs of one
/// trace are compared by.
type NamedWrite = (u32, String, String, String);

fn named_writes(db: &Db, left: &mut usize) -> Result<Vec<NamedWrite>, String> {
    let mut writes = Vec::new();
    for (d, def) in db.defs.iter().enumerate() {
        let code = db.frames[def.frame as usize].code;
        let Some(name) = db.name(code, def.reg) else {
            continue;
        };
        if is_cap(&def.value) {
            continue;
        }
        let func = db.func(def.frame);
        charge(
            left,
            name.len()
                .saturating_add(func.len())
                .saturating_add(2 * std::mem::size_of::<NamedWrite>()),
        )?;
        writes.push((
            d as u32,
            func.to_owned(),
            name.to_owned(),
            query_show(&def.value, 1, left)?,
        ));
    }
    Ok(writes)
}

/// The first named write where the two runs differ, and how each run ended.
pub fn diverge(a: &Db, b: &Db, rev: &str) -> Answer {
    diverge_with_heap(a, b, rev, usize::MAX).expect("unlimited answer")
}

/// Compare the runs within the host's remaining heap allowance.
pub fn diverge_with_heap(a: &Db, b: &Db, rev: &str, mut left: usize) -> Result<Answer, String> {
    charge(&mut left, rev.len().saturating_mul(4).saturating_add(1024))?;
    a.charge_end(&mut left)?;
    b.charge_end(&mut left)?;
    let (wa, wb) = (named_writes(a, &mut left)?, named_writes(b, &mut left)?);
    let first = wa
        .iter()
        .zip(&wb)
        .position(|(x, y)| (&x.1, &x.2, &x.3) != (&y.1, &y.2, &y.3))
        .or_else(|| (wa.len() != wb.len()).then(|| wa.len().min(wb.len())));
    let (ea, eb) = (a.end.render(), b.end.render());
    let mut ans = Answer::new("diverge", String::new());
    ans.set("rev", json!(rev));
    ans.set("end", json!({"program": ea, "rev": eb}));
    ans.key = "runs";
    let side = |db: &Db, w: &[(u32, String, String, String)], k: usize| match w.get(k) {
        Some((d, ..)) => (
            db.def_json(*d),
            format!(
                "@{} {}: {}",
                db.defs[*d as usize].step,
                db.at(db.defs[*d as usize].step),
                db.what(*d)
            ),
        ),
        None => (json!(null), format!("ends ({})", db.end.render())),
    };
    match first {
        None if ea == eb => {
            ans.title = format!(
                "no divergence: both runs make the same {} writes and end the same ({ea})",
                wa.len()
            );
            ans.set("diverged", json!(false));
        }
        None => {
            ans.title = format!("the same {} writes, but the runs end differently", wa.len());
            ans.set("diverged", json!(true));
            ans.items
                .push((json!({"program": ea}), format!("  program: {ea}")));
            ans.items
                .push((json!({"rev": eb}), format!("  {rev}: {eb}")));
        }
        Some(k) => {
            if let Some((d, ..)) = wa.get(k) {
                a.charge_def(*d, &mut left)?;
            }
            if let Some((d, ..)) = wb.get(k) {
                b.charge_def(*d, &mut left)?;
            }
            ans.set("diverged", json!(true));
            ans.set("write", json!(k));
            let (ja, ta) = side(a, &wa, k);
            let (jb, tb) = side(b, &wb, k);
            ans.title = format!(
                "the runs diverge at named write {k} (of {} and {}):",
                wa.len(),
                wb.len()
            );
            ans.items
                .push((json!({"program": ja}), format!("  program: {ta}")));
            ans.items
                .push((json!({"rev": jb}), format!("  {rev}: {tb}")));
            if ea != eb {
                ans.items.push((
                    json!({"program_end": ea, "rev_end": eb}),
                    format!("  ends: program {ea}; {rev} {eb}"),
                ));
            }
        }
    }
    a.notes(&mut ans);
    b.notes(&mut ans);
    Ok(ans)
}

/// A live session over a record (R306): a cursor, breakpoints and the queries at the cursor.
/// The record is of a finished run, so a variable cannot be set: that needs a live VM.
pub struct Session<'a> {
    pub db: &'a Db,
    pub cursor: u32,
    pub breaks: Vec<Loc>,
}

impl<'a> Session<'a> {
    pub fn new(db: &'a Db) -> Session<'a> {
        Session {
            db,
            cursor: db.first().unwrap_or(0),
            breaks: Vec::new(),
        }
    }

    /// Run one command: a query, or `break LOC`, `delete`, `continue`, `reverse_continue`,
    /// `step`, `next`, `out`, `back`, `back_into`, `goto POS`, `where`, `print EXPR`, `why EXPR`,
    /// `last_write PLACE`, `set NAME = EXPR`.
    pub fn command(&mut self, line: &str) -> Result<Answer, String> {
        let line = line.trim();
        let (cmd, rest) = line
            .split_once(' ')
            .map_or((line, ""), |(c, r)| (c, r.trim()));
        let db = self.db;
        if db.steps.is_empty() {
            return Err(format!(
                "the run executed no statement ({})",
                db.end.render()
            ));
        }
        let here = Pos::Step(self.cursor);
        let motion = |m: Motion, s: &mut Self| {
            let to = db.motion(m, s.cursor);
            let a = db.answer_state(m.name(), s.cursor, to);
            if let Some(t) = to {
                s.cursor = t;
            }
            a
        };
        Ok(match cmd {
            "step" | "s" => motion(Motion::Step, self),
            "next" | "n" => motion(Motion::Next, self),
            "out" | "finish" => motion(Motion::Out, self),
            "back" | "b" => motion(Motion::Back, self),
            "back_into" | "bs" => motion(Motion::BackInto, self),
            "where" | "state" | "bt" => db.answer_state("state", self.cursor, Some(self.cursor)),
            "break" => {
                let l = Loc::parse(rest)?;
                db.step_at(&Pos::Loc(l.clone()))?;
                self.breaks.push(l);
                Answer::new(
                    "break",
                    format!("breakpoint {} at {rest}", self.breaks.len()),
                )
            }
            "delete" => {
                self.breaks.clear();
                Answer::new("delete", "no breakpoints".into())
            }
            "continue" | "c" | "reverse_continue" | "rc" => {
                let back = cmd.starts_with('r');
                let to = db.continue_to(self.cursor, &self.breaks, back);
                let name = if back { "reverse_continue" } else { "continue" };
                let a = db.answer_state(name, self.cursor, to);
                if let Some(t) = to {
                    self.cursor = t;
                }
                a
            }
            "goto" => {
                self.cursor = db.step_at(&Pos::parse(rest)?)?;
                db.answer_state("goto", self.cursor, Some(self.cursor))
            }
            "print" | "p" => db.answer(&Query::At(here, rest.to_owned()))?,
            "why" => db.answer(&Query::Why(here, rest.to_owned()))?,
            "last_write" | "lw" => db.answer(&Query::LastWrite(here, rest.to_owned()))?,
            "set" => {
                return Err("not supported yet: setting a variable; the session reads a recorded run, and changing a value needs a live VM (R306)".into());
            }
            _ => match Query::parse(line)? {
                Query::Move(m, p) => {
                    self.cursor = db.step_at(&p)?;
                    motion(m, self)
                }
                q => db.answer(&q)?,
            },
        })
    }
}

#[cfg(test)]
#[test]
fn explanation_indentation_and_retained_lines_are_bounded() {
    assert_eq!(why_indent(2), "    ");
    assert_eq!(why_indent(128).len(), why_indent(64).len());
    let mut left = 6;
    why_charge(&mut left, 4).unwrap();
    assert_eq!(why_charge(&mut left, 3), Err(WHY_LIMIT.into()));
}

#[cfg(test)]
#[test]
fn a_variable_lookup_matches_every_register_its_name_binds() {
    use super::{Def, FrameRec};
    use crate::compile::{Bound, Code, OPEN};
    use std::rc::Rc;
    // `x` is bound to two registers (a `par` rebinding); `y` writes between them.
    let code = Code {
        names: [("x", 2), ("y", 1), ("x", 0), ("_t3", 3)]
            .into_iter()
            .map(|(n, reg)| Bound {
                name: n.into(),
                reg,
                live: 0..OPEN,
            })
            .collect(),
        ..Code::default()
    };
    let def = |step, reg, v: i128| Def {
        step,
        frame: 0,
        reg,
        value: Value::Int(v),
        kind: DefKind::Op,
        deps: Vec::new(),
        cap: None,
    };
    let db = Db {
        codes: vec![Rc::new(code)],
        frames: vec![FrameRec {
            code: 0,
            parent: None,
            depth: 0,
            call: None,
            defs: vec![0, 1, 2, 3, 4],
        }],
        defs: vec![
            def(0, 0, 1),
            def(1, 1, 2),
            def(2, 2, 3),
            def(3, 1, 4),
            def(4, 3, 5),
        ],
        ..Db::default()
    };
    let mut left = usize::MAX;
    assert_eq!(db.regs(0, "x", None, &mut left), Ok(vec![0, 2]));
    let mut left = 1;
    assert!(db.regs(0, "x", None, &mut left).is_err());
    assert_eq!(db.var(0, 0, "x"), None);
    assert_eq!(db.var(0, 1, "x"), Some(0));
    assert_eq!(db.var(0, 3, "x"), Some(2));
    assert_eq!(db.var(0, 5, "x"), Some(2));
    assert_eq!(db.var(0, 5, "y"), Some(3));
    assert_eq!(db.var(0, 5, "z"), None);
    let locals = db.locals(0, 5);
    assert_eq!(
        locals,
        vec![("x".into(), "3".into()), ("y".into(), "4".into())]
    );
}
