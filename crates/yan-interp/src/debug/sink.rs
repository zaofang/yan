//! The debugger's recording sink (R306): set on one thread while a debug run records, fed by
//! the VM's hooks under [`crate::cov::Mode::Debug`].
//!
//! Each op the VM runs becomes a step; each register it writes becomes a def holding the value
//! written and the defs it was computed from (dynamic def-use, as in Agrawal and Horgan's dynamic
//! slicing). A write is taken from the frame when the frame runs its next op, so a call's result
//! and its `inout` arguments are seen after the callee returns. Frames are told apart by their
//! stack base: an op at a lower base than the innermost frame means that frame returned.

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use super::{CapRead, Db, Def, DefKind, Dep, End, FrameRec, Step, effects};
use crate::compile::{ArgC, Callee, Code, Op, Opnd, Reg};
use crate::{R, Stop, Value, value_storage};
use std::mem::size_of;

const NONE: u32 = u32::MAX;

/// A frame on the VM's stack.
struct Live {
    frame: u32,
    base: usize,
    code: u32,
    /// The def last written to each register.
    cur: Vec<u32>,
    pending: Option<Pending>,
    last_line: u32,
    /// The value the frame's last op returned or failed with.
    ret: Option<Dep>,
}

/// The writes of a frame's last op, taken when the frame next runs.
struct Pending {
    step: u32,
    writes: Vec<Reg>,
    deps: Vec<Dep>,
    cap: Option<u32>,
    /// A call: a frame popped while one is pending parked inside it.
    call: bool,
}

struct Builder {
    db: Db,
    live: Vec<Live>,
    /// Frames whose task parked inside a call, to resume.
    parked: Vec<Live>,
    /// The def of each closure value by its address, for the defs of its captures.
    clos: HashMap<usize, u32>,
    reads: Vec<Opnd>,
    writes: Vec<Reg>,
    max_ops: usize,
    retained: Cell<usize>,
    available: Cell<usize>,
    exhausted: Cell<bool>,
}

thread_local! {
    static SINK: RefCell<Option<Builder>> = const { RefCell::new(None) };
}

/// Start recording on this thread, at most `max_ops` ops.
pub(super) fn begin(db: Db, max_ops: usize, heap: usize) {
    SINK.set(Some(Builder {
        db,
        live: Vec::new(),
        parked: Vec::new(),
        clos: HashMap::new(),
        reads: Vec::new(),
        writes: Vec::new(),
        max_ops,
        retained: Cell::new(heap),
        available: Cell::new(heap),
        exhausted: Cell::new(false),
    }));
}

/// Stop recording and hand back what was recorded, its frames closed with `end`.
pub(super) fn end(end: End) -> Option<Db> {
    let mut b = SINK.take()?;
    while !b.live.is_empty() {
        b.pop();
    }
    b.db.end = end;
    Some(b.db)
}

fn with(f: impl FnOnce(&mut Builder)) {
    SINK.with_borrow_mut(|s| {
        if let Some(b) = s.as_mut() {
            f(b);
        }
    });
}

/// A VM made under the debug sink runs `codes`.
pub(crate) fn register(codes: &[Rc<Code>]) {
    with(|b| {
        if b.charge(codes.len(), size_of::<Rc<Code>>()) {
            b.db.codes = codes.to_vec();
        }
    });
}

/// Code `f` is entered with its frame laid out at `base`; `clo` is the closure called.
#[cold]
#[inline(never)]
pub(crate) fn enter(
    f: usize,
    base: usize,
    stack: &[Value],
    clo: Option<&crate::vm::Clo>,
    heap: usize,
) {
    with(|b| {
        b.available.set(heap);
        b.enter(f, base, stack, clo);
    });
}

/// Op `pc` of `code` is about to run in the frame at `base`. False once the op budget is spent:
/// the run stops there.
#[inline(never)]
pub(crate) fn op(code: &Code, pc: usize, base: usize, stack: &[Value], heap: usize) -> R<()> {
    SINK.with_borrow_mut(|s| match s.as_mut() {
        Some(b) => {
            b.available.set(heap);
            let ran = !b.exhausted.get() && b.op(code, pc, base, stack);
            if b.exhausted.get() {
                Err(Stop::Limit("heap"))
            } else if !ran {
                Err(Stop::Limit("debug"))
            } else {
                Ok(())
            }
        }
        None => Ok(()),
    })
}

/// Report a refused snapshot even when the last native call had no following op.
pub(crate) fn check() -> R<()> {
    SINK.with_borrow(|s| {
        if s.as_ref().is_some_and(|b| b.exhausted.get()) {
            return Err(Stop::Limit("heap"));
        }
        Ok(())
    })
}

/// The capability operation just run was trace entry `index` of `task` (7.6).
pub(crate) fn cap(task: String, index: i128, capability: &str, op: &str) {
    with(|b| {
        if !b.charge(
            1,
            size_of::<CapRead>() + task.len() + capability.len() + op.len(),
        ) {
            return;
        }
        let id = b.db.caps.len() as u32;
        b.db.caps.push(CapRead {
            task,
            index,
            capability: capability.to_owned(),
            op: op.to_owned(),
        });
        if let Some(p) = b.live.iter_mut().rev().find_map(|l| l.pending.as_mut()) {
            p.cap = Some(id);
        }
    });
}

impl Builder {
    fn charge(&self, count: usize, width: usize) -> bool {
        let left = self.retained.get().min(self.available.get());
        let Ok(bytes) = crate::allocation(count, width, left) else {
            self.exhausted.set(true);
            return false;
        };
        if self.exhausted.get() {
            return false;
        }
        self.retained.set(self.retained.get() - bytes);
        self.available.set(self.available.get() - bytes);
        true
    }

    fn snapshot(&self, v: Option<&Value>) -> Option<Value> {
        let Some(v) = v else { return Some(Value::Unit) };
        let left = self.retained.get().min(self.available.get());
        let mut after = left;
        if value_storage::value(v, &mut after, true).is_err() {
            self.exhausted.set(true);
            return None;
        }
        self.charge(left - after, 1).then(|| v.clone())
    }

    fn dep(&self, cur: &[u32], code: &Code, o: Opnd) -> Option<Dep> {
        match o.konst() {
            Some(k) => {
                if !self.charge(1, size_of::<Value>() + 2 * size_of::<usize>()) {
                    return None;
                }
                self.snapshot(Some(&code.consts[k]))
                    .map(|v| Dep::Const(Rc::new(v)))
            }
            None => match cur.get(o.idx()) {
                Some(&d) if d != NONE => Some(Dep::Def(d)),
                _ => None,
            },
        }
    }

    /// Record `d` as a def of frame `live` (whose record frame it takes).
    fn def(&mut self, live: usize, mut d: Def) {
        let id = self.db.defs.len() as u32;
        if let Value::Closure(c) = &d.value {
            self.clos.insert(Rc::as_ptr(c) as usize, id);
        }
        let l = &mut self.live[live];
        if let Some(slot) = l.cur.get_mut(d.reg as usize) {
            *slot = id;
        }
        self.db.frames[l.frame as usize].defs.push(id);
        d.frame = l.frame;
        self.db.defs.push(d);
    }

    /// Take the writes of the innermost frame's last op from the stack.
    fn resolve(&mut self, stack: &[Value]) {
        let top = self.live.len() - 1;
        let Some(p) = self.live[top].pending.take() else {
            return;
        };
        let base = self.live[top].base;
        for (k, &r) in p.writes.iter().enumerate() {
            if !self.charge(1, size_of::<Def>() + size_of::<u32>())
                || !self.charge(p.deps.len(), size_of::<Dep>())
            {
                return;
            }
            let Some(v) = self.snapshot(stack.get(base + r as usize)) else {
                return;
            };
            let cap = if k == 0 { p.cap } else { None };
            self.def(
                top,
                Def {
                    step: p.step,
                    frame: 0,
                    reg: r,
                    value: v,
                    kind: DefKind::Op,
                    deps: p.deps.clone(),
                    cap,
                },
            );
        }
    }

    /// End the innermost frame: a parked one is kept to resume, a returned one gives its
    /// result to the call it returns to.
    fn pop(&mut self) {
        let Some(l) = self.live.pop() else { return };
        if l.pending.as_ref().is_some_and(|p| p.call) {
            self.parked.push(l);
            return;
        }
        if let (Some(r), Some(p)) = (l.ret, self.live.last_mut().and_then(|p| p.pending.as_mut())) {
            p.deps.push(r);
        }
    }

    fn enter(&mut self, f: usize, base: usize, stack: &[Value], clo: Option<&crate::vm::Clo>) {
        if self.exhausted.get() || self.db.steps.len() >= self.max_ops {
            return;
        }
        let Some(code) = self.db.codes.get(f).cloned() else {
            return;
        };
        if !self.charge(1, size_of::<FrameRec>() + size_of::<Live>())
            || !self.charge(code.nregs as usize, size_of::<u32>())
            || !self.charge(
                code.nparams as usize + code.capture_regs.len(),
                size_of::<Def>() + size_of::<u32>(),
            )
        {
            return;
        }
        let call = self.db.steps.len().checked_sub(1).map(|s| s as u32);
        // What each parameter was computed from: the argument the calling op passed when it
        // calls code directly, every argument of the std call that calls a closure.
        let mut args: Vec<Vec<Dep>> = Vec::new();
        if let Some(s) = call {
            let st = self.db.steps[s as usize];
            let caller = &self.db.codes[st.code as usize];
            if let Some(l) = self.live.iter().rev().find(|l| l.frame == st.frame)
                && let Op::Call { site, .. } | Op::Become { site } = caller.ops[st.pc as usize]
            {
                let site = &caller.sites[site as usize];
                args = if matches!(site.callee, Callee::Native | Callee::Extern(_)) {
                    let n = l.pending.as_ref().map_or(0, |p| p.deps.len());
                    let Some(bytes) = n.checked_mul(size_of::<Dep>()) else {
                        self.exhausted.set(true);
                        return;
                    };
                    if !self.charge(code.nparams as usize, bytes + size_of::<Vec<Dep>>()) {
                        return;
                    }
                    let all: Vec<Dep> = l
                        .pending
                        .as_ref()
                        .map(|p| p.deps.clone())
                        .unwrap_or_default();
                    vec![all; code.nparams as usize]
                } else {
                    if !self.charge(site.args.len(), size_of::<Vec<Dep>>() + size_of::<Dep>()) {
                        return;
                    }
                    site.args
                        .iter()
                        .map(|a| {
                            let o = match a {
                                ArgC::Val(o) => *o,
                                ArgC::Inout(r) | ArgC::Let(r) => Opnd::reg(*r),
                                ArgC::Place(p) => Opnd::reg(caller.places[*p as usize].root),
                            };
                            self.dep(&l.cur, caller, o).into_iter().collect()
                        })
                        .collect()
                };
            }
        }
        while self.live.last().is_some_and(|l| l.base >= base) {
            self.pop();
        }
        let parent = self.live.last().map(|l| l.frame);
        let depth = parent.map_or(0, |p| self.db.frames[p as usize].depth + 1);
        let frame = self.db.frames.len() as u32;
        self.db.frames.push(FrameRec {
            code: f as u32,
            parent,
            depth,
            call,
            defs: Vec::new(),
        });
        self.live.push(Live {
            frame,
            base,
            code: f as u32,
            cur: vec![NONE; code.nregs as usize],
            pending: None,
            last_line: 0,
            ret: None,
        });
        let top = self.live.len() - 1;
        let at = call.unwrap_or(self.db.steps.len() as u32);
        for i in 0..code.nparams as usize {
            let deps_len = args.get(i).map_or(0, Vec::len);
            if !self.charge(deps_len, size_of::<Dep>()) {
                return;
            }
            let Some(v) = self.snapshot(stack.get(base + i)) else {
                return;
            };
            let deps = args.get(i).cloned().unwrap_or_default();
            self.def(
                top,
                Def {
                    step: at,
                    frame: 0,
                    reg: i as Reg,
                    value: v,
                    kind: DefKind::Param,
                    deps,
                    cap: None,
                },
            );
        }
        if let Some(c) = clo {
            let from = self
                .clos
                .get(&(c as *const crate::vm::Clo as usize))
                .copied();
            for &r in &code.capture_regs {
                if r < code.nparams {
                    continue;
                }
                if !self.charge(1, size_of::<Dep>()) {
                    return;
                }
                let Some(v) = self.snapshot(stack.get(base + r as usize)) else {
                    return;
                };
                let deps = from.map(Dep::Def).into_iter().collect();
                self.def(
                    top,
                    Def {
                        step: at,
                        frame: 0,
                        reg: r,
                        value: v,
                        kind: DefKind::Capture,
                        deps,
                        cap: None,
                    },
                );
            }
        }
    }

    fn op(&mut self, code: &Code, pc: usize, base: usize, stack: &[Value]) -> bool {
        if self.db.steps.len() >= self.max_ops {
            self.db.truncated = true;
            return false;
        }
        while self.live.last().is_some_and(|l| l.base > base) {
            self.pop();
        }
        if self
            .live
            .last()
            .is_none_or(|l| l.base < base || l.code != code.id)
        {
            // A task resumed a frame it parked in.
            match self
                .parked
                .iter()
                .rposition(|l| l.base == base && l.code == code.id)
            {
                Some(i) => {
                    let l = self.parked.remove(i);
                    self.live.push(l);
                }
                // Code entered by no call the sink saw: a frame of its own.
                None => self.enter(code.id as usize, base, stack, None),
            }
        }
        if self.exhausted.get() || !self.charge(1, size_of::<Step>()) {
            return false;
        }
        self.resolve(stack);
        if self.exhausted.get() {
            return false;
        }
        let step = self.db.steps.len() as u32;
        let top = self.live.len() - 1;
        let line = code.spans[pc].line;
        let hit = line != 0 && line != self.live[top].last_line;
        if line != 0 {
            self.live[top].last_line = line;
        }
        self.db.steps.push(Step {
            frame: self.live[top].frame,
            code: code.id,
            pc: pc as u32,
            hit,
        });
        let op = &code.ops[pc];
        let (mut reads, mut writes) = (
            std::mem::take(&mut self.reads),
            std::mem::take(&mut self.writes),
        );
        reads.clear();
        writes.clear();
        effects::of(code, op, &mut reads, &mut writes);
        let l = &self.live[top];
        match op {
            Op::Ret(o) | Op::Fail(o) | Op::FailShield(o) => {
                let r = self.dep(&l.cur, code, *o);
                self.live[top].ret = r;
            }
            _ if !writes.is_empty() => {
                if !self.charge(reads.len(), size_of::<Dep>())
                    || !self.charge(writes.len(), size_of::<Reg>())
                {
                    return false;
                }
                let deps = reads
                    .iter()
                    .filter_map(|o| self.dep(&l.cur, code, *o))
                    .collect();
                self.live[top].pending = Some(Pending {
                    step,
                    writes: writes.clone(),
                    deps,
                    cap: None,
                    call: matches!(op, Op::Call { .. }),
                });
            }
            _ => {}
        }
        (self.reads, self.writes) = (reads, writes);
        true
    }
}

#[cfg(test)]
#[test]
fn snapshots_share_one_retained_budget_even_for_shared_values() {
    begin(Db::default(), 10, 9);
    let value = Value::Str("hello".into());
    with(|b| {
        assert_eq!(b.snapshot(Some(&value)), Some(value.clone()));
        assert!(b.snapshot(Some(&value)).is_none());
        assert!(b.exhausted.get());
    });
    end(End::Returned);
}
