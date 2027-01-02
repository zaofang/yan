//! The register VM that runs compiled Yan IR.

use std::collections::HashMap;
use std::mem;
use std::rc::Rc;

use crate::bind::{self, Bind};
use crate::compile::*;
use crate::entry;
use crate::mutview::{Elems, Lent, Lists, Root, Step};
use crate::pat_lit::PatLit;
use crate::{
    Frame, Interp, Operand, R, Run, Stop, Value, data, out_of_range, panic, panic_fields,
    panic_with, unsupported,
};

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Clo {
    code: usize,
    pub(crate) captured: Vec<Value>,
    /// How many of `captured` are values; the rest are capability handles.
    values: usize,
    /// The stack slot of each place a capture by reference reaches, in `Code::by_ref` order
    /// (RFC 0121 D3). The closure does not escape (E406), so the place outlives it, and the
    /// place is not otherwise accessed while it lives (E402).
    slots: Vec<usize>,
}

pub(crate) struct Vm<'o> {
    codes: Vec<Rc<Code>>,
    stack: Vec<Value>,
    pub(crate) it: Interp<'o>,
    /// Budgets, with the current depth, the steps taken and the live heap bytes at the
    /// start; none at run time.
    /// The frame whose `par concurrent` tasks are running: only its own calls may park.
    task_base: Option<usize>,
    /// Task indices from the outermost running `par concurrent` to the current task.
    pub(crate) task_path: Vec<usize>,
    /// Nested blocks whose tasks were all parked, so they yielded to their enclosing task,
    /// by that task's path and the block's first entry.
    suspended: HashMap<(Vec<usize>, u32), Suspended>,
    /// Whether every frame from the running task down is a plain call, so a wait may park the
    /// task. A call from a std function (a closure in `map`) is not: its Rust frames cannot
    /// be saved.
    chain: bool,
    /// The called frames of a parking task, innermost first, while the park unwinds.
    unwinding: Vec<Saved>,
    /// Present only at stage 0, where it limits what reflection may see.
    pub(crate) stage0_access: Option<&'o crate::meta::Access<'o>>,
    /// Steps taken and allocations made, counted at run time too, for `cost` counters (R610).
    counts: [u64; 2],
    /// The running `cost` counters, outermost first.
    costs: Vec<Cost>,
    /// The least `deadline` in `costs` of each resource.
    cost_next: [u64; 2],
    /// The coverage sink set on this thread when the VM was made (R303).
    cov: crate::cov::Mode,
    /// The program's variant order, installed on this thread while the VM lives.
    _ranks: crate::order::Installed,
}

/// The resources a `cost` bound limits, by their index in [`Vm::counts`].
const STEPS: usize = 0;
const ALLOC: usize = 1;
const RESOURCE: [&str; 2] = ["steps", "alloc"];

/// A `cost steps <= bound` or `cost alloc <= bound` counter of the frame at `base`: it panics
/// once the count of `resource` passes `deadline`.
struct Cost {
    resource: usize,
    base: usize,
    deadline: u64,
    bound: i128,
    code: Rc<Code>,
    info: u32,
}

/// A called frame that a task parked in, resumed at `pc` once the task runs again.
struct Saved {
    code: Rc<Code>,
    pc: usize,
    base: usize,
    deadline: Option<i128>,
    /// Whether `deadline` is a shield's own instant (R812).
    shielded: bool,
    /// The blocks of `it.cancel` below it that a `shield` open in the frame holds.
    floor: usize,
    /// The innermost cancel scope open in the frame.
    scope: u64,
    /// The `dyn` type its `inout` receiver goes back into when the call returns (R1004).
    rebox: Option<Rc<str>>,
}

struct Task {
    pc: usize,
    done: bool,
    park: Option<(bool, usize)>,
    /// The reading a parked `select` wakes at on a timer arm.
    timer: Option<i128>,
    seen: Option<u64>,
    /// The PCT priority (R999); unused without a `pct` handler.
    prio: i64,
    /// Frames called from the task's own, outermost first, with their stack from `height` up.
    chain: Vec<Saved>,
    seg: Vec<Value>,
    height: usize,
    /// The innermost cancel scope open in the task's own frame.
    scope: u64,
    /// The output the task's plain `par` blocks hold (R1515).
    hold: yan_rt::held::Hold,
}

impl Task {
    /// Whether a shield of the task holds the cancellation of the block at `level` (R811).
    fn holds(&self, level: usize) -> bool {
        !self.done && self.chain.iter().any(|s| s.floor >= level)
    }
}

/// A `par concurrent` block that yielded mid-run.
struct Suspended {
    tasks: Vec<Task>,
    first: Option<Result<Value, Value>>,
    /// Per task index: the failure it left the block with, if any.
    failed: Vec<Option<Value>>,
    cancel: bool,
    /// The block's `std.scope` id.
    scope: u64,
}

/// How a `par concurrent` block stopped.
enum Flow {
    Done,
    Exit(Result<Value, Value>),
    /// Every task is parked: the enclosing task parks too and runs the block again.
    Yield,
}

/// The type name a value's `impl` is keyed by, where the value tells it.
fn type_key(v: &Value) -> Option<&str> {
    Some(match v {
        Value::Data { name, .. } => name,
        Value::Int(_) => "i64",
        Value::Float(_) => "f64",
        Value::F32(_) => "f32",
        Value::U128(_) => "u128",
        Value::Bool(_) => "bool",
        Value::Str(_) => "Str",
        Value::Char(_) => "char",
        _ => return None,
    })
}

/// `v.clone()`, inline for scalars.
#[inline(always)]
fn dup(v: &Value) -> Value {
    match v {
        Value::Int(n) => Value::Int(*n),
        Value::Bool(b) => Value::Bool(*b),
        Value::Float(f) => Value::Float(*f),
        Value::Unit => Value::Unit,
        v => v.clone(),
    }
}

/// Whether `v` is a scalar, whose copy costs what a move does.
#[inline(always)]
fn is_scalar(v: &Value) -> bool {
    matches!(
        v,
        Value::Int(_) | Value::Bool(_) | Value::Float(_) | Value::Unit
    )
}

/// `stack.truncate(len)`, skipping drop glue for scalars.
#[inline(always)]
fn release(stack: &mut Vec<Value>, len: usize) {
    while stack.len() > len {
        match stack.pop() {
            Some(v @ (Value::Int(_) | Value::Bool(_) | Value::Float(_) | Value::Unit)) => {
                mem::forget(v)
            }
            v => drop(v),
        }
    }
}

/// A scalar op result, written into a register without drop glue when it held a scalar.
enum Scalar {
    I(i128),
    F(f64),
    B(bool),
}

#[inline(always)]
fn set(slot: &mut Value, v: Scalar) {
    match (&mut *slot, v) {
        (Value::Int(x), Scalar::I(y)) => *x = y,
        (Value::Bool(x), Scalar::B(y)) => *x = y,
        (Value::Float(x), Scalar::F(y)) => *x = y,
        (_, Scalar::I(y)) => *slot = Value::Int(y),
        (_, Scalar::B(y)) => *slot = Value::Bool(y),
        (_, Scalar::F(y)) => *slot = Value::Float(y),
    }
}

fn checked(v: Option<i128>, ty: u8) -> Result<Scalar, &'static str> {
    let (lo, hi) = INT_RANGES[ty as usize];
    match v {
        Some(v) if (lo..=hi).contains(&v) => Ok(Scalar::I(v)),
        _ => Err("overflow"),
    }
}

#[inline(always)]
fn int_op(op: IntOp, ty: u8, a: i128, b: i128) -> Result<Scalar, &'static str> {
    Ok(match op {
        IntOp::Add => return checked(a.checked_add(b), ty),
        IntOp::Sub => return checked(a.checked_sub(b), ty),
        IntOp::Mul => return checked(a.checked_mul(b), ty),
        IntOp::FloorDiv | IntOp::Mod if b == 0 => return Err("div_zero"),
        // i128 division is a libcall; i64 operands take the hardware path.
        IntOp::FloorDiv | IntOp::Mod
            if let (Ok(x), Ok(y)) = (i64::try_from(a), i64::try_from(b))
                && let Some(r) = x.checked_rem_euclid(y) =>
        {
            let v = if matches!(op, IntOp::Mod) {
                i128::from(if r != 0 && y < 0 { r + y } else { r })
            } else {
                i128::from(x.div_euclid(y)) - i128::from(r != 0 && y < 0)
            };
            return checked(Some(v), ty);
        }
        IntOp::FloorDiv => return checked(yan_rt::num::floor_div(a, b), ty),
        IntOp::Mod => return checked(Some(yan_rt::num::floor_mod(a, b)), ty),
        IntOp::Div => Scalar::F(yan_rt::num::div_i128(a, b)),
        IntOp::And => Scalar::I(a & b),
        IntOp::Or => Scalar::I(a | b),
        IntOp::Xor => Scalar::I(a ^ b),
        IntOp::Cmp(c) => Scalar::B(cmp(c, &a, &b)),
    })
}

fn int_panic<T>(kind: &str, op: IntOp, ty: u8, a: i128, b: i128) -> R<T> {
    use yan_rt::panic_text::{self as text, Arith};
    let ty = INT_TYS[ty as usize];
    let op = match op {
        IntOp::Add => Arith::Add,
        IntOp::Sub => Arith::Sub,
        IntOp::Mul => Arith::Mul,
        IntOp::FloorDiv => Arith::FloorDiv,
        _ => Arith::Mod,
    };
    match kind {
        "overflow" => panic_fields(
            kind,
            text::overflow(op, a, b, ty),
            vec![
                ("type", Operand::Type(ty.into())),
                ("left", Operand::Int(a)),
                ("right", Operand::Int(b)),
            ],
        ),
        _ => panic_fields(
            kind,
            text::div_zero(op, a),
            vec![("dividend", Operand::Int(a)), ("divisor", Operand::Int(b))],
        ),
    }
}

fn cmp<T: PartialOrd>(c: Cmp, a: &T, b: &T) -> bool {
    match c {
        Cmp::Eq => a == b,
        Cmp::Ne => a != b,
        Cmp::Lt => a < b,
        Cmp::Le => a <= b,
        Cmp::Gt => a > b,
        Cmp::Ge => a >= b,
    }
}

fn float_op(op: FloatOp, a: f64, b: f64) -> Scalar {
    match op {
        FloatOp::Add => Scalar::F(yan_rt::nan::add(a, b)),
        FloatOp::Sub => Scalar::F(yan_rt::nan::sub(a, b)),
        FloatOp::Mul => Scalar::F(yan_rt::nan::mul(a, b)),
        FloatOp::Div => Scalar::F(yan_rt::nan::div(a, b)),
        // The IEEE 754 5.11 predicates (7.7, RFC 0169 D1).
        FloatOp::Cmp(c) => Scalar::B(cmp(c, &a, &b)),
    }
}

pub(crate) fn field<'v>(v: &'v Value, f: &str) -> Option<&'v Value> {
    match v {
        Value::Data { fields, .. } => fields.iter().find(|(n, _)| n == f).map(|(_, v)| v),
        Value::Tuple(xs) => f
            .strip_prefix('_')
            .and_then(|i| i.parse::<usize>().ok())
            .and_then(|i| xs.get(i)),
        _ => None,
    }
}

pub(crate) fn field_mut<'v>(v: &'v mut Value, f: &str) -> Option<&'v mut Value> {
    match v {
        Value::Data { fields, .. } => fields.iter_mut().find(|(n, _)| **n == *f).map(|(_, v)| v),
        Value::Tuple(xs) => (f.strip_prefix('_'))
            .and_then(|i| i.parse::<usize>().ok())
            .and_then(|i| xs.get_mut(i)),
        _ => None,
    }
}

fn matches(p: &CPat, v: &Value) -> bool {
    match (p, v) {
        (CPat::Wild | CPat::Bind(_), _) => true,
        (CPat::Variant(n), Value::Data { name, .. }) => name == n,
        // A literal and a range's bounds meet a value at its type (R1558): an integer literal at
        // a float type is that float where exact (R656), and tests IEEE 754 equality as a float
        // literal does, so `0` matches `-0.0` and nothing matches a NaN (#4549); a float
        // literal at `f32` is its decimal value rounded once to binary32 (#4559).
        (CPat::Lit(l), v) => l.is(v),
        (CPat::Range(r), v) => PatLit::in_range(&r.0, &r.1, v),
        (CPat::Or(ps), v) => ps.iter().any(|p| matches(p, v)),
        (CPat::Tuple(ps), Value::Tuple(xs)) => {
            ps.len() == xs.len() && ps.iter().zip(xs).all(|(p, x)| matches(p, x))
        }
        (
            CPat::Ctor {
                name: n,
                fields: pf,
            },
            Value::Data { name, fields },
        ) => {
            n == name
                && pf.as_ref().is_none_or(|ps| {
                    ps.iter()
                        .all(|(n, p)| fields.iter().any(|(m, x)| m == n && matches(p, x)))
                })
        }
        (CPat::Slice { elems, rest }, Value::List(xs)) => {
            let fits = if rest.is_some() {
                xs.len() >= elems.len()
            } else {
                xs.len() == elems.len()
            };
            fits && elems.iter().zip(xs).all(|(p, x)| matches(p, x))
        }
        _ => false,
    }
}

/// The bindings of `p`, which matched `v`, in binding order.
fn bindings(p: &CPat, v: &Value, out: &mut Vec<(Reg, Value)>) {
    match (p, v) {
        (CPat::Bind(r), _) => out.push((*r, dup(v))),
        (CPat::Tuple(ps), Value::Tuple(xs)) => {
            for (p, x) in ps.iter().zip(xs) {
                bindings(p, x, out);
            }
        }
        (
            CPat::Ctor {
                fields: Some(ps), ..
            },
            Value::Data { fields, .. },
        ) => {
            for (n, p) in ps {
                if let Some((_, x)) = fields.iter().find(|(m, _)| m == n) {
                    bindings(p, x, out);
                }
            }
        }
        (CPat::Or(ps), v) => {
            if let Some(p) = ps.iter().find(|p| matches(p, v)) {
                bindings(p, v, out);
            }
        }
        (CPat::Slice { elems, rest }, Value::List(xs)) => {
            for (p, x) in elems.iter().zip(xs) {
                bindings(p, x, out);
            }
            if let Some(Some(r)) = rest {
                out.push((*r, Value::List(xs[elems.len()..].to_vec())));
            }
        }
        _ => {}
    }
}

enum Target {
    Code(usize, Option<Rc<Clo>>),
    Native,
    Extern(Rc<yan_mir::ffi::ExternFn>),
}

impl<'o> Vm<'o> {
    pub(crate) fn new(p: Program, it: Interp<'o>) -> Self {
        if crate::cov::mode() == crate::cov::Mode::Profile {
            crate::prof::register(&p.codes);
        }
        let cov = crate::cov::mode();
        if cov == crate::cov::Mode::Exact {
            crate::cov::register(&p.codes);
        } else if cov == crate::cov::Mode::Debug {
            crate::debug::sink::register(&p.codes);
        }
        Vm {
            codes: p.codes,
            stack: Vec::with_capacity(1 << 12),
            it,
            task_base: None,
            task_path: Vec::new(),
            suspended: HashMap::new(),
            chain: false,
            unwinding: Vec::new(),
            stage0_access: None,
            counts: [0; 2],
            costs: Vec::new(),
            cost_next: [u64::MAX; 2],
            cov,
            _ranks: crate::order::install(p.ranks),
        }
    }

    pub(crate) fn limit(&mut self, l: crate::Limits) {
        self.it.limits = Some((l, 0, 0, yan_rt::heap::live()));
    }

    /// The live heap bytes when [`Vm::limit`] set the budget, after the VM itself was made.
    pub(crate) fn heap_base(&self) -> Option<usize> {
        self.it.limits.map(|(.., base)| base)
    }

    pub(crate) fn host_deadline(&self) -> Option<std::time::Instant> {
        self.it.limits.and_then(|(l, _, _, _)| l.deadline)
    }

    pub(crate) fn steps(&self) -> u64 {
        self.it.limits.map_or(0, |(_, _, s, _)| s)
    }

    /// Check bulk native allocations before they happen; the usual tick only sees live
    /// allocations after an instruction has returned. Repetition checks its own size in the
    /// binding (`prelude`, #3186).
    fn check_allocation(&self, id: yan_std::registry::Id, args: &[Value]) -> R<()> {
        use yan_std::registry::id::*;
        if self.it.limits.is_none() {
            return Ok(());
        }
        let mut left = self.it.remaining_heap();
        match (id, args) {
            (STD_TEXT_CONCAT, [Value::Str(x), Value::Str(y)]) => {
                crate::prelude::text_allocation(x.len().saturating_add(y.len()), 1, left)?;
            }
            (STD_LIST_CONCAT, [Value::List(x), Value::List(y)]) => {
                crate::value_storage::slice(x, &mut left)?;
                crate::value_storage::slice(y, &mut left)?;
            }
            (STD_LIST_APPEND | STD_LIST_INSERT, [Value::List(xs), ..])
                if xs.len() == xs.capacity() =>
            {
                crate::allocation(xs.len().saturating_mul(2).max(4), size_of::<Value>(), left)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// One step against the budgets; the clock is read every 4096 steps.
    fn tick(&mut self) -> R<()> {
        self.count(STEPS, 1)?;
        self.it.budget_step()
    }

    /// Adds `n` to the count of `resource`, panicking past the tightest `cost` bound on it.
    fn count(&mut self, resource: usize, n: u64) -> R<()> {
        self.counts[resource] += n;
        if self.counts[resource] > self.cost_next[resource] {
            let c = self
                .costs
                .iter()
                .filter(|c| c.resource == resource)
                .min_by_key(|c| c.deadline)
                .expect("a counter");
            return cost_panic(c);
        }
        Ok(())
    }

    fn counting_allocs(&self) -> bool {
        self.cost_next[ALLOC] != u64::MAX
    }

    /// The allocations of a std call (R610): one when it returns a fresh heap value, and one for
    /// each `inout` collection it grew, from the sizes they had before the call.
    fn count_allocs(
        &mut self,
        s: &Site,
        new_base: usize,
        before: &[Option<usize>],
        r: &Result<Value, Value>,
    ) -> R<()> {
        let fresh = matches!(r, Ok(v) if heap(v));
        let grown = s
            .args
            .iter()
            .enumerate()
            .zip(before)
            .filter(|((i, a), b)| {
                matches!(a, ArgC::Inout(_)) && size(&self.stack[new_base + i]) > **b
            })
            .count();
        self.count(ALLOC, u64::from(fresh) + grown as u64)
    }

    fn inout_sizes(&self, s: &Site, new_base: usize) -> Vec<Option<usize>> {
        (0..s.args.len())
            .map(|i| size(&self.stack[new_base + i]))
            .collect()
    }

    /// Call code `f` with `args`. The outcome, plus the final values of the parameters.
    pub(crate) fn call(
        &mut self,
        f: usize,
        args: Vec<Value>,
    ) -> R<(Result<Value, Value>, Vec<Value>)> {
        let base = self.stack.len();
        let n = args.len();
        self.stack.extend(args);
        self.enter(f, None, base, n);
        let chain = mem::replace(&mut self.chain, false);
        let r = self.exec(f, base);
        self.chain = chain;
        let r = r?;
        let finals = self.stack.drain(base..).take(n).collect();
        Ok((r, finals))
    }

    /// Call a std function bound to the VM on the arguments at `base`, taken off the stack so
    /// the closures it calls run on it.
    fn native_vm<T>(
        &mut self,
        base: usize,
        f: impl FnOnce(&mut Self, &mut [Value]) -> R<T>,
    ) -> R<T> {
        let mut args: Vec<Value> = self.stack[base..].iter_mut().map(mem::take).collect();
        let chain = mem::replace(&mut self.chain, false);
        let r = f(self, &mut args);
        self.chain = chain;
        let r = r?;
        for (i, v) in args.into_iter().enumerate() {
            self.stack[base + i] = v;
        }
        Ok(r)
    }

    /// Call closure `c` from a std function. `Err` is the closure's failure, which the std
    /// function returns as its own: a closure argument is fail-transparent (4.6, R1173).
    pub(crate) fn apply(&mut self, c: &Rc<Clo>, args: Vec<Value>) -> R<Result<Value, Value>> {
        let base = self.stack.len();
        let n = args.len();
        self.stack.extend(args);
        self.enter(c.code, Some(c), base, n);
        let chain = mem::replace(&mut self.chain, false);
        let r = self.exec(c.code, base);
        self.chain = chain;
        let r = r?;
        release(&mut self.stack, base);
        Ok(r)
    }

    /// [`Vm::apply`] for a closure that outlives the call that took it (an actor message, a
    /// supervisor's start, a `Lazy` initializer): only a non-escaping closure may fail (4.6),
    /// so a failure here is refused by name.
    /// Run function `f` on `args` to its end, as [`Vm::apply`] runs a closure; a failure is
    /// refused by name, as [`Vm::apply_stored`] refuses one.
    pub(crate) fn run_code(&mut self, f: usize, args: Vec<Value>, what: &str) -> R<Value> {
        let base = self.stack.len();
        let n = args.len();
        self.stack.extend(args);
        self.enter(f, None, base, n);
        let chain = mem::replace(&mut self.chain, false);
        let r = self.exec(f, base);
        self.chain = chain;
        let r = r?;
        release(&mut self.stack, base);
        match r {
            Ok(v) => Ok(v),
            Err(_) => unsupported(format!("a failure of {what}")),
        }
    }

    pub(crate) fn apply_stored(&mut self, c: &Rc<Clo>, args: Vec<Value>, what: &str) -> R<Value> {
        match self.apply(c, args)? {
            Ok(v) => Ok(v),
            Err(_) => unsupported(format!("a failure of {what}")),
        }
    }

    /// Lay out the frame at `base`, whose first `nargs` slots hold the arguments: every call,
    /// a tail call too, starts here.
    fn enter(&mut self, f: usize, clo: Option<&Clo>, base: usize, nargs: usize) {
        if self.cov != crate::cov::Mode::Off {
            return self.enter_hooked(f, clo, base, nargs);
        }
        self.lay_out(f, clo, base, nargs);
    }

    /// `enter` under a coverage or debug sink, which see the call.
    #[cold]
    #[inline(never)]
    fn enter_hooked(&mut self, f: usize, clo: Option<&Clo>, base: usize, nargs: usize) {
        if self.cov == crate::cov::Mode::Exact {
            crate::cov::call(f as u32);
        }
        self.lay_out(f, clo, base, nargs);
        if self.cov == crate::cov::Mode::Debug {
            crate::debug::sink::enter(f, base, &self.stack, clo, self.it.remaining_heap());
        }
    }

    #[inline(always)]
    fn lay_out(&mut self, f: usize, clo: Option<&Clo>, base: usize, nargs: usize) {
        let code = &self.codes[f];
        let np = code.nparams as usize;
        release(&mut self.stack, base + nargs.min(np));
        self.stack
            .resize_with(base + code.nregs as usize, || Value::Unit);
        if let Some(c) = clo {
            for (r, v) in code.capture_regs.iter().zip(&c.captured) {
                // A parameter of the same name wins over the capture.
                if (*r as usize) >= nargs.min(np) {
                    self.stack[base + *r as usize] = v.clone();
                }
            }
            // A capture by reference moves the place's value in for the call; the frame's
            // end hands it back (`hand_back`).
            for (&(r, at_reg), &at) in code.by_ref.iter().zip(&c.slots) {
                if (r as usize) >= nargs.min(np) {
                    self.stack[base + r as usize] = mem::take(&mut self.stack[at]);
                    self.stack[base + at_reg as usize] = Value::Int(at as i128);
                }
            }
        }
    }

    /// Write each capture by reference of the frame at `base` back to its place, however the
    /// frame ends: a call of the closure reads and writes the place itself, and a failing call
    /// leaves it the value the body last gave it (RFC 0121 D3, R765).
    #[inline(never)]
    fn hand_back(&mut self, code: &Code, base: usize) {
        for &(r, at_reg) in &code.by_ref {
            let Some(slot) = self.stack.get_mut(base + at_reg as usize) else {
                continue;
            };
            let Value::Int(at) = mem::take(slot) else {
                continue;
            };
            let v = mem::take(&mut self.stack[base + r as usize]);
            self.stack[at as usize] = v;
        }
    }

    /// Run the branches at `entries` of `code` as cooperative tasks over the frame at `base`.
    /// A task that parks yields to the lowest-index task that can progress. The first task to
    /// fail or return cancels the rest, which run on to fail their waits with `Cancelled`, and
    /// the block ends with its outcome (R390, R394, 9.4).
    fn run_tasks(&mut self, code: &mut Rc<Code>, base: usize, entries: &[u32]) -> R<Flow> {
        let key = (self.task_path.clone(), entries[0]);
        let (mut tasks, mut first, mut failed, cancel, scope) = match self.suspended.remove(&key) {
            Some(s) => (s.tasks, s.first, s.failed, s.cancel, s.scope),
            None => {
                let scope = self.it.scopes.open(self.it.scope, false);
                let prios = match crate::explore::priorities(entries.len()) {
                    Some(p) => p,
                    None => match self.it.pct.as_mut() {
                        Some(p) => p.priorities(entries.len()),
                        None => vec![0; entries.len()],
                    },
                };
                (
                    entries
                        .iter()
                        .zip(prios)
                        .map(|(e, prio)| Task {
                            pc: *e as usize,
                            done: false,
                            park: None,
                            timer: None,
                            seen: None,
                            prio,
                            chain: Vec::new(),
                            seg: Vec::new(),
                            height: 0,
                            scope,
                            hold: Default::default(),
                        })
                        .collect(),
                    None,
                    vec![None; entries.len()],
                    false,
                    scope,
                )
            }
        };
        let outer = self.task_base.replace(base);
        // Only the outermost block forces a deadlock (R396); a nested one yields to its task.
        // So does one in a function that the task called, unless a native frame is in between,
        // whose state no park keeps.
        let can_yield = outer.is_some() && self.chain && !self.it.force;
        self.it.in_par += 1;
        self.it.cancel.push(cancel);
        let outer_scope = self.it.scope;
        let mut yielded = false;
        // The task that ran last, the default choice of schedule exploration (R304).
        let mut last = None;
        let out = loop {
            if let Err(e) = self
                .it
                .check_host_time()
                .and_then(|()| self.it.check_heap())
            {
                break Err(e);
            }
            let progress = self.it.progress;
            let cancelled = self.it.cancel.iter().any(|c| *c);
            // A task holding this block's cancellation in a shield is not run for it (R811).
            let level = self.it.cancel.len();
            let runnable: Vec<bool> = tasks
                .iter()
                .enumerate()
                .map(|(i, t)| {
                    let held = cancelled && (t.holds(level) || self.nested_holds(i, level));
                    let wakes_for_cancel = cancelled
                        && !held
                        && !matches!(t.park, Some((false, key)) if super::sync::is_mutex_wait(key));
                    !t.done && (wakes_for_cancel || t.seen.is_none_or(|s| s != progress))
                })
                .collect();
            let explored = crate::explore::active();
            let next = if explored || self.it.pct.is_some() {
                let mut prios: Vec<i64> = tasks.iter().map(|t| t.prio).collect();
                let i = match self.it.pct.as_mut() {
                    // Schedule exploration (R304) overrides a scheduler the test binds.
                    _ if explored => crate::explore::pick(&mut prios, &runnable, last).flatten(),
                    Some(p) => p.pick(&mut prios, &runnable),
                    None => unreachable!("checked above"),
                };
                for (t, q) in tasks.iter_mut().zip(prios) {
                    t.prio = q;
                }
                i
            } else {
                runnable.iter().position(|r| *r)
            };
            // No task can progress: an idle actor runs a queued message, as an actor task would
            // (RFC 0056 D4), and the parked tasks retry.
            if next.is_none() && super::sync::run_idle(self)? {
                continue;
            }
            let (i, forced) = match next {
                Some(i) => (i, false),
                None => match tasks.iter().position(|t| !t.done) {
                    Some(_) if can_yield => {
                        yielded = true;
                        break Ok(None);
                    }
                    // A timer is the only thing that can end the wait: the earliest one fires.
                    Some(first) => match self.woken(&tasks, first) {
                        Ok(i) => (i, true),
                        Err(e) => break Err(e),
                    },
                    None => {
                        // R394: the lowest-index failure that is not `Cancelled` or `SessionClosed` wins.
                        let lowest = failed.iter().flatten().find(|v| !is_cancelled(v));
                        break Ok(match lowest {
                            Some(v) => Some(Err(v.clone())),
                            None => first.take(),
                        });
                    }
                },
            };
            // Check work the ordinary call/loop meter cannot see: a cancellation wake
            // retrying a parked native operation without progress.
            if cancelled
                && tasks[i].seen == Some(progress)
                && let Err(e) = self.it.budget_step()
            {
                break Err(e);
            }
            self.it.force = forced;
            self.it.park = None;
            self.it.task_done = false;
            if explored {
                crate::explore::resuming(tasks[i].park.is_some());
            }
            last = Some(i);
            let mut pc = tasks[i].pc;
            let chain = mem::take(&mut tasks[i].chain);
            let height = if chain.is_empty() {
                self.stack.len()
            } else {
                debug_assert_eq!(self.stack.len(), tasks[i].height);
                self.stack.append(&mut tasks[i].seg);
                tasks[i].height
            };
            self.unwinding.clear();
            self.task_path.push(i);
            self.it.waits.task.push(i);
            if self.cov == crate::cov::Mode::Profile {
                crate::prof::task_enter(self.counts[STEPS], &self.task_path);
            }
            let prev_chain = mem::replace(&mut self.chain, true);
            self.it.scope = tasks[i].scope;
            crate::hold::enter_task(&mut self.it, mem::take(&mut tasks[i].hold));
            let r = self.resume_into(code, &mut pc, base, &chain);
            tasks[i].hold = crate::hold::leave_task(&mut self.it);
            tasks[i].scope = mem::replace(&mut self.it.scope, outer_scope);
            self.chain = prev_chain;
            if self.cov == crate::cov::Mode::Profile {
                crate::prof::task_leave(self.counts[STEPS]);
            }
            self.task_path.pop();
            self.it.waits.task.pop();
            self.it.force = false;
            let t = &mut tasks[i];
            let prev = t.park.take();
            let r = match r {
                Ok(r) => r,
                Err(e) => break Err(e),
            };
            t.timer = self.it.park_timer.take();
            if let Some(now) = self.it.park.take() {
                if !self.unwinding.is_empty() {
                    // Parked in a called function: keep its frames and stack for the next run.
                    t.chain = self.unwinding.drain(..).rev().collect();
                    t.seg = self.stack.split_off(height);
                    t.height = height;
                }
                // A task that yielded at a scheduling point (R304) stays runnable, and its
                // yield is no progress another task waits on.
                let yielded = now == (false, crate::explore::YIELD_KEY);
                if prev != Some(now) {
                    let was_recv = matches!(prev, Some((true, _)));
                    if let Some((true, c)) = prev
                        && let Some(k) = self.it.waiting_recv.iter().position(|w| *w == c)
                    {
                        self.it.waiting_recv.swap_remove(k);
                    }
                    if now.0 {
                        self.it.waiting_recv.push(now.1);
                    }
                    if !yielded || was_recv {
                        self.it.progress += 1;
                    }
                }
                t.pc = pc;
                t.park = Some(now);
                t.seen = (!yielded).then_some(self.it.progress);
                continue;
            }
            if let Some((true, c)) = prev
                && let Some(k) = self.it.waiting_recv.iter().position(|w| *w == c)
            {
                self.it.waiting_recv.swap_remove(k);
                self.it.progress += 1;
            }
            t.done = true;
            if let Err(e) = crate::hold::finish_task(&mut self.it, mem::take(&mut t.hold), false) {
                break Err(e);
            }
            if !self.it.task_done
                && let Err(v) = &r
            {
                failed[i] = Some(v.clone());
            }
            if !self.it.task_done && first.is_none() {
                first = Some(r);
                *self.it.cancel.last_mut().expect("this block") = true;
            }
        };
        let cancel = self.it.cancel.pop().expect("this block");
        self.task_base = outer;
        self.it.in_par -= 1;
        if yielded {
            // The parked tasks stay registered as waiting receivers.
            self.suspended.insert(
                key,
                Suspended {
                    tasks,
                    first,
                    failed,
                    cancel,
                    scope,
                },
            );
            self.it.park = Some((false, usize::MAX));
            return Ok(Flow::Yield);
        }
        // A task that left the function may have left scopes open.
        for t in &tasks {
            self.it.scopes.close_to(t.scope, scope);
        }
        self.it.scopes.close(scope);
        for t in &tasks {
            if let Some((true, c)) = t.park
                && let Some(k) = self.it.waiting_recv.iter().position(|w| *w == c)
            {
                self.it.waiting_recv.swap_remove(k);
            }
        }
        if self.it.in_par == 0 {
            self.suspended.clear();
        }
        // A run that stops writes what its tasks held, unless it overflowed (R1515).
        if out.is_err() {
            let overflowed = crate::hold::overflowed(&out);
            for t in &mut tasks {
                crate::hold::finish_task(&mut self.it, mem::take(&mut t.hold), overflowed)?;
            }
        }
        Ok(match out? {
            Some(r) => Flow::Exit(r),
            None => Flow::Done,
        })
    }

    /// Whether task `i` of the block being run has a block of its own, suspended, in which a task
    /// holds the cancellation of the block at `level` in a shield.
    fn nested_holds(&self, i: usize, level: usize) -> bool {
        self.suspended.iter().any(|((path, _), s)| {
            let under = path.strip_prefix(self.task_path.as_slice());
            under.is_some_and(|p| p.first() == Some(&i)) && s.tasks.iter().any(|t| t.holds(level))
        })
    }

    /// The task to run when every one is parked: that of the earliest timer, the only thing that
    /// can end a wait, or `first` when no task has one. The clock orders the timers, so a trace
    /// file holds the choice (R342).
    fn woken(&mut self, tasks: &[Task], first: usize) -> R<usize> {
        use yan_rt::waits;
        let timed = || {
            let live = tasks.iter().enumerate().filter(|(_, t)| !t.done);
            live.filter_map(|(i, t)| Some((t.timer?, i)))
        };
        let earliest = timed().min_by_key(|(at, _)| *at).map_or(first, |(_, i)| i);
        if timed().count() < 2 {
            return Ok(earliest);
        }
        if !self.it.replaying() {
            self.it
                .ended(waits::Op::Wake, waits::End::At(earliest as i64))?;
            return Ok(earliest);
        }
        let end = self.it.taken(waits::Op::Wake, None)?;
        let recorded = timed().find(|(_, i)| end == Some(waits::End::At(*i as i64)));
        self.it.must_take(waits::Op::Wake, recorded.map(|(_, i)| i))
    }

    fn val<'a>(&'a self, code: &'a Code, base: usize, o: Opnd) -> &'a Value {
        match o.konst() {
            Some(k) => &code.consts[k],
            None => &self.stack[base + o.idx()],
        }
    }

    fn exec(&mut self, f: usize, base: usize) -> R<Result<Value, Value>> {
        // The call that would run past the host stack panics `stack` (RFC 0210 D3); the
        // caller's frame names the call.
        if yan_rt::stack_guard::near_end() {
            return crate::panic(yan_rt::stack_guard::KIND);
        }
        let mut code = self.codes[f].clone();
        let (deadline, shielded, floor) =
            (self.it.deadline, self.it.shielded, self.it.shield_floor);
        let scope = self.it.scope;
        self.run_framed(&mut code, 0, base, (deadline, shielded, scope), floor, &[])
    }

    /// Run a called frame from `pc`, with the frames it had called when it parked in `callee`
    /// (outermost first). A park leaves the frame in `unwinding`.
    fn run_framed(
        &mut self,
        code: &mut Rc<Code>,
        mut pc: usize,
        base: usize,
        (deadline, shielded, scope): (Option<i128>, bool, u64),
        floor: usize,
        callee: &[Saved],
    ) -> R<Result<Value, Value>> {
        // A deadline scope ends with its function, however that returns.
        let outer_scope = mem::replace(&mut self.it.scope, scope);
        let outer = mem::replace(&mut self.it.deadline, deadline);
        let outer_shielded = mem::replace(&mut self.it.shielded, shielded);
        let outer_floor = mem::replace(&mut self.it.shield_floor, floor);
        let mut r = self.resume_into(code, &mut pc, base, callee);
        let inner_floor = mem::replace(&mut self.it.shield_floor, outer_floor);
        let inner = mem::replace(&mut self.it.deadline, outer);
        let inner_shielded = mem::replace(&mut self.it.shielded, outer_shielded);
        let inner_scope = mem::replace(&mut self.it.scope, outer_scope);
        if self.it.park.is_none() {
            self.it.scopes.close_to(inner_scope, outer_scope);
        }
        // So do its `with supervisor` scopes, unless the frame parked to resume later.
        if self.it.park.is_none() {
            crate::supervise::end_frame(&mut self.it, base);
            // And its plain `par` blocks: what they hold is written, unless it overflowed.
            if let Err(e) = crate::hold::end_frame(&mut self.it, base, &r)
                && r.is_ok()
            {
                r = Err(e);
            }
            if !code.by_ref.is_empty() {
                self.hand_back(code, base);
            }
        }
        // So does its `cost` counter.
        if self.costs.last().is_some_and(|c| c.base >= base) {
            self.costs.retain(|c| c.base < base);
            for (k, next) in self.cost_next.iter_mut().enumerate() {
                *next = self
                    .costs
                    .iter()
                    .filter(|c| c.resource == k)
                    .map(|c| c.deadline)
                    .min()
                    .unwrap_or(u64::MAX);
            }
        }
        if self.it.park.is_some() {
            self.unwinding.push(Saved {
                code: code.clone(),
                pc,
                base,
                deadline: inner,
                shielded: inner_shielded,
                floor: inner_floor,
                scope: inner_scope,
                rebox: None,
            });
        }
        match r {
            Err(Stop::Panic(mut p)) => {
                p.trace.push(Frame {
                    item: code.name.clone(),
                    at: code.spans[pc - 1],
                });
                Err(Stop::Panic(p))
            }
            r => r,
        }
    }

    /// Run `code` from `pc`, first finishing the call at `pc - 1` that `callee` was parked in.
    fn resume_into(
        &mut self,
        code: &mut Rc<Code>,
        pc: &mut usize,
        base: usize,
        callee: &[Saved],
    ) -> R<Result<Value, Value>> {
        let Some((c, rest)) = callee.split_first() else {
            return self.exec_from(code, pc, base);
        };
        if self.cov == crate::cov::Mode::Profile {
            // The frame is on the profile's stack while its parked callees finish.
            crate::prof::resume(code.id, self.counts[STEPS]);
            let r = self.resume_parked(code, pc, base, c, rest);
            crate::prof::leave(self.counts[STEPS]);
            return r;
        }
        self.resume_parked(code, pc, base, c, rest)
    }

    /// `resume_into` with a parked callee `c`, which had called `rest`.
    fn resume_parked(
        &mut self,
        code: &mut Rc<Code>,
        pc: &mut usize,
        base: usize,
        c: &Saved,
        rest: &[Saved],
    ) -> R<Result<Value, Value>> {
        if let Some((_, depth, ..)) = &mut self.it.limits {
            *depth += 1;
        }
        let mut cc = c.code.clone();
        let r = self.run_framed(
            &mut cc,
            c.pc,
            c.base,
            (c.deadline, c.shielded, c.scope),
            c.floor,
            rest,
        )?;
        if self.it.park.is_some() {
            if let Some((_, depth, ..)) = &mut self.it.limits {
                *depth -= 1;
            }
            self.park_rebox(c.rebox.clone());
            return Ok(Ok(Value::Unit));
        }
        let Op::Call { site, dst } = code.ops[*pc - 1] else {
            unreachable!("a parked callee is called by a call op");
        };
        let s = &code.sites[site as usize];
        // A park gave every lent argument back (`call_site`), so none is lent here.
        let r = self.finish_code_call(base, s, c.base, r, c.rebox.clone());
        if let Some(ret) = self.call_outcome(base, s, dst, r)? {
            return Ok(ret);
        }
        self.exec_from(code, pc, base)
    }

    /// Runs `code` from `pc`, leaving both at the op that stopped it.
    fn exec_from(
        &mut self,
        code: &mut Rc<Code>,
        pc: &mut usize,
        base: usize,
    ) -> R<Result<Value, Value>> {
        if self.cov == crate::cov::Mode::Off {
            self.exec_ops::<false>(code, pc, base)
        } else if self.cov == crate::cov::Mode::Profile {
            self.exec_profiled(code, pc, base)
        } else {
            self.exec_ops::<true>(code, pc, base)
        }
    }

    /// A contract clause failed: panic kind `contract` naming it (R882) with the numeric
    /// free variables it reads (R883), and a message that says which kind of clause it is.
    #[cold]
    fn contract_panic<T>(&self, c: &ContractC, base: usize) -> R<T> {
        let mut fields = vec![("clause".to_owned(), Operand::Int(c.clause.into()))];
        if let Some(h) = c.item {
            fields.push(("item".to_owned(), Operand::Hash(h)));
        }
        for (n, r) in &c.vars {
            if let Some(o) = Operand::of(&self.stack[base + *r as usize]) {
                fields.push((n.clone(), o));
            }
        }
        let (kind, text) = yan_rt::panic_text::describe(c.kind.site(), &[]);
        panic_fields(kind, text, fields)
    }

    /// `exec_from` under the profile sink (R307): the frame is on the profile's stack while it
    /// runs, a fresh call when it starts at its first op.
    #[cold]
    #[inline(never)]
    fn exec_profiled(
        &mut self,
        code: &mut Rc<Code>,
        pc: &mut usize,
        base: usize,
    ) -> R<Result<Value, Value>> {
        crate::prof::enter(code.id, *pc == 0, self.counts[STEPS]);
        let r = self.exec_ops::<true>(code, pc, base);
        crate::prof::leave(self.counts[STEPS]);
        r
    }

    /// `call_site` under the profile sink: a capability operation is timed (R307).
    #[cold]
    #[inline(never)]
    fn call_profiled(
        &mut self,
        code: &Code,
        base: usize,
        site: u32,
        pc: usize,
    ) -> R<Result<Value, Value>> {
        let t = crate::prof::cap_begin(code.sites[site as usize].id);
        let r = self.call_site(code, base, site);
        if let Some(t) = t {
            crate::prof::cap_end(t, code.id, pc);
        }
        r
    }

    /// `exec_from`, with the coverage hooks compiled in when `COV`, so a run with no sink pays
    /// nothing for them per op (R303).
    fn exec_ops<const COV: bool>(
        &mut self,
        code: &mut Rc<Code>,
        pc: &mut usize,
        base: usize,
    ) -> R<Result<Value, Value>> {
        loop {
            if COV {
                match self.cov {
                    crate::cov::Mode::Exact => crate::cov::op(code.id, *pc),
                    crate::cov::Mode::Debug => {
                        self.it.check_host_time()?;
                        crate::debug::sink::op(
                            code,
                            *pc,
                            base,
                            &self.stack,
                            self.it.remaining_heap(),
                        )?;
                    }
                    _ => {}
                }
            }
            let op = code.ops[*pc];
            *pc += 1;
            match op {
                Op::Dyn { dst, src, ty } => {
                    let v = match self.val(code, base, src) {
                        // An upcast keeps the datum and its type (RFC 0127 D6).
                        d @ Value::Dyn(..) => d.clone(),
                        v => {
                            let Value::Str(t) = self.val(code, base, ty) else {
                                unreachable!("the type of a `dyn` is a string constant")
                            };
                            Value::Dyn(t.clone(), Box::new(v.clone()))
                        }
                    };
                    self.stack[base + dst as usize] = v;
                }
                Op::Widen { dst, src, plan } => {
                    let v = self.val(code, base, src).clone();
                    let v = crate::widen::apply(v, &code.widens[plan as usize]);
                    self.stack[base + dst as usize] = v;
                }
                Op::Move { dst, src } => {
                    let v = match *self.val(code, base, src) {
                        Value::Int(n) => Scalar::I(n),
                        Value::Bool(b) => Scalar::B(b),
                        Value::Float(f) => Scalar::F(f),
                        ref v => {
                            let v = v.clone();
                            self.stack[base + dst as usize] = v;
                            continue;
                        }
                    };
                    set(&mut self.stack[base + dst as usize], v);
                }
                Op::Read { dst, place } => {
                    let v = self.read(code, base, &code.places[place as usize])?;
                    self.stack[base + dst as usize] = v;
                }
                Op::Take { dst, place } => {
                    let v = self.take(code, base, &code.places[place as usize])?;
                    self.stack[base + dst as usize] = v;
                }
                Op::Write { place, src } => {
                    let v = mem::take(&mut self.stack[base + src as usize]);
                    self.write(code, base, &code.places[place as usize], v)?;
                }
                Op::Restore { dst, src } => {
                    let v = mem::take(&mut self.stack[base + src as usize]);
                    self.stack[base + dst as usize] = v;
                }
                Op::RandTake { dst, src } => {
                    let h = self.stack[base + src as usize].clone();
                    let c = crate::rand::take_split(&mut self.it, &h);
                    self.stack[base + dst as usize] = Value::Int(c.into());
                }
                Op::RandBranch { dst, src, c, k } => {
                    let h = self.stack[base + src as usize].clone();
                    let Value::Int(c) = self.stack[base + c as usize] else {
                        return unsupported("a `par` split counter that is not an int");
                    };
                    let v = crate::rand::branch(&mut self.it, &h, c as u64, k.into())?;
                    self.stack[base + dst as usize] = v;
                }
                Op::DeadlineBegin {
                    src,
                    saved,
                    floor,
                    shield,
                } => {
                    let Value::Mono(at) = *self.val(code, base, src) else {
                        return unsupported("a `deadline` that is not a monotonic instant");
                    };
                    self.stack[base + saved as usize] = match self.it.deadline {
                        Some(d) => Value::Mono(d),
                        None => Value::Unit,
                    };
                    // The floor slot also keeps whether the outer deadline was a shield's, and
                    // above bit 64 the outer scope.
                    self.stack[base + floor as usize] = Value::Int(
                        i128::from(self.it.scope) << 64
                            | (self.it.shield_floor as i128) << 1
                            | i128::from(self.it.shielded),
                    );
                    self.it.scope = self.it.scopes.open(self.it.scope, shield);
                    if shield {
                        self.it.deadline = Some(at);
                        self.it.shielded = true;
                        self.it.shield_floor = self.it.cancel.len();
                    } else if self.it.deadline.is_none_or(|d| at < d) {
                        // A tie stays with the scope already in force.
                        self.it.deadline = Some(at);
                        self.it.shielded = false;
                    }
                }
                Op::SupBegin(src) => {
                    let spec = self.val(code, base, src).clone();
                    crate::supervise::begin(&mut self.it, &spec, base)?;
                }
                Op::SupEnd => crate::supervise::end(&mut self.it),
                Op::HoldBegin => crate::hold::begin(&mut self.it, base),
                Op::HoldEnd => crate::hold::end(&mut self.it)?,
                Op::DeadlineEnd { saved, floor } => {
                    if let Value::Int(f) = self.stack[base + floor as usize] {
                        self.it.shield_floor = (f as u64 >> 1) as usize;
                        self.it.shielded = f & 1 == 1;
                        self.it.scopes.close(self.it.scope);
                        self.it.scope = (f >> 64) as u64;
                    }
                    self.it.deadline = match self.stack[base + saved as usize] {
                        Value::Mono(d) => Some(d),
                        _ => None,
                    };
                }
                Op::Clear(r) => self.stack[base + r as usize] = Value::Unit,
                Op::DropSender(r) => {
                    let v = mem::take(&mut self.stack[base + r as usize]);
                    crate::sync::drop_sender(&mut self.it, &v);
                }
                Op::DropGuard(r) => {
                    let v = mem::take(&mut self.stack[base + r as usize]);
                    crate::sync::drop_guard(&mut self.it, &v);
                }
                Op::Jmp(to) => *pc = to as usize,
                // A loop iteration is one step (R487).
                Op::Loop(to) => {
                    self.tick()?;
                    *pc = to as usize;
                }
                Op::JmpIf { cond, to } => match self.val(code, base, cond) {
                    Value::Bool(true) => {
                        if COV {
                            crate::cov::edge(code.id, *pc - 1, true);
                        }
                        *pc = to as usize;
                    }
                    Value::Bool(false) => {
                        if COV {
                            crate::cov::edge(code.id, *pc - 1, false);
                        }
                    }
                    v => return unsupported(format!("condition is not a bool: {v:?}")),
                },
                Op::JmpIfNot { cond, to } => match self.val(code, base, cond) {
                    Value::Bool(true) => {
                        if COV {
                            crate::cov::edge(code.id, *pc - 1, true);
                        }
                    }
                    Value::Bool(false) => {
                        if COV {
                            crate::cov::edge(code.id, *pc - 1, false);
                        }
                        *pc = to as usize;
                    }
                    v => return unsupported(format!("condition is not a bool: {v:?}")),
                },
                Op::CmpJmp {
                    when,
                    c,
                    dst,
                    a,
                    b,
                    to,
                    site,
                } => {
                    let t = match (self.val(code, base, a), self.val(code, base, b)) {
                        (Value::Int(a), Value::Int(b)) => {
                            let t = cmp(c, a, b);
                            if COV {
                                crate::cov::cmp_edge(code.id, *pc - 1, t, *a, *b);
                            }
                            set(&mut self.stack[base + dst as usize], Scalar::B(t));
                            t
                        }
                        _ => {
                            let v = self.slow(code, base, site)?;
                            self.stack[base + dst as usize] = v;
                            match &self.stack[base + dst as usize] {
                                Value::Bool(t) => {
                                    if COV {
                                        crate::cov::edge(code.id, *pc - 1, *t);
                                    }
                                    *t
                                }
                                v => return unsupported(format!("condition is not a bool: {v:?}")),
                            }
                        }
                    };
                    if t == when {
                        *pc = to as usize;
                    }
                }
                Op::SetCont { reg, to } => {
                    self.stack[base + reg as usize] = Value::Int(i128::from(to));
                }
                Op::JmpCont(reg) => match self.stack[base + reg as usize] {
                    Value::Int(to) => *pc = to as usize,
                    _ => unreachable!("join point continuation is set before the jump"),
                },
                Op::Ret(o) => return Ok(Ok(dup(self.val(code, base, o)))),
                Op::Fail(o) => {
                    let e = dup(self.val(code, base, o));
                    if let Some(own) = &code.own {
                        crate::fails::check(own, &self.stack[base..], &e)?;
                    }
                    return Ok(Err(e));
                }
                Op::FailShield(o) => {
                    let e = dup(self.val(code, base, o));
                    let e = self.leave_shield(e);
                    if let Some(own) = &code.own {
                        crate::fails::check(own, &self.stack[base..], &e)?;
                    }
                    return Ok(Err(e));
                }
                Op::Par(i) => {
                    let (entries, join) = code.pars[i as usize].clone();
                    match self.run_tasks(code, base, &entries)? {
                        Flow::Done => *pc = join as usize,
                        Flow::Exit(r) => return Ok(r),
                        Flow::Yield => {
                            // Run the block again when the enclosing task resumes.
                            *pc -= 1;
                            return Ok(Ok(Value::Unit));
                        }
                    }
                }
                Op::TaskEnd => {
                    self.it.task_done = true;
                    return Ok(Ok(Value::Unit));
                }
                Op::Call { site, dst } => {
                    let s = &code.sites[site as usize];
                    self.it.park_ok = self.chain && self.task_base.is_some();
                    let r = if COV && self.cov == crate::cov::Mode::Profile {
                        self.call_profiled(code, base, site, *pc - 1)
                    } else {
                        self.call_site(code, base, site)
                    };
                    self.it.park_ok = false;
                    let r = r?;
                    if self.it.park.is_some() {
                        // Run this call again when the task resumes, unless a callee parked
                        // and resumes first.
                        if self.unwinding.is_empty() {
                            *pc -= 1;
                        }
                        return Ok(Ok(Value::Unit));
                    }
                    if let Some(ret) = self.call_outcome(base, s, dst, r)? {
                        return Ok(ret);
                    }
                }
                Op::Become { site } => {
                    let s = &code.sites[site as usize];
                    let new_base = self.stack.len();
                    // A capture by reference passed on `inout` would have no place to go back
                    // to once the frame ends (RFC 0121 D3).
                    if !code.by_ref.is_empty()
                        && s.args.iter().any(|a| {
                            matches!(a, ArgC::Inout(q) if code.by_ref.iter().any(|(r, _)| r == q))
                        })
                    {
                        return unsupported(
                            "`become` passing a closure's capture by reference `inout`",
                        );
                    }
                    // The frame ends with the tail call, so nothing is lent back to it, and its
                    // captures by reference go back to their places.
                    self.push_args(code, base, s, false);
                    if !code.by_ref.is_empty() {
                        self.hand_back(code, base);
                    }
                    let target = match self.unbox(s, new_base) {
                        Some((f, _)) => Target::Code(f, None),
                        None => self.target_at(s, base, new_base),
                    };
                    let (g, clo) = match target {
                        Target::Code(g, clo) => (g, clo),
                        Target::Native | Target::Extern(_) => {
                            return unsupported("`become` of a std function or intrinsic");
                        }
                    };
                    // A tail call is still a call (R487); the frame's `cost` counters run on.
                    self.tick()?;
                    let nargs = self.stack.len() - new_base;
                    // Move the arguments down over the old frame.
                    if nargs <= new_base - base {
                        for i in 0..nargs {
                            self.stack.swap(base + i, new_base + i);
                        }
                        release(&mut self.stack, base + nargs);
                    } else {
                        self.stack.drain(base..new_base);
                    }
                    self.enter(g, clo.as_deref(), base, nargs);
                    *code = self.codes[g].clone();
                    *pc = 0;
                    if COV && self.cov == crate::cov::Mode::Profile {
                        crate::prof::switch(code.id, self.counts[STEPS]);
                    }
                }
                Op::Int {
                    op,
                    ty,
                    dst,
                    a,
                    b,
                    site,
                } => {
                    if let (Value::Int(a), Value::Int(b)) =
                        (self.val(code, base, a), self.val(code, base, b))
                    {
                        if COV && matches!(op, IntOp::Cmp(_)) {
                            crate::cov::cmp(*a, *b);
                        }
                        let r = int_op(op, ty, *a, *b);
                        if COV
                            && self.cov == crate::cov::Mode::Edges
                            && !matches!(op, IntOp::Cmp(_))
                        {
                            let out = r.as_ref().ok().map(|v| match *v {
                                Scalar::I(x) => Value::Int(x),
                                Scalar::F(x) => Value::Float(x),
                                Scalar::B(x) => Value::Bool(x),
                            });
                            crate::opcov::arith(code.id, *pc - 1, *a, *b, out.as_ref());
                        }
                        match r {
                            Ok(v) => set(&mut self.stack[base + dst as usize], v),
                            Err(kind) => return int_panic(kind, op, ty, *a, *b),
                        }
                    } else {
                        let v = self.slow(code, base, site)?;
                        self.stack[base + dst as usize] = v;
                    }
                }
                Op::Float {
                    op,
                    dst,
                    a,
                    b,
                    site,
                } => {
                    if let (Value::Float(a), Value::Float(b)) =
                        (self.val(code, base, a), self.val(code, base, b))
                    {
                        let v = float_op(op, *a, *b);
                        set(&mut self.stack[base + dst as usize], v);
                    } else {
                        let v = self.slow(code, base, site)?;
                        self.stack[base + dst as usize] = v;
                    }
                }
                Op::Bool {
                    op,
                    dst,
                    a,
                    b,
                    site,
                } => {
                    let v = match (self.val(code, base, a), self.val(code, base, b)) {
                        (Value::Bool(a), Value::Bool(b)) => Value::Bool(match op {
                            BoolOp::And => *a && *b,
                            BoolOp::Or => *a || *b,
                            BoolOp::Eq => a == b,
                            BoolOp::Ne => a != b,
                        }),
                        _ => self.slow(code, base, site)?,
                    };
                    self.stack[base + dst as usize] = v;
                }
                Op::Not { dst, a, site } => {
                    let v = match self.val(code, base, a) {
                        Value::Bool(a) => Value::Bool(!a),
                        _ => self.slow(code, base, site)?,
                    };
                    self.stack[base + dst as usize] = v;
                }
                Op::CostBegin { src, info, alloc } => {
                    let Value::Int(bound) = self.stack[base + src as usize] else {
                        return unsupported("a `cost` bound that is not an int");
                    };
                    let resource = if alloc { ALLOC } else { STEPS };
                    let c = Cost {
                        resource,
                        base,
                        deadline: self.counts[resource]
                            .saturating_add(u64::try_from(bound).unwrap_or(0)),
                        bound,
                        code: code.clone(),
                        info,
                    };
                    if bound < 0 {
                        return cost_panic(&c);
                    }
                    self.cost_next[resource] = self.cost_next[resource].min(c.deadline);
                    self.costs.push(c);
                }
                Op::Check { src, info } => {
                    let held = matches!(self.stack[base + src as usize], Value::Bool(true));
                    if COV {
                        crate::cov::clause(code.id, *pc - 1, held);
                    }
                    if !held {
                        return self.contract_panic(&code.contracts[info as usize], base);
                    }
                }
                Op::Decreases { info, back } => {
                    let c = &code.contracts[info as usize];
                    let at = |r: &Reg| &self.stack[base + *r as usize];
                    let held = if back {
                        crate::order::measure_below(c.now.iter().map(at), c.prev.iter().map(at))?
                    } else {
                        crate::order::measure_nonneg(c.now.iter().map(at))?
                    };
                    // An unchecked measure records no clause event.
                    let Some(held) = held else { continue };
                    if COV {
                        crate::cov::clause(code.id, *pc - 1, held);
                    }
                    if !held {
                        return self.contract_panic(c, base);
                    }
                }
                Op::Assert { src, info } => {
                    let held = matches!(self.stack[base + src as usize], Value::Bool(true));
                    if COV {
                        crate::cov::clause(code.id, *pc - 1, held);
                    }
                    if !held {
                        let a = &code.asserts[info as usize];
                        let mut fields = Vec::new();
                        // A number's `repr` inside a container, or text's content.
                        let content = |o, kind| {
                            use yan_rt::panic_text::SideKind;
                            match (kind, self.val(code, base, o)) {
                                (SideKind::Type, _) => String::new(),
                                (SideKind::Value, v) => crate::prelude::show(v, true),
                                (SideKind::Text(_), v) => crate::prelude::show(v, false),
                            }
                        };
                        let shown: Vec<String> =
                            a.sides.iter().map(|(o, k, _)| content(*o, *k)).collect();
                        let sides = match (&a.sides[..], &shown[..]) {
                            ([(_, lk, lt), (_, rk, rt)], [l, r]) => Some([
                                yan_rt::panic_text::Side::new(*lk, lt, l),
                                yan_rt::panic_text::Side::new(*rk, rt, r),
                            ]),
                            _ => None,
                        };
                        let msg = yan_rt::panic_text::assert(a.line, sides);
                        // A side that is no number is left out, as native code leaves it out
                        // (R796).
                        if let [(l, ..), (r, ..)] = a.sides[..] {
                            for (name, o) in [("left", l), ("right", r)] {
                                if let Some(o) = Operand::of(self.val(code, base, o)) {
                                    fields.push((name, o));
                                }
                            }
                        }
                        for (n, r) in &a.vars {
                            if let Some(o) = Operand::of(&self.stack[base + *r as usize]) {
                                fields.push((n.as_str(), o));
                            }
                        }
                        return panic_fields("assert", msg, fields);
                    }
                }
                Op::Panic(kind) => return panic(kind),
                Op::CompileError(m) => {
                    return panic_with("compile_error", code.msgs[m as usize].clone());
                }
                Op::Unsupported(m) => return unsupported(code.msgs[m as usize].clone()),
                Op::Match { pat, src, to } => {
                    let p = &code.pats[pat as usize];
                    let v = &self.stack[base + src as usize];
                    if matches(p, v) {
                        if COV {
                            crate::cov::edge(code.id, *pc - 1, true);
                        }
                        let mut out = Vec::new();
                        bindings(p, v, &mut out);
                        for (r, v) in out {
                            self.stack[base + r as usize] = v;
                        }
                    } else {
                        if COV {
                            crate::cov::edge(code.id, *pc - 1, false);
                        }
                        *pc = to as usize;
                    }
                }
                Op::Tuple { dst, list } => {
                    let v = Value::Tuple(
                        code.lists[list as usize]
                            .iter()
                            .map(|o| self.val(code, base, *o).clone())
                            .collect(),
                    );
                    self.stack[base + dst as usize] = v;
                }
                Op::Data { dst, ctor } => {
                    let c = &code.ctors[ctor as usize];
                    let v = Value::Data {
                        name: c.name.clone(),
                        fields: c
                            .fields
                            .iter()
                            .map(|(n, o)| (n.clone(), self.val(code, base, *o).clone()))
                            .collect(),
                    };
                    self.stack[base + dst as usize] = v;
                }
                Op::Closure { dst, clo } => {
                    if code.clos[clo as usize].values > 0 && self.counting_allocs() {
                        self.count(ALLOC, 1)?;
                    }
                    let c = &code.clos[clo as usize];
                    // A capture by reference holds its place's slot, not a copy (RFC 0121 D3).
                    let v = Value::Closure(Rc::new(Clo {
                        code: c.code,
                        captured: c
                            .captures
                            .iter()
                            .map(|o| {
                                let by_ref = o.konst().is_none()
                                    && c.by_ref.iter().any(|r| *r as usize == o.idx());
                                if by_ref {
                                    Value::Unit
                                } else {
                                    self.val(code, base, *o).clone()
                                }
                            })
                            .collect(),
                        values: c.values,
                        slots: c.by_ref.iter().map(|r| base + *r as usize).collect(),
                    }));
                    self.stack[base + dst as usize] = v;
                }
            }
        }
    }

    /// A typed op's generic path, for argument values it does not handle.
    fn slow(&mut self, code: &Code, base: usize, site: u32) -> R<Value> {
        match self.call_site(code, base, site)? {
            Ok(v) => Ok(v),
            Err(_) => unreachable!("intrinsics do not fail"),
        }
    }

    fn via(&mut self, via: &Via, e: Value) -> R<Value> {
        Ok(match via {
            Via::None => e,
            Via::Item(f) => match self.call(*f, vec![e])?.0 {
                Ok(v) | Err(v) => v,
            },
            Via::Native(id) => match id.and_then(bind::get) {
                Some(Bind::Fallible(f)) => match f(&[e])? {
                    Ok(v) | Err(v) => v,
                },
                _ => {
                    return unsupported("`via` of a std function that is not a fallible intrinsic");
                }
            },
        })
    }

    /// A `Timeout` that a shield's own expiry raised becomes `ShieldTimeout` as it leaves (R812).
    fn leave_shield(&mut self, mut e: Value) -> Value {
        if let Value::Data { name, .. } = &mut e
            && crate::std_origin::is(name, "error", "Timeout")
            && self.it.shield_hit.take()
        {
            *name = crate::std_origin::name("error", "ShieldTimeout");
        }
        e
    }

    /// Push the arguments of `s` on the stack; `inout` ones are moved out of the frame. With
    /// `lend`, a `let` argument holding a heap value is moved out too, lent for the call (4.3):
    /// the mask has bit `i` set for each lent argument `i`, which `give_back` or `unlend`
    /// returns to the frame. Scalars are copied, as copying them costs what moving does.
    fn push_args(&mut self, code: &Code, base: usize, s: &Site, lend: bool) -> u64 {
        let mut lent = 0u64;
        // The debugger shows the caller's variables during the call (R306).
        let lend = lend && self.cov != crate::cov::Mode::Debug;
        for (i, a) in s.args.iter().enumerate() {
            let v = match a {
                ArgC::Inout(r) => mem::take(&mut self.stack[base + *r as usize]),
                ArgC::Val(o) => dup(self.val(code, base, *o)),
                // `call_site` reads it where it is.
                ArgC::Place(_) => Value::Unit,
                ArgC::Let(r) => {
                    let at = base + *r as usize;
                    match &self.stack[at] {
                        Value::Int(n) => Value::Int(*n),
                        Value::Bool(b) => Value::Bool(*b),
                        Value::Float(f) => Value::Float(*f),
                        Value::Unit => Value::Unit,
                        v if !lend => v.clone(),
                        _ => {
                            lent |= 1 << i;
                            mem::take(&mut self.stack[at])
                        }
                    }
                }
            };
            self.stack.push(v);
        }
        lent
    }

    /// Return as copies the lent arguments of `s` (pushed at `args`) for which `keep` is false,
    /// leaving the callee its own; the mask of those still lent.
    #[inline(never)]
    fn unlend(
        &mut self,
        base: usize,
        s: &Site,
        args: usize,
        mut lent: u64,
        keep: impl Fn(usize) -> bool,
    ) -> u64 {
        let mut rest = lent;
        while rest != 0 {
            let i = rest.trailing_zeros() as usize;
            rest &= rest - 1;
            if keep(i) {
                continue;
            }
            if let ArgC::Let(r) = s.args[i] {
                self.stack[base + r as usize] = self.stack[args + i].clone();
            }
            lent &= !(1 << i);
        }
        lent
    }

    /// Move the lent arguments of `s` (pushed at `args`) back to the caller's frame at `base`.
    /// A callee that consumed one broke 4.3, which the interpreter reports rather than lose
    /// the caller's value.
    #[inline(never)]
    fn give_back(&mut self, base: usize, s: &Site, args: usize, mut lent: u64) -> R<()> {
        while lent != 0 {
            let i = lent.trailing_zeros() as usize;
            lent &= lent - 1;
            if let ArgC::Let(r) = s.args[i] {
                let v = mem::take(&mut self.stack[args + i]);
                if is_scalar(&v) {
                    return unsupported(format!(
                        "`{}` consumed its `let` argument {}",
                        s.name,
                        i + 1
                    ));
                }
                self.stack[base + r as usize] = v;
            }
        }
        Ok(())
    }

    /// A call through a `dyn` value (R1004): the type it carries picks the method, and its datum
    /// takes its place as the receiver. Gives the method and the type.
    fn unbox(&mut self, s: &Site, args: usize) -> Option<(usize, Rc<str>)> {
        let Callee::Dyn { methods, recv, .. } = &s.callee else {
            return None;
        };
        let at = args + recv;
        let Some(Value::Dyn(t, _)) = self.stack.get(at) else {
            return None;
        };
        let f = methods.iter().find(|(k, _)| k == t)?.1;
        let Value::Dyn(t, v) = mem::take(&mut self.stack[at]) else {
            unreachable!("checked above")
        };
        self.stack[at] = *v;
        Some((f, t))
    }

    /// What `s` calls, given the caller frame at `base` and the arguments pushed at `args`.
    fn target_at(&self, s: &Site, base: usize, args: usize) -> Target {
        match &s.callee {
            Callee::Item(f) => Target::Code(*f, None),
            // `call_site` reads a top-level `Lazy`; only a `become` of one gets here.
            Callee::Native | Callee::Lazy { .. } => Target::Native,
            Callee::Extern(e) => Target::Extern(e.clone()),
            Callee::Dyn {
                methods,
                local,
                recv,
            } => {
                if let Some(tk) = self.stack[args..].get(*recv).and_then(type_key)
                    && let Some((_, f)) = methods.iter().find(|(t, _)| &**t == tk)
                {
                    return Target::Code(*f, None);
                }
                match local.map(|r| &self.stack[base + r as usize]) {
                    Some(Value::Closure(c)) => Target::Code(c.code, Some(c.clone())),
                    _ => Target::Native,
                }
            }
        }
    }

    /// Call `s` and write its `inout` arguments back. `Err` is the callee's failure value.
    /// Store a finished call's result in `dst`, or the outcome that ends the frame.
    fn call_outcome(
        &mut self,
        base: usize,
        s: &Site,
        dst: u32,
        r: Result<Value, Value>,
    ) -> R<Option<Result<Value, Value>>> {
        let v = match (r, &s.mode) {
            (Ok(v), Mode::Try) => data("Ok", "value", v),
            // An operation that differs from the trace fails its function, past an `else` (R1201).
            (Err(Value::Data { name, fields }), Mode::Try)
                if crate::replay::is_diverged(&name)
                    && s.id.is_some_and(crate::record::is_capability_op) =>
            {
                return Ok(Some(Err(Value::Data { name, fields })));
            }
            (Err(e), Mode::Try) => data("Err", "error", e),
            (Ok(v), _) => v,
            (Err(e), Mode::Plain) => return Ok(Some(Err(e))),
            (Err(e), Mode::Propagate(via, own)) => {
                let e = self.via(via, e)?;
                let e = if s.shield { self.leave_shield(e) } else { e };
                crate::fails::check(own, &self.stack[base..], &e)?;
                return Ok(Some(Err(e)));
            }
            (Err(_), Mode::Contract) => {
                return unsupported("a failing call in a contract or assertion");
            }
            (Err(_), Mode::Become) => unreachable!("become is its own op"),
        };
        self.stack[base + dst as usize] = v;
        Ok(None)
    }

    /// Keep `rebox` with the callee frame a park just saved, for when the call finishes.
    fn park_rebox(&mut self, rebox: Option<Rc<str>>) {
        if let Some(f) = self.unwinding.last_mut() {
            f.rebox = rebox;
        }
    }

    /// The end of a call to code: box an `inout` receiver back into its `dyn` type `rebox`, copy
    /// the `inout` arguments back and drop the callee's frame.
    fn finish_code_call(
        &mut self,
        base: usize,
        s: &Site,
        new_base: usize,
        r: Result<Value, Value>,
        rebox: Option<Rc<str>>,
    ) -> Result<Value, Value> {
        if let Some((_, depth, ..)) = &mut self.it.limits {
            *depth -= 1;
        }
        if let Some(t) = rebox {
            let at = new_base + s.recv();
            let v = mem::take(&mut self.stack[at]);
            self.stack[at] = Value::Dyn(t, Box::new(v));
        }
        for (i, a) in s.args.iter().enumerate() {
            if let ArgC::Inout(r) = a {
                let v = self
                    .stack
                    .get_mut(new_base + i)
                    .map(mem::take)
                    .unwrap_or(Value::Unit);
                self.stack[base + *r as usize] = v;
            }
        }
        release(&mut self.stack, new_base);
        r
    }

    fn call_site(&mut self, code: &Code, base: usize, site: u32) -> R<Result<Value, Value>> {
        let s = &code.sites[site as usize];
        if let Callee::Lazy { slot, init } = s.callee {
            return self.lazy_item(slot, init).map(Ok);
        }
        let new_base = self.stack.len();
        let mut lent = self.push_args(code, base, s, true);
        let nargs = s.args.len();
        // Unboxing a lent `dyn` receiver would change the caller's value: it is copied.
        let recv = s.recv();
        if lent.checked_shr(recv as u32).is_some_and(|l| l & 1 == 1)
            && matches!(self.stack.get(new_base + recv), Some(Value::Dyn(..)))
        {
            lent = self.unlend(base, s, new_base, lent, |_| false);
        }
        let unboxed = self.unbox(s, new_base);
        let target = match &unboxed {
            Some((f, _)) => Target::Code(*f, None),
            None => self.target_at(s, base, new_base),
        };
        let rebox = unboxed
            .filter(|_| matches!(s.args.get(recv), Some(ArgC::Inout(_))))
            .map(|(_, t)| t);
        // A callee keeps only the lent arguments it only reads (`crate::lend`).
        if lent != 0 {
            lent = match &target {
                Target::Code(f, _) => {
                    let callee = self.codes[*f].clone();
                    self.unlend(base, s, new_base, lent, |i| {
                        callee.lends.get(i) == Some(&true)
                    })
                }
                Target::Native if s.id.is_some_and(crate::lend::native_reads) => lent,
                Target::Native | Target::Extern(_) => {
                    self.unlend(base, s, new_base, lent, |_| false)
                }
            };
        }
        // An operation the VM runs as Rust is covered at its call (`crate::opcov`, #2597).
        let classes = (self.cov == crate::cov::Mode::Edges && !matches!(target, Target::Code(..)))
            .then(|| crate::opcov::before(&self.stack[new_base..]));
        let outcome = match target {
            Target::Code(f, clo) => {
                if let Some((l, depth, ..)) = &mut self.it.limits {
                    *depth += 1;
                    if *depth > l.depth {
                        return Err(crate::Stop::Limit("depth"));
                    }
                }
                self.tick()?;
                self.enter(f, clo.as_deref(), new_base, nargs);
                let r = self.exec(f, new_base)?;
                if self.it.park.is_some() {
                    // The callee's frame stays on the stack; it is saved with the task. Other
                    // tasks may read the caller's frame meanwhile, so lent values go back as
                    // copies.
                    if let Some((_, depth, ..)) = &mut self.it.limits {
                        *depth -= 1;
                    }
                    self.unlend(base, s, new_base, lent, |_| false);
                    self.park_rebox(rebox);
                    return Ok(Ok(Value::Unit));
                }
                if lent != 0 {
                    self.give_back(base, s, new_base, lent)?;
                }
                return Ok(self.finish_code_call(base, s, new_base, r, rebox));
            }
            // `&xs` where a `MutView[T]` is expected (4.5): the view names the slot `xs` goes
            // back to when the call returns, or the place of a list in a field or an element, and
            // the list stays there while the view lives.
            Target::Native
                if matches!(
                    s.id,
                    Some(
                        yan_std::registry::id::STD_LIST_MUT_VIEW
                            | yan_std::registry::id::STD_ENCODING_BYTEARRAY_MUT_VIEW
                    )
                ) =>
            {
                let m = match s.args.first() {
                    Some(ArgC::Inout(r)) => {
                        let at = base + *r as usize;
                        self.stack[at] = mem::take(&mut self.stack[new_base]);
                        self.lend(Root::Slot(at), Vec::new())
                    }
                    Some(ArgC::Place(p)) => self.lend_place(code, base, &code.places[*p as usize]),
                    _ => unsupported("a `MutView` of a value that is no place"),
                };
                Ok(m?)
            }
            Target::Native
                if let Some((id, b)) = s.id.and_then(|id| Some((id, bind::get(id)?))) =>
            {
                if s.views {
                    for i in new_base..new_base + nargs {
                        let v = mem::take(&mut self.stack[i]);
                        self.stack[i] = self.settled(v)?;
                    }
                }
                let before = self
                    .counting_allocs()
                    .then(|| self.inout_sizes(s, new_base));
                let from_file = self.it.replays.first().is_some_and(|r| !r.made);
                let digest = (from_file || self.it.recs.on())
                    .then(|| crate::record::digest(id, &self.stack[new_base..]));
                let handler = digest
                    .is_some()
                    .then(|| self.stack.get(new_base).cloned().unwrap_or_default());
                let replayed = crate::replay::handler(&self.stack[new_base..])
                    .zip(crate::record::digest(id, &self.stack[new_base..]));
                // An operation a `replay(trace)` of the program serves performs nothing in this
                // run: its result is already in the trace the program holds, so a recorder does
                // not log it (7.3, 7.6, #2490). The driver's replay of a trace file stands in for
                // the live capabilities, and its operations are logged as they were.
                let served = replayed.is_some_and(|(h, _)| self.it.replays[h].made);
                self.check_allocation(id, &self.stack[new_base..])?;
                let mut r = match b {
                    _ if let Some((h, args)) = replayed => {
                        let mut r = self.it.replay_step(
                            h,
                            id,
                            &self.task_path,
                            args,
                            &self.stack[new_base..],
                        )?;
                        crate::crypto_rand::restore(id, &mut self.stack[new_base..], &mut r)?;
                        crate::rand::restore(id, &mut self.stack[new_base..], &r)?;
                        r
                    }
                    _ if self.it.park_ok
                        && crate::explore::active()
                        && yan_std::registry::synchronizes(id)
                        && super::sync::preempt(&mut self.it) =>
                    {
                        Ok(Value::Unit)
                    }
                    Bind::Process => {
                        let grants = crate::proc::scoped_ceiling(
                            &self.it.ceiling,
                            s.fs_grants.iter().map(|r| &self.stack[base + *r as usize]),
                        );
                        crate::proc::run_scoped(&self.it, &self.stack[new_base..], &grants)?
                    }
                    Bind::Plain(f) => Ok(f(&mut self.stack[new_base..])?),
                    Bind::Cap(f) => Ok(f(&mut self.it, &mut self.stack[new_base..])?),
                    Bind::CapFallible(f) => f(&mut self.it, &mut self.stack[new_base..])?,
                    Bind::Fallible(f) => f(&self.stack[new_base..])?,
                    Bind::Vm(f) => Ok(self.native_vm(new_base, |vm, a| f(vm, id, a))?),
                    Bind::Site(f) => {
                        Ok(self.native_vm(new_base, |vm, a| f(vm, &code.declaring_item, a))?)
                    }
                    Bind::VmFallible(f) => self.native_vm(new_base, |vm, a| f(vm, id, a))?,
                };
                crate::order::check()?;
                if let (Some(args), Some(h), false) = (digest.flatten(), &handler, served) {
                    let logged = crate::crypto_rand::filled(id, &self.stack[new_base..], &r);
                    // The replay of a trace file stands in for the live handler, and a header
                    // names that one (R306, #2496).
                    let bound = match replayed {
                        Some(_) => (crate::record::LIVE, None),
                        None => crate::record::bound(h),
                    };
                    let heap = self.it.remaining_heap();
                    let limit = self.it.heap_limit();
                    let lineage = crate::record::lineage(&self.it, h);
                    self.it.recs.log(
                        id,
                        bound,
                        &lineage,
                        &self.task_path,
                        args,
                        logged.as_ref().unwrap_or(&r),
                        heap,
                        limit,
                    )?;
                    self.it.waits.entry();
                    // The operation ran on a handler of the program's own, so a trace file that
                    // the run replays has it next.
                    if from_file && replayed.is_none() {
                        let took = self.it.replays[0].take(id, &self.task_path, args);
                        if let Err(d) = took.map(drop) {
                            r = Err(d);
                        }
                    }
                }
                if let Err(Value::Data { name, fields }) = &r
                    && crate::replay::is_diverged(name)
                    && !code.diverges
                {
                    return replay_panic(fields);
                }
                crate::rand::settle(id, &mut r);
                if let Some(before) = before {
                    self.count_allocs(s, new_base, &before, &r)?;
                }
                for (i, a) in s.args.iter().enumerate() {
                    if let ArgC::Inout(r) = a {
                        let v = mem::take(&mut self.stack[new_base + i]);
                        self.stack[base + *r as usize] = v;
                    }
                }
                if lent != 0 {
                    self.give_back(base, s, new_base, lent)?;
                }
                r
            }
            Target::Extern(e) => {
                // Stage 0 can run before Core checks the library capability.
                if self.stage0_access.is_some() {
                    return crate::panic_with(
                        crate::STAGE0_EXTERN,
                        format!("call of `extern` function `{}`", s.name),
                    );
                }
                // A `uses none` function is pure (12.2), so it runs live; a capability's results
                // are trace results (7.1), which are not recorded yet.
                if e.capability.is_some() && self.it.replays.first().is_some_and(|r| !r.made) {
                    return unsupported(format!(
                        "foreign call of `{}` during trace-file replay",
                        s.name
                    ));
                }
                let (stack, args) = self.stack.split_at_mut(new_base);
                let mut lists = Lists {
                    stack,
                    mutexes: &mut self.it.mutexes,
                };
                crate::foreign::call(&e, &s.name, &mut lists, args)?
            }
            Target::Native => {
                let before = self
                    .counting_allocs()
                    .then(|| self.inout_sizes(s, new_base));
                let r = match crate::intrinsic_with_heap(
                    &s.name,
                    &self.stack[new_base..],
                    self.it.remaining_heap(),
                ) {
                    Some(r) => Ok(r?),
                    None => return unsupported(format!("call of `{}`", s.name)),
                };
                if let Some(before) = before {
                    self.count_allocs(s, new_base, &before, &r)?;
                }
                for (i, a) in s.args.iter().enumerate() {
                    if let ArgC::Inout(r) = a {
                        let v = mem::take(&mut self.stack[new_base + i]);
                        self.stack[base + *r as usize] = v;
                    }
                }
                if lent != 0 {
                    self.give_back(base, s, new_base, lent)?;
                }
                r
            }
        };
        if let Some(classes) = classes {
            crate::opcov::call(code.id, site, &classes, outcome.as_ref());
        }
        release(&mut self.stack, new_base);
        Ok(outcome)
    }

    // Inlined into each copy of the run loop, as into the one loop before it had two (R303).
    #[inline(always)]
    fn read(&self, code: &Code, base: usize, p: &PlaceC) -> R<Value> {
        let mut v = &self.stack[base + p.root as usize];
        for (proj, src) in p.projs.iter().zip(&p.src) {
            v = match (proj, v) {
                (Proj_::Field(f), Value::Data { .. }) => match field(v, f) {
                    Some(v) => v,
                    None => return no_field(f),
                },
                (Proj_::Field(f), Value::Tuple(_)) => match field(v, f) {
                    Some(v) => v,
                    None => return unsupported(format!("tuple field `{f}`")),
                },
                // A guard is its mutex's index; `value` is the protected value (6.3).
                (Proj_::Field(f), Value::Int(m)) if &**f == "value" => {
                    &self.it.mutexes[*m as usize].0
                }
                (
                    Proj_::Index(i),
                    xs @ (Value::List(_) | Value::Deque(..) | Value::SortedSet(_)),
                ) => {
                    let Value::Int(i) = self.val(code, base, *i) else {
                        return unsupported("non-integer index");
                    };
                    let at = usize::try_from(*i).ok();
                    let (got, len) = match xs {
                        Value::List(xs) | Value::SortedSet(xs) => {
                            (at.and_then(|i| xs.get(i)), xs.len())
                        }
                        Value::Deque(d, _) => (at.and_then(|i| d.get(i)), d.len()),
                        _ => unreachable!("matched"),
                    };
                    match got {
                        Some(v) => v,
                        None => return out_of_range(*i, len),
                    }
                }
                (Proj_::Index(i), Value::MutView(m)) => {
                    let Value::Int(i) = self.val(code, base, *i) else {
                        return unsupported("non-integer index");
                    };
                    let Some(k) = usize::try_from(*i).ok().filter(|k| *k < m.len) else {
                        return out_of_range(*i, m.len);
                    };
                    match m.list(&self.stack, &self.it.mutexes) {
                        Some(Value::List(xs)) => &xs[m.start + k],
                        Some(Value::ByteArray(b)) => return Ok(Value::Int(b[m.start + k].into())),
                        v => return unsupported(format!("a `MutView` whose list is gone: {v:?}")),
                    }
                }
                (Proj_::Index(i), Value::View(run)) => {
                    let Value::Int(i) = self.val(code, base, *i) else {
                        return unsupported("non-integer index");
                    };
                    match usize::try_from(*i).ok().and_then(|k| run.elems().get(k)) {
                        Some(v) => v,
                        None => return out_of_range(*i, run.len),
                    }
                }
                (Proj_::Index(i), Value::Bytes(b)) => {
                    return index_byte(b, self.val(code, base, *i));
                }
                (Proj_::Index(i), Value::ByteArray(b)) => {
                    return index_byte(b, self.val(code, base, *i));
                }
                (Proj_::Entry(k, ty), m) => {
                    let k = self.val(code, base, *k);
                    match entry::at(m, k) {
                        Some(v) => v,
                        None => return entry::missing(m, k, ty),
                    }
                }
                (_, v) => return unsupported(format!("projection {src:?} on {v:?}")),
            };
        }
        Ok(dup(v))
    }

    /// The value at `p`, moved out of it where the place is a field or a list or deque element
    /// all the way down, and read as `read` does anywhere else (#2449).
    fn take(&mut self, code: &Code, base: usize, p: &PlaceC) -> R<Value> {
        let mut v = &self.stack[base + p.root as usize];
        for proj in &p.projs {
            let slot = match (proj, v) {
                (Proj_::Field(f), Value::Data { fields, .. }) => {
                    fields.iter().find(|(n, _)| **n == **f).map(|(_, s)| s)
                }
                (Proj_::Index(i), Value::List(xs)) => match self.val(code, base, *i) {
                    Value::Int(i) => usize::try_from(*i).ok().and_then(|i| xs.get(i)),
                    _ => None,
                },
                (Proj_::Index(i), Value::Deque(d, _)) => match self.val(code, base, *i) {
                    Value::Int(i) => usize::try_from(*i).ok().and_then(|i| d.get(i)),
                    _ => None,
                },
                (Proj_::Entry(k, _), m) => entry::at(m, self.val(code, base, *k)),
                _ => None,
            };
            match slot {
                Some(s) => v = s,
                None => return self.read(code, base, p),
            }
        }
        let mut root = mem::take(&mut self.stack[base + p.root as usize]);
        let v = walk_mut(&mut root, &p.projs, |o| self.val(code, base, *o)).map(mem::take);
        self.stack[base + p.root as usize] = root;
        v
    }

    #[inline(always)]
    fn write(&mut self, code: &Code, base: usize, p: &PlaceC, v: Value) -> R<()> {
        for proj in &p.projs {
            if let Proj_::Index(i) = proj
                && !matches!(self.val(code, base, *i), Value::Int(_))
            {
                return unsupported("non-integer index");
            }
        }
        if let (Some(Proj_::Index(i)), Value::MutView(m)) =
            (p.projs.first(), &self.stack[base + p.root as usize])
        {
            let m = Rc::clone(m);
            let Value::Int(i) = *self.val(code, base, *i) else {
                unreachable!("checked")
            };
            return self.write_through(code, base, &m, i, &p.projs[1..], v);
        }
        // Through a guard, or a mutex's `get_mut` anywhere on the path, the walk starts at the
        // protected value, which moves out of its mutex.
        let guard = if p
            .projs
            .iter()
            .any(|pr| matches!(pr, Proj_::Field(f) if &**f == "value"))
        {
            self.mutex_on_path(code, base, p)
        } else {
            None
        };
        let (projs, mut root) = match guard {
            Some((m, k)) => (&p.projs[k + 1..], mem::take(&mut self.it.mutexes[m].0)),
            // The root moves out while the projections walk it, so index registers stay readable.
            None => (
                &p.projs[..],
                mem::take(&mut self.stack[base + p.root as usize]),
            ),
        };
        let at = |o: &Opnd| match o.konst() {
            Some(k) => &code.consts[k],
            None => &self.stack[base + o.idx()],
        };
        // A byte of a `bytearray` is no `Value` slot: the last projection stores into it.
        let r = match projs.split_last() {
            // A match, not `and_then`: a closure here is not inlined into both copies of the run
            // loop, and costs a call per indexed store (R303).
            Some((Proj_::Index(i), init)) => match walk_mut(&mut root, init, at) {
                Err(e) => Err(e),
                Ok(Value::ByteArray(b)) => {
                    let (Value::Int(i), Value::Int(x)) = (at(i), &v) else {
                        unreachable!("checked")
                    };
                    let len = b.len();
                    match usize::try_from(*i).ok().and_then(|i| b.get_mut(i)) {
                        Some(c) => {
                            *c = *x as u8;
                            Ok(())
                        }
                        None => out_of_range(*i, len),
                    }
                }
                Ok(s) => walk_mut(s, &projs[init.len()..], at).map(|slot| *slot = v),
            },
            _ => walk_mut(&mut root, projs, at).map(|slot| *slot = v),
        };
        match guard {
            Some((m, _)) => self.it.mutexes[m].0 = root,
            None => self.stack[base + p.root as usize] = root,
        }
        r
    }

    /// The deepest mutex whose protected value the path of `p` enters: its index and the
    /// position of that `value` projection. A guard and a mutex are both their mutex's index,
    /// and `value` on either is the protected value (6.3, R1035, R1039), at the root or after
    /// fields and elements (`b.m.get_mut`).
    fn mutex_on_path(&self, code: &Code, base: usize, p: &PlaceC) -> Option<(usize, usize)> {
        let mut v = &self.stack[base + p.root as usize];
        let mut found = None;
        for (k, proj) in p.projs.iter().enumerate() {
            let next = match (proj, v) {
                (Proj_::Field(f), Value::Int(m)) if &**f == "value" => {
                    found = Some((*m as usize, k));
                    Some(&self.it.mutexes[*m as usize].0)
                }
                (Proj_::Field(f), Value::Data { .. } | Value::Tuple(_)) => field(v, f),
                (Proj_::Index(i), Value::List(xs)) => match self.val(code, base, *i) {
                    Value::Int(i) => usize::try_from(*i).ok().and_then(|i| xs.get(i)),
                    _ => None,
                },
                (Proj_::Index(i), Value::Deque(d, _)) => match self.val(code, base, *i) {
                    Value::Int(i) => usize::try_from(*i).ok().and_then(|i| d.get(i)),
                    _ => None,
                },
                (Proj_::Entry(k, _), m) => entry::at(m, self.val(code, base, *k)),
                _ => None,
            };
            match next {
                Some(n) => v = n,
                None => break,
            }
        }
        found
    }
}

impl Vm<'_> {
    /// The `MutView` of the whole list `path` leads to from `root`.
    fn lend(&self, root: Root, path: Vec<Step>) -> R<Value> {
        let mut m = Lent {
            root,
            path,
            start: 0,
            len: 0,
        };
        m.len = match m.list(&self.stack, &self.it.mutexes) {
            Some(Value::List(xs)) => xs.len(),
            Some(Value::ByteArray(b)) => b.len(),
            v => return unsupported(format!("a `MutView` of {v:?}")),
        };
        Ok(Value::MutView(Rc::new(m)))
    }

    /// The `MutView` of the list at the place `p`: in a field or an element, or under a guard or
    /// another `MutView`.
    fn lend_place(&self, code: &Code, base: usize, p: &PlaceC) -> R<Value> {
        let slot = base + p.root as usize;
        let (mut root, mut path, mut rest) = (Root::Slot(slot), Vec::new(), &p.projs[..]);
        if let Some((m, k)) = self.mutex_on_path(code, base, p) {
            (root, rest) = (Root::Mutex(m), &rest[k + 1..]);
        }
        let index = |i: &Opnd| match self.val(code, base, *i) {
            Value::Int(i) => Ok(*i),
            _ => unsupported("non-integer index"),
        };
        if let (Value::MutView(m), [Proj_::Index(i), deeper @ ..]) = (&self.stack[slot], rest) {
            let i = index(i)?;
            let Some(k) = usize::try_from(i).ok().filter(|k| *k < m.len) else {
                return out_of_range(i, m.len);
            };
            (root, path, rest) = (m.root, m.path.clone(), deeper);
            path.push(Step::Index(m.start + k));
        }
        for proj in rest {
            let step = match proj {
                Proj_::Field(f) => Step::Field(Rc::clone(f)),
                Proj_::Index(i) => {
                    let i = index(i)?;
                    let at = Lent {
                        root,
                        path: path.clone(),
                        start: 0,
                        len: 0,
                    };
                    let len = match at.list(&self.stack, &self.it.mutexes) {
                        Some(Value::List(xs)) => xs.len(),
                        Some(Value::Deque(xs, _)) => xs.len(),
                        v => return unsupported(format!("an element of {v:?}")),
                    };
                    match usize::try_from(i).ok().filter(|k| *k < len) {
                        Some(k) => Step::Index(k),
                        None => return out_of_range(i, len),
                    }
                }
                Proj_::Entry(k, ty) => {
                    let at = Lent {
                        root,
                        path: path.clone(),
                        start: 0,
                        len: 0,
                    };
                    let Some(m) = at.list(&self.stack, &self.it.mutexes) else {
                        return unsupported("an entry of a dict that is gone");
                    };
                    let k = self.val(code, base, *k);
                    match entry::position(m, k) {
                        Some(i) => Step::Entry(i),
                        None => return entry::missing(m, k, ty),
                    }
                }
            };
            path.push(step);
        }
        self.lend(root, path)
    }

    /// The elements that `m` borrows, where they are.
    pub(crate) fn borrowed(&mut self, m: &Lent) -> R<Elems<'_>> {
        m.run_mut(Lists {
            stack: &mut self.stack,
            mutexes: &mut self.it.mutexes,
        })
    }

    /// The `View` of the elements that `m` borrows, a copy of them.
    pub(crate) fn view_of(&self, m: &Lent) -> R<Run> {
        let items = m.run(&self.stack, &self.it.mutexes)?.into_owned();
        Ok(Run {
            len: items.len(),
            items: Rc::new(items),
            start: 0,
        })
    }

    /// `v` with the `View` of its run for each `MutView` in it.
    fn settled(&self, v: Value) -> R<Value> {
        let all = |vs: Vec<Value>| vs.into_iter().map(|v| self.settled(v)).collect::<R<_>>();
        Ok(match v {
            Value::MutView(m) => Value::View(self.view_of(&m)?),
            Value::Tuple(vs) => Value::Tuple(all(vs)?),
            Value::List(vs) => Value::List(all(vs)?),
            Value::Data { name, fields } => Value::Data {
                name,
                fields: (fields.into_iter())
                    .map(|(n, v)| Ok((n, self.settled(v)?)))
                    .collect::<R<_>>()?,
            },
            v => v,
        })
    }

    /// Store `v` at element `i` of the `MutView` `m`, then down `rest`.
    fn write_through(
        &mut self,
        code: &Code,
        base: usize,
        m: &Lent,
        i: i128,
        rest: &[Proj_],
        v: Value,
    ) -> R<()> {
        let Some(k) = usize::try_from(i).ok().filter(|k| *k < m.len) else {
            return out_of_range(i, m.len);
        };
        // The element moves out while the projections walk it, so index registers stay readable.
        let mut elem = self.borrowed(m)?.take(k);
        let index = |o: &Opnd| match o.konst() {
            Some(c) => &code.consts[c],
            None => &self.stack[base + o.idx()],
        };
        let r = walk_mut(&mut elem, rest, index).map(|slot| *slot = v);
        self.borrowed(m)?.set(k, elem);
        r
    }
}

fn index_byte(b: &[u8], i: &Value) -> R<Value> {
    let Value::Int(i) = i else {
        return unsupported("non-integer index");
    };
    match usize::try_from(*i).ok().and_then(|i| b.get(i)) {
        Some(c) => Ok(Value::Int(*c as i128)),
        None => out_of_range(*i, b.len()),
    }
}

/// What a place through the field `f` of a value without it gives: an `Option`'s `value` is a
/// field of its `Some` alone.
#[cold]
fn no_field<T>(f: &str) -> R<T> {
    match f {
        "value" => panic("unreachable.no_value"),
        _ => unsupported(format!("no field `{f}`")),
    }
}

fn walk_mut<'v, 's>(
    mut slot: &'v mut Value,
    projs: &[Proj_],
    index: impl Fn(&Opnd) -> &'s Value,
) -> R<&'v mut Value> {
    for proj in projs {
        slot = match (proj, slot) {
            (Proj_::Field(f), Value::Data { fields, .. }) => {
                match fields.iter_mut().find(|(n, _)| **n == **f) {
                    Some((_, s)) => s,
                    None => return no_field(f),
                }
            }
            (Proj_::Field(f), Value::Tuple(xs)) => {
                match f.strip_prefix('_').and_then(|i| i.parse::<usize>().ok()) {
                    Some(i) if i < xs.len() && **f == format!("_{i}") => &mut xs[i],
                    _ => return unsupported(format!("tuple field `{f}`")),
                }
            }
            (Proj_::Index(i), xs @ (Value::List(_) | Value::Deque(..))) => {
                let Value::Int(i) = index(i) else {
                    unreachable!("indices are checked first")
                };
                let at = usize::try_from(*i).ok();
                let len = match xs {
                    Value::List(xs) => xs.len(),
                    Value::Deque(d, _) => d.len(),
                    _ => unreachable!("matched"),
                };
                let got = match xs {
                    Value::List(xs) => at.and_then(|i| xs.get_mut(i)),
                    Value::Deque(d, _) => at.and_then(|i| d.get_mut(i)),
                    _ => unreachable!("matched"),
                };
                match got {
                    Some(s) => s,
                    None => return out_of_range(*i, len),
                }
            }
            (Proj_::Entry(k, ty), m) => {
                let k = index(k);
                match entry::position(m, k) {
                    Some(i) => entry::nth_mut(m, i).expect("found above"),
                    None => return entry::missing(m, k, ty),
                }
            }
            _ => return unsupported("assignment through this projection"),
        };
    }
    Ok(slot)
}

fn is_cancelled(v: &Value) -> bool {
    matches!(v, Value::Data { name, .. }
        if crate::std_origin::is(name, "error", "Cancelled")
            || crate::std_origin::is(name, "session", "SessionClosed"))
}

/// A `cost steps` counter ran out: panic kind `contract` (R610, R211).
fn cost_panic<T>(c: &Cost) -> R<T> {
    let k = &c.code.contracts[c.info as usize];
    let mut fields = vec![("clause".to_owned(), Operand::Int(k.clause.into()))];
    if let Some(h) = k.item {
        fields.push(("item".to_owned(), Operand::Hash(h)));
    }
    let resource = RESOURCE[c.resource];
    fields.push((resource.to_owned(), Operand::Int(c.bound)));
    let what = if c.resource == STEPS {
        "took more steps"
    } else {
        "made more allocations"
    };
    panic_fields(
        "contract",
        format!(
            "`{}` {what} than its `cost {resource} <= {}`",
            c.code.name, c.bound
        ),
        fields,
    )
}

/// Whether `v` lives on the heap, so making it is an `alloc` (R610).
fn heap(v: &Value) -> bool {
    match v {
        Value::Closure(c) => c.values > 0,
        v => size(v).is_some() || matches!(v, Value::BigInt(_) | Value::Zone(_)),
    }
}

/// The element count of a heap collection or text, which grows when an `inout` call adds to it.
fn size(v: &Value) -> Option<usize> {
    Some(match v {
        Value::Str(s) | Value::Path(s) => s.len(),
        Value::List(xs) | Value::Heap(xs) | Value::SortedSet(xs) => xs.len(),
        Value::Dict(d) => d.len(),
        Value::Set(s) => s.len(),
        Value::Deque(d, _) => d.len(),
        Value::SortedMap(m) => m.len(),
        Value::Bytes(b) => b.len(),
        Value::ByteArray(b) => b.len(),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn int_ops_agree_with_intrinsics() {
        // `i128::MIN // -1` overflows `i128` itself (#2934).
        let edge = [
            i128::MIN,
            i128::MIN + 1,
            i64::MIN as i128,
            i64::MIN as i128 + 1,
            -7,
            -2,
            -1,
            0,
            1,
            2,
            3,
            7,
            i64::MAX as i128,
            i128::MAX,
        ];
        let ops = [
            (IntOp::FloorDiv, "floordiv"),
            (IntOp::Mod, "mod"),
            (IntOp::Add, "add_checked"),
            (IntOp::Mul, "mul_checked"),
        ];
        for (ti, ty) in INT_TYS
            .iter()
            .enumerate()
            .filter(|(_, t)| ["i64", "i128"].contains(t))
        {
            for (op, name) in ops {
                for a in edge {
                    for b in edge {
                        let want = crate::intrinsic_with_heap(
                            &format!("{name}_{ty}"),
                            &[Value::Int(a), Value::Int(b)],
                            usize::MAX,
                        );
                        let got = match int_op(op, ti as u8, a, b) {
                            Ok(Scalar::I(v)) => Some(Value::Int(v)),
                            Ok(_) => unreachable!("integer op"),
                            Err(_) => None,
                        };
                        assert_eq!(got, want.and_then(Result::ok), "{name}_{ty}({a}, {b})");
                    }
                }
            }
        }
    }

    /// An integer literal pattern meets a float by exact value (#4549): IEEE equality where the
    /// integer is exact as a float, and no match past the casts' saturation or for a NaN.
    #[test]
    fn an_integer_literal_meets_a_float_by_exact_value() {
        let two127 = -(i128::MIN as f64);
        let lit = |n: String| CPat::Lit(PatLit::new(&yan_core::ast::Literal::Int(n)));
        let int = |n: i128| lit(n.to_string());
        let wide = |n: u128| lit(n.to_string());
        let yes = [
            (int(1), Value::Float(1.0)),
            (int(0), Value::Float(-0.0)),
            (int(-3), Value::F32(-3.0)),
            (int(i128::MIN), Value::Float(-two127)),
            (wide(1 << 127), Value::Float(two127)),
        ];
        let no = [
            (int(1), Value::Float(1.5)),
            (int(0), Value::Float(f64::NAN)),
            (int(0), Value::Float(f64::INFINITY)),
            // `i128::MAX` is not exact as a float, so the float nearest it, 2^127, is not it.
            (int(i128::MAX), Value::Float(two127)),
            (int(i128::MIN), Value::Float(-2.0 * two127)),
            (wide(u128::MAX), Value::Float(2.0 * two127)),
            (int(-1), Value::Float(1.0)),
        ];
        for (p, v) in yes {
            assert!(matches(&p, &v), "{p:?} {v:?}");
        }
        for (p, v) in no {
            assert!(!matches(&p, &v), "{p:?} {v:?}");
        }
    }
}

#[cfg(test)]
mod allocation_tests {
    use super::*;
    use yan_std::registry::id::STD_TEXT_CONCAT;

    #[test]
    fn text_concat_budgets_the_string_and_its_rc_copy() {
        let mut out = std::io::sink();
        let program = Program {
            codes: Vec::new(),
            fns: Default::default(),
            methods: Default::default(),
            ranks: Default::default(),
        };
        let mut vm = Vm::new(program, Interp::new(&mut out));
        let header = 2 * size_of::<usize>();
        let args = [Value::Str("abcd".into()), Value::Str("efgh".into())];
        // Room for one copy of the 8 bytes and not two.
        vm.limit(crate::Limits {
            heap: 8 + header + 4,
            ..crate::Limits::default()
        });
        assert!(matches!(
            vm.check_allocation(STD_TEXT_CONCAT, &args),
            Err(Stop::Limit("heap"))
        ));
        vm.limit(crate::Limits {
            heap: 16 + header,
            ..crate::Limits::default()
        });
        assert!(vm.check_allocation(STD_TEXT_CONCAT, &args).is_ok());
    }
}

#[cfg(test)]
mod cancel_like_tests {
    use super::*;

    #[test]
    fn session_closed_ranks_like_cancelled() {
        for n in ["Cancelled", "SessionClosed"] {
            let v = Value::Data {
                name: n.into(),
                fields: Default::default(),
            };
            assert!(is_cancelled(&v), "{n}");
        }
    }
}

/// The panic of an operation that differs from the trace, whose failure `ReplayDiverged` has the
/// fields `fields`, in a function that does not declare it (R1201, R1202).
fn replay_panic<T>(fields: &[(crate::Sym, Value)]) -> R<T> {
    let text = |f: &str| match fields.iter().find(|(n, _)| &**n == f) {
        Some((_, Value::Str(s))) => s.to_string(),
        _ => String::new(),
    };
    let index = match fields.iter().find(|(n, _)| &**n == "index") {
        Some((_, Value::Int(i))) => *i,
        _ => 0,
    };
    crate::panic_fields(
        "diverged",
        yan_rt::panic_text::diverged(index, &text("task"), &text("expected"), &text("got")),
        vec![("index", Operand::Int(index))],
    )
}
