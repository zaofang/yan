//! Verification conditions from MIR (RFC 0203 D2, D4). The checker computes them itself: a walk
//! over each block's instructions in order, with each local holding a linear expression, a
//! pointer or a comparison, gives the facts of the path, the goal of each site and, at the end,
//! the state the target's invariant is read in.
//!
//! The hypotheses of a goal, numbered from 0, are in this order (D3):
//!
//! 1. the source block's invariant, in certificate order (none on the entry edge);
//! 2. the edge's branch condition, when it gives one (none for a site);
//! 3. the facts of the instructions before the edge or the site, in instruction order;
//! 4. `v - min >= 0` then `max - v >= 0` for each integer variable of a known type that items
//!    1 to 3 or the goal name, in [`Var`] order;
//! 5. `v >= 0` for each length variable they name, in [`Var`] order;
//! 6. the negated conclusion: `-c - 1 >= 0` for a conclusion `c >= 0`, or the facts whose
//!    conjunction a site's guard tests (`y = 0`; `x - min = 0` and `y + 1 = 0`).
//!
//! An equality `e = 0` in a target's invariant is two goals, `e >= 0` then `-e >= 0`.

use std::collections::{BTreeMap, BTreeSet};

use yan_mir::{BlockId, Func, Inst, IntTy, Local, Operand, RtFn, ScalarOp, Term, Ty};

use crate::cert::{EdgeKey, SiteKey, SiteKind};
use crate::linear::{Constraint, LinExpr, Var};

/// What the checker can say about a variable, for item 4 and 5 of the hypotheses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Int(IntTy),
    Len,
    /// A quotient or remainder, bounded only by its own facts.
    Free,
}

/// A goal the certificate must refute.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Obligation {
    /// The edge or site it belongs to.
    pub at: At,
    /// Its index among the goals there.
    pub goal: usize,
    /// The hypotheses, numbered from 0 in the order of the module docs.
    pub hyps: Vec<Constraint>,
    /// How many `$k` variables the walk introduced; a split may name `$0` to `$(fresh - 1)`.
    pub fresh: u32,
}

/// Where an obligation comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum At {
    /// An edge whose target has an invariant.
    Edge(EdgeKey),
    /// A site the certificate claims.
    Site(SiteKey),
}

/// Why no verification condition could be made.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VcError {
    /// A store or a writing atomic through a raw pointer (an integer address, as `core.ptr` makes
    /// one): the function gets no certificate (D4).
    RawStore {
        /// The block.
        block: BlockId,
        /// The instruction's index in the block.
        inst: u32,
    },
    /// An invariant on a block the function does not have.
    NoBlock(BlockId),
    /// An invariant names something other than `%n` of an integer local or `len(%n)` of a
    /// pointer local.
    BadVar(BlockId, Var),
    /// A claimed site is not an instruction with that guard, or not one the model can state
    /// (a `mul_checked` of two non-constants, an integer type wider than 64 bits).
    NoSite(SiteKey),
    /// A terminator of the lowered form (`par`, `suspend`, `task_end`, `unwind`).
    NotBackend(BlockId),
    /// Exact arithmetic left `i128` while making a condition.
    Overflow,
}

type R<T> = Result<T, VcError>;

fn range(t: IntTy) -> Option<(i128, i128)> {
    (1..=64).contains(&t.bits).then(|| t.range())
}

const I64: IntTy = IntTy {
    bits: 64,
    signed: true,
};

/// A comparison whose result a bool local holds (D4), with the locals it read.
#[derive(Clone, Debug)]
struct Cmp {
    op: ScalarOp,
    a: LinExpr,
    b: LinExpr,
    reads: Vec<Local>,
}

#[derive(Clone, Debug)]
enum Val {
    Int(LinExpr),
    /// A pointer, by symbol: local `n`'s entry value is symbol `n`.
    Ptr(u32),
    Bool(Option<Cmp>),
    Other,
}

/// The state of a walk over one block.
#[derive(Clone)]
struct Walk<'f> {
    f: &'f Func,
    /// Elements of `f.locals`: locals whose every definition is `list_at` or `list_data`.
    elem: &'f [bool],
    vals: Vec<Val>,
    /// The known list lengths, by pointer symbol.
    lens: BTreeMap<u32, LinExpr>,
    /// The pointer symbols known to be lists whose elements have at least one slot, the only
    /// lists a push makes longer: one of no slots keeps no words and its length stays 0
    /// (`yan_rt_list_push`, `yan_rt_list_len`).
    wide: BTreeSet<u32>,
    kinds: Vec<Kind>,
    next_ptr: u32,
    facts: Vec<Constraint>,
}

fn ge(e: LinExpr) -> Constraint {
    Constraint::ge(e)
}

fn ov<T>(x: Option<T>) -> R<T> {
    x.ok_or(VcError::Overflow)
}

impl<'f> Walk<'f> {
    fn new(f: &'f Func, elem: &'f [bool]) -> Walk<'f> {
        let mut lens = BTreeMap::new();
        let vals = f
            .locals
            .iter()
            .enumerate()
            .map(|(n, t)| {
                let n = n as u32;
                match t {
                    Ty::Int(_) => Val::Int(LinExpr::var(Var::Local(n))),
                    Ty::Ptr => {
                        lens.insert(n, LinExpr::var(Var::Len(n)));
                        Val::Ptr(n)
                    }
                    Ty::Bool => Val::Bool(None),
                    _ => Val::Other,
                }
            })
            .collect();
        Walk {
            f,
            elem,
            vals,
            lens,
            wide: BTreeSet::new(),
            kinds: Vec::new(),
            next_ptr: f.locals.len() as u32,
            facts: Vec::new(),
        }
    }

    fn ty(&self, l: Local) -> Option<Ty> {
        self.f.locals.get(l as usize).copied()
    }

    fn fresh(&mut self, k: Kind) -> LinExpr {
        self.kinds.push(k);
        LinExpr::var(Var::Fresh(self.kinds.len() as u32 - 1))
    }

    fn fresh_ptr(&mut self) -> u32 {
        self.next_ptr += 1;
        self.next_ptr - 1
    }

    /// The value of `op` read as an integer of type `t`; unknown when it is not one.
    fn int(&mut self, op: &Operand, t: IntTy) -> LinExpr {
        match op {
            Operand::Local(l) if self.ty(*l) == Some(Ty::Int(t)) => {
                if let Some(Val::Int(e)) = self.vals.get(*l as usize) {
                    return e.clone();
                }
            }
            Operand::Int(n) if range(t).is_some_and(|(lo, hi)| (lo..=hi).contains(n)) => {
                return LinExpr::constant(*n);
            }
            _ => {}
        }
        self.unknown_int(t)
    }

    fn unknown_int(&mut self, t: IntTy) -> LinExpr {
        self.fresh(if range(t).is_some() {
            Kind::Int(t)
        } else {
            Kind::Free
        })
    }

    fn ptr(&mut self, op: &Operand) -> u32 {
        match op {
            Operand::Local(l) => match self.vals.get(*l as usize) {
                Some(Val::Ptr(s)) => *s,
                _ => self.fresh_ptr(),
            },
            _ => self.fresh_ptr(),
        }
    }

    fn len(&mut self, s: u32) -> LinExpr {
        if let Some(e) = self.lens.get(&s) {
            return e.clone();
        }
        let e = self.fresh(Kind::Len);
        self.lens.insert(s, e.clone());
        e
    }

    fn set(&mut self, l: Local, v: Val) {
        for x in &mut self.vals {
            if let Val::Bool(Some(c)) = x
                && c.reads.contains(&l)
            {
                *x = Val::Bool(None);
            }
        }
        if let Some(slot) = self.vals.get_mut(l as usize) {
            *slot = v;
        }
    }

    fn unknown(&mut self, l: Local) {
        let v = match self.ty(l) {
            Some(Ty::Int(t)) => Val::Int(self.unknown_int(t)),
            Some(Ty::Ptr) => Val::Ptr(self.fresh_ptr()),
            Some(Ty::Bool) => Val::Bool(None),
            _ => Val::Other,
        };
        self.set(l, v);
    }

    fn havoc_pinned(&mut self) {
        let f = self.f;
        for l in f.pinned_locals() {
            self.unknown(l);
        }
    }

    /// Whether a store through `op` is a raw store: an integer address that is not an element
    /// slot of a list.
    fn raw(&self, op: &Operand) -> bool {
        match op {
            Operand::Local(l) => {
                !self.elem.get(*l as usize).copied().unwrap_or(false)
                    && self.ty(*l) != Some(Ty::Ptr)
            }
            _ => true,
        }
    }

    /// Whether lengths survive a store through `op`: it points at an element slot.
    fn elem_slot(&self, op: &Operand) -> bool {
        matches!(op, Operand::Local(l) if self.elem.get(*l as usize).copied().unwrap_or(false))
    }

    /// Apply instruction `i` of `block`; `sites` collects the goals of its check sites.
    fn step(
        &mut self,
        block: BlockId,
        i: u32,
        inst: &Inst,
        sites: &mut Vec<(SiteKey, Vec<Vec<Constraint>>, usize)>,
    ) -> R<()> {
        let mut site = |kind, goals: Vec<Vec<Constraint>>, prefix| {
            sites.push((
                SiteKey {
                    block,
                    inst: i,
                    kind,
                },
                goals,
                prefix,
            ))
        };
        let prefix = self.facts.len();
        match inst {
            Inst::Copy { dst, src } => {
                let v = match (self.ty(*dst), src) {
                    (Some(Ty::Int(t)), _) => {
                        // Exact only for a constant or a local of the same type.
                        let exact = match src {
                            Operand::Local(s) => self.ty(*s) == Some(Ty::Int(t)),
                            Operand::Int(_) => true,
                            _ => false,
                        };
                        if exact {
                            Val::Int(self.int(src, t))
                        } else {
                            Val::Int(self.unknown_int(t))
                        }
                    }
                    (Some(Ty::Ptr), Operand::Local(s)) if self.ty(*s) == Some(Ty::Ptr) => {
                        Val::Ptr(self.ptr(src))
                    }
                    (Some(Ty::Bool), Operand::Local(s)) if self.ty(*s) == Some(Ty::Bool) => {
                        self.vals[*s as usize].clone()
                    }
                    _ => {
                        self.unknown(*dst);
                        return Ok(());
                    }
                };
                self.set(*dst, v);
            }
            Inst::Scalar {
                dst,
                op,
                ty: Ty::Int(t),
                args,
            } if args.len() == 2 => {
                let t = *t;
                let a = self.int(&args[0], t);
                let b = self.int(&args[1], t);
                let bounds = range(t);
                let value = match op {
                    ScalarOp::AddChecked | ScalarOp::SubChecked | ScalarOp::MulChecked => {
                        let e = match op {
                            ScalarOp::AddChecked => Some(ov(a.add(&b))?),
                            ScalarOp::SubChecked => Some(ov(a.sub(&b))?),
                            _ => match (a.as_constant(), b.as_constant()) {
                                (Some(k), _) => Some(ov(b.scale(k))?),
                                (_, Some(k)) => Some(ov(a.scale(k))?),
                                _ => None,
                            },
                        };
                        if let (Some(e), Some((lo, hi))) = (&e, bounds) {
                            let low = ov(e.plus(ov(lo.checked_neg())?))?;
                            let high = ov(e.scale(-1).and_then(|x| x.plus(hi)))?;
                            site(
                                SiteKind::Overflow,
                                vec![
                                    vec![ge(ov(low.scale(-1).and_then(|x| x.plus(-1)))?)],
                                    vec![ge(ov(high.scale(-1).and_then(|x| x.plus(-1)))?)],
                                ],
                                prefix,
                            );
                            self.facts.push(ge(low));
                            self.facts.push(ge(high));
                        }
                        e
                    }
                    ScalarOp::FloorDiv | ScalarOp::Mod => {
                        if let Some((lo, _)) = bounds {
                            site(
                                SiteKind::DivZero,
                                vec![vec![Constraint::eq(b.clone())]],
                                prefix,
                            );
                            // Only a signed `floor_div` has this guard: `mod` gives 0 for MIN and
                            // -1 (yan-cg-cranelift `lib.rs`, the floor adjust and its guard).
                            if t.signed && *op == ScalarOp::FloorDiv {
                                let x = ov(a.plus(ov(lo.checked_neg())?))?;
                                let y = ov(b.plus(1))?;
                                site(
                                    SiteKind::DivOverflow,
                                    vec![vec![Constraint::eq(x), Constraint::eq(y)]],
                                    prefix,
                                );
                            }
                        }
                        match b.as_constant() {
                            Some(c) if c > 0 => {
                                let q = self.fresh(Kind::Free);
                                let r = self.fresh(Kind::Free);
                                // x = c*q + r and 0 <= r < c (R605).
                                let split = ov(a.add_scaled(&q, -c).and_then(|x| x.sub(&r)))?;
                                self.facts.push(Constraint::eq(split));
                                self.facts.push(ge(r.clone()));
                                self.facts
                                    .push(ge(ov(r.scale(-1).and_then(|x| x.plus(c - 1)))?));
                                Some(if *op == ScalarOp::FloorDiv { q } else { r })
                            }
                            _ => None,
                        }
                    }
                    ScalarOp::Eq
                    | ScalarOp::Ne
                    | ScalarOp::Lt
                    | ScalarOp::Le
                    | ScalarOp::Gt
                    | ScalarOp::Ge => {
                        if let Some(d) = dst
                            && self.ty(*d) == Some(Ty::Bool)
                        {
                            let reads = args
                                .iter()
                                .filter_map(|o| match o {
                                    Operand::Local(l) => Some(*l),
                                    _ => None,
                                })
                                .collect();
                            let c = Cmp {
                                op: *op,
                                a,
                                b,
                                reads,
                            };
                            self.set(*d, Val::Bool(Some(c)));
                            return Ok(());
                        }
                        None
                    }
                    _ => None,
                };
                if let Some(d) = dst {
                    match value {
                        Some(e) if self.ty(*d) == Some(Ty::Int(t)) => self.set(*d, Val::Int(e)),
                        _ => self.unknown(*d),
                    }
                }
            }
            Inst::Scalar { dst, .. } => {
                if let Some(d) = dst {
                    self.unknown(*d);
                }
            }
            Inst::Rt { dst, f, args } => {
                let mut result = None;
                match (f, args.as_slice()) {
                    (RtFn::ListAt, [l, idx, size]) => {
                        let s = self.ptr(l);
                        let i = self.int(idx, I64);
                        let len = self.len(s);
                        let upper = ov(len.sub(&i).and_then(|x| x.plus(-1)))?;
                        // `size` is what the list was made with (#3345). Elements of no bytes
                        // always take the runtime call, which no certificate removes.
                        if matches!(size, Operand::Int(n) if *n >= 1) {
                            self.wide.insert(s);
                            site(
                                SiteKind::Bounds,
                                vec![
                                    vec![ge(ov(i.scale(-1).and_then(|x| x.plus(-1)))?)],
                                    vec![ge(ov(i.sub(&len))?)],
                                ],
                                prefix,
                            );
                        }
                        self.facts.push(ge(i));
                        self.facts.push(ge(upper));
                    }
                    (RtFn::ListLen, [l]) => {
                        // The result is an `i64` value, with its type's range, equal to the length.
                        let s = self.ptr(l);
                        let len = self.len(s);
                        if dst.is_some_and(|d| self.ty(d) == Some(Ty::Int(I64))) {
                            let v = self.fresh(Kind::Int(I64));
                            self.facts.push(Constraint::eq(ov(v.sub(&len))?));
                            result = Some(Val::Int(v));
                        }
                    }
                    (RtFn::ListNew, [size, _]) => {
                        let s = self.fresh_ptr();
                        self.lens.insert(s, LinExpr::constant(0));
                        if matches!(size, Operand::Int(n) if *n >= 1) {
                            self.wide.insert(s);
                        }
                        result = Some(Val::Ptr(s));
                    }
                    (RtFn::ListPush, [l, _]) => {
                        // One more, for a list known to have elements of slots; otherwise unknown.
                        let s = self.ptr(l);
                        let n = if self.wide.contains(&s) {
                            Some(ov(self.len(s).plus(1))?)
                        } else {
                            None
                        };
                        self.lens.clear();
                        if let Some(n) = n {
                            self.lens.insert(s, n);
                        }
                    }
                    (RtFn::ListData, [_]) => {}
                    _ => self.lens.clear(),
                }
                self.havoc_pinned();
                if let Some(d) = dst {
                    let want = match &result {
                        Some(Val::Int(_)) => Ty::Int(I64),
                        _ => Ty::Ptr,
                    };
                    match result {
                        Some(v) if self.ty(*d) == Some(want) => self.set(*d, v),
                        _ => self.unknown(*d),
                    }
                }
            }
            Inst::Call { dst, .. } | Inst::CallIndirect { dst, .. } => {
                self.lens.clear();
                self.havoc_pinned();
                for d in dst {
                    self.unknown(*d);
                }
            }
            Inst::Load { dst, .. }
            | Inst::AddrOf { dst, .. }
            | Inst::Ptr { dst, .. }
            | Inst::Retag { ptr: dst, .. } => self.unknown(*dst),
            Inst::Store { ptr, .. } => {
                if self.raw(ptr) {
                    return Err(VcError::RawStore { block, inst: i });
                }
                if !self.elem_slot(ptr) {
                    self.lens.clear();
                }
                self.havoc_pinned();
            }
            Inst::Atomic { dst, op, ptr, .. } => {
                if *op != yan_mir::AtomicOp::Load && self.raw(ptr) {
                    return Err(VcError::RawStore { block, inst: i });
                }
                self.lens.clear();
                self.havoc_pinned();
                if let Some(d) = dst {
                    self.unknown(*d);
                }
            }
            Inst::Fence { .. }
            | Inst::Arm(_)
            | Inst::Move { .. }
            | Inst::Freeze { .. }
            | Inst::Thaw { .. } => {}
        }
        Ok(())
    }

    /// The fact a branch on `cond` gives when it is `taken` or not: a comparison of this block
    /// whose operands were not assigned since.
    fn branch_fact(&self, cond: &Operand, taken: bool) -> R<Option<Constraint>> {
        let Operand::Local(l) = cond else {
            return Ok(None);
        };
        let Some(Val::Bool(Some(c))) = self.vals.get(*l as usize) else {
            return Ok(None);
        };
        let (a, b) = (&c.a, &c.b);
        // `a - b - 1 >= 0` is `a > b`, and so on.
        let gt = |x: &LinExpr, y: &LinExpr| ov(x.sub(y).and_then(|e| e.plus(-1)));
        let ge_ = |x: &LinExpr, y: &LinExpr| ov(x.sub(y));
        Ok(Some(match (c.op, taken) {
            (ScalarOp::Lt, true) | (ScalarOp::Ge, false) => ge(gt(b, a)?),
            (ScalarOp::Lt, false) | (ScalarOp::Ge, true) => ge(ge_(a, b)?),
            (ScalarOp::Le, true) | (ScalarOp::Gt, false) => ge(ge_(b, a)?),
            (ScalarOp::Le, false) | (ScalarOp::Gt, true) => ge(gt(a, b)?),
            (ScalarOp::Eq, true) | (ScalarOp::Ne, false) => Constraint::eq(ge_(a, b)?),
            _ => return Ok(None),
        }))
    }

    /// `c` with `%n` and `len(%n)` read in this state.
    fn read(&mut self, c: &Constraint) -> R<LinExpr> {
        let mut out = LinExpr::constant(c.expr.constant_term());
        for &(v, k) in c.expr.terms() {
            let e = match v {
                Var::Local(n) => match self.vals.get(n as usize) {
                    Some(Val::Int(e)) => e.clone(),
                    _ => return Err(VcError::Overflow),
                },
                Var::Len(n) => match self.vals.get(n as usize) {
                    Some(Val::Ptr(s)) => {
                        let s = *s;
                        self.len(s)
                    }
                    _ => return Err(VcError::Overflow),
                },
                Var::Fresh(_) => return Err(VcError::Overflow),
            };
            out = ov(out.add_scaled(&e, k))?;
        }
        Ok(out)
    }

    fn kind(&self, v: Var) -> Option<Kind> {
        match v {
            Var::Local(n) => match self.ty(n) {
                Some(Ty::Int(t)) if range(t).is_some() => Some(Kind::Int(t)),
                _ => None,
            },
            Var::Len(_) => Some(Kind::Len),
            Var::Fresh(k) => self.kinds.get(k as usize).copied(),
        }
    }

    /// The hypotheses of one goal, in the order of the module docs.
    fn hyps(
        &self,
        head: &[Constraint],
        facts: &[Constraint],
        negated: &[Constraint],
    ) -> R<Vec<Constraint>> {
        let mut out: Vec<Constraint> = head.iter().chain(facts).cloned().collect();
        let vars: BTreeSet<Var> = out
            .iter()
            .chain(negated)
            .flat_map(|c| c.expr.vars())
            .collect();
        for &v in &vars {
            if let Some(Kind::Int(t)) = self.kind(v) {
                let (lo, hi) = t.range();
                let x = LinExpr::var(v);
                out.push(ge(ov(x.plus(ov(lo.checked_neg())?))?));
                out.push(ge(ov(x.scale(-1).and_then(|e| e.plus(hi)))?));
            }
        }
        for &v in &vars {
            if self.kind(v) == Some(Kind::Len) {
                out.push(ge(LinExpr::var(v)));
            }
        }
        out.extend(negated.iter().cloned());
        Ok(out)
    }
}

/// The goals of reaching a block whose invariant is `inv`: one per inequality, two per equality.
fn conclusions(w: &mut Walk, inv: &[Constraint]) -> R<Vec<Vec<Constraint>>> {
    let mut out = Vec::new();
    for c in inv {
        let e = w.read(c)?;
        out.push(vec![ge(ov(e.scale(-1).and_then(|x| x.plus(-1)))?)]);
        if c.eq {
            out.push(vec![ge(ov(e.plus(-1))?)]);
        }
    }
    Ok(out)
}

/// The locals whose every definition is `rt.list_at` or `rt.list_data`: a store through one
/// writes an element slot, which no list length lives in (D4).
fn elem_locals(f: &Func) -> Vec<bool> {
    let mut good = vec![false; f.locals.len()];
    let mut bad = vec![false; f.locals.len()];
    for l in 0..f.params.min(f.locals.len() as u32) {
        bad[l as usize] = true;
    }
    for l in f.pinned_locals() {
        if let Some(b) = bad.get_mut(l as usize) {
            *b = true;
        }
    }
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        let (dsts, ok): (Vec<Local>, bool) = match inst {
            Inst::Rt { dst, f, .. } => (
                dst.iter().copied().collect(),
                matches!(f, RtFn::ListAt | RtFn::ListData),
            ),
            Inst::Copy { dst, .. }
            | Inst::Load { dst, .. }
            | Inst::AddrOf { dst, .. }
            | Inst::Ptr { dst, .. }
            | Inst::Retag { ptr: dst, .. } => (vec![*dst], false),
            Inst::Scalar { dst, .. } | Inst::Atomic { dst, .. } => {
                (dst.iter().copied().collect(), false)
            }
            Inst::Call { dst, .. } | Inst::CallIndirect { dst, .. } => (dst.clone(), false),
            _ => (Vec::new(), false),
        };
        for d in dsts {
            if let (Some(g), Some(b)) = (good.get_mut(d as usize), bad.get_mut(d as usize)) {
                *g = true;
                *b |= !ok;
            }
        }
    }
    good.iter().zip(&bad).map(|(g, b)| *g && !b).collect()
}

/// The successors of a terminator, by slot, with the fact each edge gives.
fn edges(w: &Walk, b: BlockId, t: &Term) -> R<Vec<(BlockId, Option<Constraint>)>> {
    Ok(match t {
        Term::Jump(c) => vec![(*c, None)],
        Term::Branch { cond, then, els } => vec![
            (*then, w.branch_fact(cond, true)?),
            (*els, w.branch_fact(cond, false)?),
        ],
        Term::Switch {
            on,
            targets,
            otherwise,
        } => {
            let mut out = Vec::new();
            for (k, c) in targets.iter().enumerate() {
                let fact = match w.vals.get(*on as usize) {
                    Some(Val::Int(e)) => Some(Constraint::eq(ov(e.plus(-(k as i128)))?)),
                    _ => None,
                };
                out.push((*c, fact));
            }
            out.push((*otherwise, None));
            out
        }
        Term::Return(_)
        | Term::TailCall { .. }
        | Term::TailCallIndirect { .. }
        | Term::Panic(_)
        | Term::PanicFields { .. } => Vec::new(),
        Term::Par { .. } | Term::Suspend { .. } | Term::TaskEnd | Term::Unwind { .. } => {
            return Err(VcError::NotBackend(b));
        }
    })
}

fn push_goals(
    out: &mut Vec<Obligation>,
    w: &Walk,
    at: At,
    goals: Vec<Vec<Constraint>>,
    head: &[Constraint],
    facts: &[Constraint],
) -> R<()> {
    for (g, negated) in goals.into_iter().enumerate() {
        out.push(Obligation {
            at,
            goal: g,
            hyps: w.hyps(head, facts, &negated)?,
            fresh: w.kinds.len() as u32,
        });
    }
    Ok(())
}

/// Every goal of `f` under `invariants` with the sites in `claimed`, edges first (entry, then
/// by block and slot), then sites, each in goal order. The walk does not depend on which sites
/// are claimed, so `$k` names the same value for every claim.
pub fn obligations(
    f: &Func,
    invariants: &BTreeMap<BlockId, Vec<Constraint>>,
    claimed: &BTreeSet<SiteKey>,
) -> Result<Vec<Obligation>, VcError> {
    for (&b, facts) in invariants {
        if b as usize >= f.blocks.len() {
            return Err(VcError::NoBlock(b));
        }
        for v in facts.iter().flat_map(|c| c.expr.vars()) {
            let ok = match v {
                Var::Local(n) => matches!(f.locals.get(n as usize), Some(Ty::Int(_))),
                Var::Len(n) => f.locals.get(n as usize) == Some(&Ty::Ptr),
                Var::Fresh(_) => false,
            };
            if !ok {
                return Err(VcError::BadVar(b, v));
            }
        }
    }
    let elem = elem_locals(f);
    let none = Vec::new();
    let inv = |b: BlockId| invariants.get(&b).unwrap_or(&none);
    let mut out = Vec::new();
    let mut site_out = Vec::new();
    let mut w = Walk::new(f, &elem);
    let goals = conclusions(&mut w, inv(0))?;
    push_goals(&mut out, &w, At::Edge(EdgeKey::Entry), goals, &[], &[])?;
    let mut found = BTreeSet::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        let b = b as BlockId;
        let mut w = Walk::new(f, &elem);
        let mut sites = Vec::new();
        for (i, inst) in blk.insts.iter().enumerate() {
            w.step(b, i as u32, inst, &mut sites)?;
            for (key, goals, prefix) in sites.drain(..) {
                found.insert(key);
                if claimed.contains(&key) {
                    let facts = w.facts[..prefix].to_vec();
                    push_goals(&mut site_out, &w, At::Site(key), goals, inv(b), &facts)?;
                }
            }
        }
        for (slot, (target, fact)) in edges(&w, b, &blk.term)?.into_iter().enumerate() {
            let target_inv = inv(target);
            if target_inv.is_empty() {
                continue;
            }
            let mut exit = w.clone();
            let goals = conclusions(&mut exit, target_inv)?;
            let mut head = inv(b).clone();
            head.extend(fact);
            let at = At::Edge(EdgeKey::Out(b, slot as u32));
            push_goals(&mut out, &exit, at, goals, &head, &w.facts)?;
        }
    }
    if let Some(k) = claimed.iter().find(|k| !found.contains(k)) {
        return Err(VcError::NoSite(*k));
    }
    out.extend(site_out);
    Ok(out)
}

/// Every check site of `f` (D5), in block and instruction order, whether or not the model can
/// state its goal.
pub fn sites_of(f: &Func) -> Vec<SiteKey> {
    let mut out = Vec::new();
    for (b, blk) in f.blocks.iter().enumerate() {
        for (i, inst) in blk.insts.iter().enumerate() {
            let at = |kind| SiteKey {
                block: b as BlockId,
                inst: i as u32,
                kind,
            };
            match inst {
                Inst::Rt {
                    f: RtFn::ListAt, ..
                } => out.push(at(SiteKind::Bounds)),
                Inst::Scalar { op, ty, .. } => match op {
                    ScalarOp::AddChecked | ScalarOp::SubChecked | ScalarOp::MulChecked => {
                        out.push(at(SiteKind::Overflow))
                    }
                    ScalarOp::FloorDiv | ScalarOp::Mod => {
                        out.push(at(SiteKind::DivZero));
                        if *op == ScalarOp::FloorDiv && matches!(ty, Ty::Int(t) if t.signed) {
                            out.push(at(SiteKind::DivOverflow));
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }
    out
}
