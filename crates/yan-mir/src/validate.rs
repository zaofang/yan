//! The MIR validator (RFC 0097 D7). It checks the invariants a code generator relies on and
//! reports each violation with an I-code naming the rule, over parsed or in-memory MIR.

use std::fmt::{self, Display, Formatter};

use yan_core::budget::Work;

use crate::{BlockId, Func, Inst, Loc, Local, Operand, Program, Term, Ty};

/// The most entry-set bits the definedness check (R1117) keeps for one function: reachable
/// blocks times the locals some reachable block reads before writing (R1434). A function over it
/// is reported with I108 instead of being checked.
pub const DEFS_BUDGET: usize = 1 << 26;

/// The form a program is in: backends read [`Form::Backend`], which is after the task transform.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Between lowering and the task transform: `Par`, `Suspend`, `TaskEnd` and `Unwind` allowed.
    Lowered,
    /// What backends read: none of the four.
    Backend,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// A local, function, string or pinned-group member does not exist; `main` is not a
    /// `unit`-returning function without parameters; `lines` and `insts` differ in length.
    Id,
    /// A function has no entry block, or a terminator names a block that does not exist.
    Target,
    /// A local is read on a path where nothing wrote it.
    UseBeforeDef,
    /// A call or tail call passes the wrong number of arguments or binds the wrong number of
    /// results; a runtime call passes other than its [`crate::RtFn::arity`] operands.
    Arity,
    /// An argument, result or returned value has a type the callee or the function does not.
    Type,
    /// `Par`, `Suspend`, `TaskEnd` or `Unwind` in the backend form.
    PreTransform,
    /// `AddrOf` of a local that no pinned value holds, a local in two of them, or a cell outside
    /// its value.
    Pinned,
    /// The definedness check would keep more than [`DEFS_BUDGET`] entry-set bits.
    DefsBudget,
}

impl Rule {
    pub fn code(self) -> &'static str {
        match self {
            Rule::Id => "I101",
            Rule::Target => "I102",
            Rule::UseBeforeDef => "I103",
            Rule::Arity => "I104",
            Rule::Type => "I105",
            Rule::PreTransform => "I106",
            Rule::Pinned => "I107",
            Rule::DefsBudget => "I108",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Violation {
    pub rule: Rule,
    pub func: String,
    pub block: Option<BlockId>,
    /// Index of the instruction; `None` for the terminator and for function-level facts.
    pub inst: Option<usize>,
    pub message: String,
}

impl Display for Violation {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        write!(f, "{}: fn \"{}\"", self.rule.code(), self.func)?;
        if let Some(b) = self.block {
            write!(f, " bb{b}")?;
            if let Some(i) = self.inst {
                write!(f, " inst {i}")?;
            }
        }
        write!(f, ": {}", self.message)
    }
}

impl Program {
    /// Every violation of the validator's rules, in function, block, instruction order.
    pub fn validate(&self, form: Form) -> Vec<Violation> {
        let mut out = Vec::new();
        self.check_main(&mut out);
        for f in &self.funcs {
            Checker {
                p: self,
                f,
                form,
                out: &mut out,
            }
            .run();
        }
        out
    }

    fn check_main(&self, out: &mut Vec<Violation>) {
        let bad = |message: String| Violation {
            rule: Rule::Id,
            func: "main".into(),
            block: None,
            inst: None,
            message,
        };
        if let Some(main) = self.main {
            match self.funcs.get(main as usize) {
                None => out.push(bad(format!("main names fn{main}, which does not exist"))),
                Some(m) if m.params != 0 || m.ret != [Ty::Unit] => out.push(bad(format!(
                    "main fn{main} must take no parameters and return unit"
                ))),
                Some(_) => {}
            }
        }
        for e in &self.exports {
            if e.func as usize >= self.funcs.len() {
                out.push(bad(format!(
                    "export {:?} names fn{}, which does not exist",
                    e.symbol, e.func
                )));
            }
        }
    }
}

struct Checker<'a> {
    p: &'a Program,
    f: &'a Func,
    form: Form,
    out: &'a mut Vec<Violation>,
}

/// Whether an operand of this type can stand where a slot of type `want` is read. Integer
/// literals carry no width, so they fit any integer slot, and a pointer slot as a dead filler.
fn fits(got: Option<Ty>, op: &Operand, want: Ty) -> bool {
    match op {
        Operand::Int(_) => matches!(want, Ty::Int(_) | Ty::Ptr),
        _ => got.is_none_or(|g| g == want),
    }
}

fn successors(t: &Term) -> Vec<BlockId> {
    match t {
        Term::Jump(b) => vec![*b],
        Term::Branch { then, els, .. } => vec![*then, *els],
        Term::Switch {
            targets, otherwise, ..
        } => targets.iter().copied().chain([*otherwise]).collect(),
        Term::Par { tasks, join } => tasks.iter().copied().chain([*join]).collect(),
        Term::Suspend { resume } => vec![*resume],
        Term::Unwind { drops } => vec![*drops],
        Term::Return(_)
        | Term::TailCall { .. }
        | Term::TailCallIndirect { .. }
        | Term::Panic(_)
        | Term::PanicFields { .. }
        | Term::TaskEnd => {
            vec![]
        }
    }
}

impl Checker<'_> {
    fn report(&mut self, rule: Rule, block: Option<BlockId>, inst: Option<usize>, message: String) {
        self.out.push(Violation {
            rule,
            func: self.f.name.clone(),
            block,
            inst,
            message,
        });
    }

    fn run(&mut self) {
        let f = self.f;
        if f.params as usize > f.locals.len() {
            self.report(
                Rule::Id,
                None,
                None,
                format!("{} parameters but {} locals", f.params, f.locals.len()),
            );
        }
        self.pinned();
        self.lists();
        self.inout();
        if f.blocks.is_empty() {
            self.report(Rule::Target, None, None, "no entry block".into());
            return;
        }
        for (b, blk) in f.blocks.iter().enumerate() {
            let b = b as BlockId;
            if blk.lines.len() != blk.insts.len() {
                self.report(
                    Rule::Id,
                    Some(b),
                    None,
                    "`lines` and `insts` differ in length".into(),
                );
            }
            for (i, inst) in blk.insts.iter().enumerate() {
                self.inst(b, i, inst);
            }
            self.term(b, &blk.term);
        }
        self.defs();
    }

    /// Each `inout` slot is a parameter, in ascending order, and its final value fills one of the
    /// last results with the parameter's type.
    fn inout(&mut self) {
        let f = self.f;
        let n = f.inout.len();
        if !f.inout.windows(2).all(|w| w[0] < w[1])
            || f.inout.iter().any(|l| *l >= f.params)
            || n > f.ret.len()
        {
            let s: Vec<String> = f.inout.iter().map(|l| format!("%{l}")).collect();
            let msg = format!(
                "`inout` {} are not ascending parameters with results",
                s.join(", ")
            );
            self.report(Rule::Id, None, None, msg);
            return;
        }
        for (l, r) in f.inout.iter().zip(&f.ret[f.ret.len() - n..]) {
            let t = f.locals[*l as usize];
            if t != *r {
                let msg = format!("`inout` %{l} of type {t} returns as {r}");
                self.report(Rule::Type, None, None, msg);
            }
        }
    }

    fn pinned(&mut self) {
        let mut seen = vec![false; self.f.locals.len()];
        for l in self.f.pinned_locals() {
            match seen.get_mut(l as usize) {
                None => self.report(Rule::Id, None, None, format!("pinned %{l} is not a local")),
                Some(s) if *s => self.report(
                    Rule::Pinned,
                    None,
                    None,
                    format!("%{l} is in two pinned groups"),
                ),
                Some(s) => *s = true,
            }
        }
        for p in &self.f.pinned {
            for (l, at) in &p.slots {
                if at.offset.saturating_add(at.size.into()) > p.size {
                    let msg = format!("%{l}{at} is outside a value of {} bytes", p.size);
                    self.report(Rule::Pinned, None, None, msg);
                }
            }
        }
    }

    fn lists(&mut self) {
        for &l in &self.f.lists {
            match self.local_ty(l) {
                None => self.report(Rule::Id, None, None, format!("list %{l} is not a local")),
                Some(t) if t != Ty::Ptr => {
                    self.report(Rule::Type, None, None, format!("list %{l} is a {t}"));
                }
                Some(_) if self.is_pinned(l) => {
                    self.report(Rule::Pinned, None, None, format!("list %{l} is pinned"));
                }
                Some(_) => {}
            }
        }
    }

    fn is_pinned(&self, l: Local) -> bool {
        self.f.pinned_locals().any(|p| p == l)
    }

    fn local_ty(&self, l: Local) -> Option<Ty> {
        self.f.locals.get(l as usize).copied()
    }

    fn operand_ty(&self, o: &Operand) -> Option<Ty> {
        match o {
            Operand::Local(l) => self.local_ty(*l),
            Operand::Int(_) => None,
            Operand::F64(_) => Some(Ty::F64),
            Operand::Bool(_) => Some(Ty::Bool),
            Operand::Unit => Some(Ty::Unit),
            Operand::Str(_) | Operand::Func(_) | Operand::CFunc(_) => Some(Ty::Ptr),
        }
    }

    fn operand(&mut self, b: BlockId, i: Option<usize>, o: &Operand) {
        match o {
            Operand::Local(l) if self.local_ty(*l).is_none() => {
                self.report(Rule::Id, Some(b), i, format!("%{l} is not a local"));
            }
            Operand::Str(s) if *s as usize >= self.p.strings.len() => {
                self.report(Rule::Id, Some(b), i, format!("string {s} does not exist"));
            }
            Operand::Func(g) | Operand::CFunc(g) if *g as usize >= self.p.funcs.len() => {
                self.report(Rule::Id, Some(b), i, format!("{o} does not exist"));
            }
            _ => {}
        }
    }

    fn dst(&mut self, b: BlockId, i: Option<usize>, l: Local) {
        if self.local_ty(l).is_none() {
            self.report(Rule::Id, Some(b), i, format!("%{l} is not a local"));
        }
    }

    fn inst(&mut self, b: BlockId, i: usize, inst: &Inst) {
        let at = Some(i);
        for o in operands(inst) {
            self.operand(b, at, o);
        }
        for l in dsts(inst) {
            self.dst(b, at, l);
        }
        match inst {
            Inst::Call { dst, func, args } => match self.p.funcs.get(*func as usize) {
                None => self.report(Rule::Id, Some(b), at, format!("fn{func} does not exist")),
                Some(g) => {
                    let params: Vec<Ty> =
                        g.locals.iter().take(g.params as usize).copied().collect();
                    self.signature(b, at, &format!("fn{func}"), dst, args, &params, &g.ret);
                }
            },
            Inst::CallIndirect {
                dst,
                args,
                params,
                ret,
                ..
            } => {
                self.signature(b, at, "indirect callee", dst, args, params, ret);
            }
            Inst::Rt { dst, f, args } => {
                if args.len() != f.arity() {
                    self.report(
                        Rule::Arity,
                        Some(b),
                        at,
                        format!(
                            "rt.{} takes {} arguments, got {}",
                            f.mnemonic(),
                            f.arity(),
                            args.len()
                        ),
                    );
                }
                let bound = usize::from(dst.is_some());
                if bound != f.results() {
                    self.report(
                        Rule::Arity,
                        Some(b),
                        at,
                        format!(
                            "rt.{} returns {} values, {bound} bound",
                            f.mnemonic(),
                            f.results()
                        ),
                    );
                }
            }
            Inst::Freeze { owner, .. } | Inst::Thaw { owner } => {
                if self.local_ty(*owner).is_none() {
                    self.report(Rule::Id, Some(b), at, format!("%{owner} is not a local"));
                }
            }
            Inst::AddrOf { local, .. } => {
                if self.local_ty(*local).is_none() {
                    self.report(Rule::Id, Some(b), at, format!("%{local} is not a local"));
                } else if !self.is_pinned(*local) {
                    self.report(
                        Rule::Pinned,
                        Some(b),
                        at,
                        format!("address of %{local}, which is not pinned"),
                    );
                }
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn signature(
        &mut self,
        b: BlockId,
        i: Option<usize>,
        callee: &str,
        dst: &[Local],
        args: &[Operand],
        params: &[Ty],
        ret: &[Ty],
    ) {
        if args.len() != params.len() {
            self.report(
                Rule::Arity,
                Some(b),
                i,
                format!(
                    "{callee} takes {} arguments, got {}",
                    params.len(),
                    args.len()
                ),
            );
        } else {
            for (n, (a, want)) in args.iter().zip(params).enumerate() {
                if !fits(self.operand_ty(a), a, *want) {
                    self.report(
                        Rule::Type,
                        Some(b),
                        i,
                        format!("argument {n} of {callee} is not {want}"),
                    );
                }
            }
        }
        if dst.len() != ret.len() {
            self.report(
                Rule::Arity,
                Some(b),
                i,
                format!("{callee} returns {} values, {} bound", ret.len(), dst.len()),
            );
        } else {
            for (n, (d, want)) in dst.iter().zip(ret).enumerate() {
                if self.local_ty(*d).is_some_and(|t| t != *want) {
                    self.report(
                        Rule::Type,
                        Some(b),
                        i,
                        format!("result {n} of {callee} is {want}, %{d} is not"),
                    );
                }
            }
        }
    }

    fn term(&mut self, b: BlockId, t: &Term) {
        for o in term_operands(t) {
            self.operand(b, None, o);
        }
        for s in successors(t) {
            if s as usize >= self.f.blocks.len() {
                self.report(
                    Rule::Target,
                    Some(b),
                    None,
                    format!("target bb{s} does not exist"),
                );
            }
        }
        if let Term::Switch { on, .. } = t
            && self.local_ty(*on).is_none()
        {
            self.report(Rule::Id, Some(b), None, format!("%{on} is not a local"));
        }
        if self.form == Form::Backend
            && matches!(
                t,
                Term::Par { .. } | Term::Suspend { .. } | Term::TaskEnd | Term::Unwind { .. }
            )
        {
            self.report(
                Rule::PreTransform,
                Some(b),
                None,
                "terminator exists only before the task transform".into(),
            );
        }
        match t {
            Term::Return(vals) => {
                let ret = &self.f.ret;
                if vals.len() != ret.len() {
                    self.report(
                        Rule::Arity,
                        Some(b),
                        None,
                        format!(
                            "returns {} values, the function has {}",
                            vals.len(),
                            ret.len()
                        ),
                    );
                } else {
                    for (n, (v, want)) in vals.iter().zip(ret.clone()).enumerate() {
                        if !fits(self.operand_ty(v), v, want) {
                            self.report(
                                Rule::Type,
                                Some(b),
                                None,
                                format!("returned value {n} is not {want}"),
                            );
                        }
                    }
                }
            }
            Term::TailCall { func, args } => {
                match self.p.funcs.get(*func as usize) {
                    None => {
                        self.report(Rule::Id, Some(b), None, format!("fn{func} does not exist"))
                    }
                    Some(g) => {
                        let params: Vec<Ty> =
                            g.locals.iter().take(g.params as usize).copied().collect();
                        if g.ret != self.f.ret {
                            self.report(Rule::Type, Some(b), None, format!("tail call of fn{func}, whose results differ from this function's"));
                        }
                        self.signature(b, None, &format!("fn{func}"), &[], args, &params, &[]);
                    }
                }
            }
            Term::TailCallIndirect {
                args, params, ret, ..
            } => {
                if *ret != self.f.ret {
                    self.report(
                        Rule::Type,
                        Some(b),
                        None,
                        "indirect tail call whose results differ from this function's".into(),
                    );
                }
                self.signature(b, None, "indirect callee", &[], args, params, &[]);
            }
            Term::PanicFields { msg: Some(m), .. } if !fits(self.operand_ty(m), m, Ty::Ptr) => {
                self.report(
                    Rule::Type,
                    Some(b),
                    None,
                    "panic message is not a ptr (a `Str`)".into(),
                );
            }
            _ => {}
        }
    }

    /// Forward must-defined analysis: a local read must be written on every path from the entry.
    /// Pinned locals are written through their address, and `unit` locals carry no value, so both
    /// count as defined throughout. Each reachable block keeps one entry set over only the locals
    /// that some reachable block reads before writing; the others are never read unwritten. The
    /// sets are charged against [`DEFS_BUDGET`] before they are allocated.
    fn defs(&mut self) {
        let f = self.f;
        let nb = f.blocks.len();
        let reach = reachable(f);
        let (slot, d) = tracked(f, &reach);
        if d == 0 {
            return;
        }
        let r = reach.iter().filter(|r| **r).count();
        if !Work::new(DEFS_BUDGET).product(r, d) {
            self.report(
                Rule::DefsBudget,
                None,
                None,
                format!(
                    "the definedness check needs {r} blocks x {d} locals, over its budget of {DEFS_BUDGET}"
                ),
            );
            return;
        }
        let at = |l: Local| slot.get(l as usize).copied().flatten();
        let mut entry: Vec<Option<Bits>> = vec![None; nb];
        entry[0] = Some(Bits::empty(d));
        let mut work = vec![0usize];
        while let Some(b) = work.pop() {
            let mut cur = entry[b].clone().expect("queued blocks have a state");
            for inst in &f.blocks[b].insts {
                for i in dsts(inst).into_iter().filter_map(at) {
                    cur.insert(i);
                }
            }
            for s in successors(&f.blocks[b].term) {
                let s = s as usize;
                match entry.get_mut(s) {
                    None => {}
                    Some(e @ None) => {
                        *e = Some(cur.clone());
                        work.push(s);
                    }
                    Some(Some(old)) => {
                        if old.intersect(&cur) {
                            work.push(s);
                        }
                    }
                }
            }
        }
        let unwritten = |cur: &Bits, l: Local| at(l).is_some_and(|i| !cur.contains(i));
        for (b, state) in entry.into_iter().enumerate() {
            let Some(mut cur) = state else { continue };
            for (i, inst) in f.blocks[b].insts.iter().enumerate() {
                for l in uses(inst) {
                    if unwritten(&cur, l) {
                        self.report(
                            Rule::UseBeforeDef,
                            Some(b as BlockId),
                            Some(i),
                            format!("%{l} read before it is written on some path"),
                        );
                    }
                }
                for i in dsts(inst).into_iter().filter_map(at) {
                    cur.insert(i);
                }
            }
            for l in term_operands(&f.blocks[b].term)
                .filter_map(local_of)
                .chain(switch_on(&f.blocks[b].term))
            {
                if unwritten(&cur, l) {
                    self.report(
                        Rule::UseBeforeDef,
                        Some(b as BlockId),
                        None,
                        format!("%{l} read before it is written on some path"),
                    );
                }
            }
        }
    }
}

/// The blocks reachable from the entry over terminator edges that name a block.
fn reachable(f: &Func) -> Vec<bool> {
    let nb = f.blocks.len();
    let mut seen = vec![false; nb];
    let mut stack = vec![0usize];
    seen[0] = true;
    while let Some(b) = stack.pop() {
        for s in successors(&f.blocks[b].term) {
            let s = s as usize;
            if s < nb && !seen[s] {
                seen[s] = true;
                stack.push(s);
            }
        }
    }
    seen
}

/// The definedness check's domain: for each local, its bit index if some reachable block reads it
/// before writing it and it does not count as written from the entry (a parameter, a `unit`
/// local or a pinned local), and the number of such locals.
fn tracked(f: &Func, reach: &[bool]) -> (Vec<Option<usize>>, usize) {
    let n = f.locals.len();
    let mut written = vec![false; n];
    for (l, w) in written.iter_mut().enumerate() {
        *w = l < f.params as usize || f.locals[l] == Ty::Unit;
    }
    for l in f.pinned_locals() {
        if let Some(w) = written.get_mut(l as usize) {
            *w = true;
        }
    }
    let mut slot: Vec<Option<usize>> = vec![None; n];
    let mut d = 0;
    // The block (plus one) that last wrote each local, so a block is read in one pass.
    let mut stamp = vec![0usize; n];
    let mut read = |l: Local, stamp: &[usize], tag: usize| {
        let l = l as usize;
        if l < n && !written[l] && stamp[l] != tag && slot[l].is_none() {
            slot[l] = Some(d);
            d += 1;
        }
    };
    for (b, blk) in f.blocks.iter().enumerate() {
        if !reach[b] {
            continue;
        }
        let tag = b + 1;
        for inst in &blk.insts {
            for l in uses(inst) {
                read(l, &stamp, tag);
            }
            for l in dsts(inst) {
                if let Some(s) = stamp.get_mut(l as usize) {
                    *s = tag;
                }
            }
        }
        for l in term_operands(&blk.term)
            .filter_map(local_of)
            .chain(switch_on(&blk.term))
        {
            read(l, &stamp, tag);
        }
    }
    (slot, d)
}

/// A set of indices below a fixed bound, one bit each.
#[derive(Clone)]
struct Bits(Vec<u64>);

impl Bits {
    fn empty(n: usize) -> Bits {
        Bits(vec![0; n.div_ceil(64)])
    }

    fn contains(&self, i: usize) -> bool {
        self.0[i / 64] >> (i % 64) & 1 == 1
    }

    fn insert(&mut self, i: usize) {
        self.0[i / 64] |= 1 << (i % 64);
    }

    /// Keeps only the indices `other` holds too; whether any was removed.
    fn intersect(&mut self, other: &Bits) -> bool {
        let mut changed = false;
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            changed |= *a & !b != 0;
            *a &= b;
        }
        changed
    }
}

fn local_of(o: &Operand) -> Option<Local> {
    match o {
        Operand::Local(l) => Some(*l),
        _ => None,
    }
}

fn switch_on(t: &Term) -> Option<Local> {
    match t {
        Term::Switch { on, .. } => Some(*on),
        _ => None,
    }
}

pub fn term_operands(t: &Term) -> Box<dyn Iterator<Item = &Operand> + '_> {
    match t {
        Term::Branch { cond, .. } => Box::new(std::iter::once(cond)),
        Term::Return(v) | Term::TailCall { args: v, .. } => Box::new(v.iter()),
        Term::TailCallIndirect { code, args, .. } => Box::new(std::iter::once(code).chain(args)),
        Term::PanicFields { fields, msg, .. } => {
            Box::new(fields.iter().flat_map(|(a, b)| [a, b]).chain(msg))
        }
        _ => Box::new(std::iter::empty()),
    }
}

pub fn operands(i: &Inst) -> Vec<&Operand> {
    match i {
        Inst::Copy { src, .. } => vec![src],
        Inst::Scalar { args, .. } | Inst::Call { args, .. } | Inst::Rt { args, .. } => {
            args.iter().collect()
        }
        Inst::CallIndirect { code, args, .. } => std::iter::once(code).chain(args).collect(),
        Inst::Load { ptr, .. } => vec![ptr],
        Inst::Store { ptr, src, .. } => vec![ptr, src],
        Inst::Atomic { ptr, args, .. } => std::iter::once(ptr).chain(args).collect(),
        Inst::Move { places } => places
            .iter()
            .filter_map(|p| match p {
                Loc::Mem { ptr, .. } => Some(ptr),
                Loc::Local(_) => None,
            })
            .collect(),
        Inst::Ptr { ptr, from, .. } => std::iter::once(ptr).chain(from).collect(),
        Inst::Freeze { ptr, .. } => vec![ptr],
        Inst::AddrOf { .. }
        | Inst::Fence { .. }
        | Inst::Arm(_)
        | Inst::Thaw { .. }
        | Inst::Retag { .. } => vec![],
    }
}

pub(crate) fn dsts(i: &Inst) -> Vec<Local> {
    match i {
        Inst::Copy { dst, .. }
        | Inst::Load { dst, .. }
        | Inst::AddrOf { dst, .. }
        | Inst::Ptr { dst, .. }
        | Inst::Retag { ptr: dst, .. } => vec![*dst],
        Inst::Scalar { dst, .. } | Inst::Rt { dst, .. } | Inst::Atomic { dst, .. } => {
            dst.iter().copied().collect()
        }
        Inst::Call { dst, .. } | Inst::CallIndirect { dst, .. } => dst.clone(),
        Inst::Store { .. }
        | Inst::Fence { .. }
        | Inst::Arm(_)
        | Inst::Move { .. }
        | Inst::Freeze { .. }
        | Inst::Thaw { .. } => vec![],
    }
}

/// The locals an instruction reads: its local operands, and a moved local.
fn uses(i: &Inst) -> Vec<Local> {
    let mut v: Vec<Local> = operands(i).into_iter().filter_map(local_of).collect();
    if let Inst::Retag { ptr, .. } = i {
        v.push(*ptr);
    }
    if let Inst::Move { places } = i {
        v.extend(places.iter().filter_map(|p| match p {
            Loc::Local(l) => Some(*l),
            Loc::Mem { .. } => None,
        }));
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Block;

    fn rules(text: &str, form: Form) -> Vec<Rule> {
        let p = Program::parse(text).expect("parses");
        p.validate(form).into_iter().map(|v| v.rule).collect()
    }

    fn body(funcs: &str) -> String {
        format!("mir 1\nmain fn0\nstr 0 \"s\"\n\n{funcs}")
    }

    const MAIN: &str = "fn 0 \"main\"() -> (unit) {\nbb0:\n  ret ()\n}\n";

    #[test]
    fn minimal_program_is_valid() {
        assert!(rules(&body(MAIN), Form::Backend).is_empty());
    }

    #[test]
    fn missing_main_signature_is_an_id_error() {
        let t = body("fn 0 \"main\"(i64) -> (unit) {\nbb0:\n  ret ()\n}\n");
        assert_eq!(rules(&t, Form::Backend), [Rule::Id]);
    }

    #[test]
    fn local_out_of_range_is_an_id_error() {
        let t = body("fn 0 \"main\"() -> (unit) {\nbb0:\n  %9 = copy 1\n  ret ()\n}\n");
        assert!(rules(&t, Form::Backend).contains(&Rule::Id));
    }

    #[test]
    fn string_out_of_range_is_an_id_error() {
        let t = body("fn 0 \"main\"() -> (unit) {\nbb0:\n  rt.print(s7)\n  ret ()\n}\n");
        assert!(rules(&t, Form::Backend).contains(&Rule::Id));
    }

    #[test]
    fn branch_to_a_missing_block_is_a_target_error() {
        let t = body("fn 0 \"main\"() -> (unit) {\nbb0:\n  jump bb4\n}\n");
        assert_eq!(rules(&t, Form::Backend), [Rule::Target]);
    }

    #[test]
    fn switch_target_out_of_range_is_a_target_error() {
        let t = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\nbb0:\n  %0 = copy 0\n  switch %0 [bb0, bb3] else bb0\n}\n",
        );
        assert_eq!(rules(&t, Form::Backend), [Rule::Target]);
    }

    #[test]
    fn an_inout_slot_must_be_a_parameter_returned_with_its_type() {
        let f = "fn 1 \"f\"(inout i64) -> (i64) {\nbb0:\n  ret %0\n}\n";
        let rules_of = |f: &str| rules(&body(&format!("{MAIN}\n{f}")), Form::Backend);
        assert!(rules_of(f).is_empty());
        let ty = f
            .replace("-> (i64)", "-> (f64)")
            .replace("ret %0", "ret 1.5");
        assert_eq!(rules_of(&ty), [Rule::Type]);
        let none = f.replace("-> (i64)", "-> ()").replace("ret %0", "ret");
        assert_eq!(rules_of(&none), [Rule::Id]);
    }

    #[test]
    fn a_missing_switch_otherwise_is_a_target_error() {
        let t = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\nbb0:\n  %0 = copy 0\n  switch %0 [bb0] else bb2\n}\n",
        );
        assert_eq!(rules(&t, Form::Backend), [Rule::Target]);
    }

    #[test]
    fn read_before_write_is_reported_and_a_write_on_every_path_is_not() {
        let bad = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\n  local %1: i64\nbb0:\n  %1 = copy %0\n  ret ()\n}\n",
        );
        assert_eq!(rules(&bad, Form::Backend), [Rule::UseBeforeDef]);
        let one_arm = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\n  local %1: i64\nbb0:\n  br true, bb1, bb2\nbb1:\n  %0 = copy 1\n  jump bb2\nbb2:\n  %1 = copy %0\n  ret ()\n}\n",
        );
        assert_eq!(rules(&one_arm, Form::Backend), [Rule::UseBeforeDef]);
        let both = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\n  local %1: i64\nbb0:\n  br true, bb1, bb2\nbb1:\n  %0 = copy 1\n  jump bb3\nbb2:\n  %0 = copy 2\n  jump bb3\nbb3:\n  %1 = copy %0\n  ret ()\n}\n",
        );
        assert!(rules(&both, Form::Backend).is_empty());
    }

    /// `k` locals none of which `main` writes, all read in the last of `blocks` chained blocks.
    fn chain(blocks: usize, k: usize, write_first: bool) -> String {
        let mut t = String::from("fn 0 \"main\"() -> (unit) {\n");
        for l in 0..=k {
            t += &format!("  local %{l}: i64\n");
        }
        for b in 0..blocks - 1 {
            t += &format!("bb{b}:\n  jump bb{}\n", b + 1);
        }
        t += &format!("bb{}:\n", blocks - 1);
        for l in 1..=k {
            if write_first {
                t += &format!("  %{l} = copy 1\n");
            }
            t += &format!("  %0 = copy %{l}\n");
        }
        t += "  ret ()\n}\n";
        body(&t)
    }

    #[test]
    fn a_function_over_the_definedness_budget_is_reported_and_not_checked() {
        let k = DEFS_BUDGET.isqrt();
        let at = rules(&chain(k, k, false), Form::Backend);
        assert_eq!(at.len(), k);
        assert!(at.iter().all(|r| *r == Rule::UseBeforeDef));
        let over = Program::parse(&chain(k + 1, k, false))
            .expect("parses")
            .validate(Form::Backend);
        assert_eq!(over.len(), 1);
        assert_eq!(
            over[0].to_string(),
            format!(
                "I108: fn \"main\": the definedness check needs {} blocks x {k} locals, over its budget of {DEFS_BUDGET}",
                k + 1
            )
        );
    }

    #[test]
    fn locals_read_only_after_a_write_in_their_block_cost_nothing() {
        let k = DEFS_BUDGET.isqrt();
        assert_eq!(rules(&chain(k + 1, k, true), Form::Backend), []);
    }

    /// The definedness check as it was before R1434: a full vector of locals per block.
    fn reference_defs(f: &Func) -> Vec<(usize, Option<usize>, Local)> {
        let n = f.locals.len();
        let nb = f.blocks.len();
        let pinned = |l: usize| f.pinned_locals().any(|p| p as usize == l);
        let mut entry: Vec<Option<Vec<bool>>> = vec![None; nb];
        entry[0] = Some(
            (0..n)
                .map(|l| l < f.params as usize || f.locals[l] == Ty::Unit || pinned(l))
                .collect(),
        );
        let mut work = vec![0usize];
        while let Some(b) = work.pop() {
            let mut cur = entry[b].clone().expect("queued");
            for inst in &f.blocks[b].insts {
                for l in dsts(inst) {
                    if let Some(d) = cur.get_mut(l as usize) {
                        *d = true;
                    }
                }
            }
            for s in successors(&f.blocks[b].term) {
                let s = s as usize;
                if s >= nb {
                    continue;
                }
                let next = match &entry[s] {
                    None => cur.clone(),
                    Some(old) => old.iter().zip(&cur).map(|(a, b)| *a && *b).collect(),
                };
                if entry[s].as_ref() != Some(&next) {
                    entry[s] = Some(next);
                    work.push(s);
                }
            }
        }
        let mut out = Vec::new();
        for (b, state) in entry.into_iter().enumerate() {
            let Some(mut cur) = state else { continue };
            for (i, inst) in f.blocks[b].insts.iter().enumerate() {
                for l in uses(inst) {
                    if cur.get(l as usize) == Some(&false) {
                        out.push((b, Some(i), l));
                    }
                }
                for l in dsts(inst) {
                    if let Some(d) = cur.get_mut(l as usize) {
                        *d = true;
                    }
                }
            }
            let t = &f.blocks[b].term;
            for l in term_operands(t).filter_map(local_of).chain(switch_on(t)) {
                if cur.get(l as usize) == Some(&false) {
                    out.push((b, None, l));
                }
            }
        }
        out
    }

    #[test]
    fn the_bitset_check_reports_what_the_full_vectors_did() {
        let mut seed = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = |m: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % m as u64) as usize
        };
        for _ in 0..2000 {
            let n = 1 + next(80);
            let nb = 1 + next(12);
            let params = next(3).min(n) as u32;
            let locals: Vec<Ty> = (0..n)
                .map(|_| if next(6) == 0 { Ty::Unit } else { Ty::Bool })
                .collect();
            let pinned = if next(3) == 0 {
                vec![crate::Pin {
                    size: 8,
                    key: false,
                    slots: vec![(next(n + 2) as Local, crate::Cell::word(0))],
                }]
            } else {
                vec![]
            };
            let local = |next: &mut dyn FnMut(usize) -> usize| next(n + 1) as Local;
            let blocks = (0..nb)
                .map(|_| {
                    let k = next(5);
                    let insts: Vec<Inst> = (0..k)
                        .map(|_| Inst::Copy {
                            dst: local(&mut next),
                            src: if next(3) == 0 {
                                Operand::Int(1)
                            } else {
                                Operand::Local(local(&mut next))
                            },
                        })
                        .collect();
                    let term = match next(4) {
                        0 => Term::Return(vec![Operand::Local(local(&mut next))]),
                        1 => Term::Jump(next(nb + 1) as BlockId),
                        _ => Term::Branch {
                            cond: Operand::Local(local(&mut next)),
                            then: next(nb) as BlockId,
                            els: next(nb) as BlockId,
                        },
                    };
                    Block {
                        lines: vec![0; insts.len()],
                        insts,
                        term,
                    }
                })
                .collect();
            let f = Func {
                name: "f".into(),
                unsafe_fn: false,
                allocator: None,
                params,
                inout: vec![],
                ret: vec![],
                locals,
                pinned,
                lists: vec![],
                blocks,
            };
            let p = Program {
                funcs: vec![f],
                main: Some(0),
                exports: Vec::new(),
                strings: vec![],
            };
            let got: Vec<_> = p
                .validate(Form::Backend)
                .into_iter()
                .filter(|v| v.rule == Rule::UseBeforeDef)
                .map(|v| (v.block.expect("in a block") as usize, v.inst, v.message))
                .collect();
            let want: Vec<_> = reference_defs(&p.funcs[0])
                .into_iter()
                .map(|(b, i, l)| (b, i, format!("%{l} read before it is written on some path")))
                .collect();
            assert_eq!(got, want);
        }
    }

    #[test]
    fn parameters_pinned_and_unit_locals_count_as_written() {
        let t = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\n  local %1: unit\n  pin %0\nbb0:\n  %0 = copy 1\n  jump bb1\nbb1:\n  ret %1\n}\n\nfn 1 \"f\"(i64) -> (i64) {\nbb0:\n  ret %0\n}\n",
        );
        assert!(rules(&t, Form::Backend).is_empty());
    }

    #[test]
    fn wrong_argument_count_is_an_arity_error() {
        let t = body(
            "fn 0 \"main\"() -> (unit) {\nbb0:\n  call fn1(1, 2)\n  ret ()\n}\n\nfn 1 \"f\"(i64) -> () {\nbb0:\n  ret\n}\n",
        );
        assert_eq!(rules(&t, Form::Backend), [Rule::Arity]);
    }

    /// A runtime call passes exactly its function's arity (`RtFn::arity`), which counts every
    /// operand, the constant element width of `rt.list_at` among them.
    #[test]
    fn wrong_runtime_call_argument_count_is_an_arity_error() {
        let call = |args: &str| {
            body(&format!(
                "fn 0 \"main\"() -> (unit) {{\n  local %0: ptr\nbb0:\n  %0 = rt.alloc(1)\n  {args}\n  ret ()\n}}\n"
            ))
        };
        assert!(rules(&call("rt.env_free(%0)"), Form::Backend).is_empty());
        assert_eq!(rules(&call("rt.env_free()"), Form::Backend), [Rule::Arity]);
        assert_eq!(
            rules(&call("rt.env_free(%0, %0)"), Form::Backend),
            [Rule::Arity]
        );
        assert!(rules(&call("%0 = rt.list_at(%0, 0, 8)"), Form::Backend).is_empty());
        assert_eq!(
            rules(&call("%0 = rt.list_at(%0, 0)"), Form::Backend),
            [Rule::Arity]
        );
    }

    /// A runtime call binds exactly the values its function returns (`RtFn::results`, R1118):
    /// none for `rt.env_free`, one for `rt.list_at`.
    #[test]
    fn wrong_runtime_call_result_count_is_an_arity_error() {
        let call = |args: &str| {
            body(&format!(
                "fn 0 \"main\"() -> (unit) {{\n  local %0: ptr\nbb0:\n  %0 = rt.alloc(1)\n  {args}\n  ret ()\n}}\n"
            ))
        };
        assert_eq!(
            rules(&call("%0 = rt.env_free(%0)"), Form::Backend),
            [Rule::Arity]
        );
        assert_eq!(
            rules(&call("rt.list_at(%0, 0, 8)"), Form::Backend),
            [Rule::Arity]
        );
    }

    #[test]
    fn wrong_argument_or_result_type_is_a_type_error() {
        let t = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: bool\n  local %1: i64\nbb0:\n  %0 = copy true\n  %1 = call fn1(%0)\n  ret ()\n}\n\nfn 1 \"f\"(i64) -> (bool) {\nbb0:\n  ret true\n}\n",
        );
        assert_eq!(rules(&t, Form::Backend), [Rule::Type, Rule::Type]);
    }

    #[test]
    fn return_must_match_the_function_results() {
        let t = body("fn 0 \"main\"() -> (unit) {\nbb0:\n  ret 1\n}\n");
        assert_eq!(rules(&t, Form::Backend), [Rule::Type]);
        let t = body("fn 0 \"main\"() -> (unit) {\nbb0:\n  ret (), ()\n}\n");
        assert_eq!(rules(&t, Form::Backend), [Rule::Arity]);
    }

    #[test]
    fn pre_transform_terminators_only_pass_in_the_lowered_form() {
        let t = body("fn 0 \"main\"() -> (unit) {\nbb0:\n  task_end\n}\n");
        assert!(rules(&t, Form::Lowered).is_empty());
        assert_eq!(rules(&t, Form::Backend), [Rule::PreTransform]);
    }

    #[test]
    fn addr_of_needs_a_pinned_local_and_groups_are_disjoint() {
        let t = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\n  local %1: ptr\nbb0:\n  %0 = copy 1\n  %1 = addr %0\n  ret ()\n}\n",
        );
        assert_eq!(rules(&t, Form::Backend), [Rule::Pinned]);
        let t = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\n  pin %0\n  pin %0\nbb0:\n  ret ()\n}\n",
        );
        assert_eq!(rules(&t, Form::Backend), [Rule::Pinned]);
        for (size, want) in [(3, vec![Rule::Pinned]), (4, vec![])] {
            let t = body(&format!(
                "fn 0 \"main\"() -> (unit) {{\n  local %0: bool\n  pin {size}: %0[+3:1]\nbb0:\n  ret ()\n}}\n"
            ));
            assert_eq!(rules(&t, Form::Backend), want);
        }
    }

    #[test]
    fn violations_name_the_code_and_place() {
        let t = body(
            "fn 0 \"main\"() -> (unit) {\n  local %0: i64\nbb0:\n  %0 = copy %0\n  ret ()\n}\n",
        );
        let v = Program::parse(&t).expect("parses").validate(Form::Backend);
        assert_eq!(v.len(), 1);
        assert_eq!(
            v[0].to_string(),
            "I103: fn \"main\" bb0 inst 0: %0 read before it is written on some path"
        );
    }
}
