//! Plain `par` on the worker pool (RFC 0086). An arm that is safe for a worker (it reads and
//! writes only what it owns or shares immutably, calls only such functions, and leaves by
//! falling out of its end or by `?`, `fail` or `return`, D8) is outlined as `g$arm(frame) -> i64` over a heap frame, one word per
//! local of `g` after the arm code addresses. `PoolBegin` decides at run time: 0 runs the arms
//! inline as before, 1 stores the locals live into the arms, runs them on workers with
//! `PoolRun`, and loads the locals they define for the code after the join. An arm that is
//! not safe keeps the inline path alone. An arm that leaves ends at a `Leave` marker and a jump to
//! the caller's code for the enclosing frame's drops: it stores the locals that code reads in
//! exit words of its own and returns the code of the exit; `PoolRun` reports the lowest arm's
//! code and the caller loads those words and jumps there.
//!
//! Every plain `par`, on the pool or not, holds what its arms write to its join (R1515,
//! `yan_rt::held`): [`hold`] puts `HoldBegin` after each fork and `HoldEnd` after each join and
//! each `Leave`, and the pool's exit edges end the hold as the `Leave` they stand for does. A
//! `par` whose arms write nothing, by what they run or call, needs no hold ([`unheld`]).

use std::collections::{HashMap, HashSet};

use crate::co::{live_sets, map_inst, map_term, new_block, new_local, term_uses, uses_defs};
use crate::*;

const I64: Ty = Ty::Int(IntTy {
    bits: 64,
    signed: true,
});

/// A plain `par` whose arms stay inline (RFC 0086 D5): the function, the source line of the
/// `par`, and why.
#[derive(Clone, Debug, PartialEq)]
pub struct Inline {
    pub func: String,
    pub line: u32,
    pub why: String,
}

/// The function that the collecting `par for` is a call of (R1574).
const PAR_FOR: &str = yan_core::std_call::PAR_FOR[0];

pub fn run(p: &mut Program) -> Vec<Inline> {
    let n = p.funcs.len();
    let safe = safe_funcs(p);
    let quiet = quiet_funcs(p, &safe);
    let mut outlined: Vec<Func> = Vec::new();
    let mut inline = Vec::new();
    // The arms that run after one that can leave, which have to stop when it does.
    let mut stoppable = Vec::new();
    for g in 0..n {
        let unheld = unheld(&p.funcs[g], &quiet);
        if p.funcs[g].pinned.iter().any(|p| !p.key) || p.funcs[g].name.ends_with("$co") {
            hold(&mut p.funcs[g], &unheld);
            continue;
        }
        let mut tried: HashSet<BlockId> = HashSet::new();
        while let Some(site) = next_site(&p.funcs[g], &tried) {
            tried.insert(site);
            let held = !unheld.contains(&(site, p.funcs[g].blocks[site as usize].insts.len() - 1));
            let kept = region(p, &p.funcs[g], site, &safe).and_then(|r| {
                let first = r.exits.iter().map(|x| x.arm).min();
                let ids = transform(&mut p.funcs[g], &r, n, &mut outlined, held)?;
                stoppable.extend(first.into_iter().flat_map(|a| ids[a + 1..].to_vec()));
                Ok(())
            });
            if let Err(why) = kept {
                let b = &p.funcs[g].blocks[site as usize];
                inline.push((g, b.lines.last().copied().unwrap_or(0), why));
            }
        }
        hold(&mut p.funcs[g], &unheld);
    }
    let replaced = crate::known::replaced(p);
    let inline = inline
        .into_iter()
        .filter(|(g, ..)| !replaced.contains(g))
        .flat_map(|i| reported(p, i, &safe))
        .collect();
    p.funcs.extend(outlined);
    crate::poll::run(p, &stoppable);
    p.funcs.iter_mut().for_each(unmark);
    inline
}

/// What to say of the `par` at `line` of function `g`. The one of `std` is a `par for` of each of its callers, and its
/// arms call the body, whose own reason says more.
fn reported(p: &Program, (g, line, why): (usize, u32, String), safe: &[bool]) -> Vec<Inline> {
    let f = &p.funcs[g];
    let of = |f: &Func, line, why| Inline {
        func: f.name.clone(),
        line,
        why,
    };
    if !f.name.starts_with(PAR_FOR) {
        return vec![of(f, line, why)];
    }
    let insts = |f: &Func| {
        f.blocks
            .iter()
            .flat_map(|b| b.insts.clone())
            .collect::<Vec<_>>()
    };
    let body = insts(f).into_iter().find_map(|i| match i {
        Inst::Call { func, .. } if !safe[func as usize] => Some(func as usize),
        _ => None,
    });
    let why = body
        .and_then(|b| insts(&p.funcs[b]).iter().find_map(|i| unfit(p, i, safe)))
        .unwrap_or_else(|| "a call of a function that is not known here".into());
    let sites = p.funcs.iter().flat_map(|f| {
        let lines = f.blocks.iter().flat_map(|b| b.insts.iter().zip(&b.lines));
        let calls = lines
            .filter(|(i, _)| matches!(i, Inst::Call { func, .. } if *func as usize == g))
            .map(|(_, l)| *l);
        calls
            .map(|l| of(f, l, format!("its body has {why}")))
            .collect::<Vec<_>>()
    });
    sites.collect()
}

/// Takes the `Alters` marks out: what comes after reads none.
fn unmark(f: &mut Func) {
    for b in &mut f.blocks {
        if let Some(i) = b.insts.iter().position(alters) {
            b.insts.remove(i);
            if i < b.lines.len() {
                b.lines.remove(i);
            }
        }
    }
}

fn alters(i: &Inst) -> bool {
    matches!(i, Inst::Arm(ArmEvent::Alters))
}

/// A place in a function: a block and an instruction's index in it.
type Place = (BlockId, usize);

/// Hold what each plain `par` of `f` writes from its fork to its join or to an arm's `Leave`,
/// whether its arms run inline or on the pool, but for the forks, joins and `Leave`s in
/// `unheld`, of blocks that write nothing. An outlined arm holds nothing itself: the pool holds
/// what it writes.
fn hold(f: &mut Func, unheld: &HashSet<Place>) {
    for (at, b) in f.blocks.iter_mut().enumerate() {
        let at = at as BlockId;
        let mut i = 0;
        let mut was = 0;
        while i < b.insts.len() {
            let rt = match b.insts[i] {
                _ if unheld.contains(&(at, was)) => None,
                Inst::Arm(ArmEvent::Fork) => Some(RtFn::HoldBegin),
                Inst::Arm(ArmEvent::Join | ArmEvent::Leave) => Some(RtFn::HoldEnd),
                _ => None,
            };
            was += 1;
            if let Some(rt) = rt {
                let line = b.lines.get(i).copied().unwrap_or(0);
                b.insts.insert(
                    i + 1,
                    Inst::Rt {
                        dst: None,
                        f: rt,
                        args: Vec::new(),
                    },
                );
                b.lines.insert(i + 1, line);
                i += 1;
            }
            i += 1;
        }
    }
}

/// The functions whose every instruction may run on a worker, to a fixed point.
fn safe_funcs(p: &Program) -> Vec<bool> {
    let ok_inst = |i: &Inst| match i {
        Inst::Rt { f, .. } => f.pool_safe(),
        Inst::CallIndirect { .. } | Inst::Atomic { .. } | Inst::Fence { .. } => false,
        _ => true,
    };
    let mut safe: Vec<bool> = p
        .funcs
        .iter()
        .map(|f| {
            f.pinned.iter().all(|p| p.key)
                && f.blocks.iter().all(|b| {
                    b.insts.iter().all(ok_inst)
                        && !matches!(
                            b.term,
                            Term::Par { .. }
                                | Term::Suspend { .. }
                                | Term::TaskEnd
                                | Term::TailCallIndirect { .. }
                        )
                })
        })
        .collect();
    loop {
        let mut changed = false;
        for g in 0..safe.len() {
            if !safe[g] {
                continue;
            }
            let bad = p.funcs[g].blocks.iter().any(|b| {
                b.insts
                    .iter()
                    .any(|i| matches!(i, Inst::Call { func, .. } if !safe[*func as usize]))
                    || matches!(b.term, Term::TailCall { func, .. } if !safe[func as usize])
            });
            if bad {
                safe[g] = false;
                changed = true;
            }
        }
        if !changed {
            return safe;
        }
    }
}

/// Whether `i` writes to stdout or stderr itself.
fn writes(i: &Inst) -> bool {
    matches!(
        i,
        Inst::Rt {
            f: RtFn::Print | RtFn::Eprint,
            ..
        }
    )
}

/// The functions that write nothing to stdout or stderr, themselves or by a call: pool-safe
/// ones (`safe`, which run no task, indirect call or other runtime operation) with no `print`
/// or `eprint` and calling only such functions, to a fixed point.
fn quiet_funcs(p: &Program, safe: &[bool]) -> Vec<bool> {
    let mut quiet: Vec<bool> = (p.funcs.iter().enumerate())
        .map(|(g, f)| safe[g] && f.blocks.iter().all(|b| !b.insts.iter().any(writes)))
        .collect();
    loop {
        let mut changed = false;
        for g in 0..quiet.len() {
            if quiet[g]
                && p.funcs[g].blocks.iter().any(|b| {
                    b.insts
                        .iter()
                        .any(|i| matches!(i, Inst::Call { func, .. } if !quiet[*func as usize]))
                        || matches!(b.term, Term::TailCall { func, .. } if !quiet[func as usize])
                })
            {
                quiet[g] = false;
                changed = true;
            }
        }
        if !changed {
            return quiet;
        }
    }
}

/// The forks, joins and arm `Leave`s of the plain `par` blocks of `f` whose arms write nothing
/// (R1515): no hold is needed for them, which keeps a `par` that only computes as cheap as
/// before. A `par` whose arms' control flow is not the shape lowering makes is held.
fn unheld(f: &Func, quiet: &[bool]) -> HashSet<Place> {
    let ok = |i: &Inst| match i {
        Inst::Rt { f, .. } => f.pool_safe() && !writes(i),
        Inst::Call { func, .. } => quiet[*func as usize],
        Inst::CallIndirect { .. } => false,
        _ => true,
    };
    let mut out = HashSet::new();
    for site in 0..f.blocks.len() as BlockId {
        let blk = &f.blocks[site as usize];
        if !matches!(blk.insts.last(), Some(Inst::Arm(ArmEvent::Fork))) {
            continue;
        }
        let Term::Jump(entry) = blk.term else {
            continue;
        };
        // Walk the arms at the nesting depth of `par` blocks inside them, to the join and the
        // `Leave`s at depth 0.
        let mut places = vec![(site, blk.insts.len() - 1)];
        let mut depth: HashMap<BlockId, i64> = HashMap::new();
        let mut work = vec![(entry, 0i64)];
        let silent = 'walk: loop {
            let Some((b, d0)) = work.pop() else {
                break true;
            };
            match depth.insert(b, d0) {
                Some(d) if d == d0 => continue,
                Some(_) => break false,
                None => {}
            }
            let blk = &f.blocks[b as usize];
            let mut d = d0;
            for (k, i) in blk.insts.iter().enumerate() {
                match i {
                    Inst::Arm(ArmEvent::Fork) => d += 1,
                    Inst::Arm(ArmEvent::Join | ArmEvent::Leave) if d == 0 => {
                        places.push((b, k));
                        continue 'walk;
                    }
                    Inst::Arm(ArmEvent::Join | ArmEvent::Leave) => d -= 1,
                    i if !ok(i) => break 'walk false,
                    _ => {}
                }
            }
            match &blk.term {
                Term::Jump(_) | Term::Branch { .. } | Term::Switch { .. } => {
                    work.extend(crate::co::succs(&blk.term).into_iter().map(|s| (s, d)));
                }
                Term::Panic(_) | Term::PanicFields { .. } => {}
                _ => break false,
            }
        };
        if silent {
            out.extend(places);
        }
    }
    out
}

fn first_arm(b: &Block) -> Option<ArmEvent> {
    match b.insts.first() {
        Some(Inst::Arm(e)) => Some(*e),
        _ => None,
    }
}

/// A block whose last instruction is a `Fork` that was not tried yet.
fn next_site(f: &Func, tried: &HashSet<BlockId>) -> Option<BlockId> {
    (0..f.blocks.len() as BlockId).find(|b| {
        !tried.contains(b)
            && matches!(
                f.blocks[*b as usize].insts.last(),
                Some(Inst::Arm(ArmEvent::Fork))
            )
    })
}

/// An arm's `Leave`: `block` jumps to `target`, which is not in the arm.
struct Exit {
    arm: usize,
    block: BlockId,
    target: BlockId,
}

struct Region {
    site: BlockId,
    exits: Vec<Exit>,
    /// Per arm: its blocks, the entry first.
    arms: Vec<Vec<BlockId>>,
    /// Per arm: how many of the first arms it runs after, when it changes what the caller keeps
    /// and one of them can leave.
    waits: Vec<Option<usize>>,
    join: BlockId,
}

const SHAPE: &str = "its arms' control flow";

/// Why no worker may run `i`, if it may not.
fn unfit(p: &Program, i: &Inst, safe: &[bool]) -> Option<String> {
    match i {
        Inst::Arm(ArmEvent::Fork) => Some("a nested `par`".to_string()),
        Inst::Rt { f, .. } if !f.pool_safe() => {
            Some(format!("runtime operation `{}`", f.mnemonic()))
        }
        Inst::Call { func, .. } if !safe[*func as usize] => {
            Some(format!("a call of `{}`", p.funcs[*func as usize].name))
        }
        Inst::CallIndirect { .. } => Some("an indirect call".into()),
        Inst::Atomic { .. } | Inst::Fence { .. } => Some("an atomic operation".into()),
        _ => None,
    }
}

/// The arms of the `par` forked at `site`, when each is safe for a worker; else why not.
fn region(p: &Program, f: &Func, site: BlockId, safe: &[bool]) -> Result<Region, String> {
    let Term::Jump(mut entry) = f.blocks[site as usize].term else {
        return Err(SHAPE.into());
    };
    let mut arms = Vec::new();
    let mut exits: Vec<Exit> = Vec::new();
    let mut waits = Vec::new();
    loop {
        let k = arms.len();
        if first_arm(&f.blocks[entry as usize]) != Some(ArmEvent::Enter(k as u32)) {
            return Err(SHAPE.into());
        }
        let mut seen = vec![entry];
        let mut stops = HashSet::new();
        let mut work = vec![entry];
        while let Some(b) = work.pop() {
            let blk = &f.blocks[b as usize];
            if let Some(why) = blk.insts.iter().find_map(|i| unfit(p, i, safe)) {
                return Err(format!("arm {k} has {why}"));
            }
            if blk
                .insts
                .iter()
                .any(|i| matches!(i, Inst::Arm(ArmEvent::Leave)))
            {
                let Term::Jump(target) = blk.term else {
                    return Err(SHAPE.into());
                };
                exits.push(Exit {
                    arm: arms.len(),
                    block: b,
                    target,
                });
                continue;
            }
            let succ = match &blk.term {
                Term::Jump(_) | Term::Branch { .. } | Term::Switch { .. } => {
                    crate::co::succs(&blk.term)
                }
                Term::Panic(_) | Term::PanicFields { .. } => Vec::new(),
                _ => {
                    return Err(format!(
                        "arm {k} leaves other than by its end, a panic or `return`"
                    ));
                }
            };
            for s in succ {
                if first_arm(&f.blocks[s as usize])
                    .is_some_and(|e| matches!(e, ArmEvent::Enter(_) | ArmEvent::Join))
                {
                    stops.insert(s);
                } else if !seen.contains(&s) {
                    seen.push(s);
                    work.push(s);
                }
            }
        }
        let [stop] = stops.into_iter().collect::<Vec<_>>()[..] else {
            return Err(SHAPE.into());
        };
        // In source order an arm does not run when one before it leaves, so one that changes what
        // the caller keeps waits for each that can.
        let alters = f.blocks[entry as usize].insts.iter().any(alters);
        let leaver = exits.iter().map(|x| x.arm).filter(|a| *a < k).max();
        waits.push(leaver.filter(|_| alters).map(|a| a + 1));
        arms.push(seen);
        if first_arm(&f.blocks[stop as usize]) == Some(ArmEvent::Join) {
            return Ok(Region {
                site,
                exits,
                arms,
                waits,
                join: stop,
            });
        }
        entry = stop;
    }
}

fn word(t: Ty) -> bool {
    match t {
        Ty::Int(i) => i.bits <= 64,
        Ty::F64 | Ty::Bool | Ty::Ptr => true,
        Ty::Unit => false,
    }
}

/// Puts `PoolWait(n)` before what arm `a` does: when it gives 1, the arm ends at once.
fn wait_first(a: &mut Func, n: usize) {
    let left = new_local(a, I64);
    let skip = new_local(a, Ty::Bool);
    let start = a.blocks[0].clone();
    a.blocks.push(start);
    let start = a.blocks.len() as BlockId - 1;
    let end = new_block(a, Vec::new(), Term::Return(vec![Operand::Int(0)]));
    let insts = vec![
        Inst::Rt {
            dst: Some(left),
            f: RtFn::PoolWait,
            args: vec![Operand::Int(n as i128)],
        },
        Inst::Scalar {
            dst: Some(skip),
            op: ScalarOp::Ne,
            ty: I64,
            args: vec![Operand::Local(left), Operand::Int(0)],
        },
    ];
    a.blocks[0] = Block {
        lines: vec![0; insts.len()],
        insts,
        term: Term::Branch {
            cond: Operand::Local(skip),
            then: end,
            els: start,
        },
    };
}

/// The addresses that `blocks` take, and the locals they are of.
fn addressed<'a>(f: &'a Func, blocks: &'a [BlockId]) -> impl Iterator<Item = (Local, Local)> + 'a {
    let insts = blocks.iter().flat_map(|b| &f.blocks[*b as usize].insts);
    insts.filter_map(|i| match i {
        Inst::AddrOf { dst, local } => Some((*dst, *local)),
        _ => None,
    })
}

fn transform(
    f: &mut Func,
    r: &Region,
    funcs: usize,
    out: &mut Vec<Func>,
    held: bool,
) -> Result<Vec<FuncId>, String> {
    let n = r.arms.len();
    let live = live_sets(f);
    let defs: Vec<HashSet<Local>> = r
        .arms
        .iter()
        .map(|bs| {
            bs.iter()
                .flat_map(|b| f.blocks[*b as usize].insts.iter())
                .flat_map(|i| uses_defs(i).1)
                .collect()
        })
        .collect();
    // What the code after an arm reads: that after the join, and that at the exit of an arm after
    // it, which has run the code of this one.
    let outs: Vec<Vec<Local>> = defs
        .iter()
        .enumerate()
        .map(|(k, d)| {
            let later = r.exits.iter().filter(|x| x.arm > k).map(|x| x.target);
            let after = later.chain([r.join]).flat_map(|b| &live[b as usize]);
            let after: HashSet<Local> = after.copied().collect();
            let mut v: Vec<Local> = d.intersection(&after).copied().collect();
            v.sort_unstable();
            v
        })
        .collect();
    // Two arms that define one local the join reads would race for it.
    let mut all_outs: Vec<Local> = outs.iter().flatten().copied().collect();
    all_outs.sort_unstable();
    if all_outs.windows(2).any(|w| w[0] == w[1]) {
        return Err("two arms define a name the code after it reads".into());
    }
    // What the code at an exit reads and an arm defines goes in words of its own.
    let xouts: Vec<Vec<Local>> = r
        .exits
        .iter()
        .map(|x| {
            let mut v: Vec<Local> = live[x.target as usize]
                .iter()
                .copied()
                .filter(|l| defs[x.arm].contains(l))
                .collect();
            v.sort_unstable();
            v
        })
        .collect();
    // An arm loads what is live at its entry and it reads or hands on; a local live through it
    // that a sibling arm defines stays out of the frame, since nothing wrote it before the fork.
    let ins: Vec<Vec<Local>> = r
        .arms
        .iter()
        .enumerate()
        .map(|(k, bs)| {
            let mut needed: HashSet<Local> = outs[k].iter().copied().collect();
            for (j, x) in r.exits.iter().enumerate() {
                if x.arm == k {
                    needed.extend(&xouts[j]);
                }
            }
            for b in bs {
                let blk = &f.blocks[*b as usize];
                needed.extend(blk.insts.iter().flat_map(|i| uses_defs(i).0));
                needed.extend(term_uses(&blk.term));
            }
            live[bs[0] as usize]
                .iter()
                .copied()
                .filter(|l| needed.contains(l))
                .collect()
        })
        .collect();
    let moved: Vec<Local> = ins
        .iter()
        .flatten()
        .chain(&all_outs)
        .copied()
        .collect::<HashSet<_>>()
        .into_iter()
        .collect();
    let tys = f.locals.clone();
    if moved
        .iter()
        .chain(xouts.iter().flatten())
        .any(|l| tys[*l as usize] != Ty::Unit && !word(tys[*l as usize]))
    {
        return Err("a value it hands across the join is wider than a word".into());
    }
    if r.arms
        .iter()
        .flat_map(|bs| addressed(f, bs))
        .any(|a| moved.contains(&a.0))
    {
        return Err("a key that an arm shares".into());
    }
    let mut next_word = (n + f.locals.len()) as u32;
    let xslots: Vec<Vec<(Local, u32)>> = xouts
        .iter()
        .map(|ls| {
            ls.iter()
                .filter(|l| tys[**l as usize] != Ty::Unit)
                .map(|l| {
                    next_word += 1;
                    (*l, next_word - 1)
                })
                .collect()
        })
        .collect();
    let slot = |l: Local| (n as u32) + l;
    let typed = |ls: &[Local]| -> Vec<Local> {
        ls.iter()
            .copied()
            .filter(|l| tys[*l as usize] != Ty::Unit)
            .collect()
    };

    let live_at: Vec<&Vec<Local>> = r.exits.iter().map(|x| &live[x.target as usize]).collect();

    // The arms as functions.
    let mut ids = Vec::new();
    for (k, bs) in r.arms.iter().enumerate() {
        let mut a = Func {
            unsafe_fn: f.unsafe_fn,
            allocator: None,
            name: format!("{}$arm{k}", f.name),
            params: 1,
            inout: Vec::new(),
            ret: vec![I64],
            locals: std::iter::once(Ty::Ptr)
                .chain(f.locals.iter().copied())
                .collect(),
            pinned: f
                .pinned
                .iter()
                .filter(|p| {
                    p.slots
                        .iter()
                        .any(|(l, _)| addressed(f, bs).any(|a| a.1 == *l))
                })
                .map(|p| p.renamed(|l| l + 1))
                .collect(),
            lists: f.lists.iter().map(|l| l + 1).collect(),
            blocks: Vec::new(),
        };
        let at = |b: BlockId| 1 + bs.iter().position(|x| *x == b).expect("an arm block") as BlockId;
        let exit = bs.len() as BlockId + 1;
        let mut entry = Block {
            insts: typed(&ins[k])
                .iter()
                .map(|l| Inst::Load {
                    dst: l + 1,
                    ptr: Operand::Local(0),
                    at: Cell::word(slot(*l)),
                })
                .collect(),
            lines: Vec::new(),
            term: Term::Jump(1),
        };
        entry.lines = vec![0; entry.insts.len()];
        a.blocks.push(entry);
        for b in bs {
            let mut blk = f.blocks[*b as usize].clone();
            blk.insts
                .iter_mut()
                .for_each(|i| map_inst(i, &mut |l| l + 1));
            map_term(&mut blk.term, &mut |l| l + 1);
            let to = |t: &mut BlockId| *t = if bs.contains(t) { at(*t) } else { exit };
            let leave = r.exits.iter().position(|x| x.arm == k && x.block == *b);
            match &mut blk.term {
                Term::Jump(t) if leave.is_some() => {
                    let at_arm = r.exits[..leave.unwrap()]
                        .iter()
                        .filter(|x| x.arm == k)
                        .count();
                    *t = bs.len() as BlockId + 2 + at_arm as BlockId;
                }
                Term::Jump(t) => to(t),
                Term::Branch { then, els, .. } => {
                    to(then);
                    to(els);
                }
                Term::Switch {
                    targets, otherwise, ..
                } => {
                    targets.iter_mut().for_each(to);
                    to(otherwise);
                }
                _ => {}
            }
            a.blocks.push(blk);
        }
        let stores: Vec<Inst> = typed(&outs[k])
            .iter()
            .map(|l| Inst::Store {
                ptr: Operand::Local(0),
                at: Cell::word(slot(*l)),
                src: Operand::Local(l + 1),
            })
            .collect();
        a.blocks.push(Block {
            lines: vec![0; stores.len()],
            insts: stores,
            term: Term::Return(vec![Operand::Int(0)]),
        });
        for (j, x) in r.exits.iter().enumerate().filter(|(_, x)| x.arm == k) {
            let _ = x;
            let stores: Vec<Inst> = xslots[j]
                .iter()
                .map(|(l, w)| Inst::Store {
                    ptr: Operand::Local(0),
                    at: Cell::word(*w),
                    src: Operand::Local(l + 1),
                })
                .collect();
            a.blocks.push(Block {
                lines: vec![0; stores.len()],
                insts: stores,
                term: Term::Return(vec![Operand::Int(j as i128 + 1)]),
            });
        }
        if let Some(n) = r.waits[k] {
            wait_first(&mut a, n);
        }
        ids.push((funcs + out.len()) as FuncId);
        out.push(a);
    }

    // The fork: ask the pool, else go on inline.
    let inline = match f.blocks[r.site as usize].term {
        Term::Jump(b) => b,
        _ => unreachable!("a fork jumps to its first arm"),
    };
    let m = new_local(f, I64);
    let go = new_local(f, Ty::Bool);
    let fr = new_local(f, Ty::Ptr);
    let rt = |dst: Option<Local>, f: RtFn, args: Vec<Operand>| Inst::Rt { dst, f, args };
    let mut pre = vec![
        rt(Some(m), RtFn::PoolBegin, vec![Operand::Int(n as i128)]),
        Inst::Scalar {
            dst: Some(go),
            op: ScalarOp::Ne,
            ty: I64,
            args: vec![Operand::Local(m), Operand::Int(0)],
        },
    ];
    let words = next_word as usize;
    let mut run_insts = vec![rt(Some(fr), RtFn::Alloc, vec![Operand::Int(words as i128)])];
    for (k, id) in ids.iter().enumerate() {
        let c = new_local(f, Ty::Ptr);
        run_insts.push(Inst::Copy {
            dst: c,
            src: Operand::CFunc(*id),
        });
        run_insts.push(Inst::Store {
            ptr: Operand::Local(fr),
            at: Cell::word(k as u32),
            src: Operand::Local(c),
        });
    }
    let mut stored = typed(&moved);
    stored.retain(|l| ins.iter().any(|i| i.contains(l)));
    stored.sort_unstable();
    for l in stored {
        run_insts.push(Inst::Store {
            ptr: Operand::Local(fr),
            at: Cell::word(slot(l)),
            src: Operand::Local(l),
        });
    }
    let code = new_local(f, I64);
    run_insts.push(rt(
        Some(code),
        RtFn::PoolRun,
        vec![Operand::Local(fr), Operand::Int(n as i128)],
    ));
    // Code 0: every arm fell out of its end. Code j + 1: the exit `j` of the lowest arm that left.
    let loads = |words: Vec<(Local, u32)>| -> Vec<Inst> {
        words
            .into_iter()
            .map(|(l, w)| Inst::Load {
                dst: l,
                ptr: Operand::Local(fr),
                at: Cell::word(w),
            })
            .collect()
    };
    let mut targets = Vec::new();
    let mut fall = loads(typed(&all_outs).into_iter().map(|l| (l, slot(l))).collect());
    fall.push(rt(None, RtFn::EnvFree, vec![Operand::Local(fr)]));
    targets.push(new_block(f, fall, Term::Jump(r.join)));
    for (j, x) in r.exits.iter().enumerate() {
        let mut words = xslots[j].clone();
        let before = outs[..x.arm].iter().flatten().copied();
        let read = |l: &Local| live_at[j].contains(l) && !defs[x.arm].contains(l);
        let before: Vec<Local> = before.filter(read).collect();
        words.extend(typed(&before).into_iter().map(|l| (l, slot(l))));
        let mut ex = loads(words);
        ex.push(rt(None, RtFn::EnvFree, vec![Operand::Local(fr)]));
        // The arm's `Leave`, which ran on a worker, ends the block's hold.
        if held {
            ex.push(rt(None, RtFn::HoldEnd, Vec::new()));
        }
        targets.push(new_block(f, ex, Term::Jump(x.target)));
    }
    let otherwise = new_block(f, Vec::new(), Term::Panic("unreachable"));
    let pool = new_block(
        f,
        run_insts,
        Term::Switch {
            on: code,
            targets,
            otherwise,
        },
    );
    let blk = &mut f.blocks[r.site as usize];
    blk.lines.extend(std::iter::repeat_n(0, pre.len()));
    blk.insts.append(&mut pre);
    blk.term = Term::Branch {
        cond: Operand::Local(go),
        then: pool,
        els: inline,
    };
    Ok(ids)
}
