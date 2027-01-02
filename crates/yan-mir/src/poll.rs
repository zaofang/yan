//! Where a running arm of a pool `par` stops because an arm before it left (9.1, RFC 0086 D8,
//! #4828). In source order it does not run then, and the join waits for it, so an arm that never
//! ends would keep the block from ending.
//!
//! An arm after one that can leave asks for the word that the runtime sets to stop it
//! (`PoolFlag`), and reads it wherever its code can go on for long: on each edge back to the head
//! of a loop, and at the entry of a function that can call itself. Where the word is set,
//! `PoolStop` unwinds the arm to its worker, as a panic does. The functions that such an arm
//! reaches and that hold such a place, or call one that does, are copied for it with the word's
//! address as a last parameter, so no other call of them reads anything.

use std::collections::{HashMap, HashSet};

use crate::co::{map_inst, map_term, new_block, new_local, succs};
use crate::*;

const I64: Ty = Ty::Int(IntTy {
    bits: 64,
    signed: true,
});

/// Puts the places where `arms`, outlined functions of `p`, stop into them and what they call.
pub(crate) fn run(p: &mut Program, arms: &[FuncId]) {
    let calls: Vec<HashSet<FuncId>> = p.funcs.iter().map(callees).collect();
    let mut reached: Vec<FuncId> = Vec::new();
    let mut seen: HashSet<FuncId> = arms.iter().copied().collect();
    let mut work: Vec<FuncId> = arms.to_vec();
    while let Some(g) = work.pop() {
        for c in &calls[g as usize] {
            if seen.insert(*c) {
                reached.push(*c);
                work.push(*c);
            }
        }
    }
    reached.sort_unstable();
    let recursive: HashSet<FuncId> = (reached.iter().copied())
        .filter(|g| reaches(&calls, *g, *g))
        .collect();
    let long = |g: FuncId| recursive.contains(&g) || !back_edges(&p.funcs[g as usize]).is_empty();
    let mut stops: HashSet<FuncId> = reached.iter().copied().filter(|g| long(*g)).collect();
    loop {
        let calls_one = |g: &FuncId| calls[*g as usize].iter().any(|c| stops.contains(c));
        let more: Vec<FuncId> = (reached.iter().copied())
            .filter(|g| !stops.contains(g) && calls_one(g))
            .collect();
        if more.is_empty() {
            break;
        }
        stops.extend(more);
    }
    let mut copies: HashMap<FuncId, FuncId> = HashMap::new();
    for g in reached.into_iter().filter(|g| stops.contains(g)) {
        copies.insert(g, (p.funcs.len() + copies.len()) as FuncId);
    }
    let mut order: Vec<(FuncId, FuncId)> = copies.iter().map(|(g, c)| (*g, *c)).collect();
    order.sort_unstable_by_key(|(_, c)| *c);
    for (g, _) in order {
        let mut f = p.funcs[g as usize].clone();
        f.name.push_str("$stops");
        let word = f.params;
        let past = |l: Local| if l < word { l } else { l + 1 };
        f.pinned = f.pinned.iter().map(|p| p.renamed(past)).collect();
        f.lists.iter_mut().for_each(|l| *l = past(*l));
        for b in &mut f.blocks {
            b.insts.iter_mut().for_each(|i| map_inst(i, &mut { past }));
            map_term(&mut b.term, &mut { past });
        }
        f.locals.insert(word as usize, Ty::Ptr);
        f.params += 1;
        stop_in(&mut f, word, recursive.contains(&g), &copies);
        p.funcs.push(f);
    }
    for a in arms {
        let f = &mut p.funcs[*a as usize];
        if back_edges(f).is_empty() && !callees(f).iter().any(|c| copies.contains_key(c)) {
            continue;
        }
        let word = new_local(f, Ty::Ptr);
        stop_in(f, word, false, &copies);
        let ask = Inst::Rt {
            dst: Some(word),
            f: RtFn::PoolFlag,
            args: Vec::new(),
        };
        f.blocks[0].insts.insert(0, ask);
        f.blocks[0].lines.insert(0, 0);
    }
}

/// The functions `f` calls.
fn callees(f: &Func) -> HashSet<FuncId> {
    let mut out = HashSet::new();
    for b in &f.blocks {
        out.extend(b.insts.iter().filter_map(|i| match i {
            Inst::Call { func, .. } => Some(*func),
            _ => None,
        }));
        if let Term::TailCall { func, .. } = &b.term {
            out.insert(*func);
        }
    }
    out
}

/// Whether a chain of calls from `g` comes to `to`.
fn reaches(calls: &[HashSet<FuncId>], g: FuncId, to: FuncId) -> bool {
    let mut seen: HashSet<FuncId> = HashSet::new();
    let mut work = vec![g];
    while let Some(g) = work.pop() {
        for c in &calls[g as usize] {
            if *c == to {
                return true;
            }
            if seen.insert(*c) {
                work.push(*c);
            }
        }
    }
    false
}

/// The blocks of `f` that go back to a block they came from, with that block: at least one on
/// each cycle.
pub(crate) fn back_edges(f: &Func) -> Vec<(BlockId, BlockId)> {
    #[derive(Clone, Copy, PartialEq)]
    enum At {
        New,
        Open,
        Done,
    }
    let mut state = vec![At::New; f.blocks.len()];
    let mut out = Vec::new();
    let mut work = vec![(0, succs(&f.blocks[0].term))];
    state[0] = At::Open;
    while let Some((b, next)) = work.last_mut() {
        let b = *b;
        let Some(s) = next.pop() else {
            state[b as usize] = At::Done;
            work.pop();
            continue;
        };
        match state[s as usize] {
            At::Open => out.push((b, s)),
            At::New => {
                state[s as usize] = At::Open;
                work.push((s, succs(&f.blocks[s as usize].term)));
            }
            At::Done => {}
        }
    }
    out
}

/// Makes `f` read the word at local `word` on each back edge, and at its entry when it is
/// `recursive`, and call the `copies` with it.
fn stop_in(f: &mut Func, word: Local, recursive: bool, copies: &HashMap<FuncId, FuncId>) {
    for b in &mut f.blocks {
        for i in &mut b.insts {
            if let Inst::Call { func, args, .. } = i
                && let Some(c) = copies.get(func)
            {
                *func = *c;
                args.push(Operand::Local(word));
            }
        }
        if let Term::TailCall { func, args } = &mut b.term
            && let Some(c) = copies.get(func)
        {
            *func = *c;
            args.push(Operand::Local(word));
        }
    }
    let mut from: Vec<BlockId> = back_edges(f).into_iter().map(|(b, _)| b).collect();
    from.sort_unstable();
    from.dedup();
    let entry = f.blocks[0].clone();
    if from.is_empty() && !recursive {
        return;
    }
    let stop = Inst::Rt {
        dst: None,
        f: RtFn::PoolStop,
        args: Vec::new(),
    };
    let stop = new_block(f, vec![stop], Term::Panic("unreachable"));
    if recursive {
        // The entry moves to a block of its own behind the read. An edge back to it, of a loop at
        // the start, goes on to the entry, which reads the word for it.
        f.blocks.push(entry);
        let start = f.blocks.len() as BlockId - 1;
        f.blocks[0] = Block {
            insts: Vec::new(),
            lines: Vec::new(),
            term: Term::Jump(start),
        };
        from.iter_mut()
            .filter(|b| **b == 0)
            .for_each(|b| *b = start);
        from.push(0);
    }
    for b in from {
        let (v, set) = (new_local(f, I64), new_local(f, Ty::Bool));
        let term = f.blocks[b as usize].term.clone();
        let on = new_block(f, Vec::new(), term);
        let blk = &mut f.blocks[b as usize];
        let line = blk.lines.last().copied().unwrap_or(0);
        blk.insts.push(Inst::Atomic {
            dst: Some(v),
            op: AtomicOp::Load,
            ty: I64,
            order: MemOrder::Relaxed,
            failure: MemOrder::Relaxed,
            ptr: Operand::Local(word),
            args: Vec::new(),
        });
        blk.insts.push(Inst::Scalar {
            dst: Some(set),
            op: ScalarOp::Ne,
            ty: I64,
            args: vec![Operand::Local(v), Operand::Int(0)],
        });
        blk.lines.extend([line; 2]);
        blk.term = Term::Branch {
            cond: Operand::Local(set),
            then: stop,
            els: on,
        };
    }
}
