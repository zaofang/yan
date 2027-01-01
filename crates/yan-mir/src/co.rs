//! Coroutine variants (RFC 0043 D1 b): a function that may block, called from a task, runs as
//! `g$co(frame) -> status` over a heap frame, so a wait inside it suspends the task. Status 0:
//! done, with the results in the frame; 1: suspended, call again to resume.
//!
//! Frame words: the state, then `g`'s result slots, then one slot per local of `g$co` (local 0
//! is the frame itself and has none). A parameter is the local after the frame, so the caller
//! stores the arguments in their slots and state 0 loads them. A suspension stores the locals
//! live at its resume point, and resuming loads them back.

use std::collections::{HashMap, HashSet};

use crate::tasks::{Walk, walk};
use crate::*;

const I64: Ty = Ty::Int(IntTy {
    bits: 64,
    signed: true,
});

/// Make the coroutine variants, route calls from tasks to them, then remove the task terms.
pub fn run(p: &mut Program) {
    let mut walks: Vec<Walk> = p.funcs.iter().map(walk).collect();
    if crate::devirt::run(p, &walks) {
        walks = p.funcs.iter().map(walk).collect();
    }
    let may = may_suspend(p, &walks);
    let n = p.funcs.len();
    let mut co_id: Vec<Option<FuncId>> = vec![None; n];
    let mut next = n as FuncId;
    for (g, m) in may.iter().enumerate() {
        if *m {
            co_id[g] = Some(next);
            next += 1;
        }
    }
    let nret: Vec<usize> = p.funcs.iter().map(|f| f.ret.len()).collect();
    let mut cx = Cx {
        co_id,
        nret,
        patches: Vec::new(),
    };

    let mut cos = Vec::new();
    for g in 0..n {
        if may[g] {
            let at = n + cos.len();
            cos.push(cx.make_co(&p.funcs[g], &walks[g], at));
        }
    }
    for (g, w) in walks.iter().enumerate() {
        let f = &mut p.funcs[g];
        let tasks: Vec<BlockId> = (0..f.blocks.len() as BlockId)
            .filter(|b| w.seen[*b as usize] && w.owner[*b as usize].is_some())
            .collect();
        let ret = f.ret.clone();
        for b in &tasks {
            cx.untail(f, *b, true, &ret);
        }
        cx.co_calls(f, g, tasks);
    }
    p.funcs.extend(cos);

    // The frame sizes are known once every variant is built. Match by the fresh destination
    // local: task splitting, pin rewriting and entry dispatch can all move the allocation.
    let mut by_func = vec![HashMap::new(); p.funcs.len()];
    for (f, dst, h) in cx.patches {
        let size = p.funcs[cx.co_id[h].expect("a variant") as usize]
            .locals
            .len()
            + cx.nret[h];
        assert!(
            by_func[f].insert(dst, size).is_none(),
            "unique frame destination"
        );
    }
    for (f, mut patches) in p
        .funcs
        .iter_mut()
        .zip(by_func)
        .filter(|(_, p)| !p.is_empty())
    {
        for i in f.blocks.iter_mut().flat_map(|b| &mut b.insts) {
            if let Inst::Rt {
                dst: Some(dst),
                f: RtFn::Alloc,
                args,
            } = i
                && let Some(size) = patches.remove(dst)
            {
                assert_eq!(
                    args.as_slice(),
                    [Operand::Int(0)],
                    "the expected frame allocation"
                );
                args[0] = Operand::Int(size as i128);
            }
        }
        assert!(
            patches.is_empty(),
            "every coroutine frame allocation must be patched"
        );
    }
    for f in &mut p.funcs[..n] {
        let ret = f.ret.clone();
        tasks::split(f, false, f.params, &ret);
    }
}

pub(crate) fn blocking(i: &Inst) -> bool {
    matches!(
        i,
        Inst::Rt {
            f: RtFn::ChanSend
                | RtFn::ChanRecv
                | RtFn::FutexWait
                | RtFn::Explore
                | RtFn::SelectWait
                | RtFn::ActorTake
                | RtFn::ActorRetake
                | RtFn::ActorSend,
            ..
        }
    )
}

/// The functions that may block, in their own `par concurrent` blocks too: a block whose tasks
/// are all parked suspends the task it runs in.
fn may_suspend(p: &Program, walks: &[Walk]) -> Vec<bool> {
    let mut may = vec![false; p.funcs.len()];
    loop {
        let mut changed = false;
        for (g, f) in p.funcs.iter().enumerate() {
            if may[g] {
                continue;
            }
            let hit = f.blocks.iter().enumerate().any(|(b, blk)| {
                walks[g].seen[b]
                    && (blk.insts.iter().any(|i| {
                        blocking(i) || matches!(i, Inst::Call { func, .. } if may[*func as usize])
                    }) || matches!(blk.term, Term::TailCall { func, .. } if may[func as usize]))
            });
            if hit {
                may[g] = true;
                changed = true;
            }
        }
        if !changed {
            return may;
        }
    }
}

struct Cx {
    co_id: Vec<Option<FuncId>>,
    nret: Vec<usize>,
    /// Frame allocations to size: (function, fresh destination local, callee).
    patches: Vec<(usize, Local, usize)>,
}

pub(crate) fn new_local(f: &mut Func, t: Ty) -> Local {
    f.locals.push(t);
    f.locals.len() as Local - 1
}

pub(crate) fn new_block(f: &mut Func, insts: Vec<Inst>, term: Term) -> BlockId {
    let lines = vec![0; insts.len()];
    f.blocks.push(Block { insts, lines, term });
    f.blocks.len() as BlockId - 1
}

impl Cx {
    /// A tail call from `b` becomes a call and a return, so a callee that suspends can resume
    /// into it (always, in a coroutine variant, whose results go to the frame).
    fn untail(&self, f: &mut Func, b: BlockId, always: bool, ret: &[Ty]) {
        let term = f.blocks[b as usize].term.clone();
        match term {
            Term::TailCall { func, .. } if always || self.co_id[func as usize].is_some() => {}
            // An indirect callee left by `devirt` never suspends, so only a variant untails it.
            Term::TailCallIndirect { .. } if always => {}
            _ => return,
        }
        let dst: Vec<Local> = ret.iter().map(|t| new_local(f, *t)).collect();
        let call = match term {
            Term::TailCall { func, args } => Inst::Call {
                dst: dst.clone(),
                func,
                args,
            },
            Term::TailCallIndirect {
                code,
                args,
                params,
                ret,
            } => Inst::CallIndirect {
                dst: dst.clone(),
                code,
                args,
                params,
                ret,
            },
            _ => unreachable!("matched above"),
        };
        let blk = &mut f.blocks[b as usize];
        blk.insts.push(call);
        blk.lines.push(0);
        blk.term = Term::Return(dst.into_iter().map(Operand::Local).collect());
    }

    /// Calls in `blocks` (and the blocks split from them) of functions that may suspend become
    /// calls of their variants, suspending while the callee is suspended.
    fn co_calls(&mut self, f: &mut Func, me: usize, mut blocks: Vec<BlockId>) {
        while let Some(b) = blocks.pop() {
            let Some(i) = f.blocks[b as usize].insts.iter().position(
                |i| matches!(i, Inst::Call { func, .. } if self.co_id[*func as usize].is_some()),
            ) else {
                continue;
            };
            let blk = &mut f.blocks[b as usize];
            let rest = blk.insts.split_off(i + 1);
            let rest_lines = blk.lines.split_off(i + 1);
            let Some(Inst::Call { dst, func, args }) = blk.insts.pop() else {
                unreachable!("the call")
            };
            let line = blk.lines.pop().unwrap_or(0);
            let term = std::mem::replace(&mut blk.term, Term::Panic("unreachable"));
            let h = func as usize;
            let nret = self.nret[h];

            let fr = new_local(f, Ty::Ptr);
            let st = new_local(f, I64);
            let mut pre = vec![
                Inst::Rt {
                    dst: Some(fr),
                    f: RtFn::Alloc,
                    args: vec![Operand::Int(0)],
                },
                Inst::Store {
                    ptr: Operand::Local(fr),
                    at: Cell::word(0),
                    src: Operand::Int(0),
                },
            ];
            for (k, a) in args.into_iter().enumerate() {
                pre.push(Inst::Store {
                    ptr: Operand::Local(fr),
                    at: Cell::word((nret + k + 1) as u32),
                    src: a,
                });
            }
            let blk = &mut f.blocks[b as usize];
            self.patches.push((me, fr, h));
            blk.lines.extend(std::iter::repeat_n(line, pre.len()));
            blk.insts.extend(pre);

            let mut post: Vec<Inst> = dst
                .iter()
                .enumerate()
                .map(|(j, d)| Inst::Load {
                    dst: *d,
                    ptr: Operand::Local(fr),
                    at: Cell::word((j + 1) as u32),
                })
                .collect();
            post.push(Inst::Rt {
                dst: None,
                f: RtFn::EnvFree,
                args: vec![Operand::Local(fr)],
            });
            let n_post = post.len();
            post.extend(rest);
            let done = new_block(f, post, term);
            let blk = &mut f.blocks[done as usize];
            blk.lines = std::iter::repeat_n(line, n_post)
                .chain(rest_lines)
                .collect();
            let call = new_block(
                f,
                vec![Inst::Call {
                    dst: vec![st],
                    func: self.co_id[h].expect("a variant"),
                    args: vec![Operand::Local(fr)],
                }],
                Term::Panic("unreachable"),
            );
            f.blocks[call as usize].lines = vec![line];
            let suspend = new_block(f, Vec::new(), Term::Suspend { resume: call });
            let otherwise = new_block(f, Vec::new(), Term::Panic("unreachable"));
            f.blocks[call as usize].term = Term::Switch {
                on: st,
                targets: vec![done, suspend],
                otherwise,
            };
            f.blocks[b as usize].term = Term::Jump(call);
            blocks.push(done);
        }
    }

    /// Keeps the pinned values in the frame words of their locals, which outlive a suspension,
    /// instead of in a stack slot that does not: `AddrOf` becomes an address in the frame and
    /// every other access goes through memory. A value takes at most a word a slot.
    fn frame_pins(&self, f: &mut Func, pinned: &HashSet<Local>, nret: u32) {
        let mut at = HashMap::new();
        for p in &f.pinned {
            let (first, last) = (p.slots[0].0, p.slots[p.slots.len() - 1].0);
            assert!(
                p.slots.is_sorted_by_key(|(l, _)| *l) && p.size <= 8 * (last - first + 1),
                "a pinned value fits the words of its locals"
            );
            let base = 8 * (nret + first);
            at.extend(p.slots.iter().map(|(l, c)| {
                let offset = base + c.offset;
                (*l, (base, Cell { offset, ..*c }))
            }));
        }
        let cell = |l: Local| at[&l].1;
        let mut blocks = std::mem::take(&mut f.blocks);
        for b in &mut blocks {
            let old = std::mem::take(&mut b.insts);
            let mut insts = Vec::new();
            let mut lines = Vec::new();
            for (mut i, line) in old.into_iter().zip(std::mem::take(&mut b.lines)) {
                if let Inst::AddrOf { dst, local } = i {
                    insts.push(Inst::Scalar {
                        dst: Some(dst),
                        op: ScalarOp::AddChecked,
                        ty: I64,
                        args: vec![Operand::Local(0), Operand::Int(at[&local].0.into())],
                    });
                    insts.push(Inst::Ptr {
                        dst,
                        op: PtrOp::Root,
                        ptr: Operand::Local(dst),
                        from: None,
                    });
                    lines.extend([line, line]);
                    continue;
                }
                // A pinned local lives in its frame word now, so its marker names that word.
                if let Inst::Move { places } = &mut i {
                    for p in places.iter_mut() {
                        if let Loc::Local(l) = *p
                            && pinned.contains(&l)
                        {
                            *p = Loc::Mem {
                                ptr: Operand::Local(0),
                                at: cell(l),
                            };
                        }
                    }
                }
                let (uses, defs) = uses_defs(&i);
                let mut tmps: Vec<(Local, Local)> = Vec::new();
                for l in uses.iter().chain(&defs) {
                    if pinned.contains(l) && !tmps.iter().any(|(p, _)| p == l) {
                        tmps.push((*l, new_local(f, f.locals[*l as usize])));
                    }
                }
                let rename = |l: Local| tmps.iter().find(|(p, _)| *p == l).map_or(l, |(_, t)| *t);
                for (p, t) in tmps.iter().filter(|(p, _)| uses.contains(p)) {
                    insts.push(Inst::Load {
                        dst: *t,
                        ptr: Operand::Local(0),
                        at: cell(*p),
                    });
                    lines.push(line);
                }
                map_inst(&mut i, &mut |l| rename(l));
                insts.push(i);
                lines.push(line);
                for (p, t) in tmps.iter().filter(|(p, _)| defs.contains(p)) {
                    insts.push(Inst::Store {
                        ptr: Operand::Local(0),
                        at: cell(*p),
                        src: Operand::Local(*t),
                    });
                    lines.push(line);
                }
            }
            let uses: Vec<Local> = term_uses(&b.term)
                .into_iter()
                .filter(|l| pinned.contains(l))
                .collect();
            let tmps: Vec<(Local, Local)> = uses
                .into_iter()
                .collect::<HashSet<_>>()
                .into_iter()
                .map(|p| (p, new_local(f, f.locals[p as usize])))
                .collect();
            for (p, t) in &tmps {
                insts.push(Inst::Load {
                    dst: *t,
                    ptr: Operand::Local(0),
                    at: cell(*p),
                });
                lines.push(0);
            }
            map_term(&mut b.term, &mut |l| {
                tmps.iter().find(|(p, _)| *p == l).map_or(l, |(_, t)| *t)
            });
            b.insts = insts;
            b.lines = lines;
        }
        f.blocks = blocks;
        f.pinned.clear();
    }

    /// `g$co`, as function `at`, from `g` before its task transform.
    fn make_co(&mut self, g: &Func, w: &Walk, at: usize) -> Func {
        let mut f = Func {
            unsafe_fn: g.unsafe_fn,
            allocator: None,
            name: format!("{}$co", g.name),
            params: 1,
            inout: Vec::new(),
            ret: vec![I64],
            locals: std::iter::once(Ty::Ptr)
                .chain(g.locals.iter().copied())
                .collect(),
            pinned: g
                .pinned
                .iter()
                .map(|p| Pin {
                    size: p.size,
                    slots: p.slots.iter().map(|(l, at)| (l + 1, *at)).collect(),
                })
                .collect(),
            blocks: g.blocks.clone(),
        };
        for b in &mut f.blocks {
            drop_frozen(b);
            b.insts.iter_mut().for_each(|i| map_inst(i, &mut |l| l + 1));
            map_term(&mut b.term, &mut |l| l + 1);
        }
        let reach: Vec<usize> = (0..f.blocks.len()).filter(|b| w.seen[*b]).collect();
        for b in &reach {
            self.untail(&mut f, *b as BlockId, true, &g.ret);
            if w.owner[*b].is_none() {
                for i in &mut f.blocks[*b].insts {
                    if let Inst::Rt {
                        f:
                            RtFn::ChanSend
                            | RtFn::ChanRecv
                            | RtFn::FutexWait
                            | RtFn::Explore
                            | RtFn::SelectWait
                            | RtFn::ChanTrySend
                            | RtFn::ChanTryRecv
                            | RtFn::ActorTake
                            | RtFn::ActorRetake
                            | RtFn::ActorSend,
                        args,
                        ..
                    } = i
                    {
                        *args.last_mut().expect("in_task") = Operand::Int(1);
                    }
                }
            }
        }
        self.co_calls(&mut f, at, reach.iter().map(|b| *b as BlockId).collect());
        // What `Suspend`s remain suspend the variant.
        let given = f.params + g.params;
        tasks::split(&mut f, true, given, &g.ret);

        let me = self
            .co_id
            .iter()
            .position(|c| *c == Some(at as FuncId))
            .expect("g");
        let nret = self.nret[me];
        let slot = |l: Local| (nret as u32) + l;

        // Results go to the frame, wherever the function returns from.
        for b in 0..f.blocks.len() {
            if let Term::Return(os) = f.blocks[b].term.clone() {
                let blk = &mut f.blocks[b];
                for (j, o) in os.into_iter().enumerate() {
                    blk.insts.push(Inst::Store {
                        ptr: Operand::Local(0),
                        at: Cell::word((j + 1) as u32),
                        src: o,
                    });
                    blk.lines.push(0);
                }
                blk.term = Term::Return(vec![Operand::Int(0)]);
            }
        }

        let pinned: HashSet<Local> = f.pinned_locals().collect();
        if !pinned.is_empty() {
            self.frame_pins(&mut f, &pinned, nret as u32);
        }
        let mut live = live_in(&f);
        live.iter_mut()
            .for_each(|l| l.retain(|x| !pinned.contains(x)));
        let state = new_local(&mut f, I64);
        let entry = new_block(&mut f, Vec::new(), Term::Panic("unreachable"));
        let mut reloads = vec![(0 as BlockId, entry)];
        for b in 0..f.blocks.len() {
            let Term::Suspend { resume } = f.blocks[b].term else {
                continue;
            };
            let idx = reloads.len();
            let blk = &mut f.blocks[b];
            for l in &live[resume as usize] {
                blk.insts.push(Inst::Store {
                    ptr: Operand::Local(0),
                    at: Cell::word(slot(*l)),
                    src: Operand::Local(*l),
                });
                blk.lines.push(0);
            }
            blk.insts.push(Inst::Store {
                ptr: Operand::Local(0),
                at: Cell::word(0),
                src: Operand::Int(idx as i128),
            });
            blk.lines.push(0);
            blk.term = Term::Return(vec![Operand::Int(1)]);
            let r = new_block(&mut f, Vec::new(), Term::Jump(resume));
            reloads.push((resume, r));
        }
        for (target, r) in &reloads {
            let loads: Vec<Inst> = live[*target as usize]
                .iter()
                .map(|l| Inst::Load {
                    dst: *l,
                    ptr: Operand::Local(0),
                    at: Cell::word(slot(*l)),
                })
                .collect();
            let blk = &mut f.blocks[*r as usize];
            blk.lines = vec![0; loads.len()];
            blk.insts = loads;
            blk.term = Term::Jump(*target);
        }
        // Block 0 is the entry: swap the dispatcher in, and the old entry out.
        let otherwise = new_block(&mut f, Vec::new(), Term::Panic("unreachable"));
        let disp = Block {
            insts: vec![Inst::Load {
                dst: state,
                ptr: Operand::Local(0),
                at: Cell::word(0),
            }],
            lines: vec![0],
            term: Term::Switch {
                on: state,
                targets: reloads.iter().map(|(_, r)| *r).collect(),
                otherwise,
            },
        };
        let old = f.blocks.len() as BlockId;
        f.blocks.push(disp);
        f.blocks.swap(0, old as usize);
        for b in &mut f.blocks {
            swap_targets(&mut b.term, 0, old);
        }
        f
    }
}

pub(crate) fn succs(t: &Term) -> Vec<BlockId> {
    match t {
        Term::Jump(b) | Term::Suspend { resume: b } | Term::Unwind { drops: b } => vec![*b],
        Term::Branch { then, els, .. } => vec![*then, *els],
        Term::Switch {
            targets, otherwise, ..
        } => targets.iter().copied().chain([*otherwise]).collect(),
        Term::Par { tasks, join } => tasks.iter().copied().chain([*join]).collect(),
        Term::TaskEnd
        | Term::Return(_)
        | Term::TailCall { .. }
        | Term::TailCallIndirect { .. }
        | Term::Panic(_)
        | Term::PanicFields { .. } => Vec::new(),
    }
}

fn swap_targets(t: &mut Term, a: BlockId, b: BlockId) {
    let sw = |x: &mut BlockId| {
        if *x == a {
            *x = b;
        } else if *x == b {
            *x = a;
        }
    };
    match t {
        Term::Jump(x) | Term::Suspend { resume: x } | Term::Unwind { drops: x } => sw(x),
        Term::Branch { then, els, .. } => {
            sw(then);
            sw(els);
        }
        Term::Switch {
            targets, otherwise, ..
        } => {
            targets.iter_mut().for_each(sw);
            sw(otherwise);
        }
        Term::Par { tasks, join } => {
            tasks.iter_mut().for_each(sw);
            sw(join);
        }
        Term::TaskEnd
        | Term::Return(_)
        | Term::TailCall { .. }
        | Term::TailCallIndirect { .. }
        | Term::Panic(_)
        | Term::PanicFields { .. } => {}
    }
}

fn map_op(o: &mut Operand, m: &mut impl FnMut(Local) -> Local) {
    if let Operand::Local(l) = o {
        *l = m(*l);
    }
}

/// Renames every local of `i`, including the one whose address `AddrOf` takes.
pub(crate) fn map_inst(i: &mut Inst, m: &mut impl FnMut(Local) -> Local) {
    let ops: Vec<&mut Operand> = match i {
        Inst::Copy { dst, src } => {
            *dst = m(*dst);
            vec![src]
        }
        Inst::Scalar { dst, args, .. } | Inst::Rt { dst, args, .. } => {
            if let Some(d) = dst {
                *d = m(*d);
            }
            args.iter_mut().collect()
        }
        Inst::Call { dst, args, .. } => {
            dst.iter_mut().for_each(|d| *d = m(*d));
            args.iter_mut().collect()
        }
        Inst::CallIndirect {
            dst, code, args, ..
        } => {
            dst.iter_mut().for_each(|d| *d = m(*d));
            std::iter::once(code).chain(args.iter_mut()).collect()
        }
        Inst::Load { dst, ptr, .. } => {
            *dst = m(*dst);
            vec![ptr]
        }
        Inst::Store { ptr, src, .. } => vec![ptr, src],
        Inst::Atomic { dst, ptr, args, .. } => {
            if let Some(d) = dst {
                *d = m(*d);
            }
            std::iter::once(ptr).chain(args.iter_mut()).collect()
        }
        Inst::AddrOf { dst, local } => {
            *dst = m(*dst);
            *local = m(*local);
            Vec::new()
        }
        Inst::Arm(_) | Inst::Fence { .. } => Vec::new(),
        Inst::Retag { ptr, .. } => {
            *ptr = m(*ptr);
            Vec::new()
        }
        Inst::Ptr { dst, ptr, from, .. } => {
            *dst = m(*dst);
            std::iter::once(ptr).chain(from).collect()
        }
        Inst::Freeze { ptr, owner } => {
            *owner = m(*owner);
            vec![ptr]
        }
        Inst::Thaw { owner } => {
            *owner = m(*owner);
            Vec::new()
        }
        Inst::Move { places } => places
            .iter_mut()
            .filter_map(|p| match p {
                Loc::Local(l) => {
                    *l = m(*l);
                    None
                }
                Loc::Mem { ptr, .. } => Some(ptr),
            })
            .collect(),
    };
    ops.into_iter().for_each(|o| map_op(o, m));
}

pub(crate) fn map_term(t: &mut Term, m: &mut impl FnMut(Local) -> Local) {
    match t {
        Term::Branch { cond, .. } => map_op(cond, m),
        Term::Switch { on, .. } => *on = m(*on),
        Term::Return(os) | Term::TailCall { args: os, .. } => {
            os.iter_mut().for_each(|o| map_op(o, m))
        }
        Term::TailCallIndirect { code, args, .. } => std::iter::once(code)
            .chain(args.iter_mut())
            .for_each(|o| map_op(o, m)),
        Term::PanicFields { fields, msg, .. } => {
            fields.iter_mut().for_each(|(a, b)| {
                map_op(a, m);
                map_op(b, m);
            });
            msg.iter_mut().for_each(|o| map_op(o, m));
        }
        Term::Jump(_)
        | Term::Par { .. }
        | Term::Suspend { .. }
        | Term::Unwind { .. }
        | Term::TaskEnd
        | Term::Panic(_) => {}
    }
}

/// Takes the `Freeze` and `Thaw` markers out of a block of a coroutine: a resume is a new frame,
/// where the binding a marker names has no identity, so the checker under-reports there.
fn drop_frozen(b: &mut Block) {
    let keep: Vec<bool> = b
        .insts
        .iter()
        .map(|i| !matches!(i, Inst::Freeze { .. } | Inst::Thaw { .. }))
        .collect();
    let mut it = keep.iter();
    b.insts.retain(|_| *it.next().expect("one each"));
    let mut it = keep.iter();
    b.lines.retain(|_| *it.next().expect("one each"));
}

pub(crate) fn uses_defs(i: &Inst) -> (Vec<Local>, Vec<Local>) {
    let l = |o: &Operand| match o {
        Operand::Local(l) => Some(*l),
        _ => None,
    };
    match i {
        Inst::Copy { dst, src } => (l(src).into_iter().collect(), vec![*dst]),
        Inst::Scalar { dst, args, .. } | Inst::Rt { dst, args, .. } => (
            args.iter().filter_map(l).collect(),
            dst.iter().copied().collect(),
        ),
        Inst::Call { dst, args, .. } => (args.iter().filter_map(l).collect(), dst.clone()),
        Inst::CallIndirect {
            dst, code, args, ..
        } => (
            std::iter::once(code).chain(args).filter_map(l).collect(),
            dst.clone(),
        ),
        Inst::Load { dst, ptr, .. } => (l(ptr).into_iter().collect(), vec![*dst]),
        Inst::Store { ptr, src, .. } => {
            ([ptr, src].into_iter().filter_map(l).collect(), Vec::new())
        }
        Inst::Atomic { dst, ptr, args, .. } => (
            std::iter::once(ptr).chain(args).filter_map(l).collect(),
            dst.iter().copied().collect(),
        ),
        Inst::AddrOf { dst, local } => (vec![*local], vec![*dst]),
        Inst::Retag { ptr, .. } => (vec![*ptr], vec![*ptr]),
        Inst::Ptr { dst, ptr, from, .. } => {
            let reads = std::iter::once(ptr).chain(from).filter_map(l);
            (reads.collect(), vec![*dst])
        }
        Inst::Freeze { ptr, .. } => (l(ptr).into_iter().collect(), Vec::new()),
        Inst::Thaw { .. } => (Vec::new(), Vec::new()),
        // A marker reads its pointers and names its locals where it stands, as the validator
        // (I103) counts a moved local as read, so a resume restores it.
        Inst::Move { places } => (
            places
                .iter()
                .filter_map(|p| match p {
                    Loc::Mem { ptr, .. } => l(ptr),
                    Loc::Local(x) => Some(*x),
                })
                .collect(),
            Vec::new(),
        ),
        Inst::Arm(_) | Inst::Fence { .. } => (Vec::new(), Vec::new()),
    }
}

pub(crate) fn term_uses(t: &Term) -> Vec<Local> {
    let l = |o: &Operand| match o {
        Operand::Local(l) => Some(*l),
        _ => None,
    };
    match t {
        Term::Branch { cond, .. } => l(cond).into_iter().collect(),
        Term::Switch { on, .. } => vec![*on],
        Term::Return(os) | Term::TailCall { args: os, .. } => os.iter().filter_map(l).collect(),
        Term::TailCallIndirect { code, args, .. } => {
            std::iter::once(code).chain(args).filter_map(l).collect()
        }
        Term::PanicFields { fields, msg, .. } => fields
            .iter()
            .flat_map(|(a, b)| [a, b])
            .chain(msg)
            .filter_map(l)
            .collect(),
        Term::Jump(_)
        | Term::Par { .. }
        | Term::Suspend { .. }
        | Term::Unwind { .. }
        | Term::TaskEnd
        | Term::Panic(_) => Vec::new(),
    }
}

/// The locals live on entry to each block, sorted, without the frame (local 0).
fn live_in(f: &Func) -> Vec<Vec<Local>> {
    let mut live = live_sets(f);
    live.iter_mut().for_each(|l| l.retain(|x| *x != 0));
    live
}

/// The locals live on entry to each block, sorted.
pub(crate) fn live_sets(f: &Func) -> Vec<Vec<Local>> {
    let n = f.blocks.len();
    let mut gen_kill: Vec<(HashSet<Local>, HashSet<Local>)> = Vec::with_capacity(n);
    for b in &f.blocks {
        let (mut g, mut k) = (HashSet::new(), HashSet::new());
        for i in &b.insts {
            let (u, d) = uses_defs(i);
            g.extend(u.into_iter().filter(|x| !k.contains(x)));
            k.extend(d);
        }
        g.extend(term_uses(&b.term).into_iter().filter(|x| !k.contains(x)));
        gen_kill.push((g, k));
    }
    let mut live: Vec<HashSet<Local>> = vec![HashSet::new(); n];
    loop {
        let mut changed = false;
        for b in (0..n).rev() {
            let mut s: HashSet<Local> = HashSet::new();
            for t in succs(&f.blocks[b].term) {
                s.extend(live[t as usize].iter().copied());
            }
            let (g, k) = &gen_kill[b];
            let mut inn: HashSet<Local> = s.difference(k).copied().collect();
            inn.extend(g.iter().copied());
            if inn != live[b] {
                live[b] = inn;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    live.into_iter()
        .map(|s| {
            let mut v: Vec<Local> = s.into_iter().collect();
            v.sort_unstable();
            v
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frame_size_patch_follows_a_pinned_store() {
        let base = |name: &str, locals: Vec<Ty>| Func {
            name: name.into(),
            unsafe_fn: false,
            allocator: None,
            params: 0,
            inout: vec![],
            ret: vec![],
            locals,
            pinned: vec![],
            blocks: vec![],
        };
        let mut outer = base("outer", vec![I64]);
        outer.pinned = vec![Pin {
            size: 8,
            slots: vec![(0, Cell::word(0))],
        }];
        new_block(
            &mut outer,
            vec![
                Inst::Copy {
                    dst: 0,
                    src: Operand::Int(7),
                },
                Inst::Call {
                    dst: vec![],
                    func: 1,
                    args: vec![],
                },
            ],
            Term::Return(vec![]),
        );
        let mut inner = base("inner", vec![I64]);
        new_block(
            &mut inner,
            vec![Inst::Rt {
                dst: Some(0),
                f: RtFn::FutexWait,
                args: vec![Operand::Int(0); 2],
            }],
            Term::Return(vec![]),
        );
        let mut program = Program {
            funcs: vec![outer, inner],
            main: Some(0),
            exports: Vec::new(),
            strings: vec![],
        };
        run(&mut program);
        let size = program.funcs[3].locals.len() as i128;
        let allocations: Vec<_> = program.funcs[2]
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| match i {
                Inst::Rt {
                    f: RtFn::Alloc,
                    args,
                    ..
                } => Some(args.as_slice()),
                _ => None,
            })
            .collect();
        assert_eq!(allocations, [&[Operand::Int(size)]]);
    }

    #[test]
    fn move_marker_uses_its_locals_and_word_pointers() {
        let i = Inst::Move {
            places: vec![
                Loc::Local(3),
                Loc::Mem {
                    ptr: Operand::Local(5),
                    at: Cell::word(1),
                },
                Loc::Mem {
                    ptr: Operand::Int(0),
                    at: Cell::word(0),
                },
            ],
        };
        assert_eq!(uses_defs(&i), (vec![3, 5], Vec::new()));
    }
}
