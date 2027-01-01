//! Reads and writes of values in byte memory whose sums' variants share bytes (5.1, RFC 0083 D6):
//! a slot of a variant is read or written only while the sum's tag says it is there. A slot of
//! another variant reads as zero, as a constructor leaves it.

use super::*;
use yan_rt::elem::Niche;

/// The outermost sum among `spots` from `lo` on that slot `i` depends on, as the slot of its tag,
/// and the variant it is a slot of.
fn owner(spots: &[Spot], lo: usize, mut i: usize) -> Option<(usize, u32)> {
    let mut out = None;
    while let Some(w) = spots[i].when
        && let Some(tag) = i.checked_sub(w.back as usize).filter(|t| *t >= lo)
    {
        (i, out) = (tag, Some((tag, w.tag)));
    }
    out
}

/// The slots from `i` on that belong to one variant or to none; from `lo` on.
fn run(spots: &[Spot], lo: usize, i: usize, hi: usize) -> (Option<(usize, u32)>, usize) {
    let own = owner(spots, lo, i);
    let end = (i + 1..hi).find(|j| owner(spots, lo, *j) != own);
    (own, end.unwrap_or(hi))
}

/// A value in locals whose address is taken and whose slots share memory. The memory holds it: it is
/// loaded before each use of a local and stored after each write of one.
pub(super) struct Shared {
    locals: Vec<Local>,
    spots: Vec<Spot>,
    /// The first of its words.
    word: Local,
}

impl Fn<'_, '_> {
    /// The address of the value in `locals`, which lies in memory as `m` from now on.
    pub(super) fn address_shared(&mut self, locals: &[Local], m: crate::layout::Mem) -> Operand {
        if let Some(s) = self.shared.iter().find(|s| s.locals == locals) {
            let local = s.word;
            return self.addr_of(local);
        }
        let word = self.pin_words(false, (m.elem.size as usize).div_ceil(8), |_| I64);
        self.shared.push(Shared {
            locals: locals.to_vec(),
            spots: m.cells,
            word,
        });
        self.addr_of(word)
    }

    /// Words in memory, of the types `ty` gives, and the first of them; `key` as in [`Pin`].
    pub(super) fn pin_words(
        &mut self,
        key: bool,
        n: usize,
        ty: impl std::ops::Fn(usize) -> Ty,
    ) -> Local {
        let slots = (0..n).map(|i| (self.local(ty(i)), Cell::word(i as u32)));
        let slots: Vec<_> = slots.collect();
        let first = slots[0].0;
        let size = 8 * n as u32;
        self.pinned.push(Pin { size, key, slots });
        first
    }

    pub(super) fn addr_of(&mut self, local: Local) -> Operand {
        let dst = self.local(I64);
        self.emit(Inst::AddrOf { dst, local });
        Operand::Local(dst)
    }

    /// Keeps the values of `shared` in their memory, once the whole function is lowered: a use may
    /// come before the address in the text and after it in a loop.
    pub(super) fn keep_shared(&mut self, params: u32) {
        let shared = std::mem::take(&mut self.shared);
        for s in &shared {
            let of = |ls: &[Local]| ls.iter().any(|l| s.locals.contains(l));
            let read = |o: &Operand| matches!(o, Operand::Local(l) if s.locals.contains(l));
            for b in 0..self.blocks.len() {
                let old = std::mem::replace(
                    &mut self.blocks[b],
                    Block {
                        insts: Vec::new(),
                        lines: Vec::new(),
                        term: Term::Panic("unreachable"),
                    },
                );
                (self.cur, self.done[b]) = (b as BlockId, false);
                // Its locals are written one by one, and each write stores what the tag says.
                match b {
                    0 if of(&(0..params).collect::<Vec<_>>()) => self.shared_out(s),
                    0 => self.zero_locals(&s.locals),
                    _ => {}
                }
                for (i, line) in old.insts.into_iter().zip(old.lines) {
                    self.line = line;
                    if crate::validate::operands(&i).into_iter().any(read) {
                        self.shared_in(s);
                    }
                    let wrote = of(&crate::validate::dsts(&i));
                    self.push_one(i);
                    if wrote {
                        self.shared_out(s);
                    }
                }
                let returns = matches!(old.term, Term::Return(_));
                if crate::validate::term_operands(&old.term).any(read) || returns && of(&self.inout)
                {
                    self.shared_in(s);
                }
                self.finish(old.term);
            }
        }
    }

    fn shared_in(&mut self, s: &Shared) {
        let p = self.addr_of(s.word);
        self.load_into(&p, &s.spots, &s.locals, (0, s.spots.len()));
    }

    fn shared_out(&mut self, s: &Shared) {
        let p = self.addr_of(s.word);
        let v = s.locals.iter().map(|l| Operand::Local(*l)).collect();
        self.store_spots(&p, &s.spots, v);
    }

    /// The slots of an `s` at `p`, each at its place.
    pub(super) fn load_spots(&mut self, p: &Operand, spots: &[Spot], s: &Shape) -> Vec<Operand> {
        if spots.iter().all(Spot::is_plain) {
            return self.load(p, spots.iter().map(|s| s.cell), s);
        }
        let tys = s.tys();
        let dst: Vec<_> = tys.iter().map(|t| self.local(*t)).collect();
        self.load_into(p, spots, &dst, (0, spots.len()));
        dst.into_iter().map(Operand::Local).collect()
    }

    fn load_into(&mut self, p: &Operand, spots: &[Spot], dst: &[Local], (lo, hi): (usize, usize)) {
        let zeroed = (lo..hi).filter(|i| owner(spots, lo, *i).is_some());
        for i in zeroed {
            let src = zero(self.locals[dst[i] as usize]);
            self.emit(Inst::Copy { dst: dst[i], src });
        }
        self.each_run(
            spots,
            (lo, hi),
            |t| Operand::Local(dst[t]),
            &mut |me, own, i, end| {
                if own {
                    return me.load_into(p, spots, dst, (i, end));
                }
                for (d, s) in dst[i..end].iter().zip(&spots[i..end]) {
                    let (dst, ptr, at) = (*d, p.clone(), s.cell);
                    let i = match (at.size, s.niche) {
                        (0, _) => Inst::Copy {
                            dst,
                            src: Operand::Unit,
                        },
                        (_, Some(n)) => {
                            let src = me.niche_tag(ptr, at, n);
                            Inst::Copy { dst, src }
                        }
                        _ => Inst::Load { dst, ptr, at },
                    };
                    me.emit(i);
                }
            },
        );
    }

    /// Writes the slots `v` to their places at `p`.
    pub(super) fn store_spots(&mut self, p: &Operand, spots: &[Spot], v: Vec<Operand>) {
        self.store_from(p, spots, &v, (0, spots.len()));
    }

    fn store_from(&mut self, p: &Operand, spots: &[Spot], v: &[Operand], (lo, hi): (usize, usize)) {
        self.each_run(spots, (lo, hi), |t| v[t].clone(), &mut |me, own, i, end| {
            if own {
                return me.store_from(p, spots, v, (i, end));
            }
            for (s, v) in spots[i..end].iter().zip(&v[i..end]) {
                match s.niche {
                    None => me.store(p, std::iter::once(s.cell), vec![v.clone()]),
                    Some(n) => me.store_niche_tag(p, s.cell, n, v.clone()),
                }
            }
        });
    }

    /// The tag that the niche `n` in the cell `at` holds.
    fn niche_tag(&mut self, ptr: Operand, at: Cell, n: Niche) -> Operand {
        let v = self.local(I64);
        self.emit(Inst::Load { dst: v, ptr, at });
        let v = Operand::Local(v);
        let full = Operand::Int(n.full.into());
        let start = Operand::Int(n.start.into());
        if n.count == 1 {
            let is = self.scalar_op(ScalarOp::Eq, I64, vec![v, start]);
            let other = Operand::Int(n.tag(n.start).into());
            return self.pick(is, other, full);
        }
        // Below eight bytes, no value of the variant is past the niche's first, except for a C
        // enum, whose niche is its first integers.
        let mut is = self.scalar_op(ScalarOp::Ge, I64, vec![v.clone(), start.clone()]);
        if at.size == 8 || n.start == 0 {
            let end = Operand::Int(i128::from(n.start) + i128::from(n.count));
            let below = self.scalar_op(ScalarOp::Lt, I64, vec![v.clone(), end]);
            is = self.scalar_op(ScalarOp::And, Ty::Bool, vec![is, below]);
        }
        let out = self.local(I64);
        self.emit(Inst::Copy {
            dst: out,
            src: full,
        });
        let (other, join) = self.branch(is);
        self.cur = other;
        let k = self.scalar_op(ScalarOp::SubChecked, I64, vec![v, start]);
        let t = self.after(k, n.full, 1);
        self.emit(Inst::Copy { dst: out, src: t });
        self.goto(join);
        self.cur = join;
        Operand::Local(out)
    }

    /// `k`, or `k + by` from `from` on.
    fn after(&mut self, k: Operand, from: u32, by: i128) -> Operand {
        let past = self.scalar_op(
            ScalarOp::Ge,
            I64,
            vec![k.clone(), Operand::Int(from.into())],
        );
        let moved = self.scalar_op(ScalarOp::AddChecked, I64, vec![k.clone(), Operand::Int(by)]);
        self.pick(past, moved, k)
    }

    /// Writes the value that stands for `tag`, unless the bytes are the fields' of `n.full`.
    fn store_niche_tag(&mut self, p: &Operand, at: Cell, n: Niche, tag: Operand) {
        let put = |me: &mut Self, src: Operand| {
            let ptr = p.clone();
            me.emit(Inst::Store { ptr, at, src });
        };
        if let Operand::Int(k) = tag {
            if let Some(v) = n.value(k as u64) {
                put(self, Operand::Int(v.into()));
            }
            return;
        }
        let (own, other) = self.branch_eq(tag.clone(), n.full.into());
        self.cur = other;
        let v = match n.count {
            1 => Operand::Int(n.start.into()),
            _ => {
                let k = self.after(tag, n.full, -1);
                let start = Operand::Int(n.start.into());
                self.scalar_op(ScalarOp::AddChecked, I64, vec![k, start])
            }
        };
        put(self, v);
        self.goto(own);
        self.cur = own;
    }

    /// Runs `f` on each run of slots in `lo..hi`, one of a variant only where the sum's tag, which
    /// `tag` gives by its slot, says so; `f` gets whether it is one.
    fn each_run(
        &mut self,
        spots: &[Spot],
        (lo, hi): (usize, usize),
        tag: impl std::ops::Fn(usize) -> Operand,
        f: &mut impl FnMut(&mut Self, bool, usize, usize),
    ) {
        let mut i = lo;
        // The sum whose variants are being told apart, and where its last one goes on.
        let mut open: Option<(usize, BlockId)> = None;
        while i < hi {
            let (own, end) = run(spots, lo, i, hi);
            if let Some((t, join)) = open
                && own.is_none_or(|(o, _)| o != t)
            {
                self.goto(join);
                self.cur = join;
                open = None;
            }
            match own.map(|(t, v)| (t, i128::from(v), tag(t))) {
                None => f(self, false, i, end),
                Some((_, v, Operand::Int(k))) => {
                    if k == v {
                        f(self, true, i, end);
                    }
                }
                Some((t, v, k)) => {
                    let join = open.map_or_else(|| self.block_new(), |(_, j)| j);
                    open = Some((t, join));
                    let (this, next) = self.branch_eq(k, v);
                    self.cur = this;
                    f(self, true, i, end);
                    self.goto(join);
                    self.cur = next;
                }
            }
            i = end;
        }
        if let Some((_, join)) = open {
            self.goto(join);
            self.cur = join;
        }
    }
}
