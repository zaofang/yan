//! `std.sync.once` and `std.sync.lazy` (6.3) in native code. A `Once[T]` is a block whose word 0
//! is the state (0 empty, 1 being written, 2 set) and whose words from 1 hold `T`. A `Lazy[T]` is a
//! block whose word 0 is the state (0 pending, 1 running, 2 set), words 1 and 2 are the
//! initializer's code and environment, and words from 3 hold `T`. A cooperative task never runs two
//! initializers at once, so a `Lazy` found running is forced inside its own initializer: a deadlock
//! (R396).
//!
//! The state word is the synchronisation point (6.5: initialization happens before every
//! observation), so it is taken with atomic accesses, as a `Mutex` flag is, and the machine's race
//! detector sees the edge through its release/acquire model: a read that finds the state set is
//! an acquire, the store that sets it is a release, and the claim of an empty cell is a
//! compare-exchange, so at most one initializer's value is written. Nothing runs between a claim and
//! its release, so no task observes state 1 of a `Once`.

use super::*;

pub(super) const ONCE_IDS: &[registry::Id] = &[
    id::STD_SYNC_ONCE_ONCE,
    id::STD_SYNC_ONCE_GET_OR_INIT,
    id::STD_SYNC_ONCE_GET,
    id::STD_SYNC_LAZY_LAZY,
    id::STD_SYNC_LAZY_FORCE,
];

const CLAIMED: i128 = 1;
const SET: i128 = 2;
const ONCE_VALUE: u32 = 1;
const LAZY_INIT: u32 = 1;
const LAZY_VALUE: u32 = 3;

fn init_fn(e: &Shape) -> Shape {
    Shape::Fn(Vec::new(), Box::new(e.clone()))
}

impl<'m> Fn<'_, 'm> {
    /// Whether the state word is `state`, read with acquire, so a reader that finds it set is
    /// ordered after the writes of the initializer that set it.
    pub(super) fn state_is(&mut self, p: &Operand, state: i128) -> Operand {
        let st = self.local(I64);
        self.emit(Inst::Atomic {
            dst: Some(st),
            op: AtomicOp::Load,
            ty: I64,
            order: MemOrder::Acquire,
            failure: MemOrder::SeqCst,
            ptr: p.clone(),
            args: vec![],
        });
        self.scalar_op(
            ScalarOp::Eq,
            I64,
            vec![Operand::Local(st), Operand::Int(state)],
        )
    }

    /// Claims an empty or pending cell (state 0 to 1); the state found. A failed claim acquires,
    /// so a cell found set is read after the initializer that set it.
    pub(super) fn claim(&mut self, p: &Operand) -> Operand {
        let old = self.local(I64);
        self.emit(Inst::Atomic {
            dst: Some(old),
            op: AtomicOp::Cas,
            ty: I64,
            order: MemOrder::Acquire,
            failure: MemOrder::Acquire,
            ptr: p.clone(),
            args: vec![Operand::Int(0), Operand::Int(CLAIMED)],
        });
        Operand::Local(old)
    }

    /// Sets the state with release, publishing the value written before it.
    pub(super) fn publish(&mut self, p: &Operand) {
        self.emit(Inst::Atomic {
            dst: None,
            op: AtomicOp::Store,
            ty: I64,
            order: MemOrder::Release,
            failure: MemOrder::SeqCst,
            ptr: p.clone(),
            args: vec![Operand::Int(SET)],
        });
    }

    /// The state of a new cell, a plain store: no other task can reach it yet.
    fn set_state(&mut self, p: &Operand, state: i128) {
        self.emit(Inst::Store {
            ptr: p.clone(),
            at: Cell::word(0),
            src: Operand::Int(state),
        });
    }

    pub(super) fn once_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<()> {
        let args = Self::value_args(c)?;
        let set = |me: &mut Self, v: Vec<Operand>| {
            if let Some(d) = &dst {
                me.copy_to(&d.locals.clone(), v);
            }
        };
        let Some(e) = self.targ(c)? else {
            return unsupported("a `Once` or `Lazy` without its type");
        };
        match (id, args.as_slice()) {
            (id::STD_SYNC_ONCE_ONCE, []) => {
                let words = 1 + e.width() as i128;
                let p = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(words)]);
                self.set_state(&p, 0);
                set(self, vec![p]);
            }
            (id::STD_SYNC_LAZY_LAZY, [(_, f)]) => {
                let f = self.atom(f, &init_fn(&e))?;
                let words = LAZY_VALUE as i128 + e.width() as i128;
                let p = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(words)]);
                self.set_state(&p, 0);
                self.write(&At::Words(p.clone(), LAZY_INIT), f);
                set(self, vec![p]);
            }
            (id::STD_SYNC_ONCE_GET, [(_, o)]) => {
                let p = self.scalar1(o)?;
                let ok = self.state_is(&p, SET);
                let Some(d) = &dst else {
                    return Ok(());
                };
                let ds = d.shape.clone();
                self.some_if(ok, &dst, &ds, |me| {
                    let v = me.read(&At::Words(p.clone(), ONCE_VALUE), &e);
                    me.clone_value(v, &e)
                })?;
            }
            (id::STD_SYNC_ONCE_GET_OR_INIT, [(_, o), (_, f)]) => {
                let p = self.scalar1(o)?;
                let f = self.atom(f, &init_fn(&e))?;
                let done = self.state_is(&p, SET);
                let (set_b, empty) = self.branch(done);
                let join = self.block_new();
                self.cur = set_b;
                let v = self.read(&At::Words(p.clone(), ONCE_VALUE), &e);
                let v = self.clone_value(v, &e)?;
                set(self, v);
                self.goto(join);
                self.cur = empty;
                let r = self.call_closure(&f, &[], &e);
                // Another initializer, re-entrant or in another task, may have set the cell
                // first; the first value stays.
                let old = self.claim(&p);
                let won = self.scalar_op(ScalarOp::Eq, I64, vec![old, Operand::Int(0)]);
                let (first, lost) = self.branch(won);
                self.cur = lost;
                self.glue(&e, &r);
                let v = self.read(&At::Words(p.clone(), ONCE_VALUE), &e);
                let v = self.clone_value(v, &e)?;
                set(self, v);
                self.goto(join);
                self.cur = first;
                self.write(&At::Words(p.clone(), ONCE_VALUE), r.clone());
                self.publish(&p);
                let r = self.clone_value(r, &e)?;
                set(self, r);
                self.goto(join);
                self.cur = join;
            }
            (id::STD_SYNC_LAZY_FORCE, [(_, l)]) => {
                let p = self.scalar1(l)?;
                let done = self.state_is(&p, SET);
                let (set_b, rest) = self.branch(done);
                let join = self.block_new();
                self.cur = set_b;
                let v = self.read(&At::Words(p.clone(), LAZY_VALUE), &e);
                let v = self.clone_value(v, &e)?;
                set(self, v);
                self.goto(join);
                self.cur = rest;
                let old = self.claim(&p);
                let pending = self.scalar_op(ScalarOp::Eq, I64, vec![old.clone(), Operand::Int(0)]);
                let (go, taken) = self.branch(pending);
                // Set since the first read: read the value the failed claim acquired.
                self.cur = taken;
                let now_set = self.scalar_op(ScalarOp::Eq, I64, vec![old, Operand::Int(SET)]);
                let (late, running) = self.branch(now_set);
                self.cur = late;
                let v = self.read(&At::Words(p.clone(), LAZY_VALUE), &e);
                let v = self.clone_value(v, &e)?;
                set(self, v);
                self.goto(join);
                self.cur = running;
                self.finish(Term::Panic("deadlock.lazy_reentry"));
                self.cur = go;
                let f = self.read(&At::Words(p.clone(), LAZY_INIT), &init_fn(&e));
                let r = self.call_closure(&f, &[], &e);
                self.glue(&init_fn(&e), &f);
                self.write(&At::Words(p.clone(), LAZY_VALUE), r.clone());
                self.publish(&p);
                let r = self.clone_value(r, &e)?;
                set(self, r);
                self.goto(join);
                self.cur = join;
            }
            _ => {
                return unsupported(format!(
                    "call of `{}` with these arguments",
                    c.path.join(".")
                ));
            }
        }
        Ok(())
    }

    /// Drop glue of a `Once` (`lazy` false) or `Lazy`: the value if set, the initializer's
    /// environment if never run, then the block.
    pub(super) fn once_glue(&mut self, inner: &Shape, lazy: bool, block: Operand) {
        if lazy {
            let pending = self.state_is(&block, 0);
            let (yes, no) = self.branch(pending);
            let join = self.block_new();
            self.cur = yes;
            let f = self.read(&At::Words(block.clone(), LAZY_INIT), &init_fn(inner));
            self.glue(&init_fn(inner), &f);
            self.goto(join);
            self.cur = no;
            self.goto(join);
            self.cur = join;
        }
        if Self::has_heap(inner) {
            let at = if lazy { LAZY_VALUE } else { ONCE_VALUE };
            let done = self.state_is(&block, SET);
            let (yes, no) = self.branch(done);
            let join = self.block_new();
            self.cur = yes;
            let v = self.read(&At::Words(block.clone(), at), inner);
            self.glue(inner, &v);
            self.goto(join);
            self.cur = no;
            self.goto(join);
            self.cur = join;
        }
        self.free(RtFn::EnvFree, block);
    }
}
