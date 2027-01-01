//! Top-level `Lazy` items (RFC 0139 D2, D3) in native code. The item `lazy P: T = init` has a
//! block of its own that the runtime keeps for the whole run (`RtFn::LazySlot`, by the item's
//! index): word 0 is the state (0 pending, 1 running, 2 set) and the words from 1 hold `T`. A
//! read `let v: View[T] = P()` forces it with the protocol of a `std.sync.lazy` cell (`once.rs`):
//! the claim is a compare-exchange, the store that sets the state a release and a read that
//! finds it set an acquire, so the initializer runs once and every reader sees its writes. The
//! state word is accessed atomically, which keeps a function that reads an item off the worker
//! pool (`pool.rs`), so its tasks are cooperative and never run two initializers at once. The
//! threads of a C program that calls a library can: `RtFn::LazyWait` waits while another thread
//! runs the item's initializer, and one found running after that needs its own item, a deadlock
//! (R396).
//!
//! The view is the value's words, borrowed: `copy v` copies them as a `T`, a `let` argument
//! passes them, and nothing drops them; the value lives until `main` returns. `RtFn::LazyInit`
//! brackets the initializer's call and the store of its value, so the runtime knows the blocks that hold the value.

use super::*;

const SET: i128 = 2;
const VALUE: u32 = 1;

/// The module's `lazy` items, by their path in the module: each one's index, the item, and its
/// initializer's path in the module, the key a call of it is lowered by.
pub(super) struct Items<'m> {
    module: String,
    by_path: HashMap<String, (usize, &'m y::Lazy, Vec<String>)>,
}

impl<'m> Items<'m> {
    pub(super) fn of(m: &'m y::Module) -> Self {
        let module = m.path.join(".");
        let mut by_path = HashMap::new();
        for i in &m.items {
            if let y::ItemKind::Lazy(l) = &i.kind {
                let k = by_path.len();
                let path = strip(&module, &l.path);
                let init = strip(&module, &l.init)
                    .split('.')
                    .map(str::to_owned)
                    .collect();
                by_path.insert(path, (k, l, init));
            }
        }
        Items { module, by_path }
    }

    /// How many items there are: the index of a block that none of them has.
    pub(super) fn len(&self) -> usize {
        self.by_path.len()
    }

    fn get(&self, path: &[String]) -> Option<(usize, &'m y::Lazy, Vec<String>)> {
        self.by_path.get(&strip(&self.module, path)).cloned()
    }
}

fn strip(module: &str, path: &[String]) -> String {
    let p = path.join(".");
    match p.strip_prefix(&format!("{module}.")) {
        Some(rest) => rest.to_owned(),
        None => p,
    }
}

impl<'m> Fn<'_, 'm> {
    /// `let n: View[T] = P()` of a `lazy` item `P`: binds `n` to the forced value's words, and
    /// `let n: View[T] = m` of a name `m` bound so to the same words, a `T` as `m` is, so its
    /// `copy` is a `T` (`yan_check`'s `lazy_view_of`). `false` when `rhs` is neither.
    pub(super) fn lazy_let(&mut self, n: &str, ty: &y::Type, rhs: &'m y::Rhs) -> R<bool> {
        let c = match rhs {
            y::Rhs::Call(c) => c,
            y::Rhs::Atom(y::Atom::Name(m, _)) => return Ok(self.lazy_alias(n, ty, m)),
            _ => return Ok(false),
        };
        if c.path.len() == 1 && self.names.contains_key(&c.path[0]) {
            return Ok(false);
        }
        let Some((index, l, init)) = self.mono.borrow().lazies.get(&c.path) else {
            return Ok(false);
        };
        if !c.args.is_empty() {
            return unsupported(format!(
                "a call of `lazy` item `{}` with arguments",
                l.path.join(".")
            ));
        }
        let e = self.shape(&l.ty)?;
        let words = i128::from(VALUE) + e.width() as i128;
        let index = index as i128;
        let slot = vec![Operand::Int(index), Operand::Int(words)];
        let p = self.rt(RtFn::LazySlot, Ty::Ptr, slot);
        let done = self.state_is(&p, SET);
        let (set_b, rest) = self.branch(done);
        let join = self.block_new();
        self.cur = set_b;
        self.goto(join);
        self.cur = rest;
        let old = self.claim(&p);
        let pending = self.scalar_op(ScalarOp::Eq, I64, vec![old.clone(), Operand::Int(0)]);
        let (go, taken) = self.branch(pending);
        // Set since the first read: the failed claim acquired the value.
        self.cur = taken;
        let now_set = self.scalar_op(ScalarOp::Eq, I64, vec![old, Operand::Int(SET)]);
        let (late, running) = self.branch(now_set);
        self.cur = late;
        self.goto(join);
        // Another thread of a library's host may run it.
        self.cur = running;
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::LazyWait,
            args: vec![Operand::Int(index)],
        });
        let ended = self.state_is(&p, SET);
        let (waited, own) = self.branch(ended);
        self.cur = waited;
        self.goto(join);
        self.cur = own;
        self.finish(Term::Panic("deadlock.lazy_reentry"));
        self.cur = go;
        let init = y::Call {
            path: init,
            span: c.span,
            targs: Vec::new(),
            args: Vec::new(),
        };
        let r = self.var(e.clone());
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::LazyInit,
            args: vec![Operand::Int(index + 1)],
        });
        self.call_host(&init, Some(r.clone()))?;
        let r: Vec<Operand> = r.locals.iter().map(|l| Operand::Local(*l)).collect();
        self.write(&At::Words(p.clone(), VALUE), r);
        self.publish(&p);
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::LazyInit,
            args: vec![Operand::Int(0)],
        });
        self.goto(join);
        self.cur = join;
        let v = self.read(&At::Words(p, VALUE), &e);
        let var = self.var(e);
        self.copy_to(&var.locals.clone(), v);
        self.tys.insert(n.to_owned(), &l.ty);
        self.names.insert(n.to_owned(), var);
        Ok(true)
    }

    /// `let n: View[T] = m` where `m` holds a `lazy` item's value of type `T`, its words read
    /// whole: `n` holds them too, and owns nothing, as `m` does not.
    fn lazy_alias(&mut self, n: &str, ty: &y::Type, m: &str) -> bool {
        let (Some(t), y::Type::Named(v)) = (self.tys.get(m).copied(), ty) else {
            return false;
        };
        if v.path != ["View"] || !matches!(v.args.as_slice(), [y::TArg::Type(e)] if e == t) {
            return false;
        }
        let Some(held) = self.names.get(m).cloned() else {
            return false;
        };
        let var = self.var(held.shape.clone());
        self.copy_to(&var.locals.clone(), Self::ops(&held));
        self.tys.insert(n.to_owned(), t);
        self.names.insert(n.to_owned(), var);
        true
    }
}
