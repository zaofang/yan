//! `std.rand` in native code (RFC 0019): a `Rand` handler is its index in `yan_rt::rand`, and a
//! `Rand` capability parameter is a real parameter that carries it. Other capabilities are
//! ambient.

use super::*;

pub(super) const RAND_IDS: &[registry::Id] = &[
    id::STD_TEST_SEEDED,
    id::STD_TEST_SEEDED_STATE,
    id::STD_RAND_SPLIT,
    id::STD_RAND_STATE,
    id::STD_RAND_NEXT_U64,
    id::STD_RAND_NEXT_F64,
    id::STD_RAND_BOOL,
    id::STD_RAND_BELOW,
    id::STD_RAND_RANGE,
    id::STD_RAND_CHOICE,
    id::STD_RAND_SHUFFLE,
];

impl<'m> Fn<'_, 'm> {
    /// The handler a `std.rand` call draws from: its first capability argument.
    fn rand_handler(&mut self, c: &y::Call) -> R<Operand> {
        let Some(y::Arg::Cap(n, _)) = c.args.iter().find(|a| matches!(a, y::Arg::Cap(..))) else {
            return unsupported("a `std.rand` call without its handler");
        };
        Ok(Self::ops(self.name(n)?)[0].clone())
    }

    /// `n > 0`, else the `value` panic.
    fn positive(&mut self, n: &Operand) {
        let ok = self.scalar_op(ScalarOp::Ge, I64, vec![n.clone(), Operand::Int(1)]);
        let (go, bad) = self.branch(ok);
        self.cur = bad;
        self.finish(Term::Panic("value"));
        self.cur = go;
    }

    fn below(&mut self, h: &Operand, n: Operand) -> Operand {
        self.rt(RtFn::RandBelow, I64, vec![h.clone(), n])
    }

    pub(super) fn rand_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<()> {
        let args = Self::value_args(c)?;
        let name = c.path.join(".");
        let set = |me: &mut Self, v: Vec<Operand>| {
            if let Some(d) = &dst {
                me.copy_to(&d.locals.clone(), v);
            }
        };
        match (id, args.as_slice()) {
            (id::STD_TEST_SEEDED, [(_, seed), (_, alg), (_, at)]) => {
                let seed = self.scalar1(seed)?;
                let tag = match alg {
                    y::Atom::Name(n, _) if n == "ChaCha8" => Operand::Int(0),
                    y::Atom::Name(n, _) if n == "Pcg64Dxsm" => Operand::Int(1),
                    a => self.atom_any(a)?.0[0].clone(),
                };
                // The start of the stream keeps the call the handler always had.
                let h = match self.scalar1(at)? {
                    Operand::Int(0) => self.rt(RtFn::RandSeeded, I64, vec![seed, tag]),
                    at => self.rt(RtFn::RandSeededAt, I64, vec![seed, tag, at]),
                };
                set(self, vec![h]);
            }
            (id::STD_TEST_SEEDED_STATE, [(_, state)]) => {
                // A `RandState` is its one `bytes` field (R823).
                let b = self.atom_any(state)?.0[0].clone();
                let h = self.rt(RtFn::RandRestore, I64, vec![b]);
                set(self, vec![h]);
            }
            (id::STD_RAND_STATE, []) => {
                let Some(dst) = dst else {
                    return Ok(());
                };
                let h = self.rand_handler(c)?;
                let p = self.rt(RtFn::RandState, Ty::Ptr, vec![h]);
                let none = self.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
                let (n, s) = self.branch(none);
                let join = self.block_new();
                self.cur = n;
                let v = Self::variant_value(&dst.shape, "None", Vec::new());
                self.copy_to(&dst.locals, v);
                self.goto(join);
                self.cur = s;
                let v = Self::variant_value(&dst.shape, "Some", vec![p]);
                self.copy_to(&dst.locals, v);
                self.goto(join);
                self.cur = join;
            }
            (id::STD_RAND_SPLIT, [(_, k)]) => {
                let h = self.rand_handler(c)?;
                let k = self.scalar1(k)?;
                let b = self.rt(RtFn::RandSplit, I64, vec![h, k]);
                set(self, vec![b]);
            }
            (id::STD_RAND_NEXT_U64, []) => {
                let h = self.rand_handler(c)?;
                let x = self.rt(RtFn::RandNextOp, I64, vec![h]);
                let status = self.rt(RtFn::ReplayDiv, I64, vec![Operand::Int(4)]);
                self.replay_check(status)?;
                set(self, vec![x]);
            }
            (id::STD_RAND_NEXT_F64, []) => {
                let h = self.rand_handler(c)?;
                let x = self.rt(RtFn::RandF64, Ty::F64, vec![h]);
                set(self, vec![x]);
            }
            (id::STD_RAND_BOOL, []) => {
                let h = self.rand_handler(c)?;
                let x = self.rt(RtFn::RandNext, I64, vec![h]);
                // The top bit: negative as a signed word.
                let pos = self.scalar_op(ScalarOp::Ge, I64, vec![x, Operand::Int(0)]);
                let b = self.scalar_op(ScalarOp::Not, Ty::Bool, vec![pos]);
                set(self, vec![b]);
            }
            (id::STD_RAND_BELOW, [(_, n)]) => {
                let h = self.rand_handler(c)?;
                let n = self.scalar1(n)?;
                self.positive(&n);
                let x = self.below(&h, n);
                set(self, vec![x]);
            }
            (id::STD_RAND_RANGE, [(_, lo), (_, hi)]) => {
                let h = self.rand_handler(c)?;
                let (lo, hi) = (self.scalar1(lo)?, self.scalar1(hi)?);
                let n = self.scalar_op(ScalarOp::SubChecked, I64, vec![hi, lo.clone()]);
                self.positive(&n);
                let x = self.below(&h, n);
                let x = self.scalar_op(ScalarOp::AddChecked, I64, vec![lo, x]);
                set(self, vec![x]);
            }
            (id::STD_RAND_CHOICE, [(_, xs)]) => {
                let h = self.rand_handler(c)?;
                let (l, s) = self.atom_any(xs)?;
                let Shape::List(e) = &s else {
                    return unsupported(format!("call of `{name}` on a non-list"));
                };
                let n = self.rt(RtFn::ListLen, I64, vec![l[0].clone()]);
                let empty = self.scalar_op(ScalarOp::Eq, I64, vec![n.clone(), Operand::Int(0)]);
                let (bad, go) = self.branch(empty);
                self.cur = bad;
                self.finish(Term::Panic("bounds"));
                self.cur = go;
                let i = self.below(&h, n);
                let v = self.element(&l[0], i, e)?;
                set(self, v);
            }
            (id::STD_RAND_SHUFFLE, [(_, xs)]) => {
                let h = self.rand_handler(c)?;
                let (l, s) = self.atom_any(xs)?;
                let Shape::List(e) = &s else {
                    return unsupported(format!("call of `{name}` on a non-list"));
                };
                let list = l[0].clone();
                let n = self.rt(RtFn::ListLen, I64, vec![list.clone()]);
                let steps =
                    self.scalar_op(ScalarOp::SubChecked, I64, vec![n.clone(), Operand::Int(1)]);
                self.each(steps, |me, t| {
                    // `i` runs from the last index down to 1.
                    let last =
                        me.scalar_op(ScalarOp::SubChecked, I64, vec![n.clone(), Operand::Int(1)]);
                    let i = me.scalar_op(ScalarOp::SubChecked, I64, vec![last, t]);
                    let bound =
                        me.scalar_op(ScalarOp::AddChecked, I64, vec![i.clone(), Operand::Int(1)]);
                    let j = me.below(&h, bound);
                    // Under a hook the swap index is staged, so the recorder logs the
                    // permutation (`yan_rt::rand::permutation`, R305).
                    if me.hooking {
                        me.hook_stage(30, j.clone());
                    }
                    let at = |me: &mut Self, k: Operand| me.elem_at(list.clone(), k, e);
                    let (ai, aj) = (at(me, i), at(me, j));
                    let (vi, vj) = (me.read(&ai, e), me.read(&aj, e));
                    me.write(&ai, vj);
                    me.write(&aj, vi);
                    Ok(())
                })?;
            }
            _ => return unsupported(format!("call of `{name}` with these arguments")),
        }
        Ok(())
    }

    /// `with rand = handler: body`: `name` is the handler in `body`.
    pub(super) fn with_rand(&mut self, name: &str, handler: &y::Atom, body: &'m y::Block) -> R<()> {
        if self.with_yan_handler(name, handler, body)? {
            return Ok(());
        }
        let h = self.scalar1(handler)?;
        // The `Proc` handler is the dict of fake outputs.
        let ty = if name == "proc" { Ty::Ptr } else { I64 };
        let mut var = self.var(Shape::Scalar(ty));
        var.handler = self.names.get(name).and_then(|v| v.handler).or_else(|| {
            // Only these handler identities can reach this shared lowering.
            (name == "fs").then_some("Fs")
        });
        // A handler written in Yan is bound above, and only a capability in scope holds one.
        var.served = match handler {
            y::Atom::Name(n, _) if self.caps.contains_key(n) => self.served(n),
            _ => Served::Host,
        };
        self.copy_to(&var.locals.clone(), vec![h]);
        let outer = self.names.insert(name.to_owned(), var);
        if name == "rand" && !self.rands.iter().any(|n| n == name) {
            self.rands.push(name.to_owned());
        }
        self.block(body)?;
        match outer {
            Some(v) => self.names.insert(name.to_owned(), v),
            None => self.names.remove(name),
        };
        Ok(())
    }

    /// The split counter each `Rand` handler in scope takes for a `par`, before its branches
    /// start (R685, R824), so a branch's handler does not depend on the order its arm runs in.
    pub(super) fn take_rands(&mut self) -> Vec<(String, Operand)> {
        let mut taken = Vec::new();
        for n in self.rands.clone() {
            let Some(h) = self.names.get(&n).map(|v| Self::ops(v)[0].clone()) else {
                continue;
            };
            let c = self.rt(RtFn::RandTake, I64, vec![h]);
            taken.push((n, c));
        }
        taken
    }

    /// Bind each `Rand` handler in scope to the handler of branch `k` of the `par` that took the
    /// counters `taken` (`take_rands`); the result restores them.
    pub(super) fn split_rands(
        &mut self,
        taken: &[(String, Operand)],
        k: usize,
    ) -> Vec<(String, Var)> {
        let mut saved = Vec::new();
        for (n, c) in taken {
            let Some(old) = self.names.get(n).cloned() else {
                continue;
            };
            let b = self.rt(
                RtFn::RandBranch,
                I64,
                vec![
                    Self::ops(&old)[0].clone(),
                    c.clone(),
                    Operand::Int(k as i128),
                ],
            );
            let mut var = self.var(Shape::Scalar(I64));
            var.served = old.served;
            self.copy_to(&var.locals.clone(), vec![b]);
            self.names.insert(n.clone(), var);
            saved.push((n.clone(), old));
        }
        saved
    }

    pub(super) fn restore_rands(&mut self, saved: Vec<(String, Var)>) {
        for (n, v) in saved {
            self.names.insert(n, v);
        }
    }
}
