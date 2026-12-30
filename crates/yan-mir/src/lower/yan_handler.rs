//! Capability handlers written in Yan (7.3, R672, #3686). A handler is one word wherever it goes:
//! a host handler's `yan_rt` index, or, for a Yan handler bound by `with`, the address of a block
//! holding its type's index among the program's trait implementers and then its slots, with
//! [`TAG`] set. A capability operation on a tagged word calls the type's method on the slots
//! in the block, which keeps them; an untagged word takes the std operation, as in the interpreter.

use super::*;

/// Set in the word of a Yan handler. No host handler index, replay id (`REPLAY_BASE` plus a
/// table index, bit 62) or heap address has it.
const TAG: i128 = 1 << 61;

impl<'a, 'm> Fn<'a, 'm> {
    /// The types with a trait method, sorted: a Yan handler's block holds its type's position.
    fn handler_types(&self) -> Vec<String> {
        let mono = self.mono.borrow();
        let mut tys: Vec<String> = mono
            .by_name
            .keys()
            .filter_map(|k| k.split_once(".@").map(|(t, _)| t.to_owned()))
            .collect();
        tys.sort();
        tys.dedup();
        tys
    }

    /// `with name = handler: body` for a handler of a record or sum type; false for any other.
    pub(super) fn with_yan_handler(
        &mut self,
        name: &str,
        handler: &y::Atom,
        body: &'m y::Block,
    ) -> R<bool> {
        let (v, s) = self.atom_any(handler)?;
        let (Shape::Rec(ty, _) | Shape::Sum(ty, _)) = &s else {
            return Ok(false);
        };
        let Some(index) = self.handler_types().iter().position(|t| t == ty) else {
            return unsupported(format!(
                "`with {name}` bound to `{ty}`, which implements no trait"
            ));
        };
        // `with` moves the handler into the block (E401 on a later use).
        let block = self.boxed(
            std::iter::once(Operand::Int(index as i128))
                .chain(v)
                .collect(),
        );
        let addr = self.local(I64);
        self.copy_to(&[addr], vec![block.clone()]);
        let word = self.local(I64);
        self.emit(Inst::Scalar {
            dst: Some(word),
            op: ScalarOp::Or,
            ty: I64,
            args: vec![Operand::Local(addr), Operand::Int(TAG)],
        });
        let mut var = self.var(Shape::Scalar(I64));
        var.handler = self
            .names
            .get(name)
            .and_then(|v| v.handler)
            .or_else(|| (name == "fs").then_some("Fs"));
        self.copy_to(&var.locals.clone(), vec![Operand::Local(word)]);
        let outer = self.names.insert(name.to_owned(), var);
        self.block(body)?;
        match outer {
            Some(v) => self.names.insert(name.to_owned(), v),
            None => self.names.remove(name),
        };
        // A body that returns early leaks the block, as `with proc` leaks its dict.
        let slots = self.read(&At::Words(block.clone(), 1), &s);
        self.glue(&s, &slots);
        self.free(RtFn::EnvFree, block);
        Ok(true)
    }

    /// Lowers the capability operation `c` so a Yan handler runs its own method; false
    /// when no type in the program implements the operation, and `c` lowers as before.
    pub(super) fn yan_handler_call(&mut self, c: &y::Call, dst: Option<Var>) -> R<bool> {
        let cap = match registry::id(&c.path.join(".")) {
            Some(id) => registry::entry(id).capability,
            None => None,
        };
        let (Some(cap), Some(op), Some(h)) = (
            cap,
            c.path.last(),
            c.args.iter().find_map(|a| match a {
                y::Arg::Cap(n, _) => Some(n),
                y::Arg::Value(..) | y::Arg::Place(..) => None,
            }),
        ) else {
            return Ok(false);
        };
        let suffix = yan_core::trait_call::method_suffix(Some(&[cap.into()]), op);
        let types = self.handler_types();
        let impls: Vec<(usize, usize)> = {
            let mono = self.mono.borrow();
            types
                .iter()
                .enumerate()
                .filter_map(|(i, t)| mono.by_name.get(&format!("{t}{suffix}")).map(|d| (i, *d)))
                .collect()
        };
        if impls.is_empty() {
            return Ok(false);
        }
        let word = Self::ops(self.name(h)?)[0].clone();
        let tag = self.local(I64);
        self.emit(Inst::Scalar {
            dst: Some(tag),
            op: ScalarOp::And,
            ty: I64,
            args: vec![word.clone(), Operand::Int(TAG)],
        });
        let tagged = self.scalar_op(
            ScalarOp::Ne,
            I64,
            vec![Operand::Local(tag), Operand::Int(0)],
        );
        let (yan, host, join) = (self.block_new(), self.block_new(), self.block_new());
        self.finish(Term::Branch {
            cond: tagged,
            then: yan,
            els: host,
        });

        self.cur = host;
        self.call_host(c, dst.clone())?;
        self.finish(Term::Jump(join));

        self.cur = yan;
        let addr = self.local(I64);
        self.emit(Inst::Scalar {
            dst: Some(addr),
            op: ScalarOp::Xor,
            ty: I64,
            args: vec![word, Operand::Int(TAG)],
        });
        let index = self.local(I64);
        self.emit(Inst::Load {
            dst: index,
            ptr: Operand::Local(addr),
            at: Cell::word(0),
        });
        // A type without this operation cannot be bound to the capability: a panic block.
        let otherwise = self.block_new();
        let mut targets = vec![otherwise; types.len()];
        let arms: Vec<BlockId> = impls.iter().map(|_| self.block_new()).collect();
        for (&(i, _), &b) in impls.iter().zip(&arms) {
            targets[i] = b;
        }
        self.finish(Term::Switch {
            on: index,
            targets,
            otherwise,
        });
        for (&(_, def), &b) in impls.iter().zip(&arms) {
            self.cur = b;
            self.yan_method_call(def, Operand::Local(addr), c, dst.clone())?;
            self.finish(Term::Jump(join));
        }
        self.cur = join;
        Ok(true)
    }

    /// Calls the method `def` on the handler in the block at `addr`, as any call passes a value
    /// its caller keeps, with the value arguments of `c`.
    fn yan_method_call(
        &mut self,
        def: usize,
        addr: Operand,
        c: &y::Call,
        dst: Option<Var>,
    ) -> R<()> {
        let func = self.mono.borrow_mut().instance(self.types, def)?;
        let sig = self.sig(func);
        let args = Self::value_args(c)?;
        let Some(((_, me), rest)) = sig.params.split_first() else {
            return unsupported("a capability handler method without `self`");
        };
        if rest.len() != args.len() {
            return unsupported(format!(
                "call of `{}` with these arguments",
                c.path.join(".")
            ));
        }
        let mut ops = self.read(&At::Words(addr, 1), me);
        for ((_, a), (_, shape)) in args.into_iter().zip(rest) {
            ops.extend(self.atom(a, shape)?);
        }
        let d = match dst {
            Some(v) => v.locals,
            None => self.var(sig.ret.clone()).locals,
        };
        self.emit(Inst::Call {
            dst: d,
            func,
            args: ops,
        });
        Ok(())
    }
}
