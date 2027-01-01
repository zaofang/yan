//! Capability handlers written in Yan (7.3, R672, #3686). A handler is one word wherever it goes:
//! a host handler's `yan_rt` index, or, for a Yan handler bound by `with`, the address of a block
//! holding its type's index among the program's trait implementers and then its slots, with
//! [`TAG`] set. A capability operation on a tagged word calls the type's method on the slots
//! in the block, which keeps them; an untagged word takes the std operation, as in the interpreter.
//!
//! Where a handler is bound, its type is known, and a function has an instance for each type of
//! handler it is called with ([`Served`]), so an operation is a direct call there (7.3, #4839).
//! What holds a handler some other way, such as an actor, tests the word.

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
        let (v, s) = match self.fieldless(handler) {
            Some(t) => {
                let s = self.shape(&t)?;
                (self.atom(handler, &s)?, s)
            }
            None => self.atom_any(handler)?,
        };
        let (Shape::Rec(ty, _) | Shape::Sum(ty, _)) = &s else {
            return Ok(false);
        };
        let Some(index) = self.handler_types().iter().position(|t| t == ty) else {
            return unsupported(format!(
                "`with {name}` bound to `{ty}`, which implements no trait"
            ));
        };
        // The block holds the words of the handler, which the body owns and drops (`yan_opt`).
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
        var.served = Served::Yan(index);
        self.copy_to(&var.locals.clone(), vec![Operand::Local(word)]);
        let outer = self.names.insert(name.to_owned(), var);
        self.scopes.push(Scope::Handler(block.clone()));
        let done = self.block(body);
        self.scopes.pop();
        done?;
        match outer {
            Some(v) => self.names.insert(name.to_owned(), v),
            None => self.names.remove(name),
        };
        self.free(RtFn::EnvFree, block);
        Ok(true)
    }

    /// Lowers the capability operation `c` so a Yan handler runs its own method; false
    /// when no type in the program implements the operation, and `c` lowers as before.
    pub(super) fn yan_handler_call(&mut self, c: &y::Call, dst: Option<Var>) -> R<bool> {
        let own = self.user_operation(c);
        let std = || {
            let id = registry::id(&c.path.join("."))?;
            let h = c.args.iter().find_map(|a| match a {
                y::Arg::Cap(n, _) => Some(n),
                y::Arg::Value(..) | y::Arg::Place(..) => None,
            })?;
            Some((vec![registry::entry(id).capability?.to_owned()], h))
        };
        let user = own.is_some();
        let (Some((cap, h)), Some(op)) = (own.or_else(std), c.path.last()) else {
            return Ok(false);
        };
        let types = self.handler_types();
        let impls = self.implementers(&types, &cap, op);
        if impls.is_empty() {
            return Ok(false);
        }
        let served = self.served(h);
        if served == Served::Host {
            return Ok(false);
        }
        let word = Self::ops(self.name(h)?)[0].clone();
        if let Some(&(_, def)) = impls.iter().find(|(i, _)| served == Served::Yan(*i)) {
            let addr = self.untagged(word);
            let args = Self::value_args(c)?.split_off(usize::from(user));
            self.yan_method_call(def, Operand::Local(addr), (c, args), dst)?;
            return Ok(true);
        }
        let join = self.block_new();
        // No host has a handler of a user capability.
        if !user {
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
            let (yan, host) = (self.block_new(), self.block_new());
            self.finish(Term::Branch {
                cond: tagged,
                then: yan,
                els: host,
            });

            self.cur = host;
            self.call_host(c, dst.clone())?;
            self.finish(Term::Jump(join));

            self.cur = yan;
        }
        let addr = self.untagged(word);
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
            // Yan Core passes a user capability's handler as the first value (7.1).
            let args = Self::value_args(c)?.split_off(usize::from(user));
            self.yan_method_call(def, Operand::Local(addr), (c, args), dst.clone())?;
            self.finish(Term::Jump(join));
        }
        self.cur = join;
        Ok(true)
    }

    /// The address in the word of a Yan handler.
    fn untagged(&mut self, word: Operand) -> Local {
        let addr = self.local(I64);
        self.emit(Inst::Scalar {
            dst: Some(addr),
            op: ScalarOp::Xor,
            ty: I64,
            args: vec![word, Operand::Int(TAG)],
        });
        addr
    }

    /// Who serves the handler in scope `h`.
    pub(super) fn served(&self, h: &str) -> Served {
        self.names.get(h).map_or(Served::Any, |v| v.served)
    }

    /// Who serves each handler that the call `c` of `def` passes, in the order of its parameters.
    pub(super) fn served_args(&self, def: usize, c: &y::Call) -> Vec<Served> {
        let def = self.mono.borrow().defs[def];
        let mut given = c.args.iter().filter_map(|a| match a {
            y::Arg::Cap(n, _) => Some(n),
            y::Arg::Value(..) | y::Arg::Place(..) => None,
        });
        let caps = (def.params.iter()).filter(|p| matches!(p, y::Param::Cap { .. }));
        let caps = caps.map(|p| (handler_cap(self.types, p).is_some(), given.next()));
        caps.filter(|(handler, _)| *handler)
            .map(|(_, n)| n.map_or(Served::Any, |n| self.served(n)))
            .collect()
    }

    /// The methods that run the operation `op` of the trait `tr`, each with its type's position in
    /// `types`.
    fn implementers(&self, types: &[String], tr: &[String], op: &str) -> Vec<(usize, usize)> {
        let suffix = yan_core::trait_call::method_suffix(Some(tr), op);
        let mono = self.mono.borrow();
        (types.iter().enumerate())
            .filter_map(|(i, t)| mono.by_name.get(&format!("{t}{suffix}")).map(|d| (i, *d)))
            .collect()
    }

    /// What `c` returns, if it is an operation of a capability whose trait the module declares:
    /// every handler's method returns what the trait says.
    pub(super) fn user_result(&self, c: &y::Call) -> R<Option<Shape>> {
        let (Some((tr, _)), Some(op)) = (self.user_operation(c), c.path.last()) else {
            return Ok(None);
        };
        let Some(&(_, def)) = self.implementers(&self.handler_types(), &tr, op).first() else {
            return Ok(None);
        };
        let func = self.mono.borrow_mut().instance(self.types, def)?;
        Ok(Some(self.sig(func).ret.clone()))
    }

    /// The type of `handler` where it is a variant without fields, written by its name:
    /// `with metrics = Quiet()`.
    fn fieldless(&self, handler: &y::Atom) -> Option<y::Type> {
        let y::Atom::Name(n, _) = handler else {
            return None;
        };
        if self.names.contains_key(n) {
            return None;
        }
        let of = (self.types.sums.values())
            .find(|s| s.tparams.is_empty() && s.variants.iter().any(|v| v.name == *n))?;
        Some(y::Type::Named(y::Named {
            path: of.path.clone(),
            args: Vec::new(),
        }))
    }

    /// The trait and the handler of `c`, if it is an operation of a capability whose trait the module
    /// declares: a call of one of the trait's functions on the capability.
    fn user_operation<'c>(&self, c: &'c y::Call) -> Option<(Vec<String>, &'c String)> {
        let Some(y::Arg::Value(_, y::Atom::Name(h, _), _)) = c.args.first() else {
            return None;
        };
        Some((vec![self.user_trait(h)?.clone()], h))
    }

    /// Whether `name` is a capability in scope whose trait the module declares.
    pub(super) fn user_cap(&self, name: &str) -> bool {
        self.user_trait(name).is_some()
    }

    /// The trait of the capability in scope `name`, where the module holds it.
    fn user_trait(&self, name: &str) -> Option<&String> {
        yan_core::sharing::declared_by(&self.caps.get(name)?.path, &self.types.traits)
    }

    /// Calls the method `def` on the handler in the block at `addr`, as any call passes a value
    /// its caller keeps, with the value arguments of `c`.
    fn yan_method_call(
        &mut self,
        def: usize,
        addr: Operand,
        (c, args): (&y::Call, Vec<(y::Conv, &y::Atom)>),
        dst: Option<Var>,
    ) -> R<()> {
        let func = self.mono.borrow_mut().instance(self.types, def)?;
        let sig = self.sig(func);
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
