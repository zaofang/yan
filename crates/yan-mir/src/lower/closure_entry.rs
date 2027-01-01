//! The entry of a closure body (4.6). Its first parameter is the environment block, from which it
//! reads its captures into locals. A plain literal's body only reads them (E327, R816), and the
//! environment's drop thunk frees them with the block. The call of a `once` literal takes the
//! environment by `sink` (R815): its body owns its captures from entry, as drop elaboration
//! assumes (`yan_check::own::entry_captures`), so it takes them out of the block (`env_take`),
//! after which freeing the block frees only the block. A `once` closure never called keeps its
//! captures in the block, and its drop frees them (R1419, R770, #4354).

use super::*;

/// What a closure body reads from its environment block, and whether it takes it.
#[derive(Default)]
pub(super) struct Env {
    caps: Vec<Capture>,
    takes: bool,
}

impl<'m> Fn<'_, 'm> {
    pub(super) fn closure(
        mut self,
        c: &'m y::Closure,
        caps: Vec<Capture>,
        tys: Tys<'m>,
        grants: authority::Bindings,
    ) -> R<Func> {
        self.caps = grants;
        self.tys = tys;
        self.tys.extend(value_tys(&c.params));
        let mut names = vec![""];
        for p in &c.params {
            let y::Param::Value { name, .. } = p else {
                return unsupported("a closure with a capability parameter");
            };
            names.push(name);
        }
        let entry = match yan_check::own::entry_captures(c, &self.types.captures) {
            Ok(entry) => entry,
            Err(n) => {
                return unsupported(format!(
                    "a `once` closure capturing `{n}`, whose type is not known"
                ));
            }
        };
        self.flags = yan_check::closure_drop_flags(&self.types.ctors, c, &entry);
        // The environment owns every value capture, so it has drop and copy thunks exactly when
        // one of them is on the heap (`make_closure`); only then is there anything to take.
        let held: Vec<Shape> = (caps.iter().take(c.captures.len()))
            .map(|c| c.shape.clone())
            .collect();
        let takes = c.once && self.has_heap(&Shape::Tuple(held));
        let env = Env { caps, takes };
        self.body("closure", &names, &c.params, &[], &c.body, env)
    }

    /// Read the captures of `env` from the block `block` into locals, then take them out of it
    /// for a `once` body.
    pub(super) fn bind_captures(&mut self, block: Operand, env: Env) {
        let mut word = 0;
        for c in env.caps {
            let mut var = self.var(c.shape.clone());
            var.handler = c.handler;
            var.served = c.served;
            let mut at = At::Words(block.clone(), word);
            word += if c.by_ref { 1 } else { var.locals.len() as u32 };
            let cell = c.by_ref.then(|| self.read(&at, &Shape::Scalar(Ty::Ptr)));
            if let Some(cell) = &cell {
                at = At::Words(cell[0].clone(), 0);
            }
            let v = self.read(&at, &c.shape);
            self.copy_to(&var.locals.clone(), v);
            if let Some([cell]) = cell.as_deref() {
                self.attach(&c.name, &var, cell.clone());
            }
            self.names.insert(c.name, var);
        }
        if env.takes {
            self.emit(Inst::Rt {
                dst: None,
                f: RtFn::EnvTake,
                args: vec![block],
            });
        }
    }
}
