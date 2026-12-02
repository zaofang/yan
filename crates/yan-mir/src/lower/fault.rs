//! `std.fault` in native code (7.1, 7.3): a `Fault` handler is its index in `yan_rt::fault`,
//! and a `Fault` capability parameter is a real parameter that carries it; 0 is the ambient
//! handler, which never fires. Which points fire is `yan_rt::fault::fires`, as on the
//! interpreter, and `fault.maybe` is recorded and replayed like any capability operation (7.6).

use super::*;

pub(super) const FAULT_IDS: &[registry::Id] =
    &[id::STD_TEST_SIM, id::STD_TEST_NEVER, id::STD_FAULT_MAYBE];

impl Fn<'_, '_> {
    pub(super) fn fault_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<()> {
        let args = Self::value_args(c)?;
        let v = match (id, args.as_slice()) {
            (id::STD_TEST_SIM, [(_, seed)]) => {
                let seed = self.scalar1(seed)?;
                self.rt(RtFn::FaultSim, I64, vec![seed])
            }
            (id::STD_TEST_NEVER, []) => self.rt(RtFn::FaultNever, I64, vec![]),
            (id::STD_FAULT_MAYBE, [(_, name)]) => {
                let Some(y::Arg::Cap(n, _)) = c.args.iter().find(|a| matches!(a, y::Arg::Cap(..)))
                else {
                    return unsupported("a `fault.maybe` call without its handler");
                };
                let h = Self::ops(self.name(n)?)[0].clone();
                let name = self.scalar1(name)?;
                self.rt(RtFn::FaultMaybe, Ty::Bool, vec![h, name])
            }
            _ => {
                return unsupported(format!(
                    "call of `{}` with these arguments",
                    c.path.join(".")
                ));
            }
        };
        if let Some(d) = &dst {
            self.copy_to(&d.locals.clone(), vec![v]);
        }
        Ok(())
    }
}
