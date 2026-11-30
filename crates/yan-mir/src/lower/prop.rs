//! `assume`, `note` and `target` of std.test (R301) in native code. Property tests run only
//! under `yan test`, on the interpreter, so here `note` and `target` do nothing and
//! `assume(False)` panics.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Lowers `assume`, `note` and `target`; false for any other call.
    pub(super) fn prop_call(&mut self, id: registry::Id, c: &y::Call) -> R<bool> {
        let args = Self::value_args(c)?;
        match (id, args.as_slice()) {
            (id::STD_TEST_ASSUME, [(_, cond)]) => {
                let cond = self.scalar1(cond)?;
                self.check_fields(cond, "assert", Vec::new());
            }
            (id::STD_TEST_NOTE | id::STD_TEST_TARGET, [(_, v)]) => {
                self.atom_any(v)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
}
