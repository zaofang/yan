//! `assume`, `note`, `target`, `snap` and `snap_text` of std.test (R301, R302) in native code.
//! Property and snapshot tests run only under `yan test`, on the interpreter, so here `note` and
//! `target` do nothing, `assume(False)` panics `assert` with the interpreter's text
//! (`yan_rt::panic_text::ASSUME_OUTSIDE`), and `snap` and `snap_text` panic as they do on the
//! interpreter outside a test, with kind `contract`.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Lowers `assume`, `note`, `target`, `snap` and `snap_text`; false for any other call.
    pub(super) fn prop_call(&mut self, id: registry::Id, c: &y::Call) -> R<bool> {
        let args = Self::value_args(c)?;
        match (id, args.as_slice()) {
            (id::STD_TEST_ASSUME, [(_, cond)]) => {
                let cond = self.scalar1(cond)?;
                let msg = self.lit(yan_rt::panic_text::ASSUME_OUTSIDE);
                self.check_text(cond, "assert", Vec::new(), Some(msg));
            }
            (id::STD_TEST_NOTE | id::STD_TEST_TARGET, [(_, v)]) => {
                self.atom_any(v)?;
            }
            (id::STD_TEST_SNAP | id::STD_TEST_SNAP_TEXT, [(_, v)]) => {
                self.atom_any(v)?;
                self.end(Term::PanicFields {
                    kind: "contract",
                    fields: Vec::new(),
                    msg: None,
                });
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
}
