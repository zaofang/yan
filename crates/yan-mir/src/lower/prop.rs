//! `assume`, `note`, `target`, `snap` and `snap_text` of std.test (R301, R302) in native code,
//! and the choice primitive of the derived generators, `prop_choice` (#4092).
//! Property and snapshot tests run under `yan test` on the interpreter, so here `note` and
//! `target` do nothing, `assume(False)` panics `assert` with the interpreter's text
//! (`yan_rt::panic_text::ASSUME_OUTSIDE`), and `snap` and `snap_text` panic as they do on the
//! interpreter outside a test, with kind `contract`. A property test case lowered for the
//! checked machine ([`super::refusal::lower_property_case`]) binds `target` and `assume` to the
//! case instead, through runtime calls the machine gives the case's host.

use std::cell::Cell;

use super::*;

thread_local! {
    /// Set while a property test case is being lowered for the checked machine.
    static CASE: Cell<bool> = const { Cell::new(false) };
}

/// Runs `f` with `target` and `assume` bound to a property test case.
pub(super) fn in_case<T>(f: impl FnOnce() -> T) -> T {
    let was = CASE.replace(true);
    let r = f();
    CASE.set(was);
    r
}

impl<'a, 'm> Fn<'a, 'm> {
    /// Lowers `assume`, `note`, `target`, `snap`, `snap_text` and `prop_choice`; false for any
    /// other call.
    pub(super) fn prop_call(&mut self, id: registry::Id, c: &y::Call, dst: Option<Var>) -> R<bool> {
        let args = Self::value_args(c)?;
        let case = CASE.get();
        match (id, args.as_slice()) {
            (id::PROP_CHOICE, [(_, kind), (_, bound)]) => {
                let args = vec![self.scalar1(kind)?, self.scalar1(bound)?];
                let r = self.rt(
                    RtFn::PropChoice,
                    Ty::Int(IntTy {
                        bits: 64,
                        signed: false,
                    }),
                    args,
                );
                if let Some(d) = &dst {
                    self.copy_to(&d.locals.clone(), vec![r]);
                }
            }
            (id::STD_TEST_ASSUME, [(_, cond)]) if case => {
                let cond = self.scalar1(cond)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::PropAssume,
                    args: vec![cond],
                });
            }
            (id::STD_TEST_TARGET, [(_, score)]) if case => {
                let score = self.scalar1(score)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::PropTarget,
                    args: vec![score],
                });
            }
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
