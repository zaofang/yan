//! `std.crypto_rand` in native code (7.1): the OS generator, with no handler state.

use super::*;

pub(super) const CRYPTO_RAND_IDS: &[registry::Id] = &[
    id::STD_CRYPTO_RAND_FILL_BYTES,
    id::STD_CRYPTO_RAND_RANDOM_BYTES,
];

impl Fn<'_, '_> {
    pub(super) fn crypto_rand_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<Var>,
    ) -> R<()> {
        let args = Self::value_args(c)?;
        match (id, args.as_slice()) {
            (id::STD_CRYPTO_RAND_FILL_BYTES, [(_, buf)]) => {
                let (b, _) = self.atom_any(buf)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::CryptoFill,
                    args: vec![b[0].clone()],
                });
            }
            (id::STD_CRYPTO_RAND_RANDOM_BYTES, [(_, n)]) => {
                let n = self.scalar1(n)?;
                let b = self.rt(RtFn::CryptoBytes, Ty::Ptr, vec![n]);
                if let Some(d) = &dst {
                    self.copy_to(&d.locals.clone(), vec![b]);
                }
            }
            _ => return unsupported(format!("call of `{}`", c.path.join("."))),
        }
        Ok(())
    }

    /// The panic of `random_bytes(n)` for a negative `n`. It comes before the hook, as a trace
    /// holds no entry of an operation that panicked.
    pub(super) fn random_bytes_length(&mut self, n: &y::Atom) -> R<()> {
        let n = self.scalar1(n)?;
        let ok = self.scalar_op(ScalarOp::Ge, I64, vec![n, Operand::Int(0)]);
        let (go, bad) = self.branch(ok);
        self.cur = bad;
        self.finish(Term::Panic("value"));
        self.cur = go;
        Ok(())
    }
}
