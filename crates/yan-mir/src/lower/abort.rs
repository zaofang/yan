//! The `abort` handler of a program for platform `freestanding` (17.1, RFC 0251): handed to the
//! runtime as a callback that is never freed.

use super::*;
use crate::RtFn;
use crate::ffi::{Callback, Scalar};

impl Fn<'_, '_> {
    pub(super) fn abort_handler(&mut self, c: &y::Call) -> R<()> {
        let [(_, handler)] = Self::value_args(c)?[..] else {
            return unsupported("an `abort` handler that is not one function");
        };
        let sig = Callback {
            params: vec![Scalar::Ptr; 2],
            ret: None,
        };
        let args = self.callback_arg(handler, &sig, false)?;
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::AbortBind,
            args,
        });
        Ok(())
    }
}
