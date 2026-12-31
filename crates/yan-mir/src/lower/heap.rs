//! `with alloc = h` (5.5, 7.3, RFC 0249): the handler is a function value that answers a request for
//! memory, `(op, block, size, align, new_size)`. The runtime asks it for each block of a value until
//! the extent ends, and each block that is left keeps it, so it is handed over as a callback that C
//! owns (`callback.rs`). A call that is no operation on a value runs on the process's heap.

use super::*;
use crate::ffi::{Callback, Scalar};
use crate::{IntTy, Program, RtFn};

impl<'m> Fn<'_, 'm> {
    pub(super) fn with_alloc(&mut self, handler: &y::Atom, body: &'m y::Block) -> R<()> {
        let int = Scalar::Int(IntTy {
            bits: 64,
            signed: true,
        });
        let sig = Callback {
            params: vec![int, Scalar::Ptr, int, int, int],
            ret: Some(Scalar::Ptr),
        };
        let args = self.callback_arg(handler, &sig, true)?;
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::HeapBind,
            args,
        });
        self.scopes.push(Scope::Heap);
        self.block(body)?;
        self.scopes.pop();
        self.unbind_heap();
        Ok(())
    }

    pub(super) fn unbind_heap(&mut self) {
        self.push(Inst::Rt {
            dst: None,
            f: RtFn::HeapUnbind,
            args: Vec::new(),
        });
    }
}

/// In a program that binds a handler, each call that is no operation on a value is between two
/// [`RtFn::HeapHost`] calls.
pub(super) fn host_calls(p: &mut Program) {
    let binds = |i: &Inst| {
        matches!(
            i,
            Inst::Rt {
                f: RtFn::HeapBind,
                ..
            }
        )
    };
    let insts = |f: &crate::Func| f.blocks.iter().any(|b| b.insts.iter().any(binds));
    if !p.funcs.iter().any(insts) {
        return;
    }
    let host = |on: i128| Inst::Rt {
        dst: None,
        f: RtFn::HeapHost,
        args: vec![Operand::Int(on)],
    };
    for b in p.funcs.iter_mut().flat_map(|f| &mut f.blocks) {
        let old: Vec<_> = std::mem::take(&mut b.insts)
            .into_iter()
            .zip(std::mem::take(&mut b.lines))
            .collect();
        let hosted = |i: &Inst| matches!(i, Inst::Rt { f, .. } if !f.serves());
        // Calls in a row share one pair.
        for run in old.chunk_by(|a, b| hosted(&a.0) == hosted(&b.0)) {
            let ends = hosted(&run[0].0).then_some([(host(1), run[0].1), (host(0), run[0].1)]);
            let [open, close] = ends.map_or([None, None], |e| e.map(Some));
            for (i, line) in open.into_iter().chain(run.iter().cloned()).chain(close) {
                b.insts.push(i);
                b.lines.push(line);
            }
        }
    }
}
