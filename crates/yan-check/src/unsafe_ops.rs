//! An unsafe operation is legal only inside an `unsafe` block (E903, 3, 12.1, #4584): a call of
//! an extern item marked `unsafe` (12.1), of an `unsafe fn` (R1012) or of an unsafe method
//! (R1289), a dereference of a `Ptr` (`std.ptr.read`, `take` and `write`, 3) and `asm` (12.9).
//! The body of an `unsafe fn` is not an `unsafe` block (R1013), so each unsafe operation in it
//! needs its own; a closure's body is in the block it is written in, as the surfaces lower it.
//! Whether an operation is unsafe is read where it is recorded once: the item's or the
//! signature's own `unsafe` (`XItem::Fn`, `FnDef::is_unsafe`) and the std registry
//! (`yan_std::registry::dereferences_ptr`); the surfaces report the same rule with the same
//! messages at the call.

use yan_diag::Span;

use crate::Cx;

/// An unsafe operation, by what it names in its diagnostic.
pub(crate) enum Op<'a> {
    /// A call of the extern item of this name.
    Extern(&'a str),
    /// A call of the module's `unsafe fn` of this path.
    Fn(&'a str),
    /// A call of the unsafe method of this name.
    Method(&'a str),
    /// A call of the std function of this path that dereferences a `Ptr`.
    Deref(&'a str),
    Asm,
}

impl Cx<'_, '_> {
    /// E903 at `at` where the operation `op` is outside every `unsafe` block.
    pub(crate) fn unsafe_op(&mut self, at: Span, op: Op<'_>) {
        if self.unsafe_depth > 0 {
            return;
        }
        let msg = match op {
            Op::Extern(name) => yan_diag::message("E903", &[("name", name)]),
            Op::Fn(path) => yan_diag::message("E903.unsafe_fn_call", &[("path", path)]),
            Op::Method(path) => yan_diag::message("E903.unsafe_method_call", &[("path", path)]),
            Op::Deref(path) => {
                let m = path.rsplit('.').next().unwrap_or(path);
                yan_diag::message("E903.dereferences_ptr_call", &[("m", m)])
            }
            Op::Asm => yan_diag::message("E903.asm", &[]),
        };
        self.err("E903", at, msg);
    }
}
