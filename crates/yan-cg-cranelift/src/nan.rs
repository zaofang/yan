//! Float results with no NaN choice left to the target (11.1, RFC 0170 D1, D2). The four inline
//! operations return the canonical quiet NaN `0x7FF8000000000000`, as `yan_rt::nan` does for the
//! interpreter, the checked machine and every runtime call; `negate` is Cranelift's `fneg`, which
//! changes the sign bit only. Cranelift's own `enable_nan_canonicalization` flag is not used: it
//! costs twice this sequence and does not reach the runtime calls (RFC 0170 D2).
//!
//! The canonicalization waits until a NaN's bits can be seen. A NaN operand of `+`, `-`, `*` or
//! `/` gives a NaN, and a compare reads only whether an operand is a NaN, so a local that only
//! these operations and copies read may hold any NaN: [`deferred`] finds such locals, and every
//! other read of one (a store, a call, a return, `negate`, a conversion) canonicalizes it first.

use cranelift_codegen::ir::condcodes::FloatCC;
use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_frontend::FunctionBuilder;
use yan_mir::{Func, Inst, Operand, ScalarOp, Ty};

/// `v`, or the canonical NaN when `v` is a NaN: an unordered self-compare and a select.
pub(crate) fn canonical(b: &mut FunctionBuilder, v: Value) -> Value {
    let un = b.ins().fcmp(FloatCC::Unordered, v, v);
    let nan = b.ins().f64const(yan_rt::nan::F64);
    b.ins().select(un, nan, v)
}

/// `x op y` on binary64 for `Add`, `Sub`, `Mul` and `Div`, a NaN result canonical.
pub(crate) fn arith(b: &mut FunctionBuilder, op: ScalarOp, x: Value, y: Value) -> Value {
    let v = self::op(b, op, x, y);
    canonical(b, v)
}

/// `x op y` with the target's NaN, for a [`deferred`] local.
pub(crate) fn op(b: &mut FunctionBuilder, op: ScalarOp, x: Value, y: Value) -> Value {
    match op {
        ScalarOp::Add => b.ins().fadd(x, y),
        ScalarOp::Sub => b.ins().fsub(x, y),
        ScalarOp::Mul => b.ins().fmul(x, y),
        ScalarOp::Div => b.ins().fdiv(x, y),
        _ => unreachable!("only the four float operations reach here"),
    }
}

/// An operation that reads its `f64` operands only through whether they are NaNs, so it may
/// read a [`deferred`] local as it is.
pub(crate) fn blind(op: ScalarOp, ty: Ty) -> bool {
    use ScalarOp::*;
    ty == Ty::F64 && matches!(op, Add | Sub | Mul | Div | Eq | Ne | Lt | Le | Gt | Ge)
}

/// The locals that may hold a NaN other than the canonical one, which every read that sees the
/// bits must canonicalize: an `f64` register local each of whose writes is an inline `+ - * /`, a
/// copy of another such local, or a constant that is not a NaN. A local with any other write (a
/// parameter, a call result, a load, `negate`, a NaN constant) may hold a NaN whose bits are
/// meant (`math.from_bits`, `-x`), so it is never deferred; a pinned local lives in memory, where
/// any load could read its bits, so it is never deferred either.
pub(crate) fn deferred(f: &Func) -> Vec<bool> {
    let mut d: Vec<bool> = f.locals.iter().map(|t| *t == Ty::F64).collect();
    for l in f.pinned_locals().chain(0..f.params) {
        d[l as usize] = false;
    }
    loop {
        let mut changed = false;
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            let (dsts, ok): (&[u32], bool) = match i {
                Inst::Scalar {
                    dst: Some(l),
                    op: ScalarOp::Add | ScalarOp::Sub | ScalarOp::Mul | ScalarOp::Div,
                    ty: Ty::F64,
                    ..
                } => (std::slice::from_ref(l), true),
                Inst::Scalar { dst: Some(l), .. } => (std::slice::from_ref(l), false),
                Inst::Copy { dst, src } => (
                    std::slice::from_ref(dst),
                    match src {
                        Operand::Local(s) => d[*s as usize],
                        Operand::F64(x) => !x.is_nan(),
                        _ => false,
                    },
                ),
                Inst::Call { dst, .. } | Inst::CallIndirect { dst, .. } => (dst, false),
                Inst::Rt { dst: Some(l), .. }
                | Inst::Atomic { dst: Some(l), .. }
                | Inst::Load { dst: l, .. }
                | Inst::AddrOf { dst: l, .. }
                | Inst::Ptr { dst: l, .. }
                | Inst::Retag { ptr: l, .. } => (std::slice::from_ref(l), false),
                Inst::Scalar { dst: None, .. }
                | Inst::Rt { dst: None, .. }
                | Inst::Atomic { dst: None, .. }
                | Inst::Store { .. }
                | Inst::Fence { .. }
                | Inst::Arm(_)
                | Inst::Move { .. }
                | Inst::Freeze { .. }
                | Inst::Thaw { .. } => (&[], true),
            };
            for l in dsts {
                if !ok && d[*l as usize] {
                    d[*l as usize] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            return d;
        }
    }
}

#[cfg(test)]
mod tests {
    use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_jit::{JITBuilder, JITModule};
    use cranelift_module::{Linkage, Module, default_libcall_names};
    use yan_mir::ScalarOp;

    type F2 = extern "C" fn(f64, f64) -> f64;

    /// A sum and its copies are deferred, the copy's chain through a later block included; a
    /// parameter, a pinned `f64`, a load's local, a copy of it, and a sum also written by
    /// `negate` (with its copy) are not.
    #[test]
    fn deferred_follows_copies_and_skips_pinned_locals() {
        use yan_mir::{Block, Func, Inst, Operand, Term, Ty};
        let add = |dst, a| Inst::Scalar {
            dst: Some(dst),
            op: ScalarOp::Add,
            ty: Ty::F64,
            args: vec![Operand::Local(a), Operand::F64(1.0)],
        };
        let copy = |dst, src| Inst::Copy {
            dst,
            src: Operand::Local(src),
        };
        let block = |insts: Vec<Inst>, term| Block {
            lines: vec![0; insts.len()],
            insts,
            term,
        };
        let f = Func {
            name: "f".into(),
            unsafe_fn: false,
            allocator: None,
            params: 1,
            inout: Vec::new(),
            ret: vec![Ty::F64],
            locals: vec![Ty::F64; 8],
            pinned: vec![yan_mir::Pin {
                size: 8,
                key: false,
                slots: vec![(4, yan_mir::Cell::word(0))],
            }],
            lists: vec![],
            blocks: vec![
                block(vec![copy(2, 1), add(4, 0)], Term::Jump(1)),
                block(
                    vec![
                        add(1, 0),
                        Inst::Load {
                            dst: 5,
                            ptr: Operand::Int(0),
                            at: yan_mir::Cell::word(0),
                        },
                        copy(3, 5),
                        add(6, 1),
                        Inst::Scalar {
                            dst: Some(6),
                            op: ScalarOp::Neg,
                            ty: Ty::F64,
                            args: vec![Operand::Local(6)],
                        },
                        copy(7, 6),
                    ],
                    Term::Return(vec![Operand::Local(2)]),
                ),
            ],
        };
        assert_eq!(
            super::deferred(&f),
            [false, true, true, false, false, false, false, false]
        );
    }

    /// The four operations and `negate` compiled for the host, each compared bit for bit with
    /// `yan_rt::nan` over signed zeros, subnormals, infinities and NaNs of both signs.
    #[test]
    #[allow(unsafe_code)]
    fn native_nan_results_match_the_runtime() {
        let isa = crate::host_isa(false).unwrap();
        let mut m = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
        let ops = [
            Some(ScalarOp::Add),
            Some(ScalarOp::Sub),
            Some(ScalarOp::Mul),
            Some(ScalarOp::Div),
            None,
        ];
        let mut ids = Vec::new();
        for (i, op) in ops.iter().enumerate() {
            let mut ctx = m.make_context();
            let sig = &mut ctx.func.signature;
            sig.params.extend([AbiParam::new(types::F64); 2]);
            sig.returns.push(AbiParam::new(types::F64));
            let id = m
                .declare_function(&format!("f{i}"), Linkage::Local, &ctx.func.signature)
                .unwrap();
            let mut fctx = FunctionBuilderContext::new();
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
            let blk = b.create_block();
            b.append_block_params_for_function_params(blk);
            b.switch_to_block(blk);
            let (x, y) = (b.block_params(blk)[0], b.block_params(blk)[1]);
            let r = match op {
                Some(op) => super::arith(&mut b, *op, x, y),
                None => b.ins().fneg(x),
            };
            b.ins().return_(&[r]);
            b.seal_all_blocks();
            b.finalize(m.target_config());
            m.define_function(id, &mut ctx).unwrap();
            ids.push(id);
        }
        m.finalize_definitions().unwrap();
        let fs: Vec<F2> = ids
            .iter()
            // SAFETY: each function was declared above with this signature.
            .map(|id| unsafe {
                std::mem::transmute::<*const u8, F2>(m.get_finalized_function(*id))
            })
            .collect();
        let xs: Vec<f64> = [
            0u64,
            1 << 63,
            1.0f64.to_bits(),
            (-1.0f64).to_bits(),
            1,
            f64::MAX.to_bits(),
            f64::INFINITY.to_bits(),
            f64::NEG_INFINITY.to_bits(),
            yan_rt::nan::F64_BITS,
            0xFFF8_0000_0000_0000,
            0x7FF0_0000_0000_0001,
            0xFFF4_0000_0000_00AB,
        ]
        .map(f64::from_bits)
        .to_vec();
        let rt = [
            yan_rt::nan::add,
            yan_rt::nan::sub,
            yan_rt::nan::mul,
            yan_rt::nan::div,
        ];
        for &x in &xs {
            for &y in &xs {
                for (f, g) in fs.iter().zip(rt) {
                    assert_eq!(f(x, y).to_bits(), g(x, y).to_bits(), "{x:?} {y:?}");
                }
                assert_eq!(fs[4](x, y).to_bits(), yan_rt::nan::neg(x).to_bits());
            }
        }
    }
}
