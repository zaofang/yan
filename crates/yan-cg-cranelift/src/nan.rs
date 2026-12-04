//! Float results with no NaN choice left to the target (11.1, RFC 0170 D1, D2). The four inline
//! operations return the canonical quiet NaN `0x7FF8000000000000`, as `yan_rt::nan` does for the
//! interpreter, the checked machine and every runtime call; `negate` is Cranelift's `fneg`, which
//! changes the sign bit only. Cranelift's own `enable_nan_canonicalization` flag is not used: it
//! costs twice this sequence and does not reach the runtime calls (RFC 0170 D2).

use cranelift_codegen::ir::condcodes::FloatCC;
use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_frontend::FunctionBuilder;
use yan_mir::ScalarOp;

/// `v`, or the canonical NaN when `v` is a NaN: an unordered self-compare and a select.
pub(crate) fn canonical(b: &mut FunctionBuilder, v: Value) -> Value {
    let un = b.ins().fcmp(FloatCC::Unordered, v, v);
    let nan = b.ins().f64const(yan_rt::nan::F64);
    b.ins().select(un, nan, v)
}

/// `x op y` on binary64 for `Add`, `Sub`, `Mul` and `Div`, a NaN result canonical.
pub(crate) fn arith(b: &mut FunctionBuilder, op: ScalarOp, x: Value, y: Value) -> Value {
    let v = match op {
        ScalarOp::Add => b.ins().fadd(x, y),
        ScalarOp::Sub => b.ins().fsub(x, y),
        ScalarOp::Mul => b.ins().fmul(x, y),
        ScalarOp::Div => b.ins().fdiv(x, y),
        _ => unreachable!("only the four float operations reach here"),
    };
    canonical(b, v)
}

#[cfg(test)]
mod tests {
    use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_jit::{JITBuilder, JITModule};
    use cranelift_module::{Linkage, Module, default_libcall_names};
    use yan_mir::ScalarOp;

    type F2 = extern "C" fn(f64, f64) -> f64;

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
