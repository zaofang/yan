//! What a program or a library does before its first function: ask whether the processor is one it
//! is built for, and make the block of each literal. In a program, C's `main` too.

use cranelift_codegen::Context;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MemFlagsData, TrapCode, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, DataId, FuncId as CFuncId, Linkage, Module};
use yan_mir::Program;

use crate::frames::Frames;
use crate::{R, err};

/// A literal: its bytes, the slot for the address of its block, and its length.
pub(crate) type Lit = (DataId, DataId, usize);

/// What comes first where C may call an export before `main` runs, or there is no `main`: each
/// export runs `init` first, and `yan_rt_once` lets it run a single time.
pub(crate) struct Once {
    run: CFuncId,
    /// What `yan_rt_once` keeps: 8 bytes that start at zero.
    ready: DataId,
    pub init: CFuncId,
}

impl Once {
    /// None for a program without exports.
    pub fn of<M: Module>(module: &mut M, p: &Program) -> R<Option<Once>> {
        if p.exports.is_empty() {
            return Ok(None);
        }
        let ptr = module.target_config().pointer_type();
        let mut sig = module.make_signature();
        sig.params.extend([AbiParam::new(ptr), AbiParam::new(ptr)]);
        let run = module.declare_function("yan_rt_once", Linkage::Import, &sig);
        let ready = module.declare_data("yan.ready", Linkage::Local, true, false);
        let init = module.declare_function("yan.init", Linkage::Local, &module.make_signature());
        let (run, ready, init) = (run.map_err(err)?, ready.map_err(err)?, init.map_err(err)?);
        let mut d = DataDescription::new();
        d.define_zeroinit(8);
        d.set_align(8);
        module.define_data(ready, &d).map_err(err)?;
        Ok(Some(Once { run, ready, init }))
    }

    pub fn call<M: Module>(&self, module: &mut M, b: &mut FunctionBuilder) {
        let ptr = module.target_config().pointer_type();
        let ready = module.declare_data_in_func(self.ready, b.func);
        let ready = b.ins().symbol_value(ptr, ready);
        let init = module.declare_func_in_func(self.init, b.func);
        let init = b.ins().func_addr(ptr, init);
        let run = module.declare_func_in_func(self.run, b.func);
        b.ins().call(run, &[ready, init]);
    }
}

type Cx = (Context, FunctionBuilderContext, Frames);

/// Defines `id`, a function without parameters, with the body that `f` writes.
fn define<M: Module>(
    module: &mut M,
    (ctx, fctx, frames): &mut Cx,
    id: CFuncId,
    f: impl FnOnce(&mut M, &mut FunctionBuilder) -> R<()>,
) -> R<()> {
    ctx.func.signature = module
        .declarations()
        .get_function_decl(id)
        .signature
        .clone();
    let mut b = FunctionBuilder::new(&mut ctx.func, fctx);
    let blk = b.create_block();
    b.switch_to_block(blk);
    b.seal_block(blk);
    f(module, &mut b)?;
    b.finalize(module.target_config());
    module.define_function(id, ctx).map_err(err)?;
    frames.define(ctx, module.isa(), id)?;
    module.clear_context(ctx);
    Ok(())
}

fn first<M: Module>(module: &mut M, b: &mut FunctionBuilder, lits: &[Lit]) -> R<()> {
    call(module, b, "yan_rt_processor")?;
    let ptr = module.target_config().pointer_type();
    let mut sig = module.make_signature();
    sig.params
        .extend([AbiParam::new(ptr), AbiParam::new(types::I64)]);
    sig.returns.push(AbiParam::new(types::I64));
    let lit = module
        .declare_function("yan_rt_static_str", Linkage::Import, &sig)
        .map_err(err)?;
    let lit = module.declare_func_in_func(lit, b.func);
    for (bytes, slot, len) in lits {
        let bytes = module.declare_data_in_func(*bytes, b.func);
        let bytes = b.ins().symbol_value(ptr, bytes);
        let len = b.ins().iconst(types::I64, *len as i64);
        let c = b.ins().call(lit, &[bytes, len]);
        let block = b.inst_results(c)[0];
        let slot = module.declare_data_in_func(*slot, b.func);
        let slot = b.ins().symbol_value(ptr, slot);
        b.ins().store(MemFlagsData::trusted(), block, slot, 0);
    }
    Ok(())
}

/// Calls `name` of the runtime, which takes and gives nothing.
fn call<M: Module>(module: &mut M, b: &mut FunctionBuilder, name: &str) -> R<()> {
    let f = module
        .declare_function(name, Linkage::Import, &module.make_signature())
        .map_err(err)?;
    let f = module.declare_func_in_func(f, b.func);
    b.ins().call(f, &[]);
    Ok(())
}

/// Defines [`Once::init`].
pub(crate) fn init<M: Module>(module: &mut M, cx: &mut Cx, id: CFuncId, lits: &[Lit]) -> R<()> {
    define(module, cx, id, |module, b| {
        first(module, b, lits)?;
        b.ins().return_(&[]);
        Ok(())
    })
}

/// Defines C's `main`: it runs the program's `main` and leaves through the runtime.
pub(crate) fn main<M: Module>(
    module: &mut M,
    cx: &mut Cx,
    run: CFuncId,
    once: Option<Once>,
    lits: &[Lit],
    exit: CFuncId,
) -> R<()> {
    let mut sig = module.make_signature();
    sig.returns.push(AbiParam::new(types::I32));
    let entry = module
        .declare_function("main", Linkage::Export, &sig)
        .map_err(err)?;
    define(module, cx, entry, |module, b| {
        match once {
            Some(once) => once.call(module, b),
            None => first(module, b, lits)?,
        }
        call(module, b, "yan_rt_signals")?;
        let run = module.declare_func_in_func(run, b.func);
        b.ins().call(run, &[]);
        let code = b.ins().iconst(types::I64, 0);
        let exit = module.declare_func_in_func(exit, b.func);
        b.ins().call(exit, &[code]);
        b.ins().trap(TrapCode::unwrap_user(1));
        Ok(())
    })
}
