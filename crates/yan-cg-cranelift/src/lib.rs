//! Debug code generation (M1b): yan-mir to machine code with Cranelift, run in process. Std
//! calls go to yan-rt's C-ABI symbols (R561); scalar intrinsics are lowered inline. Every
//! function uses the tail calling convention so `become` is a `return_call` (3.5); yan-rt calls
//! drop thunks and pool arms through C-ABI entries that call them (#3298).

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use yan_rt::panic_text::Arith;

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    AbiParam, AtomicRmwOp, Block as CBlock, FuncRef, GlobalValue, Inst as CInst, InstBuilder,
    MemFlagsData, Signature, SourceLoc, StackSlot, StackSlotData, StackSlotKind, TrapCode, Value,
    types,
};
use cranelift_codegen::isa::{self, CallConv};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Switch, Variable};
use cranelift_jit::{ArenaMemoryProvider, JITBuilder, JITModule};
use cranelift_module::{
    DataDescription, DataId, FuncId as CFuncId, Linkage, Module, default_libcall_names,
};
use cranelift_object::{ObjectBuilder, ObjectModule};

#[cfg(test)]
mod c_entry_tests;
mod cell;
mod debug;
mod frames;
mod listat;
mod nan;
#[cfg(test)]
mod rt_table;
mod start;
use yan_mir::{
    AtomicOp, Func, Inst, IntTy, Operand, Program, RtFn, ScalarOp, Term, Ty, returns_by_area,
};
use yan_rt::{
    abi, actor, bigint, bytes, chan, chars, civil, cluster, deadline, dq, envhandler, ffi,
    fshandler, futex, held, loghandler, map, metricshandler, pathabi, pool, pq, profile, regexabi,
    sched, select, slice, strindex, strview, timeabi, world,
};

type R<T> = Result<T, String>;

fn err(e: impl std::fmt::Display) -> String {
    format!("cranelift: {e}")
}

fn clif(t: Ty) -> Option<types::Type> {
    match t {
        Ty::Int(_) | Ty::Ptr => Some(types::I64),
        Ty::F64 => Some(types::F64),
        Ty::Bool => Some(types::I8),
        Ty::Unit => None,
    }
}

/// A compiled program, ready to run.
pub struct Compiled {
    _lazy: Box<Lazy>,
    entry: extern "C" fn(),
}

impl Compiled {
    /// Run `main`. A panic exits the process with status 101 (8.3).
    pub fn run(&self) {
        (self.entry)();
        actor::end_root();
    }
}

/// When functions become machine code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Jit {
    /// All of them before `main` starts, with direct calls.
    Eager,
    /// Each one at its first call (debug `yan run`). Calls go through the debug jump table of
    /// 18.4: one code address per function, first that of a stub that compiles the function,
    /// stores its address in the table and tail-calls it. Hot reload writes the same table. A
    /// function value is the stub's address, which never changes (#3790).
    Lazy,
}

/// Where generated code finds the program's string literals.
enum Strings {
    /// Blocks already built in this process (JIT): their addresses are constants.
    Addr(Vec<i64>),
    /// Object files: data slots that the entry point fills with literal blocks before `main`
    /// runs, and the bytes of each panic kind.
    Slots {
        lits: Vec<DataId>,
        kinds: HashMap<&'static str, DataId>,
    },
}

/// [`Strings`] as seen from inside one function.
enum Strs<'a> {
    Addr(&'a [i64]),
    Slots {
        lits: Vec<GlobalValue>,
        kinds: HashMap<&'static str, GlobalValue>,
    },
}

/// The module and what it takes to define more functions in it.
struct State<M: Module> {
    pool_workers: bool,
    unwind: frames::Frames,
    module: M,
    program: Program,
    sigs: Vec<Signature>,
    ids: Vec<CFuncId>,
    /// Each function's C-ABI entry, for those an [`Operand::CFunc`] names (#3298).
    c_entries: Vec<Option<CFuncId>>,
    rt_ids: Vec<CFuncId>,
    /// `yan_rt_panic`, `yan_rt_panic_ops` and `yan_rt_panic_fields`.
    panic: [CFuncId; 3],
    /// `yan_rt_arms_ran`, read before an inline list element access; `None` when the program
    /// runs no arms.
    arms: Option<DataId>,
    strings: Strings,
    fctx: FunctionBuilderContext,
    ctx: cranelift_codegen::Context,
    /// Each defined function's code size and `(offset, line)` rows, in definition order.
    lines: Vec<(u64, Vec<(u32, u32)>)>,
    /// The symbol and Cranelift IR of each function defined, when asked for (tests).
    clif: Option<Clif>,
}

/// The symbol and Cranelift IR of each function defined, in definition order.
type Clif = Vec<(String, String)>;

/// Owns the module; its address is baked into the stubs, so it is boxed.
struct Lazy {
    state: RefCell<State<JITModule>>,
    /// The jump table, read by the JIT code at its address: each function's current code, then
    /// each function's stub, its value as an [`Operand::Func`]. Empty for [`Jit::Eager`].
    table: Box<[Cell<usize>]>,
    done: RefCell<Vec<bool>>,
}

/// How generated code calls the program's functions.
enum Calls {
    Direct(Vec<FuncRef>),
    /// Load the callee's address from the jump table at `table`.
    Table {
        table: i64,
        sigs: Vec<cranelift_codegen::ir::SigRef>,
    },
}

impl<M: Module> State<M> {
    /// Define function `i`, calling the others directly or through the jump table at `table`.
    fn define(&mut self, i: usize, table: Option<i64>) -> R<()> {
        let State {
            pool_workers,
            unwind,
            module,
            program,
            sigs,
            ids,
            c_entries,
            rt_ids,
            panic,
            arms,
            strings,
            fctx,
            ctx,
            lines,
            clif,
        } = self;
        let ptr = module.target_config().pointer_type();
        ctx.func.signature = sigs[i].clone();
        let mut b = FunctionBuilder::new(&mut ctx.func, fctx);
        let calls = match table {
            None => Calls::Direct(
                ids.iter()
                    .map(|id| module.declare_func_in_func(*id, b.func))
                    .collect(),
            ),
            Some(table) => Calls::Table {
                table,
                sigs: sigs.iter().map(|s| b.import_signature(s.clone())).collect(),
            },
        };
        let entries = c_entries
            .iter()
            .map(|e| e.map(|id| module.declare_func_in_func(id, b.func)))
            .collect();
        let rt = Rt {
            pool_workers: *pool_workers,
            fns: rt_ids
                .iter()
                .map(|id| module.declare_func_in_func(*id, b.func))
                .collect(),
            panic: panic.map(|id| module.declare_func_in_func(id, b.func)),
            arms: arms.map(|d| module.declare_data_in_func(d, b.func)),
            ptr,
        };
        let strings = match strings {
            Strings::Addr(a) => Strs::Addr(a),
            Strings::Slots { lits, kinds } => Strs::Slots {
                lits: lits
                    .iter()
                    .map(|d| module.declare_data_in_func(*d, b.func))
                    .collect(),
                kinds: kinds
                    .iter()
                    .map(|(k, d)| (*k, module.declare_data_in_func(*d, b.func)))
                    .collect(),
            },
        };
        Gen {
            b: &mut b,
            f: &program.funcs[i],
            program,
            ret_area: None,
            vars: Vec::new(),
            pins: Vec::new(),
            deferred: Vec::new(),
            blocks: Vec::new(),
            calls,
            c_entries: entries,
            rt,
            strings,
            kinds: HashMap::new(),
        }
        .func();
        b.finalize(module.target_config());
        if let Some(clif) = clif {
            let name = symbol(i, &program.funcs[i]);
            clif.push((name, ctx.func.display().to_string()));
        }
        module.define_function(ids[i], ctx).map_err(err)?;
        unwind.define(ctx, module.isa(), ids[i])?;
        if let Some(code) = ctx.compiled_code() {
            let base = ctx.func.params.base_srcloc();
            let rows = code
                .buffer
                .get_srclocs_sorted()
                .iter()
                .map(|l| (l.start, line_of(l.loc, base)))
                .collect();
            lines.push((u64::from(code.code_info().total_size), rows));
        }
        module.clear_context(ctx);
        Ok(())
    }

    /// Define the C-ABI entry of each function yan-rt calls (#3298): it takes the function's
    /// parameters, return area first if any, in the host's C convention, calls the function in
    /// the tail convention, directly or through the jump table at `table` so that a reloaded
    /// function is the one called, and returns its results.
    fn define_c_entries(&mut self, table: Option<i64>, once: Option<&start::Once>) -> R<()> {
        let State {
            unwind,
            module,
            program,
            sigs,
            ids,
            c_entries,
            fctx,
            ctx,
            clif,
            ..
        } = self;
        for (i, entry) in c_entries.iter().enumerate() {
            let Some(entry) = *entry else { continue };
            ctx.func.signature = c_signature(&sigs[i], module);
            let mut b = FunctionBuilder::new(&mut ctx.func, fctx);
            let blk = b.create_block();
            b.append_block_params_for_function_params(blk);
            b.switch_to_block(blk);
            b.seal_block(blk);
            let args = b.block_params(blk).to_vec();
            if let Some(once) =
                once.filter(|_| program.exports.iter().any(|e| e.func as usize == i))
            {
                once.call(module, &mut b);
            }
            let c = match table {
                None => {
                    let f = module.declare_func_in_func(ids[i], b.func);
                    b.ins().call(f, &args)
                }
                Some(table) => {
                    let sig = b.import_signature(sigs[i].clone());
                    let base = b.ins().iconst(types::I64, table);
                    let code =
                        b.ins()
                            .load(types::I64, MemFlagsData::trusted(), base, i as i32 * 8);
                    b.ins().call_indirect(sig, code, &args)
                }
            };
            let rs = b.inst_results(c).to_vec();
            b.ins().return_(&rs);
            b.finalize(module.target_config());
            if let Some(clif) = clif {
                let name = c_symbol(i, &program.funcs[i]);
                clif.push((name, ctx.func.display().to_string()));
            }
            module.define_function(entry, ctx).map_err(err)?;
            unwind.define(ctx, module.isa(), entry)?;
            module.clear_context(ctx);
        }
        Ok(())
    }
}

impl Lazy {
    fn table_addr(&self) -> i64 {
        self.table.as_ptr() as i64
    }

    /// The code of function `i`, compiled now if this is its first call.
    fn resolve(&self, i: usize) -> R<usize> {
        if self.done.borrow()[i] {
            return Ok(self.table[i].get());
        }
        let mut st = self.state.borrow_mut();
        st.define(i, Some(self.table_addr()))?;
        st.module.finalize_definitions().map_err(err)?;
        let State { unwind, module, .. } = &mut *st;
        unwind.register(module)?;
        let code = st.module.get_finalized_function(st.ids[i]) as usize;
        self.table[i].set(code);
        self.done.borrow_mut()[i] = true;
        Ok(code)
    }
}

/// Called by a stub: compile function `i` of `lazy` and return its code address.
#[allow(unsafe_code)]
extern "C" fn yan_jit_resolve(lazy: *const Lazy, i: i64) -> usize {
    // SAFETY: stubs pass the address of the boxed `Lazy` that the running `Compiled` owns.
    let lazy = unsafe { &*lazy };
    // Pool workers (`yan_rt::pool`) can resolve at once; `Lazy` is not `Sync`, so they take turns.
    static TURN: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _turn = TURN
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    // The compiler's memory is no value of the program's.
    match yan_rt::bound::host(|| lazy.resolve(i as usize)) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("yan: not supported yet: {e}");
            std::process::exit(2)
        }
    }
}

/// Compile `p` for the host, every function before `main` starts.
pub fn compile(p: &Program) -> R<Compiled> {
    compile_with(p, Jit::Eager)
}

/// Panics that the code generator raises itself.
/// The panic sites native code raises from its own checks, besides those MIR names.
const PANIC_KINDS: [&str; 11] = [
    "div_zero",
    "div_zero.floordiv",
    "div_zero.mod",
    "exclusivity",
    "overflow",
    "overflow.add",
    "overflow.sub",
    "overflow.mul",
    "overflow.floordiv",
    "overflow.float_to_int",
    "unreachable",
];

/// The `overflow` site of a checked `+`, `-` or `*`.
fn checked_key(op: ScalarOp) -> &'static str {
    match op {
        ScalarOp::AddChecked => Arith::Add.key(false),
        ScalarOp::SubChecked => Arith::Sub.key(false),
        _ => Arith::Mul.key(false),
    }
}

/// The source line of a machine-code region (0: none).
fn line_of(loc: cranelift_codegen::ir::MaybeRelSourceLoc, base: SourceLoc) -> u32 {
    let loc = if loc.is_rel() {
        loc.relocate(base)
    } else {
        loc.as_abs()
    };
    if loc.is_default() { 0 } else { loc.bits() }
}

fn pool_unwinds(p: &Program) -> bool {
    pool::NATIVE_UNWIND
        && p.funcs.iter().flat_map(|f| &f.blocks).any(|b| {
            b.insts.iter().any(|i| {
                matches!(
                    i,
                    Inst::Rt {
                        f: RtFn::PoolRun,
                        ..
                    }
                )
            })
        })
}

/// The instructions an executable may use (11.1): its target's, not those of the machine that
/// builds it. `yan_rt::processor` refuses an x86-64 processor without them, and the release
/// compiler takes the same (`program_target` in `selfhost/llvm/src/llc.yn`).
fn target_builder(host: &isa::Builder) -> R<isa::Builder> {
    let triple = host.triple();
    let with: &[&str] = match triple.architecture.to_string().as_str() {
        // The preset leaves out AVX itself.
        "x86_64" => &["x86-64-v3", "has_avx"],
        "aarch64" if triple.vendor.to_string() == "apple" => &["has_lse"],
        _ => &[],
    };
    let mut builder = isa::lookup(triple.clone()).map_err(err)?;
    for name in with {
        builder.enable(name).map_err(err)?;
    }
    Ok(builder)
}

/// The host's instruction set for code that runs here, or with `pic` the target's for an
/// executable.
fn host_isa(pic: bool) -> R<std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>> {
    let mut flags = settings::builder();
    // `speed` against `none`, callgrind on every bench row (#3178 item 6): AOT executables
    // 0.6 to 28 percent fewer Ir, no row slower. Under `run` the longer compile outweighs the
    // gain only on the two rows that run under 20M Ir (fib, mandel, +4 percent).
    flags.set("opt_level", "speed").map_err(err)?;
    // Cranelift's tail calls need frame pointers.
    flags.set("preserve_frame_pointers", "true").map_err(err)?;
    // A frame larger than a page touches each page in order, so an overflow faults in the guard
    // region below the stack, never past it, and is a `stack` panic (RFC 0210 D2).
    flags.set("enable_probestack", "true").map_err(err)?;
    flags.set("probestack_strategy", "inline").map_err(err)?;
    flags
        .set("is_pic", if pic { "true" } else { "false" })
        .map_err(err)?;
    let host = cranelift_native::builder().map_err(err)?;
    let builder = match pic {
        true => target_builder(&host)?,
        false => host,
    };
    builder.finish(settings::Flags::new(flags)).map_err(err)
}

/// Compile `p` to a relocatable object for the host, with every function defined and no lazy
/// stubs. The object exports C `main`, which builds the string literals, runs the program's
/// `main` and exits through `yan_rt_exit`; link it with `libyan_rt.a`.
pub fn compile_object(p: &Program) -> R<Vec<u8>> {
    object(p, None)
}

/// As [`compile_object`], with DWARF line tables that map the code to lines of `source`.
pub fn compile_object_debug(p: &Program, source: &std::path::Path) -> R<Vec<u8>> {
    compile_object_debug_in(p, source, &|_| None)
}

/// As [`compile_object_debug`], with the lines of an item copied from another module mapped to
/// the file `file_of(item)` names, falling back to `source`.
pub fn compile_object_debug_in(
    p: &Program,
    source: &std::path::Path,
    file_of: &dyn Fn(&str) -> Option<std::path::PathBuf>,
) -> R<Vec<u8>> {
    object(p, Some((source, file_of)))
}

type Source<'a> = (
    &'a std::path::Path,
    &'a dyn Fn(&str) -> Option<std::path::PathBuf>,
);

fn object(p: &Program, source: Option<Source>) -> R<Vec<u8>> {
    object_with(p, source, host_isa(true)?, false).map(|(bytes, _)| bytes)
}

/// The object for `isa`, and with `clif` the Cranelift IR of each function it defines.
fn object_with(
    p: &Program,
    source: Option<Source>,
    isa: std::sync::Arc<dyn cranelift_codegen::isa::TargetIsa>,
    clif: bool,
) -> R<(Vec<u8>, Option<Clif>)> {
    // `Frames::write` has no unwind relocations for Mach-O. Such objects
    // must also select the inline arm path, even when linked with a threaded runtime.
    let pool_workers = !isa.triple().operating_system.is_like_darwin() && pool_unwinds(p);
    let target = isa.clone();
    let builder = ObjectBuilder::new(isa, "yan", default_libcall_names()).map_err(err)?;
    let mut module = ObjectModule::new(builder);
    let (panic, exit, rt_ids) = declare_rt(&mut module)?;
    let arms = declare_arms(&mut module, p)?;
    let (sigs, ids, c_entries) = declare_funcs(&mut module, p, true)?;
    let once = start::Once::of(&mut module, p)?;

    // Each literal is its bytes plus a zeroed slot that `main` fills with the block address.
    let mut lits = Vec::new();
    for (i, s) in p.strings.iter().enumerate() {
        let bytes = module
            .declare_data(&format!("yan.str.{i}.bytes"), Linkage::Local, false, false)
            .map_err(err)?;
        let mut d = DataDescription::new();
        d.define(s.as_bytes().to_vec().into_boxed_slice());
        module.define_data(bytes, &d).map_err(err)?;
        let slot = module
            .declare_data(&format!("yan.str.{i}"), Linkage::Local, true, false)
            .map_err(err)?;
        let mut d = DataDescription::new();
        d.define_zeroinit(8);
        module.define_data(slot, &d).map_err(err)?;
        lits.push((bytes, slot, s.len()));
    }
    let mut kinds = HashMap::new();
    let used = p
        .funcs
        .iter()
        .flat_map(|f| &f.blocks)
        .filter_map(|b| match b.term {
            Term::Panic(k) | Term::PanicFields { kind: k, .. } => Some(k),
            _ => None,
        });
    for (i, k) in PANIC_KINDS.iter().copied().chain(used).enumerate() {
        if kinds.contains_key(k) {
            continue;
        }
        let id = module
            .declare_data(&format!("yan.panic.{i}"), Linkage::Local, false, false)
            .map_err(err)?;
        let mut d = DataDescription::new();
        d.define(k.as_bytes().to_vec().into_boxed_slice());
        module.define_data(id, &d).map_err(err)?;
        kinds.insert(k, id);
    }
    let mut st = State {
        pool_workers,
        unwind: frames::Frames::new(pool_workers),
        module,
        program: p.clone(),
        sigs,
        ids,
        c_entries,
        rt_ids,
        panic,
        arms,
        strings: Strings::Slots {
            lits: lits.iter().map(|l| l.1).collect(),
            kinds,
        },
        fctx: FunctionBuilderContext::new(),
        ctx: cranelift_codegen::Context::new(),
        lines: Vec::new(),
        clif: clif.then(Vec::new),
    };
    for i in 0..p.funcs.len() {
        st.define(i, None)?;
    }
    st.define_c_entries(None, once.as_ref())?;

    let State {
        mut module,
        unwind,
        fctx,
        ctx,
        ids,
        lines,
        clif,
        ..
    } = st;
    let mut cx = (ctx, fctx, unwind);
    if let Some(once) = &once {
        start::init(&mut module, &mut cx, once.init, &lits)?;
    }
    if let Some(main) = p.main {
        start::main(&mut module, &mut cx, ids[main as usize], once, &lits, exit)?;
    }
    let mut product = module.finish();
    cx.2.write(&mut product, &*target)?;
    if let Some((source, file_of)) = source {
        let funcs: Vec<_> = lines
            .into_iter()
            .zip(&p.funcs)
            .zip(&ids)
            .map(|(((size, rows), f), id)| debug::Func {
                symbol: product.function_symbol(*id),
                name: f.name.clone(),
                file: file_of(&f.name),
                size,
                rows,
            })
            .collect();
        debug::add(&mut product.object, source, &funcs)?;
    }
    Ok((product.emit().map_err(err)?, clif))
}

/// Compile `p` for the host.
pub fn compile_with(p: &Program, jit: Jit) -> R<Compiled> {
    let main = p.main.ok_or("a library has no `main` to run")? as usize;
    let isa = host_isa(false)?;
    let mut jb = JITBuilder::with_isa(isa, default_libcall_names());
    jb.memory_provider(Box::new(arena()?));
    jb.symbol("yan_rt_panic", abi::yan_rt_panic as *const u8);
    jb.symbol("yan_rt_panic_ops", abi::yan_rt_panic_ops as *const u8);
    jb.symbol("yan_rt_panic_fields", abi::yan_rt_panic_fields as *const u8);
    jb.symbol("yan_rt_exit", abi::yan_rt_exit as *const u8);
    jb.symbol("yan_jit_resolve", yan_jit_resolve as *const u8);
    jb.symbol(
        ARMS_RAN,
        std::ptr::addr_of!(yan_rt::pool::yan_rt_arms_ran).cast(),
    );
    for f in RT {
        let (name, addr, ..) = rt_fn(*f);
        jb.symbol(name, addr);
    }
    let mut module = JITModule::new(jb);
    let ptr = module.target_config().pointer_type();

    let (panic, _, rt_ids) = declare_rt(&mut module)?;
    let arms = declare_arms(&mut module, p)?;
    let mut resolve_sig = module.make_signature();
    resolve_sig
        .params
        .extend([AbiParam::new(ptr), AbiParam::new(types::I64)]);
    resolve_sig.returns.push(AbiParam::new(ptr));
    let resolve = module
        .declare_function("yan_jit_resolve", Linkage::Import, &resolve_sig)
        .map_err(err)?;
    let (sigs, ids, c_entries) = declare_funcs(&mut module, p, false)?;
    let ctx = module.make_context();
    let n = p.funcs.len();
    let pool_workers = pool_unwinds(p);
    let lazy = Box::new(Lazy {
        state: RefCell::new(State {
            pool_workers,
            unwind: frames::Frames::new(pool_workers),
            module,
            program: p.clone(),
            sigs,
            ids,
            c_entries,
            rt_ids,
            panic,
            arms,
            strings: Strings::Addr(
                p.strings
                    .iter()
                    .map(|s| abi::static_str_block(s) as i64)
                    .collect(),
            ),
            fctx: FunctionBuilderContext::new(),
            ctx,
            lines: Vec::new(),
            clif: None,
        }),
        table: (0..if jit == Jit::Lazy { 2 * n } else { 0 })
            .map(|_| Cell::new(0))
            .collect(),
        done: RefCell::new(vec![false; n]),
    });
    let entry = {
        let mut st = lazy.state.borrow_mut();
        let main = match jit {
            Jit::Eager => {
                for i in 0..n {
                    st.define(i, None)?;
                }
                st.define_c_entries(None, None)?;
                st.ids[main]
            }
            Jit::Lazy => {
                let stubs = stubs(&mut st, &lazy, resolve)?;
                st.define_c_entries(Some(lazy.table_addr()), None)?;
                st.module.finalize_definitions().map_err(err)?;
                for (i, id) in stubs.iter().enumerate() {
                    let stub = st.module.get_finalized_function(*id) as usize;
                    lazy.table[i].set(stub);
                    lazy.table[n + i].set(stub);
                }
                stubs[main]
            }
        };
        entry_point(&mut st, main)?
    };
    Ok(Compiled { _lazy: lazy, entry })
}

/// Where the code of a program goes. A function is compiled when it is first called, and code calls code at a distance
/// of 31 bits. The stacks of a few threads take more address space than that, so all of it is set aside at once. It
/// takes no memory until code is there.
fn arena() -> R<ArenaMemoryProvider> {
    let sizes = [1 << 30, 1 << 27];
    (sizes.into_iter())
        .find_map(|n| ArenaMemoryProvider::new_with_size(n).ok())
        .ok_or_else(|| err("no address space for the program's code"))
}

const ARMS_RAN: &str = "yan_rt_arms_ran";

/// `yan_rt::pool::yan_rt_arms_ran`, the byte that says an arm may be running, when `p` runs
/// arms. Only `PoolRun` runs one, so a program without it never sets the byte and its inline
/// list accesses do not read it.
fn declare_arms<M: Module>(module: &mut M, p: &Program) -> R<Option<DataId>> {
    let runs_arms = p.funcs.iter().flat_map(|f| &f.blocks).any(|b| {
        b.insts.iter().any(|i| {
            matches!(
                i,
                Inst::Rt {
                    f: RtFn::PoolRun,
                    ..
                }
            )
        })
    });
    if !runs_arms {
        return Ok(None);
    }
    module
        .declare_data(ARMS_RAN, Linkage::Import, true, false)
        .map(Some)
        .map_err(err)
}

/// Declare the runtime's symbols; returns the ids of panic, exit and the [`RT`] functions.
fn declare_rt<M: Module>(module: &mut M) -> R<([CFuncId; 3], CFuncId, Vec<CFuncId>)> {
    let ptr = module.target_config().pointer_type();
    let mut panic_sig = module.make_signature();
    panic_sig
        .params
        .extend([AbiParam::new(ptr), AbiParam::new(ptr)]);
    let panic = module
        .declare_function("yan_rt_panic", Linkage::Import, &panic_sig)
        .map_err(err)?;
    let mut ops_sig = module.make_signature();
    ops_sig
        .params
        .extend([AbiParam::new(ptr), AbiParam::new(ptr)]);
    ops_sig.params.extend([AbiParam::new(types::I64); 4]);
    let panic_ops = module
        .declare_function("yan_rt_panic_ops", Linkage::Import, &ops_sig)
        .map_err(err)?;
    let mut fields_sig = module.make_signature();
    fields_sig.params.extend([
        AbiParam::new(ptr),
        AbiParam::new(ptr),
        AbiParam::new(types::I64),
        AbiParam::new(ptr),
        AbiParam::new(ptr),
    ]);
    let panic_fields = module
        .declare_function("yan_rt_panic_fields", Linkage::Import, &fields_sig)
        .map_err(err)?;
    let mut exit_sig = module.make_signature();
    exit_sig.params.push(AbiParam::new(types::I64));
    let exit = module
        .declare_function("yan_rt_exit", Linkage::Import, &exit_sig)
        .map_err(err)?;
    let rt_ids = RT
        .iter()
        .map(|f| {
            let (name, _, params, ret) = rt_fn(*f);
            let mut sig = module.make_signature();
            // Rust reads a `u8` argument as a zero-extended register.
            sig.params.extend(params.iter().map(|t| {
                if *t == types::I8 {
                    AbiParam::new(*t).uext()
                } else {
                    AbiParam::new(*t)
                }
            }));
            sig.returns.extend(ret.map(AbiParam::new));
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(err)
        })
        .collect::<R<Vec<_>>>()?;
    Ok(([panic, panic_ops, panic_fields], exit, rt_ids))
}

/// The symbol of function `i`.
fn symbol(i: usize, f: &Func) -> String {
    format!("yan.{i}.{}", f.name)
}

/// The symbol of function `i`'s C-ABI entry.
fn c_symbol(i: usize, f: &Func) -> String {
    format!("yan.c.{i}.{}", f.name)
}

type Declared = (Vec<Signature>, Vec<CFuncId>, Vec<Option<CFuncId>>);

/// Declare the program's functions and the C-ABI entries of those C calls: `named`, an export has
/// its C name.
fn declare_funcs<M: Module>(module: &mut M, p: &Program, named: bool) -> R<Declared> {
    let sigs: Vec<Signature> = p.funcs.iter().map(|f| signature(f, module)).collect();
    let ids = p
        .funcs
        .iter()
        .zip(&sigs)
        .enumerate()
        .map(|(i, (f, s))| {
            module
                .declare_function(&symbol(i, f), Linkage::Local, s)
                .map_err(err)
        })
        .collect::<R<_>>()?;
    let c_entries = p
        .c_entries()
        .into_iter()
        .zip(&p.funcs)
        .zip(&sigs)
        .enumerate()
        .map(|(i, ((c, f), s))| {
            c.then(|| {
                let export = p.exports.iter().find(|e| named && e.func as usize == i);
                let (name, linkage) = match export {
                    Some(e) => (e.symbol.clone(), Linkage::Export),
                    None => (c_symbol(i, f), Linkage::Local),
                };
                module
                    .declare_function(&name, linkage, &c_signature(s, module))
                    .map_err(err)
            })
            .transpose()
        })
        .collect::<R<_>>()?;
    Ok((sigs, ids, c_entries))
}

/// One stub per function, with its signature: resolve the function unless its slot already
/// holds other code, then tail-call that code with the same arguments. A function value is
/// the stub, so a call through one made before the function compiled skips the resolve.
fn stubs(st: &mut State<JITModule>, lazy: &Lazy, resolve: CFuncId) -> R<Vec<CFuncId>> {
    let me = std::ptr::from_ref(lazy) as i64;
    let table = lazy.table_addr();
    let n = st.sigs.len();
    let mut out = Vec::new();
    for i in 0..n {
        let State {
            module,
            sigs,
            fctx,
            ctx,
            ..
        } = st;
        let id = module
            .declare_function(&format!("yan.stub.{i}"), Linkage::Local, &sigs[i])
            .map_err(err)?;
        ctx.func.signature = sigs[i].clone();
        let mut b = FunctionBuilder::new(&mut ctx.func, fctx);
        let blk = b.create_block();
        b.append_block_params_for_function_params(blk);
        b.switch_to_block(blk);
        b.seal_block(blk);
        let args = b.block_params(blk).to_vec();
        let base = b.ins().iconst(types::I64, table);
        let flags = MemFlagsData::trusted();
        let slot = b.ins().load(types::I64, flags, base, 8 * i as i32);
        let stub = b.ins().load(types::I64, flags, base, 8 * (n + i) as i32);
        let cold = b.ins().icmp(IntCC::Equal, slot, stub);
        let slow = b.create_block();
        let call = b.create_block();
        let code = b.append_block_param(call, types::I64);
        b.ins().brif(cold, slow, &[], call, &[slot.into()]);
        b.switch_to_block(slow);
        b.seal_block(slow);
        let resolve = module.declare_func_in_func(resolve, b.func);
        let ptr = module.target_config().pointer_type();
        let me = b.ins().iconst(ptr, me);
        let idx = b.ins().iconst(types::I64, i as i64);
        let c = b.ins().call(resolve, &[me, idx]);
        let resolved = b.inst_results(c)[0];
        b.ins().jump(call, &[resolved.into()]);
        b.switch_to_block(call);
        b.seal_block(call);
        let sig = b.import_signature(sigs[i].clone());
        b.ins().return_call_indirect(sig, code, &args);
        b.finalize(module.target_config());
        module.define_function(id, ctx).map_err(err)?;
        module.clear_context(ctx);
        out.push(id);
    }
    Ok(out)
}

/// Define the C-ABI trampoline the host calls, which calls the tail-convention `main`, and
/// finalize the module.
fn entry_point(st: &mut State<JITModule>, main: CFuncId) -> R<extern "C" fn()> {
    let State {
        unwind,
        module,
        fctx,
        ctx,
        ..
    } = st;
    let entry_sig = module.make_signature();
    let entry = module
        .declare_function("yan.entry", Linkage::Local, &entry_sig)
        .map_err(err)?;
    ctx.func.signature = entry_sig;
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, fctx);
        let blk = b.create_block();
        b.switch_to_block(blk);
        b.seal_block(blk);
        let main = module.declare_func_in_func(main, b.func);
        b.ins().call(main, &[]);
        b.ins().return_(&[]);
        b.finalize(module.target_config());
    }
    module.define_function(entry, ctx).map_err(err)?;
    module.clear_context(ctx);
    module.finalize_definitions().map_err(err)?;
    unwind.register(module)?;
    let code = module.get_finalized_function(entry);
    #[allow(unsafe_code)]
    // SAFETY: `yan.entry` was defined above with the host's default C signature, no arguments
    // and no result.
    let entry = unsafe { std::mem::transmute::<*const u8, extern "C" fn()>(code) };
    Ok(entry)
}

fn signature(f: &Func, m: &impl Module) -> Signature {
    let mut s = m.make_signature();
    s.call_conv = CallConv::Tail;
    if returns_by_area(&f.ret) {
        s.params
            .push(AbiParam::new(m.target_config().pointer_type()));
    } else {
        s.returns
            .extend(f.ret.iter().filter_map(|t| clif(*t)).map(AbiParam::new));
    }
    for t in &f.locals[..f.params as usize] {
        if let Some(t) = clif(*t) {
            s.params.push(AbiParam::new(t));
        }
    }
    s
}

/// The C-ABI signature of a function with tail-convention signature `tail`: the same parameters
/// and results in the host's C convention, the one yan-rt declares its callbacks with.
fn c_signature(tail: &Signature, m: &impl Module) -> Signature {
    let mut s = tail.clone();
    s.call_conv = m.target_config().default_call_conv;
    s
}

const RT: &[RtFn] = &[
    RtFn::Print,
    RtFn::Eprint,
    RtFn::FailMain,
    RtFn::ReadLine,
    RtFn::ReadAll,
    RtFn::FsRead,
    RtFn::FsListDir,
    RtFn::FsReadOs,
    RtFn::FsReadDir,
    RtFn::FsFake,
    RtFn::FsOnly,
    RtFn::FsFailedAt,
    RtFn::FsSub,
    RtFn::LogNew,
    RtFn::LogSpan,
    RtFn::LogEvent,
    RtFn::MetricsCounter,
    RtFn::MetricsFloat,
    RtFn::RecStart,
    RtFn::RecThrough,
    RtFn::RecPart,
    RtFn::RecBuild,
    RtFn::ReplayNew,
    RtFn::ReplayDiv,
    RtFn::RandNextOp,
    RtFn::HookArg,
    RtFn::HookBegin,
    RtFn::HookEnd,
    RtFn::HookEndF,
    RtFn::HookOut,
    RtFn::HookOutF,
    RtFn::HookPick,
    RtFn::HookRefuse,
    RtFn::HookFill,
    RtFn::HookPermute,
    RtFn::SecretExpose,
    RtFn::CryptoFill,
    RtFn::CryptoBytes,
    RtFn::Civil,
    RtFn::CivilOut,
    RtFn::CivilOutF,
    RtFn::ZoneLookup,
    RtFn::ZoneId,
    RtFn::EnvFake,
    RtFn::EnvOnly,
    RtFn::EnvArgs,
    RtFn::EnvVar,
    RtFn::EnvVars,
    RtFn::EnvZone,
    RtFn::FsReason,
    RtFn::Concat,
    RtFn::ShowI64,
    RtFn::ShowU64,
    RtFn::ShowPtr,
    RtFn::ShowF64,
    RtFn::DivI64,
    RtFn::DivU64,
    RtFn::ShowBool,
    RtFn::Repr,
    RtFn::StrEq,
    RtFn::StrRepeat,
    RtFn::ShowFixed,
    RtFn::ShowFloat,
    RtFn::GraphemeCount,
    RtFn::RandSeeded,
    RtFn::RandSeededAt,
    RtFn::RandState,
    RtFn::RandRestore,
    RtFn::FaultSim,
    RtFn::FaultNever,
    RtFn::FaultMaybe,
    RtFn::RandSplit,
    RtFn::RandTake,
    RtFn::RandBranch,
    RtFn::RandNext,
    RtFn::RandF64,
    RtFn::RandBelow,
    RtFn::StrPartition,
    RtFn::CharCount,
    RtFn::ByteLen,
    RtFn::IntOf,
    RtFn::FloatOf,
    RtFn::TruncF64,
    RtFn::RoundF64,
    RtFn::IntToF64,
    RtFn::AbsI64,
    RtFn::AbsF64,
    RtFn::Floor,
    RtFn::Ceil,
    RtFn::TruncF,
    RtFn::NextUp,
    RtFn::NextDown,
    RtFn::Fmod,
    RtFn::Pown,
    RtFn::Pow,
    RtFn::Ldexp,
    RtFn::FrexpM,
    RtFn::FrexpE,
    RtFn::RemquoQ,
    RtFn::StrSplit,
    RtFn::StrPieceFrom,
    RtFn::StrPieceTo,
    RtFn::StrPiece,
    RtFn::StrSplitLines,
    RtFn::StrUpper,
    RtFn::StrLower,
    RtFn::StrStrip,
    RtFn::StrStarts,
    RtFn::StrEnds,
    RtFn::StrContains,
    RtFn::StrContainsChar,
    RtFn::StrReplace,
    RtFn::StrJoin,
    RtFn::BytesOfStr,
    RtFn::BytesFromStr,
    RtFn::RegexCheck,
    RtFn::RegexEscape,
    RtFn::RegexSplit,
    RtFn::RegexSub,
    RtFn::RegexFind,
    RtFn::RegexFindAll,
    RtFn::RegexGroupCount,
    RtFn::RegexNoGroup,
    RtFn::CharStr,
    RtFn::StrChars,
    RtFn::CharAt,
    RtFn::CharPred,
    RtFn::StrPred,
    RtFn::StrCount,
    RtFn::ChrCheck,
    RtFn::PathNew,
    RtFn::PathOp,
    RtFn::PathWith,
    RtFn::PathJoin,
    RtFn::PathIsAbsolute,
    RtFn::PathStartsWith,
    RtFn::PathRelativeTo,
    RtFn::PathParts,
    RtFn::PathWinPart,
    RtFn::PathToPosix,
    RtFn::WinPathEq,
    RtFn::BytesFromList,
    RtFn::BytesFree,
    RtFn::BytesCopy,
    RtFn::BytesSet,
    RtFn::BytesPush,
    RtFn::BytesExtend,
    RtFn::BytesPop,
    RtFn::BytesClear,
    RtFn::BytesLen,
    RtFn::BytesData,
    RtFn::BytesConcat,
    RtFn::BytesToList,
    RtFn::BytesStarts,
    RtFn::BytesEnds,
    RtFn::BytesHex,
    RtFn::BytesLossy,
    RtFn::BytesRepr,
    RtFn::TimeOp,
    RtFn::WideOp,
    RtFn::WideToF64,
    RtFn::WideTruncF64,
    RtFn::WideConv,
    RtFn::TimeF64,
    RtFn::TimeShow,
    RtFn::BigFromInt,
    RtFn::BigBin,
    RtFn::BigCmp,
    RtFn::BigShift,
    RtFn::BigPow,
    RtFn::BigNot,
    RtFn::BigBits,
    RtFn::BigStr,
    RtFn::BigToF64,
    RtFn::BigToI64,
    RtFn::BigTruncF64,
    RtFn::BytesIndex,
    RtFn::BytesByte,
    RtFn::BytesAt,
    RtFn::BytesFind,
    RtFn::BytesSlice,
    RtFn::Utf8Check,
    RtFn::HexCheck,
    RtFn::HexDecode,
    RtFn::Base64,
    RtFn::Base64Check,
    RtFn::Base64Decode,
    RtFn::EncodingErrorShow,
    RtFn::KeyCmp,
    RtFn::ListInsert,
    RtFn::ListRemove,
    RtFn::ListSliceExact,
    RtFn::ParseInt,
    RtFn::ParseFloat,
    RtFn::Math1,
    RtFn::Math2,
    RtFn::Rounded,
    RtFn::DotExact,
    RtFn::SumF64,
    RtFn::Copysign,
    RtFn::FloatCmp,
    RtFn::StrCmp,
    RtFn::IsNan,
    RtFn::IsInf,
    RtFn::IsFinite,
    RtFn::RoundEven,
    RtFn::RoundAway,
    RtFn::Sqrt,
    RtFn::Logb,
    RtFn::F64ToBits,
    RtFn::F64FromBits,
    RtFn::FloatHex,
    RtFn::ParseHexFloat,
    RtFn::ListNew,
    RtFn::ListFilled,
    RtFn::ListStoreAs,
    RtFn::ListPush,
    RtFn::ListReserve,
    RtFn::ListLen,
    RtFn::ListData,
    RtFn::ListAt,
    RtFn::ListCopy,
    RtFn::ListRepeat,
    RtFn::HeapUp,
    RtFn::HeapFix,
    RtFn::HeapPop,
    RtFn::HeapPushPop,
    RtFn::HeapSort,
    RtFn::KeyEq,
    RtFn::ListReverse,
    RtFn::StrSlice,
    RtFn::StrViewCount,
    RtFn::StrViewByte,
    RtFn::StrViewCopy,
    RtFn::StrOfC,
    RtFn::StrToC,
    RtFn::ListLend,
    RtFn::WorldHandler,
    RtFn::StrIndexAtByte,
    RtFn::StrIndexAtChar,
    RtFn::StrAfter,
    RtFn::StrBefore,
    RtFn::StrBytes,
    RtFn::StrCharAtIndex,
    RtFn::StrViewBytes,
    RtFn::StrFind,
    RtFn::StrRfind,
    RtFn::ListSlice,
    RtFn::Select,
    RtFn::DqLimit,
    RtFn::DqMaxlen,
    RtFn::DqPush,
    RtFn::DqPop,
    RtFn::DqExtend,
    RtFn::DqRotate,
    RtFn::DqTake,
    RtFn::DqContains,
    RtFn::DqSuffix,
    RtFn::MapNew,
    RtFn::MapFind,
    RtFn::MapFindPart,
    RtFn::MapMissing,
    RtFn::SortedMissing,
    RtFn::AssertText,
    RtFn::MapPush,
    RtFn::MapRemove,
    RtFn::MapLen,
    RtFn::MapAt,
    RtFn::MapCopy,
    RtFn::MapFree,
    RtFn::JsonParse,
    RtFn::JsonDump,
    RtFn::JsonErrorShow,
    RtFn::JsonPosition,
    RtFn::JsonParseValue,
    RtFn::JsonDumpValue,
    RtFn::CsvParse,
    RtFn::CsvDump,
    RtFn::CsvErrorShow,
    RtFn::WireRoundtrip,
    RtFn::Alloc,
    RtFn::AllocUninit,
    RtFn::HeapAlloc,
    RtFn::HeapRemap,
    RtFn::HeapFree,
    RtFn::HeapCopy,
    RtFn::HeapBind,
    RtFn::HeapUnbind,
    RtFn::HeapHost,
    RtFn::AbortBind,
    RtFn::LazySlot,
    RtFn::LazyWait,
    RtFn::LazyInit,
    RtFn::ClosureAlloc,
    RtFn::ClosureCopy,
    RtFn::StrFree,
    RtFn::ListFree,
    RtFn::EnvFree,
    RtFn::EnvTake,
    RtFn::ArenaNew,
    RtFn::ArenaAlloc,
    RtFn::ArenaFree,
    RtFn::ChanNew,
    RtFn::ChanSend,
    RtFn::ChanRecv,
    RtFn::ChanTrySend,
    RtFn::ChanTryRecv,
    RtFn::FutexWait,
    RtFn::Explore,
    RtFn::FutexNotify,
    RtFn::SelectWait,
    RtFn::ChanDrain,
    RtFn::ChanDrop,
    RtFn::ChanDropSender,
    RtFn::ChanClone,
    RtFn::ChanCloneSender,
    RtFn::ParBegin,
    RtFn::ParNext,
    RtFn::ParTaskEnd,
    RtFn::ParExitKind,
    RtFn::ParCancel,
    RtFn::ParEnd,
    RtFn::PoolBegin,
    RtFn::PoolRun,
    RtFn::PoolWait,
    RtFn::PoolFlag,
    RtFn::FreesAtExit,
    RtFn::PoolStop,
    RtFn::HoldBegin,
    RtFn::HoldEnd,
    RtFn::CostBegin,
    RtFn::CostEnd,
    RtFn::CostCount,
    RtFn::PropChoice,
    RtFn::PropTarget,
    RtFn::PropAssume,
    RtFn::ActorSpawn,
    RtFn::ActorTake,
    RtFn::ActorPut,
    RtFn::ActorLend,
    RtFn::ActorRetake,
    RtFn::ActorGive,
    RtFn::ActorSend,
    RtFn::ActorArg,
    RtFn::ActorRan,
    RtFn::ActorIdle,
    RtFn::ActorCrash,
    RtFn::ActorReason,
    RtFn::ActorReasonText,
    RtFn::ActorRestartNext,
    RtFn::ActorRestarted,
    RtFn::SupBegin,
    RtFn::SupEnd,
    RtFn::SimNew,
    RtFn::SimBegin,
    RtFn::ClusterNodes,
    RtFn::ClusterSelfNode,
    RtFn::ClusterPlace,
    RtFn::ClusterLeave,
    RtFn::ClusterReach,
    RtFn::ClusterFaultSend,
    RtFn::ClusterMonitor,
    RtFn::ClusterGroup,
    RtFn::GroupJoin,
    RtFn::GroupLeave,
    RtFn::GroupMembers,
    RtFn::SimCheck,
    RtFn::ClusterReplied,
    RtFn::ProcAmbient,
    RtFn::SimPct,
    RtFn::ClusterSendMismatch,
    RtFn::ClusterAdmit,
    RtFn::ClusterArrive,
    RtFn::SupEndTo,
    RtFn::DeadlineBegin,
    RtFn::ShieldBegin,
    RtFn::ShieldHit,
    RtFn::DeadlineEnd,
    RtFn::DeadlineEndTo,
    RtFn::ScopeCurrent,
    RtFn::ScopeDrain,
    RtFn::ScopeDraining,
    RtFn::FfiCall,
    RtFn::FfiCallF64,
    RtFn::FfiCallRecord,
    RtFn::FfiCode,
];

/// Symbol, address, parameter types and result type.
fn rt_fn(
    f: RtFn,
) -> (
    &'static str,
    *const u8,
    &'static [types::Type],
    Option<types::Type>,
) {
    use types::{F64, I8, I64};
    match f {
        RtFn::Print => (
            "yan_rt_print_str",
            abi::yan_rt_print_str as *const u8,
            &[I64],
            None,
        ),
        RtFn::Eprint => (
            "yan_rt_eprint_str",
            abi::yan_rt_eprint_str as *const u8,
            &[I64],
            None,
        ),
        RtFn::FailMain => (
            "yan_rt_fail_main",
            abi::yan_rt_fail_main as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::ReadLine => (
            "yan_rt_read_line",
            abi::yan_rt_read_line as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::ReadAll => (
            "yan_rt_read_all",
            abi::yan_rt_read_all as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::FsRead => (
            "yan_rt_fs_read_with",
            fshandler::yan_rt_fs_read_with as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::FsListDir => (
            "yan_rt_fs_list_dir_with",
            fshandler::yan_rt_fs_list_dir_with as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::FsReadOs => (
            "yan_rt_fs_read_os_with",
            fshandler::yan_rt_fs_read_os_with as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::FsReadDir => (
            "yan_rt_fs_read_dir_with",
            fshandler::yan_rt_fs_read_dir_with as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ZoneLookup => (
            "yan_rt_zone_lookup",
            envhandler::yan_rt_zone_lookup as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ZoneId => (
            "yan_rt_zone_id",
            envhandler::yan_rt_zone_id as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::EnvFake => (
            "yan_rt_env_fake",
            envhandler::yan_rt_env_fake as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::EnvOnly => (
            "yan_rt_env_only",
            envhandler::yan_rt_env_only as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::EnvArgs => (
            "yan_rt_env_args",
            envhandler::yan_rt_env_args as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::EnvVar => (
            "yan_rt_env_var",
            envhandler::yan_rt_env_var as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::EnvVars => (
            "yan_rt_env_vars",
            envhandler::yan_rt_env_vars as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::EnvZone => (
            "yan_rt_env_zone",
            envhandler::yan_rt_env_zone as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::Civil => (
            "yan_rt_civil",
            civil::yan_rt_civil as *const u8,
            &[I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::CivilOut => (
            "yan_rt_civil_out",
            civil::yan_rt_civil_out as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::CivilOutF => (
            "yan_rt_civil_out_f",
            civil::yan_rt_civil_out_f as *const u8,
            &[I64],
            Some(F64),
        ),
        RtFn::LogNew => (
            "yan_rt_log_new",
            loghandler::yan_rt_log_new as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::LogSpan => (
            "yan_rt_log_span",
            loghandler::yan_rt_log_span as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::LogEvent => (
            "yan_rt_log_event",
            loghandler::yan_rt_log_event as *const u8,
            &[I64, I64, I64, I64],
            None,
        ),
        RtFn::MetricsCounter => (
            "yan_rt_metrics_counter",
            metricshandler::yan_rt_metrics_counter as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::MetricsFloat => (
            "yan_rt_metrics_float",
            metricshandler::yan_rt_metrics_float as *const u8,
            &[I64, I64, I64, F64],
            Some(I64),
        ),
        RtFn::RecStart => (
            "yan_rt_rec_start",
            yan_rt::replay::yan_rt_rec_start as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RecThrough => (
            "yan_rt_rec_through",
            yan_rt::replay::yan_rt_rec_through as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::RecPart => (
            "yan_rt_rec_part",
            yan_rt::replay::yan_rt_rec_part as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::RecBuild => (
            "yan_rt_rec_build",
            yan_rt::replay::yan_rt_rec_build as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::ReplayNew => (
            "yan_rt_replay_new",
            yan_rt::replay::yan_rt_replay_new as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ReplayDiv => (
            "yan_rt_replay_div",
            yan_rt::replay::yan_rt_replay_div as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::HookArg => (
            "yan_rt_hook_arg",
            yan_rt::replay::yan_rt_hook_arg as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::HookBegin => (
            "yan_rt_hook_begin",
            yan_rt::replay::yan_rt_hook_begin as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::HookEnd => (
            "yan_rt_hook_end",
            yan_rt::replay::yan_rt_hook_end as *const u8,
            &[I64, I64, I64, I64, I64, I64],
            None,
        ),
        RtFn::HookEndF => (
            "yan_rt_hook_end_f",
            yan_rt::replay::yan_rt_hook_end_f as *const u8,
            &[I64, I64, I64, F64],
            None,
        ),
        RtFn::HookOut => (
            "yan_rt_hook_out",
            yan_rt::replay::yan_rt_hook_out as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::HookOutF => (
            "yan_rt_hook_out_f",
            yan_rt::replay::yan_rt_hook_out_f as *const u8,
            &[],
            Some(F64),
        ),
        RtFn::HookPick => (
            "yan_rt_hook_pick",
            yan_rt::replay::yan_rt_hook_pick as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::HookRefuse => (
            "yan_rt_hook_refuse",
            yan_rt::replay::yan_rt_hook_refuse as *const u8,
            &[I64, I64, I64, I64],
            None,
        ),
        RtFn::HookFill => (
            "yan_rt_hook_fill",
            yan_rt::replay::yan_rt_hook_fill as *const u8,
            &[I64],
            None,
        ),
        RtFn::HookPermute => (
            "yan_rt_hook_permute",
            yan_rt::replay::yan_rt_hook_permute as *const u8,
            &[I64],
            None,
        ),
        RtFn::SecretExpose => (
            "yan_rt_secret_expose",
            yan_rt::replay::yan_rt_secret_expose as *const u8,
            &[I64],
            None,
        ),
        RtFn::CryptoFill => (
            "yan_rt_crypto_fill",
            yan_rt::crypto_rand::yan_rt_crypto_fill as *const u8,
            &[I64],
            None,
        ),
        RtFn::CryptoBytes => (
            "yan_rt_crypto_bytes",
            yan_rt::crypto_rand::yan_rt_crypto_bytes as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RandNextOp => (
            "yan_rt_rand_next_op",
            abi::yan_rt_rand_next_op as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::FsFailedAt => (
            "yan_rt_fs_failed_at",
            fshandler::yan_rt_fs_failed_at as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::FsOnly => (
            "yan_rt_fs_only",
            fshandler::yan_rt_fs_only as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::FsSub => (
            "yan_rt_fs_sub",
            fshandler::yan_rt_fs_sub as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::FsFake => (
            "yan_rt_fs_fake",
            fshandler::yan_rt_fs_fake as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::FsReason => (
            "yan_rt_fs_reason",
            abi::yan_rt_fs_reason as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::Concat => (
            "yan_rt_concat",
            abi::yan_rt_concat as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ShowI64 => (
            "yan_rt_show_i64",
            abi::yan_rt_show_i64 as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ShowU64 => (
            "yan_rt_show_u64",
            abi::yan_rt_show_u64 as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ShowPtr => (
            "yan_rt_show_ptr",
            abi::yan_rt_show_ptr as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ShowF64 => (
            "yan_rt_show_f64",
            abi::yan_rt_show_f64 as *const u8,
            &[F64],
            Some(I64),
        ),
        RtFn::DivI64 => (
            "yan_rt_div_i64",
            abi::yan_rt_div_i64 as *const u8,
            &[I64, I64],
            Some(F64),
        ),
        RtFn::DivU64 => (
            "yan_rt_div_u64",
            abi::yan_rt_div_u64 as *const u8,
            &[I64, I64],
            Some(F64),
        ),
        RtFn::ShowBool => (
            "yan_rt_show_bool",
            abi::yan_rt_show_bool as *const u8,
            &[I8],
            Some(I64),
        ),
        RtFn::Repr => (
            "yan_rt_repr",
            abi::yan_rt_repr as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ShowFixed => (
            "yan_rt_show_fixed",
            abi::yan_rt_show_fixed as *const u8,
            &[F64, I64],
            Some(I64),
        ),
        RtFn::ShowFloat => (
            "yan_rt_show_float",
            abi::yan_rt_show_float as *const u8,
            &[F64, I64, I64],
            Some(I64),
        ),
        RtFn::StrRepeat => (
            "yan_rt_str_repeat",
            abi::yan_rt_str_repeat as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrEq => (
            "yan_rt_str_eq",
            abi::yan_rt_str_eq as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::FaultSim => (
            "yan_rt_fault_sim",
            yan_rt::fault::yan_rt_fault_sim as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::FaultNever => (
            "yan_rt_fault_never",
            yan_rt::fault::yan_rt_fault_never as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::FaultMaybe => (
            "yan_rt_fault_maybe",
            yan_rt::fault::yan_rt_fault_maybe as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::RandSeeded => (
            "yan_rt_rand_seeded",
            abi::yan_rt_rand_seeded as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::RandSeededAt => (
            "yan_rt_rand_seeded_at",
            abi::yan_rt_rand_seeded_at as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::RandState => (
            "yan_rt_rand_state",
            abi::yan_rt_rand_state as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RandRestore => (
            "yan_rt_rand_restore",
            abi::yan_rt_rand_restore as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RandSplit => (
            "yan_rt_rand_split",
            abi::yan_rt_rand_split as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::RandTake => (
            "yan_rt_rand_take",
            abi::yan_rt_rand_take as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RandBranch => (
            "yan_rt_rand_branch",
            abi::yan_rt_rand_branch as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::RandNext => (
            "yan_rt_rand_next",
            abi::yan_rt_rand_next as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RandF64 => (
            "yan_rt_rand_f64",
            abi::yan_rt_rand_f64 as *const u8,
            &[I64],
            Some(F64),
        ),
        RtFn::RandBelow => (
            "yan_rt_rand_below",
            abi::yan_rt_rand_below as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::GraphemeCount => (
            "yan_rt_grapheme_count",
            abi::yan_rt_grapheme_count as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::StrPartition => (
            "yan_rt_str_partition",
            abi::yan_rt_str_partition as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::CharCount => (
            "yan_rt_char_count",
            abi::yan_rt_char_count as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ByteLen => (
            "yan_rt_byte_len",
            abi::yan_rt_byte_len as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::IntOf => (
            "yan_rt_int_of",
            abi::yan_rt_int_of as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::FloatOf => (
            "yan_rt_float_of",
            abi::yan_rt_float_of as *const u8,
            &[I64],
            Some(F64),
        ),
        RtFn::TruncF64 => (
            "yan_rt_trunc_f64",
            abi::yan_rt_trunc_f64 as *const u8,
            &[F64],
            Some(I64),
        ),
        RtFn::RoundF64 => (
            "yan_rt_round_f64",
            abi::yan_rt_round_f64 as *const u8,
            &[F64],
            Some(I64),
        ),
        RtFn::IntToF64 => (
            "yan_rt_int_to_f64",
            abi::yan_rt_int_to_f64 as *const u8,
            &[I64],
            Some(F64),
        ),
        RtFn::AbsI64 => (
            "yan_rt_abs_i64",
            abi::yan_rt_abs_i64 as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::AbsF64 => (
            "yan_rt_abs_f64",
            abi::yan_rt_abs_f64 as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::Floor => (
            "yan_rt_floor",
            abi::yan_rt_floor as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::Ceil => (
            "yan_rt_ceil",
            abi::yan_rt_ceil as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::TruncF => (
            "yan_rt_trunc",
            abi::yan_rt_trunc as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::NextUp => (
            "yan_rt_next_up",
            abi::yan_rt_next_up as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::NextDown => (
            "yan_rt_next_down",
            abi::yan_rt_next_down as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::Fmod => (
            "yan_rt_fmod",
            abi::yan_rt_fmod as *const u8,
            &[F64, F64],
            Some(F64),
        ),
        RtFn::Pow => (
            "yan_rt_pow",
            abi::yan_rt_pow as *const u8,
            &[F64, F64],
            Some(F64),
        ),
        RtFn::Ldexp => (
            "yan_rt_ldexp",
            abi::yan_rt_ldexp as *const u8,
            &[F64, I64],
            Some(F64),
        ),
        RtFn::FrexpM => (
            "yan_rt_frexp_m",
            abi::yan_rt_frexp_m as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::FrexpE => (
            "yan_rt_frexp_e",
            abi::yan_rt_frexp_e as *const u8,
            &[F64],
            Some(I64),
        ),
        RtFn::RemquoQ => (
            "yan_rt_remquo_q",
            abi::yan_rt_remquo_q as *const u8,
            &[F64, F64],
            Some(I64),
        ),
        RtFn::StrPieceFrom => (
            "yan_rt_str_piece_from",
            abi::yan_rt_str_piece_from as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrPieceTo => (
            "yan_rt_str_piece_to",
            abi::yan_rt_str_piece_to as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrPiece => (
            "yan_rt_str_piece",
            abi::yan_rt_str_piece as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrSplit => (
            "yan_rt_str_split",
            abi::yan_rt_str_split as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrUpper => (
            "yan_rt_str_upper",
            abi::yan_rt_str_upper as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::StrLower => (
            "yan_rt_str_lower",
            abi::yan_rt_str_lower as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::StrStrip => (
            "yan_rt_str_strip",
            abi::yan_rt_str_strip as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::StrStarts => (
            "yan_rt_str_starts",
            abi::yan_rt_str_starts as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::StrEnds => (
            "yan_rt_str_ends",
            abi::yan_rt_str_ends as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::StrContains => (
            "yan_rt_str_contains",
            abi::yan_rt_str_contains as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::StrContainsChar => (
            "yan_rt_str_contains_char",
            abi::yan_rt_str_contains_char as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::StrReplace => (
            "yan_rt_str_replace",
            abi::yan_rt_str_replace as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrJoin => (
            "yan_rt_str_join",
            abi::yan_rt_str_join as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrSplitLines => (
            "yan_rt_str_splitlines",
            abi::yan_rt_str_splitlines as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesOfStr => (
            "yan_rt_bytes_of_str",
            bytes::yan_rt_bytes_of_str as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesFromStr => (
            "yan_rt_bytes_from_str",
            bytes::yan_rt_bytes_from_str as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesFromList => (
            "yan_rt_bytes_from_list",
            bytes::yan_rt_bytes_from_list as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesFree => (
            "yan_rt_bytes_free",
            bytes::yan_rt_bytes_free as *const u8,
            &[I64],
            None,
        ),
        RtFn::BytesCopy => (
            "yan_rt_bytes_copy",
            bytes::yan_rt_bytes_copy as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesSet => (
            "yan_rt_bytes_set",
            bytes::yan_rt_bytes_set as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::BytesPush => (
            "yan_rt_bytes_push",
            bytes::yan_rt_bytes_push as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::BytesExtend => (
            "yan_rt_bytes_extend",
            bytes::yan_rt_bytes_extend as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::BytesPop => (
            "yan_rt_bytes_pop",
            bytes::yan_rt_bytes_pop as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesClear => (
            "yan_rt_bytes_clear",
            bytes::yan_rt_bytes_clear as *const u8,
            &[I64],
            None,
        ),
        RtFn::BytesLen => (
            "yan_rt_bytes_len",
            bytes::yan_rt_bytes_len as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesData => (
            "yan_rt_bytes_data",
            bytes::yan_rt_bytes_data as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesConcat => (
            "yan_rt_bytes_concat",
            bytes::yan_rt_bytes_concat as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::BytesToList => (
            "yan_rt_bytes_to_list",
            bytes::yan_rt_bytes_to_list as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesStarts => (
            "yan_rt_bytes_starts_with",
            bytes::yan_rt_bytes_starts_with as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::BytesEnds => (
            "yan_rt_bytes_ends_with",
            bytes::yan_rt_bytes_ends_with as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::BytesHex => (
            "yan_rt_bytes_hex",
            bytes::yan_rt_bytes_hex as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesLossy => (
            "yan_rt_bytes_lossy",
            bytes::yan_rt_bytes_lossy as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BigFromInt => (
            "yan_rt_big_from_int",
            bigint::yan_rt_big_from_int as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BigBin => (
            "yan_rt_big_bin",
            bigint::yan_rt_big_bin as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::BigCmp => (
            "yan_rt_big_cmp",
            bigint::yan_rt_big_cmp as *const u8,
            &[I64, I64, I64],
            Some(I8),
        ),
        RtFn::BigShift => (
            "yan_rt_big_shift",
            bigint::yan_rt_big_shift as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::BigPow => (
            "yan_rt_big_pow",
            bigint::yan_rt_big_pow as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::BigNot => (
            "yan_rt_big_not",
            bigint::yan_rt_big_not as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BigBits => (
            "yan_rt_big_bits",
            bigint::yan_rt_big_bits as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::BigStr => (
            "yan_rt_big_str",
            bigint::yan_rt_big_str as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BigToF64 => (
            "yan_rt_big_to_f64",
            bigint::yan_rt_big_to_f64 as *const u8,
            &[I64],
            Some(F64),
        ),
        RtFn::BigToI64 => (
            "yan_rt_big_to_i64",
            bigint::yan_rt_big_to_i64 as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BigTruncF64 => (
            "yan_rt_big_trunc_f64",
            bigint::yan_rt_big_trunc_f64 as *const u8,
            &[F64],
            Some(I64),
        ),
        RtFn::TimeOp => (
            "yan_rt_time",
            timeabi::yan_rt_time as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::WideOp => (
            "yan_rt_wide",
            yan_rt::wide::yan_rt_wide as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::WideToF64 => (
            "yan_rt_wide_to_f64",
            yan_rt::wide::yan_rt_wide_to_f64 as *const u8,
            &[I64, I64, I64],
            Some(F64),
        ),
        RtFn::WideTruncF64 => (
            "yan_rt_wide_trunc_f64",
            yan_rt::wide::yan_rt_wide_trunc_f64 as *const u8,
            &[I64, F64],
            Some(I64),
        ),
        RtFn::WideConv => (
            "yan_rt_wide_conv",
            yan_rt::wide::yan_rt_wide_conv as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::TimeF64 => (
            "yan_rt_time_f64",
            timeabi::yan_rt_time_f64 as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(F64),
        ),
        RtFn::TimeShow => (
            "yan_rt_time_show",
            timeabi::yan_rt_time_show as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::BytesRepr => (
            "yan_rt_bytes_repr",
            bytes::yan_rt_bytes_repr as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::BytesIndex => (
            "yan_rt_bytes_index",
            bytes::yan_rt_bytes_index as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::BytesByte => (
            "yan_rt_bytes_byte",
            bytes::yan_rt_bytes_byte as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::BytesAt => (
            "yan_rt_bytes_at",
            bytes::yan_rt_bytes_at as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::BytesFind => (
            "yan_rt_bytes_find",
            bytes::yan_rt_bytes_find as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::PathNew => (
            "yan_rt_path_new",
            pathabi::yan_rt_path_new as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::PathOp => (
            "yan_rt_path_op",
            pathabi::yan_rt_path_op as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::PathWith => (
            "yan_rt_path_with",
            pathabi::yan_rt_path_with as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::PathJoin => (
            "yan_rt_path_join",
            pathabi::yan_rt_path_join as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::PathIsAbsolute => (
            "yan_rt_path_is_absolute",
            pathabi::yan_rt_path_is_absolute as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::PathStartsWith => (
            "yan_rt_path_starts_with",
            pathabi::yan_rt_path_starts_with as *const u8,
            &[I64, I64, I64],
            Some(I8),
        ),
        RtFn::PathRelativeTo => (
            "yan_rt_path_relative_to",
            pathabi::yan_rt_path_relative_to as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::PathParts => (
            "yan_rt_path_parts",
            pathabi::yan_rt_path_parts as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::PathWinPart => (
            "yan_rt_path_win_part",
            pathabi::yan_rt_path_win_part as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::PathToPosix => (
            "yan_rt_path_to_posix",
            pathabi::yan_rt_path_to_posix as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::WinPathEq => (
            "yan_rt_winpath_eq",
            pathabi::yan_rt_winpath_eq as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::CharStr => (
            "yan_rt_char_str",
            chars::yan_rt_char_str as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::StrChars => (
            "yan_rt_str_chars",
            chars::yan_rt_str_chars as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::CharAt => (
            "yan_rt_char_at",
            chars::yan_rt_char_at as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::CharPred => (
            "yan_rt_char_pred",
            chars::yan_rt_char_pred as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::StrPred => (
            "yan_rt_str_pred",
            chars::yan_rt_str_pred as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::StrCount => (
            "yan_rt_str_count",
            chars::yan_rt_str_count as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ChrCheck => (
            "yan_rt_chr_check",
            chars::yan_rt_chr_check as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RegexCheck => (
            "yan_rt_regex_check",
            regexabi::yan_rt_regex_check as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RegexEscape => (
            "yan_rt_regex_escape",
            regexabi::yan_rt_regex_escape as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RegexSplit => (
            "yan_rt_regex_split",
            regexabi::yan_rt_regex_split as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::RegexSub => (
            "yan_rt_regex_sub",
            regexabi::yan_rt_regex_sub as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::RegexFind => (
            "yan_rt_regex_find",
            regexabi::yan_rt_regex_find as *const u8,
            &[I64, I64, I64, I64],
            Some(I8),
        ),
        RtFn::RegexFindAll => (
            "yan_rt_regex_find_all",
            regexabi::yan_rt_regex_find_all as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::RegexGroupCount => (
            "yan_rt_regex_group_count",
            regexabi::yan_rt_regex_group_count as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::RegexNoGroup => (
            "yan_rt_regex_no_group",
            regexabi::yan_rt_regex_no_group as *const u8,
            &[I64],
            None,
        ),
        RtFn::BytesSlice => (
            "yan_rt_bytes_slice",
            bytes::yan_rt_bytes_slice as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::Utf8Check => (
            "yan_rt_utf8_check",
            bytes::yan_rt_utf8_check as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::HexCheck => (
            "yan_rt_hex_check",
            bytes::yan_rt_hex_check as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::HexDecode => (
            "yan_rt_hex_decode",
            bytes::yan_rt_hex_decode as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::Base64 => (
            "yan_rt_base64",
            bytes::yan_rt_base64 as *const u8,
            &[I64, I8, I8],
            Some(I64),
        ),
        RtFn::Base64Check => (
            "yan_rt_base64_check",
            bytes::yan_rt_base64_check as *const u8,
            &[I64, I8],
            Some(I64),
        ),
        RtFn::Base64Decode => (
            "yan_rt_base64_decode",
            bytes::yan_rt_base64_decode as *const u8,
            &[I64, I8],
            Some(I64),
        ),
        RtFn::EncodingErrorShow => (
            "yan_rt_encoding_error_show",
            bytes::yan_rt_encoding_error_show as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::KeyCmp => (
            "yan_rt_key_cmp",
            map::yan_rt_key_cmp as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ListRemove => (
            "yan_rt_list_remove",
            abi::yan_rt_list_remove as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::ListInsert => (
            "yan_rt_list_insert",
            abi::yan_rt_list_insert as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ListSliceExact => (
            "yan_rt_list_slice_exact",
            abi::yan_rt_list_slice_exact as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ParseInt => (
            "yan_rt_parse_int",
            abi::yan_rt_parse_int as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::ParseFloat => (
            "yan_rt_parse_float",
            abi::yan_rt_parse_float as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::Math1 => (
            "yan_rt_math1",
            abi::yan_rt_math1 as *const u8,
            &[I64, F64],
            Some(F64),
        ),
        RtFn::DotExact => (
            "yan_rt_dot_exact",
            abi::yan_rt_dot_exact as *const u8,
            &[I64, I64, I64],
            Some(F64),
        ),
        RtFn::SumF64 => (
            "yan_rt_sum_f64",
            abi::yan_rt_sum_f64 as *const u8,
            &[I64, I64],
            Some(F64),
        ),
        RtFn::Rounded => (
            "yan_rt_rounded",
            abi::yan_rt_rounded as *const u8,
            &[I64, I64, F64, F64, F64],
            Some(F64),
        ),
        RtFn::Math2 => (
            "yan_rt_math2",
            abi::yan_rt_math2 as *const u8,
            &[I64, F64, F64],
            Some(F64),
        ),
        RtFn::Pown => (
            "yan_rt_pown",
            abi::yan_rt_pown as *const u8,
            &[F64, I64],
            Some(F64),
        ),
        RtFn::Copysign => (
            "yan_rt_copysign",
            abi::yan_rt_copysign as *const u8,
            &[F64, F64],
            Some(F64),
        ),
        RtFn::FloatCmp => (
            "yan_rt_float_cmp",
            abi::yan_rt_float_cmp as *const u8,
            &[F64, F64],
            Some(I64),
        ),
        RtFn::StrCmp => (
            "yan_rt_str_cmp",
            abi::yan_rt_str_cmp as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::IsNan => (
            "yan_rt_is_nan",
            abi::yan_rt_is_nan as *const u8,
            &[F64],
            Some(I8),
        ),
        RtFn::IsInf => (
            "yan_rt_is_inf",
            abi::yan_rt_is_inf as *const u8,
            &[F64],
            Some(I8),
        ),
        RtFn::IsFinite => (
            "yan_rt_is_finite",
            abi::yan_rt_is_finite as *const u8,
            &[F64],
            Some(I8),
        ),
        RtFn::RoundEven => (
            "yan_rt_roundeven",
            abi::yan_rt_roundeven as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::RoundAway => (
            "yan_rt_round_away",
            abi::yan_rt_round_away as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::Sqrt => (
            "yan_rt_sqrt",
            abi::yan_rt_sqrt as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::Logb => (
            "yan_rt_logb",
            abi::yan_rt_logb as *const u8,
            &[F64],
            Some(F64),
        ),
        RtFn::FloatHex => (
            "yan_rt_float_hex",
            abi::yan_rt_float_hex as *const u8,
            &[F64],
            Some(I64),
        ),
        RtFn::ParseHexFloat => (
            "yan_rt_parse_hex_float",
            abi::yan_rt_parse_hex_float as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::F64ToBits => (
            "yan_rt_f64_to_bits",
            abi::yan_rt_f64_to_bits as *const u8,
            &[F64],
            Some(I64),
        ),
        RtFn::F64FromBits => (
            "yan_rt_f64_from_bits",
            abi::yan_rt_f64_from_bits as *const u8,
            &[I64],
            Some(F64),
        ),
        RtFn::ListNew => (
            "yan_rt_list_new",
            abi::yan_rt_list_new as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ListFilled => (
            "yan_rt_list_filled",
            abi::yan_rt_list_filled as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ListStoreAs => (
            "yan_rt_list_store_as",
            abi::yan_rt_list_store_as as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::ListReserve => (
            "yan_rt_list_reserve",
            abi::yan_rt_list_reserve as *const u8,
            &[I64, I64],
            Some(I8),
        ),
        RtFn::ListPush => (
            "yan_rt_list_push",
            abi::yan_rt_list_push as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ListLen => (
            "yan_rt_list_len",
            abi::yan_rt_list_len as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ListData => (
            "yan_rt_list_data",
            abi::yan_rt_list_data as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ListAt => (
            "yan_rt_list_at",
            abi::yan_rt_list_at as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::HeapUp => (
            "yan_rt_heap_up",
            pq::yan_rt_heap_up as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::KeyEq => (
            "yan_rt_key_eq",
            map::yan_rt_key_eq as *const u8,
            &[I64, I64, I64],
            Some(I8),
        ),
        RtFn::HeapFix => (
            "yan_rt_heap_fix",
            pq::yan_rt_heap_fix as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::HeapPop => (
            "yan_rt_heap_pop",
            pq::yan_rt_heap_pop as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::HeapPushPop => (
            "yan_rt_heap_pushpop",
            pq::yan_rt_heap_pushpop as *const u8,
            &[I64, I64, I64, I64],
            None,
        ),
        RtFn::HeapSort => (
            "yan_rt_heap_sort",
            pq::yan_rt_heap_sort as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::StrSlice => (
            "yan_rt_str_slice",
            slice::yan_rt_str_slice as *const u8,
            &[I64, I64, I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrViewCount => (
            "yan_rt_str_view_count",
            strview::yan_rt_str_view_count as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrViewByte => (
            "yan_rt_str_view_byte",
            strview::yan_rt_str_view_byte as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrViewCopy => (
            "yan_rt_str_view_copy",
            strview::yan_rt_str_view_copy as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrOfC => (
            "yan_rt_str_of_c",
            profile::yan_rt_str_of_c as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrToC => (
            "yan_rt_str_to_c",
            profile::yan_rt_str_to_c as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ListLend => (
            "yan_rt_list_lend",
            profile::yan_rt_list_lend as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::WorldHandler => (
            "yan_rt_world_handler",
            world::yan_rt_world_handler as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrIndexAtByte => (
            "yan_rt_str_index_at_byte",
            strindex::yan_rt_str_index_at_byte as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrIndexAtChar => (
            "yan_rt_str_index_at_char",
            strindex::yan_rt_str_index_at_char as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrAfter => (
            "yan_rt_str_after",
            strindex::yan_rt_str_after as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrBefore => (
            "yan_rt_str_before",
            strindex::yan_rt_str_before as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrBytes => (
            "yan_rt_str_bytes",
            strindex::yan_rt_str_bytes as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrCharAtIndex => (
            "yan_rt_str_char_at_index",
            strindex::yan_rt_str_char_at_index as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::StrViewBytes => (
            "yan_rt_str_view_bytes",
            strindex::yan_rt_str_view_bytes as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrFind => (
            "yan_rt_str_find",
            strindex::yan_rt_str_find as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::StrRfind => (
            "yan_rt_str_rfind",
            strindex::yan_rt_str_rfind as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ListSlice => (
            "yan_rt_list_slice",
            slice::yan_rt_list_slice as *const u8,
            &[I64, I64, I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::Select => (
            "yan_rt_select",
            select::yan_rt_select as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::DqLimit => (
            "yan_rt_dq_limit",
            dq::yan_rt_dq_limit as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::DqMaxlen => (
            "yan_rt_dq_maxlen",
            dq::yan_rt_dq_maxlen as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::DqPush => (
            "yan_rt_dq_push",
            dq::yan_rt_dq_push as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::DqPop => (
            "yan_rt_dq_pop",
            dq::yan_rt_dq_pop as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::DqExtend => (
            "yan_rt_dq_extend",
            dq::yan_rt_dq_extend as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::DqRotate => (
            "yan_rt_dq_rotate",
            dq::yan_rt_dq_rotate as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::DqTake => (
            "yan_rt_dq_take",
            dq::yan_rt_dq_take as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::DqContains => (
            "yan_rt_dq_contains",
            dq::yan_rt_dq_contains as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::DqSuffix => (
            "yan_rt_dq_suffix",
            dq::yan_rt_dq_suffix as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::MapNew => (
            "yan_rt_map_new",
            map::yan_rt_map_new as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::MapFind => (
            "yan_rt_map_find",
            map::yan_rt_map_find as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::MapFindPart => (
            "yan_rt_map_find_part",
            map::yan_rt_map_find_part as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::MapMissing => (
            "yan_rt_map_missing",
            map::yan_rt_map_missing as *const u8,
            &[I64, I64, I64, I64, I64],
            None,
        ),
        RtFn::AssertText => (
            "yan_rt_assert_text",
            abi::yan_rt_assert_text as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::SortedMissing => (
            "yan_rt_sorted_missing",
            map::yan_rt_sorted_missing as *const u8,
            &[I64, I64, I64, I64, I64],
            None,
        ),
        RtFn::MapPush => (
            "yan_rt_map_push",
            map::yan_rt_map_push as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::MapRemove => (
            "yan_rt_map_remove",
            map::yan_rt_map_remove as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::MapLen => (
            "yan_rt_map_len",
            map::yan_rt_map_len as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::MapAt => (
            "yan_rt_map_at",
            map::yan_rt_map_at as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::MapCopy => (
            "yan_rt_map_copy",
            map::yan_rt_map_copy as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::MapFree => (
            "yan_rt_map_free",
            map::yan_rt_map_free as *const u8,
            &[I64],
            None,
        ),
        RtFn::JsonParse => (
            "yan_rt_json_parse",
            abi::yan_rt_json_parse as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::JsonDump => (
            "yan_rt_json_dump",
            abi::yan_rt_json_dump as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::JsonParseValue => (
            "yan_rt_json_parse_value",
            abi::yan_rt_json_parse_value as *const u8,
            &[I64, I64, I64, I64],
            None,
        ),
        RtFn::JsonDumpValue => (
            "yan_rt_json_dump_value",
            abi::yan_rt_json_dump_value as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::CsvParse => (
            "yan_rt_csv_parse",
            abi::yan_rt_csv_parse as *const u8,
            &[I64, I64, I64, I64],
            None,
        ),
        RtFn::CsvDump => (
            "yan_rt_csv_dump",
            abi::yan_rt_csv_dump as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::WireRoundtrip => (
            "yan_rt_wire_roundtrip",
            abi::yan_rt_wire_roundtrip as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::CsvErrorShow => (
            "yan_rt_csv_error_show",
            abi::yan_rt_csv_error_show as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::JsonPosition => (
            "yan_rt_json_position",
            abi::yan_rt_json_position as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::JsonErrorShow => (
            "yan_rt_json_error_show",
            abi::yan_rt_json_error_show as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::Alloc | RtFn::AllocUninit => (
            "yan_rt_alloc",
            abi::yan_rt_alloc as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::HeapAlloc => (
            "yan_rt_heap_alloc",
            yan_rt::heap::yan_rt_heap_alloc as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::HeapRemap => (
            "yan_rt_heap_remap",
            yan_rt::heap::yan_rt_heap_remap as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::HeapFree => (
            "yan_rt_heap_free",
            yan_rt::heap::yan_rt_heap_free as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::HeapCopy => (
            "yan_rt_heap_copy",
            yan_rt::heap::yan_rt_heap_copy as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::HeapBind => (
            "yan_rt_heap_bind",
            yan_rt::bound::yan_rt_heap_bind as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::HeapUnbind => (
            "yan_rt_heap_unbind",
            yan_rt::bound::yan_rt_heap_unbind as *const u8,
            &[],
            None,
        ),
        RtFn::HeapHost => (
            "yan_rt_heap_host",
            yan_rt::bound::yan_rt_heap_host as *const u8,
            &[I64],
            None,
        ),
        RtFn::AbortBind => (
            "yan_rt_abort_bind",
            yan_rt::abort::yan_rt_abort_bind as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::LazySlot => (
            "yan_rt_lazy_slot",
            yan_rt::lazy::yan_rt_lazy_slot as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::LazyWait => (
            "yan_rt_lazy_wait",
            yan_rt::lazy::yan_rt_lazy_wait as *const u8,
            &[I64],
            None,
        ),
        RtFn::LazyInit => (
            "yan_rt_lazy_init",
            yan_rt::lazy::yan_rt_lazy_init as *const u8,
            &[I64],
            None,
        ),
        RtFn::ClosureAlloc => (
            "yan_rt_closure_alloc",
            abi::yan_rt_closure_alloc as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ClosureCopy => (
            "yan_rt_closure_copy",
            abi::yan_rt_closure_copy as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::StrFree => (
            "yan_rt_str_free",
            abi::yan_rt_str_free as *const u8,
            &[I64],
            None,
        ),
        RtFn::ListFree => (
            "yan_rt_list_free",
            abi::yan_rt_list_free as *const u8,
            &[I64],
            None,
        ),
        RtFn::ArenaNew => (
            "yan_rt_arena_new",
            yan_rt::arena::yan_rt_arena_new as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::ArenaAlloc => (
            "yan_rt_arena_alloc",
            yan_rt::arena::yan_rt_arena_alloc as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ArenaFree => (
            "yan_rt_arena_free",
            yan_rt::arena::yan_rt_arena_free as *const u8,
            &[I64],
            None,
        ),
        RtFn::EnvFree => (
            "yan_rt_free_env",
            abi::yan_rt_free_env as *const u8,
            &[I64],
            None,
        ),
        RtFn::EnvTake => (
            "yan_rt_env_take",
            abi::yan_rt_env_take as *const u8,
            &[I64],
            None,
        ),
        RtFn::ListReverse => (
            "yan_rt_list_reverse",
            abi::yan_rt_list_reverse as *const u8,
            &[I64],
            None,
        ),
        RtFn::ListCopy => (
            "yan_rt_list_copy",
            abi::yan_rt_list_copy as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ListRepeat => (
            "yan_rt_list_repeat",
            abi::yan_rt_list_repeat as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ChanNew => (
            "yan_rt_chan_new",
            chan::yan_rt_chan_new as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ChanSend => (
            "yan_rt_chan_send",
            chan::yan_rt_chan_send as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ChanRecv => (
            "yan_rt_chan_recv",
            chan::yan_rt_chan_recv as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ChanTrySend => (
            "yan_rt_chan_try_send",
            chan::yan_rt_chan_try_send as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ChanTryRecv => (
            "yan_rt_chan_try_recv",
            chan::yan_rt_chan_try_recv as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::FutexWait => (
            "yan_rt_futex_wait",
            futex::yan_rt_futex_wait as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::Explore => (
            "yan_rt_explore",
            yan_rt::explore::yan_rt_explore as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::FutexNotify => (
            "yan_rt_futex_notify",
            futex::yan_rt_futex_notify as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::SelectWait => (
            "yan_rt_select_wait",
            chan::yan_rt_select_wait as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ChanDrain => (
            "yan_rt_chan_drain",
            chan::yan_rt_chan_drain as *const u8,
            &[I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ChanDrop => (
            "yan_rt_chan_drop",
            chan::yan_rt_chan_drop as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::ChanDropSender => (
            "yan_rt_chan_drop_sender",
            chan::yan_rt_chan_drop_sender as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::ChanCloneSender => (
            "yan_rt_chan_clone_sender",
            chan::yan_rt_chan_clone_sender as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ChanClone => (
            "yan_rt_chan_clone",
            chan::yan_rt_chan_clone as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ParBegin => (
            "yan_rt_par_begin",
            sched::yan_rt_par_begin as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ParNext => (
            "yan_rt_par_next",
            sched::yan_rt_par_next as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ParTaskEnd => (
            "yan_rt_par_task_end",
            sched::yan_rt_par_task_end as *const u8,
            &[I64],
            None,
        ),
        RtFn::ParExitKind => (
            "yan_rt_par_exit_kind",
            sched::yan_rt_par_exit_kind as *const u8,
            &[I64],
            None,
        ),
        RtFn::ParCancel => (
            "yan_rt_par_cancel",
            sched::yan_rt_par_cancel as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ParEnd => (
            "yan_rt_par_end",
            sched::yan_rt_par_end as *const u8,
            &[I64],
            None,
        ),
        RtFn::PoolBegin => (
            "yan_rt_pool_begin",
            pool::yan_rt_pool_begin as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::PoolRun => (
            "yan_rt_pool_run",
            pool::yan_rt_pool_run as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::PoolWait => (
            "yan_rt_pool_wait",
            pool::yan_rt_pool_wait as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::PoolFlag => (
            "yan_rt_pool_flag",
            pool::yan_rt_pool_flag as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::FreesAtExit => (
            "yan_rt_frees_at_exit",
            yan_rt::heap::yan_rt_frees_at_exit as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::PoolStop => (
            "yan_rt_pool_stop",
            pool::yan_rt_pool_stop as *const u8,
            &[],
            None,
        ),
        RtFn::HoldBegin => (
            "yan_rt_hold_begin",
            held::yan_rt_hold_begin as *const u8,
            &[],
            None,
        ),
        RtFn::HoldEnd => (
            "yan_rt_hold_end",
            held::yan_rt_hold_end as *const u8,
            &[],
            None,
        ),
        RtFn::ActorSpawn => (
            "yan_rt_actor_spawn",
            actor::yan_rt_actor_spawn as *const u8,
            &[I64, I64, I64, I64, I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ActorTake => (
            "yan_rt_actor_take",
            actor::yan_rt_actor_take as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ActorPut => (
            "yan_rt_actor_put",
            actor::yan_rt_actor_put as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::ActorLend => (
            "yan_rt_actor_lend",
            actor::yan_rt_actor_lend as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ActorRetake => (
            "yan_rt_actor_retake",
            actor::yan_rt_actor_retake as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ActorGive => (
            "yan_rt_actor_give",
            actor::yan_rt_actor_give as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ActorSend => (
            "yan_rt_actor_send",
            actor::yan_rt_actor_send as *const u8,
            &[I64, I64, I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::ActorArg => (
            "yan_rt_actor_arg",
            actor::yan_rt_actor_arg as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ActorRan => (
            "yan_rt_actor_ran",
            actor::yan_rt_actor_ran as *const u8,
            &[],
            None,
        ),
        RtFn::ActorIdle => (
            "yan_rt_actor_idle",
            actor::yan_rt_actor_idle as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::ActorCrash => (
            "yan_rt_actor_crash",
            actor::yan_rt_actor_crash as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::ActorReason => (
            "yan_rt_actor_reason",
            actor::yan_rt_actor_reason as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ActorReasonText => (
            "yan_rt_actor_reason_text",
            actor::yan_rt_actor_reason_text as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ActorRestartNext => (
            "yan_rt_actor_restart_next",
            actor::yan_rt_actor_restart_next as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::ActorRestarted => (
            "yan_rt_actor_restarted",
            actor::yan_rt_actor_restarted as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::SupBegin => (
            "yan_rt_sup_begin",
            actor::yan_rt_sup_begin as *const u8,
            &[I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::SupEnd => (
            "yan_rt_sup_end",
            actor::yan_rt_sup_end as *const u8,
            &[],
            None,
        ),
        RtFn::SimNew => (
            "yan_rt_sim_new",
            cluster::yan_rt_sim_new as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::SimBegin => (
            "yan_rt_sim_begin",
            cluster::yan_rt_sim_begin as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::ClusterNodes => (
            "yan_rt_cluster_nodes",
            cluster::yan_rt_cluster_nodes as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::ClusterSelfNode => (
            "yan_rt_cluster_self_node",
            cluster::yan_rt_cluster_self_node as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::ClusterPlace => (
            "yan_rt_cluster_place",
            cluster::yan_rt_cluster_place as *const u8,
            &[I64],
            None,
        ),
        RtFn::ClusterLeave => (
            "yan_rt_cluster_leave",
            cluster::yan_rt_cluster_leave as *const u8,
            &[],
            None,
        ),
        RtFn::ClusterReach => (
            "yan_rt_cluster_reach",
            cluster::yan_rt_cluster_reach as *const u8,
            &[I64],
            None,
        ),
        RtFn::SimPct => (
            "yan_rt_sim_pct",
            sched::yan_rt_sim_pct as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::ProcAmbient => (
            "yan_rt_proc_ambient",
            envhandler::yan_rt_proc_ambient as *const u8,
            &[],
            None,
        ),
        RtFn::ClusterReplied => (
            "yan_rt_cluster_replied",
            cluster::yan_rt_cluster_replied as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::SimCheck => (
            "yan_rt_sim_check",
            cluster::yan_rt_sim_check as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::ClusterMonitor => (
            "yan_rt_cluster_monitor",
            cluster::yan_rt_cluster_monitor as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::ClusterGroup => (
            "yan_rt_cluster_group",
            cluster::yan_rt_cluster_group as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::GroupJoin => (
            "yan_rt_group_join",
            cluster::yan_rt_group_join as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::GroupLeave => (
            "yan_rt_group_leave",
            cluster::yan_rt_group_leave as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::GroupMembers => (
            "yan_rt_group_members",
            cluster::yan_rt_group_members as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::ClusterFaultSend => (
            "yan_rt_cluster_fault_send",
            cluster::yan_rt_cluster_fault_send as *const u8,
            &[I64],
            None,
        ),
        RtFn::ClusterSendMismatch => (
            "yan_rt_cluster_send_mismatch",
            cluster::yan_rt_cluster_send_mismatch as *const u8,
            &[I64],
            None,
        ),
        RtFn::ClusterAdmit => (
            "yan_rt_cluster_admit",
            cluster::yan_rt_cluster_admit as *const u8,
            &[I64],
            None,
        ),
        RtFn::ClusterArrive => (
            "yan_rt_cluster_arrive",
            cluster::yan_rt_cluster_arrive as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::FfiCall => (
            "yan_rt_ffi_call",
            ffi::yan_rt_ffi_call as *const u8,
            &[
                I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, F64, F64, F64, F64, F64,
                F64, F64, F64,
            ],
            Some(I64),
        ),
        RtFn::FfiCallF64 => (
            "yan_rt_ffi_call_f64",
            ffi::yan_rt_ffi_call_f64 as *const u8,
            &[
                I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, I64, F64, F64, F64, F64, F64,
                F64, F64, F64,
            ],
            Some(F64),
        ),
        RtFn::FfiCallRecord => (
            "yan_rt_ffi_call_record",
            ffi::record::yan_rt_ffi_call_record as *const u8,
            &[I64, I64, I64, I64, I64, I64],
            Some(I64),
        ),
        RtFn::FfiCode => (
            "yan_rt_ffi_code",
            ffi::yan_rt_ffi_code as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::SupEndTo => (
            "yan_rt_sup_end_to",
            actor::yan_rt_sup_end_to as *const u8,
            &[I64],
            None,
        ),
        RtFn::DeadlineBegin => (
            "yan_rt_deadline_begin",
            deadline::yan_rt_deadline_begin as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ShieldBegin => (
            "yan_rt_shield_begin",
            deadline::yan_rt_shield_begin as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::ShieldHit => (
            "yan_rt_shield_hit",
            deadline::yan_rt_shield_hit as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::DeadlineEnd => (
            "yan_rt_deadline_end",
            deadline::yan_rt_deadline_end as *const u8,
            &[],
            None,
        ),
        RtFn::ScopeCurrent => (
            "yan_rt_scope_current",
            yan_rt::scope::yan_rt_scope_current as *const u8,
            &[],
            Some(I64),
        ),
        RtFn::ScopeDrain => (
            "yan_rt_scope_drain",
            yan_rt::scope::yan_rt_scope_drain as *const u8,
            &[I64, I64, I64],
            None,
        ),
        RtFn::ScopeDraining => (
            "yan_rt_scope_draining",
            yan_rt::scope::yan_rt_scope_draining as *const u8,
            &[I64],
            Some(I64),
        ),
        RtFn::DeadlineEndTo => (
            "yan_rt_deadline_end_to",
            deadline::yan_rt_deadline_end_to as *const u8,
            &[I64],
            None,
        ),
        RtFn::CostBegin => (
            "yan_rt_cost_begin",
            abi::yan_rt_cost_begin as *const u8,
            &[I64, I64, I64],
            Some(I64),
        ),
        RtFn::CostEnd => (
            "yan_rt_cost_end",
            abi::yan_rt_cost_end as *const u8,
            &[I64],
            None,
        ),
        RtFn::CostCount => (
            "yan_rt_cost_count",
            abi::yan_rt_cost_count as *const u8,
            &[I64, I64],
            None,
        ),
        RtFn::PropChoice => (
            "yan_rt_prop_choice",
            abi::yan_rt_prop_choice as *const u8,
            &[I64, I64],
            Some(I64),
        ),
        RtFn::PropTarget => (
            "yan_rt_prop_target",
            abi::yan_rt_prop_target as *const u8,
            &[F64],
            None,
        ),
        RtFn::PropAssume => (
            "yan_rt_prop_assume",
            abi::yan_rt_prop_assume as *const u8,
            &[I8],
            None,
        ),
    }
}

struct Rt {
    pool_workers: bool,
    /// In the order of [`RT`].
    fns: Vec<FuncRef>,
    panic: [FuncRef; 3],
    arms: Option<GlobalValue>,
    ptr: types::Type,
}

struct Gen<'a, 'b> {
    b: &'a mut FunctionBuilder<'b>,
    f: &'a Func,
    program: &'a Program,
    /// The return area pointer, when this function's results do not fit in registers.
    ret_area: Option<Value>,
    vars: Vec<Option<Variable>>,
    /// The stack slot and cell of each local in a [`Func::pinned`] value.
    pins: Vec<Option<(StackSlot, yan_mir::Cell)>>,
    /// Locals whose NaN canonicalization waits for a read that sees the bits ([`nan::deferred`]).
    deferred: Vec<bool>,
    blocks: Vec<CBlock>,
    calls: Calls,
    /// The C-ABI entry of each function an [`Operand::CFunc`] names.
    c_entries: Vec<Option<FuncRef>>,
    rt: Rt,
    strings: Strs<'a>,
    /// One panic block per kind.
    kinds: HashMap<&'static str, CBlock>,
}

impl Gen<'_, '_> {
    fn func(mut self) {
        self.blocks = self
            .f
            .blocks
            .iter()
            .map(|_| self.b.create_block())
            .collect();
        let entry = self.blocks[0];
        self.b.append_block_params_for_function_params(entry);
        self.vars = self
            .f
            .locals
            .iter()
            .map(|t| clif(*t).map(|t| self.b.declare_var(t)))
            .collect();
        self.pins = vec![None; self.f.locals.len()];
        self.deferred = nan::deferred(self.f);
        for group in &self.f.pinned {
            let slot = self.b.create_sized_stack_slot(StackSlotData::new(
                StackSlotKind::ExplicitSlot,
                group.size,
                3,
            ));
            for (l, at) in &group.slots {
                self.pins[*l as usize] = Some((slot, *at));
            }
        }
        self.b.switch_to_block(entry);
        let params = self.b.block_params(entry).to_vec();
        let mut it = params.into_iter();
        if returns_by_area(&self.f.ret) {
            self.ret_area = it.next();
        }
        for l in 0..self.f.params as usize {
            if self.vars[l].is_some() {
                let p = it.next().expect("one block param per non-Unit parameter");
                self.set(Some(l as u32), Some(p));
            }
        }
        for (i, blk) in self.f.blocks.iter().enumerate() {
            if i > 0 {
                self.b.switch_to_block(self.blocks[i]);
            }
            for (inst, line) in blk.insts.iter().zip(&blk.lines) {
                self.b.set_srcloc(SourceLoc::new(*line));
                self.inst(inst);
            }
            self.term(&blk.term);
            self.b.set_srcloc(SourceLoc::default());
        }
        let kinds: Vec<(&'static str, CBlock)> = self.kinds.drain().collect();
        for (kind, blk) in kinds {
            self.b.switch_to_block(blk);
            self.call_panic(kind);
        }
        self.b.seal_all_blocks();
    }

    fn call_panic(&mut self, kind: &'static str) {
        let (ptr, len) = self.kind_str(kind);
        self.b.ins().call(self.rt.panic[0], &[ptr, len]);
        self.b.ins().trap(TrapCode::unwrap_user(1));
    }

    /// A panic of `kind` with `fields` (R796) and, when `msg` is given, that `Str` as its message.
    fn call_panic_fields(
        &mut self,
        kind: &'static str,
        fields: &[(Operand, Operand)],
        msg: Option<&Operand>,
    ) {
        let (ptr, len) = self.kind_str(kind);
        let n = self.b.ins().iconst(types::I64, fields.len() as i64);
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            (fields.len() * 24).max(8) as u32,
            3,
        ));
        for (i, (name, val)) in fields.iter().enumerate() {
            let tag = match val {
                Operand::Local(l) => match self.f.locals[*l as usize] {
                    Ty::Int(t) => i64::from(!t.signed),
                    Ty::F64 => 2,
                    _ => 3,
                },
                Operand::F64(_) => 2,
                Operand::Bool(_) => 3,
                Operand::Str(_) => 4,
                _ => 0,
            };
            let name = self.val(name).expect("a name is a Str");
            let v = self.val(val).expect("a scalar field");
            let v = match self.b.func.dfg.value_type(v) {
                types::F64 => self.b.ins().bitcast(types::I64, MemFlagsData::new(), v),
                types::I64 => v,
                _ => self.b.ins().uextend(types::I64, v),
            };
            let tag = self.b.ins().iconst(types::I64, tag);
            for (j, w) in [name, tag, v].into_iter().enumerate() {
                let at = self
                    .b
                    .ins()
                    .stack_addr(self.rt.ptr, slot, (i * 24 + j * 8) as i32);
                self.b.ins().store(MemFlagsData::trusted(), w, at, 0);
            }
        }
        let rec = self.b.ins().stack_addr(self.rt.ptr, slot, 0);
        let msg = match msg {
            Some(m) => self.val(m).expect("a message is a Str"),
            None => self.b.ins().iconst(self.rt.ptr, 0),
        };
        self.b
            .ins()
            .call(self.rt.panic[2], &[ptr, len, n, rec, msg]);
        self.b.ins().trap(TrapCode::unwrap_user(1));
    }

    /// The kind's bytes as pointer and length.
    fn kind_str(&mut self, kind: &'static str) -> (Value, Value) {
        let ptr = match &self.strings {
            Strs::Addr(_) => self.b.ins().iconst(self.rt.ptr, kind.as_ptr() as i64),
            Strs::Slots { kinds, .. } => {
                let gv = kinds[kind];
                self.b.ins().symbol_value(self.rt.ptr, gv)
            }
        };
        let len = self.b.ins().iconst(self.rt.ptr, kind.len() as i64);
        (ptr, len)
    }

    /// Like [`Self::guard`], but the panic carries the integer type and operands (R796).
    fn guard_ops(&mut self, ok: Value, kind: &'static str, t: IntTy, x: Value, y: Value) {
        let bad = self.b.create_block();
        let next = self.b.create_block();
        self.b.ins().brif(ok, next, &[], bad, &[]);
        self.b.switch_to_block(bad);
        let (ptr, len) = self.kind_str(kind);
        let bits = self.b.ins().iconst(types::I64, i64::from(t.bits));
        let signed = self.b.ins().iconst(types::I64, i64::from(t.signed));
        self.b
            .ins()
            .call(self.rt.panic[1], &[ptr, len, bits, signed, x, y]);
        self.b.ins().trap(TrapCode::unwrap_user(1));
        self.b.switch_to_block(next);
    }

    fn panic_block(&mut self, kind: &'static str) -> CBlock {
        let b = &mut *self.b;
        *self.kinds.entry(kind).or_insert_with(|| b.create_block())
    }

    /// Continue only when `ok` is true, else panic with `kind`.
    fn guard(&mut self, ok: Value, kind: &'static str) {
        let bad = self.panic_block(kind);
        let next = self.b.create_block();
        self.b.ins().brif(ok, next, &[], bad, &[]);
        self.b.switch_to_block(next);
    }

    /// `o`'s value, a [`deferred`](nan::deferred) local's NaN made canonical.
    fn val(&mut self, o: &Operand) -> Option<Value> {
        let v = self.raw(o)?;
        Some(match o {
            Operand::Local(l) if self.deferred[*l as usize] => nan::canonical(self.b, v),
            _ => v,
        })
    }

    /// `o`'s value with any NaN as it is, for a read that cannot see a NaN's bits.
    fn raw(&mut self, o: &Operand) -> Option<Value> {
        Some(match o {
            Operand::Local(l) => {
                let v = self.vars[*l as usize]?;
                if let Some((slot, at)) = self.pins[*l as usize] {
                    let t = self.f.locals[*l as usize];
                    let p = self.b.ins().stack_addr(types::I64, slot, 0);
                    self.load_cell(t, clif(t).expect("a variable has a type"), p, at)
                } else {
                    self.b.use_var(v)
                }
            }
            Operand::Int(i) => self.b.ins().iconst(types::I64, *i as i64),
            Operand::F64(x) => self.b.ins().f64const(*x),
            Operand::Bool(x) => self.b.ins().iconst(types::I8, i64::from(*x)),
            Operand::Unit => return None,
            Operand::Str(s) => match &self.strings {
                Strs::Addr(a) => {
                    let addr = a[*s as usize];
                    self.b.ins().iconst(types::I64, addr)
                }
                Strs::Slots { lits, .. } => {
                    let gv = lits[*s as usize];
                    let slot = self.b.ins().symbol_value(types::I64, gv);
                    self.b
                        .ins()
                        .load(types::I64, MemFlagsData::trusted(), slot, 0)
                }
            },
            Operand::Func(f) => match &self.calls {
                Calls::Direct(fs) => self.b.ins().func_addr(types::I64, fs[*f as usize]),
                Calls::Table { table, sigs } => self.slot(*table, sigs.len() as u32 + *f),
            },
            Operand::CFunc(f) => {
                let entry = self.c_entries[*f as usize].expect("declared for each CFunc");
                self.b.ins().func_addr(types::I64, entry)
            }
        })
    }

    /// Function `f`'s current code address in the jump table at `table`.
    fn slot(&mut self, table: i64, f: u32) -> Value {
        let base = self.b.ins().iconst(types::I64, table);
        self.b
            .ins()
            .load(types::I64, MemFlagsData::trusted(), base, f as i32 * 8)
    }

    fn vals(&mut self, os: &[Operand]) -> Vec<Value> {
        os.iter().filter_map(|o| self.val(o)).collect()
    }

    fn set(&mut self, dst: Option<u32>, v: Option<Value>) {
        if let (Some(d), Some(v)) = (dst, v)
            && let Some(var) = self.vars[d as usize]
        {
            if let Some((slot, at)) = self.pins[d as usize] {
                let p = self.b.ins().stack_addr(types::I64, slot, 0);
                self.store_cell(v, p, at);
            } else {
                self.b.def_var(var, v);
            }
        }
    }

    fn inst(&mut self, i: &Inst) {
        match i {
            Inst::Copy { dst, src } => {
                let v = if self.deferred[*dst as usize] {
                    self.raw(src)
                } else {
                    self.val(src)
                };
                self.set(Some(*dst), v);
            }
            Inst::Call { dst, func, args } => {
                let mut args = self.vals(args);
                let ret = &self.program.funcs[*func as usize].ret;
                let area = self.alloc_area(ret);
                args.splice(0..0, area.map(|(a, _)| a));
                let c = match &self.calls {
                    Calls::Direct(fs) => self.b.ins().call(fs[*func as usize], &args),
                    Calls::Table { table, sigs } => {
                        let sig = sigs[*func as usize];
                        let code = self.slot(*table, *func);
                        self.b.ins().call_indirect(sig, code, &args)
                    }
                };
                let rs = self.results(c, area, ret);
                // Unit slots have neither a variable nor a result.
                let ds = dst.iter().filter(|d| self.vars[**d as usize].is_some());
                for (d, r) in ds.copied().collect::<Vec<_>>().into_iter().zip(rs) {
                    self.set(Some(d), Some(r));
                }
            }
            Inst::CallIndirect {
                dst,
                code,
                args,
                params,
                ret,
            } => {
                let mut sig = Signature::new(CallConv::Tail);
                let area = self.alloc_area(ret);
                if area.is_some() {
                    sig.params.push(AbiParam::new(self.rt.ptr));
                } else {
                    sig.returns
                        .extend(ret.iter().filter_map(|t| clif(*t)).map(AbiParam::new));
                }
                sig.params
                    .extend(params.iter().filter_map(|t| clif(*t)).map(AbiParam::new));
                let sig = self.b.import_signature(sig);
                let code = self.val(code).expect("a code address");
                let mut args = self.vals(args);
                args.splice(0..0, area.map(|(a, _)| a));
                let c = self.b.ins().call_indirect(sig, code, &args);
                let rs = self.results(c, area, ret);
                let ds = dst.iter().filter(|d| self.vars[**d as usize].is_some());
                for (d, r) in ds.copied().collect::<Vec<_>>().into_iter().zip(rs) {
                    self.set(Some(d), Some(r));
                }
            }
            Inst::Rt {
                dst,
                f: RtFn::PoolBegin,
                ..
            } if !self.rt.pool_workers => {
                let inline = self.b.ins().iconst(types::I64, 0);
                self.set(*dst, Some(inline));
            }
            Inst::Rt {
                dst,
                f: RtFn::ListAt,
                args,
            } => {
                let a = self.vals(&args[..2]);
                let Operand::Int(size) = args[2] else {
                    panic!("rt.list_at's element size is a constant")
                };
                let size = i64::try_from(size).expect("an element is small");
                let r = self.list_at(a[0], a[1], size);
                self.set(*dst, Some(r));
            }
            Inst::Rt { dst, f, args } => {
                let args = self.vals(&args[..args.len() - compile_time_operands(*f)]);
                let at = RT.iter().position(|x| x == f).expect("every RtFn is in RT");
                let c = self.b.ins().call(self.rt.fns[at], &args);
                let r = self.b.inst_results(c).first().copied();
                self.set(*dst, r);
            }
            Inst::Load { dst, ptr, at } => {
                let t = self.f.locals[*dst as usize];
                if let Some(c) = clif(t) {
                    let p = self.val(ptr).expect("a pointer");
                    let v = self.load_cell(t, c, p, *at);
                    self.set(Some(*dst), Some(v));
                }
            }
            Inst::Store { ptr, at, src } => {
                if let Some(v) = self.val(src) {
                    let p = self.val(ptr).expect("a pointer");
                    self.store_cell(v, p, *at);
                }
            }
            Inst::Atomic {
                dst,
                op,
                ty,
                args,
                ptr,
                ..
            } => {
                let p = self.val(ptr).expect("a pointer");
                let args = self.vals(args);
                let r = self.atomic(*op, *ty, p, &args);
                self.set(*dst, r);
            }
            Inst::AddrOf { dst, local } => {
                let (slot, _) = self.pins[*local as usize].expect("an address-taken local");
                let a = self.b.ins().stack_addr(types::I64, slot, 0);
                self.set(Some(*dst), Some(a));
            }
            Inst::Ptr { dst, ptr, .. } => {
                let p = self.val(ptr);
                self.set(Some(*dst), p);
            }
            Inst::Fence { .. } => {
                self.b.ins().fence();
            }
            Inst::Arm(_)
            | Inst::Move { .. }
            | Inst::Retag { .. }
            | Inst::Freeze { .. }
            | Inst::Thaw { .. } => {}
            Inst::Scalar {
                dst, op, ty, args, ..
            } => {
                let args: Vec<Value> = if nan::blind(*op, *ty) {
                    args.iter().filter_map(|o| self.raw(o)).collect()
                } else {
                    self.vals(args)
                };
                let v = match (op, ty) {
                    (ScalarOp::Add | ScalarOp::Sub | ScalarOp::Mul | ScalarOp::Div, Ty::F64)
                        if dst.is_some_and(|d| self.deferred[d as usize]) =>
                    {
                        Some(nan::op(self.b, *op, args[0], args[1]))
                    }
                    _ => self.scalar(*op, *ty, &args),
                };
                self.set(*dst, v);
            }
        }
    }

    fn term(&mut self, t: &Term) {
        match t {
            Term::Jump(b) => {
                self.b.ins().jump(self.blocks[*b as usize], &[]);
            }
            Term::Branch { cond, then, els } => {
                let c = self.val(cond).expect("a bool");
                let (t, e) = (self.blocks[*then as usize], self.blocks[*els as usize]);
                self.b.ins().brif(c, t, &[], e, &[]);
            }
            Term::Switch {
                on,
                targets,
                otherwise,
            } => {
                let v = self.val(&Operand::Local(*on)).expect("an int");
                let otherwise = self.blocks[*otherwise as usize];
                // A jump table costs about as much as four compares, so a switch with at most
                // that many cases besides its most common target branches instead.
                let (common, count) = switch_mode(targets);
                if targets.len() - count <= 4 {
                    let out = self.b.ins().icmp_imm_u(
                        IntCC::UnsignedGreaterThanOrEqual,
                        v,
                        targets.len() as i64,
                    );
                    let next = self.b.create_block();
                    self.b.ins().brif(out, otherwise, &[], next, &[]);
                    self.b.switch_to_block(next);
                    for (i, t) in targets.iter().enumerate() {
                        if *t == common {
                            continue;
                        }
                        let eq = self.b.ins().icmp_imm_s(IntCC::Equal, v, i as i64);
                        let next = self.b.create_block();
                        self.b
                            .ins()
                            .brif(eq, self.blocks[*t as usize], &[], next, &[]);
                        self.b.switch_to_block(next);
                    }
                    self.b.ins().jump(self.blocks[common as usize], &[]);
                    return;
                }
                let mut sw = Switch::new();
                for (i, t) in targets.iter().enumerate() {
                    sw.set_entry(i as u128, self.blocks[*t as usize]);
                }
                sw.emit(self.b, v, otherwise);
            }
            Term::Return(os) => {
                let v = self.vals(os);
                if let Some(area) = self.ret_area {
                    for (i, v) in v.into_iter().enumerate() {
                        self.b
                            .ins()
                            .store(MemFlagsData::new(), v, area, 8 * i as i32);
                    }
                    self.b.ins().return_(&[]);
                } else {
                    self.b.ins().return_(&v);
                }
            }
            Term::TailCall { func, args } => {
                let mut args = self.vals(args);
                // The callee returns what this function returns, into the same area.
                args.splice(0..0, self.ret_area);
                match &self.calls {
                    Calls::Direct(fs) => {
                        self.b.ins().return_call(fs[*func as usize], &args);
                    }
                    Calls::Table { table, sigs } => {
                        let sig = sigs[*func as usize];
                        let code = self.slot(*table, *func);
                        self.b.ins().return_call_indirect(sig, code, &args);
                    }
                }
            }
            Term::TailCallIndirect {
                code,
                args,
                params,
                ret,
            } => {
                // The callee returns what this function returns, into the same area.
                let mut sig = Signature::new(CallConv::Tail);
                if self.ret_area.is_some() {
                    sig.params.push(AbiParam::new(self.rt.ptr));
                } else {
                    sig.returns
                        .extend(ret.iter().filter_map(|t| clif(*t)).map(AbiParam::new));
                }
                sig.params
                    .extend(params.iter().filter_map(|t| clif(*t)).map(AbiParam::new));
                let sig = self.b.import_signature(sig);
                let code = self.val(code).expect("a code address");
                let mut args = self.vals(args);
                args.splice(0..0, self.ret_area);
                self.b.ins().return_call_indirect(sig, code, &args);
            }
            Term::Panic(kind) => self.call_panic(kind),
            Term::Par { .. } | Term::Suspend { .. } | Term::TaskEnd | Term::Unwind { .. } => {
                unreachable!("removed by the task transform")
            }
            Term::PanicFields { kind, fields, msg } => {
                self.call_panic_fields(kind, fields, msg.as_ref())
            }
        }
    }

    /// A stack return area for a call whose results do not fit in registers.
    fn alloc_area(&mut self, ret: &[Ty]) -> Option<(Value, usize)> {
        if !returns_by_area(ret) {
            return None;
        }
        let n = ret.iter().filter(|t| clif(**t).is_some()).count();
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            8 * n as u32,
            3,
        ));
        Some((self.b.ins().stack_addr(self.rt.ptr, slot, 0), n))
    }

    /// The call's results, read back from its return area when it has one.
    fn results(&mut self, c: CInst, area: Option<(Value, usize)>, ret: &[Ty]) -> Vec<Value> {
        let Some((area, _)) = area else {
            return self.b.inst_results(c).to_vec();
        };
        ret.iter()
            .filter_map(|t| clif(*t))
            .enumerate()
            .map(|(i, t)| {
                self.b
                    .ins()
                    .load(t, MemFlagsData::new(), area, 8 * i as i32)
            })
            .collect()
    }

    fn scalar(&mut self, op: ScalarOp, ty: Ty, a: &[Value]) -> Option<Value> {
        use ScalarOp::*;
        Some(match (op, ty) {
            (Exclusive, _) => {
                let ne = if ty == Ty::F64 {
                    self.b.ins().fcmp(FloatCC::NotEqual, a[0], a[1])
                } else {
                    self.b.ins().icmp(IntCC::NotEqual, a[0], a[1])
                };
                self.guard(ne, "exclusivity");
                return None;
            }
            // Mask arithmetic only: no branch, select or compare on the operands (R611).
            (CtSelect, _) => {
                let wide = self.b.ins().uextend(types::I64, a[0]);
                let mask = self.b.ins().ineg(wide);
                let diff = self.b.ins().bxor(a[1], a[2]);
                let pick = self.b.ins().band(diff, mask);
                self.b.ins().bxor(a[2], pick)
            }
            (CtEq, _) => {
                let x = self.b.ins().bxor(a[0], a[1]);
                let neg = self.b.ins().ineg(x);
                let nonzero = self.b.ins().bor(x, neg);
                let bit = self.b.ins().ushr_imm_u(nonzero, 63);
                let eq = self.b.ins().bxor_imm_u(bit, 1);
                self.b.ins().ireduce(types::I8, eq)
            }
            (CtLt, _) => {
                // sign of a - b, corrected for overflow
                let d = self.b.ins().isub(a[0], a[1]);
                let x = self.b.ins().bxor(a[0], a[1]);
                let y = self.b.ins().bxor(d, a[0]);
                let o = self.b.ins().band(x, y);
                let m = self.b.ins().bxor(d, o);
                let bit = self.b.ins().ushr_imm_u(m, 63);
                self.b.ins().ireduce(types::I8, bit)
            }
            (Not, Ty::Bool) => self.b.ins().bxor_imm_s(a[0], 1),
            (Not, Ty::Int(t)) => {
                let n = self.b.ins().bnot(a[0]);
                self.wrap(t, n)
            }
            (WrapAs(to), Ty::Int(_)) => self.wrap(to, a[0]),
            (SatAs(to), Ty::Int(from)) => {
                let (lo, hi) = conv_bounds(from, to);
                let mut v = a[0];
                if let Some(lo) = lo {
                    let c = self.b.ins().iconst(types::I64, lo);
                    let below = self.b.ins().icmp(IntCC::SignedLessThan, v, c);
                    v = self.b.ins().select(below, c, v);
                }
                if let Some(hi) = hi {
                    let c = self.b.ins().iconst(types::I64, hi);
                    let cc = if from.signed {
                        IntCC::SignedGreaterThan
                    } else {
                        IntCC::UnsignedGreaterThan
                    };
                    let above = self.b.ins().icmp(cc, v, c);
                    v = self.b.ins().select(above, c, v);
                }
                v
            }
            (CheckedAs(to), Ty::Int(from)) => {
                let (lo, hi) = conv_bounds(from, to);
                let mut ok = self.b.ins().iconst(types::I8, 1);
                if let Some(lo) = lo {
                    let c = self.b.ins().iconst(types::I64, lo);
                    let at = self.b.ins().icmp(IntCC::SignedGreaterThanOrEqual, a[0], c);
                    ok = self.b.ins().band(ok, at);
                }
                if let Some(hi) = hi {
                    let c = self.b.ins().iconst(types::I64, hi);
                    let cc = if from.signed {
                        IntCC::SignedLessThanOrEqual
                    } else {
                        IntCC::UnsignedLessThanOrEqual
                    };
                    let at = self.b.ins().icmp(cc, a[0], c);
                    ok = self.b.ins().band(ok, at);
                }
                self.guard(ok, "overflow");
                a[0]
            }
            // Held sign- or zero-extended in 64 bits, so the 64-bit conversion rounds once.
            (ToF64, Ty::Int(t)) if t.signed => self.b.ins().fcvt_from_sint(types::F64, a[0]),
            (ToF64, Ty::Int(_)) => self.b.ins().fcvt_from_uint(types::F64, a[0]),
            (TruncF64(to), Ty::F64) => {
                let (lo, hi) = to.range();
                let (min, end) = yan_rt::num::trunc_bounds(lo, hi);
                let t = self.b.ins().trunc(a[0]);
                let min = self.b.ins().f64const(min);
                let end = self.b.ins().f64const(end);
                let above = self.b.ins().fcmp(FloatCC::GreaterThanOrEqual, t, min);
                let below = self.b.ins().fcmp(FloatCC::LessThan, t, end);
                let ok = self.b.ins().band(above, below);
                self.guard(ok, yan_rt::num::FLOAT_TO_INT);
                if to.signed {
                    self.b.ins().fcvt_to_sint(types::I64, t)
                } else {
                    self.b.ins().fcvt_to_uint(types::I64, t)
                }
            }
            (And, _) => self.b.ins().band(a[0], a[1]),
            (Or, _) => self.b.ins().bor(a[0], a[1]),
            (Xor, _) => self.b.ins().bxor(a[0], a[1]),
            (Add | Sub | Mul | Div, Ty::F64) => nan::arith(self.b, op, a[0], a[1]),
            (Neg, Ty::F64) => self.b.ins().fneg(a[0]),
            (Eq | Ne | Lt | Le | Gt | Ge, Ty::F64) => {
                let cc = match op {
                    Eq => FloatCC::Equal,
                    Ne => FloatCC::NotEqual,
                    Lt => FloatCC::LessThan,
                    Le => FloatCC::LessThanOrEqual,
                    Gt => FloatCC::GreaterThan,
                    _ => FloatCC::GreaterThanOrEqual,
                };
                self.b.ins().fcmp(cc, a[0], a[1])
            }
            (Eq | Ne | Lt | Le | Gt | Ge, Ty::Int(t)) => {
                let cc = match (op, t.signed) {
                    (Eq, _) => IntCC::Equal,
                    (Ne, _) => IntCC::NotEqual,
                    (Lt, true) => IntCC::SignedLessThan,
                    (Le, true) => IntCC::SignedLessThanOrEqual,
                    (Gt, true) => IntCC::SignedGreaterThan,
                    (Ge, true) => IntCC::SignedGreaterThanOrEqual,
                    (Lt, false) => IntCC::UnsignedLessThan,
                    (Le, false) => IntCC::UnsignedLessThanOrEqual,
                    (Gt, false) => IntCC::UnsignedGreaterThan,
                    _ => IntCC::UnsignedGreaterThanOrEqual,
                };
                self.b.ins().icmp(cc, a[0], a[1])
            }
            (Eq | Ne, Ty::Bool) => {
                let cc = if op == Eq {
                    IntCC::Equal
                } else {
                    IntCC::NotEqual
                };
                self.b.ins().icmp(cc, a[0], a[1])
            }
            // above 32 bits the operands do not convert to f64 exactly
            (Div, Ty::Int(t)) if t.bits > 32 => {
                let f = if t.signed { RtFn::DivI64 } else { RtFn::DivU64 };
                let at = RT
                    .iter()
                    .position(|x| *x == f)
                    .expect("every RtFn is in RT");
                let c = self.b.ins().call(self.rt.fns[at], &[a[0], a[1]]);
                self.b.inst_results(c)[0]
            }
            // narrower operands convert exactly, so the division rounds once
            (Div, Ty::Int(t)) => {
                let (x, y) = if t.signed {
                    (
                        self.b.ins().fcvt_from_sint(types::F64, a[0]),
                        self.b.ins().fcvt_from_sint(types::F64, a[1]),
                    )
                } else {
                    (
                        self.b.ins().fcvt_from_uint(types::F64, a[0]),
                        self.b.ins().fcvt_from_uint(types::F64, a[1]),
                    )
                };
                nan::arith(self.b, Div, x, y)
            }
            (Shl | Shr | WrappingShl | RotateLeft | RotateRight, Ty::Int(t)) => {
                self.shift(op, t, a[0], a[1])
            }
            (
                CountOnes | CountZeros | LeadingZeros | TrailingZeros | BitWidth | SwapBytes
                | ReverseBits | IsPowerOfTwo,
                Ty::Int(t),
            ) => self.bits(op, t, a[0]),
            (AddChecked | SubChecked | MulChecked, Ty::Int(t)) => self.checked(op, t, a[0], a[1]),
            // Modular, as yan-machine's: for a sum yan-mir has shown cannot overflow.
            (Add | Sub | Mul, Ty::Int(t)) => {
                let r = match op {
                    Add => self.b.ins().iadd(a[0], a[1]),
                    Sub => self.b.ins().isub(a[0], a[1]),
                    _ => self.b.ins().imul(a[0], a[1]),
                };
                self.wrap(t, r)
            }
            (FloorDiv | Mod, Ty::Int(t)) => self.floor(op, t, a[0], a[1]),
            _ => unreachable!("yan-mir decoded {op:?} on {ty:?}"),
        })
    }

    /// A value held as its sign- or zero-extended 64-bit form: wrap `v` to `t`.
    /// An atomic access of the word at `p`, as wide as `ty`. Every ordering runs sequentially
    /// consistent, which is stronger than each of them. Only an `Add` or `Sub` of an integer
    /// narrower than its word can leave the type's range, and goes through a compare-exchange
    /// loop that wraps first.
    fn atomic(&mut self, op: AtomicOp, ty: Ty, p: Value, a: &[Value]) -> Option<Value> {
        let flags = MemFlagsData::trusted();
        let int = match ty {
            Ty::Bool => None,
            Ty::Int(i) => Some(i),
            _ => unreachable!("an atomic is an integer or a bool"),
        };
        let t = types::Type::int_with_byte_size(yan_mir::atomic_cell(ty).size.into())
            .expect("an atomic word is 1, 2, 4 or 8 bytes");
        let signed = int.is_some_and(|i| i.signed);
        let narrow = |me: &mut Self, v: Value| match me.b.func.dfg.value_type(v) == t {
            true => v,
            false => me.b.ins().ireduce(t, v),
        };
        let a: Vec<Value> = a.iter().map(|v| narrow(self, *v)).collect();
        let rmw = |me: &mut Self, o: AtomicRmwOp| me.b.ins().atomic_rmw(t, flags, o, p, a[0]);
        let old = match op {
            AtomicOp::Load => self.b.ins().atomic_load(t, flags, p),
            AtomicOp::Store => {
                self.b.ins().atomic_store(flags, a[0], p);
                return None;
            }
            AtomicOp::Swap => rmw(self, AtomicRmwOp::Xchg),
            AtomicOp::Cas => self.b.ins().atomic_cas(flags, p, a[0], a[1]),
            AtomicOp::And => rmw(self, AtomicRmwOp::And),
            AtomicOp::Or => rmw(self, AtomicRmwOp::Or),
            AtomicOp::Xor => rmw(self, AtomicRmwOp::Xor),
            AtomicOp::Max if signed => rmw(self, AtomicRmwOp::Smax),
            AtomicOp::Max => rmw(self, AtomicRmwOp::Umax),
            AtomicOp::Min if signed => rmw(self, AtomicRmwOp::Smin),
            AtomicOp::Min => rmw(self, AtomicRmwOp::Umin),
            AtomicOp::Add | AtomicOp::Sub => match int {
                Some(i) if u32::from(i.bits) < t.bits() => {
                    let (head, done) = (self.b.create_block(), self.b.create_block());
                    let (want, prev) = (
                        self.b.append_block_param(head, t),
                        self.b.append_block_param(done, t),
                    );
                    let first = self.b.ins().atomic_load(t, flags, p);
                    self.b.ins().jump(head, &[first.into()]);
                    self.b.switch_to_block(head);
                    let sum = if op == AtomicOp::Add {
                        self.b.ins().iadd(want, a[0])
                    } else {
                        self.b.ins().isub(want, a[0])
                    };
                    let sum = self.widen(sum, signed);
                    let new = self.wrap(i, sum);
                    let new = narrow(self, new);
                    let old = self.b.ins().atomic_cas(flags, p, want, new);
                    let hit = self.b.ins().icmp(IntCC::Equal, old, want);
                    self.b
                        .ins()
                        .brif(hit, done, &[want.into()], head, &[old.into()]);
                    self.b.seal_block(head);
                    self.b.switch_to_block(done);
                    self.b.seal_block(done);
                    prev
                }
                _ if op == AtomicOp::Add => rmw(self, AtomicRmwOp::Add),
                _ => rmw(self, AtomicRmwOp::Sub),
            },
        };
        Some(match int {
            Some(_) => self.widen(old, signed),
            None => old,
        })
    }

    /// `v` in the 64-bit form that locals hold.
    fn widen(&mut self, v: Value, signed: bool) -> Value {
        match (self.b.func.dfg.value_type(v), signed) {
            (types::I64, _) => v,
            (_, true) => self.b.ins().sextend(types::I64, v),
            (_, false) => self.b.ins().uextend(types::I64, v),
        }
    }

    /// `c - v`.
    fn rsub(&mut self, v: Value, c: i64) -> Value {
        let c = self.b.ins().iconst(types::I64, c);
        self.b.ins().isub(c, v)
    }

    fn wrap(&mut self, t: IntTy, v: Value) -> Value {
        if t.bits == 64 {
            return v;
        }
        let narrow = match t.bits {
            8 => types::I8,
            16 => types::I16,
            32 => types::I32,
            _ if !t.signed => {
                return self
                    .b
                    .ins()
                    .band_imm_s(v, (u64::MAX >> (64 - t.bits)) as i64);
            }
            _ => {
                let up = self.b.ins().ishl_imm_s(v, 64 - i64::from(t.bits));
                return self.b.ins().sshr_imm_s(up, 64 - i64::from(t.bits));
            }
        };
        let r = self.b.ins().ireduce(narrow, v);
        if t.signed {
            self.b.ins().sextend(types::I64, r)
        } else {
            self.b.ins().uextend(types::I64, r)
        }
    }

    /// The two's-complement pattern of `x` in the low `t.bits` bits.
    fn pattern(&mut self, t: IntTy, x: Value) -> Value {
        if t.bits == 64 || !t.signed {
            return x;
        }
        self.b
            .ins()
            .band_imm_s(x, (u64::MAX >> (64 - t.bits)) as i64)
    }

    /// `n` modulo `w`, non-negative.
    fn modulo_width(&mut self, n: Value, w: i64) -> Value {
        if w.count_ones() == 1 {
            return self.b.ins().band_imm_s(n, w - 1);
        }
        let wv = self.b.ins().iconst(types::I64, w);
        let r = self.b.ins().srem(n, wv);
        let r = self.b.ins().iadd(r, wv);
        self.b.ins().urem(r, wv)
    }

    fn shift(&mut self, op: ScalarOp, t: IntTy, x: Value, n: Value) -> Value {
        use ScalarOp::*;
        let w = i64::from(t.bits);
        if matches!(op, RotateLeft | RotateRight) {
            let k = self.modulo_width(n, w);
            let k = if op == RotateRight {
                let back = self.rsub(k, w);
                self.modulo_width(back, w)
            } else {
                k
            };
            let p = self.pattern(t, x);
            if t.bits == 64 {
                return self.b.ins().rotl(p, k);
            }
            let up = self.b.ins().ishl(p, k);
            let down_by = self.rsub(k, w);
            let down = self.b.ins().ushr(p, down_by);
            let both = self.b.ins().bor(up, down);
            return self.wrap(t, both);
        }
        let ok = self.b.ins().icmp_imm_s(IntCC::UnsignedLessThan, n, w);
        self.guard(ok, "overflow");
        let r = match op {
            Shr if t.signed => return self.b.ins().sshr(x, n),
            Shr => return self.b.ins().ushr(x, n),
            _ => self.b.ins().ishl(x, n),
        };
        if op == WrappingShl {
            return self.wrap(t, r);
        }
        // The shifted value must fit `t` and lose no bits.
        if t.bits == 64 {
            let back = if t.signed {
                self.b.ins().sshr(r, n)
            } else {
                self.b.ins().ushr(r, n)
            };
            let same = self.b.ins().icmp(IntCC::Equal, back, x);
            self.guard(same, "overflow");
        } else {
            let (lo, hi) = t.range();
            let ge = self
                .b
                .ins()
                .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, r, lo as i64);
            let le = self
                .b
                .ins()
                .icmp_imm_s(IntCC::SignedLessThanOrEqual, r, hi as i64);
            let mut ok = self.b.ins().band(ge, le);
            // The shifted value can lose bits past 64 and come back into range.
            if t.bits > 32 {
                let back = self.b.ins().sshr(r, n);
                let same = self.b.ins().icmp(IntCC::Equal, back, x);
                ok = self.b.ins().band(ok, same);
            }
            self.guard(ok, "overflow");
        }
        r
    }

    fn bits(&mut self, op: ScalarOp, t: IntTy, x: Value) -> Value {
        use ScalarOp::*;
        let w = i64::from(t.bits);
        let p = self.pattern(t, x);
        match op {
            CountOnes => self.b.ins().popcnt(p),
            CountZeros => {
                let ones = self.b.ins().popcnt(p);
                self.rsub(ones, w)
            }
            LeadingZeros => {
                let z = self.b.ins().clz(p);
                self.b.ins().iadd_imm_s(z, w - 64)
            }
            BitWidth => {
                let z = self.b.ins().clz(p);
                self.rsub(z, 64)
            }
            TrailingZeros => {
                let z = self.b.ins().ctz(p);
                let cap = self.b.ins().iconst(types::I64, w);
                self.b.ins().umin(z, cap)
            }
            SwapBytes | ReverseBits => {
                let r = if op == SwapBytes {
                    self.b.ins().bswap(p)
                } else {
                    self.b.ins().bitrev(p)
                };
                let r = self.b.ins().ushr_imm_s(r, 64 - w);
                self.wrap(t, r)
            }
            _ => {
                let m = self.b.ins().iadd_imm_s(x, -1);
                let both = self.b.ins().band(x, m);
                let single = self.b.ins().icmp_imm_s(IntCC::Equal, both, 0);
                let cc = if t.signed {
                    IntCC::SignedGreaterThan
                } else {
                    IntCC::NotEqual
                };
                let pos = self.b.ins().icmp_imm_s(cc, x, 0);
                self.b.ins().band(single, pos)
            }
        }
    }

    fn checked(&mut self, op: ScalarOp, t: IntTy, x: Value, y: Value) -> Value {
        use ScalarOp::*;
        if t.bits == 64 {
            let (r, of) = match (op, t.signed) {
                (AddChecked, true) => self.b.ins().sadd_overflow(x, y),
                (SubChecked, true) => self.b.ins().ssub_overflow(x, y),
                (MulChecked, true) => self.b.ins().smul_overflow(x, y),
                (AddChecked, false) => self.b.ins().uadd_overflow(x, y),
                (SubChecked, false) => self.b.ins().usub_overflow(x, y),
                _ => self.b.ins().umul_overflow(x, y),
            };
            let ok = self.b.ins().icmp_imm_s(IntCC::Equal, of, 0);
            self.guard_ops(ok, checked_key(op), t, x, y);
            return r;
        }
        // Narrower operands are exact in i64, or wrap to a negative value that is out of range.
        if op == MulChecked && t.bits > 32 {
            let (r, of) = self.b.ins().smul_overflow(x, y);
            let ok = self.b.ins().icmp_imm_s(IntCC::Equal, of, 0);
            self.guard_ops(ok, checked_key(op), t, x, y);
            self.in_range(r, checked_key(op), t, x, y);
            return r;
        }
        let r = match op {
            AddChecked => self.b.ins().iadd(x, y),
            SubChecked => self.b.ins().isub(x, y),
            _ => self.b.ins().imul(x, y),
        };
        self.in_range(r, checked_key(op), t, x, y);
        r
    }

    /// Continue only when `r` is in the range of `t`, else panic at `key` with operands `x`, `y`.
    fn in_range(&mut self, r: Value, key: &'static str, t: IntTy, x: Value, y: Value) {
        let (lo, hi) = t.range();
        let ge = self
            .b
            .ins()
            .icmp_imm_s(IntCC::SignedGreaterThanOrEqual, r, lo as i64);
        let le = self
            .b
            .ins()
            .icmp_imm_s(IntCC::SignedLessThanOrEqual, r, hi as i64);
        let ok = self.b.ins().band(ge, le);
        self.guard_ops(ok, key, t, x, y);
    }

    /// Division and remainder rounding toward negative infinity.
    fn floor(&mut self, op: ScalarOp, t: IntTy, x: Value, y: Value) -> Value {
        let nonzero = self.b.ins().icmp_imm_s(IntCC::NotEqual, y, 0);
        let div_zero = if op == ScalarOp::Mod {
            Arith::Mod.key(true)
        } else {
            Arith::FloorDiv.key(true)
        };
        self.guard_ops(nonzero, div_zero, t, x, y);
        if !t.signed {
            return if op == ScalarOp::FloorDiv {
                self.b.ins().udiv(x, y)
            } else {
                self.b.ins().urem(x, y)
            };
        }
        // `x / -1` is `-x`; dividing by -1 directly traps at i64::MIN.
        let minus_one = self.b.ins().icmp_imm_s(IntCC::Equal, y, -1);
        let one = self.b.ins().iconst(types::I64, 1);
        let d = self.b.ins().select(minus_one, one, y);
        let q = self.b.ins().sdiv(x, d);
        let r = self.b.ins().srem(x, d);
        let rnz = self.b.ins().icmp_imm_s(IntCC::NotEqual, r, 0);
        let sx = self.b.ins().bxor(r, y);
        let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, sx, 0);
        let adjust = self.b.ins().band(rnz, neg);
        if op == ScalarOp::Mod {
            let r2 = self.b.ins().iadd(r, y);
            return self.b.ins().select(adjust, r2, r);
        }
        let q1 = self.b.ins().iadd_imm_s(q, -1);
        let q = self.b.ins().select(adjust, q1, q);
        let zero = self.b.ins().iconst(types::I64, 0);
        let (negx, of) = self.b.ins().ssub_overflow(zero, x);
        let bad = self.b.ins().band(minus_one, of);
        let ok = self.b.ins().icmp_imm_s(IntCC::Equal, bad, 0);
        let overflow = Arith::FloorDiv.key(false);
        self.guard_ops(ok, overflow, t, x, y);
        let q = self.b.ins().select(minus_one, negx, q);
        if t.bits < 64 {
            self.in_range(q, overflow, t, x, y);
        }
        q
    }
}

/// The bounds of `to` that a value of type `from` can cross, as 64-bit patterns.
fn conv_bounds(from: IntTy, to: IntTy) -> (Option<i64>, Option<i64>) {
    let ((flo, fhi), (tlo, thi)) = (from.range(), to.range());
    (
        (tlo > flo).then_some(tlo as i64),
        (thi < fhi).then_some(thi as i64),
    )
}

#[cfg(test)]
mod selftest {
    use super::{Jit, compile_with};
    use cranelift_jit::{JITMemoryKind, JITMemoryProvider, SystemMemoryProvider};

    fn run_both(p: &yan_mir::Program) {
        for jit in [Jit::Eager, Jit::Lazy] {
            compile_with(p, jit).expect("compiles").run();
        }
    }

    /// A function compiled when threads have taken the address space around the first ones still reaches them.
    #[test]
    fn code_compiled_later_is_near_the_rest() {
        // The closure holds the address of what frees its list, which is compiled before `main`.
        let src = "module t\n\
            fn main() -> Unit {\n let xs: List[i64] = std.list.new[i64]()\n\
            let f: Fn() -> i64 = fn [let xs] () -> i64 {\n let n: i64 = std.list.len[i64](let xs)\n ret n\n }\n\
            let r: i64 = f()\n assert eq_i64(let r, let 0)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let c = compile_with(&yan_mir::lower(&m.unwrap()).unwrap(), Jit::Lazy).expect("compiles");
        // Gaps near the first code would take what is compiled now.
        let mut gaps = SystemMemoryProvider::new();
        for (n, size) in [(32, 32 << 20), (64, 1 << 20), (4096, 4096)] {
            for _ in 0..n {
                gaps.allocate(size, 1, JITMemoryKind::Writable).unwrap();
            }
        }
        let barrier = std::sync::Barrier::new(65);
        std::thread::scope(|s| {
            for _ in 0..64 {
                let thread = std::thread::Builder::new().stack_size(256 << 20);
                thread.spawn_scoped(s, || barrier.wait()).unwrap();
            }
            c.run();
            barrier.wait();
        });
    }

    /// Runs in process: a failed `assert` in the program exits the test binary with 101.
    #[test]
    fn runs_loops_join_points_and_tail_calls() {
        let src = "module t\n\
            fn count(let n: i64, let acc: i64) -> i64 {\n let z: bool = eq_i64(let n, let 0)\n if z { ret acc }\n\
            let m: i64 = sub_checked_i64(let n, let 1)\n let a: i64 = add_checked_i64(let acc, let 1)\n become count(let m, let a)\n}\n\
            fn main() -> Unit {\n var n: i64 = 0\n jp k(let m: i64) { n = add_checked_i64(let n, let m) }\n\
            loop 'l {\n n = add_checked_i64(let n, let 1)\n let big: bool = gt_i64(let n, let 2)\n if big { jump k(10) }\n }\n\
            assert eq_i64(let n, let 13)\n let r: i64 = count(let 1000000, let 0)\n assert eq_i64(let r, let 1000000)\n\
            let q: i64 = floordiv_i64(let -7, let 2)\n assert eq_i64(let q, let -4)\n\
            let w: u8 = mod_u8(let 7, let 3)\n assert eq_u8(let w, let 1)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = yan_mir::lower(&m.unwrap()).expect("lowers");
        run_both(&p);
    }

    /// `std.ct` helpers agree with their definitions at the signed extremes (R611).
    #[test]
    fn runs_constant_time_helpers() {
        let src = "module t\n\
            fn main() -> Unit {\n\
            let lo: i64 = -9223372036854775807\n let hi: i64 = 9223372036854775807\n\
            let a: bool = std.ct.ct_lt(let lo, let 0)\n assert a\n\
            let b: bool = std.ct.ct_lt(let hi, let lo)\n let nb: bool = not_bool(let b)\n assert nb\n\
            let c: bool = std.ct.ct_lt(let 3, let 3)\n let nc: bool = not_bool(let c)\n assert nc\n\
            let d: bool = std.ct.ct_eq(let hi, let hi)\n assert d\n\
            let e: bool = std.ct.ct_eq(let lo, let hi)\n let ne: bool = not_bool(let e)\n assert ne\n\
            let f: i64 = std.ct.ct_select(let true, let 7, let 9)\n assert eq_i64(let f, let 7)\n\
            let g: i64 = std.ct.ct_select(let false, let 7, let 9)\n assert eq_i64(let g, let 9)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = yan_mir::lower(&m.unwrap()).expect("lowers");
        run_both(&p);
    }

    /// Bounds that hold exactly: 50 loop back edges, and a new list plus 50 appends (R925).
    #[test]
    fn runs_cost_counters_that_hold() {
        let src = "module t\n\
            fn spin(let n: i64) -> i64\n cost steps <= n, alloc <= add_checked_i64(let n, let 1)\n{\n\
            var ys: List[i64] = std.list.new[i64]()\n var i: i64 = 0\n\
            loop 'l {\n let d: bool = ge_i64(let i, let n)\n if d { break 'l }\n\
            i = add_checked_i64(let i, let 1)\n std.list.append[i64](inout ys, sink i)\n }\n\
            let k: i64 = std.list.len[i64](let ys)\n ret k\n}\n\
            fn main() -> Unit {\n let r: i64 = spin(let 50)\n assert eq_i64(let r, let 50)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = yan_mir::lower(&m.unwrap()).expect("lowers");
        run_both(&p);
    }

    /// `twice` propagates `check`'s error with `?`; `main` catches it with `try`.
    #[test]
    fn runs_fail_try_and_propagate() {
        let src = "module t\nrecord Bad { pub code: i64 }\n\
            fn check(let x: i64) -> i64 fail Bad {\n let neg: bool = lt_i64(let x, let 0)\n\
            if neg {\n let e: Bad = Bad { code: x }\n fail e\n }\n ret x\n}\n\
            fn twice(let x: i64) -> i64 fail Bad {\n let y: i64 = check(let x)?\n\
            let z: i64 = add_checked_i64(let y, let y)\n ret z\n}\n\
            fn main() -> Unit {\n let r: Result[i64, Bad] = try twice(let -3)\n\
            match r {\n Err { error: e } => {\n let c: i64 = e.code\n assert eq_i64(let c, let -3)\n }\n _ => { unreachable }\n }\n\
            let o: Result[i64, Bad] = try twice(let 4)\n\
            match o {\n Ok { value: 8 } => {}\n _ => { unreachable }\n }\n\
            let s: Option[i64] = Some { value: 2 }\n let t: Str = std.fmt.show[Option[i64]](let s)\n\
            match t {\n \"2\" => {}\n _ => { unreachable }\n }\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = yan_mir::lower(&m.unwrap()).expect("lowers");
        run_both(&p);
    }

    /// Nine result slots exceed what aarch64's tail convention returns in registers: they
    /// come back through a return area, directly, indirectly and through `become`.
    #[test]
    fn returns_wide_records_through_an_area() {
        let src = "module t\nrecord W { pub a: i64, pub b: i64, pub c: i64, pub d: i64, pub e: i64, pub f: i64, pub g: i64, pub h: i64, pub i: i64 }\n\
            fn mk(let x: i64) -> W {\n let w: W = W { a: x, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9 }\n ret w\n}\n\
            fn fwd(let x: i64) -> W {\n become mk(let x)\n}\n\
            fn main() -> Unit {\n let w: W = mk(let 1)\n let a: i64 = w.a\n assert eq_i64(let a, let 1)\n\
            let i: i64 = w.i\n assert eq_i64(let i, let 9)\n\
            let v: W = fwd(let 7)\n let b: i64 = v.a\n assert eq_i64(let b, let 7)\n let h: i64 = v.h\n assert eq_i64(let h, let 8)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = yan_mir::lower(&m.unwrap()).expect("lowers");
        run_both(&p);
    }

    #[test]
    fn runs_generic_functions_and_closures() {
        let src = "module t\n\
            fn apply[T: Type, U: Type](let f: Fn(let T) -> U, let x: T) -> U {\n\
            let y: U = f(let x)\n ret y\n}\n\
            fn main() -> Unit {\n let k: i64 = 10\n\
            let add: Fn(let i64) -> i64 = fn [let k](let x: i64) -> i64 {\n\
            let s: i64 = add_checked_i64(let x, let k)\n ret s\n }\n\
            let r: i64 = apply[i64, i64](let add, let 5)\n assert eq_i64(let r, let 15)\n\
            let neg: Fn(let bool) -> bool = fn [](let b: bool) -> bool {\n let n: bool = not_bool(let b)\n ret n\n }\n\
            let q: bool = apply[bool, bool](let neg, let true)\n assert eq_bool(let q, let false)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = yan_opt::optimize("t.yir", &m.unwrap()).expect("specializes");
        let p = yan_mir::lower(&m).expect("lowers");
        assert_eq!(
            p.funcs.len(),
            5,
            "main, two instances of apply, two closures"
        );
        run_both(&p);
    }

    #[test]
    fn runs_sums_lists_inout_and_show() {
        let src = "module t\n\
            sum S { A { x: i64 }, B { w: i64, h: bool }, C }\n\
            record P { pub s: S, pub t: Tuple(f64, Str) }\n\
            fn bump(inout n: i64, let by: i64) -> Unit {\n n = add_checked_i64(let n, let by)\n ret ()\n}\n\
            fn main() -> Unit {\n var xs: List[S] = std.list.new[S]()\n let a: S = A { x: 7 }\n\
            std.list.append[S](inout xs, sink a)\n std.list.append[S](inout xs, sink C)\n\
            let b: S = B { w: 2, h: true }\n std.list.append[S](inout xs, sink b)\n\
            var n: i64 = 0\n let e: S = xs[2]\n\
            match e {\n B { w: w, h: true } => { bump(inout n, let w) }\n _ => { unreachable }\n }\n\
            bump(inout n, let 1)\n assert eq_i64(let n, let 3)\n\
            let t: Tuple(f64, Str) = (0.5, \"q\")\n let p: P = P { s: C, t: t }\n\
            let shown: Str = std.fmt.show[List[S]](let xs)\n\
            match shown {\n \"[A(x=7), C(), B(w=2, h=True)]\" => {}\n _ => { unreachable }\n }\n\
            let q: Str = std.fmt.show[P](let p)\n\
            match q {\n \"P(s=C(), t=(0.5, 'q'))\" => {}\n _ => { unreachable }\n }\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = yan_mir::lower(&m.unwrap()).expect("lowers");
        run_both(&p);
    }

    /// Nested variants, or-patterns that bind, literals, ranges, tuples and `Str` through the
    /// decision-tree lowering of `match`.
    #[test]
    fn runs_decision_tree_matches() {
        let src = r#"module t1

sum Op { Add, Sub, Neg { k: i64 }, Lit { v: i64 } }
sum Pair2 { P { a: Op, b: Op }, Q }

fn f(let o: Op) -> i64 {
    jp k(let a: i64) { ret a }
    match o {
        Add => { jump k(1) }
        Neg { k: 0 } => { jump k(2) }
        Neg { k: n } | Lit { v: n } => { jump k(n) }
        _ => { jump k(7) }
    }
}

fn g(let p: Pair2) -> i64 {
    jp k(let a: i64) { ret a }
    match p {
        P { a: Add, b: Add } => { jump k(10) }
        P { a: _, b: Sub } => { jump k(20) }
        P { a: Lit { v: 1..=5 }, b: x } => { let r: i64 = f(let x)  jump k(r) }
        P { a: Lit { v: 6 }, b: _ } => { jump k(30) }
        P { .. } => { jump k(40) }
        Q => { jump k(50) }
    }
}

fn h(let t: Tuple(i64, bool)) -> i64 {
    jp k(let a: i64) { ret a }
    match t {
        (0, true) => { jump k(1) }
        (0, false) => { jump k(2) }
        (1, _) | (2, _) => { jump k(3) }
        (n, true) => { jump k(n) }
        (_, false) => { jump k(9) }
    }
}

fn s(let x: Str) -> i64 {
    jp k(let a: i64) { ret a }
    match x {
        "a" => { jump k(1) }
        "b" | "c" => { jump k(2) }
        _ => { jump k(3) }
    }
}

fn main() -> Unit {
    let a: i64 = f(let Add)
    assert eq_i64(let a, let 1)
    let n0: Op = Neg { k: 0 }
    let b: i64 = f(let n0)
    assert eq_i64(let b, let 2)
    let n5: Op = Neg { k: 5 }
    let c: i64 = f(let n5)
    assert eq_i64(let c, let 5)
    let l8: Op = Lit { v: 8 }
    let d: i64 = f(let l8)
    assert eq_i64(let d, let 8)
    let e: i64 = f(let Sub)
    assert eq_i64(let e, let 7)
    let p1: Pair2 = P { a: Add, b: Add }
    let r1: i64 = g(let p1)
    assert eq_i64(let r1, let 10)
    let p2: Pair2 = P { a: l8, b: Sub }
    let r2: i64 = g(let p2)
    assert eq_i64(let r2, let 20)
    let l3: Op = Lit { v: 3 }
    let p3: Pair2 = P { a: l3, b: n5 }
    let r3: i64 = g(let p3)
    assert eq_i64(let r3, let 5)
    let l6: Op = Lit { v: 6 }
    let p4: Pair2 = P { a: l6, b: Add }
    let r4: i64 = g(let p4)
    assert eq_i64(let r4, let 30)
    let p5: Pair2 = P { a: Add, b: n5 }
    let r5: i64 = g(let p5)
    assert eq_i64(let r5, let 40)
    let r6: i64 = g(let Q)
    assert eq_i64(let r6, let 50)
    let at1: Tuple(i64, bool) = (0, true)
    let t1: i64 = h(let at1)
    assert eq_i64(let t1, let 1)
    let at2: Tuple(i64, bool) = (0, false)
    let t2: i64 = h(let at2)
    assert eq_i64(let t2, let 2)
    let at3: Tuple(i64, bool) = (2, false)
    let t3: i64 = h(let at3)
    assert eq_i64(let t3, let 3)
    let at4: Tuple(i64, bool) = (8, true)
    let t4: i64 = h(let at4)
    assert eq_i64(let t4, let 8)
    let at5: Tuple(i64, bool) = (8, false)
    let t5: i64 = h(let at5)
    assert eq_i64(let t5, let 9)
    let s1: i64 = s(let "c")
    assert eq_i64(let s1, let 2)
    let s2: i64 = s(let "z")
    assert eq_i64(let s2, let 3)
    ret ()
}
"#;
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = yan_mir::lower(&m.unwrap()).expect("lowers");
        super::compile(&p).expect("compiles").run();
    }

    /// An index outside a switch's targets goes to the block the switch names, through the
    /// compare chain (two targets) and the jump table (six), never to a case (#2270 item 6).
    #[test]
    fn a_switch_index_out_of_range_takes_otherwise() {
        use yan_mir::{Block, Func, Inst, IntTy, Operand, Program, ScalarOp, Term, Ty};
        let int = Ty::Int(IntTy {
            bits: 64,
            signed: true,
        });
        let block = |insts: Vec<Inst>, term| Block {
            lines: vec![0; insts.len()],
            insts,
            term,
        };
        for n in [2_i128, 6] {
            // fn1 `pick(i)`: case k returns 10 * k, an index out of range 99.
            let mut blocks = vec![block(
                Vec::new(),
                Term::Switch {
                    on: 0,
                    targets: (1..=n as u32).collect(),
                    otherwise: n as u32 + 1,
                },
            )];
            blocks.extend(
                (0..n).map(|k| block(Vec::new(), Term::Return(vec![Operand::Int(10 * k)]))),
            );
            blocks.push(block(Vec::new(), Term::Return(vec![Operand::Int(99)])));
            let pick = Func {
                name: "pick".into(),
                params: 1,
                inout: Vec::new(),
                ret: vec![int],
                locals: vec![int],
                pinned: Vec::new(),
                lists: Vec::new(),
                unsafe_fn: false,
                allocator: None,
                blocks,
            };
            for (i, want) in [
                (0, 0),
                (n - 1, 10 * (n - 1)),
                (n, 99),
                (-1, 99),
                (1 << 40, 99),
            ] {
                let main = Func {
                    name: "main".into(),
                    params: 0,
                    inout: Vec::new(),
                    ret: vec![Ty::Unit],
                    locals: vec![int, Ty::Bool],
                    pinned: Vec::new(),
                    lists: Vec::new(),
                    unsafe_fn: false,
                    allocator: None,
                    blocks: vec![
                        block(
                            vec![
                                Inst::Call {
                                    dst: vec![0],
                                    func: 1,
                                    args: vec![Operand::Int(i)],
                                },
                                Inst::Scalar {
                                    dst: Some(1),
                                    op: ScalarOp::Eq,
                                    ty: int,
                                    args: vec![Operand::Local(0), Operand::Int(want)],
                                },
                            ],
                            Term::Branch {
                                cond: Operand::Local(1),
                                then: 1,
                                els: 2,
                            },
                        ),
                        block(Vec::new(), Term::Return(vec![Operand::Unit])),
                        block(Vec::new(), Term::Panic("assert")),
                    ],
                };
                let p = Program {
                    funcs: vec![main, pick.clone()],
                    main: Some(0),
                    exports: Vec::new(),
                    strings: Vec::new(),
                };
                assert!(p.validate(yan_mir::Form::Backend).is_empty(), "{n} {i}");
                super::compile(&p).expect("compiles").run();
            }
        }
    }
}

/// Select the most common target, breaking ties by the last occurrence.
fn switch_mode<T: Copy + Eq + std::hash::Hash>(targets: &[T]) -> (T, usize) {
    let mut counts = HashMap::new();
    let mut best = (*targets.first().expect("a switch has targets"), 0);
    for &target in targets {
        let count = counts.entry(target).or_insert(0);
        *count += 1;
        if *count >= best.1 {
            best = (target, *count);
        }
    }
    best
}

#[cfg(test)]
#[test]
fn switch_mode_preserves_last_target_on_ties() {
    assert_eq!(switch_mode(&[1, 2, 2, 1]), (1, 2));
    assert_eq!(switch_mode(&[1, 1, 2, 1, 2]), (1, 3));
}

#[cfg(all(test, any(target_arch = "x86_64", target_arch = "aarch64")))]
mod pool_object_tests {
    use super::*;
    use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};

    /// A table that holds addresses is one that the loader of a shared library writes into.
    #[test]
    #[cfg(target_os = "linux")]
    fn an_unwind_table_holds_distances() {
        let program = Program::parse(ARMS).unwrap();
        let (bytes, _) = object_with(&program, None, host_isa(true).unwrap(), false).unwrap();
        let file = object::read::File::parse(bytes.as_slice()).unwrap();
        let table = file.section_by_name(".eh_frame").unwrap();
        let kinds: Vec<_> = table.relocations().map(|(_, r)| r.kind()).collect();
        assert_eq!(kinds.len(), 2, "the two functions named `main`");
        assert!(kinds.iter().all(|k| *k == object::RelocationKind::Relative));
    }

    const ARMS: &str = r#"mir 1
main fn0
fn 0 "main"() -> (unit) {
  local %0: i64
  local %1: bool
bb0:
  %0 = rt.pool_begin(2) @1
  %1 = i64.eq %0, 0 @1
  br %1, bb2, bb1
bb1:
  %0 = rt.pool_run(2, 0) @1
  jump bb2
bb2:
  ret ()
}
"#;

    /// An executable uses x86-64-v3, also when a newer machine builds it (11.1, #4843).
    #[test]
    #[cfg(target_arch = "x86_64")]
    fn an_executable_uses_its_targets_instructions() {
        let isa = host_isa(true).unwrap();
        let on: Vec<String> = (isa.isa_flags().iter())
            .filter(|f| f.as_bool() == Some(true))
            .map(|f| f.name.to_owned())
            .collect();
        for name in [
            "has_avx",
            "has_avx2",
            "has_fma",
            "has_bmi2",
            "has_cmpxchg16b",
        ] {
            assert!(on.iter().any(|n| n == name), "{name} not in {on:?}");
        }
        assert!(!on.iter().any(|n| n.starts_with("has_avx512")), "{on:?}");
    }

    #[test]
    fn macho_object_inlines_pool_sites() {
        let program = Program::parse(ARMS).unwrap();
        let host = host_isa(true).unwrap();
        let triple = format!("{}-apple-darwin", host.triple().architecture);
        let isa = cranelift_codegen::isa::lookup(triple.parse().unwrap())
            .unwrap()
            .finish(host.flags().clone())
            .unwrap();
        let bytes = object_with(&program, None, isa, false).unwrap().0;
        let file = object::read::File::parse(bytes.as_slice()).unwrap();
        assert_eq!(file.format(), object::BinaryFormat::MachO);
        assert!(file.section_by_name("__eh_frame").is_none());
        for section in file.sections() {
            for (_, reloc) in section.relocations() {
                if let RelocationTarget::Symbol(index) = reloc.target() {
                    let name = file.symbol_by_index(index).unwrap().name().unwrap();
                    assert!(!name.ends_with("yan_rt_pool_begin"), "{name}");
                }
            }
        }
    }
}

/// The operands of a call of `f` that native code reads while compiling instead of passing to
/// yan-rt: the constant element size of `rt.list_at`, which it inlines (#3345), and of
/// `rt.list_push`, which LLVM's code opens (#4719).
fn compile_time_operands(f: RtFn) -> usize {
    match f {
        RtFn::ListAt | RtFn::ListPush => 1,
        _ => 0,
    }
}

/// The signature table agrees with the arity and results `yan-mir` gives every runtime function,
/// which the validator checks calls against (I104), so the two cannot drift (#3292 items 21, 28).
#[cfg(test)]
#[test]
fn every_runtime_function_is_declared_with_its_mir_arity() {
    assert_eq!(RT.len(), RtFn::MNEMONICS.len());
    for &(name, f) in RtFn::MNEMONICS {
        assert!(RT.contains(&f), "rt.{name} is not in RT");
        let (_, _, params, ret) = rt_fn(f);
        assert_eq!(
            params.len() + compile_time_operands(f),
            f.arity(),
            "rt.{name}"
        );
        assert_eq!(usize::from(ret.is_some()), f.results(), "rt.{name} results");
    }
}
