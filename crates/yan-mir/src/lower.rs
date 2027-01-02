//! Optimized Yan Core (`yan-opt`'s output, R771) to MIR.

use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

mod abort;
mod actor;
mod arena;
mod arms;
mod assert;
mod authority;
mod bigint;
mod by_ref;
mod by_value;
mod call;
mod callback;
mod chars;
mod civil;
mod closure_copy;
mod closure_entry;
mod cluster;
mod codec_layout;
mod collections;
mod compare;
mod consts;
mod contracts;
mod crypto_rand;
mod deadline;
mod eager_order;
mod encoding;
mod ending;
mod entry;
mod env;
mod error;
mod exits;
mod explore;
pub mod export;
mod extern_call;
mod fault;
mod fields;
mod found;
mod handler_id;
mod heap;
mod hook;
mod int_num;
mod int_sum;
mod iter;
mod jsonvalue;
mod knot;
mod lazy_item;
mod lent_key;
mod lets;
mod lit_pat;
mod literal;
mod literal_at;
mod log;
mod math;
mod measure;
mod merge;
mod metrics;
mod moves;
mod mutex;
mod once;
mod ordering;
mod overlay;
mod path;
mod pattern;
mod pipe;
mod proc;
mod profile;
mod prop;
mod ptr;
mod rand;
pub(crate) mod refusal;
mod regex;
mod replay;
mod reuse;
mod scope;
mod sets;
pub(super) mod shape;
mod show;
mod site;
mod sorted;
mod stmt;
mod storage;
mod strindex;
mod strview;
mod switch;
mod sync;
mod time;
mod unwind;
mod values;
mod view;
mod wide;
mod yan_handler;

use exits::Scope;
pub use shape::Shape;
use shape::*;

use yan_core::ast as y;
use yan_core::build_mode::BuildMode;
use yan_std::registry::{self, id};

use crate::layout::Spot;
use crate::*;

type R<T> = Result<T, String>;

fn unsupported<T>(what: impl std::fmt::Display) -> R<T> {
    Err(format!("{what} in native code"))
}

const I64: Ty = Ty::Int(IntTy {
    bits: 64,
    signed: true,
});

const DEQUE_IDS: &[registry::Id] = &[
    id::STD_PRELUDE_DEQUE,
    id::STD_COLLECTIONS_DEQUE_APPEND,
    id::STD_COLLECTIONS_DEQUE_APPENDLEFT,
    id::STD_COLLECTIONS_DEQUE_POP,
    id::STD_COLLECTIONS_DEQUE_POPLEFT,
    id::STD_COLLECTIONS_DEQUE_FIRST,
    id::STD_COLLECTIONS_DEQUE_LAST,
    id::STD_COLLECTIONS_DEQUE_EXTEND,
    id::STD_COLLECTIONS_DEQUE_ROTATE,
    id::STD_COLLECTIONS_DEQUE_CLEAR,
    id::STD_COLLECTIONS_DEQUE_MAXLEN,
    id::STD_COLLECTIONS_DEQUE_LEN,
    id::STD_COLLECTIONS_DEQUE_CONTAINS,
];

/// The kinds `RtFn::Select` takes, as `yan_rt::select` numbers them.
mod select_kind {
    pub const PERMUTATIONS: i64 = 0;
    pub const COMBINATIONS: i64 = 1;
    pub const WITH_REPLACEMENT: i64 = 2;
}

const ITERTOOLS_IDS: &[registry::Id] = &[
    id::STD_ITERTOOLS_PERMUTATIONS,
    id::STD_ITERTOOLS_COMBINATIONS,
    id::STD_ITERTOOLS_COMBINATIONS_WITH_REPLACEMENT,
    id::STD_ITERTOOLS_PRODUCT,
    id::STD_ITERTOOLS_PAIRWISE,
    id::STD_ITERTOOLS_ACCUMULATE,
];

pub(crate) type Fields = Vec<(String, Shape)>;

pub(crate) fn zero(t: Ty) -> Operand {
    match t {
        Ty::Int(_) | Ty::Ptr => Operand::Int(0),
        Ty::F64 => Operand::F64(0.0),
        Ty::Bool => Operand::Bool(false),
        Ty::Unit => Operand::Unit,
    }
}

/// What the drop of a type runs before it drops the type's fields.
#[derive(Clone)]
enum DropBody {
    /// The `drop` of its impl, by definition.
    Def(usize),
    /// The extern function that frees an `Owned` (12.5).
    Extern(String),
}

#[derive(Clone)]
struct Sig {
    params: Vec<(y::Conv, Shape)>,
    /// The declared result.
    ok: Shape,
    /// What the function returns: `ok`, or `Result[ok, E]` for `fail E`.
    ret: Shape,
    fails: bool,
}

impl Sig {
    fn inout(&self) -> Vec<Ty> {
        self.params
            .iter()
            .filter(|(c, _)| *c == y::Conv::Inout)
            .flat_map(|(_, s)| s.tys())
            .collect()
    }
}

/// The MIR of `m`, or what it uses that native code cannot run yet.
pub fn lower(m: &y::Module) -> R<Program> {
    lower_reporting(m).map(|(p, _)| p)
}

/// [`lower`], with the plain `par` blocks whose arms stay off the worker pool.
pub fn lower_reporting(m: &y::Module) -> R<(Program, Vec<crate::pool::Inline>)> {
    lower_in(m, m, BuildMode::CheckedAll, Made::Program)
}

/// [`lower_reporting`] for build mode `mode`, which decides which contracts run (8.5), of `m`
/// optimized from `written`, the checked module, whose item hashes a failing check names (R796).
pub fn lower_in(
    m: &y::Module,
    written: &y::Module,
    mode: BuildMode,
    made: Made,
) -> R<(Program, Vec<crate::pool::Inline>)> {
    let mut types = Types {
        recs: HashMap::new(),
        sums: HashMap::new(),
        externs: crate::ffi::collect(m),
        ctors: yan_check::own::ctors(&m.items),
        captures: yan_core::bindings::module_capture_types(m),
        known: yan_check::known::variants(m),
        layouts: crate::layout::Declared::of(&m.items),
        traits: (m.items.iter())
            .filter(|it| !yan_core::trait_call::is_std_declaration(it))
            .filter_map(|it| match &it.kind {
                y::ItemKind::Trait(t) => Some(t.path.join(".")),
                _ => None,
            })
            .collect(),
    };
    let mut defs = Vec::new();
    let mut by_name = HashMap::new();
    let ids = yan_core::hash::Identities::of(written).map_err(|e| e.to_string())?;
    let mut item_hashes = Vec::new();
    let mut sources = Vec::new();
    let mut consts = Vec::new();
    let mut drops = HashMap::new();
    let mut allocators = HashMap::new();
    for i in &m.items {
        let ih = ids.get(i).map(|h| h.group.to_hex().to_string());
        let (f, args) = match &i.kind {
            y::ItemKind::Fn(f) => (f, &[][..]),
            y::ItemKind::Inst(i) => (&i.def, &i.args[..]),
            y::ItemKind::Record(r) => {
                types.recs.insert(r.path.last().expect("named"), r);
                continue;
            }
            y::ItemKind::Sum(s) => {
                types.sums.insert(s.path.last().expect("named"), s);
                continue;
            }
            y::ItemKind::Const(c) => {
                consts.push(c);
                continue;
            }
            y::ItemKind::Extern(x) => {
                for (t, free) in yan_core::facts::owned(x) {
                    drops.insert(yan_core::type_text(t), DropBody::Extern(free));
                }
                continue;
            }
            y::ItemKind::Trait(_) | y::ItemKind::Lazy(_) => continue,
            y::ItemKind::Impl(im) => {
                let ty = yan_core::type_text(&im.for_ty);
                if im.trait_.path.last().is_some_and(|t| t == "Drop") {
                    drops.insert(ty.clone(), DropBody::Def(defs.len()));
                }
                let allocates = im.is_unsafe && im.trait_.path == ["Allocator"];
                for f in &im.fns {
                    if allocates {
                        allocators.insert(defs.len(), ty.clone());
                    }
                    authority::register_method(&mut by_name, &ty, im, f, defs.len());
                    // A method's checks name its impl, as on the interpreter.
                    item_hashes.push(ih.clone());
                    sources.push(None);
                    defs.push(f);
                }
                continue;
            }
            _ => return unsupported(format!("item at line {}", i.span.line)),
        };
        if f.body.is_none() {
            continue;
        }
        if let Some(t) = f.tparams.first() {
            return Err(format!(
                "internal error: type parameter `{}` of `{}` reached yan-mir",
                t.name,
                f.path.join(".")
            ));
        }
        by_name.insert(key(&f.path, args), defs.len());
        item_hashes.push(ih);
        sources.push(Some(f.path.join(".")));
        defs.push(f);
    }
    let main = match made {
        Made::Program => Some(*by_name.get("main").ok_or("no `fn main` in the module")?),
        Made::Library => None,
    };
    // Nothing calls a program by a C name.
    let exported = match made {
        Made::Program => Vec::new(),
        Made::Library => export::of(m),
    };
    let costing = defs.iter().any(|f| {
        f.contracts
            .iter()
            .any(|k| matches!(k, y::Contract::Cost { .. }))
    });
    let raw_ptrs = ptr::takes_list_ptr(&defs);
    let points = raw_ptrs || ptr::takes_ptr(&defs);
    let mono = RefCell::new(Mono {
        defs,
        item_hashes,
        sources,
        by_name,
        drops,
        insts: HashMap::new(),
        sigs: Vec::new(),
        todo: Vec::new(),
        thunks: HashMap::new(),
        callbacks: HashMap::new(),
        walks: HashMap::new(),
        chan_layouts: HashMap::new(),
        costing,
        raw_ptrs,
        points,
        checks_ensures: mode.checks_ensures(),
        consts,
        lazies: lazy_item::Items::of(m),
        traits: yan_core::trait_call::Traits::of(m),
    });
    let main = main.map(|main| {
        let main = mono.borrow_mut().instance(&types, main)?;
        let fails = mono.borrow().sigs[main as usize].fails;
        R::Ok(match fails {
            true => mono.borrow_mut().entry(main),
            false => main,
        })
    });
    let main = main.transpose()?;
    let mut exports = Vec::new();
    // What is refused here, `yan build` reports (`refused_exports`).
    for e in exported {
        let Ok(sig) = e.sig else { continue };
        let mut mono = mono.borrow_mut();
        for (symbol, form) in export::frees(e.symbol, &sig) {
            let func = mono.c_entry(callback::Entry::Free(form, symbol.clone()));
            exports.push(crate::Export {
                symbol,
                func,
                world: false,
            });
        }
        let def = mono.by_name[&key(&e.f.path, &[])];
        let to = mono.instance(&types, def)?;
        let world = sig.takes_world();
        let func = mono.c_entry(callback::Entry::Export(sig, to));
        exports.push(crate::Export {
            symbol: e.symbol.to_owned(),
            func,
            world,
        });
    }
    let mut prog = Program {
        funcs: Vec::new(),
        main,
        exports,
        strings: Vec::new(),
    };
    // The functions that are copied for each function they are given (10.4).
    let mut specialized = HashSet::new();
    // Instances are lowered in id order; lowering one can add more.
    while prog.funcs.len() < mono.borrow().todo.len() {
        let me = prog.funcs.len();
        let todo = mono.borrow().todo[me].clone();
        let func = match todo {
            Todo::Def(def, served) => {
                let f: &y::FnDef = mono.borrow().defs[def];
                let item = mono.borrow().item_hashes[def].clone();
                let comptime = |p: &y::Param| matches!(p, y::Param::Value { comptime: true, .. });
                if f.params.iter().any(comptime) {
                    specialized.insert(me as FuncId);
                }
                let func =
                    Fn::new(&mono, &types, &mut prog.strings, me).func_located(f, item, &served)?;
                crate::Func {
                    allocator: allocators.get(&def).cloned(),
                    ..func
                }
            }
            Todo::Closure(c, caps, tys, grants) => {
                Fn::new(&mono, &types, &mut prog.strings, me).closure(c, caps, tys, grants)?
            }
            Todo::Thunk(k, s) => Fn::new(&mono, &types, &mut prog.strings, me).thunk(k, &s),
            Todo::Callback(c) => Fn::new(&mono, &types, &mut prog.strings, me).callback(&c)?,
            Todo::Walk(w, s) => Fn::new(&mono, &types, &mut prog.strings, me).walk(w, &s)?,
            Todo::Entry(main) => Fn::new(&mono, &types, &mut prog.strings, me).entry(main)?,
        };
        prog.funcs.push(func);
    }
    prog.funcs.iter_mut().for_each(Func::keep_read_lists);
    crate::co::run(&mut prog);
    crate::known::run(&mut prog, &specialized);
    let inline = crate::pool::run(&mut prog);
    heap::host_calls(&mut prog);
    Ok((prog, inline))
}

/// How a call names a definition: its path, then an instance's arguments (R772).
fn key(path: &[String], args: &[y::TArg]) -> String {
    let mut k = path.join(".");
    if !args.is_empty() {
        let args: Vec<String> = args
            .iter()
            .map(|a| match a {
                y::TArg::Type(t) => yan_core::type_text(t),
                y::TArg::Nat(n) => n.clone(),
            })
            .collect();
        k += &format!("[{}]", args.join(", "));
    }
    k
}

/// The worklist that lowers each reached definition once, in order. `yan-opt` has already
/// replaced generic definitions by instances.
struct Mono<'m> {
    defs: Vec<&'m y::FnDef>,
    /// The identity hash of each definition's item, in hex, when a contract needs it (R882).
    item_hashes: Vec<Option<String>>,
    /// The function each definition instantiates, for a recursive call's measure (R1456);
    /// `None` for a method.
    sources: Vec<Option<String>>,
    by_name: HashMap<String, usize>,
    /// What the drop of each type that has its own runs, by the type's text.
    drops: HashMap<String, DropBody>,
    /// By definition and who serves each handler it takes.
    insts: HashMap<(usize, Vec<Served>), FuncId>,
    sigs: Vec<Sig>,
    /// What each instance lowers, in id order.
    todo: Vec<Todo<'m>>,
    /// The actor thunks made, by kind and shape (`actor.rs`).
    thunks: HashMap<(actor::Thunk, Shape), FuncId>,
    callbacks: HashMap<callback::Entry, FuncId>,
    /// The walks made, by walk and type (`knot.rs`).
    walks: HashMap<(knot::Walk, Shape), FuncId>,
    chan_layouts: HashMap<String, usize>,
    /// Some function has a `cost` bound, so every function counts steps and allocations.
    costing: bool,
    /// Some function takes a `Ptr` into a list, so `let` bindings mark the lists they own (`lets`).
    raw_ptrs: bool,
    /// Whether some function takes a `Ptr` to a value of the program, through which any call may write to it.
    points: bool,
    /// Whether `ensures`, `invariant` and `decreases` run in this build mode (8.5).
    checks_ensures: bool,
    consts: Vec<&'m y::Const>,
    lazies: lazy_item::Items<'m>,
    /// The traits a call through a bound names (`Same.same`, #2679).
    traits: yan_core::trait_call::Traits,
}

/// A closure capture carries the identity of any handler in its slots.
#[derive(Clone)]
struct Capture {
    name: String,
    shape: Shape,
    handler: Option<&'static str>,
    served: Served,
    /// The environment holds the address of its cell (`by_ref.rs`), not its words.
    by_ref: bool,
}

#[derive(Clone)]
enum Todo<'m> {
    /// A definition, and who serves each handler it takes: empty where nothing is known.
    Def(usize, Vec<Served>),
    /// A closure body with its captures' names and types, read from the block in its first
    /// parameter, and the captures' declared types where known.
    Closure(&'m y::Closure, Vec<Capture>, Tys<'m>, authority::Bindings),
    /// An actor thunk (`actor.rs`).
    Thunk(actor::Thunk, Shape),
    /// What C calls for a closure it was passed (`callback.rs`).
    Callback(callback::Entry),
    /// A walk over a recursive type (`knot.rs`).
    Walk(knot::Walk, Shape),
    /// The entry that reports a failing `main`.
    Entry(FuncId),
}

impl Mono<'_> {
    /// The instance of `def` whose handlers may be any.
    fn instance(&mut self, types: &Types, def: usize) -> R<FuncId> {
        self.instance_for(types, def, Vec::new())
    }

    /// The instance of `def` where `served` says who serves each handler it takes, in the order
    /// of its parameters. Where nothing is known of any, that is the one of [`Self::instance`].
    fn instance_for(&mut self, types: &Types, def: usize, mut served: Vec<Served>) -> R<FuncId> {
        if served.iter().all(|s| *s == Served::Any) {
            served.clear();
        }
        let key = (def, served);
        if let Some(&id) = self.insts.get(&key) {
            return Ok(id);
        }
        let f = self.defs[def];
        let ok = types.shape(&f.ret)?;
        let sig = Sig {
            params: params(types, f)?
                .into_iter()
                .map(|(_, c, t)| Ok((c, types.shape(&t)?)))
                .collect::<R<_>>()?,
            ret: match &f.fail {
                Some(e) => result(ok.clone(), types.shape(e)?),
                None => ok.clone(),
            },
            ok,
            fails: f.fail.is_some(),
        };
        let id = self.sigs.len() as FuncId;
        self.sigs.push(sig);
        self.todo.push(Todo::Def(def, key.1.clone()));
        self.insts.insert(key, id);
        Ok(id)
    }
}

/// A `Rand` or `Fs` capability parameter is a real parameter in native code: the handler's index
/// in `yan_rt::rand` or `yan_rt::fshandler`. `main`'s is the OS one (0), bound in its body.
/// So is one of a trait that the module declares ([`USER`]). Other capabilities are ambient.
fn handler_cap<'p>(types: &Types, p: &'p y::Param) -> Option<(&'p str, &'static str)> {
    match p {
        y::Param::Cap { name, ty }
            if yan_core::sharing::declared_by(&ty.path, &types.traits).is_some() =>
        {
            Some((name, USER))
        }
        y::Param::Cap { name, ty } => match ty.path.as_slice() {
            [t] => Some((name, built_in_handler(t)?)),
            _ => None,
        },
        _ => None,
    }
}

/// The interface `name`, of a built-in capability that has a handler in native code.
pub(crate) fn built_in_handler(name: &str) -> Option<&'static str> {
    const ALL: [&str; 10] = [
        "Rand",
        "Fs",
        "Log",
        "Metrics",
        "Env",
        "Time",
        "Proc",
        "Io",
        "CryptoRand",
        "Fault",
    ];
    ALL.into_iter().find(|n| *n == name)
}

/// The parameters of `f` that are handlers in native code.
fn handler_params<'p>(
    types: &'p Types,
    f: &'p y::FnDef,
) -> impl Iterator<Item = (&'p str, &'static str)> {
    f.params.iter().filter_map(|p| handler_cap(types, p))
}

/// The kind of the handler of a user capability, one word like the others (`yan_handler`).
const USER: &str = "i64";

fn rand_cap<'p>(types: &Types, p: &'p y::Param) -> Option<&'p str> {
    handler_cap(types, p)
        .filter(|(_, k)| *k == "Rand")
        .map(|(n, _)| n)
}

fn handler_type(kind: &str) -> y::Type {
    y::Type::Named(y::Named {
        path: vec![kind.to_owned()],
        args: Vec::new(),
    })
}

fn value_tys(ps: &[y::Param]) -> Tys<'_> {
    ps.iter()
        .filter_map(|p| match p {
            y::Param::Value { name, ty, .. } => Some((name.clone(), ty)),
            y::Param::Cap { .. } => None,
        })
        .collect()
}

fn params<'f>(types: &Types, f: &'f y::FnDef) -> R<Vec<(&'f str, y::Conv, y::Type)>> {
    let caps = f
        .params
        .iter()
        .filter_map(|p| handler_cap(types, p))
        .filter(|_| f.path != ["main"])
        .map(|(n, k)| Some(Ok((n, y::Conv::Let, handler_type(k)))));
    let values = f.params.iter().filter_map(|p| match p {
        y::Param::Value {
            comptime: true, ty, ..
        } if !matches!(ty, y::Type::Fn(_)) => Some(unsupported("a comptime parameter")),
        y::Param::Value { name, ty, conv, .. } => Some(Ok((name.as_str(), *conv, ty.clone()))),
        y::Param::Cap { .. } => None,
    });
    caps.map(|c| c.expect("some")).chain(values).collect()
}

/// The spellings an `impl` for a built-in type may use for a value of `shape`.
fn builtin_names(shape: &Shape) -> Vec<String> {
    let own = |n: &str| vec![n.to_owned()];
    match shape {
        Shape::Scalar(Ty::Int(IntTy { bits, signed })) => {
            let name = format!("{}{bits}", if *signed { 'i' } else { 'u' });
            match (bits, signed) {
                (64, true) => vec!["int".into(), name],
                _ => vec![name],
            }
        }
        Shape::Scalar(Ty::F64) => vec!["float".into(), "f64".into()],
        Shape::Scalar(Ty::Bool) => own("bool"),
        Shape::Str => vec!["str".into(), "Str".into()],
        Shape::Char => own("char"),
        _ => Vec::new(),
    }
}

fn literal_names(l: &y::Literal) -> Vec<String> {
    match l {
        y::Literal::Int(_) => vec!["int".into(), "i64".into()],
        y::Literal::Float(_) => vec!["float".into(), "f64".into()],
        y::Literal::Str(_) => vec!["str".into(), "Str".into()],
        y::Literal::Char(_) => vec!["char".into()],
        y::Literal::Bool(_) => vec!["bool".into()],
        y::Literal::Unit => Vec::new(),
    }
}

fn scalar_ty(name: &str) -> Option<Ty> {
    let int = |bits, signed| Some(Ty::Int(IntTy { bits, signed }));
    match name {
        "i8" => int(8, true),
        "i16" => int(16, true),
        "i32" => int(32, true),
        "i64" => int(64, true),
        "u8" => int(8, false),
        "u16" => int(16, false),
        "u32" => int(32, false),
        "u64" | "Addr" => int(64, false),
        "f64" => Some(Ty::F64),
        "bool" => Some(Ty::Bool),
        "Unit" => Some(Ty::Unit),
        _ => {
            let (signed, bits) = yan_std::intrinsics::wide(name)?;
            int(bits, signed)
        }
    }
}

/// `<op>_<ty>` as an op and its operand type.
fn scalar(path: &str) -> Option<(ScalarOp, Option<Ty>)> {
    use ScalarOp::*;
    if path == "exclusive_check" {
        return Some((Exclusive, None));
    }
    if let Some((kind, from, to)) = yan_std::intrinsics::conversion(path) {
        let (Ty::Int(from), Ty::Int(to)) = (scalar_ty(from)?, scalar_ty(to)?) else {
            return None;
        };
        let op = match kind {
            "wrap_as" => WrapAs(to),
            "sat_as" => SatAs(to),
            _ => CheckedAs(to),
        };
        return Some((op, Some(Ty::Int(from))));
    }
    let (op, ty) = path.rsplit_once('_')?;
    let op = match op {
        "add_checked" => AddChecked,
        "sub_checked" => SubChecked,
        "mul_checked" => MulChecked,
        "floordiv" => FloorDiv,
        "mod" => Mod,
        "div" => Div,
        "and" => And,
        "or" => Or,
        "xor" => Xor,
        "not" => Not,
        "shl" => Shl,
        "shr" => Shr,
        "wrapping_shl" => WrappingShl,
        "rotate_left" => RotateLeft,
        "rotate_right" => RotateRight,
        "count_ones" => CountOnes,
        "count_zeros" => CountZeros,
        "leading_zeros" => LeadingZeros,
        "trailing_zeros" => TrailingZeros,
        "bit_width" => BitWidth,
        "swap_bytes" => SwapBytes,
        "reverse_bits" => ReverseBits,
        "is_power_of_two" => IsPowerOfTwo,
        "add" => Add,
        "sub" => Sub,
        "mul" => Mul,
        "eq" => Eq,
        "ne" => Ne,
        "lt" => Lt,
        "le" => Le,
        "gt" => Gt,
        "ge" => Ge,
        _ => return None,
    };
    let ty = scalar_ty(ty)?;
    // Byte order is undefined for a partial byte (R681 does not say).
    if let (SwapBytes, Ty::Int(t)) = (op, ty)
        && t.bits % 8 != 0
    {
        return None;
    }
    Some((op, Some(ty)))
}

pub(crate) fn parse_int(s: &str) -> R<i128> {
    y::int_value(s).ok_or_else(|| format!("integer literal `{s}`"))
}

/// A part of a match's scrutinee: its first slot and its shape.
#[derive(Clone)]
struct Occ {
    at: usize,
    shape: Shape,
}

/// A row of a match's clause matrix: one pattern per column, and the names bound so far.
#[derive(Clone)]
struct Row<'p> {
    pats: Vec<&'p y::Pat>,
    arm: usize,
    binds: Vec<(&'p str, Occ)>,
}

/// A block that reaches a match arm, and the slots each name binds there.
type Leaf = (BlockId, Vec<(String, Vec<Operand>, Shape)>);

static WILD: y::Pat = y::Pat::Wild;

/// The patterns for the fields `names` of a record, tuple or variant pattern.
fn sub_pats<'p>(p: &'p y::Pat, names: &[&str]) -> R<Vec<&'p y::Pat>> {
    match p {
        y::Pat::Wild | y::Pat::Bind(_) | y::Pat::Ctor { fields: None, .. } => {
            Ok(vec![&WILD; names.len()])
        }
        y::Pat::Tuple(ps) if ps.len() == names.len() => Ok(ps.iter().collect()),
        y::Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => Ok(names
            .iter()
            .map(|n| fs.iter().find(|(f, _)| f == n).map_or(&WILD, |(_, p)| p))
            .collect()),
        _ => unsupported("this pattern"),
    }
}

#[derive(Clone)]
struct Var {
    locals: Vec<Local>,
    shape: Shape,
    handler: Option<&'static str>,
    served: Served,
}

/// Who serves the operations of a handler, as far as is known where the code is lowered (7.3).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
enum Served {
    #[default]
    Any,
    /// A handler of the host: `yan_rt`'s own, or one that it made.
    Host,
    /// A handler written in Yan, of the type at this place among `handler_types`.
    Yan(usize),
}

/// Where a place's slots are.
#[derive(Clone)]
enum At {
    Reg(Vec<Local>),
    /// Images: slots from a word on in the block at `ptr`.
    Words(Operand, u32),
    /// An element of a list, or a `Ptr`'s pointee, at `ptr`, laid out in bytes (`crate::layout`):
    /// one place a slot.
    Mem(Operand, Vec<Spot>),
    /// The byte `k` of `block`, which a `MutView[u8]` of the given kind borrows (`run_at`).
    Byte {
        block: Operand,
        kind: Operand,
        k: Operand,
    },
}

impl At {
    /// The `w` slots from slot `start` on.
    fn part(&self, start: usize, w: usize) -> At {
        match self {
            At::Reg(ls) => At::Reg(ls[start..start + w].to_vec()),
            At::Words(p, word) => At::Words(p.clone(), word + start as u32),
            At::Mem(p, cells) => At::Mem(p.clone(), cells[start..start + w].to_vec()),
            At::Byte { .. } => self.clone(),
        }
    }
}

type Tys<'m> = HashMap<String, &'m y::Type>;

struct Fn<'a, 'm> {
    mono: &'a RefCell<Mono<'m>>,
    types: &'a Types<'m>,
    strings: &'a mut Vec<String>,
    me: usize,
    locals: Vec<Ty>,
    names: HashMap<String, Var>,
    /// The sides of each comparison result bound by `let`, for `assert` panics (R796), and the
    /// type the call names (`std.cmp.ne[T]`), the type of both sides (`lower::assert`).
    cmps: HashMap<String, ([y::Atom; 2], Option<&'m y::Type>)>,
    /// Temps bound by a projection (`&place` arguments): they alias the place, so storing one
    /// back must not drop the place's old value.
    projected: HashMap<String, y::Place>,
    /// Each `let` of a variant of `math.Round`, and its tag. A std default beside a module's own
    /// `Round` is one (#4125).
    rounds: HashMap<String, (Local, i128)>,
    /// What names bound by a projection stand for (`yan_check::own`), for `Inst::Move`.
    views: yan_check::own::Views,
    /// The `let` bindings in scope that own their value (`lets`).
    lets: HashSet<String>,
    /// Declared types of parameters, captures and `let` names, to resolve a generic payload's
    /// copy-ness in a pattern (`own::pat_views`).
    tys: Tys<'m>,
    caps: authority::Bindings,
    /// The hex identity hash of the function's item, for `contract` panics.
    item: Option<String>,
    /// `ensures` predicates with their clause position, checked at every normal return (R882).
    ensures: contracts::Ensures,
    /// The `inout` parameters' slots, returned with every result.
    inout: Vec<Local>,
    /// The names that a closure of the body captures by reference, and where they live
    /// (`by_ref.rs`).
    by_ref: HashSet<String>,
    cells: Vec<by_ref::Cell>,
    /// The names the `par` arm being lowered reads.
    arm_reads: Option<HashSet<String>>,
    blocks: Vec<Block>,
    done: Vec<bool>,
    cur: BlockId,
    scopes: Vec<Scope>,
    /// The line of the statement being lowered.
    line: u32,
    /// The first local of each `par concurrent` branch enclosing the code being lowered,
    /// outermost first: a name whose locals start below `task_starts[d]` was bound outside the
    /// branch at depth `d + 1`.
    task_starts: Vec<Local>,
    /// Per entry of `task_starts`: whether it is an arm of a plain `par` (no scheduler).
    frame_plain: Vec<bool>,
    /// Lazy `iter` pipelines by the name they are bound to (`pipe.rs`).
    pipes: HashMap<String, pipe::Lazy>,
    /// Closure literals by the name they are bound to, for the eager `iter` adapters.
    closures: eager_order::Literals<'m>,
    keys: lent_key::Keys,
    literals: literal::Literals,
    finds: found::Finds,
    /// Set for the branch of an `if`, which starts with what was found before it.
    found_stays: bool,
    /// Names of an enclosing frame whose `drop` in a branch waits for the exit that follows.
    deferred: Vec<y::Dropped>,
    /// The drop list of the `?` being lowered, for a capability operation whose replay can diverge.
    replay_drops: Vec<y::Dropped>,
    /// Each flagged local to its drop flag (5.3).
    flags: HashMap<String, String>,
    /// Whether the program counts steps and allocations for `cost` bounds (R610).
    costing: bool,
    /// Whether `ensures`, `invariant` and `decreases` run in this build mode (8.5).
    checks_ensures: bool,
    /// The tokens of this function's `cost` counters, ended on every exit.
    cost_tokens: Vec<Operand>,
    pinned: Vec<Pin>,
    /// As in [`Func::lists`].
    lists: Vec<Local>,
    /// The values in memory whose slots share it, so that no pin can name them.
    shared: Vec<overlay::Shared>,
    /// The supervisor scope depth this function's `with supervisor` scopes end at (`actor.rs`).
    sup_depth: Option<Local>,
    /// As `sup_depth`, for `with deadline` scopes (`deadline.rs`).
    deadline_depth: Option<Local>,
    /// The `shield` blocks open at this point of the function (R812).
    shields: u32,
    /// Who serves the handler parameters of this function, where that is known.
    served: HashMap<String, Served>,
    /// The host handlers bound at entry to `main`, by name and capability trait.
    host_handlers: Vec<(String, &'static str)>,
    /// Whether the function is the program's `main`, and whether the statement being lowered is
    /// a drop with which it ends.
    is_main: bool,
    ends: bool,
    /// The names of `Rand` handlers, which a `par` splits per branch.
    rands: Vec<String>,
    /// Whether the codec rejected a value of the call through `Remote` being made (`cluster.rs`).
    /// Set while a hooked capability operation lowers its live path (`hook.rs`).
    hooking: bool,
    mismatch: Option<Local>,
    /// The `unreachable` panic every `Switch` of the function leaves to when its index is out of
    /// range (`switch.rs`).
    unreachable: Option<BlockId>,
}

impl<'a, 'm> Fn<'a, 'm> {
    fn new(
        mono: &'a RefCell<Mono<'m>>,
        types: &'a Types<'m>,
        strings: &'a mut Vec<String>,
        me: usize,
    ) -> Self {
        Fn {
            mono,
            types,
            strings,
            me,
            locals: Vec::new(),
            names: HashMap::new(),
            cmps: HashMap::new(),
            projected: HashMap::new(),
            rounds: HashMap::new(),
            views: HashMap::new(),
            lets: HashSet::new(),
            tys: HashMap::new(),
            caps: Default::default(),
            item: None,
            ensures: contracts::Ensures::default(),
            inout: Vec::new(),
            by_ref: HashSet::new(),
            cells: Vec::new(),
            arm_reads: None,
            blocks: Vec::new(),
            done: Vec::new(),
            cur: 0,
            scopes: Vec::new(),
            line: 0,
            task_starts: Vec::new(),
            frame_plain: Vec::new(),
            pipes: HashMap::new(),
            closures: Default::default(),
            keys: lent_key::Keys::default(),
            literals: literal::Literals::default(),
            finds: found::Finds::default(),
            found_stays: false,
            deferred: Vec::new(),
            replay_drops: Vec::new(),
            flags: HashMap::new(),
            costing: mono.borrow().costing,
            checks_ensures: mono.borrow().checks_ensures,
            cost_tokens: Vec::new(),
            pinned: Vec::new(),
            lists: Vec::new(),
            shared: Vec::new(),
            sup_depth: None,
            deadline_depth: None,
            shields: 0,
            served: HashMap::new(),
            host_handlers: Vec::new(),
            is_main: false,
            ends: false,
            rands: Vec::new(),
            hooking: false,
            mismatch: None,
            unreachable: None,
        }
    }

    fn sig(&self, f: FuncId) -> Sig {
        self.mono.borrow().sigs[f as usize].clone()
    }

    fn shape(&self, t: &y::Type) -> R<Shape> {
        self.types.shape(t)
    }

    /// The instance a call names, if it names a function of this module.
    fn callee(&self, c: &y::Call) -> R<Option<FuncId>> {
        let found = self
            .mono
            .borrow()
            .by_name
            .get(&key(&c.path, &c.targs))
            .copied();
        let Some(def) = found.or_else(|| self.method_def(c)) else {
            return Ok(None);
        };
        let served = self.served_args(def, c);
        let mut mono = self.mono.borrow_mut();
        mono.instance_for(self.types, def, served).map(Some)
    }

    fn func(mut self, f: &'m y::FnDef, item: Option<String>, served: &[Served]) -> R<Func> {
        self.line = f.name_span.line;
        self.item = item;
        let names: Vec<&str> = params(self.types, f)?
            .into_iter()
            .map(|(n, ..)| n)
            .collect();
        let body = f.body.as_ref().expect("filtered on body");
        self.tys = value_tys(&f.params);
        self.caps = authority::bindings(&f.params);
        self.rands = f
            .params
            .iter()
            .filter_map(|p| rand_cap(self.types, p))
            .map(str::to_owned)
            .collect();
        self.is_main = f.path == ["main"];
        if self.is_main {
            self.host_handlers = f
                .params
                .iter()
                .filter_map(|p| handler_cap(self.types, p))
                .map(|(n, kind)| (n.to_owned(), kind))
                .collect();
        }
        self.served = handler_params(self.types, f)
            .map(|(n, _)| n.to_owned())
            .zip(served.iter().copied())
            .collect();
        self.flags = yan_check::drop_flags(&self.types.ctors, &f.params, body);
        let mut out = self.body(
            &f.path.join("."),
            &names,
            &f.params,
            &f.contracts,
            body,
            closure_entry::Env::default(),
        )?;
        out.unsafe_fn = f.is_unsafe;
        Ok(out)
    }

    /// With `captures`, the first parameter is their block (`closure_entry`).
    fn body(
        mut self,
        name: &str,
        param_names: &[&str],
        params: &[y::Param],
        contracts: &[y::Contract],
        body: &'m y::Block,
        captures: closure_entry::Env,
    ) -> R<Func> {
        let sig = self.sig(self.me as FuncId);
        let mut env = None;
        for (name, (conv, shape)) in param_names.iter().zip(&sig.params) {
            let mut v = self.var(shape.clone());
            v.handler = handler_id::param_handler(self.types, params, name);
            v.served = self.served.get(*name).copied().unwrap_or_default();
            if *conv == y::Conv::Inout {
                self.inout.extend(&v.locals);
            }
            if name.is_empty() {
                env = Some(Operand::Local(v.locals[0]));
            } else {
                self.keys.held.insert((*name).to_owned());
                self.names.insert((*name).to_owned(), v);
            }
        }
        let n_params = self.locals.len() as u32;
        let mut ret = sig.ret.tys();
        ret.extend(sig.inout());
        self.cur = self.block_new();
        self.by_ref = yan_core::facts::by_ref_captures(body);
        for name in param_names {
            if let Some(v) = self.names.get(*name).cloned() {
                self.share(name, &v);
            }
        }
        self.bind_consts()?;
        for (n, kind) in std::mem::take(&mut self.host_handlers) {
            let mut var = self.var(Shape::Scalar(I64));
            var.handler = Some(kind);
            var.served = Served::Host;
            self.copy_to(&var.locals.clone(), vec![Operand::Int(0)]);
            self.names.insert(n, var);
        }
        if let Some(env) = env {
            self.bind_captures(env, captures);
        }
        let mut clause = 0;
        for c in contracts {
            match c {
                y::Contract::Requires(e) => {
                    self.check_clause(e, clause, "contract")?;
                    clause += 1;
                }
                y::Contract::Ensures(e) => {
                    if self.checks_ensures {
                        self.ensures.clauses.push((e.clone(), clause));
                    }
                    clause += 1;
                }
                y::Contract::Cost { steps, alloc } => {
                    // Both bounds are evaluated before either counter starts.
                    let mut begins = Vec::new();
                    for (r, e) in [(0, steps), (1, alloc)] {
                        if let Some(e) = e {
                            begins.push((r, self.expr_of(e, I64)?));
                        }
                    }
                    for (r, b) in begins {
                        let t = self.rt(
                            RtFn::CostBegin,
                            I64,
                            vec![Operand::Int(r), b, Operand::Int(clause)],
                        );
                        self.cost_tokens.push(t);
                    }
                    clause += 1;
                }
                _ => {}
            }
        }
        self.fn_measure(contracts, body, clause)?;
        self.bind_olds()?;
        self.block(body)?;
        self.finish(Term::Panic("unreachable"));
        self.free_cells();
        self.keep_shared(n_params);
        Ok(Func {
            unsafe_fn: false,
            allocator: None,
            name: name.to_owned(),
            params: n_params,
            inout: self.inout,
            ret,
            locals: self.locals,
            pinned: self.pinned,
            lists: self.lists,
            blocks: self.blocks,
        })
    }

    fn local(&mut self, t: Ty) -> Local {
        self.locals.push(t);
        self.locals.len() as Local - 1
    }

    fn var(&mut self, shape: Shape) -> Var {
        let locals: Vec<Local> = shape.tys().into_iter().map(|t| self.local(t)).collect();
        let lists = shape.lists().into_iter().map(|i| locals[i]);
        self.lists.extend(lists);
        Var {
            locals,
            shape,
            handler: None,
            served: Served::Any,
        }
    }

    fn block_new(&mut self) -> BlockId {
        self.blocks.push(Block {
            insts: Vec::new(),
            lines: Vec::new(),
            term: Term::Panic("unreachable"),
        });
        self.done.push(false);
        self.blocks.len() as BlockId - 1
    }

    fn emit(&mut self, i: Inst) {
        // A call is a step and a fresh or grown block an `alloc` (R487, R925).
        let step = self.costing && matches!(i, Inst::Call { .. } | Inst::CallIndirect { .. });
        let alloc = self.costing && matches!(&i, Inst::Rt { f, .. } if f.allocates());
        if step {
            self.count(0);
        }
        self.push(i);
        if alloc {
            self.count(1);
        }
    }

    fn push(&mut self, i: Inst) {
        let sync = self.synced(&i);
        self.push_one(i);
        for i in sync {
            self.push_one(i);
        }
    }

    fn push_one(&mut self, i: Inst) {
        let b = &mut self.blocks[self.cur as usize];
        b.insts.push(i);
        b.lines.push(self.line);
    }

    /// One more of `resource` (0 steps, 1 alloc) against the running `cost` bounds.
    fn count(&mut self, resource: i128) {
        self.push(Inst::Rt {
            dst: None,
            f: RtFn::CostCount,
            args: vec![Operand::Int(resource), Operand::Int(1)],
        });
    }

    /// A loop back edge is a step (R487).
    fn back_edge(&mut self) {
        if self.costing {
            self.count(0);
        }
    }

    /// End this function's `cost` counters before it leaves.
    fn end_costs(&mut self) {
        if let Some(t) = self.cost_tokens.first().cloned() {
            self.push(Inst::Rt {
                dst: None,
                f: RtFn::CostEnd,
                args: vec![t],
            });
        }
    }

    /// End the current block with `t` unless it already ended.
    fn finish(&mut self, t: Term) {
        let c = self.cur as usize;
        if !self.done[c] {
            self.blocks[c].term = t;
            self.done[c] = true;
        }
    }

    /// End the current block with `t` and continue in a new, unreachable one.
    fn end(&mut self, t: Term) {
        self.finish(t);
        self.cur = self.block_new();
    }

    fn goto(&mut self, b: BlockId) {
        self.finish(Term::Jump(b));
        self.cur = b;
    }

    fn branch(&mut self, cond: Operand) -> (BlockId, BlockId) {
        let (t, e) = (self.block_new(), self.block_new());
        self.finish(Term::Branch {
            cond,
            then: t,
            els: e,
        });
        (t, e)
    }

    fn copy_to(&mut self, dst: &[Local], src: Vec<Operand>) {
        for (d, s) in dst.iter().zip(src) {
            self.emit(Inst::Copy { dst: *d, src: s });
        }
    }

    fn rt(&mut self, f: RtFn, ty: Ty, args: Vec<Operand>) -> Operand {
        let d = self.local(ty);
        self.emit(Inst::Rt {
            dst: Some(d),
            f,
            args,
        });
        Operand::Local(d)
    }

    /// The slots of sum `s` holding variant `name` with fields `v`.
    fn variant_value(s: &Shape, name: &str, v: Vec<Operand>) -> Vec<Operand> {
        let (tag, at, _) = s.variant(name).expect("a variant of the sum");
        let mut out: Vec<Operand> = s.tys().into_iter().map(zero).collect();
        out[0] = Operand::Int(tag);
        let w = v.len();
        out.splice(at..at + w, v);
        out
    }

    fn lit(&mut self, s: &str) -> Operand {
        self.strings.push(s.to_owned());
        Operand::Str(self.strings.len() as u32 - 1)
    }

    fn scalar_op(&mut self, op: ScalarOp, ty: Ty, args: Vec<Operand>) -> Operand {
        let out = match (op, ty) {
            (
                ScalarOp::Eq
                | ScalarOp::Ne
                | ScalarOp::Not
                | ScalarOp::Ge
                | ScalarOp::Le
                | ScalarOp::Lt
                | ScalarOp::Gt,
                _,
            ) => Ty::Bool,
            (ScalarOp::AddChecked | ScalarOp::SubChecked | ScalarOp::MulChecked, _) => I64,
            (ScalarOp::Add | ScalarOp::Sub | ScalarOp::And, t) => t,
            (ScalarOp::FloorDiv | ScalarOp::Shr | ScalarOp::CtSelect, _) => I64,
            _ => unreachable!("only used for these"),
        };
        let d = self.local(out);
        self.emit(Inst::Scalar {
            dst: Some(d),
            op,
            ty,
            args,
        });
        Operand::Local(d)
    }

    fn name(&self, n: &str) -> R<&Var> {
        self.names
            .get(n)
            .ok_or_else(|| format!("unbound name `{n}`"))
    }

    fn ops(v: &Var) -> Vec<Operand> {
        v.locals.iter().map(|l| Operand::Local(*l)).collect()
    }

    fn literal(&mut self, l: &y::Literal) -> R<(Operand, Shape)> {
        Ok(match l {
            y::Literal::Int(s) => (Operand::Int(parse_int(s)?), Shape::Scalar(I64)),
            y::Literal::Float(s) => (
                Operand::F64(
                    s.replace('_', "")
                        .parse()
                        .map_err(|_| format!("float `{s}`"))?,
                ),
                Shape::Scalar(Ty::F64),
            ),
            y::Literal::Bool(b) => (Operand::Bool(*b), Shape::Scalar(Ty::Bool)),
            y::Literal::Unit => (Operand::Unit, Shape::Scalar(Ty::Unit)),
            y::Literal::Str(s) => (self.lit(s), Shape::Str),
            y::Literal::Char(c) => (Operand::Int(i128::from(u32::from(*c))), Shape::Char),
        })
    }

    /// An atom whose type is its own: a local or a literal.
    fn atom_any(&mut self, a: &y::Atom) -> R<(Vec<Operand>, Shape)> {
        match a {
            y::Atom::Name(n, _) => {
                let v = self.name(n)?;
                Ok((Self::ops(v), v.shape.clone()))
            }
            y::Atom::Lit(l, _) => {
                let (o, s) = self.literal(l)?;
                Ok((vec![o], s))
            }
        }
    }

    /// An atom of type `want`: also a fieldless variant of a sum.
    fn atom(&mut self, a: &y::Atom, want: &Shape) -> R<Vec<Operand>> {
        if let y::Atom::Name(n, _) = a
            && !self.names.contains_key(n)
            && let Some((tag, ..)) = want.variant(n)
        {
            let mut v: Vec<Operand> = want.tys().into_iter().map(zero).collect();
            v[0] = Operand::Int(tag);
            return Ok(v);
        }
        if let (y::Atom::Lit(y::Literal::Int(s), _), Shape::Scalar(Ty::F64)) = (a, want) {
            return Ok(vec![Operand::F64(literal_at::int_at_f64(s)?)]);
        }
        if let Some(v) = time::wide_literal(a, want)? {
            return Ok(v);
        }
        Ok(self.atom_any(a)?.0)
    }

    fn scalar1(&mut self, a: &y::Atom) -> R<Operand> {
        let (mut v, s) = self.atom_any(a)?;
        match (s, v.len()) {
            (
                Shape::Scalar(_)
                | Shape::Char
                | Shape::Str
                | Shape::Bytes
                | Shape::ByteArray
                | Shape::BigInt
                | Shape::Path
                | Shape::WinPath
                | Shape::List(_)
                | Shape::Map(..)
                | Shape::Heap(_)
                | Shape::Deque(_)
                | Shape::Chan(..)
                | Shape::Arena
                | Shape::Ref(_)
                | Shape::Atomic(_)
                | Shape::Mutex(_)
                | Shape::Once(_)
                | Shape::Lazy(_)
                | Shape::Guard(_)
                | Shape::Cell(_)
                | Shape::Uninit(_)
                | Shape::Actor(_),
                1,
            ) => Ok(v.remove(0)),
            _ => unsupported("an aggregate operand"),
        }
    }

    /// A predicate's value.
    fn expr(&mut self, e: &y::Expr) -> R<Operand> {
        self.expr_of(e, Ty::Bool)
    }

    fn expr_of(&mut self, e: &y::Expr, ty: Ty) -> R<Operand> {
        match e {
            y::Expr::Atom(a) => self.scalar1(a),
            y::Expr::Call(c) => {
                let t = self.local(ty);
                self.call(
                    c,
                    Some(Var {
                        locals: vec![t],
                        shape: Shape::Scalar(ty),
                        handler: None,
                        served: Served::Any,
                    }),
                )?;
                Ok(Operand::Local(t))
            }
        }
    }

    fn value_args(c: &y::Call) -> R<Vec<(y::Conv, &y::Atom)>> {
        c.args
            .iter()
            .filter_map(|a| match a {
                y::Arg::Value(conv, a, _) => Some(Ok((*conv, a))),
                // `yan_opt::optimize` passes each place through a variable first (RFC 0191).
                y::Arg::Place(..) => Some(unsupported("an `inout` place argument")),
                y::Arg::Cap(..) => None,
            })
            .collect()
    }

    fn targ(&self, c: &y::Call) -> R<Option<Shape>> {
        match c.targs.as_slice() {
            [y::TArg::Type(t)] => Ok(Some(self.shape(t)?)),
            _ => Ok(None),
        }
    }

    fn user_args(&mut self, func: FuncId, c: &y::Call) -> R<(Vec<Operand>, Vec<Local>)> {
        let args = Self::value_args(c)?;
        let sig = &self.sig(func);
        let params: Vec<(y::Conv, Shape)> = sig.params.clone();
        let caps = self.rand_args(func, c)?;
        if params.len() != caps.len() + args.len() {
            return unsupported(format!(
                "call of `{}` with these arguments",
                c.path.join(".")
            ));
        }
        let mut ops = caps;
        let mut back = Vec::new();
        for ((conv, a), (_, shape)) in args.into_iter().zip(&params[ops.len()..]) {
            if conv == y::Conv::Inout {
                let y::Atom::Name(n, _) = a else {
                    return unsupported("an `inout` literal");
                };
                back.extend(self.name(n)?.locals.clone());
            }
            ops.extend(self.atom(a, shape)?);
        }
        Ok((ops, back))
    }
}

/// The names a contract predicate reads, in first-use order.
/// The names a clause reads, its callee first when that is a single name: a local closure, `out` or
/// a snapshot.
fn free_names(e: &y::Expr) -> Vec<String> {
    let atoms: Vec<&y::Atom> = match e {
        y::Expr::Atom(a) => vec![a],
        y::Expr::Call(c) => c
            .args
            .iter()
            .filter_map(|a| match a {
                y::Arg::Value(_, a, _) => Some(a),
                // A contract takes no place argument (E017).
                y::Arg::Place(..) | y::Arg::Cap(..) => None,
            })
            .collect(),
    };
    let mut out: Vec<String> = match e {
        y::Expr::Call(c) if c.path.len() == 1 => vec![c.path[0].clone()],
        _ => Vec::new(),
    };
    for a in atoms {
        if let y::Atom::Name(n, _) = a
            && !out.contains(n)
        {
            out.push(n.clone());
        }
    }
    out
}

/// The two sides of a comparison call like `gt_i64(let n, let m)`, and the call.
fn comparison(rhs: &y::Rhs) -> Option<([y::Atom; 2], &y::Call)> {
    let y::Rhs::Call(c) = rhs else { return None };
    let f = c.path.last()?;
    let cmp = ["eq", "ne", "lt", "le", "gt", "ge"]
        .iter()
        .any(|p| f == p || f.strip_prefix(p).is_some_and(|r| r.starts_with('_')));
    match c.args.as_slice() {
        [y::Arg::Value(_, a, _), y::Arg::Value(_, b, _)] if cmp => {
            Some(([a.clone(), b.clone()], c))
        }
        _ => None,
    }
}

#[cfg(test)]
mod selftest {
    use super::*;

    #[test]
    fn lowers_join_points_and_reports_the_rest() {
        let src = "module t\nfn main() -> Unit {\n var n: i64 = 0\n\
                   jp k(let m: i64) { n = add_checked_i64(let n, let m) }\n\
                   loop 'l {\n n = add_checked_i64(let n, let 1)\n let big: bool = gt_i64(let n, let 2)\n\
                   if big { jump k(10) }\n }\n assert eq_i64(let n, let 13)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty());
        let p = lower(&m.unwrap()).expect("lowers");
        let f = &p.funcs[p.main.expect("a `main`") as usize];
        assert!(
            f.blocks
                .iter()
                .any(|b| matches!(b.term, Term::Switch { .. }))
        );
        let (m, _) = yan_core::parse(
            "t.yir",
            "module t\nsum T { Leaf, Node { l: T } }\nfn main() -> Unit {\n let t: T = Leaf\n ret ()\n}\n",
        );
        // A recurrence in the type's own slots is boxed (5.1).
        lower(&m.unwrap()).expect("a boxed recurrence lowers");
    }

    fn moves(src: &str) -> Vec<Vec<Loc>> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = lower(&m.unwrap()).expect("lowers");
        p.funcs[p.main.expect("a `main`") as usize]
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| match i {
                Inst::Move { places } => Some(places.clone()),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn a_move_of_an_owned_local_is_marked_after_its_read() {
        let src = "module t\nfn main() -> Unit {\n let s: Str = \"a\"\n let t: Str = move s\n ret ()\n}\n";
        let m = moves(src);
        assert_eq!(m.len(), 1);
        assert!(m[0].iter().all(|l| matches!(l, Loc::Local(_))));
    }

    /// A list a `let` owns is frozen at its binding and at each `as_ptr`, and thawed before the
    /// statement that takes it; a program without `as_ptr` has no marker (R1576).
    #[test]
    fn a_let_list_is_frozen_until_it_moves() {
        let marks = |body: &str| -> Vec<&'static str> {
            let src = format!("module t\nfn main() -> Unit {{\n{body} ret ()\n}}\n");
            let (m, d) = yan_core::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            let p = lower(&m.unwrap()).expect("lowers");
            p.funcs[p.main.expect("a `main`") as usize]
                .blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter_map(|i| match i {
                    Inst::Freeze { .. } => Some("freeze"),
                    Inst::Thaw { .. } => Some("thaw"),
                    Inst::Rt {
                        f: RtFn::ListData, ..
                    } => Some("as_ptr"),
                    _ => None,
                })
                .collect()
        };
        let list = " let xs: List[i64] = std.list.new[i64]()\n";
        let ptr = " let p: Ptr[i64] = std.ptr.as_ptr[i64](let xs)\n";
        assert_eq!(
            marks(&format!("{list}{ptr} var ys: List[i64] = move xs\n")),
            ["freeze", "freeze", "as_ptr", "thaw"]
        );
        assert_eq!(
            marks(&format!("{}{ptr}", list.replace("let", "var"))),
            ["as_ptr"]
        );
        assert_eq!(marks(list), [""; 0]);
    }

    #[test]
    fn a_match_binder_moves_the_scrutinee_field() {
        let src = "module t\nrecord P { pub a: Str, pub b: Str }\nfn main() -> Unit {\n let p: P = P { a: \"x\", b: \"y\" }\n match p {\n  P { a: x, b: y } => {\n   let t: Str = move x\n  }\n }\n ret ()\n}\n";
        let m = moves(src);
        assert_eq!(m.len(), 1, "{m:?}");
        assert_eq!(
            m[0],
            [Loc::Local(0)],
            "the field of `p`, not the binder's copy"
        );
    }

    #[test]
    fn a_binder_under_a_sum_variant_moves_its_field() {
        let src = "module t\nsum S { A { s: Str, t: Str }, B { u: Str } }\nfn main() -> Unit {\n let v: S = A { s: \"x\", t: \"y\" }\n match v {\n  A { s: x, t: y } => {\n   let w: Str = move y\n  }\n  B { u: z } => {\n   let w: Str = move z\n  }\n }\n ret ()\n}\n";
        let m = moves(src);
        assert_eq!(m.len(), 2, "{m:?}");
        assert_eq!(m, [[Loc::Local(2)], [Loc::Local(3)]]);
    }

    #[test]
    fn a_drop_in_place_marks_the_parts_it_drops() {
        let src = "module t\nrecord P { pub a: Str, pub b: Str }\nfn main() -> Unit {\n let p: P = P { a: \"x\", b: \"y\" }\n let a: Str = move p.a\n drop p except (a)\n let t: Str = move a\n ret ()\n}\n";
        // `p.a`, then `p.b`, then `a`.
        let m = moves(src);
        assert_eq!(m, [[Loc::Local(0)], [Loc::Local(1)], [Loc::Local(2)]]);
    }

    #[test]
    fn a_copy_value_is_never_marked() {
        let src = "module t\nfn main() -> Unit {\n let n: i64 = 1\n let m: i64 = n\n ret ()\n}\n";
        assert!(moves(src).is_empty());
    }

    #[test]
    fn assert_panics_carry_sides_and_free_variables() {
        let src = "module t\nfn main() -> Unit {\n let n: i64 = 3\n let m: i64 = 4\n let c: bool = gt_i64(let n, let m)\n assert c\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty());
        let p = lower(&m.unwrap()).expect("lowers");
        let f = &p.funcs[p.main.expect("a `main`") as usize];
        let fields = f
            .blocks
            .iter()
            .find_map(|b| match &b.term {
                Term::PanicFields {
                    kind: "assert",
                    fields,
                    ..
                } => Some(fields.clone()),
                _ => None,
            })
            .expect("an assert panic with fields");
        let names: Vec<_> = fields
            .iter()
            .map(|(n, _)| match n {
                Operand::Str(i) => p.strings[*i as usize].as_str(),
                _ => panic!("a name"),
            })
            .collect();
        assert_eq!(names, ["left", "right", "n", "m"]);
    }

    #[test]
    fn contract_panics_carry_clause_item_and_free_variables() {
        let src = "module t\nfn f(let a: i64, let b: i64) -> i64 requires gt_i64(let a, let b) {\n ret a\n}\n\
                   fn main() -> Unit {\n let r: i64 = f(let 2, let 1)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = lower(&m.unwrap()).expect("lowers");
        let fields = p
            .funcs
            .iter()
            .flat_map(|f| &f.blocks)
            .find_map(|b| match &b.term {
                Term::PanicFields {
                    kind: "contract",
                    fields,
                    ..
                } => Some(fields.clone()),
                _ => None,
            })
            .expect("a contract panic with fields");
        let names: Vec<_> = fields
            .iter()
            .map(|(n, _)| match n {
                Operand::Str(i) => p.strings[*i as usize].as_str(),
                _ => panic!("a name"),
            })
            .collect();
        assert_eq!(names, ["clause", "item", "a", "b"]);
        assert_eq!(fields[0].1, Operand::Int(0));
    }

    #[test]
    fn rejects_a_type_parameter() {
        let src = "module t\nfn id[T: Type](let x: T) -> T {\n ret x\n}\nfn main() -> Unit {\n ret ()\n}\n";
        let (m, _) = yan_core::parse("t.yir", src);
        let Err(e) = lower(&m.unwrap()) else {
            panic!("lowered a generic fn")
        };
        assert!(e.starts_with("internal error: type parameter `T`"), "{e}");
    }

    #[test]
    fn splits_sums_into_a_tag_and_variant_slots() {
        let (m, d) = yan_core::parse(
            "t.yir",
            "module t\nsum S { A { x: i64 }, B { y: f64, z: bool }, C }\n\
             fn main() -> Unit {\n let s: S = B { y: 1.0, z: true }\n ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let p = lower(&m.unwrap()).expect("lowers");
        let f = &p.funcs[p.main.expect("a `main`") as usize];
        assert_eq!(f.locals[..4], [I64, I64, Ty::F64, Ty::Bool]);
    }

    /// The tag of `o` is read by one switch, and `Neg { k: 0 }` falls through to the row
    /// below it without testing the tag again.
    #[test]
    fn lowers_match_to_one_switch_per_tag() {
        let (m, d) = yan_core::parse(
            "t.yir",
            "module t\nsum Op { Add, Sub, Neg { k: i64 }, Lit { v: i64 } }\n\
             fn f(let o: Op) -> i64 {\n jp k(let a: i64) { ret a }\n match o {\n\
             Add => { jump k(1) }\n Neg { k: 0 } => { jump k(2) }\n\
             Neg { k: n } | Lit { v: n } => { jump k(n) }\n _ => { jump k(7) }\n }\n}\n\
             fn main() -> Unit {\n let a: i64 = f(let Sub)\n ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let p = lower(&m.unwrap()).expect("lowers");
        let f = p.funcs.iter().find(|f| f.name.ends_with('f')).expect("f");
        let switches = f
            .blocks
            .iter()
            .filter(|b| matches!(&b.term, Term::Switch { targets, .. } if targets.len() == 4))
            .count();
        let tests = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter(|i| {
                matches!(
                    i,
                    Inst::Scalar {
                        op: ScalarOp::Eq,
                        ..
                    }
                )
            })
            .count();
        assert_eq!((switches, tests), (1, 1));
    }
}
