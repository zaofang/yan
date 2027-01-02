//! Yan IR to register bytecode.
//!
//! Each function gets one register per name it binds (its frame was a flat name map, so a name
//! keeps one slot across blocks) plus temporaries. Constructs the VM cannot run compile to an
//! `Unsupported` op, so they fail only when reached, as before.

use std::collections::HashSet;
use std::rc::Rc;

use yan_core::ast::*;
use yan_core::build_mode::BuildMode;
use yan_diag::Span;
use yan_std::registry::{self, Id};

use crate::pat_lit::PatLit;
use crate::{Map, Sym, Value, int_range, literal};

mod measure;

pub(crate) type Reg = u32;

/// A register, or a constant when the top bit is set.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Opnd(u32);

const K: u32 = 1 << 31;

impl Opnd {
    pub(crate) fn konst(&self) -> Option<usize> {
        (self.0 & K != 0).then_some((self.0 & !K) as usize)
    }

    pub(crate) fn idx(&self) -> usize {
        (self.0 & !K) as usize
    }

    /// The operand that reads register `r`.
    pub(crate) fn reg(r: Reg) -> Opnd {
        Opnd(r)
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum IntOp {
    Add,
    Sub,
    Mul,
    FloorDiv,
    Mod,
    Div,
    And,
    Or,
    Xor,
    Cmp(Cmp),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    Cmp(Cmp),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum BoolOp {
    And,
    Or,
    Eq,
    Ne,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Op {
    /// Enter a cancel scope ending at the monotonic instant `src`, keeping the outer deadline in
    /// `saved`.
    /// A `shield` instead replaces the deadline and holds the cancellation of the blocks open now;
    /// `floor` keeps the outer count of held blocks.
    DeadlineBegin {
        src: Opnd,
        saved: Reg,
        floor: Reg,
        shield: bool,
    },
    DeadlineEnd {
        saved: Reg,
        floor: Reg,
    },
    /// Open a `with supervisor` scope with the spec in `src` (9.6).
    SupBegin(Opnd),
    /// Close it, stopping its children.
    SupEnd,
    /// A plain `par` begins: what its arms write is held until it joins (R1088, R1515).
    HoldBegin,
    /// It joined: what it held is written.
    HoldEnd,
    Move {
        dst: Reg,
        src: Opnd,
    },
    /// `dyn move src`: box `src` as a `dyn` value of the type named by the constant `ty`.
    Dyn {
        dst: Reg,
        src: Opnd,
        ty: Opnd,
    },
    /// `widen move src` by the plan `code.widens[plan]` (R1266).
    Widen {
        dst: Reg,
        src: Opnd,
        plan: u32,
    },
    Read {
        dst: Reg,
        place: u32,
    },
    /// `Read` of a lent element (`lends_element`): it moves out of the place, which its
    /// statement's call takes `inout` and the next statement stores back (#2449).
    Take {
        dst: Reg,
        place: u32,
    },
    Write {
        place: u32,
        src: Reg,
    },
    /// Restore a `with` name: `dst = take(src)`.
    Restore {
        dst: Reg,
        src: Reg,
    },
    /// `dst` is the split counter a `par` takes from the `rand` handler in `src` before its
    /// branches start, as an int; the handler's counter advances (R685, R824).
    RandTake {
        dst: Reg,
        src: Reg,
    },
    /// `dst` is the `rand` handler of branch `k` of a `par` under the handler in `src`, which
    /// took the split counter in `c` (R685). The split is derived from the seed, the counter and
    /// the branch, never a choice, so it is not an operation: a recorder does not log it and a
    /// replay handler stands in for every branch (7.6, #2495).
    RandBranch {
        dst: Reg,
        src: Reg,
        c: Reg,
        k: u32,
    },
    Clear(Reg),
    /// `Clear`, first closing the channel when the register holds its last `Sender`.
    DropSender(Reg),
    /// `Clear`, first unlocking the mutex whose guard the register holds.
    DropGuard(Reg),
    Jmp(u32),
    /// A loop's jump back to its start: one step (R487), unlike a jump to a join point.
    Loop(u32),
    /// Run the branches of `pars[idx]` as cooperative tasks, then continue at its join.
    Par(u32),
    /// A task's branch is done.
    TaskEnd,
    JmpIfNot {
        cond: Opnd,
        to: u32,
    },
    JmpIf {
        cond: Opnd,
        to: u32,
    },
    /// An integer compare into `dst` fused with the branch on it: jump when the result is `when`.
    CmpJmp {
        when: bool,
        c: Cmp,
        dst: Reg,
        a: Opnd,
        b: Opnd,
        to: u32,
        site: u32,
    },
    /// Record where a join point returns to.
    SetCont {
        reg: Reg,
        to: u32,
    },
    JmpCont(Reg),
    Ret(Opnd),
    Fail(Opnd),
    /// `Fail` out of a `shield`: a `Timeout` raised by the shield's own expiry becomes
    /// `ShieldTimeout` (R812).
    FailShield(Opnd),
    Call {
        site: u32,
        dst: Reg,
    },
    Become {
        site: u32,
    },
    /// An `<op>_<int>` intrinsic; `site` is the generic call for other argument values.
    Int {
        op: IntOp,
        ty: u8,
        dst: Reg,
        a: Opnd,
        b: Opnd,
        site: u32,
    },
    Float {
        op: FloatOp,
        dst: Reg,
        a: Opnd,
        b: Opnd,
        site: u32,
    },
    Bool {
        op: BoolOp,
        dst: Reg,
        a: Opnd,
        b: Opnd,
        site: u32,
    },
    Not {
        dst: Reg,
        a: Opnd,
        site: u32,
    },
    /// Start the `cost steps <= src` counter of this frame (R610), described by
    /// `code.contracts[info]`.
    CostBegin {
        src: Reg,
        info: u32,
        alloc: bool,
    },
    /// Panic with `kind` unless `src` is `true`.
    Check {
        src: Reg,
        info: u32,
    },
    /// Check the `decreases` measure `code.contracts[info].now` (R882): each component is at
    /// least 0, or, with `back`, the measure is lexicographically smaller than `prev`.
    Decreases {
        info: u32,
        back: bool,
    },
    /// An `assert` of `src`, described by `code.asserts[info]`.
    Assert {
        src: Reg,
        info: u32,
    },
    Panic(&'static str),
    /// `compile_error` reached at stage 0: panic with kind `compile_error` and `code.msgs[i]`.
    CompileError(u32),
    Unsupported(u32),
    /// Bind `pat` from `src` or jump to `to` when it does not match.
    Match {
        pat: u32,
        src: Reg,
        to: u32,
    },
    Tuple {
        dst: Reg,
        list: u32,
    },
    Data {
        dst: Reg,
        ctor: u32,
    },
    Closure {
        dst: Reg,
        clo: u32,
    },
}

/// Integer types the `Int` op knows, by `ty` index, as `int_range` gives them.
pub(crate) const INT_TYS: [&str; 10] = [
    "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "Addr",
];

pub(crate) const INT_RANGES: [(i128, i128); 10] = [
    (i8::MIN as i128, i8::MAX as i128),
    (i16::MIN as i128, i16::MAX as i128),
    (i32::MIN as i128, i32::MAX as i128),
    (i64::MIN as i128, i64::MAX as i128),
    (i128::MIN, i128::MAX),
    (0, u8::MAX as i128),
    (0, u16::MAX as i128),
    (0, u32::MAX as i128),
    (0, u64::MAX as i128),
    (0, u64::MAX as i128),
];

#[derive(Debug)]
pub(crate) enum Proj_ {
    Field(Rc<str>),
    Index(Opnd),
    /// `m[key k]`: the key, and its type's text for the panic of a missing one (R884).
    Entry(Opnd, Rc<str>),
}

#[derive(Debug)]
pub(crate) struct PlaceC {
    pub root: Reg,
    pub projs: Vec<Proj_>,
    /// The source projections, for messages.
    pub src: Vec<Proj>,
}

#[derive(Debug)]
pub(crate) enum Mode {
    /// A failure leaves the function.
    Plain,
    Try,
    /// `?`: the failure goes through `Via` and leaves the function, which panics unless the
    /// function's declared fail type admits it (`crate::fails`).
    Propagate(Via, crate::fails::Own),
    /// In a contract or assertion, where a failure is unsupported.
    Contract,
    Become,
}

#[derive(Debug)]
pub(crate) enum Via {
    None,
    Item(usize),
    Native(Option<Id>),
}

#[derive(Debug)]
pub(crate) enum Callee {
    Item(usize),
    /// Methods keyed by the type of the receiver, the argument at `recv` (R1343), then a closure
    /// in `local`, then std.
    Dyn {
        methods: Vec<(Rc<str>, usize)>,
        local: Option<Reg>,
        recv: usize,
    },
    Native,
    /// A function of a foreign library (12.1), by its name in the library.
    Extern(Rc<yan_mir::ffi::ExternFn>),
    /// A top-level `Lazy` (RFC 0139 D3): the value in `slot`, set by the code `init` at the
    /// first call.
    Lazy {
        slot: usize,
        init: usize,
    },
}

#[derive(Debug)]
pub(crate) enum ArgC {
    /// An `inout` argument: moved out, written back after the call.
    Inout(Reg),
    /// A `let` argument in a register that no other argument of the call names: lent to a
    /// callee that only reads it, copied otherwise (4.3, `crate::lend`).
    Let(Reg),
    Val(Opnd),
    /// The place in `Code::places` that a `MutView` borrows (4.5).
    Place(u32),
}

#[derive(Debug)]
pub(crate) struct Site {
    pub callee: Callee,
    pub args: Vec<ArgC>,
    pub name: Rc<str>,
    /// The registry id of the std function `name`, resolved here so that bound intrinsics are
    /// not looked up by name at run time (R561).
    pub id: Option<Id>,
    pub mode: Mode,
    pub fs_grants: Vec<Reg>,
    /// Whether an argument of this native call may hold a `MutView` it reads the elements of, as
    /// `std.fmt.show` of a tuple of views does.
    pub views: bool,
    /// Whether a `shield` is open around the call, in its frame (R812).
    pub shield: bool,
}

impl Site {
    /// The position of the argument a dispatched call picks its method by, and unboxes when it
    /// is a `dyn` value (R1343, R1004): its first value argument, after any capabilities.
    pub fn recv(&self) -> usize {
        match self.callee {
            Callee::Dyn { recv, .. } => recv,
            _ => 0,
        }
    }
}

#[derive(Debug)]
pub(crate) enum CPat {
    Wild,
    /// A literal, which a value meets at its own type (R1558, [`PatLit`]).
    Lit(PatLit),
    Bind(Reg),
    /// A variant's bare name: that variant, whatever its fields (R1558).
    Variant(Name),
    Ctor {
        name: Name,
        fields: Option<Vec<(Name, CPat)>>,
    },
    Tuple(Vec<CPat>),
    Or(Vec<CPat>),
    /// `lo..=hi`, both bounds included, compared at the value's type ([`PatLit::in_range`]).
    Range(Box<(PatLit, PatLit)>),
    Slice {
        elems: Vec<CPat>,
        rest: Option<Option<Reg>>,
    },
}

#[derive(Debug)]
pub(crate) struct CtorC {
    pub name: Sym,
    pub fields: Vec<(Sym, Opnd)>,
}

#[derive(Debug)]
pub(crate) struct CloC {
    pub code: usize,
    /// The captured values, then the enclosing capabilities the body names.
    pub captures: Vec<Opnd>,
    /// How many of `captures` are values; capabilities make no heap closure (R610).
    pub values: usize,
    /// The registers of the places the captures taken by reference (`inout`) reach, in
    /// capture order: a call reads and writes those places (RFC 0121 D3).
    pub by_ref: Vec<u32>,
}

/// A name bound to a register from the op at `live.start` up to the one at `live.end`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Bound {
    pub name: Name,
    pub reg: Reg,
    pub live: std::ops::Range<u32>,
}

/// The end of a binding still live where the code ends.
pub(crate) const OPEN: u32 = u32::MAX;

#[derive(Debug, Default)]
pub(crate) struct Code {
    /// Its index in `Program::codes`, which names its edges for coverage (R303).
    pub id: u32,
    pub ops: Vec<Op>,
    pub consts: Vec<Value>,
    pub nregs: u32,
    pub nparams: u32,
    /// For a closure, the registers its captured values land in, in capture order.
    pub capture_regs: Vec<Reg>,
    /// For a closure, each capture taken by reference, in capture order: the register the
    /// place's value is moved into for the call, and the one holding the stack slot it goes
    /// back to when the frame ends (RFC 0121 D3, `Vm::hand_back`).
    pub by_ref: Vec<(Reg, Reg)>,
    pub places: Vec<PlaceC>,
    pub sites: Vec<Site>,
    pub pats: Vec<CPat>,
    pub lists: Vec<Vec<Opnd>>,
    pub ctors: Vec<CtorC>,
    pub clos: Vec<CloC>,
    pub widens: Vec<crate::widen::Widen>,
    pub msgs: Vec<String>,
    /// The item a panic trace names for this code.
    pub name: String,
    /// The lexical item used for reflection, including within closures.
    pub declaring_item: String,
    /// The statement each op came from, by pc.
    pub spans: Vec<Span>,
    /// Where the code is declared: its function's name, or the statement that makes a closure.
    pub decl: Span,
    pub asserts: Vec<AssertC>,
    pub contracts: Vec<ContractC>,
    /// The branch entry pcs and the join pc of each `par concurrent`.
    pub pars: Vec<(Vec<u32>, u32)>,
    /// Each name the code binds, in binding order, with the register it reads over a range of
    /// pcs: a `let` that rebinds a name, or a `par` task that rebinds it, adds an entry for the
    /// new register, and the outer register gets one again where the block ends (the debugger's
    /// variables, R306, R962).
    pub names: Vec<Bound>,
    /// For each parameter, whether a `let` argument may be lent to it (`crate::lend::params`).
    pub lends: Vec<bool>,
    /// What a failure leaving by `fail` is compared with, as at a `?` (`crate::fails::check`):
    /// a `fail` of a failure another call raised, such as the failing edge of a lent call
    /// (R765), may carry one the fail type does not admit. `None` when nothing is compared.
    pub own: Option<crate::fails::Own>,
    /// Whether an operation that differs from the trace fails `ReplayDiverged` here, as the
    /// declared fail type has it, and does not panic (R1201).
    pub diverges: bool,
}

/// A checked `requires` clause: its item's identity hash, its position among the item's
/// `requires` and `ensures` clauses (R874), and the free variables the predicate reads (R875).
#[derive(Debug)]
pub(crate) struct ContractC {
    pub item: Option<[u8; 32]>,
    pub clause: u32,
    pub kind: ClauseKind,
    pub vars: Vec<(Name, Reg)>,
    /// For [`Op::Decreases`]: the measure checked, and the value it must be below.
    pub now: Vec<Reg>,
    pub prev: Vec<Reg>,
}

/// Which kind of contract clause a [`ContractC`] checks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClauseKind {
    Requires,
    Ensures,
    Cost,
    Invariant,
    Decreases,
}

impl ClauseKind {
    /// The panic site of a failed clause of this kind (`yan_rt::panic_text::SITES`).
    pub fn site(self) -> &'static str {
        match self {
            Self::Requires | Self::Cost => "contract",
            Self::Ensures => "contract.ensures",
            Self::Invariant => "contract.invariant",
            Self::Decreases => "contract.decreases",
        }
    }
}

/// Where an `assert` is, and the operands of the comparison it tests, if any, each with how the
/// message shows it and its static type (`yan_rt::panic_text::side_kind`).
#[derive(Debug)]
pub(crate) struct AssertC {
    pub line: u32,
    pub sides: Vec<(Opnd, yan_rt::panic_text::SideKind, String)>,
    pub vars: Vec<(Name, Reg)>,
}

#[derive(Clone)]
pub(crate) struct Program {
    pub codes: Vec<Rc<Code>>,
    pub fns: Map<Name, usize>,
    pub methods: Map<Name, usize>,
    /// The variant order of the program's sums (`crate::order`).
    pub ranks: Rc<crate::order::Ranks>,
}

struct Globals<'m> {
    fns: Map<Name, usize>,
    /// Method full names (`<type>.<name>`) to code index.
    methods: Map<Name, usize>,
    /// Module constants with literal or materialized (stage-0) values.
    consts: Map<Name, Value>,
    /// The declared type of each module constant, as Yan Core prints it, for the message of an
    /// `assert` on one (R1492).
    const_tys: Map<Name, String>,
    codes: Vec<Option<Code>>,
    pending: Vec<PendingCode<'m>>,
    ids: yan_core::hash::Identities,
    module: &'m Module,
    types: Rc<crate::meta::Types>,
    /// Extern functions by name, or why one cannot be called yet (practice 13: the call reports it).
    externs: crate::HashMap<String, Result<Rc<yan_mir::ffi::ExternFn>, String>>,
    /// The traits a call through a bound names (`Same.same`, #2679).
    traits: yan_core::trait_call::Traits,
    /// Each source function's items: itself and its instances, which a recursive call can
    /// reach (RFC 0195 D1).
    instances: Map<Name, Vec<(usize, &'m FnDef)>>,
    /// The module's records, sums and newtypes, built at the first `?` (`crate::fails`).
    decls: Option<std::collections::HashMap<String, yan_core::facts::Decl>>,
    /// The generic functions, by code index, whose callers pass failure names (`crate::fails`).
    generics: Map<usize, Rc<crate::fails::Generic>>,
    /// Each top-level `Lazy`, by its full path and its path in the module: its slot and the
    /// path of its initializer (RFC 0139 D3).
    lazies: Map<Name, (usize, Name)>,
    /// Which locals are copy, so carry no drop flag (`yan_check::drop_flags`), and the variants
    /// without fields, which a bare name in a pattern or a value names (R1558).
    ctors: yan_check::own::Ctors,
    /// The types whose drop runs a `drop` body, which only the machine and native code do (#4681).
    runs_drop: yan_check::own::RunsDrop,
    /// Whether `ensures`, `invariant` and `decreases` run in this build mode (8.5).
    checks_ensures: bool,
}

/// A join point of a block: its name, first op, parameter registers and parameter types
/// (which a literal argument of a `jump` takes).
type JoinPoint = (Name, u32, Vec<Reg>, Vec<Option<Type>>);

type PendingCode<'m> = (usize, Name, Name, &'m FnDef, Option<[u8; 32]>);

/// Constant `c`'s value, each literal in it at its type in `ty` where that is known
/// ([`crate::literal_at::value`]): an element at a `List` or `Array`'s element type, a tuple part at its
/// part's, a constructor field at its field's in `decls`.
fn const_value(c: &ConstVal, ty: Option<&Type>, decls: &DeclMap) -> Option<Value> {
    Some(match c {
        ConstVal::Lit(l) => match ty.and_then(|t| crate::literal_at::value(l, t)) {
            Some(v) => v,
            None => literal(l).ok()?,
        },
        ConstVal::Call(..) => return None,
        ConstVal::List(xs) => {
            let elem = match ty {
                Some(Type::Named(n)) if matches!(n.path.as_slice(), [k] if k == "List" || k == "Array") => {
                    n.args.iter().rev().find_map(|a| match a {
                        TArg::Type(t) => Some(t),
                        TArg::Nat(_) => None,
                    })
                }
                _ => None,
            };
            Value::List((xs.iter().map(|x| const_value(x, elem, decls))).collect::<Option<_>>()?)
        }
        ConstVal::Tuple(xs) => {
            let parts = match ty {
                Some(Type::Tuple(ts)) => ts.as_slice(),
                _ => &[],
            };
            Value::Tuple(
                (xs.iter().enumerate())
                    .map(|(i, x)| const_value(x, parts.get(i), decls))
                    .collect::<Option<_>>()?,
            )
        }
        ConstVal::Path { path, fields } => {
            let targs = match ty {
                Some(Type::Named(n)) => n.args.as_slice(),
                _ => &[],
            };
            let tys = match fields {
                Some(_) => crate::literal_at::fields(decls, path, targs),
                None => Vec::new(),
            };
            let ty_of = |n: &Name| tys.iter().find(|(k, _)| k == n).map(|(_, t)| t);
            Value::Data {
                name: path.join(".").into(),
                fields: fields
                    .iter()
                    .flatten()
                    .map(|(n, v)| Some((n.into(), const_value(v, ty_of(n), decls)?)))
                    .collect::<Option<_>>()?,
            }
        }
    })
}

type DeclMap = std::collections::HashMap<String, yan_core::facts::Decl>;

/// `scale[3]`: an instance differs from its siblings by value arguments the erased types hide.
pub fn instance_key(path: &[String], args: &[TArg]) -> String {
    let args: Vec<String> = args
        .iter()
        .map(|a| match a {
            TArg::Type(t) => yan_core::type_text(t),
            TArg::Nat(n) => n.clone(),
        })
        .collect();
    format!("{}[{}]", path.join("."), args.join(", "))
}

pub(crate) fn compile(m: &Module) -> Result<Program, String> {
    compile_for(m, m, None, BuildMode::CheckedAll)
}

/// `compile`, for a stage-0 run of `entry` when there is one: reflection reads the parameters
/// `entry` is written over. `written` is `m` before monomorphization and drop elaboration, and
/// gives the item hashes. `build` decides which contracts run (8.5).
pub(crate) fn compile_for(
    m: &Module,
    written: &Module,
    entry: Option<&str>,
    build: BuildMode,
) -> Result<Program, String> {
    // A failing check names its item by the hash `written` gives it (R796, #3673).
    let ids = yan_core::hash::Identities::of(written).map_err(|e| e.to_string())?;
    // What a caller did not make of the checks of R340 is made here, so no run is without them.
    let refined = yan_opt::with_checks(m).map_err(|e| match e {
        yan_opt::Error::Unsupported(what) => what,
        yan_opt::Error::Diag(d) => d.message.clone(),
    })?;
    let m = refined.as_ref().unwrap_or(m);
    // A place argument passes by value-result through a variable (RFC 0191), as on native; a
    // call the pass leaves keeps it, and the checker reports E017 there.
    let (lent, _) = yan_core::lent::unlend(m);
    let m: &Module = &lent;
    // The names its std values carry (#4188).
    crate::std_origin::set(m);
    let mut g = Globals {
        fns: Map::default(),
        methods: Map::default(),
        consts: Map::default(),
        const_tys: Map::default(),
        codes: Vec::new(),
        pending: Vec::new(),
        ids,
        module: m,
        types: Rc::new(crate::meta::Types::of(written, entry)),
        externs: yan_mir::ffi::collect(m)
            .into_iter()
            .map(|(n, e)| (n, e.map(Rc::new)))
            .collect(),
        traits: yan_core::trait_call::Traits::of(m),
        instances: Map::default(),
        decls: None,
        generics: Map::default(),
        lazies: Map::default(),
        ctors: yan_check::own::ctors(&m.items),
        runs_drop: yan_check::own::RunsDrop::new(m),
        checks_ensures: build.checks_ensures(),
    };
    for item in &m.items {
        let ih = g.ids.get(item).map(|h| *h.group.as_bytes());
        match &item.kind {
            // The interpreter erases types, so an instance runs as its generic function.
            ItemKind::Fn(f) | ItemKind::Inst(Inst { def: f, .. }) => {
                let id = g.codes.len();
                g.codes.push(None);
                let name = f.path.join(".");
                let declaring = if let ItemKind::Inst(i) = &item.kind {
                    let key = instance_key(&f.path, &i.args);
                    g.fns.insert(key.clone(), id);
                    // An instance beside its own function (4.6) does not take its name.
                    g.fns.entry(name.clone()).or_insert(id);
                    key
                } else {
                    g.fns.insert(name.clone(), id);
                    name.clone()
                };
                g.instances.entry(name.clone()).or_default().push((id, f));
                g.pending.push((id, name, declaring, f, ih));
            }
            ItemKind::Impl(i) => {
                let ty = yan_core::type_text(&i.for_ty);
                for f in &i.fns {
                    let id = g.codes.len();
                    g.codes.push(None);
                    let name = format!("{ty}.{}", f.path.join("."));
                    let suffix = yan_core::trait_call::method_suffix(
                        Some(&i.trait_.path),
                        &f.path.join("."),
                    );
                    g.methods.insert(format!("{ty}{suffix}"), id);
                    g.methods.insert(name.clone(), id);
                    g.pending.push((id, name.clone(), name, f, ih));
                }
            }
            ItemKind::Lazy(l) => crate::once::declare(&mut g.lazies, m, l),
            ItemKind::Const(c) => {
                g.const_tys
                    .insert(c.path.join("."), yan_core::type_text(&c.ty));
                // Only a constructor's fields need the declarations (built once, on demand).
                let none = DeclMap::new();
                let decls = match &c.value {
                    ConstVal::Lit(_) => &none,
                    _ => &*g.decls.get_or_insert_with(|| crate::fails::decls(&m.items)),
                };
                if let Some(v) = const_value(&c.value, Some(&c.ty), decls) {
                    g.consts.insert(c.path.join("."), v);
                }
            }
            _ => {}
        }
    }
    // A value of a sum carries its variant's name, so a method of an impl for the sum is also
    // keyed by each variant (a call through a bound has only the value to go by).
    for i in &m.items {
        let ItemKind::Sum(s) = &i.kind else { continue };
        let sum = s.path.last().expect("named");
        let prefix = format!("{sum}.");
        let found: Vec<(String, usize)> = g
            .methods
            .iter()
            .filter_map(|(k, id)| Some((k.strip_prefix(&prefix)?.to_owned(), *id)))
            .collect();
        for v in &s.variants {
            for (method, id) in &found {
                g.methods
                    .entry(format!("{}.{method}", v.name))
                    .or_insert(*id);
            }
        }
    }
    // A generic function whose fail type names a type parameter takes its instance's failure
    // names from each caller (`crate::fails::generics`).
    if m.items
        .iter()
        .any(|i| matches!(&i.kind, ItemKind::Fn(f) if !f.tparams.is_empty() && f.fail.is_some()))
    {
        let decls = g.decls.get_or_insert_with(|| crate::fails::decls(&m.items));
        for (name, generic) in crate::fails::generics(decls, &m.items) {
            if let Some(id) = g.fns.get(&name) {
                g.generics.insert(*id, Rc::new(generic));
            }
        }
    }
    // A later item of the same name replaces an earlier one; compile only the live ones.
    let live: HashSet<usize> = g.fns.values().chain(g.methods.values()).copied().collect();
    for (id, name, declaring, f, ih) in std::mem::take(&mut g.pending) {
        if live.contains(&id) {
            let code = FnC::item(&mut g, id, name, declaring, f, ih);
            g.codes[id] = Some(code);
        }
    }
    Ok(Program {
        codes: g
            .codes
            .into_iter()
            .enumerate()
            .map(|(id, c)| {
                let mut c = c.unwrap_or_default();
                c.id = id as u32;
                c.lends = crate::lend::params(&c);
                Rc::new(c)
            })
            .collect(),
        fns: g.fns,
        methods: g.methods,
        ranks: Rc::new(crate::order::Ranks::of(m)),
    })
}

/// The names a predicate reads, in first-use order.
/// The names a clause reads, its callee first when that is a single name: a local closure, `out` or
/// a snapshot.
fn free_vars(e: &Expr) -> Vec<Name> {
    let atoms: Vec<&Atom> = match e {
        Expr::Atom(a) => vec![a],
        Expr::Call(c) => c
            .args
            .iter()
            .filter_map(|a| match a {
                Arg::Value(_, a, _) => Some(a),
                // A predicate takes no place argument (E017).
                Arg::Place(..) | Arg::Cap(..) => None,
            })
            .collect(),
    };
    let mut out: Vec<Name> = match e {
        Expr::Call(c) if c.path.len() == 1 => vec![c.path[0].clone()],
        _ => Vec::new(),
    };
    for a in atoms {
        if let Atom::Name(n, _) = a
            && !out.contains(n)
        {
            out.push(n.clone());
        }
    }
    out
}

fn is_sender(t: &Type) -> bool {
    matches!(t, Type::Named(n) if n.path.last().is_some_and(|s| s == "Sender"))
}

/// A `MutexGuard`, or the `try_lock` option of one, which holds the lock while it is `Some`.
fn is_guard(t: &Type) -> bool {
    match t {
        Type::Named(n) => match n.path.last().map(String::as_str) {
            Some("MutexGuard") => true,
            Some("Option") => matches!(n.args.as_slice(), [TArg::Type(t)] if is_guard(t)),
            _ => false,
        },
        _ => false,
    }
}

fn param_name(p: &Param) -> &Name {
    let (Param::Value { name, .. } | Param::Cap { name, .. }) = p;
    name
}

/// The names pattern `p` binds; a bare name among `n`, the module's variants, is no binding.
fn pat_binds(p: &Pat, n: &HashSet<Name>, out: &mut Vec<Name>) {
    match p {
        Pat::Bind(x) if !n.contains(x) => out.push(x.clone()),
        Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs.iter().for_each(|(_, p)| pat_binds(p, n, out)),
        Pat::Tuple(ps) | Pat::Or(ps) => ps.iter().for_each(|p| pat_binds(p, n, out)),
        Pat::Slice { elems, rest } => {
            elems.iter().for_each(|p| pat_binds(p, n, out));
            if let Some(Some(x)) = rest {
                out.push(x.clone());
            }
        }
        _ => {}
    }
}

/// The names a body binds, outside nested closures; with `writes`, also the names it assigns or
/// passes `inout`.
fn binds(b: &Block, variants: &HashSet<Name>, writes: bool, out: &mut Vec<Name>) {
    fn call(c: &Call, writes: bool, out: &mut Vec<Name>) {
        if !writes {
            return;
        }
        for a in &c.args {
            if let Arg::Value(Conv::Inout, Atom::Name(n, _), _) = a {
                out.push(n.clone());
            }
        }
    }
    fn rhs(r: &Rhs, writes: bool, out: &mut Vec<Name>) {
        match r {
            Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => call(c, writes, out),
            _ => {}
        }
    }
    fn expr(e: &Expr, writes: bool, out: &mut Vec<Name>) {
        if let Expr::Call(c) = e {
            call(c, writes, out);
        }
    }
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let { pat: p, rhs: r, .. } => {
                rhs(r, writes, out);
                pat_binds(p, variants, out);
            }
            StmtKind::Assign { place, rhs: r, .. } => {
                rhs(r, writes, out);
                if writes {
                    out.push(place.root.clone());
                }
            }
            StmtKind::Rhs(r) => rhs(r, writes, out),
            StmtKind::If { then, els, .. } => {
                binds(then, variants, writes, out);
                if let Some(e) = els {
                    binds(e, variants, writes, out);
                }
            }
            StmtKind::Match { arms, .. } => {
                for (p, b) in arms {
                    pat_binds(p, variants, out);
                    binds(b, variants, writes, out);
                }
            }
            StmtKind::Loop { body, .. } | StmtKind::Unsafe(body) => {
                binds(body, variants, writes, out)
            }
            StmtKind::Jp { params, body, .. } => {
                out.extend(params.iter().map(param_name).cloned());
                binds(body, variants, writes, out);
            }
            StmtKind::With { name, body, .. } => {
                out.push(name.clone());
                binds(body, variants, writes, out);
            }
            StmtKind::Deadline { body, .. } => binds(body, variants, writes, out),
            StmtKind::Par { blocks, .. } => {
                blocks.iter().for_each(|b| binds(b, variants, writes, out))
            }
            StmtKind::Become(c) => call(c, writes, out),
            StmtKind::Assert(e) => expr(e, writes, out),
            _ => {}
        }
    }
}

/// A name a `let` rebound, with the register and type it had before.
type Shadowed = (Name, Option<Reg>, Option<Type>);

enum Scope {
    Loop {
        label: Name,
        start: u32,
        breaks: Vec<usize>,
        /// With a `decreases`, the `continue` jumps to patch to the measure check before the
        /// edge back.
        latch: Option<Vec<usize>>,
    },
    With {
        reg: Reg,
        saved: Reg,
    },
    Deadline {
        saved: Reg,
        floor: Reg,
        shield: bool,
    },
    Sup,
    /// A plain `par` holding its arms' output.
    Hold,
    Block {
        jps: Vec<JoinPoint>,
        cont: Option<Reg>,
        /// `SetCont` ops to point past the current statement; `None` inside a join point body,
        /// which returns where the jump into it would have.
        sets: Option<Vec<usize>>,
    },
}

struct FnC<'g, 'm> {
    g: &'g mut Globals<'m>,
    code: Code,
    regs: Map<Name, Reg>,
    /// The declared type of each local bound so far.
    tys: Map<Name, Type>,
    scopes: Vec<Scope>,
    fs_caps: Vec<Name>,
    /// Per open block, the names a `let` there rebound, with the register and type each had
    /// before, so the outer binding (or the unit variant) is read again once the block ends.
    shadows: Vec<Vec<Shadowed>>,
    /// Every name bound so far; a `let` of one of them is a new binding in its own register.
    bound: HashSet<Name>,
    /// The `let`s of `par` branch join point bodies whose names the `par` exports
    /// (`bindings::jp_exports`), and the register and type each such name got there.
    jp_exports: std::collections::HashMap<*const Stmt, Vec<Name>>,
    jp_regs: std::collections::HashMap<(*const Stmt, Name), (Reg, Option<Type>)>,
    /// For each name with a register now, the index in `code.names` of its open range.
    open: Map<Name, usize>,
    /// The `Read` of a lent element just compiled (`lends_element`), and the count of call
    /// sites before its call: the call's statement decides whether it becomes a `Take`.
    lent: Option<(usize, usize)>,
    /// The next statement stores a taken element back: it moves the value, as it was moved out.
    give_back: bool,
    /// The last pc taken as a jump target; ops before it cannot fuse with ops after.
    barrier: u32,
    /// The statement being compiled.
    at: Span,
    /// Booleans bound to a comparison of two atoms, for the message of an `assert` on them.
    /// The sides of each comparison result bound by `let`, and the type the call names
    /// (`std.cmp.ne[T]`), the type of both sides.
    cmps: Map<Name, ([Atom; 2], Option<Type>)>,
    /// `ensures` predicates with their clause position, checked at every `ret` (R882).
    ensures: Vec<(Expr, u32)>,
    /// The entry value of each parameter `p` an `ensures` reads as `old_p`, with its type, in a
    /// register outside `regs`: a body binding named `old_p` cannot overwrite it (R882).
    olds: Vec<(Name, Reg, Option<Type>)>,
    flags: std::collections::HashMap<Name, Name>,
    item: Option<[u8; 32]>,
    /// The names each enclosing `par concurrent` task binds, innermost last.
    task_binds: Vec<Vec<Name>>,
    /// Names bound at type `Sender[_]`: dropping one may close its channel.
    senders: Vec<Name>,
    guards: Vec<Name>,
    /// The declared fail type of the function or closure being compiled.
    fail: Option<Type>,
    /// The declared result type of the function or closure being compiled: a literal `ret`
    /// takes it (`crate::literal_at`).
    ret: Option<Type>,
    /// What a `?` compares a failure with, once one asked (`crate::fails::Own`).
    own: Option<crate::fails::Own>,
    /// The hidden parameters that hold the failure names of the function's type parameters
    /// (`crate::fails::Generic`).
    fail_regs: Vec<(Name, Reg)>,
    /// The position the next loop or measure clause takes (RFC 0195 D2).
    clause: u32,
    /// The first clause position of each checked loop, by the address of its statement.
    loops: std::collections::HashMap<*const Stmt, u32>,
    /// The function's `decreases`, checked at each call of it by name.
    measure: Option<measure::FnMeasure>,
}

impl<'g, 'm> FnC<'g, 'm> {
    /// The slot and initializer code of the top-level `Lazy` that call `c` of `name` reads,
    /// unless a local of the name hides it (RFC 0139 D3).
    fn lazy_callee(&self, c: &Call, name: &str) -> Option<(usize, usize)> {
        if !c.args.is_empty() || (c.path.len() == 1 && self.regs.contains_key(name)) {
            return None;
        }
        let (slot, init) = self.g.lazies.get(name)?;
        Some((*slot, *self.g.fns.get(init)?))
    }

    fn new(
        g: &'g mut Globals<'m>,
        params: &[Param],
        hidden: &[Name],
        body: Option<&Block>,
        extra: &[Name],
    ) -> Self {
        let empty = Block { stmts: Vec::new() };
        let flags = yan_check::drop_flags(&g.ctors, params, body.unwrap_or(&empty));
        let mut c = FnC {
            g,
            code: Code::default(),
            regs: Map::default(),
            tys: Map::default(),
            scopes: Vec::new(),
            fs_caps: params
                .iter()
                .filter_map(|p| match p {
                    Param::Cap { name, ty } if ty.path == ["Fs"] && ty.args.is_empty() => {
                        Some(name.clone())
                    }
                    _ => None,
                })
                .collect(),
            shadows: Vec::new(),
            jp_exports: std::collections::HashMap::new(),
            jp_regs: std::collections::HashMap::new(),
            bound: HashSet::new(),
            open: Map::default(),
            lent: None,
            give_back: false,
            barrier: 0,
            at: Span::default(),
            cmps: Map::default(),
            ensures: Vec::new(),
            olds: Vec::new(),
            flags,
            item: None,
            task_binds: Vec::new(),
            senders: Vec::new(),
            guards: Vec::new(),
            fail: None,
            ret: None,
            own: None,
            fail_regs: Vec::new(),
            clause: 0,
            loops: Default::default(),
            measure: None,
        };
        for p in params {
            if let Param::Cap { name, ty } = p {
                c.tys.insert(name.clone(), Type::Named(ty.clone()));
            }
            if let Param::Value { name, ty, .. } = p {
                if is_sender(ty) {
                    c.senders.push(name.clone());
                }
                c.tys.insert(name.clone(), ty.clone());
            }
            let r = c.temp();
            // A repeated parameter name keeps its first slot.
            if !c.regs.contains_key(param_name(p)) {
                c.bound.insert(param_name(p).clone());
                c.rebind(param_name(p), Some(r));
            }
        }
        for t in hidden {
            let r = c.temp();
            c.fail_regs.push((t.clone(), r));
        }
        c.code.nparams = c.code.nregs;
        // A capture is a local, whatever constant it shadows.
        for n in extra {
            c.reg_of(n);
        }
        let mut names = Vec::new();
        if let Some(b) = body {
            binds(b, c.g.ctors.variants(), true, &mut names);
        }
        // A name that is also a constant gets its register where it is bound, so a read
        // before then is the constant's.
        for n in names {
            if !c.g.consts.contains_key(&n) {
                c.reg_of(&n);
            }
        }
        c
    }

    fn item(
        g: &'g mut Globals<'m>,
        id: usize,
        name: Name,
        declaring: Name,
        f: &FnDef,
        item: Option<[u8; 32]>,
    ) -> Code {
        let hidden = g
            .generics
            .get(&id)
            .map(|p| p.hidden.clone())
            .unwrap_or_default();
        let mut c = FnC::new(g, &f.params, &hidden, f.body.as_ref(), &[]);
        c.fail = f.fail.clone();
        c.code.diverges = f.fail.as_ref().is_some_and(crate::replay::declared);
        c.ret = Some(f.ret.clone());
        c.code.declaring_item = declaring;
        c.code.name = name;
        c.code.decl = f.name_span;
        c.at = f.name_span;
        c.item = item;
        let mut clause = 0;
        for k in &f.contracts {
            match k {
                Contract::Requires(e) => {
                    let t = c.temp();
                    c.expr(e, t);
                    let info = c.code.contracts.len() as u32;
                    let vars = free_vars(e)
                        .into_iter()
                        .filter_map(|n| c.regs.get(&n).map(|r| (n, *r)))
                        .collect();
                    c.code.contracts.push(ContractC {
                        item,
                        clause,
                        kind: ClauseKind::Requires,
                        vars,
                        now: Vec::new(),
                        prev: Vec::new(),
                    });
                    c.emit(Op::Check { src: t, info });
                    clause += 1;
                }
                Contract::Ensures(e) => {
                    // In `unchecked-proven` the clause keeps its position and is not checked
                    // (8.5).
                    if c.g.checks_ensures {
                        c.bind_olds(e);
                        c.ensures.push((e.clone(), clause));
                    }
                    clause += 1;
                }
                Contract::Cost { steps, alloc } => {
                    // Both bounds are evaluated before either counter starts.
                    let mut begins = Vec::new();
                    for (e, alloc) in [(steps, false), (alloc, true)] {
                        let Some(e) = e else { continue };
                        let t = c.temp();
                        c.expr(e, t);
                        begins.push((t, alloc));
                    }
                    for (t, alloc) in begins {
                        let info = c.code.contracts.len() as u32;
                        c.code.contracts.push(ContractC {
                            item,
                            clause,
                            kind: ClauseKind::Cost,
                            vars: Vec::new(),
                            now: Vec::new(),
                            prev: Vec::new(),
                        });
                        c.emit(Op::CostBegin {
                            src: t,
                            info,
                            alloc,
                        });
                    }
                    clause += 1;
                }
                _ => {}
            }
        }
        c.clause = clause;
        c.fn_measure(id, f);
        match &f.body {
            Some(b) => {
                c.block(b);
                c.fell_off("function body ended without `ret`");
            }
            None => c.fell_off("call of a function without a body"),
        }
        c.code
    }

    /// What a `?` compares a failure with: the names this function's declared fail type admits,
    /// with those its type parameters' instances admit (`crate::fails`).
    fn own_fail(&mut self) -> crate::fails::Own {
        if let Some(own) = &self.own {
            return own.clone();
        }
        let own = match &self.fail {
            Some(t) => {
                let m = self.g.module;
                let decls = self
                    .g
                    .decls
                    .get_or_insert_with(|| crate::fails::decls(&m.items));
                crate::fails::Own::of(decls, t, &self.fail_regs)
            }
            None => crate::fails::Own::Unchecked,
        };
        self.own = Some(own.clone());
        own
    }

    /// The hidden arguments of a call `c` of the generic function `g` (`crate::fails::Generic`):
    /// for each type parameter it compares failures with, the names its instance admits, a
    /// list as a constant or the caller's own hidden parameter, or `Unit` when not known.
    fn fail_args(&mut self, c: &Call, g: &crate::fails::Generic) -> Vec<ArgC> {
        let mine: Vec<Name> = self.fail_regs.iter().map(|(n, _)| n.clone()).collect();
        let m = self.g.module;
        let mut out = Vec::new();
        for q in &g.hidden {
            let t = g
                .tparams
                .iter()
                .position(|t| t == q)
                .and_then(|i| c.targs.get(i));
            let admits = match t {
                Some(TArg::Type(t)) => {
                    let decls = self
                        .g
                        .decls
                        .get_or_insert_with(|| crate::fails::decls(&m.items));
                    crate::fails::admits(decls, t, &mine)
                }
                _ => None,
            };
            let arg = match admits {
                Some(a) if a.params.is_empty() => {
                    ArgC::Val(self.konst(crate::fails::names_value(&a.names)))
                }
                Some(a) if a.names.is_empty() && a.params.len() == 1 => {
                    let r = self.fail_regs.iter().find(|(n, _)| *n == a.params[0]);
                    match r {
                        Some((_, r)) => ArgC::Val(Opnd::reg(*r)),
                        None => ArgC::Val(self.konst(Value::Unit)),
                    }
                }
                _ => ArgC::Val(self.konst(Value::Unit)),
            };
            out.push(arg);
        }
        out
    }

    /// Snapshot each parameter `p` that `e` reads as `old_p` (its entry value) before the body runs;
    /// a parameter itself named `old_p` is read as itself.
    fn bind_olds(&mut self, e: &Expr) {
        for n in free_vars(e) {
            if let Some(p) = n.strip_prefix("old_")
                && !self.bound.contains(&n)
                && !self.olds.iter().any(|(o, ..)| *o == n)
                && let Some(src) = self.regs.get(p).copied()
            {
                let dst = self.temp();
                self.emit(Op::Move {
                    dst,
                    src: Opnd(src),
                });
                let ty = self.tys.get(p).cloned();
                self.olds.push((n, dst, ty));
            }
        }
    }

    fn ret(&mut self, a: &Atom) {
        let ty = self.ret.clone();
        let o = match self.typed_atom(a, ty.as_ref()) {
            Ok(o) => o,
            Err(m) => return self.unsupported(m),
        };
        self.emit(Op::Ret(o));
    }

    fn check_ensures(&mut self, a: &Atom) {
        let ty = self.ret.clone();
        let o = match self.typed_atom(a, ty.as_ref()) {
            Ok(o) => o,
            Err(m) => return self.unsupported(m),
        };
        // `out` gets its own register: a source binding named `out` keeps its value for the
        // cleanup that follows the check.
        let out = self.temp();
        let name = "out".to_owned();
        let shadowed = self.rebind(&name, Some(out));
        self.emit(Op::Move { dst: out, src: o });
        let mut body = Vec::new();
        for (n, r, ty) in self.olds.clone() {
            let had = self.rebind(&n, Some(r));
            let had_ty = match ty {
                Some(t) => self.tys.insert(n.clone(), t),
                None => self.tys.remove(&n),
            };
            body.push((n, had, had_ty));
        }
        for (e, clause) in self.ensures.clone() {
            let t = self.temp();
            self.expr(&e, t);
            let info = self.code.contracts.len() as u32;
            let vars = free_vars(&e)
                .into_iter()
                .filter_map(|n| self.regs.get(&n).map(|r| (n, *r)))
                .collect();
            self.code.contracts.push(ContractC {
                item: self.item,
                clause,
                kind: ClauseKind::Ensures,
                vars,
                now: Vec::new(),
                prev: Vec::new(),
            });
            self.emit(Op::Check { src: t, info });
        }
        for (n, had, had_ty) in body {
            self.rebind(&n, had);
            match had_ty {
                Some(t) => self.tys.insert(n, t),
                None => self.tys.remove(&n),
            };
        }
        match shadowed {
            Some(r) => self.rebind(&name, Some(r)),
            None => self.rebind(&name, None),
        };
    }

    fn closure(&mut self, k: &Closure, names: &[Name]) -> usize {
        let id = self.g.codes.len();
        self.g.codes.push(None);
        let outer = self.tys.clone();
        let captured_fs: Vec<_> = self
            .fs_caps
            .iter()
            .filter(|n| names.contains(n))
            .cloned()
            .collect();
        let mut c = FnC::new(self.g, &k.params, &[], Some(&k.body), names);
        c.fs_caps.extend(captured_fs);
        c.fail = k.fail.clone();
        c.code.diverges = k.fail.as_ref().is_some_and(crate::replay::declared);
        c.ret = Some(k.ret.clone());
        for (n, t) in outer {
            c.tys.entry(n).or_insert(t);
        }
        c.code.name = format!("closure in {}", self.code.name);
        c.code.declaring_item = self.code.declaring_item.clone();
        c.code.decl = self.at;
        c.at = self.at;
        c.code.capture_regs = names.iter().map(|n| c.regs[n]).collect();
        let by_ref: Vec<Reg> = k
            .captures
            .iter()
            .filter(|(conv, ..)| *conv == Conv::Inout)
            .map(|(_, n, _)| c.regs[n])
            .collect();
        c.code.by_ref = by_ref.into_iter().map(|r| (r, c.temp())).collect();
        c.block(&k.body);
        c.fell_off("function body ended without `ret`");
        let code = c.code;
        self.g.codes[id] = Some(code);
        id
    }

    /// Records the type of each name `p` binds in a value of type `t`, where `p` stands at
    /// `site`.
    fn bind_tys(&mut self, p: &Pat, t: &Type, site: yan_core::bindings::Site) {
        let (tys, bound) = (&mut self.tys, &mut self.bound);
        yan_core::bindings::bind(self.g.module, p, t, site, &mut |n, t| {
            bound.insert(n.clone());
            tys.insert(n.clone(), t.clone());
        });
    }

    fn reg_of(&mut self, n: &Name) -> Reg {
        if let Some(r) = self.regs.get(n) {
            return *r;
        }
        let r = self.temp();
        self.rebind(n, Some(r));
        r
    }

    /// Bind `n` to register `r`, or to no register (a unit variant again), from the next op on,
    /// and end the range of the register it had, so the debugger reads at each op the register
    /// that op reads (R962). Returns the register it had.
    fn rebind(&mut self, n: &Name, r: Option<Reg>) -> Option<Reg> {
        let at = self.code.ops.len() as u32;
        if let Some(i) = self.open.remove(n) {
            self.code.names[i].live.end = at;
        }
        match r {
            Some(r) => {
                self.open.insert(n.clone(), self.code.names.len());
                self.code.names.push(Bound {
                    name: n.clone(),
                    reg: r,
                    live: at..OPEN,
                });
                self.regs.insert(n.clone(), r)
            }
            None => self.regs.remove(n),
        }
    }

    /// The type of the value a `let` at type `ty` binds whole when `rhs` is a `lazy` item's view
    /// (RFC 0139 D4): a call of the item, or a name bound to one, whose `View[T]` is the item's
    /// `T` itself, so its `copy` is a `T`, as `yan_check`'s `lazy_view_of` and native code's
    /// `lazy_let` read it.
    fn lazy_value(&self, rhs: &Rhs, ty: &Type) -> Option<Type> {
        let Type::Named(v) = ty else { return None };
        let ([view], [TArg::Type(t)]) = (v.path.as_slice(), v.args.as_slice()) else {
            return None;
        };
        let lazy = match rhs {
            Rhs::Call(c) => self.lazy_callee(c, &c.path.join(".")).is_some(),
            Rhs::Atom(Atom::Name(a, _)) => self.tys.get(a) == Some(t),
            _ => false,
        };
        (view == "View" && lazy).then(|| t.clone())
    }

    /// The type of the place `p` when it is a view, whose `copy` is the owned value it shows.
    fn view_at(&self, p: &Place) -> Option<Type> {
        let root = self.tys.get(&p.root)?;
        let t = yan_core::lent::place_ty(self.g.module, root, &p.projs)?;
        self.g.ctors.owned_copy(&t).map(|_| t)
    }

    /// `copy p` of a view (4.2): a new list of copies of its elements, or a new `str` of a
    /// `StrView`'s chars, made by the std function elaboration calls for a surface `copy`
    /// (`std.list.of_view`, `std.text.of_view`).
    fn copy_view(&mut self, p: &Place, dst: Reg) {
        let Some(Type::Named(t)) = self.view_at(p) else {
            return self.unsupported("`copy` of a view of no known type");
        };
        let at = p.root_span;
        let v = self.temp();
        self.rhs(&Rhs::Proj(p.clone()), v);
        // A name no Yan Core local can take holds the operand.
        let held: Name = "%view".into();
        let outer = self.regs.insert(held.clone(), v);
        let (path, targs): (&[&str], _) = match t.path[0].as_str() {
            "StrView" => (&["std", "text", "of_view"], Vec::new()),
            _ => (&["std", "list", "of_view"], t.args.clone()),
        };
        let c = Call {
            path: path.iter().map(|s| (*s).into()).collect(),
            span: at,
            targs,
            args: vec![Arg::Value(Conv::Let, Atom::Name(held.clone(), at), at)],
        };
        self.call(&c, Mode::Plain, dst);
        match outer {
            Some(r) => self.regs.insert(held, r),
            None => self.regs.remove(&held),
        };
    }

    fn temp(&mut self) -> Reg {
        let r = self.code.nregs;
        self.code.nregs += 1;
        r
    }

    fn emit(&mut self, op: Op) -> usize {
        self.code.ops.push(op);
        self.code.spans.push(self.at);
        self.code.ops.len() - 1
    }

    /// The next pc, as a jump target.
    fn pc(&mut self) -> u32 {
        self.barrier = self.code.ops.len() as u32;
        self.barrier
    }

    /// Jump when `cond` is `when`. An integer compare into `cond` just before fuses with it.
    fn branch(&mut self, cond: Opnd, when: bool) -> usize {
        let n = self.code.ops.len();
        if n as u32 > self.barrier
            && let Some(Op::Int {
                op: IntOp::Cmp(c),
                dst,
                a,
                b,
                site,
                ..
            }) = self.code.ops.last().copied()
            && cond.konst().is_none()
            && cond.idx() == dst as usize
        {
            self.code.ops[n - 1] = Op::CmpJmp {
                when,
                c,
                dst,
                a,
                b,
                to: 0,
                site,
            };
            return n - 1;
        }
        self.emit(if when {
            Op::JmpIf { cond, to: 0 }
        } else {
            Op::JmpIfNot { cond, to: 0 }
        })
    }

    fn patch(&mut self, at: usize, to: u32) {
        match &mut self.code.ops[at] {
            Op::Jmp(t)
            | Op::Loop(t)
            | Op::JmpIfNot { to: t, .. }
            | Op::JmpIf { to: t, .. }
            | Op::CmpJmp { to: t, .. }
            | Op::SetCont { to: t, .. }
            | Op::Match { to: t, .. } => *t = to,
            _ => unreachable!("patched op has no target"),
        }
    }

    /// The trap at the end of a body, which no statement wrote: it has no span, so coverage
    /// does not count it as code (R303).
    fn fell_off(&mut self, msg: &str) {
        self.at = Span::default();
        self.unsupported(msg);
    }

    fn unsupported(&mut self, msg: impl Into<String>) {
        self.code.msgs.push(msg.into());
        let i = self.code.msgs.len() as u32 - 1;
        self.emit(Op::Unsupported(i));
    }

    fn konst(&mut self, v: Value) -> Opnd {
        self.code.consts.push(v);
        Opnd((self.code.consts.len() as u32 - 1) | K)
    }

    /// The operand for a name read, or the message for an unbound name.
    fn lookup(&mut self, n: &Name) -> Result<Opnd, String> {
        if let Some(r) = self.regs.get(n) {
            return Ok(Opnd(*r));
        }
        if let Some(v) = self.g.consts.get(n) {
            return Ok(self.konst(v.clone()));
        }
        if self.g.ctors.units().contains(n) {
            return Ok(self.konst(Value::Data {
                name: n.into(),
                fields: Vec::new(),
            }));
        }
        Err(format!("unbound name `{n}`"))
    }

    /// The static type of side `a` of a comparison whose other side is `other`, as native code
    /// finds it (`yan_mir`'s `lower::assert`): the type the call names; without one, a local's
    /// own, a module constant's declared one or a literal's, and a name that is neither a local
    /// nor a constant (a fieldless variant) takes the other side's.
    fn side_type(&self, a: &Atom, other: &Atom, want: Option<&Type>) -> Option<String> {
        if let Some(t) = want {
            return Some(yan_core::type_text(t));
        }
        let own = |x: &Atom| match x {
            Atom::Name(n, _) if !self.regs.contains_key(n) && self.g.consts.contains_key(n) => {
                self.g.const_tys.get(n).cloned()
            }
            Atom::Name(n, _) => self.tys.get(n).map(yan_core::type_text),
            Atom::Lit(l, _) => Some(l.type_text().to_owned()),
        };
        match a {
            Atom::Name(n, _) if !self.regs.contains_key(n) && !self.g.consts.contains_key(n) => {
                own(other)
            }
            _ => own(a),
        }
    }

    fn atom(&mut self, a: &Atom) -> Result<Opnd, String> {
        match a {
            Atom::Lit(l, _) => match literal(l) {
                Ok(v) => Ok(self.konst(v)),
                Err(crate::Stop::Unsupported(m)) => Err(m),
                Err(crate::Stop::Panic(p)) => Err(p.message),
                Err(crate::Stop::Limit(m)) => Err(m.to_owned()),
            },
            Atom::Name(n, _) => self.lookup(n),
        }
    }

    /// [`Self::atom`], a literal written where type `ty` is declared taking that type
    /// ([`crate::literal_at::value`], #2894 item 8).
    fn typed_atom(&mut self, a: &Atom, ty: Option<&Type>) -> Result<Opnd, String> {
        if let (Atom::Lit(l, _), Some(t)) = (a, ty)
            && let Some(v) = crate::literal_at::value(l, t)
        {
            return Ok(self.konst(v));
        }
        self.atom(a)
    }

    /// A tuple of `xs`, each element a literal takes its type in `tys` where that has one.
    fn tuple(&mut self, xs: &[Atom], tys: &[Type], dst: Reg) {
        let xs: Result<Vec<_>, String> = (xs.iter().enumerate())
            .map(|(i, a)| self.typed_atom(a, tys.get(i)))
            .collect();
        match xs {
            Ok(xs) => {
                self.code.lists.push(xs);
                let list = self.code.lists.len() as u32 - 1;
                self.emit(Op::Tuple { dst, list });
            }
            Err(m) => self.unsupported(m),
        }
    }

    /// The module's records, sums and newtypes, built at the first use.
    fn decls(&mut self) -> &std::collections::HashMap<String, yan_core::facts::Decl> {
        let m = self.g.module;
        self.g
            .decls
            .get_or_insert_with(|| crate::fails::decls(&m.items))
    }

    /// Emit a move of `a` into `dst`, or the op that fails as reading it would.
    fn atom_into(&mut self, a: &Atom, dst: Reg) {
        match self.atom(a) {
            Ok(src) => {
                self.emit(Op::Move { dst, src });
            }
            Err(m) => self.unsupported(m),
        }
    }

    fn block(&mut self, b: &Block) {
        self.block_in(b, false);
    }

    /// A `par` branch: its bindings stay to the end of the enclosing block (R427), so the names
    /// it rebinds are restored there, unless a branch of the `par` can jump out of it, when they
    /// end with the branch, as the checker has it (`yan_check::par_exports`, #3148).
    fn par_branch(&mut self, b: &Block, export: bool) {
        self.block_in(b, export);
    }

    /// Compiles `b`. With `export`, the names it rebound stay rebound to the end of the
    /// enclosing block. A join point body's bindings end with that body (#3406).
    fn block_in(&mut self, b: &Block, export: bool) {
        let has_jp = b
            .stmts
            .iter()
            .any(|s| matches!(s.kind, StmtKind::Jp { .. }));
        let cont = has_jp.then(|| self.temp());
        self.scopes.push(Scope::Block {
            jps: Vec::new(),
            cont,
            sets: None,
        });
        self.shadows.push(Vec::new());
        let top = self.scopes.len() - 1;
        for (i, s) in b.stmts.iter().enumerate() {
            if let StmtKind::Jp { name, params, body } = &s.kind {
                let over = self.emit(Op::Jmp(0));
                let start = self.pc();
                let ps = params.iter().map(|p| self.reg_of(param_name(p))).collect();
                // Each parameter's type, which a literal argument of a `jump` takes.
                let ts = (params.iter())
                    .map(|p| match p {
                        Param::Value { ty, .. } => Some(ty.clone()),
                        _ => None,
                    })
                    .collect();
                for p in params {
                    if let Param::Value { name, ty, .. } = p {
                        self.tys.insert(name.clone(), ty.clone());
                    }
                }
                let Scope::Block { jps, sets, .. } = &mut self.scopes[top] else {
                    unreachable!()
                };
                jps.push((name.clone(), start, ps, ts));
                *sets = None;
                self.block(body);
                self.emit(Op::JmpCont(cont.expect("block has a join point")));
                let end = self.pc();
                self.patch(over, end);
                continue;
            }
            if let Scope::Block { sets, .. } = &mut self.scopes[top] {
                *sets = Some(Vec::new());
            }
            if !self.ensures.is_empty()
                && let Some(a) = yan_check::return_check_at(b, i, &self.flags)
            {
                self.check_ensures(a);
            }
            let lends = lends_element(&b.stmts[i..]);
            self.stmt(s);
            let at = std::ptr::from_ref(s);
            for n in self.jp_exports.get(&at).cloned().unwrap_or_default() {
                if let Some(&r) = self.regs.get(&n) {
                    let ty = self.tys.get(&n).cloned();
                    self.jp_regs.insert((at, n), (r, ty));
                }
            }
            // The element moves out only for a std binding: it runs no Yan frame that could see
            // the place before the store back, and a panic there ends the run (#2449).
            if let Some((at, sites)) = self.lent.take()
                && self.code.sites.len() == sites + 1
                && matches!(self.code.sites[sites].callee, Callee::Native)
                && let Op::Read { dst, place } = self.code.ops[at]
            {
                self.code.ops[at] = Op::Take { dst, place };
                self.give_back = true;
            }
            if lends && matches!(self.code.ops.last(), Some(Op::Read { .. })) {
                self.lent = Some((self.code.ops.len() - 1, self.code.sites.len()));
            }
            let Scope::Block { sets, .. } = &mut self.scopes[top] else {
                unreachable!()
            };
            let pending = sets.take().unwrap_or_default();
            if !pending.is_empty() {
                let end = self.pc();
                for at in pending {
                    self.patch(at, end);
                }
            }
        }
        let shadows = self.shadows.pop().unwrap_or_default();
        if export && !self.shadows.is_empty() {
            self.shadows.last_mut().expect("checked").extend(shadows);
            self.scopes.pop();
            return;
        }
        for (n, reg, ty) in shadows.into_iter().rev() {
            self.rebind(&n, reg);
            if let Some(t) = ty {
                self.tys.insert(n, t);
            }
        }
        self.scopes.pop();
    }

    fn stmt(&mut self, s: &Stmt) {
        let outer = std::mem::replace(&mut self.at, s.span);
        self.stmt_ops(s);
        self.at = outer;
    }

    fn stmt_ops(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let { pat, rhs, ty, .. } => match pat {
                Pat::Bind(n) => {
                    // A `let`'s whole name binds even where a unit variant or an outer binding
                    // shares it (`bindings::Site::Let`, R962); that one is read again after the
                    // block. The initializer still reads the binding it replaces, a constant's
                    // too.
                    let fresh = (self.g.ctors.units().contains(n)
                        || self.g.consts.contains_key(n)
                        || !self.bound.insert(n.clone()))
                    .then(|| self.temp());
                    let dst = match fresh {
                        Some(r) => r,
                        None => self.reg_of(n),
                    };
                    match rhs {
                        Rhs::Widen { place, .. } => self.widen(place, ty, dst),
                        _ if let Some(v) = typed_literal(rhs, ty) => {
                            let src = self.konst(v);
                            self.emit(Op::Move { dst, src });
                        }
                        Rhs::Ctor(Ctor::Tuple(xs)) if let Type::Tuple(ts) = ty => {
                            self.tuple(xs, ts, dst)
                        }
                        Rhs::Ctor(Ctor::Named {
                            path,
                            fields,
                            targs,
                        }) => self.named_ctor(path, fields, targs, Some(ty), dst),
                        _ => self.rhs(rhs, dst),
                    }
                    if let Some(r) = fresh {
                        let reg = self.rebind(n, Some(r));
                        let ty = self.tys.get(n).cloned();
                        if let Some(scope) = self.shadows.last_mut() {
                            scope.push((n.clone(), reg, ty));
                        }
                    }
                    let held = self.lazy_value(rhs, ty).unwrap_or_else(|| ty.clone());
                    self.tys.insert(n.clone(), held);
                    if is_sender(ty) {
                        self.senders.push(n.clone());
                    }
                    if is_guard(ty) {
                        self.guards.push(n.clone());
                    }
                    match comparison(rhs) {
                        Some(cmp) => self.cmps.insert(n.clone(), cmp),
                        None => self.cmps.remove(n),
                    };
                }
                _ => {
                    self.bind_tys(pat, ty, yan_core::bindings::Site::Let);
                    let t = self.temp();
                    self.rhs(rhs, t);
                    let p = self.pat(pat);
                    let at = self.emit(Op::Match {
                        pat: p,
                        src: t,
                        to: 0,
                    });
                    let over = self.emit(Op::Jmp(0));
                    let fail = self.pc();
                    self.patch(at, fail);
                    self.emit(Op::Panic("unreachable"));
                    let end = self.pc();
                    self.patch(over, end);
                }
            },
            StmtKind::Assign { place, rhs, .. } => {
                if place.projs.is_empty() {
                    let dst = self.reg_of(&place.root);
                    let ty = self.tys.get(&place.root).cloned();
                    match (rhs, ty.as_ref().and_then(|t| typed_literal(rhs, t))) {
                        (_, Some(v)) => {
                            let src = self.konst(v);
                            self.emit(Op::Move { dst, src });
                        }
                        (
                            Rhs::Ctor(Ctor::Named {
                                path,
                                fields,
                                targs,
                            }),
                            None,
                        ) => self.named_ctor(path, fields, targs, ty.as_ref(), dst),
                        (_, None) => self.rhs(rhs, dst),
                    }
                } else {
                    let t = match stored(rhs) {
                        Some(w) if std::mem::take(&mut self.give_back) => self.reg_of(w),
                        _ => {
                            let t = self.temp();
                            self.rhs(rhs, t);
                            t
                        }
                    };
                    // A constant is never written (4.1): its temporary would take the store.
                    if !self.regs.contains_key(&place.root)
                        && self.g.consts.contains_key(&place.root)
                    {
                        return self.unsupported(format!(
                            "assignment to a field or element of module constant `{}`",
                            place.root
                        ));
                    }
                    match self.place(place) {
                        Ok(p) => {
                            self.emit(Op::Write { place: p, src: t });
                        }
                        Err(m) => self.unsupported(m),
                    }
                }
            }
            StmtKind::Rhs(rhs) => {
                let t = self.temp();
                self.rhs(rhs, t);
            }
            StmtKind::If { cond, then, els } => {
                let cond = match self.atom(cond) {
                    Ok(c) => c,
                    Err(m) => return self.unsupported(m),
                };
                if els.is_none()
                    && let [only] = &then.stmts[..]
                    && let StmtKind::Break { label, .. } | StmtKind::Continue { label } = &only.kind
                    && self.leave_loop_if(cond, label, matches!(only.kind, StmtKind::Break { .. }))
                {
                    return;
                }
                let at = self.branch(cond, false);
                self.block(then);
                match els {
                    Some(e) => {
                        let over = self.emit(Op::Jmp(0));
                        let l = self.pc();
                        self.patch(at, l);
                        self.block(e);
                        let end = self.pc();
                        self.patch(over, end);
                    }
                    None => {
                        let end = self.pc();
                        self.patch(at, end);
                    }
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let src = self.temp();
                self.atom_into(scrutinee, src);
                let mut ends = Vec::new();
                let ty = match scrutinee {
                    Atom::Name(n, _) => self.tys.get(n).cloned(),
                    Atom::Lit(..) => None,
                };
                for (p, b) in arms {
                    // An arm's binders end with the arm (R1466): one that hides a local gets a
                    // register of its own, and the local is read again after the arm (#3657).
                    let mut names = Vec::new();
                    pat_binds(p, self.g.ctors.variants(), &mut names);
                    names.sort();
                    names.dedup();
                    names.retain(|n| self.regs.contains_key(n));
                    let mut hidden: Vec<Shadowed> = Vec::new();
                    for n in names {
                        let ty = self.tys.get(&n).cloned();
                        let r = self.temp();
                        let reg = self.rebind(&n, Some(r));
                        hidden.push((n, reg, ty));
                    }
                    if let Some(t) = &ty {
                        self.bind_tys(p, t, yan_core::bindings::Site::Test);
                    }
                    let p = self.pat(p);
                    let at = self.emit(Op::Match { pat: p, src, to: 0 });
                    self.block(b);
                    for (n, reg, ty) in hidden.into_iter().rev() {
                        self.rebind(&n, reg);
                        if let Some(t) = ty {
                            self.tys.insert(n, t);
                        }
                    }
                    ends.push(self.emit(Op::Jmp(0)));
                    let next = self.pc();
                    self.patch(at, next);
                }
                self.emit(Op::Panic("unreachable"));
                let end = self.pc();
                for at in ends {
                    self.patch(at, end);
                }
            }
            StmtKind::Loop {
                label,
                invariants,
                decreases,
                body,
            } => {
                let start = self.pc();
                let head = self.loop_head(s, invariants, decreases);
                self.scopes.push(Scope::Loop {
                    label: label.clone(),
                    start,
                    breaks: Vec::new(),
                    latch: head.as_ref().map(|_| Vec::new()),
                });
                self.block(body);
                let Some(Scope::Loop { breaks, latch, .. }) = self.scopes.pop() else {
                    unreachable!()
                };
                if let (Some(head), Some(conts)) = (head, latch) {
                    let at = self.pc();
                    for c in conts {
                        self.patch(c, at);
                    }
                    self.loop_latch(decreases, head);
                }
                self.emit(Op::Loop(start));
                let end = self.pc();
                for at in breaks {
                    self.patch(at, end);
                }
            }
            StmtKind::Break { label, .. } => self.leave_loop(label, true),
            StmtKind::Continue { label } => self.leave_loop(label, false),
            StmtKind::Jp { .. } => {}
            StmtKind::Jump { name, args } => self.jump(name, args),
            StmtKind::Ret(a) => self.ret(a),
            StmtKind::Fail(a) => match self.atom(a) {
                Ok(o) => {
                    if self.code.own.is_none()
                        && let own @ (crate::fails::Own::Names(..) | crate::fails::Own::Params(..)) =
                            self.own_fail()
                    {
                        self.code.own = Some(own);
                    }
                    let shielded = self.in_shield();
                    self.emit(if shielded {
                        Op::FailShield(o)
                    } else {
                        Op::Fail(o)
                    });
                }
                Err(m) => self.unsupported(m),
            },
            StmtKind::Become(c) => {
                if let Some(site) = self.site(c, Mode::Become) {
                    self.emit(Op::Become { site });
                }
            }
            StmtKind::Par { blocks, concurrent } => self.par(blocks, *concurrent),
            StmtKind::Assert(e) => {
                let t = self.temp();
                self.expr(e, t);
                let (sides, want) = match e {
                    Expr::Atom(Atom::Name(n, _)) => match self.cmps.get(n).cloned() {
                        Some((sides, want)) => (Some(sides), want),
                        None => (None, None),
                    },
                    _ => (None, None),
                };
                let mut vars: Vec<(Name, Reg)> = Vec::new();
                for a in sides.iter().flatten() {
                    if let Atom::Name(n, _) = a
                        && !vars.iter().any(|(v, _)| v == n)
                        && let Some(r) = self.regs.get(n)
                    {
                        vars.push((n.clone(), *r));
                    }
                }
                let sides = sides
                    .and_then(|[a, b]| {
                        let (ta, tb) = (
                            self.side_type(&a, &b, want.as_ref())?,
                            self.side_type(&b, &a, want.as_ref())?,
                        );
                        let side = |me: &mut Self, x: &Atom, ty: String| {
                            let kind = yan_rt::panic_text::side_kind(&ty);
                            Some((me.atom(x).ok()?, kind, ty))
                        };
                        Some(vec![side(self, &a, ta)?, side(self, &b, tb)?])
                    })
                    .unwrap_or_default();
                self.code.asserts.push(AssertC {
                    line: s.span.unlinked().line,
                    sides,
                    vars,
                });
                let info = self.code.asserts.len() as u32 - 1;
                self.emit(Op::Assert { src: t, info });
            }
            StmtKind::Unreachable => {
                self.emit(Op::Panic("unreachable"));
            }
            StmtKind::Unsafe(b) => self.block(b),
            // A task's drop of a name of the enclosing frame waits for the frame, which then
            // drops it once, as the native `Unwind` does (R394).
            StmtKind::Drop(d) if (self.task_binds.last()).is_some_and(|b| !b.contains(&d.name)) => {
            }
            StmtKind::Drop(d)
                if (self.tys.get(&d.name)).is_some_and(|t| self.g.runs_drop.of(t)) =>
            {
                self.unsupported("a `drop` body outside `yan run`");
            }
            // Values are shared, so the parts that moved out stay with their owners.
            StmtKind::Drop(Dropped { name: n, .. }) => {
                self.cmps.retain(|_, (sides, _)| {
                    !sides
                        .iter()
                        .any(|a| matches!(a, Atom::Name(m, _) if m == n))
                });
                if let Some(r) = self.regs.get(n) {
                    let r = *r;
                    let sender = self.senders.contains(n);
                    self.emit(if sender {
                        Op::DropSender(r)
                    } else if self.guards.contains(n) {
                        Op::DropGuard(r)
                    } else {
                        Op::Clear(r)
                    });
                }
            }
            StmtKind::Yield(_) => self.unsupported("generators"),
            StmtKind::With { name, .. } if name == "alloc" => {
                self.unsupported("a handler of `alloc` outside the raw-memory machine");
            }
            StmtKind::With {
                name,
                dyn_: false,
                handler,
                body,
            } if name == "supervisor" => {
                let src = match self.atom(handler) {
                    Ok(o) => o,
                    Err(m) => return self.unsupported(m),
                };
                self.emit(Op::SupBegin(src));
                self.scopes.push(Scope::Sup);
                self.block(body);
                self.scopes.pop();
                self.emit(Op::SupEnd);
            }
            StmtKind::With {
                name,
                dyn_: false,
                handler,
                body,
            } => {
                let h = match self.atom(handler) {
                    Ok(h) => h,
                    Err(m) => return self.unsupported(m),
                };
                let new_fs = name == "fs"
                    && !self.fs_caps.contains(name)
                    && !matches!(self.tys.get(name), Some(Type::Named(t)) if t.path != ["Fs"]);
                if new_fs {
                    self.fs_caps.push(name.clone());
                }
                let reg = self.reg_of(name);
                let saved = self.temp();
                self.emit(Op::Restore {
                    dst: saved,
                    src: reg,
                });
                self.emit(Op::Move { dst: reg, src: h });
                self.scopes.push(Scope::With { reg, saved });
                // Nodes 1 to n-1 each get a root supervisor for the binding (RFC 0063 D1).
                let cluster = name == "cluster";
                if cluster {
                    self.emit(Op::SupBegin(h));
                    self.scopes.push(Scope::Sup);
                }
                self.block(body);
                if cluster {
                    self.scopes.pop();
                    self.emit(Op::SupEnd);
                }
                self.scopes.pop();
                if new_fs {
                    self.fs_caps.pop();
                }
                self.emit(Op::Restore {
                    dst: reg,
                    src: saved,
                });
            }
            StmtKind::With { .. } => self.unsupported("`with ... = dyn`"),
            StmtKind::Deadline { at, body, shield } => {
                let src = match self.atom(at) {
                    Ok(o) => o,
                    Err(m) => return self.unsupported(m),
                };
                let saved = self.temp();
                let floor = self.temp();
                self.emit(Op::DeadlineBegin {
                    src,
                    saved,
                    floor,
                    shield: *shield,
                });
                self.scopes.push(Scope::Deadline {
                    saved,
                    floor,
                    shield: *shield,
                });
                self.block(body);
                self.scopes.pop();
                self.emit(Op::DeadlineEnd { saved, floor });
            }
            StmtKind::ComptimeFor { .. } | StmtKind::ComptimeIf { .. } => {
                self.unsupported("stage 0")
            }
            StmtKind::Asm { .. } => self.unsupported("inline assembly"),
            StmtKind::Reuse { name, ctor } => {
                let dst = self.reg_of(name);
                let ty = self.tys.get(name).cloned();
                match ctor {
                    Ctor::Named {
                        path,
                        fields,
                        targs,
                    } => self.named_ctor(path, fields, targs, ty.as_ref(), dst),
                    Ctor::Tuple(_) => self.rhs(&Rhs::Ctor(ctor.clone()), dst),
                }
            }
        }
    }

    /// The branches of a `par` in source order. With `rand` in scope, branch `k` runs under the
    /// split handler of R685, so its stream depends on its task path only (RFC 0019 D5).
    fn par(&mut self, blocks: &[Block], concurrent: bool) {
        let exports = yan_core::bindings::jp_exports(self.g.module, blocks);
        let mine: Vec<(*const Stmt, Name)> = (exports.iter())
            .flat_map(|(&s, ns)| ns.iter().map(move |n| (s, n.clone())))
            .collect();
        self.jp_exports.extend(exports);
        self.par_body(blocks, concurrent);
        // What a branch's join point bodies bind and the `par` exports is read after it in the
        // register its `let` wrote (9.2, `bindings::jp_exports`), restored where the block
        // that holds the `par` ends.
        for (s, n) in mine {
            let Some((reg, ty)) = self.jp_regs.get(&(s, n.clone())).cloned() else {
                continue;
            };
            let old = self.regs.get(&n).copied();
            if old == Some(reg) {
                continue;
            }
            let old_ty = self.tys.get(&n).cloned();
            if let Some(scope) = self.shadows.last_mut() {
                scope.push((n.clone(), old, old_ty));
            }
            self.rebind(&n, Some(reg));
            if let Some(t) = ty {
                self.tys.insert(n, t);
            }
        }
    }

    fn par_body(&mut self, blocks: &[Block], concurrent: bool) {
        if concurrent && blocks.len() > 1 {
            return self.par_tasks(blocks);
        }
        // The arms run in source order; what they write is held to the join (R1515).
        let hold = !concurrent;
        if hold {
            self.emit(Op::HoldBegin);
            self.scopes.push(Scope::Hold);
        }
        self.par_arms(blocks);
        if hold {
            self.scopes.pop();
            self.emit(Op::HoldEnd);
        }
    }

    fn par_arms(&mut self, blocks: &[Block]) {
        let export = yan_check::par_exports(blocks);
        let Some(reg) = self.regs.get("rand").copied() else {
            return blocks.iter().for_each(|b| self.par_branch(b, export));
        };
        let saved = self.temp();
        let c = self.temp();
        self.emit(Op::RandTake { dst: c, src: reg });
        self.emit(Op::Restore {
            dst: saved,
            src: reg,
        });
        self.scopes.push(Scope::With { reg, saved });
        for (k, b) in blocks.iter().enumerate() {
            self.emit(Op::RandBranch {
                dst: reg,
                src: saved,
                c,
                k: k as u32,
            });
            self.par_branch(b, export);
        }
        self.scopes.pop();
        self.emit(Op::Restore {
            dst: reg,
            src: saved,
        });
    }

    /// The branches of a `par concurrent` as tasks over this frame. A name bound in more than one
    /// branch gets a register per branch, so interleaved branches do not share it. With `rand` in
    /// scope, task `k` runs under the split handler of R685 in a register of its own.
    fn par_tasks(&mut self, blocks: &[Block]) {
        let export = yan_check::par_exports(blocks);
        let rand = self.regs.get("rand").copied();
        let bound: Vec<Vec<Name>> = blocks
            .iter()
            .map(|b| {
                let mut v = Vec::new();
                binds(b, self.g.ctors.variants(), true, &mut v);
                v.sort();
                v.dedup();
                v
            })
            .collect();
        // The split counter is taken once, before any task runs (R685).
        let take = rand.map(|parent| {
            let c = self.temp();
            self.emit(Op::RandTake {
                dst: c,
                src: parent,
            });
            c
        });
        let at = self.code.ops.len();
        self.emit(Op::Par(0));
        let mut entries = Vec::new();
        for (k, b) in blocks.iter().enumerate() {
            entries.push(self.code.ops.len() as u32);
            let mut saved = Vec::new();
            for n in &bound[k] {
                let shared = bound
                    .iter()
                    .enumerate()
                    .any(|(j, o)| j != k && o.contains(n));
                if shared && let Some(old) = self.regs.get(n).copied() {
                    let fresh = self.temp();
                    self.rebind(n, Some(fresh));
                    saved.push((n.clone(), old, Some(fresh)));
                }
            }
            if let (Some(parent), Some(c)) = (rand, take) {
                let branch = self.temp();
                self.emit(Op::RandBranch {
                    dst: branch,
                    src: parent,
                    c,
                    k: k as u32,
                });
                self.regs.insert("rand".into(), branch);
                saved.push(("rand".into(), parent, None));
            }
            let mut own = Vec::new();
            binds(b, self.g.ctors.variants(), false, &mut own);
            self.task_binds.push(own);
            let mark = self.shadows.last().map_or(0, Vec::len);
            self.par_branch(b, export);
            // A rebinding that shadowed the task's own register restores the outer one.
            if let Some(scope) = self.shadows.last_mut() {
                for (n, reg, _) in &mut scope[mark..] {
                    if let Some((_, old, _)) = saved.iter().find(|(m, _, f)| m == n && *f == *reg) {
                        *reg = Some(*old);
                    }
                }
            }
            self.task_binds.pop();
            self.emit(Op::TaskEnd);
            for (n, old, fresh) in saved {
                match fresh {
                    Some(_) => self.rebind(&n, Some(old)),
                    None => self.regs.insert(n, old),
                };
            }
        }
        let join = self.code.ops.len() as u32;
        self.code.pars.push((entries, join));
        self.code.ops[at] = Op::Par(self.code.pars.len() as u32 - 1);
    }

    /// Restore the `with` names between the top scope and scope `to`, exclusive.
    fn unwind(&mut self, to: usize) {
        let restores: Vec<Op> = self.scopes[to + 1..]
            .iter()
            .rev()
            .filter_map(|s| match s {
                Scope::With { reg, saved } => Some(Op::Restore {
                    dst: *reg,
                    src: *saved,
                }),
                Scope::Deadline { saved, floor, .. } => Some(Op::DeadlineEnd {
                    saved: *saved,
                    floor: *floor,
                }),
                Scope::Sup => Some(Op::SupEnd),
                Scope::Hold => Some(Op::HoldEnd),
                _ => None,
            })
            .collect();
        for op in restores {
            self.emit(op);
        }
    }

    /// `if cond { break 'label }` (or `continue`) as one branch, when no `with` is in between.
    fn leave_loop_if(&mut self, cond: Opnd, label: &Name, brk: bool) -> bool {
        let Some(i) = self
            .scopes
            .iter()
            .rposition(|s| matches!(s, Scope::Loop { label: l, .. } if l == label))
        else {
            return false;
        };
        if self.scopes[i + 1..].iter().any(|s| {
            matches!(
                s,
                Scope::With { .. } | Scope::Deadline { .. } | Scope::Sup | Scope::Hold
            )
        }) {
            return false;
        }
        let at = self.branch(cond, true);
        let Scope::Loop {
            start,
            breaks,
            latch,
            ..
        } = &mut self.scopes[i]
        else {
            unreachable!()
        };
        if brk {
            breaks.push(at);
        } else if let Some(conts) = latch {
            conts.push(at);
        } else {
            let s = *start;
            self.patch(at, s);
        }
        true
    }

    fn leave_loop(&mut self, label: &Name, brk: bool) {
        let Some(i) = self
            .scopes
            .iter()
            .rposition(|s| matches!(s, Scope::Loop { label: l, .. } if l == label))
        else {
            return self.unsupported(format!("label `'{label}` outside its loop"));
        };
        self.unwind(i);
        let to_latch = matches!(&self.scopes[i], Scope::Loop { latch: Some(_), .. });
        let at = self.emit(if brk || to_latch {
            Op::Jmp(0)
        } else {
            Op::Loop(0)
        });
        let Scope::Loop {
            start,
            breaks,
            latch,
            ..
        } = &mut self.scopes[i]
        else {
            unreachable!()
        };
        if brk {
            breaks.push(at);
        } else if let Some(conts) = latch {
            conts.push(at);
        } else {
            let s = *start;
            self.patch(at, s);
        }
    }

    fn jump(&mut self, name: &Name, args: &[Atom]) {
        let found = self
            .scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(i, s)| match s {
                Scope::Block { jps, cont, .. } => {
                    jps.iter()
                        .find(|(n, ..)| n == name)
                        .map(|(_, start, ps, ts)| {
                            let cont = cont.expect("block has a join point");
                            (i, *start, ps.clone(), ts.clone(), cont)
                        })
                }
                _ => None,
            });
        let Some((i, start, params, tys, cont)) = found else {
            return self.unsupported(format!("jump to undeclared join point `{name}`"));
        };
        let vals: Result<Vec<_>, String> = (args.iter().enumerate())
            .map(|(k, a)| self.typed_atom(a, tys.get(k).and_then(Option::as_ref)))
            .collect();
        let vals = match vals {
            Ok(v) => v,
            Err(m) => return self.unsupported(m),
        };
        let temps: Vec<Reg> = vals
            .into_iter()
            .map(|src| {
                let t = self.temp();
                self.emit(Op::Move { dst: t, src });
                t
            })
            .collect();
        self.unwind(i);
        let Scope::Block { sets, .. } = &self.scopes[i] else {
            unreachable!()
        };
        if sets.is_some() {
            let at = self.emit(Op::SetCont { reg: cont, to: 0 });
            if let Scope::Block { sets: Some(s), .. } = &mut self.scopes[i] {
                s.push(at);
            }
        }
        for (p, t) in params.into_iter().zip(temps) {
            self.emit(Op::Move {
                dst: p,
                src: Opnd(t),
            });
        }
        self.emit(Op::Jmp(start));
    }

    fn expr(&mut self, e: &Expr, dst: Reg) {
        match e {
            Expr::Atom(a) => self.atom_into(a, dst),
            Expr::Call(c) => self.call(c, Mode::Contract, dst),
        }
    }

    /// `widen` of `place` to `to`, the type its `let` declares (R1266).
    fn widen(&mut self, place: &Place, to: &Type, dst: Reg) {
        let Some(from) = self.tys.get(&place.root).filter(|_| place.projs.is_empty()) else {
            return self.unsupported("`widen` of a field or of a name with no declared type");
        };
        let plan = crate::widen::Decls::of(&self.g.module.items).plan(&from.clone(), to);
        match (plan, self.lookup(&place.root)) {
            (Ok(p), Ok(src)) => {
                self.code.widens.push(p);
                let plan = self.code.widens.len() as u32 - 1;
                self.emit(Op::Widen { dst, src, plan });
            }
            (Err(m), _) | (_, Err(m)) => self.unsupported(m),
        }
    }

    /// A record or variant value, a literal field taking its field's type: at the constructor's
    /// type arguments, or where it writes none, those of `want`, the type declared for the value
    /// ([`crate::literal_at::ctor_targs`]).
    fn named_ctor(
        &mut self,
        path: &Path,
        fields: &[(Name, Atom)],
        targs: &[TArg],
        want: Option<&Type>,
        dst: Reg,
    ) {
        let tys = if fields.iter().any(|(_, a)| matches!(a, Atom::Lit(..))) {
            let decls = self.decls();
            let targs = crate::literal_at::ctor_targs(decls, path, targs, want).to_vec();
            crate::literal_at::fields(self.decls(), path, &targs)
        } else {
            Vec::new()
        };
        let ty = |n: &Name| tys.iter().find(|(f, _)| f == n).map(|(_, t)| t.clone());
        let fs: Result<Vec<_>, String> = fields
            .iter()
            .map(|(n, a)| Ok((Sym::from(n), self.typed_atom(a, ty(n).as_ref())?)))
            .collect();
        match fs {
            Ok(fields) => {
                self.code.ctors.push(CtorC {
                    // A std copy's value carries its full path (#4188).
                    name: yan_core::std_origin::value_name(path).into(),
                    fields,
                });
                let ctor = self.code.ctors.len() as u32 - 1;
                self.emit(Op::Data { dst, ctor });
            }
            Err(m) => self.unsupported(m),
        }
    }

    fn rhs(&mut self, r: &Rhs, dst: Reg) {
        match r {
            Rhs::Atom(a) => self.atom_into(a, dst),
            Rhs::Widen { .. } => self.unsupported("`widen` whose `let` binds no single name"),
            Rhs::Dyn { place, .. } => {
                let Some(t) = self.tys.get(&place.root).filter(|_| place.projs.is_empty()) else {
                    return self.unsupported("`dyn` of a field or of a name with no declared type");
                };
                let ty = self.konst(Value::Str(yan_core::type_text(t).into()));
                match self.lookup(&place.root) {
                    Ok(src) => {
                        self.emit(Op::Dyn { dst, src, ty });
                    }
                    Err(m) => self.unsupported(m),
                }
            }
            Rhs::Copy(p) if self.view_at(p).is_some() => self.copy_view(p, dst),
            Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) => {
                // A projection of a module constant reads through the place code a local's does
                // (`Self::place`); a whole name, or a root that is neither, is its operand.
                if p.projs.is_empty()
                    || !(self.regs.contains_key(&p.root) || self.g.consts.contains_key(&p.root))
                {
                    match self.lookup(&p.root) {
                        Ok(src) => {
                            self.emit(Op::Move { dst, src });
                        }
                        Err(m) => self.unsupported(m),
                    }
                    return;
                }
                match self.place(p) {
                    Ok(place) => {
                        self.emit(Op::Read { dst, place });
                    }
                    Err(m) => self.unsupported(m),
                }
            }
            Rhs::Call(c) => self.call(c, Mode::Plain, dst),
            Rhs::Try(c) => self.call(c, Mode::Try, dst),
            Rhs::Propagate { call, via, .. } => {
                let via = match via {
                    None => Via::None,
                    Some(p) => {
                        let k = p.join(".");
                        match self.g.fns.get(&k) {
                            Some(f) => Via::Item(*f),
                            None => Via::Native(registry::id(&k)),
                        }
                    }
                };
                let own = self.own_fail();
                self.call(call, Mode::Propagate(via, own), dst);
            }
            Rhs::Ctor(Ctor::Tuple(xs)) => self.tuple(xs, &[], dst),
            Rhs::Ctor(Ctor::Named {
                path,
                fields,
                targs,
            }) => self.named_ctor(path, fields, targs, None, dst),
            Rhs::Closure(k) => {
                // A closure's body uses the enclosing function's capabilities without listing
                // them as captures (7.2), so it carries the handles it names.
                let mut names: Vec<Name> = k.captures.iter().map(|(_, n, _)| n.clone()).collect();
                let mut required = yan_core::facts::cap_args(&k.body);
                // A closure calling proc.run also carries the grants that bound its child.
                if !self.fs_caps.is_empty() && yan_core::facts::calls(&k.body, "std.proc.run") {
                    required.extend(self.fs_caps.iter().cloned());
                }
                for n in required {
                    if !names.contains(&n)
                        && !k.params.iter().any(|p| match p {
                            Param::Value { name, .. } | Param::Cap { name, .. } => *name == n,
                        })
                        && self.regs.contains_key(&n)
                    {
                        names.push(n);
                    }
                }
                let caps: Result<Vec<_>, String> = names.iter().map(|n| self.lookup(n)).collect();
                // A capture by reference reaches the place itself, so it names a local's
                // register, never a constant (RFC 0121 D1, D3).
                let by_ref: Result<Vec<u32>, String> = k
                    .captures
                    .iter()
                    .filter(|(conv, ..)| *conv == Conv::Inout)
                    .map(|(_, n, _)| match self.regs.get(n) {
                        Some(r) => Ok(*r),
                        None => Err(format!("an `inout` capture of `{n}`, which is no local")),
                    })
                    .collect();
                match caps.and_then(|c| Ok((c, by_ref?))) {
                    Ok((captures, by_ref)) => {
                        let code = self.closure(k, &names);
                        let values = k.captures.len();
                        self.code.clos.push(CloC {
                            code,
                            captures,
                            values,
                            by_ref,
                        });
                        let clo = self.code.clos.len() as u32 - 1;
                        self.emit(Op::Closure { dst, clo });
                    }
                    Err(m) => self.unsupported(m),
                }
            }
        }
    }

    fn place(&mut self, p: &Place) -> Result<u32, String> {
        // A module constant no local shadows is read from a temporary that holds its value, so
        // its fields and elements are projected as a local's are (#4565).
        let root = match self.regs.get(&p.root) {
            Some(r) => *r,
            None if self.g.consts.contains_key(&p.root) => {
                let src = self.lookup(&p.root)?;
                let t = self.temp();
                self.emit(Op::Move { dst: t, src });
                t
            }
            None => self.reg_of(&p.root),
        };
        let projs = (p.projs.iter())
            .map(|pr| {
                Ok(match pr {
                    Proj::Field(f, _) => Proj_::Field(f.as_str().into()),
                    Proj::Index(a) => Proj_::Index(self.atom(a)?),
                    Proj::Entry(k, t) => Proj_::Entry(self.atom(k)?, yan_core::type_text(t).into()),
                })
            })
            .collect::<Result<_, String>>()?;
        self.code.places.push(PlaceC {
            root,
            projs,
            src: p.projs.clone(),
        });
        Ok(self.code.places.len() as u32 - 1)
    }

    fn pat(&mut self, p: &Pat) -> u32 {
        let c = self.cpat(p);
        self.code.pats.push(c);
        self.code.pats.len() as u32 - 1
    }

    fn cpat(&mut self, p: &Pat) -> CPat {
        match p {
            Pat::Wild => CPat::Wild,
            Pat::Lit(l) => CPat::Lit(PatLit::new(l)),
            // A variant's bare name tests for it, with fields or without (R1558).
            Pat::Bind(n) if self.g.ctors.variants().contains(n) => CPat::Variant(n.clone()),
            Pat::Bind(n) => CPat::Bind(self.reg_of(n)),
            Pat::Ctor { path, fields } => CPat::Ctor {
                name: yan_core::std_origin::value_name(path),
                fields: fields
                    .as_ref()
                    .map(|(fs, _)| fs.iter().map(|(n, p)| (n.clone(), self.cpat(p))).collect()),
            },
            Pat::Tuple(ps) => CPat::Tuple(ps.iter().map(|p| self.cpat(p)).collect()),
            Pat::Or(ps) => CPat::Or(ps.iter().map(|p| self.cpat(p)).collect()),
            Pat::Range(lo, hi) => CPat::Range(Box::new((PatLit::new(lo), PatLit::new(hi)))),
            Pat::Slice { elems, rest } => CPat::Slice {
                elems: elems.iter().map(|p| self.cpat(p)).collect(),
                rest: rest.as_ref().map(|r| r.as_ref().map(|n| self.reg_of(n))),
            },
        }
    }

    /// Add a call site, or emit the op that fails as evaluating its arguments would.
    fn site(&mut self, c: &Call, mode: Mode) -> Option<u32> {
        let mut args = Vec::with_capacity(c.args.len());
        let declared = self.g.fns.contains_key(&instance_key(&c.path, &c.targs))
            || self.g.fns.contains_key(&c.path.join("."));
        let foreign = !self.g.fns.contains_key(&c.path.join("."))
            && self.g.externs.contains_key(&c.path.join("."));
        // A literal argument takes the type its parameter declares (#2894 item 8).
        let want = if c
            .args
            .iter()
            .any(|a| matches!(a, Arg::Value(_, Atom::Lit(..), _)))
        {
            match (c.path.as_slice(), declared) {
                // A call of a local closure: its `Fn` type's parameters, value arguments in order.
                ([n], false) if let Some(Type::Fn(f)) = self.tys.get(n) => {
                    let mut ps = f.params.iter().map(|(_, t)| t);
                    (c.args.iter())
                        .map(|a| match a {
                            Arg::Value(..) => ps.next().cloned(),
                            _ => None,
                        })
                        .collect()
                }
                _ => crate::literal_at::args(self.g.module, c, declared),
            }
        } else {
            Vec::new()
        };
        let views = matches!(&c.path[..], [s, m, _] if s == "std" && (m == "fmt" || m == "cmp"))
            && (c.targs.iter())
                .any(|t| matches!(t, TArg::Type(t) if yan_core::type_text(t).contains("MutView[")));
        for (i, a) in c.args.iter().enumerate() {
            // A library capability only gates the call (12.2); the foreign function never sees it.
            if foreign && matches!(a, Arg::Cap(..)) {
                continue;
            }
            let r = match a {
                Arg::Value(Conv::Inout, Atom::Name(n, _), _) => Ok(ArgC::Inout(self.reg_of(n))),
                Arg::Value(Conv::Let, a @ Atom::Name(..), _) => self.atom(a).map(|o| {
                    if o.konst().is_none() && !views {
                        ArgC::Let(o.idx() as Reg)
                    } else {
                        ArgC::Val(o)
                    }
                }),
                Arg::Value(_, a, _) => {
                    let ty = want.get(i).and_then(Option::as_ref);
                    self.typed_atom(a, ty).map(ArgC::Val)
                }
                Arg::Place(p, _) if yan_core::lent::makes_mut_view(&c.path) => {
                    self.place(p).map(ArgC::Place)
                }
                // A call `yan_core::lent::unlend` leaves keeps its place (E017).
                Arg::Place(..) => Err(yan_diag::message(
                    "E017.unsupported",
                    &[("what", "an `inout` place argument to this call")],
                )),
                Arg::Cap(n, _) => self.lookup(n).map(ArgC::Val),
            };
            match r {
                Ok(a) => args.push(a),
                Err(m) => {
                    self.unsupported(m);
                    return None;
                }
            }
        }
        let name = c.path.join(".");
        // An `Atomic` wraps its read-modify-writes to its integer type, which only the call knows.
        if name == "std.sync.atomic.Atomic"
            && let [TArg::Type(Type::Named(n))] = c.targs.as_slice()
            && let Some(t) = n.path.last()
        {
            let k = self.konst(Value::Str(t.as_str().into()));
            args.push(ArgC::Val(k));
        }
        // A missing key shows as its static type says (R884, R1495), which a value does not
        // carry: the binding takes the key type as Yan Core prints it.
        if matches!(
            name.as_str(),
            "std.dict.index" | "std.collections.sorted_dict.index"
        ) {
            let Some(TArg::Type(t)) = c.targs.first() else {
                self.unsupported(format!("call of `{name}` without its key type"));
                return None;
            };
            let k = self.konst(Value::Str(yan_core::type_text(t).into()));
            args.push(ArgC::Val(k));
        }
        // A float sum takes its zero, `+0.0` (R1406), which an empty input cannot show: an
        // `f32` one (#2918), and an `f64` one in a monomorphized instance (#2925); so does a
        // `bigint` one (#3566).
        if name == "std.iter.ops.sum"
            && let [TArg::Type(Type::Named(n))] = c.targs.as_slice()
            && let Some(zero) = match n.path.last().map(String::as_str) {
                Some("f32") => Some(Value::F32(yan_rt::num::sum_f32(&[]))),
                Some("f64") => Some(Value::Float(yan_rt::num::sum_f64(&[]))),
                Some("u128") => Some(Value::U128(0)),
                Some("bigint") => Some(Value::BigInt(num_bigint::BigInt::ZERO)),
                _ => None,
            }
        {
            let k = self.konst(zero);
            args.push(ArgC::Val(k));
        }
        // An integer `sum` or `accumulate` is checked against its element type's range, which
        // the interpreter's `Int` value does not carry (#2939).
        if matches!(
            name.as_str(),
            "std.iter.ops.sum" | "std.itertools.accumulate"
        ) && let [TArg::Type(Type::Named(n))] = c.targs.as_slice()
            && let Some(t) = n.path.last()
            && int_range(t).is_some()
        {
            let k = self.konst(Value::Str(t.as_str().into()));
            args.push(ArgC::Val(k));
        }
        // `abs` of a fixed-width integer is its magnitude at the type the call names, checked
        // against that type's range, which an `Int` or `U128` value does not carry (#4571). The
        // name may be a type parameter, whose instance this one code does not know.
        if name == "std.prelude.abs"
            && let [TArg::Type(Type::Named(n))] = c.targs.as_slice()
            && let [t] = n.path.as_slice()
        {
            let k = self.konst(Value::Str(t.as_str().into()));
            args.push(ArgC::Val(k));
        }
        // A trait method dispatches on the declared type of its receiver where that names an
        // impl: a value does not carry the arguments of `Pair[i64]`, nor the sum of a variant.
        // A call through a bound names the trait (`Same.same`) and dispatches on `same`.
        let through = self.g.traits.method(&c.path);
        let tr = self.g.traits.qualifier(&c.path);
        let recv = yan_core::trait_call::receiver_at(&c.args);
        let method = match (self.g.traits.dispatched(&c.path), recv.map(|i| &c.args[i])) {
            (Some(m), Some(Arg::Value(_, Atom::Name(n, _), _))) => self
                .tys
                .get(n)
                .and_then(|t| {
                    self.g.methods.get(&format!(
                        "{}{}",
                        yan_core::type_text(t),
                        yan_core::trait_call::method_suffix(tr, m)
                    ))
                })
                .copied(),
            _ => None,
        };
        let callee = if let Some((slot, init)) = self.lazy_callee(c, &name) {
            Callee::Lazy { slot, init }
        } else if let Some(f) = self
            .g
            .fns
            .get(&instance_key(&c.path, &c.targs))
            .or_else(|| self.g.fns.get(&name))
            .or_else(|| self.g.methods.get(&name))
            .or(method.as_ref())
        {
            Callee::Item(*f)
        } else if let Some(e) = self.g.externs.get(&name) {
            match e {
                Ok(e) => Callee::Extern(e.clone()),
                Err(why) => {
                    let why = format!("{why}, in the call of `{name}`");
                    self.unsupported(why);
                    return None;
                }
            }
        } else {
            let suffix = yan_core::trait_call::method_suffix(tr, through.unwrap_or(&name));
            let methods: Vec<(Rc<str>, usize)> = self
                .g
                .methods
                .iter()
                .filter_map(|(k, f)| k.strip_suffix(&suffix).map(|ty| (ty.into(), *f)))
                .collect();
            let local = match c.path.as_slice() {
                [one] => self.regs.get(one).copied(),
                _ => None,
            };
            if let Some(cap) = registry::id(&name).and_then(|id| registry::entry(id).capability)
                && let Some(op) = c.path.last()
                && methods.is_empty()
                && local.is_none()
            {
                // A capability operation on a handler written in Yan runs that handler's method
                // (7.3, R672, #3686); a host handler, or any value without one, takes the std op.
                let suffix = yan_core::trait_call::method_suffix(Some(&[cap.into()]), op);
                let methods: Vec<(Rc<str>, usize)> = self
                    .g
                    .methods
                    .iter()
                    .filter_map(|(k, f)| k.strip_suffix(&suffix).map(|ty| (ty.into(), *f)))
                    .collect();
                if methods.is_empty() {
                    Callee::Native
                } else {
                    Callee::Dyn {
                        methods,
                        local: None,
                        recv: 0,
                    }
                }
            } else if methods.is_empty() && local.is_none() {
                Callee::Native
            } else {
                Callee::Dyn {
                    methods,
                    local,
                    recv: recv.unwrap_or(0),
                }
            }
        };
        if let Callee::Item(f) = callee {
            self.call_measure(f, c);
        }
        // A generic callee that compares failures by its type parameters takes their names
        // after its declared arguments (#2734).
        if let Callee::Item(f) = &callee
            && let Some(g) = self.g.generics.get(f).cloned()
            && args.len() == g.arity
        {
            let hidden = self.fail_args(c, &g);
            args.extend(hidden);
        }
        // A register the call reads twice, or picks its callee by, is copied, never lent; so is
        // an argument past the 64th.
        let local = match &callee {
            Callee::Dyn { local, .. } => *local,
            _ => None,
        };
        let named = |r: Reg| {
            args.iter()
                .filter(|a| match a {
                    ArgC::Inout(q) | ArgC::Let(q) => *q == r,
                    ArgC::Val(o) => o.konst().is_none() && o.idx() == r as usize,
                    ArgC::Place(p) => self.code.places[*p as usize].root == r,
                })
                .count()
        };
        let shared: Vec<bool> = args
            .iter()
            .enumerate()
            // The lent mask has 64 bits (`Vm::push_args`).
            .map(
                |(i, a)| matches!(a, ArgC::Let(r) if i >= 64 || named(*r) > 1 || local == Some(*r)),
            )
            .collect();
        for (a, shared) in args.iter_mut().zip(shared) {
            if let (ArgC::Let(r), true) = (&*a, shared) {
                *a = ArgC::Val(Opnd::reg(*r));
            }
        }
        self.code.sites.push(Site {
            callee,
            args,
            fs_grants: if registry::id(&name) == Some(registry::id::STD_PROC_RUN) {
                self.fs_caps
                    .iter()
                    .filter_map(|n| self.regs.get(n).copied())
                    .collect()
            } else {
                Vec::new()
            },
            id: registry::id(&name),
            name: name.into(),
            mode,
            views,
            shield: self.in_shield(),
        });
        Some(self.code.sites.len() as u32 - 1)
    }

    fn in_shield(&self) -> bool {
        self.scopes
            .iter()
            .any(|s| matches!(s, Scope::Deadline { shield: true, .. }))
    }

    fn call(&mut self, c: &Call, mode: Mode, dst: Reg) {
        if c.path == ["std", "meta", "type_of"]
            && let [TArg::Type(t)] = c.targs.as_slice()
        {
            let src = self.konst(crate::meta::handle(t.clone(), &self.g.types));
            self.emit(Op::Move { dst, src });
            return;
        }
        if c.path == ["std", "meta", "compile_error"]
            && let [Arg::Value(_, Atom::Lit(Literal::Str(msg), _), _)] = c.args.as_slice()
        {
            self.code.msgs.push(msg.clone());
            let i = self.code.msgs.len() as u32 - 1;
            self.emit(Op::CompileError(i));
            return;
        }
        if let Some(v) = crate::site::value(&c.path, c.span) {
            let src = self.konst(v);
            self.emit(Op::Move { dst, src });
            return;
        }
        let typed = matches!(mode, Mode::Plain | Mode::Propagate(..) | Mode::Contract);
        let Some(site) = self.site(c, mode) else {
            return;
        };
        // `const_item[T]` takes `T` as a handle after its written arguments (RFC 0104 D3).
        if c.path == ["std", "meta", "const_item"]
            && let [TArg::Type(t)] = c.targs.as_slice()
        {
            let h = self.konst(crate::meta::handle(t.clone(), &self.g.types));
            self.code.sites[site as usize].args.push(ArgC::Val(h));
        }
        // `group[A]` takes `A`'s identity after its written arguments (RFC 0176 D2).
        if c.path == ["std", "cluster", "group"]
            && let [TArg::Type(t)] = c.targs.as_slice()
        {
            let h = self.konst(Value::Str(yan_core::type_text(t).into()));
            self.code.sites[site as usize].args.push(ArgC::Val(h));
        }
        let s = &self.code.sites[site as usize];
        if typed
            && matches!(s.callee, Callee::Native)
            && let Some(op) = intrinsic_op(&s.name, &s.args, dst, site)
        {
            self.emit(op);
            return;
        }
        self.emit(Op::Call { site, dst });
    }
}

/// The typed op for an `<op>_<scalar>` intrinsic call (assumption Y4), when there is one.
fn intrinsic_op(name: &str, args: &[ArgC], dst: Reg, site: u32) -> Option<Op> {
    let (op, ty) = name.rsplit_once('_')?;
    let vals: Vec<Opnd> = args
        .iter()
        .map(|a| match a {
            ArgC::Val(o) => Some(*o),
            ArgC::Let(r) => Some(Opnd::reg(*r)),
            ArgC::Inout(_) | ArgC::Place(_) => None,
        })
        .collect::<Option<_>>()?;
    let cmp = |op: &str| {
        Some(match op {
            "eq" => Cmp::Eq,
            "ne" => Cmp::Ne,
            "lt" => Cmp::Lt,
            "le" => Cmp::Le,
            "gt" => Cmp::Gt,
            "ge" => Cmp::Ge,
            _ => return None,
        })
    };
    if let [a] = vals[..] {
        return (ty == "bool" && op == "not").then_some(Op::Not { dst, a, site });
    }
    let [a, b] = vals[..] else {
        return None;
    };
    if int_range(ty).is_some() {
        let ty = INT_TYS.iter().position(|t| *t == ty)? as u8;
        let op = match op {
            "add_checked" => IntOp::Add,
            "sub_checked" => IntOp::Sub,
            "mul_checked" => IntOp::Mul,
            "floordiv" => IntOp::FloorDiv,
            "mod" => IntOp::Mod,
            "div" => IntOp::Div,
            "and" => IntOp::And,
            "or" => IntOp::Or,
            "xor" => IntOp::Xor,
            op => IntOp::Cmp(cmp(op)?),
        };
        return Some(Op::Int {
            op,
            ty,
            dst,
            a,
            b,
            site,
        });
    }
    // `f32` ops go through `intrinsic`, which rounds each result to binary32 (#2892 item 2).
    if ty == "f64" {
        let op = match op {
            "add" => FloatOp::Add,
            "sub" => FloatOp::Sub,
            "mul" => FloatOp::Mul,
            "div" => FloatOp::Div,
            op => FloatOp::Cmp(cmp(op)?),
        };
        return Some(Op::Float {
            op,
            dst,
            a,
            b,
            site,
        });
    }
    if ty == "bool" {
        let op = match op {
            "and" => BoolOp::And,
            "or" => BoolOp::Or,
            "eq" => BoolOp::Eq,
            "ne" => BoolOp::Ne,
            _ => return None,
        };
        return Some(Op::Bool {
            op,
            dst,
            a,
            b,
            site,
        });
    }
    None
}

/// Whether `stmts` opens with a lent element (yan-elab's `copyback`): `var w = p` of an element
/// or field `p`, a call that takes `w` `inout` and cannot leave the function, and `p = w`. The
/// call names nothing `p` is made of, so `p` stays put while `w` holds its value.
fn lends_element(stmts: &[Stmt]) -> bool {
    let [lend, call, back, ..] = stmts else {
        return false;
    };
    let StmtKind::Let {
        mutable: true,
        pat: Pat::Bind(w),
        rhs: Rhs::Proj(p),
        ..
    } = &lend.kind
    else {
        return false;
    };
    let (into, c) = match &call.kind {
        StmtKind::Let {
            pat: Pat::Bind(n),
            rhs,
            ..
        } => (Some(n), rhs),
        StmtKind::Let {
            pat: Pat::Wild,
            rhs,
            ..
        }
        | StmtKind::Rhs(rhs) => (None, rhs),
        StmtKind::Assign { place, rhs, .. } => (Some(&place.root), rhs),
        _ => return false,
    };
    let (Rhs::Call(c) | Rhs::Try(c)) = c else {
        return false;
    };
    let StmtKind::Assign { place, rhs, .. } = &back.kind else {
        return false;
    };
    if stored(rhs) != Some(w) {
        return false;
    }
    let parts: Vec<&Name> = std::iter::once(&p.root)
        .chain(p.projs.iter().filter_map(|j| match j.operand() {
            Some(Atom::Name(n, _)) => Some(n),
            _ => None,
        }))
        .collect();
    let lent = c
        .args
        .iter()
        .filter(|a| matches!(a, Arg::Value(Conv::Inout, Atom::Name(n, _), _) if n == w))
        .count();
    let others = c.args.iter().all(|a| match a {
        Arg::Value(_, Atom::Name(n, _), _) => n == w || !parts.contains(&n),
        _ => true,
    });
    !p.projs.is_empty()
        && lent == 1
        && others
        && !into.is_some_and(|n| parts.contains(&n) || n == w)
        && same_place(place, p)
}

/// Whether two places name the same projections of the same local, wherever they are written.
fn same_place(a: &Place, b: &Place) -> bool {
    a.root == b.root
        && a.projs.len() == b.projs.len()
        && a.projs.iter().zip(&b.projs).all(|pair| match pair {
            (Proj::Field(f, _), Proj::Field(g, _)) => f == g,
            (Proj::Index(Atom::Name(m, _)), Proj::Index(Atom::Name(n, _)))
            | (Proj::Entry(Atom::Name(m, _), _), Proj::Entry(Atom::Name(n, _), _)) => m == n,
            (Proj::Index(Atom::Lit(k, _)), Proj::Index(Atom::Lit(l, _)))
            | (Proj::Entry(Atom::Lit(k, _), _), Proj::Entry(Atom::Lit(l, _), _)) => k == l,
            _ => false,
        })
}

/// The local a statement stores whole: `p = w`, which Yan Core writes as an atom or a place.
fn stored(rhs: &Rhs) -> Option<&Name> {
    match rhs {
        Rhs::Atom(Atom::Name(n, _)) => Some(n),
        Rhs::Proj(q) if q.projs.is_empty() => Some(&q.root),
        _ => None,
    }
}

/// A literal bound or assigned at a type whose values the literal's text alone does not give:
/// its value at that type, [`crate::literal_at::value`]. Elaboration binds every such literal
/// so, a temporary where it is an argument.
fn typed_literal(rhs: &Rhs, ty: &Type) -> Option<Value> {
    match rhs {
        Rhs::Atom(Atom::Lit(l, _)) => crate::literal_at::value(l, ty),
        _ => None,
    }
}

/// The two sides of `rhs` when it is a comparison call on atoms.
/// The sides of a comparison call, and the type it names (`std.cmp.ne[T]`), if one.
fn comparison(rhs: &Rhs) -> Option<([Atom; 2], Option<Type>)> {
    let Rhs::Call(c) = rhs else { return None };
    let f = c.path.last()?;
    let cmp = ["eq", "ne", "lt", "le", "gt", "ge"]
        .iter()
        .any(|p| f == p || f.strip_prefix(p).is_some_and(|r| r.starts_with('_')));
    let want = match c.targs.as_slice() {
        [TArg::Type(t)] => Some(t.clone()),
        _ => None,
    };
    match c.args.as_slice() {
        [Arg::Value(_, a, _), Arg::Value(_, b, _)] if cmp => Some(([a.clone(), b.clone()], want)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn int_ranges_follow_int_range() {
        for (ty, r) in INT_TYS.iter().zip(INT_RANGES) {
            assert_eq!(int_range(ty), Some(r), "{ty}");
        }
    }

    fn run_t(body: &str) -> (Program, Result<String, String>) {
        let (m, d) = yan_core::parse("t.yir", &format!("module t\n{body}"));
        assert!(d.is_empty(), "{d:?}");
        let m = m.unwrap();
        let mut out = Vec::new();
        let r = match crate::run(&m, &mut out) {
            Ok(0) => Ok(String::from_utf8(out).unwrap()),
            Err(crate::Stop::Panic(p)) => Err(p.message),
            Ok(s) => panic!("exit {s}"),
            Err(_) => panic!("stopped"),
        };
        (compile(&m).unwrap(), r)
    }

    fn takes(p: &Program) -> usize {
        let ops = p.codes.iter().flat_map(|c| &c.ops);
        ops.filter(|o| matches!(o, Op::Take { .. })).count()
    }

    /// `xs[i]` of a list of lists, lent to `append` with `v` and stored back.
    fn lend(i: &str, v: &str) -> String {
        format!(
            "fn main(cap io: Io) -> Unit {{\n\
             var a: List[i64] = std.list.new[i64]()\n\
             var xs: List[List[i64]] = std.list.new[List[i64]]()\n\
             std.list.append[List[i64]](inout xs, sink a)\n let i: i64 = {i}\n\
             var w: List[i64] = xs[i]\n std.list.append[i64](inout w, sink {v})\n xs[i] = w\n\
             var u: List[i64] = xs[0]\n std.list.append[i64](inout u, sink 6)\n xs[0] = u\n\
             let s: Str = std.fmt.show[List[List[i64]]](let xs)\n\
             std.io.print(cap io, let s)\n ret ()\n}}\n"
        )
    }

    /// `xs[i].append(v)` moves the element out and back rather than copying it twice: the list
    /// ends right, and an index out of range stops with a plain read's message (#2449).
    #[test]
    fn a_lent_element_moves_out_and_back() {
        let (p, r) = run_t(&lend("0", "5"));
        assert_eq!(r.unwrap().trim(), "[[5, 6]]");
        assert_eq!(takes(&p), 2);
        let read = "fn main(cap io: Io) -> Unit {\n\
             var a: List[i64] = std.list.new[i64]()\n\
             var xs: List[List[i64]] = std.list.new[List[i64]]()\n\
             std.list.append[List[i64]](inout xs, sink a)\n let i: i64 = 1\n\
             let w: List[i64] = xs[i]\n ret ()\n}\n";
        assert_eq!(run_t(&lend("1", "5")).1, run_t(read).1);
    }

    /// A call that names a part of the place keeps the copy: the place stays whole (#2449).
    #[test]
    fn a_call_that_names_the_index_keeps_the_copy() {
        let (p, r) = run_t(&lend("0", "i"));
        assert_eq!(r.unwrap().trim(), "[[0, 6]]");
        assert_eq!(takes(&p), 1);
    }

    /// `abs[T]` is the magnitude at `T` (#4571): every signed width panics `overflow` at its
    /// minimum, as native code does, and an unsigned value is itself, `u64` and `u128` included.
    #[test]
    fn abs_is_checked_at_the_type_the_call_names() {
        let abs = |t: &str, v: &str| {
            let body = format!(
                "fn main(cap io: Io) -> Unit {{\n    let a: {t} = std.prelude.abs[{t}](let {v})\n    \
                 let s: Str = std.fmt.show[{t}](let a)\n    std.io.print(cap io, let s)\n    ret ()\n}}\n"
            );
            run_t(&body).1.map(|o| o.trim().to_owned())
        };
        let over = Err("integer overflow".to_owned());
        assert_eq!(abs("i8", "-128"), over);
        assert_eq!(abs("i8", "-127").as_deref(), Ok("127"));
        assert_eq!(abs("i16", "-32768"), over);
        assert_eq!(abs("i32", "-2147483648"), over);
        assert_eq!(abs("i64", "-9223372036854775808"), over);
        assert_eq!(abs("i128", &i128::MIN.to_string()), over);
        let big = (-(1i128 << 100)).to_string();
        assert_eq!(abs("i128", &big), Ok((1i128 << 100).to_string()));
        assert_eq!(abs("u64", &u64::MAX.to_string()), Ok(u64::MAX.to_string()));
        assert_eq!(
            abs("u128", &u128::MAX.to_string()),
            Ok(u128::MAX.to_string())
        );
        assert_eq!(abs("i64", "-5").as_deref(), Ok("5"));
    }

    /// At a type parameter one code runs every instance, so an integer's width is unknown: the
    /// call is refused rather than taken at `int` (practice 13, #4571).
    #[test]
    fn abs_at_a_type_parameter_refuses_an_integer() {
        let src = "module t\nfn mag[T: Type](let x: T) -> T {\n    let m: T = std.prelude.abs[T](let x)\n    \
                   ret m\n}\nfn main(cap io: Io) -> Unit {\n    let x: i8 = -128\n    \
                   let a: i8 = mag[i8](let x)\n    ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let r = crate::run(&m.unwrap(), &mut Vec::new());
        assert!(
            matches!(&r, Err(crate::Stop::Unsupported(w)) if w.contains("abs[T]")),
            "{r:?}"
        );
    }
}
