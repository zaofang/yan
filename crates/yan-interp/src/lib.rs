//! Interpreter over Yan IR text: `compile` lowers each function to register bytecode, `vm` runs it.
//!
//! `par` runs its branches in order, which M0 allows. Contracts run at the `check` level for
//! `requires` and, at every `ret`, `ensures` with `out`; `decreases` and `example` are not evaluated yet.

use std::cell::Cell;
use std::collections::{HashMap, VecDeque};
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::io::Write;
use std::rc::Rc;
use yan_rt::panic_text::Arith;

use indexmap::{IndexMap, IndexSet};
use num_bigint::BigInt;
use yan_core::ast::*;
use yan_core::build_mode::BuildMode;
use yan_diag::Span;

/// The value of an outcome `R<Result<T, Value>>`, or return the failure `Err(e)` from the
/// enclosing std function, which then fails as the closure it called did (4.6, R1173).
macro_rules! passed {
    ($e:expr) => {
        match $e? {
            Ok(v) => v,
            Err(e) => return Ok(Err(e)),
        }
    };
}

mod abort;
mod bench;
pub use bench::{Bench, bench};
mod bind;
mod bits;
mod civil;
mod cli;
mod cluster;
mod collections;
mod compile;
pub mod cov;
mod crypto_rand;
mod csvwire;
mod ct;
pub mod debug;
mod encoding;
mod env;
pub mod explore;
mod fails;
mod fault;
mod ffi_views;
mod foreign;
mod fuzz;
pub use fuzz::{Fuzz, fuzz_on, fuzz_prop};
mod hold;
mod iter;
mod json;
mod jsonwire;
mod keyed;
mod lend;
mod literal_at;
mod log;
mod math;
mod meta;
pub use compile::instance_key;
pub use meta::{
    Access, FIELD_NAME as REIFY_FIELD_NAME, LAYOUT_DEFAULT, NO_FIELD, NO_LAYOUT,
    PARAMS as REIFY_PARAMS, TYPE_NAME as REIFY_TYPE_NAME,
};
mod metrics;
mod mutview;
mod native;
mod net;
mod once;
mod opcov;
mod order;
mod pat_lit;
mod path;
mod prelude;
mod proc;
pub mod prof;
mod prop;
mod ptr;
mod rand;
mod record;
mod regex;
mod replay;
pub use replay::roots as trace_roots;
mod scope;
mod simcheck;
mod simfault;
mod site;
mod snap;
mod uint128;
pub use snap::Snap;
mod std_origin;
#[cfg(test)]
mod std_parity;
#[cfg(test)]
mod std_selftest;
mod stdin;
mod strview;
mod sym;
pub(crate) use sym::Sym;
mod supervise;
mod sync;
mod time;
mod toolchain;
mod tracewire;
mod value_storage;
mod vm;
mod waits;
mod widen;

pub const EXIT_FAILURE: i32 = 1;
pub const EXIT_PANIC: i32 = 101;

/// The elements a `View[T]` borrows (4.5): `len` of `items` from `start`. Slicing and passing a
/// view share `items`; making one of a list takes that list's elements once, as lists are not
/// shared. Two runs are equal when their elements are, wherever they start.
#[derive(Clone, Debug)]
pub(crate) struct Run {
    pub(crate) items: Rc<Vec<Value>>,
    pub(crate) start: usize,
    pub(crate) len: usize,
}

impl Run {
    /// The borrowed elements.
    pub(crate) fn elems(&self) -> &[Value] {
        &self.items[self.start..self.start + self.len]
    }
}

impl PartialEq for Run {
    fn eq(&self, o: &Self) -> bool {
        self.elems() == o.elems()
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) enum Value {
    #[default]
    Unit,
    Bool(bool),
    Int(i128),
    Float(f64),
    /// An `f32`, IEEE 754 binary32 (3.2): every operation rounds to it, and it prints the
    /// shortest digits that read back as it (#2892 item 2).
    F32(f32),
    /// A `uint128`, `0` to `2**128 - 1`; every `uint128` value is this, small ones too (#2923).
    U128(u128),
    Char(char),
    Str(Rc<str>),
    Tuple(Vec<Value>),
    List(Vec<Value>),
    /// A `View[T]` (4.5): the run of elements it borrows.
    View(Run),
    /// A `MutView[T]` (4.5): the place it borrows, which outlives the view and keeps its list
    /// where it is while the view lives (4.3, E402), so the view reads and writes the elements
    /// there, copying none.
    MutView(Rc<mutview::Lent>),
    /// A `StrView` (4.5): the bytes of a `str` it borrows.
    StrView(strview::Text),
    /// Insertion-ordered; removal keeps the order of the rest (std.dict).
    Dict(IndexMap<Key, Value, BuildHasherDefault<Fnv>>),
    Set(IndexSet<Key, BuildHasherDefault<Fnv>>),
    /// A deque and its `maxlen`.
    Deque(VecDeque<Value>, Option<usize>),
    /// A 4-ary min-heap in array order.
    Heap(Vec<Value>),
    /// Sorted by key.
    SortedMap(Vec<(Value, Value)>),
    SortedSet(Vec<Value>),
    BigInt(BigInt),
    /// A record or a sum variant.
    Data {
        name: Sym,
        fields: Vec<(Sym, Value)>,
    },
    Net(net::HandleKind, usize),
    Seeded {
        stream: usize,
        seed: u64,
    },
    Cap(Name),
    Bytes(Rc<[u8]>),
    ByteArray(Vec<u8>),
    Path(Rc<str>),
    /// A `Secret[T]` (RFC 0019 D7); it shows as `Secret(***)`.
    Secret(Rc<Value>),
    WindowsPath(Rc<path::WinPath>),
    Duration(i128),
    Instant(i128),
    Mono(i128),
    PlainDate(jiff::civil::Date),
    PlainTime(jiff::civil::Time),
    PlainDateTime(jiff::civil::DateTime),
    /// Years, months, weeks and days, with one sign.
    Period([i64; 4]),
    Zone(Rc<civil::Zone>),
    Closure(Rc<vm::Clo>),
    Iter(iter::It),
    /// A stage-0 type handle (RFC 0051 D1).
    Type(Rc<meta::Handle>),
    /// A `Ptr[T]` (6.6); equality compares addresses.
    Ptr(ptr::PtrVal),
    /// An `Arena` (4.7); the last drop of the value ends the arena's slots.
    Arena(Rc<ArenaToken>),
    /// A `dyn Trait` value (R1004): the datum and the type whose impl its calls dispatch to.
    Dyn(Rc<str>, Box<Value>),
}

/// Held by the arena value alone: dropping it marks the arena dead for every `Ref` into it.
pub(crate) struct ArenaToken {
    id: usize,
    dead: Rc<Cell<bool>>,
    reclaim: Rc<std::cell::RefCell<Vec<usize>>>,
}

impl std::fmt::Debug for ArenaToken {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ArenaToken")
            .field("id", &self.id)
            .field("dead", &self.dead)
            .finish()
    }
}

impl PartialEq for ArenaToken {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id && self.dead == other.dead
    }
}

impl Drop for ArenaToken {
    fn drop(&mut self) {
        self.dead.set(true);
        self.reclaim.borrow_mut().push(self.id);
    }
}

/// The slots of one arena and whether its value has been dropped.
pub(crate) struct ArenaSlots {
    slots: Vec<Value>,
    dead: Rc<Cell<bool>>,
}

/// FNV-1a: frames hash short names on every access, where SipHash dominated the profile.
#[derive(Default)]
pub(crate) struct Fnv(u64);

impl Hasher for Fnv {
    fn write(&mut self, bytes: &[u8]) {
        let mut h = if self.0 == 0 {
            0xcbf2_9ce4_8422_2325
        } else {
            self.0
        };
        for b in bytes {
            h = (h ^ u64::from(*b)).wrapping_mul(0x100_0000_01b3);
        }
        self.0 = h;
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

pub(crate) type Map<K, V> = HashMap<K, V, BuildHasherDefault<Fnv>>;

/// A dict key or set element. Only hashable values reach here; the checker rejects the rest.
#[derive(Clone, Debug, PartialEq)]
struct Key(Value);

impl Eq for Key {}

impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        fn go<H: Hasher>(v: &Value, h: &mut H) {
            std::mem::discriminant(v).hash(h);
            match v {
                Value::Bool(b) => b.hash(h),
                Value::Int(i) => i.hash(h),
                Value::U128(u) => u.hash(h),
                Value::Float(f) => (if *f == 0.0 { 0.0f64 } else { *f }).to_bits().hash(h),
                Value::Char(c) => c.hash(h),
                Value::Str(s) => s.hash(h),
                Value::Bytes(b) => b.hash(h),
                Value::Path(s) => s.hash(h),
                Value::Duration(n) | Value::Instant(n) | Value::Mono(n) => n.hash(h),
                Value::WindowsPath(w) => w.folded().hash(h),
                Value::PlainDate(d) => d.hash(h),
                Value::PlainTime(t) => t.hash(h),
                Value::PlainDateTime(dt) => dt.hash(h),
                Value::Period(p) => p.hash(h),
                Value::Zone(z) => z.id().hash(h),
                Value::BigInt(b) => b.hash(h),
                Value::Tuple(xs) | Value::List(xs) => xs.iter().for_each(|x| go(x, h)),
                Value::Data { name, fields } => {
                    name.hash(h);
                    fields.iter().for_each(|(_, x)| go(x, h));
                }
                Value::Type(t) => format!("{:?}", t.ty).hash(h),
                Value::Ptr(p) => p.addr.hash(h),
                _ => {}
            }
        }
        go(&self.0, h)
    }
}
/// Why a run stopped early.
#[derive(Debug)]
pub enum Stop {
    /// A panic (8.3).
    Panic(Box<Panic>),
    /// A construct this interpreter does not run yet: a tool failure, not a program result.
    Unsupported(String),
    /// A budget ran out (10.4, R676): `depth`, `steps`, `heap` or `time`.
    Limit(&'static str),
}

/// The panic kind the elaborator reports as E268 for a stage-0 foreign call.
pub const STAGE0_EXTERN: &str = "stage0_extern";

/// Count the live bytes from here on, for a host that runs evaluations under a heap budget.
pub use yan_rt::heap::count as meter_heap;

/// Budgets (10.4, R487, R676), shared with the checked machine.
pub use yan_rt::limits::Limits;

/// A run past its deadline stops with `Limit("time")`.
pub(crate) trait CheckTime {
    fn check_time(self) -> R<()>;
}

impl CheckTime for Limits {
    fn check_time(self) -> R<()> {
        if self.out_of_time() {
            return Err(Stop::Limit("time"));
        }
        Ok(())
    }
}

fn allocation(count: usize, width: usize, remaining: usize) -> R<usize> {
    yan_rt::heap::checked_size(count, width, remaining).ok_or(Stop::Limit("heap"))
}

/// What a stage-0 evaluation gives: a value that can cross into run time, or the kind of
/// value that cannot (E262).
pub enum Stage0 {
    Value(yan_core::ast::ConstVal),
    NotMaterializable(&'static str),
    /// A `Type` made by `record_type`, `sum_type` or `newtype` (RFC 0051 D3).
    Type(Reified),
    /// The `list[Decl]` of an attribute function (RFC 0104 D3).
    Decls(Vec<DeclOut>),
}

/// One item an attribute function returned.
#[derive(Debug)]
pub enum DeclOut {
    /// `type_item`: the reified type and what reification declared.
    Type(Reified),
    /// `const_item`: the value, or why it cannot cross into run time.
    Const {
        name: String,
        ty: yan_core::ast::Type,
        value: Result<yan_core::ast::ConstVal, &'static str>,
    },
    /// `derived_impl`.
    Impl {
        tr: yan_core::ast::Type,
        ty: yan_core::ast::Type,
    },
    /// A `Decl` value no constructor built.
    Forged,
}

/// A stage-0 `Type` result: the resolved type, and the declarations that reification made, each
/// before any that mention it.
#[derive(Debug)]
pub struct Reified {
    pub ty: yan_core::ast::Type,
    pub decls: Vec<yan_core::ast::Item>,
    /// For each of `decls`, the item its reifier call is written in (RFC 0103 D3.4).
    pub written_in: Vec<String>,
}

/// Evaluate nullary `fn f` of `m` at stage 0, on a thread with room for deep recursion, and count
/// the steps it took (R487), also where it has no result.
#[cfg(not(target_family = "wasm"))]
pub fn stage0(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    access: &Access,
) -> (R<Stage0>, u64) {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                // Stage 0 runs at compile time: its panics are diagnostics, the same in every
                // command, so they never show a text excerpt (8.3).
                yan_rt::panic_text::outside_local_debug(|| {
                    stage0_here(m, written, f, limits, access)
                })
            })
            .expect("spawn the stage-0 thread")
            .join()
            .unwrap_or_else(|_| (unsupported("the stage-0 evaluator crashed"), 0))
    })
}

/// WebAssembly in the browser has no threads; the playground links a large stack instead.
#[cfg(target_family = "wasm")]
pub fn stage0(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    access: &Access,
) -> (R<Stage0>, u64) {
    yan_rt::panic_text::outside_local_debug(|| stage0_here(m, written, f, limits, access))
}

/// Runs `f` of `m`. Reflection reads `written`, the module before monomorphization: an impl
/// with parameters and a generic declaration are in it as written.
fn stage0_here(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    access: &Access,
) -> (R<Stage0>, u64) {
    let mut steps = 0;
    let r = stage0_steps(m, written, f, limits, access, &mut steps);
    (r, steps)
}

fn stage0_steps(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    access: &Access,
    steps: &mut u64,
) -> R<Stage0> {
    limits.check_time()?;
    // The host ceiling is applied by the caller (`yan_elab::stage0::host_limits`); an
    // unbounded heap here still gets the finite stage-zero default.
    let mut limits = limits;
    if limits.heap == usize::MAX {
        limits.heap = Limits::stage0().heap;
    }
    let program = compile::compile_for(
        m,
        written,
        Some(f),
        yan_core::build_mode::BuildMode::CheckedAll,
    )
    .map_err(|e| Stop::Unsupported(e.to_string()))?;
    let Some(code) = program.fns.get(f).copied() else {
        return unsupported(format!("no `fn {f}` to evaluate"));
    };
    let mut sink = std::io::sink();
    let mut vm = vm::Vm::new(program, Interp::new(&mut sink));
    vm.limit(limits);
    vm.stage0_access = Some(access);
    let ran = vm.call(code, Vec::new());
    *steps = vm.steps();
    match ran?.0 {
        Ok(v) => Ok(match (meta::reified(&v), meta::decls(&v)) {
            (Some(r), _) => Stage0::Type(r),
            (None, Some(ds)) => Stage0::Decls(ds),
            (None, None) => materialize(&v),
        }),
        Err(_) => unsupported("a failing stage-0 call"),
    }
}

/// 10.4: scalars, strings, lists, tuples and data of them cross into run time, as the literal
/// a snapshot stores (R302).
fn materialize(v: &Value) -> Stage0 {
    fn crosses(v: &Value) -> Result<(), &'static str> {
        match v {
            Value::Unit
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Float(_)
            | Value::F32(_)
            | Value::U128(_)
            | Value::Char(_)
            | Value::Str(_) => Ok(()),
            Value::List(xs) | Value::Tuple(xs) => xs.iter().try_for_each(crosses),
            Value::Data { fields, .. } => fields.iter().try_for_each(|(_, x)| crosses(x)),
            Value::Closure(_) => Err("a function value"),
            Value::Type(_) => Err("a `Type`"),
            Value::Ptr(_) => Err("a `Ptr`"),
            _ => Err("this value"),
        }
    }
    match crosses(v).and_then(|()| snap::literal(v)) {
        Ok(c) => Stage0::Value(c),
        Err(k) => Stage0::NotMaterializable(k),
    }
}

/// A panic's kind, message and the frames it unwound through, innermost first.
#[derive(Debug)]
pub struct Panic {
    pub kind: String,
    pub message: String,
    pub trace: Vec<Frame>,
    /// Named operands (R796); never text, collections, `Secret` or `Untrusted`.
    pub fields: Vec<(String, Operand)>,
}

/// A panic operand: a number, bool or unit-carrying value, else only its type name (R796).
#[derive(Debug, Clone, PartialEq)]
pub enum Operand {
    Int(i128),
    /// A `uint128` operand.
    Uint(u128),
    Float(f64),
    Bool(bool),
    /// Nanoseconds of a duration, instant or monotonic reading.
    Nanos(i128),
    Type(String),
    /// An item identity hash (R874).
    Hash([u8; 32]),
}

impl From<yan_rt::abi::PanicOperand> for Operand {
    /// A field native code and the checked machine build, as the interpreter carries it.
    fn from(v: yan_rt::abi::PanicOperand) -> Operand {
        use yan_rt::abi::PanicOperand as P;
        match v {
            P::Int(n) => Operand::Int(n),
            P::Uint(n) => Operand::Uint(n),
            P::Float(x) => Operand::Float(x),
            P::Bool(b) => Operand::Bool(b),
            P::Hash(h) => Operand::Hash(h),
            P::Type(t) => Operand::Type(t),
        }
    }
}

impl Operand {
    /// The operand field of `v` (R796): a number, a bool or a unit-carrying value; any other
    /// value (text, a collection, a record, `Secret`) is left out of the payload, as native code
    /// leaves it out, and shown only in the message.
    pub(crate) fn of(v: &Value) -> Option<Operand> {
        Some(match v {
            Value::Int(n) => Operand::Int(*n),
            Value::U128(n) => Operand::Uint(*n),
            Value::Float(x) => Operand::Float(*x),
            Value::F32(x) => Operand::Float(f64::from(*x)),
            Value::Bool(b) => Operand::Bool(*b),
            Value::Duration(n) | Value::Instant(n) | Value::Mono(n) => Operand::Nanos(*n),
            _ => return None,
        })
    }
}

#[derive(Debug)]
pub struct Frame {
    pub item: String,
    pub at: Span,
}

impl Panic {
    /// `panic(kind): message` and one `  at item line:col` line per frame (8.3); past 100
    /// frames, the first 50 and the last 50 with `  ... N more frames` between them (R1312).
    pub fn render(&self, path: &str) -> String {
        self.render_in(path, &|_| None)
    }

    /// As `render`, with the file of a frame in an item copied from another module taken from
    /// `file_of(item)`, falling back to `path`.
    pub fn render_in(&self, path: &str, file_of: &dyn Fn(&str) -> Option<String>) -> String {
        let mut s = format!("panic({}): {}", self.kind, self.message);
        let n = self.trace.len();
        for (i, f) in self.trace.iter().enumerate() {
            if n > ELIDE_PAST && (ELIDE_KEEP..n - ELIDE_KEEP).contains(&i) {
                if i == ELIDE_KEEP {
                    s += &format!("\n  ... {} more frames", n - 2 * ELIDE_KEEP);
                }
                continue;
            }
            s += &format!("\n  at {} {}", f.item, site(f.at, &f.item, path, file_of));
        }
        s
    }
}

/// A trace longer than this prints its first and last [`ELIDE_KEEP`] frames only (R1312).
const ELIDE_PAST: usize = 100;
const ELIDE_KEEP: usize = 50;

/// `file:line:col` of `at` in `item` of the program at `path`: a span pulled from another module
/// names that module's file, as `file_of` gives it for the item (R1312).
pub fn site(at: Span, item: &str, path: &str, file_of: &dyn Fn(&str) -> Option<String>) -> String {
    let file = at
        .is_pulled()
        .then(|| file_of(item))
        .flatten()
        .unwrap_or_else(|| path.to_owned());
    format!("{file}:{}:{}", at.unlinked().line, at.col)
}

pub(crate) type R<T> = Result<T, Stop>;

impl<'o> Interp<'o> {
    fn new(out: &'o mut dyn Write) -> Self {
        Self {
            out,
            clocks: Vec::new(),
            rngs: Vec::new(),
            rng_parents: Vec::new(),
            args: Vec::new(),
            ceiling: Default::default(),
            deadline: None,
            abort: None,
            chans: Vec::new(),
            arenas: Vec::new(),
            reclaim_arenas: Default::default(),
            limits: None,
            atoms: Vec::new(),
            futex: Vec::new(),
            woken: Vec::new(),
            atom_tys: Vec::new(),
            mutexes: Vec::new(),
            onces: Vec::new(),
            lazy_items: Vec::new(),
            actors: Vec::new(),
            sups: Default::default(),
            actor_waits: Vec::new(),
            nodes: Vec::new(),
            placed: None,
            sim: None,
            recs: record::Recs::default(),
            replays: Vec::new(),
            waits: waits::Waits::default(),
            pct: None,
            monitors: Vec::new(),
            groups: Vec::new(),
            seq: Default::default(),
            remote: Vec::new(),
            replied: true,
            sending: None,
            wait_since: Vec::new(),
            doomed: Vec::new(),
            net: Default::default(),
            test: false,
            progress: 0,
            waiting_recv: Vec::new(),
            park_ok: false,
            park: None,
            park_timer: None,
            force: false,
            in_par: 0,
            holds: yan_rt::held::Chain::new(),
            cancel: Vec::new(),
            scopes: yan_rt::scope::Scopes::default(),
            scope: yan_rt::scope::ROOT,
            shield_floor: 0,
            shielded: false,
            shield_hit: std::cell::Cell::new(false),
            task_done: false,
            host: None,
        }
    }

    fn check_heap(&self) -> R<()> {
        if let Some((l, _, _, base)) = self.limits
            && yan_rt::heap::live().saturating_sub(base) > l.heap
        {
            return Err(Stop::Limit("heap"));
        }
        Ok(())
    }

    fn heap_limit(&self) -> usize {
        self.limits.map_or(usize::MAX, |(l, ..)| l.heap)
    }

    fn remaining_heap(&self) -> usize {
        self.limits
            .map_or(usize::MAX, |(l, _, _, base)| l.remaining_heap(base))
    }

    fn host_deadline(&self) -> Option<std::time::Instant> {
        self.limits.and_then(|(l, ..)| l.deadline)
    }

    fn check_host_time(&self) -> R<()> {
        self.limits.map_or(Ok(()), |(l, ..)| l.check_time())
    }

    fn budget_step(&mut self) -> R<()> {
        let Some((l, _, steps, base)) = &mut self.limits else {
            return Ok(());
        };
        if *steps >= l.steps {
            return Err(Stop::Limit("steps"));
        }
        *steps += 1;
        if yan_rt::heap::live().saturating_sub(*base) > l.heap {
            return Err(Stop::Limit("heap"));
        }
        if *steps == 1 || *steps % 4096 == 0 {
            l.check_time()?;
        }
        Ok(())
    }
}

pub(crate) struct Interp<'o> {
    out: &'o mut dyn Write,
    limits: Option<(Limits, usize, u64, usize)>,
    /// Nanoseconds slept under each `fixed_time` or `virtual` handler, by handler.
    clocks: Vec<i128>,
    /// The generator of each `seeded` handler, by handler.
    rngs: Vec<yan_rt::rand::Stream>,
    /// The stream each `seeded` handler was split from, by handler (RFC 0176 D3, #3678).
    rng_parents: Vec<Option<usize>>,
    /// The program's arguments under the host `env` handler.
    args: Vec<String>,
    /// What a child process may touch, computed once from the entry handlers (RFC 0065 D5).
    ceiling: proc::Ceiling,
    /// The earliest enclosing `deadline` scope, as monotonic nanoseconds (9.4).
    deadline: Option<i128>,
    /// Whether `deadline` is the instant of a `shield`, whose expiry is `ShieldTimeout` (R812).
    shielded: bool,
    /// Whether the last `Timeout` raised was a shield's own expiry.
    shield_hit: std::cell::Cell<bool>,
    /// The `abort` handler of a program for platform `freestanding` (17.1).
    abort: Option<Value>,
    /// Each channel, by channel.
    chans: Vec<sync::Chan>,
    /// The slots of each arena, by arena; a `Ref` is (arena, slot).
    arenas: Vec<ArenaSlots>,
    reclaim_arenas: Rc<std::cell::RefCell<Vec<usize>>>,
    /// The value of each `Atomic`, by atomic; every interleaving the interpreter runs is
    /// sequentially consistent, so an ordering has no effect here.
    atoms: Vec<Value>,
    /// Tasks parked in `Atomic.wait`, oldest first: (task path, atom).
    futex: Vec<(Vec<usize>, usize)>,
    /// Tasks `notify` released that have not yet resumed.
    woken: Vec<Vec<usize>>,
    /// The integer type of each `Atomic`, by atomic, empty for any other element.
    atom_tys: Vec<Rc<str>>,
    /// Each `Mutex`, by mutex: its value and whether a guard holds it (6.3). A cooperative task
    /// never waits on a lock (R395), so a lock found held is a deadlock.
    mutexes: Vec<(Value, bool)>,
    /// Each `Once` and `Lazy`, by cell: the value once set, and a `Lazy`'s pending initializer (6.3).
    onces: Vec<(Option<Value>, Option<Value>)>,
    /// Each top-level `Lazy`, by the slot `compile` gives its item (RFC 0139 D2).
    lazy_items: Vec<once::LazyItem>,
    /// Each actor, by actor (9.6).
    actors: Vec<sync::Actor>,
    /// Every supervisor and the open `with supervisor` scopes (9.6).
    sups: supervise::Sups,
    /// The tasks parked on a busy actor, by task path, and the actor each waits for (RFC 0056 D6).
    actor_waits: Vec<(Vec<usize>, usize)>,
    /// The nodes tasks entered, innermost last, by task path (RFC 0063 D1).
    nodes: Vec<(Vec<usize>, usize)>,
    /// The node a `cluster.spawn` placed its start on, when not the caller's (RFC 0063 D2).
    placed: Option<usize>,
    /// The last simulation schedule and its binding clock (RFC 0063 D3).
    sim: Option<Rc<simfault::Faults>>,
    /// The recorders that are on: `yan run --record`'s and each `record(caps)` (7.6, R305).
    recs: record::Recs,
    /// Each `replay(trace)` handler, by handler (7.6, R305).
    replays: Vec<replay::Replay>,
    /// The running task and its polls, for the trace file of the run (7.6, R342).
    waits: waits::Waits,
    /// The PCT scheduler last built, which chooses the next task of a `par concurrent` (R999).
    pct: Option<yan_rt::pct::Pct>,
    /// Each monitored actor, the channel its `Down` goes to and the node of the watcher (RFC 0063 D7).
    monitors: Vec<(usize, usize, usize)>,
    /// The members of each named group, in join order (R414).
    /// Each group's name, element type identity (RFC 0176 D2) and members.
    groups: Vec<(String, String, Vec<Value>)>,
    /// Messages sent so far over each ordered node pair, which index its fault stream.
    seq: std::collections::HashMap<(usize, usize), u64>,
    /// The calls through `Remote` awaiting their reply, innermost last, by task path.
    remote: Vec<(Vec<usize>, simfault::Pending)>,
    /// Whether the last reply through `Remote` arrived, for `std.cluster.commit`.
    replied: bool,
    /// The failure of the send through `Remote` about to be made, by task path.
    sending: Option<(Vec<usize>, Value)>,
    /// When each task waiting on an actor began to wait, for the 5 s default deadline (9.6).
    wait_since: Vec<(Vec<usize>, i128)>,
    /// Parked callers that a wait cycle chose to fail `Deadlock` when they next retry (D6).
    doomed: Vec<Vec<usize>>,
    /// Every `mem_net` network, listener and stream end.
    net: net::Nets,
    /// Running under `yan test`, which picks the default handlers (7.3).
    test: bool,
    /// Counts channel progress: a transfer, or a task starting to wait for a receive.
    progress: u64,
    /// The channels tasks of a `par concurrent` are parked receiving on.
    waiting_recv: Vec<usize>,
    /// A blocking operation may park its task: set by the VM for calls made at task level.
    park_ok: bool,
    /// Set by a blocking operation that parked: (is a receive, channel).
    park: Option<(bool, usize)>,
    /// Set with `park` by a `select` that waits on a timer: the reading it wakes at.
    park_timer: Option<i128>,
    /// Every task is parked: fail the next blocking operation as a plain wait would.
    force: bool,
    /// How many `par concurrent` blocks are running tasks.
    in_par: u32,
    /// The output plain `par` blocks hold, one context per running task, innermost last
    /// (R1088, R1515).
    holds: yan_rt::held::Chain,
    /// Per running `par concurrent` block, innermost last: a task left it and cancelled the
    /// rest (9.4).
    cancel: Vec<bool>,
    /// The open cancel scopes by `std.scope` id (9.4).
    scopes: yan_rt::scope::Scopes,
    /// The innermost cancel scope open in the running task.
    scope: u64,
    /// The blocks of `cancel` below this index are held by a `shield` (9.4).
    shield_floor: usize,
    /// Set when a task's branch ends.
    task_done: bool,
    /// Answers `toolchain` queries; set only by [`query`].
    host: Option<&'o dyn Host>,
}

/// A panic raised at site `key`: a kind of 8.3 or a site of `yan_rt::panic_text`, whose
/// message it is.
pub(crate) fn panic<T>(key: &str) -> R<T> {
    let (kind, message) = yan_rt::panic_text::describe(key, &[]);
    panic_with(kind, message)
}

/// A kind the interpreter raises: one of 8.3 or of `yan_rt::panic_text::OUTSIDE` (fail loud).
fn raised(kind: &str) -> &str {
    assert_eq!(
        yan_rt::panic_text::kind_of(kind),
        Some(kind),
        "`{kind}` is no panic kind of 8.3"
    );
    kind
}

pub(crate) fn panic_with<T>(kind: &str, message: impl Into<String>) -> R<T> {
    let kind = raised(kind);
    Err(Stop::Panic(Box::new(Panic {
        kind: kind.to_owned(),
        message: message.into(),
        trace: Vec::new(),
        fields: Vec::new(),
    })))
}

pub(crate) fn panic_fields<T>(
    kind: &str,
    message: impl Into<String>,
    fields: Vec<(impl Into<String>, Operand)>,
) -> R<T> {
    let kind = raised(kind);
    Err(Stop::Panic(Box::new(Panic {
        kind: kind.to_owned(),
        message: message.into(),
        trace: Vec::new(),
        fields: fields.into_iter().map(|(n, o)| (n.into(), o)).collect(),
    })))
}

/// The `bounds` panic of indexing a dict, or a sorted dict when `sorted`, with key `k` of static
/// type `ty` that it does not hold (R884): the message shows the key as an `assert` side of that
/// type is shown (R1495), the fields are its hash and type.
pub(crate) fn missing_key_panic<T>(k: &Value, ty: &str, sorted: bool) -> R<T> {
    use yan_rt::panic_text::{Side, SideKind, side_kind};
    let kind = side_kind(ty);
    let shown = match kind {
        SideKind::Type => String::new(),
        SideKind::Value => prelude::show(k, true),
        SideKind::Text(_) => prelude::show(k, false),
    };
    let msg = yan_rt::panic_text::missing_key(Side::new(kind, ty, &shown), sorted);
    panic_fields("bounds", msg, missing_key(k, ty))
}

/// A missing key `k` of static type `ty` as panic operands, as every backend builds them
/// (`yan_rt::abi::key_fields`): the first 64 bits of BLAKE3 over its canonical encoding and
/// `ty` (R884).
pub(crate) fn missing_key(k: &Value, ty: &str) -> Vec<(&'static str, Operand)> {
    fn enc(v: &Value, out: &mut yan_rt::keyhash::Enc) {
        match v {
            Value::Unit => out.unit(),
            Value::Bool(b) => out.bool(*b),
            Value::Int(n) => out.int(*n),
            Value::U128(n) => out.uint(*n),
            Value::Float(x) => out.float(*x),
            Value::Char(c) => out.char(*c),
            Value::Str(s) | Value::Path(s) => out.text(s),
            Value::Bytes(b) => out.bytes(b),
            Value::Duration(n) | Value::Instant(n) | Value::Mono(n) => out.nanos(*n),
            Value::Tuple(xs) | Value::List(xs) => {
                out.seq(xs.len());
                xs.iter().for_each(|x| enc(x, out));
            }
            Value::Data { name, fields } => {
                out.data(name);
                fields.iter().for_each(|(_, x)| enc(x, out));
            }
            Value::BigInt(b) => out.bigint(&b.to_string()),
            Value::WindowsPath(w) => out.win_path(w.folded()),
            Value::PlainDate(d) => out.civil(0, &d.to_string()),
            Value::PlainTime(t) => out.civil(1, &t.to_string()),
            Value::PlainDateTime(dt) => out.civil(2, &dt.to_string()),
            Value::Period(p) => out.period(*p),
            Value::Zone(z) => out.zone(z.id()),
            _ => out.opaque(),
        }
    }
    let mut buf = yan_rt::keyhash::Enc::new();
    enc(k, &mut buf);
    (yan_rt::abi::key_fields(buf.hash(), ty).into_iter())
        .map(|(n, v)| (n, Operand::from(v)))
        .collect()
}

pub(crate) fn out_of_range<T>(i: i128, len: usize) -> R<T> {
    panic_fields(
        "bounds",
        yan_rt::panic_text::index(i, len as i128),
        vec![
            ("index", Operand::Int(i)),
            ("length", Operand::Int(len as i128)),
        ],
    )
}

pub(crate) fn slice_out_of_range<T>(i: i128, j: i128, len: usize) -> R<T> {
    panic_with("bounds", yan_rt::panic_text::slice(i, j, len as i128))
}

pub(crate) fn unsupported<T>(what: impl Into<String>) -> R<T> {
    Err(Stop::Unsupported(what.into()))
}

/// Run `fn main` of `m`, writing program output to `out`. Returns the exit status.
pub use prop::{Drawing, End, Engine, Prop, Ran, run_prop, shown_args, target_score, test_prop};
pub use toolchain::Host;

pub fn run(m: &Module, out: &mut dyn Write) -> R<i32> {
    run_with(m, out, Vec::new())
}

/// [`run`] with `input` in place of the process's stdin, for `io.read_line`, `io.read_all` and
/// `input()`: a program run inside another process, such as a test, then reads only what its
/// caller gives it (#2915).
pub fn run_with_input(m: &Module, out: &mut dyn Write, input: &[u8]) -> R<i32> {
    stdin::with(input, || run(m, out))
}

/// [`run`] with the program arguments `env.args()` returns.
pub fn run_with(m: &Module, out: &mut dyn Write, args: Vec<String>) -> R<i32> {
    run_reporting(m, out, args).map(|(status, _)| status)
}

/// [`run_reporting`], also returning the trace file of the run (7.6, R305): the header and every
/// capability operation with its result, as `Wire` bytes. Written even when `main` fails. Always
/// `checked-all`, the mode `yan debug` replays in, since a trace names no build mode (#3615).
pub fn run_recording(
    m: &Module,
    written: &Module,
    out: &mut dyn Write,
    args: Vec<String>,
) -> (R<(i32, Option<String>)>, Vec<u8>) {
    let mut trace = Vec::new();
    let r = run_main(
        m,
        written,
        out,
        args,
        BuildMode::CheckedAll,
        Mode::Record(&mut trace),
    );
    (r, trace)
}

/// [`run_with`], also giving the shown failure value when `main` failed.
pub fn run_reporting(
    m: &Module,
    out: &mut dyn Write,
    args: Vec<String>,
) -> R<(i32, Option<String>)> {
    run_in(m, m, out, args, BuildMode::CheckedAll)
}

/// [`run_reporting`] in build mode `build`, which decides which contracts run (8.5), of `m`
/// rewritten from `written`, the checked module, whose item hashes a failing check names (R796).
pub fn run_in(
    m: &Module,
    written: &Module,
    out: &mut dyn Write,
    args: Vec<String>,
    build: BuildMode,
) -> R<(i32, Option<String>)> {
    run_main(m, written, out, args, build, Mode::Run)
}

fn run_main(
    m: &Module,
    written: &Module,
    out: &mut dyn Write,
    args: Vec<String>,
    build: BuildMode,
    mode: Mode,
) -> R<(i32, Option<String>)> {
    let program = compile::compile_for(m, written, None, build)
        .map_err(|e| Stop::Unsupported(e.to_string()))?;
    let mut code = None;
    Ok(
        match entry_in(m, program, "main", out, None, args, &mut 0, mode, &mut code)? {
            Ok(_) => (code.unwrap_or(0), None),
            Err(v) => (code.unwrap_or(EXIT_FAILURE), Some(prelude::show(&v, false))),
        },
    )
}

/// Run the test `fn f` of `m` under `limits`, on a thread with room for deep recursion.
/// `Ok(false)` means it returned a failure. `written` is the checked module `m` was rewritten
/// from, whose item hashes a failing check names (R796), as for [`run_in`].
pub fn test(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
) -> R<bool> {
    test_metered(m, written, f, limits, out, &mut 0)
}

/// [`test`], adding the steps it took to `spent`.
pub fn test_metered(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    spent: &mut u64,
) -> R<bool> {
    let exact = cov::collecting();
    let debug_mode = yan_rt::panic_text::Mode::here();
    let (r, c) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                debug_mode.enter(|| {
                    cov::exact(exact, || {
                        entry(
                            m,
                            written,
                            f,
                            out,
                            Some(limits),
                            Vec::new(),
                            spent,
                            Mode::Run,
                            &mut None,
                        )
                        .map(|r| r.is_ok())
                    })
                })
            })
            .expect("spawn the test thread")
            .join()
            .unwrap_or_else(|_| (unsupported("the interpreter crashed"), None))
    });
    cov::absorb(c);
    r
}

/// [`test_metered`] under `yan test --sim` (RFC 0070): every `sim(seed)` uses `seed` when given,
/// and the fault plan and the snapshots taken (R302) come back with the result.
pub fn test_sim(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    spent: &mut u64,
    seed: Option<i128>,
) -> Tested {
    let exact = cov::collecting();
    let debug_mode = yan_rt::panic_text::Mode::here();
    let ((result, fired, snaps), c) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                debug_mode.enter(|| {
                    cov::exact(exact, || {
                        fault::begin(seed);
                        snap::begin();
                        let r = entry(
                            m,
                            written,
                            f,
                            out,
                            Some(limits),
                            Vec::new(),
                            spent,
                            Mode::Run,
                            &mut None,
                        )
                        .map(|r| r.is_ok());
                        (r, fault::take_fired(), snap::take())
                    })
                })
            })
            .expect("spawn the test thread")
            .join()
            .unwrap_or_else(|_| {
                (
                    (
                        unsupported("the interpreter crashed"),
                        Vec::new(),
                        Vec::new(),
                    ),
                    None,
                )
            })
    });
    cov::absorb(c);
    Tested {
        result,
        fired,
        snaps,
    }
}

/// [`test_metered`] under one schedule of `yan test --explore` (R304): `policy` chooses at each
/// scheduling decision, and the choices it made come back with the result.
pub fn test_explore(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    spent: &mut u64,
    policy: explore::Policy,
) -> (Tested, explore::Schedule) {
    let debug_mode = yan_rt::panic_text::Mode::here();
    let ((result, snaps, schedule), c) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                debug_mode.enter(|| {
                    cov::exact(false, || {
                        fault::begin(None);
                        snap::begin();
                        explore::begin(Some(policy));
                        let r = entry(
                            m,
                            written,
                            f,
                            out,
                            Some(limits),
                            Vec::new(),
                            spent,
                            Mode::Run,
                            &mut None,
                        )
                        .map(|r| r.is_ok());
                        let schedule = explore::take();
                        fault::take_fired();
                        (r, snap::take(), schedule)
                    })
                })
            })
            .expect("spawn the test thread")
            .join()
            .unwrap_or_else(|_| {
                (
                    (
                        unsupported("the interpreter crashed"),
                        Vec::new(),
                        explore::Schedule::default(),
                    ),
                    None,
                )
            })
    });
    cov::absorb(c);
    (
        Tested {
            result,
            fired: Vec::new(),
            snaps,
        },
        schedule,
    )
}

/// What [`test_sim`] ran to.
pub struct Tested {
    /// `Ok(false)` means the test returned a failure.
    pub result: R<bool>,
    /// The fault plan: the faults that fired, in order (RFC 0070 D2).
    pub fired: Vec<yan_rt::fault::Fired>,
    /// The snapshots the test took, in call order (R302).
    pub snaps: Vec<Snap>,
}

/// Run the nullary `fn f` of `m`, which may use the `toolchain` capability, under `limits`
/// (21.4). `Ok` is what it returned as JSON, `Err` its failure value as text.
pub fn query(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    host: &(dyn Host + Sync),
    spent: &mut u64,
) -> R<Result<serde_json::Value, String>> {
    // A query is no local debug run (8.3): its thread takes no `panic_text::Mode`, so a panic
    // shows text sides by their type name whatever run the calling thread is in.
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                let base = yan_rt::heap::live();
                let result = entry(
                    m,
                    written,
                    f,
                    out,
                    Some(limits),
                    Vec::new(),
                    spent,
                    Mode::Query(host),
                    &mut None,
                )?;
                limits.check_time()?;
                let mut left = limits.remaining_heap(base);
                Ok(match result {
                    Ok(v) => Ok(json_of(&v, &mut left)?),
                    Err(v) => Err(bounded_show(&v, &mut left)?),
                })
            })
            .expect("spawn the query thread")
            .join()
            .unwrap_or_else(|_| unsupported("the interpreter crashed"))
    })
}

/// Call the served tool `fn f` of `m` (RFC 0062) with `args`, a json object, under `limits`; `fs`
/// is confined beneath `root`. `Ok` is the result as json text; `Err` the failure value or the
/// argument error as text.
#[allow(clippy::too_many_arguments)]
pub fn tool(
    m: &Module,
    written: &Module,
    f: &str,
    args: &str,
    root: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    spent: &mut u64,
) -> R<Result<String, String>> {
    // The checks of R340, and the one of the arguments, are functions of the module that runs.
    let refined = yan_opt::with_checks(m).map_err(|e| match e {
        yan_opt::Error::Unsupported(what) => Stop::Unsupported(what),
        yan_opt::Error::Diag(d) => Stop::Unsupported(d.message.clone()),
    })?;
    let m = refined.as_ref().unwrap_or(m);
    let Some(sc) = tool_schema(m, f) else {
        return unsupported(format!("`{f}` is not a tool"));
    };
    // A tool call is no local debug run (8.3): its thread takes no `panic_text::Mode`.
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                let text = args;
                let args = match jsonwire::tool_args(&sc, text) {
                    Ok(v) => v,
                    Err(e) => return Ok(Err(prelude::show(&e, false))),
                };
                // A newtype's clause holds of an argument before the tool gets it (R340).
                let check = yan_core::facts::tool_check(f);
                if m.items
                    .iter()
                    .any(|i| matches!(&i.kind, ItemKind::Fn(d) if d.path.join(".") == check))
                {
                    let given = Mode::Args(args.clone());
                    let (none, exit) = (Vec::new(), &mut None);
                    let r = entry(
                        m,
                        written,
                        &check,
                        out,
                        Some(limits),
                        none,
                        spent,
                        given,
                        exit,
                    )?;
                    if let Ok(Value::Data { fields, .. }) = r
                        && let [(_, Value::Tuple(found))] = fields.as_slice()
                        && let [Value::Str(path), Value::Str(msg)] = found.as_slice()
                    {
                        let e = jsonwire::bad_tool_arg(text, path, msg);
                        return Ok(Err(prelude::show(&e, false)));
                    }
                }
                let call = ToolCall {
                    args,
                    root: root.into(),
                };
                let r = entry(
                    m,
                    written,
                    f,
                    out,
                    Some(limits),
                    Vec::new(),
                    spent,
                    Mode::Tool(call),
                    &mut None,
                )?;
                Ok(match r {
                    Ok(v) => match jsonwire::tool_result(&sc, &v) {
                        Some(j) => Ok(j),
                        None => return panic("value"),
                    },
                    Err(v) => Err(prelude::show(&v, false)),
                })
            })
            .expect("spawn the tool thread")
            .join()
            .unwrap_or_else(|_| unsupported("the interpreter crashed"))
    })
}

/// The schema elaboration attached to the tool `fn f` (RFC 0062).
fn tool_schema(m: &Module, f: &str) -> Option<serde_json::Value> {
    m.items.iter().find_map(
        |i| match (&i.kind, i.attrs.iter().find(|a| a.name == "tool")) {
            (ItemKind::Fn(d), Some(a)) if d.path.join(".") == f => match &a.args.as_ref()?[0].value
            {
                yan_core::ast::ConstVal::Lit(yan_core::ast::Literal::Str(t)) => {
                    serde_json::from_str::<serde_json::Value>(t)
                        .ok()?
                        .get("schema")
                        .cloned()
                }
                _ => None,
            },
            _ => None,
        },
    )
}

/// What `entry` runs: a program or test, a toolchain query, or a served tool call.
enum Mode<'a> {
    Run,
    /// Run `main` recording every capability operation; the trace file is written to the buffer.
    Record(&'a mut Vec<u8>),
    Query(&'a dyn Host),
    Tool(ToolCall),
    /// A test run with these value arguments, as a property test draws them (R301).
    Args(Vec<Value>),
    /// A run under the debugger (R306): recording its trace, and replaying a given one into
    /// every capability the entry function takes.
    Debug(Option<replay::Replay>, &'a mut Vec<u8>),
}

/// A served tool call: its decoded arguments and the root its `fs` is confined beneath.
struct ToolCall {
    args: Vec<Value>,
    root: String,
}

fn json_of(v: &Value, left: &mut usize) -> R<serde_json::Value> {
    use serde_json::Value as J;
    use value_storage::take;
    Ok(match v {
        Value::Unit => J::Null,
        Value::Bool(b) => J::Bool(*b),
        Value::Int(n) => match i64::try_from(*n) {
            Ok(n) => J::from(n),
            Err(_) => J::String(bounded_show(v, left)?),
        },
        Value::Float(x) => serde_json::Number::from_f64(*x).map_or(J::Null, J::Number),
        Value::Str(s) => {
            take(left, s.len(), 1)?;
            J::String(s.to_string())
        }
        Value::List(xs) | Value::Tuple(xs) => {
            take(left, xs.len(), std::mem::size_of::<J>())?;
            let mut array = Vec::with_capacity(xs.len());
            for x in xs {
                array.push(json_of(x, left)?);
            }
            J::Array(array)
        }
        v => J::String(bounded_show(v, left)?),
    })
}

/// Preflight the expansion of shared values before the display formatter copies them.
fn bounded_show(v: &Value, left: &mut usize) -> R<String> {
    bounded_display(v, left, |v| prelude::show(v, false))
}

fn bounded_display(v: &Value, left: &mut usize, show: impl FnOnce(&Value) -> String) -> R<String> {
    check_display(v, *left)?;
    let shown = show(v);
    value_storage::take(left, shown.len(), 1)?;
    Ok(shown)
}

fn check_display(v: &Value, left: usize) -> R<()> {
    // Escaping can expand an input byte to six output bytes.
    let mut estimate = left / 6;
    value_storage::display(v, &mut estimate)
}

/// Call `fn f` of `m` with its capabilities bound; `false` when it returns a failure.
#[allow(clippy::too_many_arguments)]
fn entry(
    m: &Module,
    written: &Module,
    f: &str,
    out: &mut dyn Write,
    limits: Option<Limits>,
    argv: Vec<String>,
    spent: &mut u64,
    mode: Mode,
    exit: &mut Option<i32>,
) -> R<Result<Value, Value>> {
    let program = compile::compile_for(m, written, None, BuildMode::CheckedAll)
        .map_err(|e| Stop::Unsupported(e.to_string()))?;
    entry_in(m, program, f, out, limits, argv, spent, mode, exit)
}

/// [`entry`] with `m` already compiled.
#[allow(clippy::too_many_arguments)]
fn entry_in(
    m: &Module,
    program: compile::Program,
    f: &str,
    out: &mut dyn Write,
    limits: Option<Limits>,
    argv: Vec<String>,
    spent: &mut u64,
    mode: Mode,
    exit: &mut Option<i32>,
) -> R<Result<Value, Value>> {
    let mut replayed = None;
    let (host, tool, record, given) = match mode {
        Mode::Run => (None, None, None, Vec::new()),
        Mode::Record(buf) => (None, None, Some(buf), Vec::new()),
        Mode::Debug(r, buf) => {
            replayed = r;
            (None, None, Some(buf), Vec::new())
        }
        Mode::Query(h) => (Some(h), None, None, Vec::new()),
        Mode::Tool(t) => (None, Some(t), None, Vec::new()),
        Mode::Args(a) => (None, None, None, a),
    };
    let methods = program.methods.clone();
    let Some(code) = program.fns.get(f).copied() else {
        return unsupported(format!("no `fn {f}` in the module"));
    };
    let def = m
        .items
        .iter()
        .rev()
        .find_map(|i| match &i.kind {
            ItemKind::Fn(d) if d.path.join(".") == f => Some(d),
            _ => None,
        })
        .expect("a fn item");
    let (mut vals, root) = match tool {
        Some(t) => (t.args.into_iter(), Some(t.root)),
        None => (given.into_iter(), None),
    };
    let args = def
        .params
        .iter()
        .map(|p| match p {
            Param::Cap { ty, .. } => {
                let declared = ty.path.join(".");
                let binding = yan_core::facts::capability_binding(&declared);
                let capability = if ty.args.is_empty()
                    && yan_core::facts::capability_type(&binding) == declared
                {
                    binding
                } else {
                    format!("type:{declared}")
                };
                if host.is_some() && capability != "toolchain" {
                    return unsupported(format!(
                        "`{f}` uses `{capability}`; a query may use only `toolchain`"
                    ));
                }
                // A tool's `fs` resolves beneath the served root (RFC 0062, R674).
                if capability == "fs"
                    && let Some(root) = &root
                {
                    Ok(record::host(
                        "SubFs",
                        vec![
                            ("inner".into(), Value::Cap(capability)),
                            ("dir".into(), Value::Str(root.clone().into())),
                        ],
                    ))
                } else if capability == "env" {
                    Ok(Value::Cap(env::HOST.into()))
                } else if capability == "proc" {
                    Ok(Value::Cap(proc::HOST.into()))
                } else {
                    Ok(Value::Cap(capability))
                }
            }
            Param::Value { .. } => vals
                .next()
                .map_or_else(|| unsupported(format!("`{f}` with value parameters")), Ok),
        })
        .collect::<R<Vec<_>>>()?;
    let mut it = Interp {
        args: argv,
        ceiling: proc::ceiling(&args),
        recs: record::Recs::new(record.is_some()),
        test: limits.is_some() && root.is_none(),
        host,
        ..Interp::new(out)
    };
    // Under a replayed trace no capability is live: each one replays (R306).
    let replaying = replayed.is_some();
    if let Some(r) = replayed {
        it.replays.push(r);
    }
    // The test handler set (7.3): `time = virtual(2000-01-01T00:00Z)`, `rand = seeded(0)`,
    // `env = fake_env()`, `proc = fake_proc()` and the empty in-memory file system,
    // `fs = fake_fs({})` (R1144, R1145). `log` writes into the test's output (`log.rs`).
    // The test's clock is that `virtual` handler's whether or not the test names `time`: std's
    // own timers read it, so a `sim` cluster's delays, partitions, heals and node-down sweeps,
    // deadlines and supervisor windows advance it and never wait on the host (R960, R1082; #4194).
    if it.test
        && !replaying
        && !args
            .iter()
            .any(|a| matches!(a, Value::Cap(n) if n == "time"))
    {
        time::test_default(&mut it);
    }
    let args = args
        .into_iter()
        .map(|a| match a {
            Value::Cap(_) if replaying => replay::handler_value(0),
            a if root.is_some() => a,
            Value::Cap(n) if limits.is_some() && n == "time" => time::test_default(&mut it),
            Value::Cap(n) if limits.is_some() && n == "rand" => rand::seeded(&mut it, 0, "ChaCha8"),
            Value::Cap(n) if limits.is_some() && n == env::HOST => env::test_default(),
            Value::Cap(n) if limits.is_some() && n == proc::HOST => proc::test_default(),
            Value::Cap(n) if limits.is_some() && n == "fs" => native::test_default_fs(),
            a => a,
        })
        .collect();
    let mut vm = vm::Vm::new(program, it);
    if let Some(l) = limits {
        vm.limit(l);
    }
    let r = vm.call(code, args).and_then(|r| {
        vm.it.check_heap()?;
        vm.it.check_host_time()?;
        debug::sink::check()?;
        Ok(r)
    });
    let r = match r {
        // A test that called `main` has no handler: its panic fails it.
        Err(Stop::Panic(p)) if f == "main" => match abort::handled(&mut vm, &p) {
            Some(status) => {
                *exit = Some(status);
                Ok((Ok(Value::Unit), Vec::new()))
            }
            None => Err(Stop::Panic(p)),
        },
        r => r,
    };
    *spent += vm.steps();
    // A resource refusal must not publish or serialize a partial trace.
    if let Some(buf) = record
        && !matches!(r, Err(Stop::Limit(reason)) if reason != "debug")
        && let Some(file) = vm.it.recs.file(vm.it.remaining_heap())?
    {
        *buf = file;
    }
    let ran = matches!(&r, Ok(_) | Err(Stop::Panic(_)));
    if let (true, Some(replay)) = (ran, vm.it.replays.first())
        && !replay.made
        && !matches!(&r, Err(Stop::Panic(p)) if p.kind == "diverged")
    {
        replay.ended()?;
    }
    let r = r?.0;
    // A failing `main` exits with the `code` of its error's `Exit` impl (8.1, R430).
    if let (Err(Value::Data { name, .. }), true) = (&r, f == "main")
        && let Some(&c) = methods.get(format!("{name}.code").as_str())
    {
        let before = vm.steps();
        let code = vm.call(c, vec![r.as_ref().err().cloned().unwrap_or(Value::Unit)]);
        *spent += vm.steps() - before;
        if let (Ok(Value::Int(n)), _) = code? {
            *exit = i32::try_from(n).ok();
        }
    }
    Ok(r)
}

pub(crate) fn int_range(ty: &str) -> Option<(i128, i128)> {
    yan_std::intrinsics::int_range(ty)
}

fn parse_int(s: &str) -> R<i128> {
    match int_value(s) {
        Some(v) => Ok(v),
        None => unsupported(format!("integer literal `{s}` beyond i128")),
    }
}

pub(crate) fn literal(l: &Literal) -> R<Value> {
    Ok(match l {
        Literal::Int(s) => Value::Int(parse_int(s)?),
        Literal::Float(s) => Value::Float(
            s.replace('_', "")
                .parse()
                .map_err(|_| Stop::Unsupported(format!("float `{s}`")))?,
        ),
        Literal::Str(s) => Value::Str(s.as_str().into()),
        Literal::Char(c) => Value::Char(*c),
        Literal::Bool(b) => Value::Bool(*b),
        Literal::Unit => Value::Unit,
    })
}

fn checked(op: Arith, v: Option<i128>, ty: &str, a: i128, b: i128) -> R<Value> {
    let (lo, hi) = int_range(ty).expect("caller checked the type");
    match v {
        Some(v) if (lo..=hi).contains(&v) => Ok(Value::Int(v)),
        _ => panic_fields(
            "overflow",
            yan_rt::panic_text::overflow(op, a, b, ty_static(ty)),
            vec![
                ("type", Operand::Type(ty_static(ty).to_owned())),
                ("left", Operand::Int(a)),
                ("right", Operand::Int(b)),
            ],
        ),
    }
}

/// The interned name of a fixed-width integer type.
fn ty_static(ty: &str) -> &'static str {
    const NAMES: &[&str] = &[
        "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128", "int",
    ];
    static WIDE: std::sync::Mutex<Vec<&'static str>> = std::sync::Mutex::new(Vec::new());
    if let Some(n) = NAMES.iter().find(|n| **n == ty) {
        return n;
    }
    if yan_std::intrinsics::wide(ty).is_none() {
        return "int";
    }
    let mut wide = WIDE.lock().expect("no panic while held");
    match wide.iter().find(|n| **n == ty) {
        Some(n) => n,
        None => {
            let n = Box::leak(ty.to_owned().into_boxed_str());
            wide.push(n);
            n
        }
    }
}

/// `<op>_<scalar>` intrinsics (assumption Y4). `None` when `name` is not an intrinsic.
#[cfg(test)]
pub(crate) fn intrinsic(name: &str, args: &[Value]) -> Option<R<Value>> {
    intrinsic_with_heap(name, args, usize::MAX)
}

pub(crate) fn intrinsic_with_heap(name: &str, args: &[Value], heap: usize) -> Option<R<Value>> {
    if name == "exclusive_check" {
        return Some(match args {
            [a, b] if a == b => panic("exclusivity"),
            _ => Ok(Value::Unit),
        });
    }
    if let Some(r) = bits::conversion(name, args).or_else(|| bits::int_float(name, args)) {
        return Some(r);
    }
    let (op, ty) = name.rsplit_once('_')?;
    if let Some(r) = if ty == "bigint" {
        bits::bigint(op, args, heap)
    } else if ty == "u128" {
        uint128::op(op, args)
    } else {
        bits::int(op, ty, args)
    } {
        return Some(r);
    }
    if let [Value::BigInt(a), Value::BigInt(b)] = args {
        return native::bigint_op(op, a, b);
    }
    Some(match (args, int_range(ty)) {
        ([Value::Int(a), Value::Int(b)], Some(_)) => {
            let (a, b) = (*a, *b);
            match op {
                "add_checked" => checked(Arith::Add, a.checked_add(b), ty, a, b),
                "sub_checked" => checked(Arith::Sub, a.checked_sub(b), ty, a, b),
                "mul_checked" => checked(Arith::Mul, a.checked_mul(b), ty, a, b),
                "floordiv" | "mod" if b == 0 => panic_fields(
                    "div_zero",
                    yan_rt::panic_text::div_zero(
                        if op == "mod" {
                            Arith::Mod
                        } else {
                            Arith::FloorDiv
                        },
                        a,
                    ),
                    vec![("dividend", Operand::Int(a)), ("divisor", Operand::Int(b))],
                ),
                "floordiv" => checked(Arith::FloorDiv, yan_rt::num::floor_div(a, b), ty, a, b),
                "mod" => checked(Arith::Mod, Some(yan_rt::num::floor_mod(a, b)), ty, a, b),
                "div" => Ok(Value::Float(yan_rt::num::div_i128(a, b))),
                "and" => Ok(Value::Int(a & b)),
                "or" => Ok(Value::Int(a | b)),
                "xor" => Ok(Value::Int(a ^ b)),
                "eq" => Ok(Value::Bool(a == b)),
                "ne" => Ok(Value::Bool(a != b)),
                "lt" => Ok(Value::Bool(a < b)),
                "le" => Ok(Value::Bool(a <= b)),
                "gt" => Ok(Value::Bool(a > b)),
                "ge" => Ok(Value::Bool(a >= b)),
                _ => return None,
            }
        }
        // binary32: each result is rounded once to `f32` (IEEE 754 clause 5.4.1, #2892 item 2).
        ([Value::F32(a), Value::F32(b)], None) if ty == "f32" => {
            let (a, b) = (*a, *b);
            if let Some(r) = yan_rt::num::f32_arith(op, a, b) {
                return Some(Ok(Value::F32(r)));
            }
            Ok(Value::Bool(match op {
                "eq" => a == b,
                "ne" => a != b,
                "lt" => a < b,
                "le" => a <= b,
                "gt" => a > b,
                "ge" => a >= b,
                _ => return None,
            }))
        }
        // IEEE `negate` flips the sign bit only, NaNs included (RFC 0170 D1).
        ([Value::F32(a)], None) if ty == "f32" && op == "neg" => {
            Ok(Value::F32(yan_rt::nan::neg32(*a)))
        }
        ([Value::Float(a)], None) if ty == "f64" && op == "neg" => {
            Ok(Value::Float(yan_rt::nan::neg(*a)))
        }
        // An `f32` operation reached with an operand that is not binary32 would compute in
        // binary64 and never round: refuse it rather than print a wrong value (DL7).
        (_, None) if ty == "f32" => {
            return Some(unsupported(format!(
                "`{name}` on an operand that is not an `f32` value"
            )));
        }
        ([Value::Float(a), Value::Float(b)], None) if ty == "f64" => {
            let (a, b) = (*a, *b);
            if let Some(r) = yan_rt::nan::arith(op, a, b) {
                return Some(Ok(Value::Float(r)));
            }
            Ok(match op {
                "eq" => Value::Bool(a == b),
                "ne" => Value::Bool(a != b),
                "lt" => Value::Bool(a < b),
                "le" => Value::Bool(a <= b),
                "gt" => Value::Bool(a > b),
                "ge" => Value::Bool(a >= b),
                _ => return None,
            })
        }
        ([Value::Bool(a), Value::Bool(b)], None) if ty == "bool" => Ok(Value::Bool(match op {
            "and" => *a && *b,
            "or" => *a || *b,
            "eq" => a == b,
            "ne" => a != b,
            _ => return None,
        })),
        ([Value::Bool(a)], None) if ty == "bool" && op == "not" => Ok(Value::Bool(!a)),
        _ => return None,
    })
}

pub(crate) fn data(name: &str, field: &str, v: Value) -> Value {
    Value::Data {
        name: name.into(),
        fields: vec![(field.into(), v)],
    }
}

/// The std functions used by M0 programs.
static BUILTINS: &[(yan_std::registry::Id, bind::Bind)] = {
    use bind::{Bind, bad_args};
    use yan_std::registry::id::*;
    &[
        (
            STD_IO_PRINT,
            Bind::Cap(|it, a| match a {
                [Value::Cap(_), Value::Str(s)] => {
                    hold::line(it, yan_rt::held::Stream::Out, s).map(|()| Value::Unit)
                }
                _ => bad_args(STD_IO_PRINT),
            }),
        ),
        (
            STD_IO_EPRINT,
            Bind::Cap(|it, a| match a {
                [Value::Cap(_), Value::Str(s)] => {
                    hold::line(it, yan_rt::held::Stream::Err, s).map(|()| Value::Unit)
                }
                _ => bad_args(STD_IO_EPRINT),
            }),
        ),
        (
            STD_IO_READ_LINE,
            Bind::Cap(|_, a| match a {
                [Value::Cap(cap)] if cap == "io" => match stdin::read_line() {
                    Ok(l) => Ok(native::opt(l.map(|l| Value::Str(l.into())))),
                    Err(e) => unsupported(yan_rt::abi::stdin_reason(&e)),
                },
                _ => bad_args(STD_IO_READ_LINE),
            }),
        ),
        (
            STD_IO_READ_ALL,
            Bind::Cap(|_, a| match a {
                [Value::Cap(cap)] if cap == "io" => match stdin::read_all() {
                    Ok(s) => Ok(Value::Str(s.into())),
                    Err(e) => unsupported(yan_rt::abi::stdin_reason(&e)),
                },
                _ => bad_args(STD_IO_READ_ALL),
            }),
        ),
        (STD_LIST_NEW, Bind::Plain(|_| Ok(Value::List(Vec::new())))),
        (
            STD_LIST_LEN,
            Bind::Plain(|a| match a {
                [Value::List(xs)] => Ok(Value::Int(xs.len() as i128)),
                _ => bad_args(STD_LIST_LEN),
            }),
        ),
        (
            STD_RESULT_IS_OK,
            Bind::Plain(|a| match a {
                [Value::Data { name, .. }] => Ok(Value::Bool(name == "Ok")),
                _ => bad_args(STD_RESULT_IS_OK),
            }),
        ),
    ]
};

#[cfg(test)]
mod selftest {
    use super::*;

    pub(crate) fn checked_module(body: &str) -> Module {
        let (m, d) = yan_core::parse("t.yir", &format!("module t\n{body}"));
        assert!(d.is_empty(), "{d:?}");
        m.unwrap()
    }

    /// A failed `requires` names the same item hash and clause position in every build mode,
    /// and `unchecked-proven` skips the `ensures` that `checked-all` stops at (8.5, R882).
    #[test]
    fn a_build_mode_changes_which_clauses_run_and_not_how_they_are_named() {
        let src = "fn f(let n: i64) -> i64\n requires ge_i64(let n, let 0)\n\
             ensures gt_i64(let out, let 100)\n requires lt_i64(let n, let 5)\n{\n ret n\n}\n\
             fn main() -> Unit {\n let a: i64 = f(let ARG)\n ret ()\n}\n";
        let at = |arg: &str, build| {
            let m = checked_module(&src.replace("ARG", arg));
            match run_in(&m, &m, &mut Vec::new(), Vec::new(), build) {
                Err(Stop::Panic(p)) => Some((p.message, p.fields)),
                Ok(_) => None,
                Err(e) => panic!("{e:?}"),
            }
        };
        let checked = at("7", BuildMode::CheckedAll).expect("the second `requires` fails");
        let release = at("7", BuildMode::UncheckedProven).expect("it fails in release too");
        assert_eq!(checked, release);
        assert_eq!(checked.0, "precondition failed");
        assert!(checked.1.contains(&("clause".to_owned(), Operand::Int(2))));
        let ensures = at("3", BuildMode::CheckedAll).expect("the `ensures` fails");
        assert_eq!(ensures.0, "postcondition failed");
        assert!(ensures.1.contains(&("clause".to_owned(), Operand::Int(1))));
        assert_eq!(at("3", BuildMode::UncheckedProven), None);
    }

    #[test]
    fn query_conversion_charges_each_copy_of_shared_text() {
        let text = Value::Str("hello".into());
        let list = Value::List(vec![text.clone(), text]);
        let slots = 2 * std::mem::size_of::<serde_json::Value>();
        assert!(matches!(
            json_of(&list, &mut (slots + 9)),
            Err(Stop::Limit("heap"))
        ));
        assert_eq!(
            json_of(&list, &mut (slots + 10)).unwrap(),
            serde_json::json!(["hello", "hello"])
        );
    }

    #[test]
    fn query_array_reserves_only_the_charged_slots() {
        let list = Value::List(vec![Value::Unit; 1025]);
        let mut heap = 1025 * std::mem::size_of::<serde_json::Value>();
        let serde_json::Value::Array(xs) = json_of(&list, &mut heap).unwrap() else {
            panic!("expected array");
        };
        assert_eq!(heap, 0);
        assert_eq!((xs.len(), xs.capacity()), (1025, 1025));
    }

    #[test]
    fn display_accounts_for_redacted_values_without_inspecting_the_payload() {
        let secret = Value::Secret(Rc::new(Value::Str("x".repeat(2048).into())));
        let mut left = 512;
        assert_eq!(bounded_show(&secret, &mut left).unwrap(), "Secret(***)");
        assert!(matches!(
            value_storage::value(&secret, &mut 512, true),
            Err(Stop::Limit("heap"))
        ));
    }

    fn run_src(body: &str) -> (i32, String) {
        let src = format!("module t\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(
            d.is_empty(),
            "{:?}",
            d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
        );
        let mut out = Vec::new();
        let status = match run(&m.unwrap(), &mut out) {
            Ok(s) => s,
            Err(Stop::Panic(..)) => EXIT_PANIC,
            Err(Stop::Unsupported(w)) => panic!("unsupported: {w}"),
            Err(Stop::Limit(w)) => panic!("limit: {w}"),
        };
        (status, String::from_utf8(out).unwrap())
    }

    /// A `let` whose whole pattern is a unit variant's name binds a local, as the checker and
    /// native code read it (#3239); the variant is the name's meaning again after the block.
    #[test]
    fn a_let_named_like_a_unit_variant_binds_a_local() {
        let src = "\nsum S { A, B }\n\nfn tag(let s: S) -> i64 {\n    match s {\n        A => { ret 1 }\n        B => { ret 2 }\n    }\n}\n\nfn main() -> Unit {\n    let s: S = B\n    let before: i64 = tag(let A)\n    assert eq_i64(let before, let 1)\n    if true {\n        let A: S = s\n        let x: i64 = tag(let A)\n        assert eq_i64(let x, let 2)\n    }\n    let after: i64 = tag(let A)\n    assert eq_i64(let after, let 1)\n    ret ()\n}\n";
        assert_eq!(run_src(src), (0, String::new()));
    }

    /// `f32` is binary32 (#2892 item 2): a literal at a typed `let` rounds once from its decimal
    /// value, each operation rounds to binary32 (`0.1 + 0.2` is binary32 `0.3`, `16777217`
    /// rounds to `16777216`), `show` prints binary32's shortest digits, and an `f32` operation
    /// on a value that is not binary32 is refused rather than computed in binary64.
    #[test]
    fn f32_rounds_to_binary32() {
        let src = "\nfn main(cap io: Io) -> Unit {\n    let a: f32 = 0.1\n    let b: f32 = 0.2\n    let c: f32 = add_f32(let a, let b)\n    let d: f32 = mul_f32(let a, let b)\n    let e: f32 = 16777217.0\n    let one: f32 = 1\n    let f: f32 = add_f32(let e, let one)\n    let g: bool = eq_f32(let c, let b)\n    let h: bool = lt_f32(let a, let b)\n    let t: Tuple(f32, f32, f32, f32, bool, bool) = (c, d, e, f, g, h)\n    let s: Str = std.fmt.show[Tuple(f32, f32, f32, f32, bool, bool)](let t)\n    std.io.print(cap io, let s)\n    ret ()\n}\n";
        assert_eq!(
            run_src(src),
            (
                0,
                "(0.3, 0.020000001, 16777216.0, 16777216.0, False, True)\n".into()
            )
        );
        assert_eq!(
            intrinsic("add_f32", &[Value::Float(0.1), Value::F32(0.2)]).map(|r| r.is_err()),
            Some(true)
        );
    }

    /// A literal written straight into an `f32` or `u128` position of hand-written Yan Core
    /// takes that type, rounded once (#2894 item 8): an operand of an `f32` operation, an
    /// argument of a declared function or of a `std` one at its type parameter, a `ret`, a
    /// record field and a tuple element.
    #[test]
    fn a_literal_takes_the_type_of_its_position() {
        let src = "\nrecord P { x: f32 }\n\
                   fn g(let x: f32) -> f32 {\n    let y: f32 = add_f32(let x, let x)\n    ret y\n}\n\
                   fn h() -> f32 {\n    ret 0.1\n}\n\
                   fn id[T: Type](let x: T) -> T {\n    ret x\n}\n\
                   fn main(cap io: Io) -> Unit {\n    let a: f32 = 0.1\n\
                   \x20   let c: f32 = add_f32(let a, let 0.2)\n\
                   \x20   let d: f32 = g(let 0.1)\n\
                   \x20   let e: f32 = h()\n    let f: f32 = add_f32(let e, let a)\n\
                   \x20   let p: P = P { x: 0.1 }\n    let q: f32 = p.x\n    let r: f32 = add_f32(let q, let a)\n\
                   \x20   let v: f32 = id[f32](let 16777217.0)\n\
                   \x20   let w: u128 = id[u128](let 170141183460469231731687303715884105728)\n\
                   \x20   let t: Tuple(f32, f32, f32, f32, f32, u128) = (c, d, f, r, v, w)\n\
                   \x20   let s: Str = std.fmt.show[Tuple(f32, f32, f32, f32, f32, u128)](let t)\n\
                   \x20   std.io.print(cap io, let s)\n\
                   \x20   let u: Tuple(f32, i64) = (16777217.0, 1)\n\
                   \x20   let s2: Str = std.fmt.show[Tuple(f32, i64)](let u)\n\
                   \x20   std.io.print(cap io, let s2)\n\
                   \x20   let s3: Str = std.fmt.show[f32](let 16777217.0)\n\
                   \x20   std.io.print(cap io, let s3)\n    ret ()\n}\n";
        assert_eq!(
            run_src(src),
            (
                0,
                "(0.3, 0.2, 0.2, 0.2, 16777216.0, 170141183460469231731687303715884105728)\n\
                 (16777216.0, 1)\n16777216.0\n"
                    .into()
            )
        );
    }

    /// IEEE `negate` (RFC 0170 D1): `neg_f64` and `neg_f32` reverse the sign bit and keep every
    /// other bit, a NaN's included; `add_f64` of NaNs gives the canonical NaN.
    #[test]
    fn negate_is_the_sign_bit_and_nan_results_are_canonical() {
        let bits = |r: Option<R<Value>>| match r {
            Some(Ok(Value::Float(x))) => x.to_bits(),
            Some(Ok(Value::F32(x))) => u64::from(x.to_bits()),
            r => panic!("{r:?}"),
        };
        let payload = f64::from_bits(0x7FF0_0000_0000_0001);
        assert_eq!(
            bits(intrinsic("neg_f64", &[Value::Float(payload)])),
            0xFFF0_0000_0000_0001
        );
        assert_eq!(bits(intrinsic("neg_f64", &[Value::Float(0.0)])), 1 << 63);
        assert_eq!(
            bits(intrinsic("neg_f32", &[Value::F32(yan_rt::nan::F32)])),
            0xFFC0_0000
        );
        let neg_nan = Value::Float(-yan_rt::nan::F64);
        assert_eq!(
            bits(intrinsic("add_f64", &[neg_nan, Value::Float(payload)])),
            yan_rt::nan::F64_BITS
        );
    }

    /// R1004: a call through a `dyn` value runs its type's method, an `inout` receiver goes back
    /// into the box, and generic code runs at a `dyn` type.
    #[test]
    fn dyn_calls_dispatch_on_the_boxed_type() {
        let (s, out) = run_src(
            "\nrecord P { x: i64 }\nrecord Q { y: i64 }\n\ntrait Area {\n    fn area(let self: Self) -> i64\n    fn grow(inout self: Self) -> Unit\n}\n\nimpl Area for P {\n    fn area(let self: P) -> i64 {\n        let t: i64 = self.x\n        ret t\n    }\n    fn grow(inout self: P) -> Unit {\n        let x: i64 = self.x\n        let t: i64 = add_checked_i64(let x, let 1)\n        self.x = t\n        ret ()\n    }\n}\n\nimpl Area for Q {\n    fn area(let self: Q) -> i64 {\n        let y: i64 = self.y\n        let t: i64 = mul_checked_i64(let y, let 10)\n        ret t\n    }\n    fn grow(inout self: Q) -> Unit {\n        ret ()\n    }\n}\n\nfn total[T: Type is Area](let a: T) -> i64 {\n    let t: i64 = area(let a)\n    ret t\n}\n\nfn main(cap io: Io) -> Unit {\n    let p: P = P { x: 4 }\n    var d: dyn Area = dyn move p\n    grow(inout d)\n    let a: i64 = area(let d)\n    let s: Str = std.fmt.show[i64](let a)\n    std.io.print(cap io, let s)\n    let q: Q = Q { y: 2 }\n    let e: dyn Area = dyn move q\n    let b: i64 = total[dyn Area](let e)\n    let s2: Str = std.fmt.show[i64](let b)\n    std.io.print(cap io, let s2)\n    ret ()\n}\n",
        );
        assert_eq!(
            (s, out.as_str()),
            (
                0, "5
20
"
            )
        );
    }

    /// R1343, #2762: a call through a bound or a `dyn` value dispatches on its receiver, the
    /// first value argument, past the capabilities of the function's `uses` (7.2); an `inout`
    /// receiver goes back into its box at its own position.
    #[test]
    fn a_dispatched_call_with_capabilities_picks_by_its_receiver() {
        let (s, out) = run_src(
            "\nrecord P { x: i64 }\n\ntrait Say {\n    fn say(cap io: Io, let self: Self, let k: i64) -> i64\n    fn grow(cap io: Io, inout self: Self) -> Unit\n}\n\nimpl Say for P {\n    fn say(cap io: Io, let self: P, let k: i64) -> i64 {\n        let x: i64 = self.x\n        let t: i64 = add_checked_i64(let x, let k)\n        let s: Str = std.fmt.show[i64](let t)\n        std.io.print(cap io, let s)\n        ret t\n    }\n    fn grow(cap io: Io, inout self: P) -> Unit {\n        let x: i64 = self.x\n        let t: i64 = add_checked_i64(let x, let 1)\n        self.x = t\n        std.io.print(cap io, let \"grown\")\n        ret ()\n    }\n}\n\nfn twice[T: Type is Say](cap io: Io, let a: T) -> i64 {\n    let u: i64 = Say.say(cap io, let a, let 1)\n    let v: i64 = Say.say(cap io, let a, let u)\n    ret v\n}\n\nfn main(cap io: Io) -> Unit {\n    let p: P = P { x: 4 }\n    let r: i64 = twice[P](cap io, let p)\n    let q: P = P { x: 7 }\n    var d: dyn Say = dyn move q\n    Say.grow(cap io, inout d)\n    let b: i64 = Say.say(cap io, let d, let 10)\n    let e: i64 = twice[dyn Say](cap io, let d)\n    let s: Str = std.fmt.show[i64](let e)\n    std.io.print(cap io, let s)\n    ret ()\n}\n",
        );
        assert_eq!((s, out.as_str()), (0, "5\n9\ngrown\n18\n9\n17\n17\n"));
    }

    /// An `inout` receiver through `dyn` goes back into its box when its call parks the task
    /// and resumes (R1004), so the value still upcasts and dispatches as a `dyn`.
    #[test]
    fn a_dyn_inout_receiver_is_reboxed_after_a_park() {
        let (s, out) = run_src(
            "record P { x: i64 }\n\ntrait Grow {\n    fn area(let self: Self) -> i64\n    fn grow(inout self: Self, inout rx: Receiver[i64]) -> Unit\n}\n\nimpl Grow for P {\n    fn area(let self: P) -> i64 {\n        let t: i64 = self.x\n        ret t\n    }\n    fn grow(inout self: P, inout rx: Receiver[i64]) -> Unit {\n        let r: Result[Option[i64], Cancelled] = try std.chan.receiver.recv[i64](inout rx)\n        match r {\n            Ok { value: Some { value: v } } => {\n                let x: i64 = self.x\n                let t: i64 = add_checked_i64(let x, let v)\n                self.x = t\n            }\n            Ok { value: None } => {\n            }\n            Err { error: e } => {\n                drop e\n            }\n        }\n        ret ()\n    }\n}\n\nfn main(cap io: Io) -> Unit {\n    let c: Tuple(Sender[i64], Receiver[i64]) = std.chan.Channel[i64](let 0)\n    var tx: Sender[i64] = c._0\n    var rx: Receiver[i64] = c._1\n    let p: P = P { x: 4 }\n    var d: dyn Grow = dyn move p\n    par concurrent {\n        {\n            grow(inout d, inout rx)\n        }\n        {\n            let w: Result[Unit, Cancelled] = try std.chan.sender.send[i64](inout tx, sink 5)\n            drop w\n        }\n    }\n    let u: dyn Grow = dyn move d\n    let a: i64 = area(let u)\n    let s: Str = std.fmt.show[i64](let a)\n    std.io.print(cap io, let s)\n    drop rx\n    drop tx\n    ret ()\n}\n",
        );
        assert_eq!((s, out.as_str()), (0, "9\n"));
    }

    /// A supertrait method through `dyn Sub`, and an upcast to `dyn Super` (RFC 0127 D2, D6).
    #[test]
    fn dyn_supertraits_and_upcasts() {
        let (s, out) = run_src(
            "\nrecord P { x: i64 }\n\ntrait Area {\n    fn area(let self: Self) -> i64\n}\n\ntrait Big is Area {\n    fn big(let self: Self) -> bool\n}\n\nimpl Area for P {\n    fn area(let self: P) -> i64 {\n        let t: i64 = self.x\n        ret t\n    }\n}\n\nimpl Big for P {\n    fn big(let self: P) -> bool {\n        ret true\n    }\n}\n\nfn main(cap io: Io) -> Unit {\n    let p: P = P { x: 7 }\n    let d: dyn Big = dyn move p\n    let a: i64 = area(let d)\n    let s: Str = std.fmt.show[i64](let a)\n    std.io.print(cap io, let s)\n    let u: dyn Area = dyn move d\n    let b: i64 = area(let u)\n    let s2: Str = std.fmt.show[i64](let b)\n    std.io.print(cap io, let s2)\n    std.io.print(cap io, let \"end\")\n    ret ()\n}\n",
        );
        assert_eq!(
            (s, out.as_str()),
            (
                0, "7
7
end
"
            )
        );
    }

    #[test]
    fn a_task_leaves_frame_drops_to_the_frame() {
        let (s, out) = run_src(
            "record Bad { pub n: i64 }\n\
             fn f() -> Str fail Bad {\n let c: Tuple(Sender[i64], Receiver[i64]) = std.chan.Channel[i64](let 0)\n\
             var tx: Sender[i64] = c._0\n var rx: Receiver[i64] = c._1\n\
             par concurrent {\n  {\n   let r: Result[i64, Cancelled] = try std.chan.receiver.recv[i64](inout rx)\n\
             drop r\n   let a: Bad = Bad { n: 1 }\n   drop rx\n   drop tx\n   fail a\n  }\n\
             {\n   let w: Result[Unit, Cancelled] = try std.chan.sender.send[i64](inout tx, sink 5)\n\
             drop w\n   let b: Bad = Bad { n: 2 }\n   drop rx\n   drop tx\n   fail b\n  }\n }\n\
             drop rx\n drop tx\n ret \"ok\"\n}\n\
             fn main(cap io: Io) -> Unit {\n let r: Result[Str, Bad] = try f()\n\
             match r {\n  Ok { value: _ } => {\n   std.io.print(cap io, let \"ok\")\n  }\n\
             Err { error: e } => {\n   let s: Str = std.fmt.show[Bad](let e)\n   std.io.print(cap io, let s)\n  }\n }\n ret ()\n}\n",
        );
        assert_eq!((s, out.as_str()), (0, "Bad(n=1)\n"));
    }

    #[test]
    fn a_ref_after_its_arena_drop_panics() {
        let (m, d) = yan_core::parse(
            "t.yir",
            "module t\nfn main() -> Unit {\n let a: Arena = std.arena.Arena()\n\
             let r: Ref[i64] = std.arena.alloc[i64](let a, let 1)\n let x: i64 = std.arena.ref.get[i64](let r)\n\
             assert eq_i64(let x, let 1)\n drop a\n let y: i64 = std.arena.ref.get[i64](let r)\n ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let Err(Stop::Panic(p)) = run(&m.unwrap(), &mut Vec::new()) else {
            panic!("expected a panic")
        };
        assert_eq!(
            (p.kind.as_str(), p.message.as_str()),
            (
                "unreachable",
                "a `Ref` was used after its arena was dropped"
            )
        );
    }

    /// A `match` with no arm that fits panics `unreachable`, as native does (8.3).
    #[test]
    fn a_match_with_no_fitting_arm_panics_unreachable() {
        let (m, d) = yan_core::parse(
            "t.yir",
            "module t\nfn main() -> Unit {\n let x: i64 = 3\n match x {\n  1 => {\n  }\n }\n ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let Err(Stop::Panic(p)) = run(&m.unwrap(), &mut Vec::new()) else {
            panic!("expected a panic")
        };
        assert_eq!(p.kind, "unreachable");
    }

    #[test]
    fn inout_writes_back_and_closures_capture() {
        let (s, _) = run_src(
            "fn bump(inout n: i64) -> Unit {\n n = add_checked_i64(let n, let 1)\n ret ()\n}\n\
             fn main() -> Unit {\n var a: i64 = 1\n bump(inout a)\n let b: i64 = 10\n\
             let f: Fn(let i64) -> i64 = fn [let b](let x: i64) -> i64 {\n let r: i64 = add_checked_i64(let x, let b)\n ret r\n }\n\
             let r: i64 = f(let a)\n assert eq_i64(let r, let 12)\n ret ()\n}\n",
        );
        assert_eq!(s, 0);
    }

    /// A closure's `inout` capture of a `var` reaches the `var` itself: each call reads and
    /// writes it, called where it is made or passed on, and two closures made one after the
    /// other on one `var` each see the other's writes (RFC 0121 D1, D3; #4408).
    #[test]
    fn an_inout_capture_writes_the_var() {
        let add = "fn [inout t](let x: i64) -> i64 {\n let w: i64 = add_checked_i64(let t, let x)\n t = copy w\n ret w\n }";
        let src = format!(
            "fn once1(let f: Fn(let i64) -> i64) -> i64 {{\n let r: i64 = f(let 5)\n ret r\n}}\n\
             fn inner(let f: Fn(let i64) -> i64) -> i64 {{\n let r: i64 = f(let 4)\n ret r\n}}\n\
             fn outer(let f: Fn(let i64) -> i64) -> i64 {{\n let a: i64 = f(let 1)\n let b: i64 = inner(let f)\n ret b\n}}\n\
             fn main() -> Unit {{\n var t: i64 = 0\n\
             let h: Fn(let i64) -> i64 = {add}\n\
             let a: i64 = h(let 5)\n let b: i64 = once1(let h)\n let c: i64 = h(let 2)\n\
             let d: i64 = outer(let h)\n assert eq_i64(let a, let 5)\n assert eq_i64(let b, let 10)\n\
             assert eq_i64(let c, let 12)\n assert eq_i64(let d, let 17)\n assert eq_i64(let t, let 17)\n\
             let g: Fn(let i64) -> i64 = fn [inout t](let x: i64) -> i64 {{\n let w: i64 = mul_checked_i64(let t, let x)\n t = copy w\n ret w\n }}\n\
             let e: i64 = g(let 2)\n assert eq_i64(let e, let 34)\n assert eq_i64(let t, let 34)\n ret ()\n}}\n"
        );
        assert_eq!(run_src(&src), (0, String::new()));
    }

    /// A capture by reference of an `inout` parameter, of a list, through a nested closure,
    /// a closure a lazy iterator holds and a `become` all write the place; a failing call
    /// leaves it the value the body last gave it (RFC 0121 D3, R765; #4408).
    #[test]
    fn an_inout_capture_writes_back_on_every_exit() {
        let src = "record Bad { code: i64 }\n\
             fn bump(inout n: i64) -> Unit {\n let f: Fn(let i64) -> Unit = fn [inout n](let x: i64) -> Unit {\n let w: i64 = add_checked_i64(let n, let x)\n n = copy w\n ret ()\n }\n f(let 3)\n f(let 4)\n ret ()\n}\n\
             fn twice(let f: Fn(let i64) -> i64, let x: i64) -> i64 {\n let a: i64 = f(let x)\n become f(let a)\n}\n\
             fn main() -> Unit {\n var t: i64 = 1\n bump(inout t)\n assert eq_i64(let t, let 8)\n\
             var xs: List[i64] = std.list.new[i64]()\n\
             let g: Fn(let i64) -> Unit = fn [inout xs](let x: i64) -> Unit {\n std.list.append[i64](inout xs, sink x)\n ret ()\n }\n\
             g(let 7)\n g(let 8)\n let n: i64 = std.list.len[i64](let xs)\n assert eq_i64(let n, let 2)\n\
             let h: Fn(let i64) -> i64 = fn [inout t](let x: i64) -> i64 {\n\
             let k: Fn(let i64) -> i64 = fn [inout t](let y: i64) -> i64 {\n let w: i64 = add_checked_i64(let t, let y)\n t = copy w\n ret w\n }\n\
             let u: i64 = k(let x)\n let v: i64 = k(let x)\n ret v\n }\n\
             let a: i64 = h(let 1)\n let b: i64 = twice(let h, let 1)\n assert eq_i64(let a, let 10)\n\
             assert eq_i64(let b, let 36)\n assert eq_i64(let t, let 36)\n\
             var acc: i64 = 0\n\
             let m: Fn(let i64) -> i64 = fn [inout acc](let x: i64) -> i64 {\n let w: i64 = add_checked_i64(let acc, let x)\n acc = copy w\n ret w\n }\n\
             let it: Iter[i64] = std.list.iter[i64](let xs)\n let mi: Iter[i64] = std.iter.ops.map[i64, i64](sink it, let m)\n\
             let ys: List[i64] = std.iter.ops.collect[i64](let mi)\n assert eq_i64(let acc, let 15)\n\
             let f: Fn(let i64) -> i64 fail Bad = fn [inout acc](let x: i64) -> i64 fail Bad {\n acc = copy x\n let e: Bad = Bad { code: x }\n fail e\n }\n\
             let r: Result[i64, Bad] = try f(let 3)\n\
             match r {\n Ok { value: v } => {\n unreachable\n }\n Err { error: e } => {\n }\n }\n\
             assert eq_i64(let acc, let 3)\n ret ()\n}\n";
        assert_eq!(run_src(src), (0, String::new()));
    }

    #[test]
    fn panic_names_values_and_each_frame() {
        let src = "module t\nfn half(let n: i64, let d: i64) -> i64 {\n let h: i64 = floordiv_i64(let n, let d)\n ret h\n}\n\
                   fn main() -> Unit {\n let z: i64 = 0\n let y: i64 = half(let 7, let z)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty());
        let Err(Stop::Panic(p)) = run(&m.unwrap(), &mut Vec::new()) else {
            panic!("expected a panic")
        };
        assert_eq!(
            p.render("t.yir"),
            "panic(div_zero): floor division of 7 by zero\n  at half t.yir:3:2\n  at main t.yir:8:2"
        );
    }

    /// An extern call neither backend can make yet says why (practice 13), not "call of `x`".
    #[test]
    fn an_extern_call_that_cannot_cross_names_its_reason() {
        let src = "module t\nunsafe extern \"C\" lib c link \"c\" {\n    unsafe fn fill(xs: MutView[Ptr[Unit]]) -> CStr\n}\n\
                   fn main(cap c: C) -> Unit {\n unsafe {\n var ps: List[Ptr[Unit]] = std.list.new[Ptr[Unit]]()\n let r: CStr = fill(cap c, inout ps)\n }\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let Err(Stop::Unsupported(w)) = run(&m.unwrap(), &mut Vec::new()) else {
            panic!("expected a refusal")
        };
        assert_eq!(w, "a `CStr` result, in the call of `fill`");
    }

    /// The views of an extern call cross as C arrays and its bound count as their common length;
    /// a `MutView` comes back written (12.5, #2191 D1).
    const VIEWS: &str = "module t\nunsafe extern \"C\" lib c link \"c\" {\n\
         \x20   unsafe fn memcpy(dst: MutView[u8], src: View[u8], n: u64 = len(dst, src)) -> Ptr[Unit]\n\
         \x20   unsafe fn strnlen(s: View[u8], n: u64 = len(s)) -> u64\n}\n\
         fn main(cap io: Io, cap c: C) -> Unit {\n unsafe {\n\
         var dst: List[u8] = std.list.new[u8]()\n std.list.append[u8](inout dst, sink 0)\n\
         std.list.append[u8](inout dst, sink 0)\n\
         var src: List[u8] = std.list.new[u8]()\n std.list.append[u8](inout src, sink 97)\n\
         SECOND\
         let from: View[u8] = std.list.view[u8](let src)\n\
         let into: MutView[u8] = std.list.mut_view[u8](inout dst)\n\
         let p: Ptr[Unit] = memcpy(cap c, let into, let from)\n\
         let s: Str = std.fmt.show[List[u8]](let dst)\n std.io.print(cap io, let s)\n\
         let all: View[u8] = std.list.view[u8](let dst)\n\
         let k: u64 = strnlen(cap c, let all)\n let t: Str = std.fmt.show[u64](let k)\n\
         std.io.print(cap io, let t)\n }\n ret ()\n}\n";

    #[test]
    fn a_view_crosses_with_its_bound_count() {
        let src = VIEWS.replace("SECOND", "std.list.append[u8](inout src, sink 0)\n");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let mut out = Vec::new();
        assert_eq!(run(&m.unwrap(), &mut out).ok(), Some(0));
        assert_eq!(String::from_utf8(out).unwrap(), "[97, 0]\n1\n");
    }

    /// Views bound to one count with different lengths panic before C runs.
    #[test]
    fn unequal_bound_views_panic_before_the_call() {
        let src = VIEWS.replace("SECOND", "");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let mut out = Vec::new();
        let Err(Stop::Panic(p)) = run(&m.unwrap(), &mut out) else {
            panic!("expected a panic")
        };
        assert_eq!(p.kind, "contract");
        assert!(out.is_empty());
    }

    #[test]
    fn a_pulled_frame_names_its_own_file_and_line() {
        let at = |line| Span {
            line,
            col: 3,
            end_line: line,
            end_col: 4,
        };
        let p = Panic {
            kind: "assert".into(),
            message: "line 2".into(),
            trace: vec![
                Frame {
                    item: "gen.boom".into(),
                    at: at(yan_diag::PULLED + 2),
                },
                Frame {
                    item: "main".into(),
                    at: at(5),
                },
            ],
            fields: Vec::new(),
        };
        let file_of = |item: &str| item.starts_with("gen.").then(|| "src/gen.yn".to_owned());
        assert_eq!(
            p.render_in("src/main.yag", &file_of),
            "panic(assert): line 2\n  at gen.boom src/gen.yn:2:3\n  at main src/main.yag:5:3"
        );
    }

    #[test]
    fn overflow_and_div_zero_carry_operands() {
        let panic_of = |body: &str| {
            let (m, d) = yan_core::parse("t.yir", &format!("module t\n{body}"));
            assert!(d.is_empty());
            let Err(Stop::Panic(p)) = run(&m.unwrap(), &mut Vec::new()) else {
                panic!("expected a panic")
            };
            p.fields
        };
        let own = |v: Vec<(&str, Operand)>| -> Vec<(String, Operand)> {
            v.into_iter().map(|(n, o)| (n.to_owned(), o)).collect()
        };
        let ops = |f: &str| {
            format!(
                "fn main() -> Unit {{\n let a: i8 = 100\n let b: i8 = 100\n let r: i8 = {f}(let a, let b)\n ret ()\n}}\n"
            )
        };
        assert_eq!(
            panic_of(&ops("add_checked_i8")),
            own(vec![
                ("type", Operand::Type("i8".into())),
                ("left", Operand::Int(100)),
                ("right", Operand::Int(100)),
            ])
        );
        let div = "fn main() -> Unit {\n let a: i64 = 7\n let b: i64 = 0\n let r: i64 = floordiv_i64(let a, let b)\n ret ()\n}\n";
        assert_eq!(
            panic_of(div),
            own(vec![
                ("dividend", Operand::Int(7)),
                ("divisor", Operand::Int(0))
            ])
        );
    }

    #[test]
    fn failed_ensures_panics_with_contract() {
        let run_src = |ens: &str| {
            let src = format!(
                "module t\nfn f() -> i64 {ens} {{\n ret 1\n}}\nfn main() -> Unit {{\n let x: i64 = f()\n ret ()\n}}\n"
            );
            let (m, d) = yan_core::parse("t.yir", &src);
            assert!(d.is_empty());
            run(&m.unwrap(), &mut Vec::new())
        };
        let Err(Stop::Panic(p)) = run_src("ensures le_i64(let out, let 0)") else {
            panic!("expected a panic")
        };
        assert_eq!(p.fields[0], ("clause".to_owned(), Operand::Int(0)));
        assert!(run_src("ensures ge_i64(let out, let 0)").is_ok());
    }

    /// Loop and measure clauses number after `requires` and `ensures` (RFC 0195 D2).
    #[test]
    fn loop_and_measure_clauses_number_after_requires_and_ensures() {
        let clause = |ens: &str, dec: &str, lim: i64, top: i64| {
            let src = format!(
                "module t\nfn f(let n: i64) -> i64 requires ge_i64(let n, let 0) ensures {ens} decreases {dec} {{\n\
                 var i: i64 = 0\n loop 'l invariant le_i64(let i, let {lim}) decreases sub_checked_i64(let {top}, let i) {{\n\
                 let done: bool = ge_i64(let i, let 3)\n if done {{\n break 'l\n }}\n\
                 i = add_checked_i64(let i, let 1)\n }}\n ret n\n}}\n\
                 fn main() -> Unit {{\n let x: i64 = f(let 3)\n ret ()\n}}\n"
            );
            let (m, d) = yan_core::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            match run(&m.unwrap(), &mut Vec::new()) {
                Ok(_) => None,
                Err(Stop::Panic(p)) => Some(p.fields[0].1.clone()),
                Err(e) => panic!("{e:?}"),
            }
        };
        let ok = "ge_i64(let out, let 0)";
        assert_eq!(clause(ok, "n", 3, 5), None);
        let at = |c: i128| Some(Operand::Int(c));
        assert_eq!(clause("lt_i64(let out, let 0)", "n", 3, 5), at(1));
        assert_eq!(clause(ok, "sub_checked_i64(let n, let 9)", 3, 5), at(2));
        assert_eq!(clause(ok, "n", 1, 5), at(3));
        assert_eq!(clause(ok, "n", 3, 2), at(4));
    }

    /// The postcondition's `out` is not the parameter named `out`: the sender is still dropped
    /// after the check, so its channel closes.
    #[test]
    fn ensures_out_leaves_a_parameter_named_out_to_its_cleanup() {
        let (s, out) = run_src(
            "fn close(sink out: Sender[i64]) -> Unit ensures true {\n drop out\n ret ()\n}\n\
             fn main(cap io: Io) -> Unit {\n\
             let c: Tuple(Sender[i64], Receiver[i64]) = std.chan.Channel[i64](let 1)\n\
             var tx: Sender[i64] = c._0\n var rx: Receiver[i64] = c._1\n close(sink tx)\n\
             let r: Result[TryRecv[i64], Cancelled] = try std.chan.receiver.try_recv[i64](inout rx)\n\
             let s: Str = std.fmt.show[Result[TryRecv[i64], Cancelled]](let r)\n\
             std.io.print(cap io, let s)\n drop rx\n ret ()\n}\n",
        );
        assert_eq!((s, out.as_str()), (0, "Ok(value=Closed())\n"));
    }

    #[test]
    fn ensures_reads_entry_value_of_inout_parameter() {
        let run_src = |ens: &str| {
            let src = format!(
                "module t\nfn f(inout n: i64) -> Unit {ens} {{\n n = add_checked_i64(let n, let 1)\n ret ()\n}}\nfn main() -> Unit {{\n var x: i64 = 5\n f(inout x)\n ret ()\n}}\n"
            );
            let (m, d) = yan_core::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            run(&m.unwrap(), &mut Vec::new())
        };
        let r = run_src("ensures gt_i64(let n, let old_n)");
        assert!(r.is_ok(), "{:?}", r.err().map(|e| format!("{e:?}")));
        assert!(run_src("ensures le_i64(let n, let old_n)").is_err());
    }

    #[test]
    fn an_assert_payload_leaves_out_a_side_that_is_no_number() {
        // R796: native code leaves out a text side; the interpreter does too (#4085).
        let src = "module t\nfn main() -> Unit {\n let s: Str = \"a\"\n let n: i64 = 2\n\
                   let c: bool = std.cmp.eq[Str](let s, let \"b\")\n assert c\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let Err(Stop::Panic(p)) = run(&m.unwrap(), &mut Vec::new()) else {
            panic!("expected a panic")
        };
        assert_eq!(p.kind, "assert");
        assert!(p.fields.is_empty(), "{:?}", p.fields);
    }

    #[test]
    fn contract_and_dict_key_panics_carry_operands() {
        let fields = |body: &str| {
            let (m, d) = yan_core::parse("t.yir", &format!("module t\n{body}"));
            assert!(d.is_empty());
            let Err(Stop::Panic(p)) = run(&m.unwrap(), &mut Vec::new()) else {
                panic!("expected a panic")
            };
            p.fields
        };
        let c = fields(
            "fn f(let n: i64, let t: Text) -> Unit requires gt_i64(let n, let 5) {\n ret ()\n}\n\
             fn main() -> Unit {\n f(let 3, let \"a\")\n ret ()\n}\n",
        );
        let names: Vec<_> = c.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["clause", "item", "n"]);
        assert_eq!(c[0].1, Operand::Int(0));
        assert_eq!(c[2].1, Operand::Int(3));
        let a = fields(
            "fn main() -> Unit {\n let n: i64 = 3\n let m: i64 = 4\n let t: Text = \"a\"\n\
             let c: Bool = gt_i64(let n, let m)\n assert c\n ret ()\n}\n",
        );
        let names: Vec<_> = a.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["left", "right", "n", "m"]);
        let k = missing_key(&Value::Int(7), "i64");
        assert_eq!(k[1], ("key_type", Operand::Type("i64".into())));
        assert_eq!(k, missing_key(&Value::Int(7), "i64"));
        assert_ne!(k[0].1, missing_key(&Value::Int(8), "i64")[0].1);
        // Native code builds the same bytes with `yan_rt::keyhash::Enc`.
        let mut e = yan_rt::keyhash::Enc::new();
        e.seq(2);
        e.int(1);
        e.text("a");
        let t = missing_key(
            &Value::Tuple(vec![Value::Int(1), Value::Str("a".into())]),
            "Tuple(i64, Str)",
        );
        assert_eq!(t[0].1, Operand::Int(i128::from(e.hash())));
        let big = |n: &str| missing_key(&Value::BigInt(n.parse().unwrap()), "BigInt");
        assert_ne!(big("1")[0].1, big("2")[0].1);
        assert_eq!(big("1")[1].1, Operand::Type("BigInt".into()));
        let l = |n| missing_key(&Value::List(vec![Value::Int(n)]), "List[i64]");
        assert_ne!(l(1)[0].1, l(2)[0].1);
        assert_eq!(l(1)[1].1, Operand::Type("List[i64]".into()));
        let sum = |v| {
            missing_key(
                &Value::Data {
                    name: v,
                    fields: vec![],
                },
                "S",
            )
        };
        assert_ne!(sum("A".into())[0].1, sum("B".into())[0].1);
        let p = |n| missing_key(&Value::Period([0, 0, 0, n]), "Period");
        assert_ne!(p(1)[0].1, p(2)[0].1);
    }

    #[test]
    fn deadline_cuts_a_sleep_short_with_timeout() {
        let (s, out) = run_src(
            "record Cancelled {}\nrecord Timeout {}\n\
             fn slow(cap io: Io, cap time: Time) -> Unit fail Timeout {\n\
             let t1: MonoInstant = std.time.monotonic(cap time)\n\
             let t2: Duration = std.time.duration.of.millis(let 50)\n\
             let t3: MonoInstant = std.time.mono.add(let t1, let t2)\n\
             deadline t3 {\n\
             let d1: Duration = std.time.duration.of.millis(let 10)\n\
             std.time.sleep(cap time, let d1)?\n\
             std.io.print(cap io, let \"a\")\n\
             let d2: Duration = std.time.duration.of.millis(let 200)\n\
             std.time.sleep(cap time, let d2)?\n\
             std.io.print(cap io, let \"b\")\n\
             }\n ret ()\n}\n\
             fn main(cap io: Io, cap time: Time) -> Unit {\n\
             let r: Result[Unit, Timeout] = try slow(cap io, cap time)\n\
             std.io.print(cap io, let \"end\")\n ret ()\n}\n",
        );
        assert_eq!((s, out.as_str()), (0, "a\nend\n"));
    }

    #[test]
    fn failure_out_of_main_exits_1() {
        let (s, _) = run_src(
            "record E { c: i64 }\nfn main() -> Unit fail E {\n let e: E = E { c: 1 }\n fail e\n}\n",
        );
        assert_eq!(s, EXIT_FAILURE);
    }

    #[test]
    fn run_reporting_shows_the_failure_of_main() {
        let src = "module t\nrecord E { c: i64 }\nfn main() -> Unit fail E {\n let e: E = E { c: 1 }\n fail e\n}\n";
        let (m, _) = yan_core::parse("t.yir", src);
        let (s, shown) = run_reporting(&m.unwrap(), &mut Vec::new(), Vec::new()).expect("runs");
        assert_eq!(
            (s, shown.is_some_and(|t| t.contains("c"))),
            (EXIT_FAILURE, true)
        );
    }

    #[test]
    fn floor_semantics() {
        let i = |op, a, b| match intrinsic(op, &[Value::Int(a), Value::Int(b)]) {
            Some(Ok(Value::Int(v))) => v,
            other => panic!("{other:?}"),
        };
        assert_eq!(i("floordiv_i64", -7, 2), -4);
        assert_eq!(i("floordiv_i64", 7, -2), -4);
        assert_eq!(i("floordiv_i64", -7, -2), 3);
        assert_eq!(i("mod_i64", -7, 3), 2);
        assert_eq!(i("mod_i64", 7, -3), -2);
        assert!(matches!(
            intrinsic(
                "floordiv_i64",
                &[Value::Int(i64::MIN.into()), Value::Int(-1)]
            ),
            Some(Err(_))
        ));
        assert!(matches!(
            intrinsic("add_checked_u8", &[Value::Int(255), Value::Int(1)]),
            Some(Err(_))
        ));
    }

    #[test]
    fn loops_and_labels() {
        let (s, out) = run_src(
            "fn main(cap io: Io) -> Unit {\n var i: i64 = 0\n loop 'l {\n i = add_checked_i64(let i, let 1)\n\
             let done: bool = ge_i64(let i, let 3)\n if done { break 'l }\n std.io.print(cap io, let \"x\")\n }\n ret ()\n}\n",
        );
        assert_eq!((s, out.as_str()), (0, "x\nx\n"));
    }

    #[test]
    fn join_point_returns_past_the_jumping_statement() {
        let (s, out) = run_src(
            "fn main(cap io: Io) -> Unit {\n var n: i64 = 0\n\
             jp k(let m: i64) { n = add_checked_i64(let n, let m) }\n\
             loop 'l {\n n = add_checked_i64(let n, let 1)\n let big: bool = gt_i64(let n, let 2)\n\
             if big { jump k(10) }\n }\n\
             assert eq_i64(let n, let 13)\n std.io.print(cap io, let \"done\")\n ret ()\n}\n",
        );
        assert_eq!((s, out.as_str()), (0, "done\n"));
    }
    /// A closure that fails while std calls it fails that std call with its failure, which
    /// propagates like any other (4.6, R1173, #2032): `sorted` and `list.sort` with `key=`,
    /// and a sort that fails leaves its `inout` list as it was.
    #[test]
    fn a_failing_key_fails_the_sort_that_called_it() {
        let (s, out) = run_src(
            r#"
record Bad { code: i64 }

fn check(let x: i64) -> i64 fail Bad {
    let b: bool = lt_i64(let x, let 0)
    if b {
        let e: Bad = Bad { code: x }
        fail e
    }
    ret x
}

fn sorted_by_check(let xs: List[i64]) -> List[i64] fail Bad {
    let i: Iter[i64] = std.list.iter[i64](let xs)
    let k: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {
        let c: i64 = check(let v)?
        ret c
    }
    let o: Option[Fn(let i64) -> i64] = Some { value: k }
    let r: List[i64] = std.prelude.sorted[i64, i64](let i, let o, let false)
    ret r
}

fn sort_by_check(inout ys: List[i64]) -> Unit fail Bad {
    let k: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {
        let c: i64 = check(let v)?
        ret c
    }
    let o: Option[Fn(let i64) -> i64] = Some { value: k }
    std.list.sort[i64, i64](inout ys, let o, let false)
    ret ()
}

pub fn main(cap io: Io) -> Unit {
    var a: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout a, sink 3)
    std.list.append[i64](inout a, sink 1)
    std.list.append[i64](inout a, sink 2)
    let r1: Result[List[i64], Bad] = try sorted_by_check(let a)
    let s1: Str = std.fmt.show[Result[List[i64], Bad]](let r1)
    std.io.print(cap io, let s1)
    std.list.append[i64](inout a, sink -4)
    let r2: Result[List[i64], Bad] = try sorted_by_check(let a)
    let s2: Str = std.fmt.show[Result[List[i64], Bad]](let r2)
    std.io.print(cap io, let s2)
    let r3: Result[Unit, Bad] = try sort_by_check(inout a)
    let s3: Str = std.fmt.show[Result[Unit, Bad]](let r3)
    std.io.print(cap io, let s3)
    let s4: Str = std.fmt.show[List[i64]](let a)
    std.io.print(cap io, let s4)
    ret ()
}
"#,
        );
        assert_eq!(
            (s, out.as_str()),
            (
                0,
                "Ok(value=[1, 2, 3])\nErr(error=Bad(code=-4))\nErr(error=Bad(code=-4))\n\
                 [3, 1, 2, -4]\n"
            )
        );
    }

    /// The same through std.iter: an eager consumer (`fold`), a lazy adapter drained by
    /// `collect`, and one pulled by a `for` loop (4.6, #2032).
    #[test]
    fn a_failing_closure_fails_the_iter_call_that_pulled_it() {
        let (s, out) = run_src(
            r#"
record Bad { code: i64 }

fn check(let x: i64) -> i64 fail Bad {
    let b: bool = lt_i64(let x, let 0)
    if b {
        let e: Bad = Bad { code: x }
        fail e
    }
    ret x
}

fn mapped(let xs: List[i64]) -> List[i64] fail Bad {
    let i: Iter[i64] = std.list.iter[i64](let xs)
    let f: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {
        let c: i64 = check(let v)?
        ret c
    }
    let m: Iter[i64] = std.iter.ops.map[i64, i64](sink i, let f)
    let r: List[i64] = std.iter.ops.collect[i64](let m)
    ret r
}

fn folded(let xs: List[i64]) -> i64 fail Bad {
    let i: Iter[i64] = std.list.iter[i64](let xs)
    let f: Fn(let i64, let i64) -> i64 = fn [](let a: i64, let v: i64) -> i64 {
        let c: i64 = check(let v)?
        let s: i64 = add_checked_i64(let a, let c)
        ret s
    }
    let r: i64 = std.iter.ops.fold[i64, i64](let i, let 0, let f)
    ret r
}

fn looped(let xs: List[i64]) -> i64 fail Bad {
    var t: i64 = 0
    let i: Iter[i64] = std.list.iter[i64](let xs)
    let f: Fn(let i64) -> bool = fn [](let v: i64) -> bool {
        let c: i64 = check(let v)?
        let g: bool = gt_i64(let c, let 1)
        ret g
    }
    let k: Iter[i64] = std.iter.ops.filter[i64](sink i, let f)
    loop 'l {
        let d: bool = std.iter.ops.done[i64](let k)
        if d {
            break 'l
        }
        let y: i64 = std.iter.ops.current[i64](let k)
        t = add_checked_i64(let t, let y)
    }
    ret t
}

fn show_all(cap io: Io, let xs: List[i64]) -> Unit {
    let r1: Result[List[i64], Bad] = try mapped(let xs)
    let s1: Str = std.fmt.show[Result[List[i64], Bad]](let r1)
    std.io.print(cap io, let s1)
    let r2: Result[i64, Bad] = try folded(let xs)
    let s2: Str = std.fmt.show[Result[i64, Bad]](let r2)
    std.io.print(cap io, let s2)
    let r3: Result[i64, Bad] = try looped(let xs)
    let s3: Str = std.fmt.show[Result[i64, Bad]](let r3)
    std.io.print(cap io, let s3)
    ret ()
}

pub fn main(cap io: Io) -> Unit {
    var a: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout a, sink 1)
    std.list.append[i64](inout a, sink 2)
    std.list.append[i64](inout a, sink 3)
    show_all(cap io, let a)
    std.list.append[i64](inout a, sink -5)
    show_all(cap io, let a)
    ret ()
}
"#,
        );
        assert_eq!(
            (s, out.as_str()),
            (
                0,
                "Ok(value=[1, 2, 3])\nOk(value=6)\nOk(value=5)\n\
                 Err(error=Bad(code=-5))\nErr(error=Bad(code=-5))\nErr(error=Bad(code=-5))\n"
            )
        );
    }

    /// A failing `Once.get_or_init` initializer fails the call and leaves the cell unset, so a
    /// later initializer still runs (4.6, 6.3, #2032).
    #[test]
    fn a_failing_initializer_leaves_the_once_unset() {
        let (s, out) = run_src(
            r#"
record Bad { code: i64 }

fn check(let x: i64) -> i64 fail Bad {
    let b: bool = lt_i64(let x, let 0)
    if b {
        let e: Bad = Bad { code: x }
        fail e
    }
    ret x
}

fn init(let o: Once[i64], let x: i64) -> i64 fail Bad {
    let f: Fn() -> i64 = fn [let x]() -> i64 {
        let c: i64 = check(let x)?
        ret c
    }
    let r: i64 = std.sync.once.get_or_init[i64](let o, let f)
    ret r
}

pub fn main(cap io: Io) -> Unit {
    let o: Once[i64] = std.sync.once.Once[i64]()
    let r1: Result[i64, Bad] = try init(let o, let -5)
    let s1: Str = std.fmt.show[Result[i64, Bad]](let r1)
    std.io.print(cap io, let s1)
    let g: Option[i64] = std.sync.once.get[i64](let o)
    let s2: Str = std.fmt.show[Option[i64]](let g)
    std.io.print(cap io, let s2)
    let r3: Result[i64, Bad] = try init(let o, let 7)
    let s3: Str = std.fmt.show[Result[i64, Bad]](let r3)
    std.io.print(cap io, let s3)
    ret ()
}
"#,
        );
        assert_eq!(
            (s, out.as_str()),
            (0, "Err(error=Bad(code=-5))\nNone\nOk(value=7)\n")
        );
    }
}
