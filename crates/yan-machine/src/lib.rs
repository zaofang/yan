//! The checked machine of 6.1 (D1 of the `run --ub` design): executes `yan-mir` over abstract
//! bytes. Locals are scalars; memory is allocations of `Uninit | Init` bytes; a pointer is its
//! address. Layouts and drops come from MIR, as for native code. With `ub` set, an access to a
//! dead allocation is `ub(2)`, one outside every allocation is `ub(3)`, a word access at an address that is not a multiple of 8 is `ub(4)` and a `bool` read from a
//! word other than 0 or 1 is `ub(6)`, a capability read from memory is `ub(9)`, a block freed twice is `ub(8)`, a write to a `Str` literal is `ub(7)` (6.7 items; D3 of the design). Without it an access outside
//! any allocation is a fault, everything else behaves as native code does. Bounds are judged by
//! the accessed address, not by a poison bit on the pointer value (D4), so a pointer that left
//! its allocation and came back is not caught.
//! Whatever MIR construct or runtime function it does not model is reported, never approximated.
//! Tasks, supervisors and clusters are yan-rt's own thread-local state, so the machine makes the
//! scheduling decisions native code makes; a run owns its thread.

mod abort;
mod allocator;
mod budget;
mod cov;
mod ffi;
mod heap;
mod host;
mod lazy;
mod mem;
mod ops;
mod race;
mod rt;
mod tb;

use mem::{Byte, Memory, Prov};
use race::{Kind, Race};
use std::cell::RefCell;
use std::collections::HashMap;
use yan_core::target::Target;
use yan_mir::{
    ArmEvent, AtomicOp, BlockId, Cell, Func, FuncId, Inst, Loc, Local, MemOrder, Operand, Program,
    PtrOp, Term, Ty,
};

/// Why a run stopped before `main` returned.
#[derive(Debug)]
pub enum Stop {
    /// A panic of 8.3, with the message `yan_rt::panic_text` gives its site and its named
    /// operand fields (R796), as native code sets them.
    Panic {
        kind: &'static str,
        message: String,
        fields: Vec<(String, yan_rt::abi::PanicOperand)>,
    },
    /// `main` failed: the message for stderr and the exit status.
    Fail(String, i64),
    /// The program's `abort` handler ended (17.1): the exit status.
    Halted(i32),
    Unsupported(String),
    Fault(String),
    /// A 6.7 item violated under `--ub`.
    Ub(u8, String),
    /// A property test case was discarded: its `assume` failed, or its drawing overran (R301).
    Discarded,
    /// The run went past a budget of its [`yan_rt::limits::Limits`], named as the interpreter
    /// names it: `depth`, `steps`, `heap` or `time` (R309).
    Limit(&'static str),
}

impl Stop {
    /// A panic raised at site `key` (a kind of 8.3 or a site of `yan_rt::panic_text`).
    pub fn panic(key: &str) -> Stop {
        Stop::panic_fields(key, &[])
    }

    /// A panic raised at site `key` with operand `fields` (R796), which its message may name.
    pub fn panic_fields(key: &str, fields: &[(&str, yan_rt::abi::PanicOperand)]) -> Stop {
        let (kind, message) = yan_rt::panic_text::describe(key, fields);
        Stop::panic_with(kind, message).with_fields(fields)
    }

    /// A panic of `kind` with `message`, for a site whose message carries values.
    pub fn panic_with(kind: &'static str, message: String) -> Stop {
        Stop::Panic {
            kind,
            message,
            fields: Vec::new(),
        }
    }

    /// This panic with operand `fields` (R796); any other stop unchanged.
    pub fn with_fields(mut self, fields: &[(&str, yan_rt::abi::PanicOperand)]) -> Stop {
        if let Stop::Panic { fields: f, .. } = &mut self {
            *f = (fields.iter())
                .map(|(n, v)| ((*n).to_owned(), v.clone()))
                .collect();
        }
        self
    }
}

pub fn unsupported<T>(what: impl Into<String>) -> Result<T, Stop> {
    Err(Stop::Unsupported(what.into()))
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Val {
    I(i128),
    /// A `Ptr`: its address and its provenance (6.6). An address with no provenance known to the
    /// machine, such as a runtime handle or a pointer from C, is an `I`.
    P(u64, Prov),
    F(f64),
    B(bool),
    U,
}

impl Val {
    pub fn int(self) -> i128 {
        match self {
            Val::I(i) => i,
            Val::P(a, _) => a.into(),
            Val::B(b) => i128::from(b),
            Val::F(_) | Val::U => 0,
        }
    }
    pub fn addr(self) -> u64 {
        self.int() as u64
    }
    pub fn float(self) -> f64 {
        match self {
            Val::F(f) => f,
            _ => 0.0,
        }
    }
    pub fn truth(self) -> bool {
        self.int() != 0
    }
}

/// Function code addresses are tagged so they never alias a data address.
pub(crate) const FUNC_TAG: i128 = 1 << 62;

struct Frame {
    locals: Vec<Val>,
    /// Address-taken locals live in memory: their allocation base and cell.
    pinned: HashMap<Local, (u64, Cell)>,
    /// `par` regions open when the frame began; any still open when it leaves are joined.
    regions: usize,
    /// Locals whose value moved out, with the move's block and instruction (under `--ub`).
    moved: HashMap<Local, (BlockId, usize)>,
    /// The block and instruction being run.
    at: (BlockId, usize),
    /// Protected tags this frame retagged, released when it leaves (6.6).
    protected: Vec<(usize, tb::Tag)>,
    /// Tells this frame's bindings from those of every other frame (`frozen`).
    id: u64,
}

pub struct Machine<'p> {
    prog: &'p Program,
    ub: bool,
    mem: Memory,
    strs: Vec<Option<u64>>,
    allocators: allocator::Allocators,
    /// The handlers of `alloc` that the program bound (RFC 0249).
    heap: heap::Handlers,
    /// The `abort` handler of the program: its C entry and its closure.
    abort: Option<(FuncId, Val)>,
    channels: std::collections::HashSet<u64>,
    pub(crate) lists: HashMap<u64, rt::List>,
    pub(crate) maps: HashMap<u64, rt::Map>,
    /// `bytes` and `bytearray` contents by handle block; handles stay valid as they grow.
    bytes: HashMap<u64, Vec<u8>>,
    /// The bytes of each `bytes` block that a pointer reaches, in memory.
    bytes_data: HashMap<u64, u64>,
    /// The allocations whose provenance the program exposed (6.6, PNVI-ae-udi).
    exposed: std::collections::HashSet<usize>,
    /// `arena` handle blocks to the slot blocks they own, each with its drop thunk or 0.
    arenas: HashMap<u64, Vec<(u64, i128)>>,
    /// Closure environment blocks to their drop and copy thunks (`closure_alloc`), each or 0.
    closure_thunks: HashMap<u64, (i128, i128)>,
    scratch: Option<u64>,
    /// The block of each top-level `Lazy` item asked for, by index (`lazy`).
    lazy_slots: HashMap<i128, u64>,
    civil_out: Vec<i64>,
    /// `fake_fs` file systems by handler minus one; handler 0 is the real one.
    fs_reason: String,
    race: RefCell<Race>,
    /// Where each moved-from word of memory was moved, by address (under `--ub`).
    move_sites: HashMap<u64, String>,
    /// Tree Borrows trees by allocation, made at the first retag or tagged access (item 5).
    trees: RefCell<HashMap<usize, tb::Tree>>,
    /// Per calling frame, the tags in its locals and arguments; roots of the tag GC.
    held: Vec<Vec<u64>>,
    /// How many bytes the trees may take before the next collection.
    gc_at: usize,
    /// The element blocks of the lists `let` bindings own, by address, each with its binding: the
    /// frame and the binding's first local (under `--ub`). A write to one is `ub(7)`.
    frozen: HashMap<u64, (u64, Local)>,
    /// Frames entered so far.
    frames: u64,
    /// The 4-byte words an atomic instruction accessed (under `--ub`), for `ub(15)`.
    atomic_words: std::collections::HashSet<u64>,
    /// What `print` wrote, when the run's standard output is captured (a test under
    /// `yan test --ub`); otherwise `print` writes to the process's standard output.
    pub(crate) out: Option<Vec<u8>>,
    /// The property test case the run is, which `prop_choice`, `target` and `assume` reach.
    pub(crate) case: Option<&'p mut (dyn Case + 'p)>,
    /// The property test the case is a run of: its function, whose run `cover` records and
    /// whose entry the budget meters as the interpreter's (`budget`).
    pub(crate) test: Option<FuncId>,
    /// Where the case's edge coverage goes, under `yan test --fuzz NAME --ub` (R303).
    pub(crate) cover: Option<&'p mut yan_rt::cov::Trace>,
    /// Whether the test's own run is running, from its entry to its return.
    pub(crate) in_test: bool,
    /// The run's budget, for a test under `yan test --ub` (R309).
    pub(crate) budget: Option<budget::Budget<'p>>,
    /// The jumps of each function that end a turn of a loop, once it has run under a budget.
    backs: Vec<Option<budget::Edges>>,
    /// Whether the program starts at the wrapper of a `main` that can fail.
    wrapped: bool,
    /// What the open plain `par` blocks hold, by the call depth that opened each, in a context
    /// per running `par concurrent` task (R1515).
    holds: yan_rt::held::Chain,
    /// The call depth: frames running, the entry's included.
    calls: usize,
    /// The open `par concurrent` blocks, innermost last, with the call depth that began each.
    blocks: Vec<(u64, usize)>,
    /// What C calls reach, when they are made for real (`host`).
    host: Option<host::Host>,
    /// Whether a C call has run, so an address outside the machine's memory may be C's.
    called_c: bool,
}

/// The host of one property test case on the machine (#4092): what the derived generators'
/// `prop_choice` reads, and where the case's `target` and `assume` go. A program lowered by
/// `yan_mir::lower_property_case` calls it.
pub trait Case {
    /// `prop_choice(kind, bound)`: the case's next choice (`yan_core::arbitrary::kind`).
    fn choice(&mut self, kind: u64, bound: u64) -> Result<u64, Stop>;
    /// `target(score)`.
    fn target(&mut self, score: f64) -> Result<(), Stop>;
    /// `assume(holds)`; [`Stop::Discarded`] ends a case whose assumption fails.
    fn assume(&mut self, holds: bool) -> Result<(), Stop>;
}

/// An allocation still live when `main` returned (the leak report of 6.9; leaks are not UB).
pub struct Leak {
    pub size: usize,
    /// The function that was running when it was allocated.
    pub site: String,
}

/// Runs `main`; on return, the allocations still live, string literals and runtime-owned blocks
/// aside.
pub fn run(prog: &Program, ub: bool) -> Result<Vec<Leak>, Stop> {
    run_seeded(prog, ub, 0)
}

/// [`run`] with the seed of the run's nondeterministic choices (R1104).
pub fn run_seeded(prog: &Program, ub: bool, seed: u64) -> Result<Vec<Leak>, Stop> {
    run_with(prog, ub, seed, None).0
}

/// [`run`] for `yan run` of a program that needs the machine's memory: its C calls are made for
/// real, as the interpreter makes them (RFC 0237). `leave` ends the process when the run stops in
/// a function that C called.
pub fn run_hosted(prog: &Program, leave: fn(Stop) -> !) -> Result<Vec<Leak>, Stop> {
    let mut m = Machine::new(prog, false, 0, None);
    m.host = Target::current().is_host().then(|| host::Host::new(leave));
    m.run_main()
}

/// [`run_seeded`] with `print` writing to a buffer instead of standard output, which comes back
/// with the result, and the run spending `limits` (R309): the run of one test under
/// `yan test --ub` (6.7).
pub fn run_captured(
    prog: &Program,
    ub: bool,
    seed: u64,
    limits: &mut yan_rt::limits::Limits,
) -> (Result<Vec<Leak>, Stop>, Vec<u8>) {
    let mut m = Machine::new(prog, ub, seed, Some(Vec::new()));
    m.budget = Some(budget::Budget::new(limits));
    let r = m.run_main();
    (r, m.out.take().unwrap_or_default())
}

/// [`run_captured`] under `--ub` for one case of property test `test`, `prop_choice`, `target`
/// and `assume` reaching `case` (#4092); with `cover`, that trace is emptied and gets the edge
/// coverage of the test's own run (R303). The case spends `limits` as the interpreter's case
/// does: one step for the case, then the draws' and the test's (`budget`).
pub fn run_case<'p>(
    prog: &'p Program,
    seed: u64,
    test: FuncId,
    case: &'p mut (dyn Case + 'p),
    cover: Option<&'p mut yan_rt::cov::Trace>,
    limits: &'p mut yan_rt::limits::Limits,
) -> (Result<Vec<Leak>, Stop>, Vec<u8>) {
    let mut m = Machine::new(prog, true, seed, Some(Vec::new()));
    m.case = Some(case);
    m.test = Some(test);
    m.budget = Some(budget::Budget::new(limits));
    let mut cover = cover;
    if let Some(t) = &mut cover {
        t.clear();
    }
    m.cover = cover;
    let r = m.charge().and_then(|()| m.run_main());
    (r, m.out.take().unwrap_or_default())
}

fn run_with(
    prog: &Program,
    ub: bool,
    seed: u64,
    out: Option<Vec<u8>>,
) -> (Result<Vec<Leak>, Stop>, Option<Vec<u8>>) {
    let mut m = Machine::new(prog, ub, seed, out);
    let r = m.run_main();
    (r, m.out.take())
}

impl<'p> Machine<'p> {
    fn new(prog: &'p Program, ub: bool, seed: u64, out: Option<Vec<u8>>) -> Self {
        Self {
            prog,
            ub,
            mem: Memory::new(),
            strs: vec![None; prog.strings.len()],
            allocators: Default::default(),
            heap: Default::default(),
            abort: None,
            channels: Default::default(),
            lists: HashMap::new(),
            maps: HashMap::new(),
            bytes: HashMap::new(),
            bytes_data: HashMap::new(),
            exposed: Default::default(),
            arenas: HashMap::new(),
            closure_thunks: HashMap::new(),
            scratch: None,
            civil_out: Vec::new(),
            lazy_slots: HashMap::new(),
            fs_reason: String::new(),
            race: RefCell::new(Race::seeded(seed)),
            move_sites: HashMap::new(),
            trees: RefCell::new(HashMap::new()),
            held: Vec::new(),
            gc_at: 1 << 16,
            frozen: HashMap::new(),
            frames: 0,
            atomic_words: std::collections::HashSet::new(),
            out,
            case: None,
            test: None,
            cover: None,
            in_test: false,
            budget: None,
            backs: vec![None; prog.funcs.len()],
            wrapped: (prog.main)
                .and_then(|f| prog.funcs.get(f as usize))
                .is_some_and(|f| f.is_wrapper()),
            holds: Default::default(),
            calls: 0,
            blocks: Vec::new(),
            host: None,
            called_c: false,
        }
    }

    fn run_main(&mut self) -> Result<Vec<Leak>, Stop> {
        yan_rt::actor::defer_disposal();
        yan_rt::actor::defer_stopped_text();
        // The root ends and what its actors drop is disposed even when main stops, as natively
        // (`yan_rt_exit`), so a later run on this thread starts with no actor or group (R1450).
        // The stop wins over a failure while disposing.
        let main = self.prog.main.expect("a program with a `main`");
        let r = self.call(main, vec![]);
        let r = self.aborted(r);
        yan_rt::actor::end_root();
        self.deliver_stopped();
        let d = self.dispose();
        r?;
        d?;
        // A top-level `Lazy`'s value lives until `main` returns (R1100).
        let lazy = self.lazy_reached();
        // The runtime keeps the `abort` handler for the whole run.
        let abort = self.abort.as_ref().map(|(_, context)| encode(*context));
        let kept = [self.scratch, abort];
        Ok(self
            .mem
            .live(|a| self.strs.contains(&Some(a)) || kept.contains(&Some(a)) || lazy.contains(&a))
            .into_iter()
            .map(|(size, site)| Leak {
                size,
                site: self.prog.funcs[site as usize].name.clone(),
            })
            .collect())
    }
}

fn encode(v: Val) -> u64 {
    match v {
        Val::I(i) => i as u64,
        Val::P(a, _) => a,
        Val::F(f) => f.to_bits(),
        Val::B(b) => u64::from(b),
        Val::U => 0,
    }
}

fn decode(t: Ty, w: u64) -> Val {
    match t {
        Ty::Int(it) if it.signed || it.bits < 64 => Val::I(ops::wrap(it, i128::from(w as i64))),
        Ty::Int(_) => Val::I(i128::from(w)),
        Ty::F64 => Val::F(f64::from_bits(w)),
        Ty::Bool => Val::B(w != 0),
        Ty::Ptr => Val::I(i128::from(w)),
        Ty::Unit => Val::U,
    }
}

impl Machine<'_> {
    /// A failed `requires` of an `unsafe fn` under `--ub`: 6.7 item 16, naming the function and
    /// the clause by its position among its `requires` and `ensures` (R882).
    /// A panic at site `key` whose message names its integer and bool operands (R796), as
    /// native code's does.
    fn panic_fields(
        &mut self,
        fr: &Frame,
        f: &Func,
        key: &str,
        fields: &[(Operand, Operand)],
        msg: Option<&Operand>,
    ) -> Result<Stop, Stop> {
        if let Some(m) = msg {
            let m = self.eval(fr, m, f)?.addr();
            let kind = yan_rt::panic_text::raised_kind(key);
            return Ok(Stop::panic_with(kind, self.str_of(m)?));
        }
        let mut out = Vec::new();
        for (k, v) in fields {
            let Operand::Str(k) = k else { continue };
            let v = match self.eval(fr, v, f)? {
                v @ (Val::I(_) | Val::P(..)) => yan_rt::abi::PanicOperand::Int(v.int()),
                Val::B(b) => yan_rt::abi::PanicOperand::Bool(b),
                Val::F(x) => yan_rt::abi::PanicOperand::Float(x),
                Val::U => continue,
            };
            out.push((self.prog.strings[*k as usize].as_str(), v));
        }
        Ok(Stop::panic_fields(key, &out))
    }

    fn precondition_ub(&self, f: &Func, fields: &[(Operand, Operand)]) -> Stop {
        let clause = fields.iter().find_map(|(k, v)| match (k, v) {
            (Operand::Str(k), Operand::Int(c)) if self.prog.strings[*k as usize] == "clause" => {
                Some(*c)
            }
            _ => None,
        });
        let at = clause.map_or(String::new(), |c| format!(", clause {c}"));
        Stop::Ub(
            16,
            format!(
                "a call to `unsafe fn {}` breaks its precondition{at}",
                f.name
            ),
        )
    }

    /// The failure of an access of `n` bytes at `addr` that no allocation serves.
    fn bad_access(&self, what: &str, addr: u64, n: u8) -> Stop {
        if !self.ub {
            return Stop::Fault(format!(
                "{what} of {n} bytes at {addr:#x} outside any allocation"
            ));
        }
        match self.mem.find(addr) {
            Some(i) if !self.mem.is_live(i) => Stop::Ub(
                2,
                format!("{what} of {n} bytes at {addr:#x} through a freed allocation"),
            ),
            _ => Stop::Ub(
                3,
                format!("{what} of {n} bytes at {addr:#x} outside its allocation"),
            ),
        }
    }

    /// An access of cell `at` at an address that is not a multiple of the cell's is `ub(4)`.
    fn aligned(&self, what: &str, addr: u64, at: Cell) -> Result<(), Stop> {
        if self.ub && !addr.is_multiple_of(at.align.into()) {
            let n = at.size;
            return Err(Stop::Ub(
                4,
                format!("{what} of {n} bytes at misaligned address {addr:#x}"),
            ));
        }
        Ok(())
    }

    /// UB item 15 on the address of `wait` or `notify` (`what`), when checking: either must be
    /// 4-aligned, and the word that `wait` reads live and one an atomic instruction accessed
    /// (R1578).
    fn check_futex_word(&self, addr: u64, what: &str) -> Result<(), Stop> {
        if self.ub {
            let why = if !addr.is_multiple_of(4) {
                Some("is not 4-aligned")
            } else if what == "notify" {
                None
            } else if self.mem.read(addr, 4).is_none() {
                Some("is not inside a live allocation")
            } else if !self.atomic_words.contains(&addr) {
                Some("is not a word accessed atomically")
            } else {
                None
            };
            if let Some(why) = why {
                return Err(Stop::Ub(
                    15,
                    format!("`Atomic.{what}` on {addr:#x}, which {why}"),
                ));
            }
        }
        Ok(())
    }

    /// Whether the word at `addr`, which `wait` checks, equals `expected`.
    fn wait_word(&self, addr: u64, expected: u64) -> Result<bool, Stop> {
        self.check_futex_word(addr, "wait")?;
        let w = encode(self.read_with(Val::I(addr.into()), 0, 4, false)?);
        Ok(w as u32 == expected as u32)
    }

    fn typed(&self, t: Ty, w: u64) -> Result<Val, Stop> {
        if self.ub && t == Ty::Bool && w > 1 {
            return Err(Stop::Ub(6, format!("{w} is not a valid bool")));
        }
        Ok(decode(t, w))
    }

    /// The `t` in cell `at` of the block at `p`.
    fn load_cell(&self, t: Ty, p: Val, at: Cell) -> Result<Val, Stop> {
        self.aligned("read", p.addr() + u64::from(at.offset), at)?;
        let v = self.read_with(p, at.offset, at.size, true)?;
        match v {
            Val::P(..) => Ok(v),
            _ if at.sign_extends(t) => Ok(decode(t, encode(v))),
            _ => self.typed(t, encode(v)),
        }
    }

    /// `v` into cell `at` of the block at `p`.
    fn store_cell(&mut self, p: Val, at: Cell, v: Val) -> Result<(), Stop> {
        self.aligned("write", p.addr() + u64::from(at.offset), at)?;
        self.write_with(p, at.offset, at.size, v, true)
    }

    fn raced(&self, addr: u64, n: u8, write: bool) -> Result<(), Stop> {
        if !self.ub {
            return Ok(());
        }
        match self.race.borrow_mut().access(addr, n, write) {
            Some(msg) => Err(Stop::Ub(1, msg)),
            None => Ok(()),
        }
    }

    /// The word an atomic access reads, as the checked machine's weak memory lets it (R1101).
    fn atomic_raced(
        &self,
        word: (u64, u8),
        (kind, order, stale_ok): (Kind, MemOrder, bool),
        old: u64,
        new: Option<u64>,
    ) -> Result<u64, Stop> {
        if !self.ub {
            return Ok(old);
        }
        self.race
            .borrow_mut()
            .atomic_value(word, kind, order, stale_ok, old, new)
            .map_err(|msg| Stop::Ub(1, msg))
    }

    /// The `n` bytes `offset` after `p`, zero-extended, or the pointer they are.
    fn read_with(&self, p: Val, offset: u32, n: u8, race: bool) -> Result<Val, Stop> {
        let addr = p.addr() + u64::from(offset);
        let Some(bytes) = self.mem.read(addr, n.into()) else {
            if self.mem.find(addr).is_none()
                && let Some(v) = self.foreign_read(addr, n)
            {
                return Ok(v);
            }
            return Err(self.bad_access("read", addr, n));
        };
        if race {
            self.raced(addr, n, false)?;
        }
        self.through(p, addr, n, false)?;
        if self.ub && bytes.contains(&Byte::Moved) {
            let site = self.move_sites.get(&addr).map_or("", String::as_str);
            return Err(Stop::Ub(
                8,
                format!("read of the moved-from word at {addr:#x}{site}"),
            ));
        }
        if self.ub && bytes.contains(&Byte::Uninit) {
            return Err(Stop::Ub(
                6,
                format!("read of {n} bytes at {addr:#x}, some of them never written"),
            ));
        }
        let mut w = [0u8; 8];
        for (d, b) in w.iter_mut().zip(&bytes) {
            *d = b.value().unwrap_or(0);
        }
        let w = u64::from_le_bytes(w);
        Ok(match self.mem.prov_of(&bytes) {
            Some(prov) => Val::P(w, prov),
            None if n == 8 => self.value_from_c(w),
            None => Val::I(w.into()),
        })
    }

    /// Writes the low `n` bytes of `v` `offset` after `p`.
    fn write_with(&mut self, p: Val, offset: u32, n: u8, v: Val, race: bool) -> Result<(), Stop> {
        let addr = p.addr() + u64::from(offset);
        if self.ub && self.mem.is_immutable(addr) {
            return Err(Stop::Ub(
                7,
                format!("write at {addr:#x} to immutable memory"),
            ));
        }
        if race && self.mem.find(addr).is_some() {
            self.raced(addr, n, true)?;
        }
        self.through(p, addr, n, true)?;
        if self.mem.find(addr).is_none() && self.foreign_write(addr, n, v) {
            return Ok(());
        }
        let bytes = match v {
            Val::P(a, prov) => self.mem.pointer(a, prov),
            v => encode(v).to_le_bytes().map(Byte::Init),
        };
        self.mem
            .write(addr, &bytes[..n.into()])
            .ok_or_else(|| self.bad_access("write", addr, n))
    }

    fn str_lit(&mut self, i: u32) -> u64 {
        if let Some(a) = self.strs[i as usize] {
            return a;
        }
        let prog = self.prog;
        let a = self.new_str(&prog.strings[i as usize]);
        self.mem.freeze(a);
        self.strs[i as usize] = Some(a);
        a
    }

    fn eval(&mut self, fr: &Frame, o: &Operand, f: &Func) -> Result<Val, Stop> {
        Ok(match o {
            Operand::Local(l) => self.get(fr, f, *l)?,
            Operand::Int(i) => Val::I(*i),
            Operand::F64(x) => Val::F(*x),
            Operand::Bool(b) => Val::B(*b),
            Operand::Unit => Val::U,
            Operand::Str(i) => Val::I(i128::from(self.str_lit(*i))),
            Operand::Func(id) | Operand::CFunc(id) => Val::I(FUNC_TAG + i128::from(*id)),
        })
    }

    fn evals(&mut self, fr: &Frame, os: &[Operand], f: &Func) -> Result<Vec<Val>, Stop> {
        os.iter().map(|o| self.eval(fr, o, f)).collect()
    }

    fn get(&self, fr: &Frame, f: &Func, l: Local) -> Result<Val, Stop> {
        if let Some((b, i)) = fr.moved.get(&l) {
            return Err(Stop::Ub(
                8,
                format!(
                    "use of a moved-from local in `{}`, moved at block {b}, instruction {i}",
                    f.name
                ),
            ));
        }
        match fr.pinned.get(&l) {
            Some((base, at)) => self.load_cell(f.locals[l as usize], Val::I((*base).into()), *at),
            None => Ok(fr.locals[l as usize]),
        }
    }

    fn set(&mut self, fr: &mut Frame, f: &Func, l: Local, v: Val) -> Result<(), Stop> {
        let v = match (f.locals[l as usize], v) {
            (Ty::Int(_), Val::B(b)) => Val::I(i128::from(b)),
            (Ty::Bool, Val::I(i)) => Val::B(i != 0),
            (_, v) => v,
        };
        fr.moved.remove(&l);
        match fr.pinned.get(&l) {
            Some((base, at)) => self.store_cell(Val::I((*base).into()), *at, v),
            None => {
                fr.locals[l as usize] = v;
                Ok(())
            }
        }
    }

    fn frame(&mut self, f: &Func, args: &[Val]) -> Result<Frame, Stop> {
        let mut fr = Frame {
            locals: f.locals.iter().map(|t| decode(*t, 0)).collect(),
            pinned: HashMap::new(),
            regions: self.race.borrow().depth(),
            moved: HashMap::new(),
            at: (0, 0),
            protected: Vec::new(),
            id: self.frames,
        };
        self.frames += 1;
        for group in &f.pinned {
            let base = self.mem.alloc(group.size as usize);
            (fr.pinned).extend(group.slots.iter().map(|(l, at)| (*l, (base, *at))));
        }
        for (i, a) in args.iter().enumerate().take(f.params as usize) {
            self.set(&mut fr, f, i as Local, *a)?;
        }
        Ok(fr)
    }

    /// Judges an access of `n` bytes at `addr` through `p` (6.6). A `Ptr` accesses its own
    /// allocation, through its tag; any other value, which is one of the machine's own handles or
    /// a pointer it knows no provenance of, accesses whatever lies there through its root.
    fn through(&self, p: Val, addr: u64, n: u8, write: bool) -> Result<(), Stop> {
        if !self.ub {
            return Ok(());
        }
        let Some(id) = self.mem.find(addr) else {
            return Ok(());
        };
        let mut tag = tb::ROOT;
        if let Val::P(_, prov) = p {
            let what = if write { "write" } else { "read" };
            let outside = |why| {
                let msg = format!("{what} of {n} bytes at {addr:#x} through a pointer {why}");
                Err(Stop::Ub(2, msg))
            };
            match tb::unpack(prov) {
                None => return outside("with no provenance"),
                Some((of, _)) if of != id => return outside("into another allocation"),
                Some((_, t)) => tag = t,
            }
            // The binding owns no value in a moved-from place, so a write there starts one.
            let owned = |b: &Byte| *b != Byte::Moved;
            if write
                && self.frozen.contains_key(&self.mem.base(id))
                && (self.mem.read(addr, n.into())).is_some_and(|b| b.iter().any(owned))
            {
                let msg = format!("write at {addr:#x} to a list that a `let` binding owns");
                return Err(Stop::Ub(7, msg));
            }
        }
        match self.trees.borrow_mut().get_mut(&id) {
            Some(t) => {
                let at = (addr - self.mem.base(id)) as usize;
                t.access(tag, at, at + usize::from(n), write)
                    .map_err(|m| Stop::Ub(5, format!("{m}, at {addr:#x}")))
            }
            None => Ok(()),
        }
    }

    /// The pointer to `addr` that may access the allocation there, or none.
    fn rooted(&self, addr: u64) -> Val {
        Val::P(
            addr,
            self.mem.find(addr).map_or(0, |id| tb::pack(id, tb::ROOT)),
        )
    }

    /// `op` on the pointer or address `p`.
    fn ptr_op(&mut self, op: PtrOp, p: Val, from: Option<Val>) -> Val {
        let addr = self.mem.address(p.addr());
        match op {
            PtrOp::Addr => Val::I(addr.into()),
            PtrOp::Bare => Val::P(addr, 0),
            PtrOp::Root => self.rooted(addr),
            PtrOp::With => match from {
                Some(Val::P(_, prov)) => Val::P(addr, prov),
                _ => Val::I(addr.into()),
            },
            PtrOp::Expose => {
                if let Val::P(_, prov) = p
                    && let Some((id, _)) = tb::unpack(prov)
                {
                    self.exposed.insert(id);
                }
                Val::I(addr.into())
            }
            PtrOp::Exposed => match self.mem.find(addr) {
                Some(id) if self.exposed.contains(&id) => self.rooted(addr),
                _ => Val::P(addr, 0),
            },
        }
    }

    fn tb_tree(&self, id: usize) -> std::cell::RefMut<'_, tb::Tree> {
        std::cell::RefMut::map(self.trees.borrow_mut(), |m| {
            m.entry(id)
                .or_insert_with(|| tb::Tree::new(self.mem.size(id)))
        })
    }

    /// The provenances of the pointers in `vals`.
    fn tags_in(&self, vals: &[Val]) -> Vec<Prov> {
        let prov = |v: &Val| match v {
            Val::P(_, prov) => Some(*prov),
            _ => None,
        };
        vals.iter().filter_map(prov).collect()
    }

    fn tb_collect(&mut self, out: &[u64]) {
        let size: usize = self.trees.borrow().values().map(tb::Tree::weight).sum();
        if size < self.gc_at {
            return;
        }
        let mut live = self.mem.held();
        live.extend(self.held.iter().flatten().copied());
        live.extend(out);
        live.extend(self.tags_in(&self.heap.vals().copied().collect::<Vec<_>>()));
        for (id, t) in self.trees.borrow_mut().iter_mut() {
            t.collect(|tag| live.contains(&tb::pack(*id, tag)));
        }
        let left: usize = self.trees.borrow().values().map(tb::Tree::weight).sum();
        self.gc_at = self.gc_at.max(2 * left);
    }

    fn release(&mut self, fr: &Frame) {
        for (id, tag) in &fr.protected {
            if let Some(t) = self.trees.borrow_mut().get_mut(id) {
                t.unprotect(*tag);
            }
        }
        self.race.borrow_mut().unwind(fr.regions);
        for (base, _) in fr.pinned.values() {
            self.mem.free(*base);
        }
    }

    /// Keeps the tags of `fr` and of `args` live for the tag GC while a call from it runs, until
    /// [`Self::let_go`].
    fn hold(&mut self, fr: &Frame, args: &[Val]) {
        if self.ub {
            let mut h = self.tags_in(&fr.locals);
            h.extend(self.tags_in(args));
            self.held.push(h);
        }
    }

    fn let_go(&mut self) {
        if self.ub {
            self.held.pop();
        }
    }

    pub fn call(&mut self, func: FuncId, args: Vec<Val>) -> Result<Vec<Val>, Stop> {
        let opened = self.open(&self.prog.funcs[func as usize])?;
        // The test's own run lasts until the call that entered it returns.
        let was = self.in_test;
        self.calls += 1;
        let r = self.call_frames(func, args, opened.entry());
        // A block is joined or left by `?`, `fail` or `return` at its `hold_end`. One a frame
        // that stopped leaves open ends with it: what it holds, and what the tasks of a
        // `par concurrent` the frame began hold, is written unless it overflowed (R1515). A
        // frame that suspends a task keeps its blocks open for the task to resume.
        if let Err(stop) = &r {
            let overflowed =
                matches!(stop, Stop::Panic { kind, .. } if *kind == yan_rt::stack_guard::KIND);
            let mut held = Vec::new();
            while let Some(&(h, _)) = self.blocks.last().filter(|b| b.1 >= self.calls) {
                self.blocks.pop();
                held.extend(yan_rt::sched::stop_block(h, &mut self.holds, overflowed));
            }
            held.extend(self.holds.end_frame(self.calls, overflowed));
            if let Err(e) = self.write_held(held) {
                self.calls -= 1;
                self.in_test = was;
                return self.close(opened, Err(e));
            }
        }
        self.calls -= 1;
        self.in_test = was;
        self.close(opened, r)
    }

    /// Runs `func` on `args`; an `entry` charges no step for its call (`budget`).
    fn call_frames(&mut self, func: FuncId, args: Vec<Val>, entry: bool) -> Result<Vec<Val>, Stop> {
        // A call that would run past the host stack panics `stack` (RFC 0210 D3).
        if yan_rt::stack_guard::near_end() {
            return Err(Stop::panic(yan_rt::stack_guard::KIND));
        }
        let (mut func, mut args, mut entry) = (func, args, entry);
        let mut allocations = Vec::new();
        'call: loop {
            self.goes_on_in(func);
            // A tail call from an entry is still a call.
            if !std::mem::take(&mut entry) {
                self.step()?;
            }
            self.enter(func);
            let prog = self.prog;
            let f = &prog.funcs[func as usize];
            allocations.extend(self.allocator_called(f, &args)?);
            let mut fr = self.frame(f, &args)?;
            let backs = self.back_edges(func);
            let mut block: BlockId = 0;
            loop {
                let b = &f.blocks[block as usize];
                for (i, inst) in b.insts.iter().enumerate() {
                    fr.at = (block, i);
                    self.mem.site = func;
                    self.inst(&mut fr, f, inst)?;
                }
                let at = block;
                match &b.term {
                    Term::Jump(t) => block = *t,
                    Term::Branch { cond, then, els } => {
                        let taken = self.eval(&fr, cond, f)?.truth();
                        self.cover_branch(func, block, taken);
                        block = if taken { *then } else { *els };
                    }
                    Term::Switch {
                        on,
                        targets,
                        otherwise,
                    } => {
                        let i = self.get(&fr, f, *on)?.int();
                        let arm = usize::try_from(i)
                            .ok()
                            .filter(|&i| i < targets.len())
                            .unwrap_or(targets.len());
                        self.cover_switch(func, block, arm);
                        block = *targets.get(arm).unwrap_or(otherwise);
                    }
                    Term::Return(os) => {
                        let out = self.evals(&fr, os, f)?;
                        while let Some(c) = allocations.pop() {
                            self.allocator_returned(c, &out)?;
                        }
                        self.release(&fr);
                        if self.ub {
                            let o = self.tags_in(&out);
                            self.tb_collect(&o);
                        }
                        return Ok(out);
                    }
                    Term::TailCall { func: g, args: a } => {
                        args = self.evals(&fr, a, f)?;
                        self.release(&fr);
                        func = *g;
                        continue 'call;
                    }
                    Term::TailCallIndirect { code, args: a, .. } => {
                        let c = self.eval(&fr, code, f)?.int();
                        let Ok(g) = FuncId::try_from(c - FUNC_TAG) else {
                            return Err(Stop::Fault(format!(
                                "call of {c:#x}, which is not a function"
                            )));
                        };
                        args = self.evals(&fr, a, f)?;
                        self.release(&fr);
                        func = g;
                        continue 'call;
                    }
                    Term::Panic("forged") if self.ub => {
                        return Err(Stop::Ub(
                            9,
                            "a capability read from memory is forged".into(),
                        ));
                    }
                    Term::Panic(key) => return Err(Stop::panic(key)),
                    Term::PanicFields { kind, fields, msg } => {
                        return Err(match self.ub && f.unsafe_fn && *kind == "contract" {
                            true => self.precondition_ub(f, fields),
                            false => self.panic_fields(&fr, f, kind, fields, msg.as_ref())?,
                        });
                    }
                    Term::Par { .. }
                    | Term::Suspend { .. }
                    | Term::TaskEnd
                    | Term::Unwind { .. } => {
                        return unsupported("tasks in the machine");
                    }
                }
                // A jump back is a loop iteration (`budget`).
                if backs.contains(&(at, block)) {
                    self.step()?;
                }
            }
        }
    }

    fn inst(&mut self, fr: &mut Frame, f: &Func, inst: &Inst) -> Result<(), Stop> {
        match inst {
            Inst::Copy { dst, src } => {
                let v = self.eval(fr, src, f)?;
                self.set(fr, f, *dst, v)
            }
            Inst::Scalar { dst, op, ty, args } => {
                let a = self.evals(fr, args, f)?;
                let v = ops::scalar(*op, *ty, &a);
                if self.covering() {
                    self.cover_scalar(self.mem.site, fr.at, *op, &a, v.as_ref());
                }
                let v = v?;
                match dst {
                    Some(d) => self.set(fr, f, *d, v),
                    None => Ok(()),
                }
            }
            Inst::Call { dst, func, args } => {
                let a = self.evals(fr, args, f)?;
                self.hold(fr, &a);
                let out = self.call(*func, a);
                self.let_go();
                let out = out?;
                self.bind(fr, f, dst, out)
            }
            Inst::CallIndirect {
                dst, code, args, ..
            } => {
                let c = self.eval(fr, code, f)?.int();
                let a = self.evals(fr, args, f)?;
                let Ok(id) = FuncId::try_from(c - FUNC_TAG) else {
                    return Err(Stop::Fault(format!(
                        "call of {c:#x}, which is not a function"
                    )));
                };
                self.hold(fr, &a);
                let out = self.call(id, a);
                self.let_go();
                let out = out?;
                self.bind(fr, f, dst, out)
            }
            Inst::Rt { dst, f: rt, args } => {
                let a = self.evals(fr, args, f)?;
                // The call may run thunks, which move `mem.site` on.
                let (site, classes) = (self.mem.site, self.classes(&a));
                self.hold(fr, &a);
                let v = self.rt(*rt, &a);
                self.let_go();
                if let Some(c) = classes {
                    self.cover_call(site, fr.at, &c, v.as_ref());
                }
                let v = v?;
                self.allocated()?;
                self.dispose()?;
                match dst {
                    Some(d) => self.set(fr, f, *d, v),
                    None => Ok(()),
                }
            }
            Inst::Load { dst, ptr, at } => {
                let p = self.eval(fr, ptr, f)?;
                let v = self.load_cell(f.locals[*dst as usize], p, *at)?;
                self.set(fr, f, *dst, v)
            }
            Inst::Store { ptr, at, src } => {
                let p = self.eval(fr, ptr, f)?;
                let v = self.eval(fr, src, f)?;
                self.store_cell(p, *at, v)
            }
            Inst::Atomic {
                dst,
                op,
                ty,
                args,
                ptr,
                order,
                failure,
            } => {
                // One step, so no task interleaves. The word is shadowed as one atomic access.
                let at_ptr = self.eval(fr, ptr, f)?;
                let p = at_ptr.addr();
                let a = args
                    .iter()
                    .map(|o| self.eval(fr, o, f).map(encode))
                    .collect::<Result<Vec<u64>, Stop>>()?;
                let at = yan_mir::atomic_cell(*ty);
                let what = if *op == AtomicOp::Load {
                    "read"
                } else {
                    "write"
                };
                self.aligned(what, p, at)?;
                let old = encode(self.read_with(at_ptr, 0, at.size, false)?);
                let old = encode(decode(*ty, old));
                if self.ub && at.size == 4 {
                    self.atomic_words.insert(p);
                }
                let new = ops::atomic_new(*op, *ty, old, &a);
                if let Some(w) = new {
                    self.write_with(at_ptr, 0, at.size, Val::I(w.into()), false)?;
                }
                let (kind, order) = match (op, new) {
                    (AtomicOp::Load, _) => (Kind::Read, order),
                    (AtomicOp::Store, _) => (Kind::Write, order),
                    (AtomicOp::Cas, None) => (Kind::Read, failure),
                    _ => (Kind::Rmw, order),
                };
                let read = self.atomic_raced(
                    (p, at.size),
                    (kind, *order, *op == AtomicOp::Load),
                    old,
                    new,
                )?;
                match dst {
                    Some(d) => {
                        let v = self.typed(f.locals[*d as usize], read)?;
                        self.set(fr, f, *d, v)
                    }
                    None => Ok(()),
                }
            }
            Inst::Fence { order } => {
                if self.ub {
                    self.race.borrow_mut().fence(*order);
                }
                Ok(())
            }
            Inst::Move { places } if self.ub => {
                for place in places {
                    match place {
                        Loc::Local(l) => {
                            fr.moved.insert(*l, fr.at);
                        }
                        Loc::Mem { ptr, at } => {
                            let addr = self.eval(fr, ptr, f)?.addr() + u64::from(at.offset);
                            if self.mem.mark_moved(addr, at.size.into()).is_some() {
                                let (b, i) = fr.at;
                                self.move_sites.insert(
                                    addr,
                                    format!(
                                        ", moved in `{}` at block {b}, instruction {i}",
                                        f.name
                                    ),
                                );
                            }
                        }
                    }
                }
                Ok(())
            }
            Inst::Move { .. } => Ok(()),
            Inst::Retag {
                ptr,
                bytes,
                kind,
                protected,
            } if self.ub => {
                let p = self.get(fr, f, *ptr)?;
                // A list block's tag is one on its elements' allocation; the block's own address
                // stays, and every use of it but `ListAt` ignores the tag.
                let list = match bytes {
                    None => Some(*self.list(p)?),
                    Some(_) => None,
                };
                let addr = list.map_or(p.addr(), |l| l.data());
                let n = match (bytes, list) {
                    (Some(n), _) => *n as usize,
                    (None, l) => l.map_or(0, |l| l.bytes()),
                };
                let here = self.tags_in(&fr.locals);
                self.tb_collect(&here);
                let of = match p {
                    Val::P(_, prov) => tb::unpack(prov),
                    _ => self.mem.find(addr).map(|id| (id, tb::ROOT)),
                };
                let Some((id, parent)) = of else {
                    return Err(self.bad_access("retag", addr, 8));
                };
                let lo = (addr - self.mem.base(id)) as usize;
                let (b, i) = fr.at;
                let site = format!("`{}` block {b}, instruction {i}", f.name);
                let tag = self
                    .tb_tree(id)
                    .retag(parent, lo, lo + n, *kind, *protected, site)
                    .map_err(|m| Stop::Ub(5, format!("{m}, at {addr:#x}")))?;
                if *protected {
                    fr.protected.push((id, tag));
                }
                self.set(fr, f, *ptr, Val::P(p.addr(), tb::pack(id, tag)))
            }
            Inst::Ptr { dst, op, ptr, from } => {
                let p = self.eval(fr, ptr, f)?;
                let from = from.as_ref().map(|o| self.eval(fr, o, f)).transpose()?;
                let v = self.ptr_op(*op, p, from);
                self.set(fr, f, *dst, v)
            }
            Inst::Freeze { ptr, owner } if self.ub => {
                let list = self.eval(fr, ptr, f)?.addr();
                // A variant that is not the value's own leaves its slots zero.
                if let Some(l) = self.lists.get(&list) {
                    self.frozen.insert(l.data(), (fr.id, *owner));
                }
                Ok(())
            }
            Inst::Thaw { owner } if self.ub => {
                self.frozen.retain(|_, by| *by != (fr.id, *owner));
                Ok(())
            }
            Inst::Retag { .. } | Inst::Freeze { .. } | Inst::Thaw { .. } => Ok(()),
            Inst::Arm(e) => {
                let mut r = self.race.borrow_mut();
                match e {
                    ArmEvent::Fork => r.fork(),
                    ArmEvent::Enter(k) => r.enter(*k),
                    ArmEvent::Exit => r.exit(),
                    // The code an arm leaves for runs once every arm has settled (R1620).
                    ArmEvent::Join | ArmEvent::Leave => r.join(),
                    ArmEvent::Alters => {}
                }
                Ok(())
            }
            Inst::AddrOf { dst, local } => {
                let Some((base, _)) = fr.pinned.get(local) else {
                    return Err(Stop::Fault("address of a local that is not pinned".into()));
                };
                let p = self.rooted(*base);
                self.set(fr, f, *dst, p)
            }
        }
    }

    fn bind(&mut self, fr: &mut Frame, f: &Func, dst: &[Local], out: Vec<Val>) -> Result<(), Stop> {
        for (d, v) in dst.iter().zip(out) {
            self.set(fr, f, *d, v)?;
        }
        Ok(())
    }
}
