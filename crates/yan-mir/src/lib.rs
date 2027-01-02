//! Mid-level IR (22.2, R560): one control-flow graph per function over typed locals, with std
//! calls named by registry id (R561). It is lowered from checked Yan Core and feeds the code
//! generators; the interpreter keeps running checked Yan Core.
//!
//! Locals are scalars. Records, tuples and non-recursive sums are split into one local per
//! scalar slot (a sum is a tag slot followed by every variant's slots), and `inout` parameters
//! come back as extra results. `Str` and `List` are pointers to yan-rt blocks, which are not
//! freed yet. Anything else is reported as unsupported.

mod co;
mod devirt;
pub mod ffi;
mod known;
pub mod layout;
mod lower;
mod mnemonic;
mod parse;
mod poll;
mod pool;
mod tasks;
mod text;
mod validate;

pub use layout::{Layout, SumLayout, atomic_cell};
pub use lower::export::{Exported, frees, of as exports, refused_exports};
pub use lower::refusal::{Refusal, lower_explored, lower_located, lower_property_case, lower_test};
pub use lower::shape::default_layout;
pub use lower::{Shape, lower, lower_in, lower_reporting};
pub use parse::ParseError;
pub use pool::Inline;
pub use text::VERSION as TEXT_VERSION;
pub use validate::{Form, Rule, Violation, operands, term_operands};

pub type Local = u32;
pub type BlockId = u32;
pub type FuncId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IntTy {
    pub bits: u8,
    pub signed: bool,
}

impl IntTy {
    /// Bytes a value occupies in memory: the width rounded up to a power-of-two byte count.
    pub fn storage_bytes(self) -> u64 {
        u64::from(self.bits).div_ceil(8).next_power_of_two()
    }

    pub fn range(self) -> (i128, i128) {
        if self.signed {
            let m = 1i128 << (self.bits - 1);
            (-m, m - 1)
        } else {
            (0, (1i128 << self.bits) - 1)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Int(IntTy),
    F64,
    Bool,
    Unit,
    /// A yan-rt block (`Str`, `List`).
    Ptr,
}

/// Where one scalar lies in memory: `size` bytes (1, 2, 4 or 8), little endian, at byte `offset`
/// of a block. Its address is a multiple of `align`, which is less than `size` in a packed record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Cell {
    pub offset: u32,
    pub size: u8,
    pub align: u8,
}

impl Cell {
    /// The `size` bytes at `offset`, at a multiple of `size`.
    pub const fn new(offset: u32, size: u8) -> Cell {
        Cell {
            offset,
            size,
            align: size,
        }
    }

    /// The `i`-th 8-byte word of a block of words.
    pub const fn word(i: u32) -> Cell {
        Cell::new(8 * i, 8)
    }

    /// Whether a load of this cell into a local of type `t` extends the sign: a signed integer in
    /// a cell of its own size. A smaller cell holds a value with no sign, such as a sum's tag.
    pub fn sign_extends(self, t: Ty) -> bool {
        matches!(t, Ty::Int(it) if it.signed && it.storage_bytes() == u64::from(self.size))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Operand {
    Local(Local),
    Int(i128),
    F64(f64),
    Bool(bool),
    Unit,
    /// A `Str` literal, by index into [`Program::strings`].
    Str(u32),
    /// A function's code address, for compiled code to call (tail calling convention).
    Func(FuncId),
    /// The address of a C-ABI entry to a function, for yan-rt to call (#3298): it takes and
    /// returns what the function does, through the host's C calling convention. Drop thunks
    /// and pool arms are handed to yan-rt this way; compiled code never calls one.
    CFunc(FuncId),
}

/// A scalar intrinsic, decoded from its `<op>_<ty>` path once at lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarOp {
    AddChecked,
    SubChecked,
    MulChecked,
    FloorDiv,
    Mod,
    /// Integer operands, `f64` result.
    Div,
    And,
    Or,
    Xor,
    Not,
    /// IEEE `negate` on a float: the sign bit reversed, every other bit kept (RFC 0170 D1).
    Neg,
    /// Float arithmetic, which never panics.
    Add,
    Sub,
    Mul,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// Panics when its two operands are equal (`exclusive_check`).
    Exclusive,
    /// `std.ct`: branchless on `int` operands (R611).
    CtSelect,
    CtEq,
    CtLt,
    /// `std.bits` and the shift operators on fixed-width integers (`n` is an `int`).
    Shl,
    Shr,
    WrappingShl,
    RotateLeft,
    RotateRight,
    CountOnes,
    CountZeros,
    LeadingZeros,
    TrailingZeros,
    BitWidth,
    SwapBytes,
    ReverseBits,
    IsPowerOfTwo,
    /// Conversion from the operand type to this one: modular, saturating, or panicking `overflow`.
    WrapAs(IntTy),
    SatAs(IntTy),
    CheckedAs(IntTy),
    /// `float(x)` of a fixed-width integer: rounded once to `f64`, ties to even (RFC 0172 D1).
    ToF64,
    /// `trunc_as[T](x)` of an `f64`: truncated toward zero, panicking `overflow` on NaN or a result
    /// outside `T` (RFC 0172 D2).
    TruncF64(IntTy),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Inst {
    Copy {
        dst: Local,
        src: Operand,
    },
    Scalar {
        dst: Option<Local>,
        op: ScalarOp,
        /// The operand type.
        ty: Ty,
        args: Vec<Operand>,
    },
    /// The results go to `dst` in order: the callee's result slots, then its `inout` slots.
    Call {
        dst: Vec<Local>,
        func: FuncId,
        args: Vec<Operand>,
    },
    /// A call of a code address with the tail convention and these slot types.
    CallIndirect {
        dst: Vec<Local>,
        code: Operand,
        args: Vec<Operand>,
        params: Vec<Ty>,
        ret: Vec<Ty>,
    },
    /// A yan-rt C-ABI function.
    Rt {
        dst: Option<Local>,
        f: RtFn,
        args: Vec<Operand>,
    },
    /// `dst` = the scalar in cell `at` of the block at `ptr`, extended to the local's type as
    /// [`Cell::sign_extends`] says.
    Load {
        dst: Local,
        ptr: Operand,
        at: Cell,
    },
    /// The low bytes of `src` into cell `at` of the block at `ptr`.
    Store {
        ptr: Operand,
        at: Cell,
        src: Operand,
    },
    /// `dst` = the address of the [`Func::pinned`] value that `local` is a slot of.
    AddrOf {
        dst: Local,
        local: Local,
    },
    /// An atomic access of the word at `ptr`, `ty` wide (an integer or `bool`). `dst` gets a
    /// load's value, a swap's or read-modify-write's old value, a compare-exchange's old value;
    /// `args` are the value, or the expected and the new value. Backends may run every ordering
    /// as sequentially consistent (stronger), the machine's race detector reads them.
    Atomic {
        dst: Option<Local>,
        op: AtomicOp,
        ty: Ty,
        order: MemOrder,
        /// A compare-exchange's failure ordering.
        failure: MemOrder,
        ptr: Operand,
        args: Vec<Operand>,
    },
    /// `std.sync.atomic.fence`; backends run it sequentially consistent, the machine's race
    /// detector reads `order`.
    Fence {
        order: MemOrder,
    },
    /// A boundary of a sequential `par`'s arms, for the machine's race detector; no code.
    Arm(ArmEvent),
    /// The values at `places` left them (a move, `Rhs::Move`); no code. The machine tracks it
    /// for `ub(8)` (RFC 0087).
    Move {
        places: Vec<Loc>,
    },
    /// The pointer or address that `op` gives of `ptr`; `from` is [`PtrOp::With`]'s pointer. Only
    /// the machine knows provenance (6.6): native code copies the address.
    Ptr {
        dst: Local,
        op: PtrOp,
        ptr: Operand,
        from: Option<Operand>,
    },
    /// Gives the pointer in local `ptr` a new Tree Borrows tag over `bytes` bytes, or, when
    /// `None`, the list block in it one over its elements, through which the pointers `ListAt`
    /// gives access them (6.6, RFC 0088). No code.
    Retag {
        ptr: Local,
        bytes: Option<u32>,
        kind: RetagKind,
        protected: bool,
    },
    /// The list block `ptr` is part of the value of the `let` binding whose first local is `owner`,
    /// so its elements are immutable until the binding gives its value up (R1576); no code.
    Freeze {
        ptr: Operand,
        owner: Local,
    },
    /// The `let` binding whose first local is `owner` gives its value, or a part of it, to another
    /// owner; no code.
    Thaw {
        owner: Local,
    },
}

/// How [`Inst::Ptr`] makes a pointer, or an address of one (6.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PtrOp {
    /// `addr`: the address, without provenance.
    Addr,
    /// `without_provenance` and `dangling`: a pointer with none.
    Bare,
    /// The pointer to an address of the program's own data, which may access its allocation.
    Root,
    /// `with_addr`, `map_addr` and `offset`: the address `ptr` with the provenance of `from`.
    With,
    /// `expose_provenance`: the address, whose allocation is exposed from here on.
    Expose,
    /// `with_exposed_provenance`: the pointer to the exposed allocation there, or one with none.
    Exposed,
}

/// The initial permission of a retag (6.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RetagKind {
    Unique,
    Frozen,
    Cell,
}

/// A place a value can be moved out of.
#[derive(Clone, Debug, PartialEq)]
pub enum Loc {
    Local(Local),
    /// Cell `at` of the block at `ptr`.
    Mem {
        ptr: Operand,
        at: Cell,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomicOp {
    Load,
    Store,
    Swap,
    Cas,
    /// Integer read-modify-write; the new value wraps to the width of `ty`.
    Add,
    Sub,
    And,
    Or,
    Xor,
    Max,
    Min,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemOrder {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl MemOrder {
    /// The operand an `Rt` call carries the ordering as.
    pub fn code(self) -> i128 {
        self as i128
    }

    pub fn from_code(c: i128) -> MemOrder {
        match c {
            0 => MemOrder::Relaxed,
            1 => MemOrder::Acquire,
            2 => MemOrder::Release,
            3 => MemOrder::AcqRel,
            _ => MemOrder::SeqCst,
        }
    }
}

/// Where a `par` forks and joins its arms (`Inst::Arm`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArmEvent {
    Fork,
    Enter(u32),
    Exit,
    Join,
    /// An arm leaves its block (by `?`, `fail` or `return`); a `Jump` to the code that drops the
    /// names of the enclosing frame follows, the edge `pool` turns into an exit code.
    Leave,
    /// After `Enter`: the arm changes what names outside the block own, so it runs only once no arm
    /// before it leaves (#5074). `pool` reads it and takes it out.
    Alters,
}

/// The yan-rt entry points native code calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RtFn {
    /// `(Str)`
    Print,
    /// `(Str)`: the text and a newline on stderr
    Eprint,
    /// `(Str, i64)`: the shown failure of `main` on stderr, then that exit status; does not return.
    FailMain,
    /// `() -> Str`, a null pointer at end of input
    ReadLine,
    /// `() -> Str`
    ReadAll,
    /// `(handler, Str) -> Str`, a null pointer on failure
    FsRead,
    /// `(handler, Str) -> list[Path]`, null on failure like `FsRead`
    FsListDir,
    /// `(handler, bytes) -> Str`: `fs.read_os` of an `OsStr`'s bytes, null on failure like `FsRead`
    FsReadOs,
    /// `(handler, Str) -> list[DirEntry]`, two `bytes` blocks an entry, null on failure like
    /// `FsRead`
    FsReadDir,
    /// `(dict[str, str], dict[OsStr, str]) -> handler`
    FsFake,
    /// `(handler, list[str]) -> handler`: `fs.only` over the read grants.
    FsOnly,
    /// `(handler, Str) -> handler`
    FsSub,
    /// `(sink, min level) -> handler`
    LogNew,
    /// `(handler, Str, list[tuple[str, str]]) -> handler`
    LogSpan,
    /// `(handler, level, Str, list[tuple[str, str]])`
    LogEvent,
    /// `(handler, Str, delta) -> status` (1: the replay diverged)
    MetricsCounter,
    /// `(handler, kind (gauge 1, histogram 2), Str, float) -> status`
    MetricsFloat,
    /// `(caps) -> recorder`: starts the recorder of `record(caps)`, which logs the operations of
    /// the capabilities `caps` (a `List` of `Str` blocks) names (R305, RFC 0176 D3).
    RecStart,
    /// `(recorder, Str, handler)`: the recorder also logs the operations run under `handler` of
    /// the capability the `Str` names, and under the handlers derived from it (RFC 0176 D3).
    RecThrough,
    /// `(part) -> block`: a part of the `Trace` of `trace()`: 0 toolchain, 1 root item hashes,
    /// 2 edition, 3 bindings, 4 seeds, 5 entries.
    RecPart,
    /// `(edition, hashes)`: names the build of an executable, whose traces carry it: the edition
    /// and the identity hashes of its root items, one to a line ([`Program::name_build`]).
    RecBuild,
    /// `(entries) -> handler`: the handler of `replay(trace)`.
    ReplayNew,
    /// `(part) -> word`: a field of the last `ReplayDiverged` (0 task, 1 index, 2 expected,
    /// 3 got); 4 is 1 when the last replayed operation diverged.
    ReplayDiv,
    /// `(handler) -> word`: `rand.next_u64`, hooked for record and replay.
    RandNextOp,
    /// `(kind, word)`: the next argument of a hooked operation (0 int, 1 `Str`).
    HookArg,
    /// `(handler, capability, op) -> mode`: 0 run live, 1 replayed (`HookOut`), 2 diverged.
    HookBegin,
    /// `(handler, capability, op, kind, a, b)`: a live operation's result, for the recorder.
    HookEnd,
    /// `(handler, capability, op, float)`: `HookEnd` of a float.
    HookEndF,
    /// `(kind) -> word`: the replayed result.
    HookOut,
    /// `() -> float`: the replayed float result.
    HookOutF,
    /// `(list, form) -> i64`: the index of the element that the recorded `rand.choice` took;
    /// `form` is a `Str` block of the element's form (`yan_rt::dynslots`).
    HookPick,
    /// `(handler, capability, op, why)`: fails when a recorder or `replay` is on, for an operation
    /// no hook records yet; `why` is a `Str` block naming what native code cannot record, or empty.
    HookRefuse,
    /// `(bytes)`: the replayed `bytes` result into a `bytearray` block of the same length.
    HookFill,
    /// `(list)`: the replayed permutation of a `rand.shuffle` reorders the list block in place.
    HookPermute,
    /// `(Str)`: before `expose` of a `Secret[str]`, panics `diverged` when the secret was replayed
    /// from a trace, which holds only its hash (7.6, 17.4).
    SecretExpose,
    /// `(bytes)`: fills a `bytearray` block from the OS generator.
    CryptoFill,
    /// `(n) -> bytes`: a new `bytes` block of `n` OS-random bytes.
    CryptoBytes,
    /// `(op name, 10 words) -> status`: a civil time operation (`yan_rt::civil`).
    Civil,
    /// `(i) -> word i` of the last civil result.
    CivilOut,
    /// `(i) -> f64`: word `i` of the last civil result as float bits.
    CivilOutF,
    /// `env` handler or zone function.
    ZoneLookup,
    /// `env` handler or zone function.
    ZoneId,
    /// `env` handler or zone function.
    EnvFake,
    /// `env` handler or zone function.
    EnvOnly,
    /// `env` handler or zone function.
    EnvArgs,
    /// `env` handler or zone function.
    EnvVar,
    /// `env` handler or zone function.
    EnvVars,
    /// `env` handler or zone function.
    EnvZone,
    /// `() -> Str`, the path the last failed `FsRead`, `FsReadOs`, `FsListDir` or `FsReadDir`
    /// reached
    FsFailedAt,
    /// `() -> Str`, why the last `FsRead` failed
    FsReason,
    /// `(Str, Str) -> Str`
    Concat,
    /// `(i64) -> Str`
    ShowI64,
    /// `(u64) -> Str`
    ShowU64,
    /// `(addr) -> Str`, `show` of a `Ptr`: `yan_rt::fmt::ptr_text`.
    ShowPtr,
    /// `(f64) -> Str`
    ShowF64,
    /// `(i64, i64) -> f64`, correctly rounded `int / int`.
    DivI64,
    /// `(u64, u64) -> f64`, correctly rounded.
    DivU64,
    /// `(bool) -> Str`
    ShowBool,
    /// `(Str) -> Str`, CPython `repr`.
    Repr,
    /// `(Str, Str) -> bool`
    StrEq,
    /// `(Str, i64) -> Str`: `n` copies, none for `n <= 0`.
    StrRepeat,
    /// `(f64, i64) -> Str`: fixed-point text with `n` digits after the point.
    ShowFixed,
    /// `(f64, i64, i64) -> Str`: a float under a format spec's precision and type (R1029).
    ShowFloat,
    /// `(str) -> int`, extended grapheme clusters.
    GraphemeCount,
    /// `(seed, algorithm tag) -> handler`: a `seeded` generator, as an index in `yan_rt::rand`.
    RandSeeded,
    /// `(seed, algorithm tag, at) -> handler`: `seeded(seed, algorithm, at)`, `at` bytes into
    /// the stream; panics `value` for an `at` that is negative or not a multiple of 8 (R823).
    RandSeededAt,
    /// `(handler) -> bytes`: the `RandState` of a `seeded` handler, or null (R823).
    RandState,
    /// `(bytes) -> handler`: `seeded(state)`; panics `value` for bytes that are not a state.
    RandRestore,
    /// `(seed) -> handler`: a `sim(seed)` fault handler, as an index in `yan_rt::fault`.
    FaultSim,
    /// `() -> handler`: a `never()` fault handler.
    FaultNever,
    /// `(handler, Str) -> bool`: `fault.maybe(name)`.
    FaultMaybe,
    /// `(handler, k) -> handler`: `rand.split(k)`, a split of its own (R685).
    RandSplit,
    /// `(handler) -> c`: the split counter a `par` takes before its branches start (R685).
    RandTake,
    /// `(handler, c, k) -> handler`: the handler of branch `k` of the `par` that took `c`.
    RandBranch,
    /// `(handler) -> u64`.
    RandNext,
    /// `(handler) -> f64` in `[0, 1)`.
    RandF64,
    /// `(handler, n) -> int` below `n > 0`.
    RandBelow,
    /// `(str, sep, i) -> str`: part `i` (0 before, 1 separator, 2 after) of `std.text.partition`.
    StrPartition,
    /// `(Str) -> i64`
    CharCount,
    /// `(Str) -> i64`
    ByteLen,
    /// `(Str) -> i64`, panics `conversion`
    IntOf,
    /// `(Str) -> f64`, panics `conversion`
    FloatOf,
    /// `(f64) -> i64`, panics `conversion` (`int(x)`)
    TruncF64,
    /// `(f64) -> i64`, panics `conversion` (`round(x)`)
    RoundF64,
    /// `(i64) -> f64`
    IntToF64,
    /// `(i64) -> i64`, panics `overflow`
    AbsI64,
    /// `(f64) -> f64`
    AbsF64,
    /// `(f64) -> f64`
    Floor,
    /// `(f64) -> f64`
    Ceil,
    /// `(f64) -> f64`
    TruncF,
    /// `(f64) -> f64`
    NextUp,
    /// `(f64) -> f64`
    NextDown,
    /// `(f64, f64) -> f64`
    Fmod,
    Pown,
    Pow,
    /// `(op, f64) -> f64`, op indexes `lower::math::MATH1`.
    /// `(f64, i64) -> f64`
    Ldexp,
    /// `(f64) -> f64`, the mantissa of `frexp`.
    FrexpM,
    /// `(f64) -> i64`, the exponent of `frexp`.
    FrexpE,
    /// `(f64, f64) -> i64`, the quotient of `remquo` (RFC 0171).
    RemquoQ,
    /// `(str, tag, str) -> List`; the separator is used when `tag` is 0, else whitespace splits.
    StrSplit,
    /// `(Str, Str, int, int) -> int`: where the next piece starts, or -1 (`yan_rt::text::piece_from`).
    StrPieceFrom,
    /// `(Str, Str, int, int) -> int`: where a piece ends (`yan_rt::text::piece_to`).
    StrPieceTo,
    /// `(Str, int, int) -> Str`: the piece between.
    StrPiece,
    /// `(str) -> List`
    StrSplitLines,
    /// `str` text function.
    StrUpper,
    /// `str` text function.
    StrLower,
    /// `str` text function.
    StrStrip,
    /// `str` text function.
    StrStarts,
    /// `str` text function.
    StrEnds,
    /// `str` text function.
    StrContains,
    /// `str` text function.
    StrContainsChar,
    /// `str` text function.
    StrReplace,
    /// `str` text function.
    StrJoin,
    /// `(str) -> bytes`
    BytesOfStr,
    /// `(Str) -> Bytes`: `BytesOfStr` of a string it takes, whose buffer the bytes keep.
    BytesFromStr,
    RegexCheck,
    RegexEscape,
    RegexSplit,
    RegexSub,
    RegexFind,
    RegexFindAll,
    /// `(pattern) -> int`: `group_count`, the capturing groups of the pattern.
    RegexGroupCount,
    /// `(name)`: `named(name)` on a match whose pattern has no group `name`; panics `bounds`
    /// with the text of `yan_rt::panic_text::no_group` and does not return (R910).
    RegexNoGroup,
    CharStr,
    StrChars,
    CharAt,
    CharPred,
    StrPred,
    StrCount,
    ChrCheck,
    PathNew,
    PathOp,
    PathWith,
    PathJoin,
    PathIsAbsolute,
    PathStartsWith,
    PathRelativeTo,
    PathParts,
    /// `(op, path) -> Str`: `drive`, `root` or `anchor` of a `WindowsPath`.
    PathWinPart,
    /// `(path) -> Path or null`: `to_posix`.
    PathToPosix,
    /// `(a, b) -> bool`: `==` on `WindowsPath` blocks.
    WinPathEq,
    /// `(list[uint8]) -> bytes`
    BytesFromList,
    /// `(bytes)`
    BytesFree,
    /// `(bytes) -> bytes`
    BytesCopy,
    /// `(bytearray, int, int)`: `b[i] = x`; panics out of range.
    BytesSet,
    /// `(bytearray, int)`
    BytesPush,
    /// `(bytearray, bytes)`
    BytesExtend,
    /// `(bytearray) -> int`, the last byte removed or -1 when empty.
    BytesPop,
    /// `(bytearray)`
    BytesClear,
    /// `(bytes) -> int`
    BytesLen,
    /// `(bytes) -> pointer`, the first byte, which stays where it is until the block is freed.
    BytesData,
    /// `(bytes, bytes) -> bytes`
    BytesConcat,
    /// `(bytes) -> list[uint8]`
    BytesToList,
    /// `(bytes, bytes) -> bool`
    BytesStarts,
    /// `(bytes, bytes) -> bool`
    BytesEnds,
    /// `(bytes) -> str`
    BytesHex,
    /// `(bytes) -> str`
    BytesLossy,
    /// `(bytes) -> str`, CPython's repr (R584).
    BytesRepr,
    /// `(int) -> bigint`
    BigFromInt,
    /// `(op, bigint, bigint) -> bigint`; op codes in `yan_rt::bigint`.
    BigBin,
    /// `(op, bigint, bigint) -> bool`
    BigCmp,
    /// `(left, bigint, int) -> bigint`
    BigShift,
    /// `(bigint, int) -> bigint`
    BigPow,
    /// `(bigint) -> bigint`
    BigNot,
    /// `(0 count_ones | 1 bit_width, bigint) -> int`
    BigBits,
    /// `(bigint) -> str`
    BigStr,
    /// `(bigint) -> float`: rounded once, ties to even (RFC 0172 D1).
    BigToF64,
    /// `(bigint) -> int`: the value when it fits `int`; panics `overflow` otherwise (R1445).
    BigToI64,
    /// `(float) -> bigint`: truncated toward zero; panics `overflow` on NaN and the infinities.
    BigTruncF64,
    /// `(op, hi, lo, hi, lo) -> *[hi, lo, ok]` on `Duration` and `Instant` words, valid until the
    /// next call (`yan_rt::timeabi`).
    TimeOp,
    /// `(op, hi, lo, hi, lo) -> *[hi, lo]` on `int128` and `uint128` words, valid until the next
    /// call; panics `overflow` or `div_zero` (`yan_rt::wide`, #2935).
    WideOp,
    /// `(unsigned, hi, lo) -> f64`: `float(x)` of an `int128` or `uint128` (`yan_rt::wide`).
    WideToF64,
    /// `(unsigned, f64) -> *[hi, lo]`: `trunc_as[int128]` or `trunc_as[uint128]`, valid until the
    /// next call; panics `overflow` (`yan_rt::wide`).
    WideTruncF64,
    /// `(code, hi, lo) -> *[hi, lo]`: `wrap_as`, `sat_as` or `checked_as` to or from an `int128`
    /// or `uint128`, valid until the next call; panics `overflow` (`yan_rt::wide`, #2940).
    WideConv,
    /// `(op, hi, lo, hi, lo) -> f64`
    TimeF64,
    /// `(instant, hi, lo) -> str`
    TimeShow,
    /// `(bytes, i) -> *u64` a word holding the byte; panics out of range. Valid until the next call.
    BytesIndex,
    /// `(bytes, i) -> int`, the byte at an `i` that lies within.
    BytesByte,
    /// `(bytes, i) -> int`, the byte or -1 when `i` is out of range.
    BytesAt,
    /// `(bytes, bytes) -> int`, the first index or -1.
    BytesFind,
    /// `(bytes, i, j) -> bytes`; panics out of range.
    BytesSlice,
    /// `(bytes) -> int`: -1 when UTF-8, else the valid prefix length.
    Utf8Check,
    /// `(str) -> int`: -1 when valid hex, else the first fault.
    HexCheck,
    /// `(str) -> bytes` of a string `HexCheck` accepted.
    HexDecode,
    /// `(bytes, url, pad) -> str`
    Base64,
    /// `(str, url) -> int`: -1 when strict base64, else the first fault.
    Base64Check,
    /// `(str, url) -> bytes` of a string `Base64Check` accepted.
    Base64Decode,
    /// `(at, reason) -> str`, `invalid <kind> at <at>` (R583).
    EncodingErrorShow,
    /// `(schema, a, b) -> int`: -1, 0 or 1 by the key order of the schema.
    KeyCmp,
    /// `(list, i) -> *slots`, the new element's slots.
    ListInsert,
    /// `(list, i)`: removes element `i` without dropping it.
    ListRemove,
    /// `(list, i, j) -> list`, a shallow copy; panics out of range.
    ListSliceExact,
    /// `(str, out) -> bool`, parsing into the word at `out`.
    ParseInt,
    /// `(str, out) -> bool`, parsing into the word at `out`.
    ParseFloat,
    Math1,
    /// `(op, f64, f64) -> f64`, op indexes `lower::math::MATH2`.
    Math2,
    /// `(op, mode, f64, f64, f64) -> f64`: op 0 add, 1 sub, 2 mul, 3 div, 4 fma, 5 sqrt; mode is the
    /// `math.Round` tag (nearest, up, down, toward zero).
    Rounded,
    /// `(xs, ys or 0, mode) -> f64`: the exactly rounded sum, or dot product, of float lists.
    DotExact,
    SumF64,
    /// `(f64, f64) -> f64`
    Copysign,
    /// `(f64, f64) -> i64`: -1, 0 or 1 in the order `Ord` gives floats (7.7, #2881).
    FloatCmp,
    /// `(Str, Str) -> i64`: -1, 0 or 1 by their UTF-8 bytes.
    StrCmp,
    /// `(f64) -> bool`
    IsNan,
    /// `(f64) -> bool`
    IsInf,
    /// `(f64) -> bool`
    IsFinite,
    /// `(f64) -> f64`: `math.roundeven`, `math.round` (ties away) and `math.logb` (RFC 0172 D3, D4).
    RoundEven,
    RoundAway,
    /// `f64 -> f64`, to nearest: one instruction, so native code calls it by name and not through `Math1`.
    Sqrt,
    Logb,
    /// `(f64) -> u64`, the encoding unchanged (`math.to_bits`, RFC 0172 D9).
    F64ToBits,
    /// `(f64) -> Str`, CPython's `float.hex` (`x.hex()`, RFC 0172 D10).
    FloatHex,
    /// `(str, buf) -> bool`: `s.parse_hex_float()` into `buf[0]`, true when it parsed (D10).
    ParseHexFloat,
    /// `(u64) -> f64`, the float with that encoding (`math.from_bits`, RFC 0172 D9).
    F64FromBits,
    /// `(size, Str layout) -> List` with elements of `size` bytes, laid out as `layout` says
    /// (`yan_rt::elem`), or as images, one word a slot, when it is null.
    ListNew,
    /// `(size, Str layout, i64 n) -> List`: as `ListNew`, with `n` elements, which the program then writes.
    ListFilled,
    /// `(List, size, Str layout)`: the list holds its elements so from now on, as for `ListNew`.
    ListStoreAs,
    /// `(List, n) -> bool`: room for `n` more elements, or false when the heap has none.
    ListReserve,
    /// `(List) -> Ptr` to a new last element.
    ListPush,
    /// `(List) -> i64`
    ListLen,
    /// `(List) -> ptr`: the first element slot.
    ListData,
    /// `(List, i64, size) -> Ptr` to an element; panics `bounds`. `size` is the element's, the
    /// constant the list was made with (#3345).
    ListAt,
    /// `(List) -> List`, a copy of the slots.
    ListCopy,
    /// `(List, i64 n) -> List`: the slots `n` times over, none when `n` is not positive; panics `alloc`.
    ListRepeat,
    /// `(key words, value words, Str key schema) -> Map`.
    MapNew,
    /// `(Map, Ptr key) -> Ptr` to the entry's value slots, or null.
    MapFind,
    /// `(Map, Bytes, i64 start, i64 stop) -> Ptr`: as `MapFind`, for the key that is that part of the bytes, which has
    /// both ends.
    MapFindPart,
    /// `(Map, Ptr key, Str ty, Str shown, i64 code)`: indexing with a key of static type `ty`
    /// the map does not hold; panics `bounds` with the text of
    /// `yan_rt::panic_text::missing_key`, the key shown as the side `code` names
    /// (`yan_rt::panic_text::Side::code`) with `shown` a number's `repr`, a type name or text's
    /// content, and the fields of `yan_rt::abi::key_fields`; does not return (R884).
    MapMissing,
    /// `(Ptr key, Str schema, Str ty, Str shown, i64 code)`: indexing a sorted dict with a key it
    /// does not hold, its slots encoded as the dict key schema `schema` says; panics `bounds` as
    /// `MapMissing` does, and does not return.
    SortedMissing,
    /// `(i64 line, Str left, Str right, i64 codes) -> Str`: the message of an `assert` panic,
    /// `yan_rt::panic_text::assert`, with the sides as `codes` names them
    /// (`yan_rt::panic_text::Side::code`, left in the low byte) or, when both are null, without
    /// sides (R885).
    AssertText,
    /// `(Map, Ptr key) -> Ptr` to a new entry's value slots; the key is not in the map.
    MapPush,
    /// `(Map, Ptr key, Ptr out) -> i64`: 1 with the entry's key and value slots in `out`, or 0.
    MapRemove,
    /// `(Map) -> i64`
    MapLen,
    /// `(Map, i64) -> Ptr` to the key then value slots of an entry, in insertion order.
    MapAt,
    /// `(List, schema)`: restore heap order after an append.
    HeapUp,
    /// `(List, schema)`: heapify.
    HeapFix,
    /// `(List, schema, Ptr out) -> i64`: 1 with the least element in `out`, or 0.
    HeapPop,
    /// `(List, schema, Ptr x, Ptr out)`: push `x`, pop the least into `out`.
    HeapPushPop,
    /// `(List, schema)`: sort ascending in place.
    HeapSort,
    KeyEq,
    ListReverse,
    /// `(Str, 3 x (tag, value)) -> Str`: the chars picked by a slice (N50).
    StrSlice,
    /// `(Str, i64 start, i64 len) -> i64`: the chars in a `StrView` (4.5).
    StrViewCount,
    /// `(Str, i64 start, i64 len, i64 k) -> i64`: the byte offset in a `StrView` of its char
    /// `k`, or its byte length when `k` is past its last char.
    StrViewByte,
    /// `(Str, i64 start, i64 len) -> Str`: a new `Str` of a `StrView`'s bytes (`copy v`).
    StrViewCopy,
    /// `(ptr, i64 n) -> Str`: a new `Str` of the `n` bytes that C has at `ptr`; 0 when they are
    /// not UTF-8 or `n` is below 0 (12.7).
    StrOfC,
    /// `(Str) -> ptr`: an [`Self::Alloc`] block with the bytes of the `Str` and a NUL.
    StrToC,
    /// `(List, ptr, i64 n)`: the empty list has the `n` elements at `ptr`, which stay C's.
    ListLend,
    /// `(ptr, Str cap) -> i64`: the handler of `cap` that the `yan_world` at `ptr` grants, else a
    /// `contract` panic (12.7).
    WorldHandler,
    /// `(Str, i64 n) -> i64`: `n` when it is a char boundary of the `Str`, else -1 (RFC 0175).
    StrIndexAtByte,
    /// `(Str, i64 k) -> i64`: the byte offset of char `k`, the byte length at the char count,
    /// else -1.
    StrIndexAtChar,
    /// `(Str, i64 n) -> i64`: the boundary one char after `n`; panics `bounds`.
    StrAfter,
    /// `(Str, i64 n) -> i64`: the boundary one char before `n`; panics `bounds`.
    StrBefore,
    /// `(Str, i64 a, i64 b) -> i64`: `b - a` when `a..b` is an exact byte slice; panics `bounds`.
    StrBytes,
    /// `(Str, i64 n) -> char`: the char that starts at byte `n`; panics `bounds`.
    StrCharAtIndex,
    /// `(Str, i64 start, i64 len, i64 a, i64 b) -> i64`: `StrBytes` of a `StrView`, `a` and `b`
    /// counted from its first byte.
    StrViewBytes,
    /// `(Str, i64 start, i64 len, Str part) -> i64`: the byte offset of the first `part` in the
    /// `StrView` (a `str` is the view of all its bytes), counted from its first byte; -1 when
    /// absent.
    StrFind,
    /// `(Str, i64 start, i64 len, Str part) -> i64`: [`RtFn::StrFind`] of the last `part`.
    StrRfind,
    /// `(List, 3 x (tag, value)) -> List`: the elements picked, shallow-copied.
    ListSlice,
    /// `(i64 kind, i64 n, i64 r) -> List` of one-word elements: the number of selections, then
    /// each selection's `r` indices (`yan_rt::select`).
    Select,
    /// `(List, i64)`: set a deque's `maxlen`.
    DqLimit,
    /// `(List) -> i64`: a deque's `maxlen`, or -1.
    DqMaxlen,
    /// `(List, i64 front, Ptr x, Ptr out) -> i64`: push `x`; 1 with the element pushed out in `out`.
    DqPush,
    /// `(List, i64 front, Ptr out) -> i64`: 1 with the end element in `out`, or 0.
    DqPop,
    /// `(List, List) -> List`: append the second (consumed); the elements pushed out.
    DqExtend,
    /// `(List, i64)`: rotate right.
    DqRotate,
    /// `(List) -> List`: every element moved to a new list.
    DqTake,
    /// `(List, schema, Ptr x) -> i64`: 1 when `x` is an element.
    DqContains,
    /// `(List) -> Str`: `, maxlen=N`, or empty.
    DqSuffix,
    /// `(Map) -> Map`, a copy of the slots.
    MapCopy,
    /// `(Map)`: free the block, not its entries.
    MapFree,
    /// `(Ptr out, Str, Str)`: the slots of `Result[T, JsonError]` into `out`.
    JsonParse,
    /// `(Ptr value, Str schema) -> Str`
    JsonDump,
    /// `(Ptr slots) -> Str`: the text of a `JsonError`.
    JsonErrorShow,
    /// `(Ptr out, Str, i64 max_depth, i64 float)`: the slots of `Result[Value, JsonError]`, or
    /// of `Result[float, JsonError]` when `float` is 1.
    JsonParseValue,
    /// `(Ptr value, i64 tag, i64 indent) -> Str`: `indent` counts when `tag` is 0.
    JsonDumpValue,
    /// `(src, path, col) -> i64`: the line where the value at `path` starts, or its column.
    JsonPosition,
    /// `(Ptr out, Str, Str, Str)`: the slots of `Result[list[T], CsvError]` into `out`.
    CsvParse,
    /// `(List rows, Str delimiter, Str schema) -> Str`
    CsvDump,
    /// `(Ptr slots) -> Str`: the text of a `CsvError`.
    CsvErrorShow,
    /// `(Ptr out, Ptr value, Str schema, i64 start) -> i64`: the value after the `Wire` round
    /// trip into `out`; 0, or 1 when the codec rejects it. A rejected start argument panics.
    WireRoundtrip,
    /// `(words) -> Ptr` to that many zeroed words.
    Alloc,
    /// `Alloc` whose words have no value until a write gives them one, which the checked machine
    /// holds a program to (`ub(6)`).
    AllocUninit,
    /// `(size, align) -> Ptr` to a block of the process's heap, its bytes unset, or 0 when it has
    /// none left (`core.mem.Global`, 5.5).
    HeapAlloc,
    /// `(Ptr, size, align, new size) -> Ptr`: the block of the heap with its first bytes kept, or
    /// 0 when the heap has none left and the old block stays.
    HeapRemap,
    /// `(Ptr, size, align)`: give a block back to the heap.
    HeapFree,
    /// `(from, to, n)`: the first `n` bytes of one block into another, written or not.
    HeapCopy,
    /// `(ask, context, release)`: a handler of `alloc` is bound, the closure in `context` that the C
    /// entry `ask` calls and `release` drops (`lower/callback.rs`, RFC 0249).
    HeapBind,
    /// The innermost [`RtFn::HeapBind`] of the task ends.
    HeapUnbind,
    /// `(on)`: what the runtime allocates is the process's (1), or the bound handler's again (0),
    /// around a call that is no operation on a value (`crate::heap`).
    HeapHost,
    /// `(call, context)`: the closure in `context`, which the C entry `call` runs, is the program's
    /// `abort` handler (17.1, RFC 0251).
    AbortBind,
    /// `(index, words) -> Ptr`: the block of the module's top-level `Lazy` `index`, `words`
    /// zeroed words the first time, kept until the process exits (RFC 0139 D2).
    LazySlot,
    /// `(index)`: waits while another thread runs the initializer of the top-level `Lazy` `index`.
    LazyWait,
    /// `(of)`: the initializer of the top-level `Lazy` of index `of - 1` starts on this thread, or
    /// with 0 the last one has ended and its value is set; the blocks it takes meanwhile hold the
    /// item's value.
    LazyInit,
    /// `(words, drop thunk, copy thunk) -> Ptr`: an owned closure environment.
    ClosureAlloc,
    /// `(Ptr) -> Ptr`: a copy of a closure environment that owns its own captures, through
    /// the environment's copy thunk (RFC 0173 D4); null is copied to null.
    ClosureCopy,
    /// `(Str)`: free the block; a literal's block is left alone.
    StrFree,
    /// `(List)`: free the block, not its elements.
    ListFree,
    /// `(Ptr)`: free a closure's captures block; null is ignored.
    EnvFree,
    /// `(Ptr)`: the body of a `once` closure takes its captures out of its environment on entry
    /// (4.6): the block's drop and copy thunks are cleared, so freeing it frees only the block.
    EnvTake,
    /// `() -> Ptr`: an empty arena.
    ArenaNew,
    /// `(Ptr arena, words, Ptr drop) -> Ptr` to that many zeroed words, owned by the arena. `drop`
    /// is a `Drop` thunk for the slot's value, or 0 when it holds no heap blocks.
    ArenaAlloc,
    /// `(Ptr arena)`: drop each slot's value with its thunk, then free the slots and the arena.
    ArenaFree,
    /// `(cap, words, layout) -> i64`: the receiver handle of a new channel.
    ChanNew,
    /// `(sender, Ptr slots, words, layout, in_task) -> i64`: 1 when it parked the task, 2 when the task is
    /// cancelled.
    ChanSend,
    /// `(receiver, Ptr out, words, layout, in_task) -> i64`: the oldest element's slots into `out`; 1 and 2
    /// as for `ChanSend`.
    ChanRecv,
    /// `ChanSend` that never parks: 4 when the channel has no room.
    ChanTrySend,
    /// `ChanRecv` that never parks: 4 when open and empty, 3 when closed.
    ChanTryRecv,
    /// `(Ptr word, expected, order, in_task) -> i64`: `Atomic.wait` on a 32-bit word (RFC 0089);
    /// 1 when it parked the task, 2 when the task is cancelled, as for `ChanRecv`.
    FutexWait,
    /// `(op, word, in_task) -> i64`, in a build for `yan test --explore` alone (18.4): 1 when it
    /// parked the task, as for `ChanRecv`. Op 0 yields before a synchronizing operation, op 1
    /// waits while the lock flag at `word` is taken, and op 2 says that a lock was released.
    Explore,
    /// `(Ptr word, count)`: release up to `count` tasks parked on the word.
    FutexNotify,
    /// `(Ptr keys, Ptr at, Ptr out, in_task) -> i64`: `select_wait`'s ready arm into `out`; 1, 2
    /// and the actor status as for `ChanRecv`.
    SelectWait,
    /// `(end, Ptr out, words, layout, sender) -> i64`: on the channel's last end, move the oldest queued element
    /// into `out` and return 1; else 0.
    ChanDrain,
    /// `(receiver, layout)`: drop a receiver.
    ChanDrop,
    /// `ChanDrop` of a `Sender`: the last one closes the channel.
    ChanDropSender,
    /// `(receiver, layout)`: a new receiver of the same channel.
    ChanClone,
    ChanCloneSender,
    /// `(n, can_yield) -> handle`: enter a `par concurrent` of `n` tasks.
    ParBegin,
    /// `(handle) -> i64`: the task to run next, the task count when all are done, or past it
    /// when the block yields to its enclosing task.
    ParNext,
    /// `(handle)`: the running task's branch ended.
    ParTaskEnd,
    /// `(kind)`: the task about to leave the function fails (1), or fails `Cancelled` (2).
    /// Without it, it returns (0).
    ParExitKind,
    /// `(handle) -> i64`: the running task leaves the function and cancels the others; 1 if
    /// its result replaces the one kept so far: the first, or a lower-index failure that is
    /// not `Cancelled` (R394).
    ParCancel,
    /// `(handle)`: leave the block.
    ParEnd,
    /// `(n) -> i64`: 1 when the plain `par` of `n` arms runs on the pool (`yan_rt::pool`), 0 when
    /// it runs inline.
    PoolBegin,
    /// `(frame, n) -> i64`: run the arms of a plain `par` on the pool and wait for all of them.
    /// Words `0..n` of `frame` are the arms' code addresses, each `(frame) -> i64`: 0 on falling
    /// out of its end, else the code of the exit it left by. Returns the code of the lowest arm
    /// that left, 0 when none did.
    PoolRun,
    /// `(n) -> i64`: at the start of an arm that changes what names outside its block own, after
    /// the first `n` arms have ended or left; 1 when an arm before it left, so it must not run.
    PoolWait,
    /// `() -> Ptr`: the address of the word that is not 0 once an arm before the running one has
    /// left, which the running one reads atomically where it can go on for long (`poll`).
    PoolFlag,
    /// `()`: the running arm stops, since one before it left. It unwinds to its worker.
    PoolStop,
    /// `() -> int`: 1 where the values that `main` leaves must go back to the heap although the program ends, since
    /// someone looks at it (`yan_rt::heap::frees_at_exit`).
    FreesAtExit,
    /// `()`: a plain `par` begins; what its arms write is held to its join (`yan_rt::held`,
    /// R1515). The pool pass puts it after each fork.
    HoldBegin,
    /// `()`: the innermost plain `par` joined or was left by `?`, `fail` or `return`; what it held
    /// is written, or held by the block around it. The pool pass puts it after each join and
    /// each exit.
    HoldEnd,
    /// `(state, words, capacity, policy, restart, thunk, code, env, drop) -> actor`
    /// (`yan_rt::actor`); `drop` (a [`Operand::CFunc`] drop thunk, or 0) drops the state when the
    /// actor stops.
    ActorSpawn,
    /// `(actor, out, in_task) -> status`: a handler takes the state.
    ActorTake,
    /// `(actor, state)`: the state goes back.
    ActorPut,
    /// `(actor, state) -> starts`: a `@reentrant` handler lends the state back.
    ActorLend,
    /// `(actor, starts, out, in_task) -> status`: a `@reentrant` handler takes it back.
    ActorRetake,
    /// `(actor, state) -> bool`: a handler call ends; whether its failure stops the actor.
    ActorGive,
    /// `(actor, thunk, code, env, args, drop, in_task) -> status`: enqueue a message; `drop` (a
    /// [`Operand::CFunc`] drop thunk, or 0) drops the arguments of a message yan-rt disposes of.
    ActorSend,
    /// `(i) -> u64`: a work slot.
    ActorArg,
    /// `()`: the message in the work slots ran.
    ActorRan,
    /// `() -> bool`: an idle actor's message into the work slots.
    ActorIdle,
    /// `(actor, shown failure)`: a handler failed.
    ActorCrash,
    /// `(actor) -> kind`: why a stopped actor stopped, 1 `Shutdown` or 2 `Crashed`.
    ActorReason,
    /// `(actor) -> str`: the shown failure of a crashed actor.
    ActorReasonText,
    /// `() -> bool`: the next restart into the work slots.
    ActorRestartNext,
    /// `(actor, state)`: a restarted actor's new state.
    ActorRestarted,
    /// `(low, strategy, intensity, period) -> low`: open a supervisor scope.
    SupBegin,
    /// `()`: end the innermost supervisor scope.
    SupEnd,
    /// `(depth)`: end the scopes past `depth`.
    SupEndTo,
    /// `(low, hi, lo) -> low`: open a deadline scope ending at the instant `(hi, lo)`.
    DeadlineBegin,
    /// `(low, hi, lo) -> low`: as `DeadlineBegin`, for a `shield`: the instant replaces the
    /// deadline in force and cancellation of the enclosing `par` blocks is held (R811).
    ShieldBegin,
    /// `() -> i64`: 1 once, when the deadline an operation last read was a shield's own (R812).
    ShieldHit,
    /// `()`: end the innermost deadline scope.
    DeadlineEnd,
    /// `(depth)`: end the deadline scopes past `depth`.
    DeadlineEndTo,
    /// `() -> id`: the innermost cancel scope open in the running task (`std.scope`, 9.4).
    ScopeCurrent,
    /// `(id, hi, lo)`: drain the scope, if it is open, to be cancelled after the grace `(hi, lo)`.
    ScopeDrain,
    /// `(id) -> bool`: the scope, or one around it, is draining.
    ScopeDraining,
    /// `(lib Str, symbol Str, kind word, 8 ints, 8 f64s) -> i64`: a foreign function; the kind
    /// word is `yan_rt::ffi::kind_word`.
    FfiCall,
    /// As `FfiCall`, `-> f64`.
    FfiCallF64,
    /// `(Str link, Str symbol, kind, Ptr block, words, returns) -> i64`: a call that passes or
    /// returns a record by value, with its registers in `block` (`yan_rt::ffi::record`).
    FfiCallRecord,
    /// `() -> i64`: the error slot the last `FfiCall` with the `SAVE` bit left (RFC 0135 D1).
    FfiCode,
    /// `(nodes, seed, Ptr plan) -> sim`: a `sim` cluster (RFC 0063 D3).
    SimNew,
    /// `(low, sim) -> low`: `with cluster = sim`, a supervisor scope with each node's root.
    SimBegin,
    /// `() -> List[Node]`: the bound cluster's nodes.
    ClusterNodes,
    /// `() -> Node`: the node the calling task runs on (D1).
    ClusterSelfNode,
    /// `(Node)`: the calling task runs on that node until `ClusterLeave`.
    ClusterPlace,
    /// `()`: the calling task returns from the node it was placed on.
    ClusterLeave,
    /// `(actor)`: the request message of a call through `Remote` (D5).
    ClusterReach,
    /// `(actor)`: the message of a send through `Remote`.
    ClusterFaultSend,
    /// `(depth, seed, steps)`: the `pct` scheduler of later `par concurrent` blocks.
    SimPct,
    /// `()`: `proc.run` outside a `fake_proc` handler stops.
    ProcAmbient,
    /// `()`: whether the last call through `Remote` got its reply.
    ClusterReplied,
    /// `(out, trace, machines)`: the `TraceVerdict` of `check_trace` into `out`.
    SimCheck,
    /// `(actor, channel)`: the channel gets a `Stopped` when the actor stops.
    ClusterMonitor,
    /// `(name, type) -> group`: the handle of the named group, whose element type identity is
    /// `type` (RFC 0176 D2).
    ClusterGroup,
    /// `(group, member)`
    GroupJoin,
    /// `(group, member)`
    GroupLeave,
    /// `(group) -> list`
    GroupMembers,
    /// `(status)`: a send through `Remote` whose argument was rejected fails `SchemaMismatch`.
    ClusterSendMismatch,
    /// `(mismatch)`: a call through `Remote` whose argument was rejected ends.
    ClusterAdmit,
    /// `(mismatch) -> lost`: the reply message of a call through `Remote`.
    ClusterArrive,
    /// `(resource, bound, clause) -> token`: start a `cost` counter (R610); 0 steps, 1 alloc.
    CostBegin,
    /// `(token)`: end the counters started since `token`.
    CostEnd,
    /// `(resource, n)`: count `n`; panics `contract` past a running bound.
    CostCount,
    /// `(kind, bound) -> u64`: the next choice of the running property test case
    /// (`prop_choice`, `yan_core::arbitrary::kind`), which only the derived generators call
    /// (#4092). Only the checked machine binds it.
    PropChoice,
    /// `(f64)`: `std.test.target` in a property test case lowered by
    /// [`lower_property_case`]. Only the checked machine binds it.
    PropTarget,
    /// `(bool)`: `std.test.assume` in a property test case lowered by
    /// [`lower_property_case`]; `False` discards the case. Only the checked machine binds it.
    PropAssume,
}

impl RtFn {
    /// Whether a call may run on a pool worker (`pool`): it touches no thread-local state that
    /// a worker would not share with its forking thread, no handler and no I/O but `print` and
    /// `eprint`, which the pool holds for the join (`yan-rt/src/pool.rs`). The hook calls around
    /// a recorded operation are safe because the pool does not start while a recorder or
    /// `replay` is on, so they take the live path, which keeps its state on the worker's thread.
    /// A list of what is safe, so a new `RtFn` is refused until it is audited (RFC 0086 D4).
    pub fn pool_safe(self) -> bool {
        use RtFn::*;
        matches!(
            self,
            Concat
                | Print
                | Eprint
                | HoldBegin
                | HoldEnd
                | HookArg
                | HookBegin
                | HookEnd
                | HookEndF
                | HookOut
                | HookOutF
                | HookPick
                | HookPermute
                | ReplayDiv
                | RandSeeded
                | RandSeededAt
                | RandState
                | RandRestore
                | FaultSim
                | FaultNever
                | FaultMaybe
                | RandSplit
                | RandTake
                | RandBranch
                | RandNext
                | RandF64
                | RandBelow
                | ShowI64
                | ShowU64
                | ShowPtr
                | ShowF64
                | DivI64
                | DivU64
                | ShowBool
                | Repr
                | StrEq
                | StrRepeat
                | ShowFixed
                | ShowFloat
                | GraphemeCount
                | StrPartition
                | CharCount
                | StrViewCount
                | StrViewByte
                | StrIndexAtByte
                | StrIndexAtChar
                | StrAfter
                | StrBefore
                | StrBytes
                | StrCharAtIndex
                | StrViewBytes
                | StrFind
                | StrRfind
                | StrViewCopy
                | StrOfC
                | StrToC
                | ListLend
                | ByteLen
                | IntOf
                | FloatOf
                | TruncF64
                | RoundF64
                | IntToF64
                | AbsI64
                | AbsF64
                | Floor
                | Ceil
                | TruncF
                | NextUp
                | NextDown
                | Fmod
                | Pown
                | Pow
                | Ldexp
                | FrexpM
                | FrexpE
                | RemquoQ
                | StrSplit
                | StrSplitLines
                | StrPieceFrom
                | StrPieceTo
                | StrPiece
                | StrUpper
                | StrLower
                | StrStrip
                | StrStarts
                | StrEnds
                | StrContains
                | StrContainsChar
                | StrReplace
                | StrJoin
                | BytesOfStr
                | BytesFromStr
                | RegexCheck
                | RegexEscape
                | RegexSplit
                | RegexSub
                | RegexFind
                | RegexFindAll
                | RegexGroupCount
                | RegexNoGroup
                | CharStr
                | StrChars
                | CharAt
                | CharPred
                | StrPred
                | StrCount
                | ChrCheck
                | BytesFromList
                | BytesFree
                | BytesCopy
                | BytesSet
                | BytesPush
                | BytesExtend
                | BytesPop
                | BytesClear
                | BytesLen
                | BytesData
                | BytesConcat
                | BytesToList
                | BytesStarts
                | BytesEnds
                | BytesHex
                | BytesLossy
                | BytesRepr
                | BigFromInt
                | BigBin
                | BigCmp
                | BigShift
                | BigPow
                | BigNot
                | BigBits
                | BigStr
                | BigToF64
                | BigToI64
                | BigTruncF64
                | BytesIndex
                | BytesByte
                | BytesAt
                | BytesFind
                | BytesSlice
                | Utf8Check
                | HexCheck
                | HexDecode
                | Base64
                | Base64Check
                | Base64Decode
                | EncodingErrorShow
                | KeyCmp
                | ListInsert
                | ListRemove
                | ListSliceExact
                | ParseInt
                | ParseFloat
                | Math1
                | Math2
                | Rounded
                | DotExact
                | SumF64
                | Copysign
                | FloatCmp
                | StrCmp
                | IsNan
                | IsInf
                | IsFinite
                | RoundEven
                | RoundAway
                | Sqrt
                | Logb
                | F64ToBits
                | FloatHex
                | ParseHexFloat
                | F64FromBits
                | ListNew
                | ListFilled
                | ListStoreAs
                | ListPush
                | ListReserve
                | ListLen
                | ListData
                | ListAt
                | ListCopy
                | ListRepeat
                | MapNew
                | MapFind
                | MapFindPart
                | MapMissing
                | SortedMissing
                | AssertText
                | MapPush
                | MapRemove
                | MapLen
                | MapAt
                | HeapUp
                | HeapFix
                | HeapPop
                | HeapPushPop
                | HeapSort
                | KeyEq
                | ListReverse
                | StrSlice
                | ListSlice
                | Select
                | DqLimit
                | DqMaxlen
                | DqPush
                | DqPop
                | DqExtend
                | DqRotate
                | DqTake
                | DqContains
                | DqSuffix
                | MapCopy
                | MapFree
                | JsonParse
                | JsonDump
                | JsonErrorShow
                | JsonParseValue
                | JsonDumpValue
                | JsonPosition
                | CsvParse
                | CsvDump
                | CsvErrorShow
                | Alloc
                | AllocUninit
                | StrFree
                | ListFree
                | EnvFree
                | EnvTake
        )
    }

    /// Whether it is an operation on values, whose blocks the bound handler of `alloc` serves. The
    /// memory of any other is the process's (RFC 0249 D4). A list of these, so a new `RtFn` leaves
    /// a handler alone until it is audited.
    pub fn serves(self) -> bool {
        use RtFn::*;
        matches!(
            self,
            Concat
                | ShowI64
                | ShowU64
                | ShowPtr
                | ShowF64
                | DivI64
                | DivU64
                | ShowBool
                | Repr
                | StrEq
                | StrRepeat
                | ShowFixed
                | ShowFloat
                | GraphemeCount
                | StrPartition
                | CharCount
                | ByteLen
                | IntOf
                | FloatOf
                | TruncF64
                | RoundF64
                | IntToF64
                | AbsI64
                | AbsF64
                | Floor
                | Ceil
                | TruncF
                | NextUp
                | NextDown
                | Fmod
                | Pown
                | Pow
                | Ldexp
                | FrexpM
                | FrexpE
                | RemquoQ
                | StrSplit
                | StrSplitLines
                | StrPieceFrom
                | StrPieceTo
                | StrPiece
                | StrUpper
                | StrLower
                | StrStrip
                | StrStarts
                | StrEnds
                | StrContains
                | StrContainsChar
                | StrReplace
                | StrJoin
                | BytesOfStr
                | BytesFromStr
                | CharStr
                | StrChars
                | CharAt
                | CharPred
                | StrPred
                | StrCount
                | ChrCheck
                | PathNew
                | PathOp
                | PathWith
                | PathJoin
                | PathIsAbsolute
                | PathStartsWith
                | PathRelativeTo
                | PathParts
                | PathWinPart
                | PathToPosix
                | WinPathEq
                | BytesFromList
                | BytesFree
                | BytesCopy
                | BytesSet
                | BytesPush
                | BytesExtend
                | BytesPop
                | BytesClear
                | BytesLen
                | BytesData
                | BytesConcat
                | BytesToList
                | BytesStarts
                | BytesEnds
                | BytesHex
                | BytesLossy
                | BytesRepr
                | BigFromInt
                | BigBin
                | BigCmp
                | BigShift
                | BigPow
                | BigNot
                | BigBits
                | BigStr
                | BigToF64
                | BigToI64
                | BigTruncF64
                | TimeOp
                | WideOp
                | WideToF64
                | WideTruncF64
                | WideConv
                | TimeF64
                | TimeShow
                | BytesIndex
                | BytesByte
                | BytesAt
                | BytesFind
                | BytesSlice
                | Utf8Check
                | HexCheck
                | HexDecode
                | Base64
                | Base64Check
                | Base64Decode
                | EncodingErrorShow
                | KeyCmp
                | ListInsert
                | ListRemove
                | ListSliceExact
                | ParseInt
                | ParseFloat
                | Math1
                | Math2
                | Rounded
                | DotExact
                | SumF64
                | Copysign
                | FloatCmp
                | StrCmp
                | IsNan
                | IsInf
                | IsFinite
                | RoundEven
                | RoundAway
                | Sqrt
                | Logb
                | F64ToBits
                | FloatHex
                | ParseHexFloat
                | F64FromBits
                | ListNew
                | ListFilled
                | ListStoreAs
                | ListReserve
                | ListPush
                | ListLen
                | ListData
                | ListAt
                | ListCopy
                | ListRepeat
                | MapNew
                | MapFind
                | MapFindPart
                | MapMissing
                | SortedMissing
                | AssertText
                | MapPush
                | MapRemove
                | MapLen
                | MapAt
                | HeapUp
                | HeapFix
                | HeapPop
                | HeapPushPop
                | HeapSort
                | KeyEq
                | ListReverse
                | StrSlice
                | StrViewCount
                | StrViewByte
                | StrViewCopy
                | StrOfC
                | StrToC
                | ListLend
                | StrIndexAtByte
                | StrIndexAtChar
                | StrAfter
                | StrBefore
                | StrBytes
                | StrCharAtIndex
                | StrViewBytes
                | StrFind
                | StrRfind
                | ListSlice
                | Select
                | DqLimit
                | DqMaxlen
                | DqPush
                | DqPop
                | DqExtend
                | DqRotate
                | DqTake
                | DqContains
                | DqSuffix
                | MapCopy
                | MapFree
                | JsonParse
                | JsonDump
                | JsonErrorShow
                | JsonParseValue
                | JsonDumpValue
                | JsonPosition
                | CsvParse
                | CsvDump
                | CsvErrorShow
                | Alloc
                | AllocUninit
                | HeapAlloc
                | HeapRemap
                | HeapFree
                | HeapCopy
                | HeapBind
                | HeapUnbind
                | HeapHost
                | LazyWait
                | LazyInit
                | ClosureAlloc
                | ClosureCopy
                | StrFree
                | ListFree
                | EnvFree
                | EnvTake
                | ArenaNew
                | ArenaAlloc
                | ArenaFree
                | FfiCall
                | FfiCallF64
                | FfiCallRecord
        )
    }

    /// Whether the call makes one `alloc` (R925): a fresh `Str` or `List`, or a `List` grown.
    pub fn allocates(self) -> bool {
        matches!(
            self,
            RtFn::Concat
                | RtFn::ZoneId
                | RtFn::EnvArgs
                | RtFn::EnvVar
                | RtFn::EnvVars
                | RtFn::StrUpper
                | RtFn::StrLower
                | RtFn::StrStrip
                | RtFn::StrReplace
                | RtFn::StrJoin
                | RtFn::StrPiece
                | RtFn::ReadLine
                | RtFn::ReadAll
                | RtFn::FsRead
                | RtFn::FsListDir
                | RtFn::FsReadOs
                | RtFn::FsReadDir
                | RtFn::FsReason
                | RtFn::FsFailedAt
                | RtFn::ShowI64
                | RtFn::ShowU64
                | RtFn::ShowPtr
                | RtFn::ShowF64
                | RtFn::FloatHex
                | RtFn::ShowFixed
                | RtFn::ShowFloat
                | RtFn::ShowBool
                | RtFn::Repr
                | RtFn::AssertText
                | RtFn::ListSliceExact
                | RtFn::StrViewCopy
                | RtFn::StrOfC
                | RtFn::StrToC
                | RtFn::Base64
                | RtFn::Base64Decode
                | RtFn::EncodingErrorShow
                | RtFn::HexDecode
                | RtFn::BytesSlice
                | RtFn::BytesOfStr
                | RtFn::BytesFromStr
                | RtFn::RegexCheck
                | RtFn::RegexEscape
                | RtFn::RegexSplit
                | RtFn::RegexSub
                | RtFn::RegexFind
                | RtFn::RegexFindAll
                | RtFn::CharStr
                | RtFn::StrChars
                | RtFn::PathNew
                | RtFn::PathOp
                | RtFn::PathWith
                | RtFn::PathJoin
                | RtFn::PathRelativeTo
                | RtFn::PathParts
                | RtFn::PathWinPart
                | RtFn::PathToPosix
                | RtFn::BytesFromList
                | RtFn::BytesCopy
                | RtFn::BytesConcat
                | RtFn::BytesToList
                | RtFn::BytesHex
                | RtFn::BytesLossy
                | RtFn::BytesRepr
                | RtFn::BigFromInt
                | RtFn::BigBin
                | RtFn::BigShift
                | RtFn::BigPow
                | RtFn::BigNot
                | RtFn::BigStr
                | RtFn::BigTruncF64
                | RtFn::TimeShow
                | RtFn::ListNew
                | RtFn::ListFilled
                | RtFn::ListPush
                | RtFn::ListCopy
                | RtFn::ListRepeat
                | RtFn::Select
                | RtFn::MapNew
                | RtFn::MapPush
                | RtFn::MapCopy
                | RtFn::JsonDump
                | RtFn::JsonErrorShow
                | RtFn::JsonDumpValue
                | RtFn::CsvDump
                | RtFn::CsvErrorShow
        )
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Jump(BlockId),
    Branch {
        cond: Operand,
        then: BlockId,
        els: BlockId,
    },
    /// To `targets[on]`, or to `otherwise` when `on` is not an index of `targets`.
    Switch {
        on: Local,
        targets: Vec<BlockId>,
        otherwise: BlockId,
    },
    Return(Vec<Operand>),
    TailCall {
        func: FuncId,
        args: Vec<Operand>,
    },
    /// A tail call of a code address with the tail convention and these slot types, whose
    /// results are this function's (`become` of a closure).
    TailCallIndirect {
        code: Operand,
        args: Vec<Operand>,
        params: Vec<Ty>,
        ret: Vec<Ty>,
    },
    /// A panic raised at this site: a kind of 8.3 or a site key of `yan_rt::panic_text`, which
    /// gives its message.
    Panic(&'static str),
    /// A panic at this site, as for `Panic`, with named scalar operands (R796): each field is a
    /// name (a `Str` literal) and its value. `msg`, a `Str`, is the message in place of the one
    /// the site and the fields give, for a message that shows values the fields leave out (an
    /// `assert`'s line and sides, R885).
    PanicFields {
        kind: &'static str,
        fields: Vec<(Operand, Operand)>,
        msg: Option<Operand>,
    },
    /// The branches of a `par concurrent` as tasks, then `join`. This and the next three exist
    /// only between lowering and the task transform (RFC 0043).
    Par {
        tasks: Vec<BlockId>,
        join: BlockId,
    },
    /// The running task yields; it continues at `resume`.
    Suspend {
        resume: BlockId,
    },
    /// The running task's branch ended.
    TaskEnd,
    /// The running task leaves the function, and if the block keeps its result (R394) the block
    /// continues at `drops` once every task ended: the drops of the enclosing frame, run once.
    Unwind {
        drops: BlockId,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub insts: Vec<Inst>,
    /// The source line of each instruction (0: none); same length as `insts`.
    pub lines: Vec<u32>,
    pub term: Term,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Func {
    pub name: String,
    /// An `unsafe fn`: a failed `requires` is a `ub(16)` report under `--ub` (RFC 0076 D5).
    pub unsafe_fn: bool,
    /// The type whose `Allocator` method this is, named as the trait names it. The machine holds
    /// it to the trait's contracts (R1284); no backend reads it.
    pub allocator: Option<String>,
    /// The first `params` locals are the parameters, in order.
    pub params: u32,
    /// The parameter slots passed `inout`, ascending: each comes in as a parameter and its final
    /// value goes back as one of the last `inout.len()` results, in this order (printed `inout`).
    pub inout: Vec<Local>,
    /// The result slots, then the final value of each `inout` slot. Every function uses the tail
    /// convention, and results that [`returns_by_area`] puts in memory come back through an area
    /// the caller passes.
    pub ret: Vec<Ty>,
    pub locals: Vec<Ty>,
    /// Values that live in memory, because their address is taken (`Inst::AddrOf`).
    pub pinned: Vec<Pin>,
    /// The locals that hold a list from where they are first written for as long as they are used, on
    /// every path: those of a name of a list type, or of such a field of its record. The checker
    /// refuses a name that may be unset or moved (4.1). A slot of a sum is none of them, since another
    /// case leaves it empty, and its test may come after. A backend may read the start of such a
    /// list before a loop that only some turns take an element of it in.
    pub lists: Vec<Local>,
    /// Block 0 is the entry.
    pub blocks: Vec<Block>,
}

impl Func {
    /// Whether it goes over a value that holds others of its type, to drop, copy, show or compare
    /// them, and so was made for no function of the program.
    pub fn is_walk(&self) -> bool {
        self.name.starts_with("knot.")
    }

    /// The jumps that end a turn of a loop, each from a block to one it came from: at least one on
    /// each cycle.
    pub fn back_edges(&self) -> Vec<(BlockId, BlockId)> {
        poll::back_edges(self)
    }

    /// Whether it is the entry of a program whose `main` can fail, which calls `main` and shows
    /// what it failed with.
    pub fn is_wrapper(&self) -> bool {
        self.name == "yan.main"
    }
}

impl RtFn {
    /// Whether it calls a C function of the program's choice.
    pub fn calls_c(self) -> bool {
        matches!(self, RtFn::FfiCall | RtFn::FfiCallF64 | RtFn::FfiCallRecord)
    }
}

/// A value in memory: its size, and each of its locals' cells. A `unit` local has none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pin {
    pub size: u32,
    /// Whether it is a key that only the runtime's lookups see: nothing keeps its address, so its
    /// function runs where one that gives the address of a value to the program may not.
    pub key: bool,
    pub slots: Vec<(Local, Cell)>,
}

impl Func {
    /// Keeps of `lists` those that an element is taken of.
    pub(crate) fn keep_read_lists(&mut self) {
        let mut read = std::collections::HashSet::new();
        for i in self.blocks.iter().flat_map(|b| &b.insts) {
            if let Inst::Rt {
                f: RtFn::ListAt,
                args,
                ..
            } = i
                && let Operand::Local(l) = args[0]
            {
                read.insert(l);
            }
        }
        self.lists.retain(|l| read.contains(l));
    }
}

impl Pin {
    /// The same of the locals that `to` gives.
    pub fn renamed(&self, to: impl std::ops::Fn(Local) -> Local) -> Pin {
        Pin {
            slots: self.slots.iter().map(|(l, at)| (to(*l), *at)).collect(),
            ..*self
        }
    }

    /// Whether it is one word a local, in order.
    pub fn is_words(&self) -> bool {
        self.size as usize == 8 * self.slots.len()
            && (self.slots.iter().zip(0..)).all(|((_, at), i)| *at == Cell::word(i))
    }
}

impl Func {
    /// The locals in memory.
    pub fn pinned_locals(&self) -> impl Iterator<Item = Local> {
        self.pinned.iter().flat_map(|p| &p.slots).map(|(l, _)| *l)
    }
}

/// Results that are not `unit` beyond this many come back through a caller-provided return area:
/// the tail convention has only a few result registers and aarch64 rejects more.
pub const MAX_REG_RETS: usize = 4;

/// Whether a function with results `ret` returns them through a caller-provided area.
pub fn returns_by_area(ret: &[Ty]) -> bool {
    ret.iter().filter(|t| **t != Ty::Unit).count() > MAX_REG_RETS
}

impl Program {
    /// Whether an export takes a `yan_world` (12.7).
    pub fn takes_world(&self) -> bool {
        self.exports.iter().any(|e| e.world)
    }

    /// Whether C gets a function of the program to call (12.5).
    pub fn calls_back(&self) -> bool {
        let insts = self.funcs.iter().flat_map(|f| &f.blocks);
        insts.flat_map(|b| &b.insts).any(|i| {
            matches!(i, Inst::Rt { f, args, .. }
                if f.calls_c() && matches!(args[2], Operand::Int(k) if yan_rt::ffi::code_mask(k as i64) != 0))
        })
    }

    /// Which functions have a C-ABI entry: those some [`Operand::CFunc`] names, which yan-rt
    /// calls, and the [`Self::exports`].
    pub fn c_entries(&self) -> Vec<bool> {
        let mut out = vec![false; self.funcs.len()];
        for e in &self.exports {
            if let Some(c) = out.get_mut(e.func as usize) {
                *c = true;
            }
        }
        let blocks = self.funcs.iter().flat_map(|f| &f.blocks);
        for b in blocks {
            let ops = b.insts.iter().flat_map(validate::operands);
            for o in ops.chain(validate::term_operands(&b.term)) {
                if let Operand::CFunc(g) = o
                    && let Some(e) = out.get_mut(*g as usize)
                {
                    *e = true;
                }
            }
        }
        out
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Program {
    pub funcs: Vec<Func>,
    /// Takes no arguments and returns `unit`: a failing `main` is wrapped (`lower/entry.rs`).
    /// None in a library, whose exports C calls.
    pub main: Option<FuncId>,
    /// What C calls by name (12.7).
    pub exports: Vec<Export>,
    pub strings: Vec<String>,
}

impl Program {
    /// Has `main`, or each export of a library, first name the build that a trace's header carries
    /// (7.6), where a trace of this program is read: its edition, and the identity hashes of its
    /// root items.
    pub fn name_build(&mut self, edition: &str, roots: &[String]) {
        let part = |i: &Inst| {
            matches!(
                i,
                Inst::Rt {
                    f: RtFn::RecPart,
                    ..
                }
            )
        };
        let mut blocks = self.funcs.iter().flat_map(|f| &f.blocks);
        if !blocks.any(|b| b.insts.iter().any(part)) {
            return;
        }
        let at = self.strings.len() as u32;
        self.strings.extend([edition.to_owned(), roots.join("\n")]);
        for f in self.roots() {
            let entry = &mut self.funcs[f as usize].blocks[0];
            entry.lines.insert(0, 0);
            entry.insts.insert(
                0,
                Inst::Rt {
                    dst: None,
                    f: RtFn::RecBuild,
                    args: vec![Operand::Str(at), Operand::Str(at + 1)],
                },
            );
        }
    }

    /// The functions that the program starts at: `main`, or what C calls of a library.
    pub fn roots(&self) -> Vec<FuncId> {
        match self.main {
            Some(main) => vec![main],
            None => self.exports.iter().map(|e| e.func).collect(),
        }
    }
}

/// What a module is compiled into.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Made {
    /// It starts at the module's `main`.
    #[default]
    Program,
    /// C has the `main`, and calls the module's exports (12.7).
    Library,
}

/// A function that has the C name `symbol`: it takes and gives what the C signature says.
#[derive(Clone, Debug, PartialEq)]
pub struct Export {
    pub symbol: String,
    pub func: FuncId,
    /// C passes a `yan_world` first.
    pub world: bool,
}
