//! Canonical mnemonics for the MIR text format (RFC 0097 D5). One table per enum: the printer
//! reads `mnemonic`, the parser reads `from_mnemonic`. Runtime calls print as `rt.<mnemonic>`,
//! and their table also gives each one's arity (`RtFn::arity`).

use crate::{ArmEvent, AtomicOp, MemOrder, RtFn, ScalarOp};

macro_rules! mnemonics {
    ($ty:ident { $($v:ident = $name:literal,)* } $(; $($extra:pat => $en:literal),*)?) => {
        impl $ty {
            pub const MNEMONICS: &[(&str, $ty)] = &[$(($name, $ty::$v)),*];

            pub fn mnemonic(self) -> &'static str {
                match self {
                    $($ty::$v => $name,)*
                    $($($extra => $en,)*)?
                }
            }

            pub fn from_mnemonic(s: &str) -> Option<$ty> {
                match s {
                    $($name => Some($ty::$v),)*
                    _ => None,
                }
            }
        }
    };
}

/// [`mnemonics!`] for [`RtFn`], with each runtime function's arity beside its mnemonic: the
/// operands an `Inst::Rt` passes it. This table is the one place that says how many: the
/// validator checks calls against it (I104), the machine refuses a call that disagrees, and the
/// cranelift backend's signature table is tested against it.
macro_rules! rt_fns {
    { $($v:ident = $name:literal / $arity:literal,)* } => {
        mnemonics!(RtFn { $($v = $name,)* });

        impl RtFn {
            /// The number of operands a call of this function passes (`Inst::Rt`'s `args`).
            pub fn arity(self) -> usize {
                match self {
                    $(RtFn::$v => $arity,)*
                }
            }
        }
    };
}

mnemonics!(ScalarOp {
    AddChecked = "add_checked",
    SubChecked = "sub_checked",
    MulChecked = "mul_checked",
    FloorDiv = "floor_div",
    Mod = "mod",
    Div = "div",
    And = "and",
    Or = "or",
    Xor = "xor",
    Not = "not",
    Neg = "neg",
    Add = "add",
    Sub = "sub",
    Mul = "mul",
    Eq = "eq",
    Ne = "ne",
    Lt = "lt",
    Le = "le",
    Gt = "gt",
    Ge = "ge",
    Exclusive = "exclusive",
    CtSelect = "ct_select",
    CtEq = "ct_eq",
    CtLt = "ct_lt",
    Shl = "shl",
    Shr = "shr",
    WrappingShl = "wrapping_shl",
    RotateLeft = "rotate_left",
    RotateRight = "rotate_right",
    CountOnes = "count_ones",
    CountZeros = "count_zeros",
    LeadingZeros = "leading_zeros",
    TrailingZeros = "trailing_zeros",
    BitWidth = "bit_width",
    SwapBytes = "swap_bytes",
    ReverseBits = "reverse_bits",
    IsPowerOfTwo = "is_power_of_two",
    ToF64 = "to_f64",
}; ScalarOp::WrapAs(_) => "wrap_as", ScalarOp::SatAs(_) => "sat_as", ScalarOp::CheckedAs(_) => "checked_as", ScalarOp::TruncF64(_) => "trunc_f64");

mnemonics!(AtomicOp {
    Load = "load",
    Store = "store",
    Swap = "swap",
    Cas = "cas",
    Add = "add",
    Sub = "sub",
    And = "and",
    Or = "or",
    Xor = "xor",
    Max = "max",
    Min = "min",
});

mnemonics!(MemOrder {
    Relaxed = "relaxed",
    Acquire = "acquire",
    Release = "release",
    AcqRel = "acq_rel",
    SeqCst = "seq_cst",
});

rt_fns! {
    Print = "print" / 1,
    Eprint = "eprint" / 1,
    FailMain = "fail_main" / 2,
    ReadLine = "read_line" / 0,
    ReadAll = "read_all" / 0,
    FsRead = "fs_read" / 2,
    FsListDir = "fs_list_dir" / 2,
    FsReadOs = "fs_read_os" / 2,
    FsReadDir = "fs_read_dir" / 2,
    FsFake = "fs_fake" / 2,
    FsFailedAt = "fs_failed_at" / 0,
    FsOnly = "fs_only" / 2,
    FsSub = "fs_sub" / 2,
    LogNew = "log_new" / 2,
    LogSpan = "log_span" / 3,
    LogEvent = "log_event" / 4,
    MetricsCounter = "metrics_counter" / 3,
    MetricsFloat = "metrics_float" / 4,
    RecStart = "rec_start" / 0,
    RecPart = "rec_part" / 2,
    ReplayNew = "replay_new" / 2,
    ReplayDiv = "replay_div" / 1,
    RandNextOp = "rand_next_op" / 1,
    HookArg = "hook_arg" / 2,
    HookBegin = "hook_begin" / 3,
    HookEnd = "hook_end" / 6,
    HookEndF = "hook_end_f" / 4,
    HookOut = "hook_out" / 1,
    HookOutF = "hook_out_f" / 0,
    HookOutDyn = "hook_out_dyn" / 2,
    HookRefuse = "hook_refuse" / 4,
    HookFill = "hook_fill" / 1,
    HookPermute = "hook_permute" / 1,
    SecretExpose = "secret_expose" / 1,
    CryptoFill = "crypto_fill" / 1,
    CryptoBytes = "crypto_bytes" / 1,
    Civil = "civil" / 11,
    CivilOut = "civil_out" / 1,
    CivilOutF = "civil_out_f" / 1,
    ZoneLookup = "zone_lookup" / 1,
    ZoneId = "zone_id" / 1,
    EnvFake = "env_fake" / 3,
    EnvOnly = "env_only" / 2,
    EnvArgs = "env_args" / 1,
    EnvVar = "env_var" / 2,
    EnvVars = "env_vars" / 1,
    EnvZone = "env_zone" / 1,
    FsReason = "fs_reason" / 0,
    Concat = "concat" / 2,
    ShowI64 = "show_i64" / 1,
    ShowU64 = "show_u64" / 1,
    ShowF64 = "show_f64" / 1,
    DivI64 = "div_i64" / 2,
    DivU64 = "div_u64" / 2,
    ShowBool = "show_bool" / 1,
    Repr = "repr" / 1,
    StrEq = "str_eq" / 2,
    StrRepeat = "str_repeat" / 2,
    ShowFixed = "show_fixed" / 2,
    ShowFloat = "show_float" / 3,
    GraphemeCount = "grapheme_count" / 1,
    RandSeeded = "rand_seeded" / 2,
    RandSeededAt = "rand_seeded_at" / 3,
    RandState = "rand_state" / 1,
    RandRestore = "rand_restore" / 1,
    FaultSim = "fault_sim" / 1,
    FaultNever = "fault_never" / 0,
    FaultMaybe = "fault_maybe" / 2,
    RandSplit = "rand_split" / 2,
    RandTake = "rand_take" / 1,
    RandBranch = "rand_branch" / 3,
    RandNext = "rand_next" / 1,
    RandF64 = "rand_f64" / 1,
    RandBelow = "rand_below" / 2,
    PtrExpose = "ptr_expose" / 2,
    PtrExposed = "ptr_exposed" / 1,
    StrPartition = "str_partition" / 3,
    CharCount = "char_count" / 1,
    ByteLen = "byte_len" / 1,
    IntOf = "int_of" / 1,
    FloatOf = "float_of" / 1,
    TruncF64 = "trunc_f64" / 1,
    RoundF64 = "round_f64" / 1,
    IntToF64 = "int_to_f64" / 1,
    AbsI64 = "abs_i64" / 1,
    AbsF64 = "abs_f64" / 1,
    Floor = "floor" / 1,
    Ceil = "ceil" / 1,
    TruncF = "trunc_f" / 1,
    NextUp = "next_up" / 1,
    NextDown = "next_down" / 1,
    Fmod = "fmod" / 2,
    Pown = "pown" / 2,
    Pow = "pow" / 2,
    Ldexp = "ldexp" / 2,
    FrexpM = "frexp_m" / 1,
    FrexpE = "frexp_e" / 1,
    RemquoQ = "remquo_q" / 2,
    StrSplit = "str_split" / 3,
    StrSplitLines = "str_split_lines" / 1,
    StrUpper = "str_upper" / 1,
    StrLower = "str_lower" / 1,
    StrStrip = "str_strip" / 1,
    StrStarts = "str_starts" / 2,
    StrEnds = "str_ends" / 2,
    StrContains = "str_contains" / 2,
    StrContainsChar = "str_contains_char" / 2,
    StrReplace = "str_replace" / 3,
    StrJoin = "str_join" / 2,
    BytesOfStr = "bytes_of_str" / 1,
    RegexCheck = "regex_check" / 1,
    RegexEscape = "regex_escape" / 1,
    RegexSplit = "regex_split" / 2,
    RegexSub = "regex_sub" / 3,
    RegexFind = "regex_find" / 4,
    RegexFindAll = "regex_find_all" / 2,
    RegexNoGroup = "regex_no_group" / 1,
    CharStr = "char_str" / 1,
    StrChars = "str_chars" / 1,
    CharAt = "char_at" / 2,
    CharPred = "char_pred" / 2,
    StrPred = "str_pred" / 2,
    StrCount = "str_count" / 2,
    ChrCheck = "chr_check" / 1,
    PathNew = "path_new" / 2,
    PathOp = "path_op" / 3,
    PathWith = "path_with" / 4,
    PathJoin = "path_join" / 3,
    PathIsAbsolute = "path_is_absolute" / 2,
    PathStartsWith = "path_starts_with" / 3,
    PathRelativeTo = "path_relative_to" / 3,
    PathParts = "path_parts" / 2,
    PathWinPart = "path_win_part" / 2,
    PathToPosix = "path_to_posix" / 1,
    WinPathEq = "win_path_eq" / 2,
    BytesFromList = "bytes_from_list" / 1,
    BytesFree = "bytes_free" / 1,
    BytesCopy = "bytes_copy" / 1,
    BytesSet = "bytes_set" / 3,
    BytesPush = "bytes_push" / 2,
    BytesExtend = "bytes_extend" / 2,
    BytesPop = "bytes_pop" / 1,
    BytesClear = "bytes_clear" / 1,
    BytesLen = "bytes_len" / 1,
    BytesConcat = "bytes_concat" / 2,
    BytesToList = "bytes_to_list" / 1,
    BytesStarts = "bytes_starts" / 2,
    BytesEnds = "bytes_ends" / 2,
    BytesHex = "bytes_hex" / 1,
    BytesLossy = "bytes_lossy" / 1,
    BytesRepr = "bytes_repr" / 1,
    BigFromInt = "big_from_int" / 1,
    BigBin = "big_bin" / 3,
    BigCmp = "big_cmp" / 3,
    BigShift = "big_shift" / 3,
    BigPow = "big_pow" / 2,
    BigNot = "big_not" / 1,
    BigToF64 = "big_to_f64" / 1,
    BigTruncF64 = "big_trunc_f64" / 1,
    BigBits = "big_bits" / 2,
    BigStr = "big_str" / 1,
    TimeOp = "time_op" / 5,
    WideOp = "wide_op" / 5,
    WideToF64 = "wide_to_f64" / 3,
    WideTruncF64 = "wide_trunc_f64" / 2,
    WideConv = "wide_conv" / 3,
    TimeF64 = "time_f64" / 5,
    TimeShow = "time_show" / 3,
    BytesIndex = "bytes_index" / 2,
    BytesAt = "bytes_at" / 2,
    BytesFind = "bytes_find" / 2,
    BytesSlice = "bytes_slice" / 3,
    Utf8Check = "utf8_check" / 1,
    HexCheck = "hex_check" / 1,
    HexDecode = "hex_decode" / 1,
    Base64 = "base64" / 3,
    Base64Check = "base64_check" / 2,
    Base64Decode = "base64_decode" / 2,
    EncodingErrorShow = "encoding_error_show" / 2,
    KeyCmp = "key_cmp" / 3,
    ListInsert = "list_insert" / 2,
    ListRemove = "list_remove" / 2,
    ListSliceExact = "list_slice_exact" / 3,
    ParseInt = "parse_int" / 2,
    ParseFloat = "parse_float" / 2,
    Math1 = "math1" / 2,
    Math2 = "math2" / 3,
    Rounded = "rounded" / 5,
    DotExact = "dot_exact" / 3,
    SumF64 = "sum_f64" / 2,
    Copysign = "copysign" / 2,
    FloatCmp = "float_cmp" / 2,
    IsNan = "is_nan" / 1,
    IsInf = "is_inf" / 1,
    IsFinite = "is_finite" / 1,
    RoundEven = "roundeven" / 1,
    RoundAway = "round_away" / 1,
    Logb = "logb" / 1,
    F64ToBits = "f64_to_bits" / 1,
    FloatHex = "float_hex" / 1,
    ParseHexFloat = "parse_hex_float" / 2,
    F64FromBits = "f64_from_bits" / 1,
    ListNew = "list_new" / 1,
    ListPush = "list_push" / 1,
    ListLen = "list_len" / 1,
    ListData = "list_data" / 1,
    ListAt = "list_at" / 3,
    ListCopy = "list_copy" / 1,
    MapNew = "map_new" / 3,
    MapFind = "map_find" / 2,
    MapIndex = "map_index" / 2,
    MapPush = "map_push" / 2,
    MapRemove = "map_remove" / 3,
    MapLen = "map_len" / 1,
    MapAt = "map_at" / 2,
    HeapUp = "heap_up" / 2,
    HeapFix = "heap_fix" / 2,
    HeapPop = "heap_pop" / 3,
    HeapPushPop = "heap_push_pop" / 4,
    HeapSort = "heap_sort" / 2,
    KeyEq = "key_eq" / 3,
    ListReverse = "list_reverse" / 1,
    StrSlice = "str_slice" / 7,
    StrViewCount = "str_view_count" / 3,
    StrViewByte = "str_view_byte" / 4,
    StrViewCopy = "str_view_copy" / 3,
    StrIndexAtByte = "str_index_at_byte" / 2,
    StrIndexAtChar = "str_index_at_char" / 2,
    StrAfter = "str_after" / 2,
    StrBefore = "str_before" / 2,
    StrBytes = "str_bytes" / 3,
    StrCharAtIndex = "str_char_at_index" / 2,
    StrViewBytes = "str_view_bytes" / 5,
    ListSlice = "list_slice" / 7,
    Select = "select" / 3,
    DqLimit = "dq_limit" / 2,
    DqMaxlen = "dq_maxlen" / 1,
    DqPush = "dq_push" / 4,
    DqPop = "dq_pop" / 3,
    DqExtend = "dq_extend" / 2,
    DqRotate = "dq_rotate" / 2,
    DqTake = "dq_take" / 1,
    DqContains = "dq_contains" / 3,
    DqSuffix = "dq_suffix" / 1,
    MapCopy = "map_copy" / 1,
    MapFree = "map_free" / 1,
    JsonParse = "json_parse" / 3,
    JsonDump = "json_dump" / 2,
    JsonErrorShow = "json_error_show" / 1,
    JsonParseValue = "json_parse_value" / 4,
    JsonDumpValue = "json_dump_value" / 3,
    CsvParse = "csv_parse" / 4,
    CsvDump = "csv_dump" / 3,
    CsvErrorShow = "csv_error_show" / 1,
    WireRoundtrip = "wire_roundtrip" / 4,
    Alloc = "alloc" / 1,
    ClosureAlloc = "closure_alloc" / 3,
    ClosureCopy = "closure_copy" / 1,
    StrFree = "str_free" / 1,
    ListFree = "list_free" / 1,
    EnvFree = "env_free" / 1,
    ArenaNew = "arena_new" / 0,
    ArenaAlloc = "arena_alloc" / 3,
    ArenaFree = "arena_free" / 1,
    ChanNew = "chan_new" / 2,
    ChanSend = "chan_send" / 3,
    ChanRecv = "chan_recv" / 3,
    ChanTrySend = "chan_try_send" / 3,
    ChanTryRecv = "chan_try_recv" / 3,
    FutexWait = "futex_wait" / 4,
    FutexNotify = "futex_notify" / 2,
    SelectWait = "select_wait" / 4,
    ChanDrain = "chan_drain" / 2,
    ChanDrop = "chan_drop" / 1,
    ChanDropSender = "chan_drop_sender" / 1,
    ChanClone = "chan_clone" / 1,
    ChanCloneSender = "chan_clone_sender" / 1,
    ParBegin = "par_begin" / 2,
    ParNext = "par_next" / 1,
    ParTaskEnd = "par_task_end" / 1,
    ParExitKind = "par_exit_kind" / 1,
    ParCancel = "par_cancel" / 1,
    ParEnd = "par_end" / 1,
    PoolBegin = "pool_begin" / 1,
    PoolRun = "pool_run" / 2,
    ActorSpawn = "actor_spawn" / 8,
    ActorTake = "actor_take" / 3,
    ActorPut = "actor_put" / 2,
    ActorLend = "actor_lend" / 2,
    ActorRetake = "actor_retake" / 4,
    ActorGive = "actor_give" / 2,
    ActorSend = "actor_send" / 7,
    ActorArg = "actor_arg" / 1,
    ActorRan = "actor_ran" / 0,
    ActorIdle = "actor_idle" / 0,
    ActorCrash = "actor_crash" / 2,
    ActorReason = "actor_reason" / 1,
    ActorReasonText = "actor_reason_text" / 1,
    ActorRestartNext = "actor_restart_next" / 0,
    ActorRestarted = "actor_restarted" / 2,
    SupBegin = "sup_begin" / 4,
    SupEnd = "sup_end" / 0,
    SupEndTo = "sup_end_to" / 1,
    DeadlineBegin = "deadline_begin" / 3,
    ShieldBegin = "shield_begin" / 3,
    ShieldHit = "shield_hit" / 0,
    DeadlineEnd = "deadline_end" / 0,
    DeadlineEndTo = "deadline_end_to" / 1,
    ScopeCurrent = "scope_current" / 0,
    ScopeDrain = "scope_drain" / 3,
    ScopeDraining = "scope_draining" / 1,
    FfiCall = "ffi_call" / 19,
    FfiCallF64 = "ffi_call_f64" / 19,
    FfiCode = "ffi_code" / 0,
    FfiCallViews = "ffi_call_views" / 20,
    SimNew = "sim_new" / 3,
    SimBegin = "sim_begin" / 2,
    ClusterNodes = "cluster_nodes" / 0,
    ClusterSelfNode = "cluster_self_node" / 0,
    ClusterPlace = "cluster_place" / 1,
    ClusterLeave = "cluster_leave" / 0,
    ClusterReach = "cluster_reach" / 1,
    ClusterFaultSend = "cluster_fault_send" / 1,
    SimPct = "sim_pct" / 3,
    ProcAmbient = "proc_ambient" / 0,
    ClusterReplied = "cluster_replied" / 0,
    SimCheck = "sim_check" / 3,
    ClusterMonitor = "cluster_monitor" / 2,
    ClusterGroup = "cluster_group" / 1,
    GroupJoin = "group_join" / 2,
    GroupLeave = "group_leave" / 2,
    GroupMembers = "group_members" / 1,
    ClusterSendMismatch = "cluster_send_mismatch" / 1,
    ClusterAdmit = "cluster_admit" / 1,
    ClusterArrive = "cluster_arrive" / 1,
    CostBegin = "cost_begin" / 3,
    CostEnd = "cost_end" / 1,
    CostCount = "cost_count" / 2,
}

impl ArmEvent {
    pub fn mnemonic(self) -> &'static str {
        match self {
            ArmEvent::Fork => "fork",
            ArmEvent::Enter(_) => "enter",
            ArmEvent::Exit => "exit",
            ArmEvent::Join => "join",
            ArmEvent::Leave => "leave",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::IntTy;
    use std::collections::HashSet;

    fn check<T: Copy + PartialEq + std::fmt::Debug>(
        table: &[(&str, T)],
        len: usize,
        name: impl Fn(T) -> &'static str,
        parse: impl Fn(&str) -> Option<T>,
    ) {
        assert_eq!(table.len(), len);
        let mut seen = HashSet::new();
        for &(n, v) in table {
            assert!(seen.insert(n), "duplicate mnemonic {n}");
            assert_eq!(name(v), n);
            assert_eq!(parse(n), Some(v));
        }
    }

    #[test]
    fn scalar_ops() {
        check(
            ScalarOp::MNEMONICS,
            38,
            ScalarOp::mnemonic,
            ScalarOp::from_mnemonic,
        );
        let typed = [
            ScalarOp::WrapAs(IntTy {
                bits: 8,
                signed: false,
            }),
            ScalarOp::SatAs(IntTy {
                bits: 8,
                signed: false,
            }),
            ScalarOp::CheckedAs(IntTy {
                bits: 8,
                signed: false,
            }),
            ScalarOp::TruncF64(IntTy {
                bits: 8,
                signed: false,
            }),
        ];
        for op in typed {
            assert!(ScalarOp::MNEMONICS.iter().all(|&(n, _)| n != op.mnemonic()));
        }
        let names: HashSet<_> = typed.map(ScalarOp::mnemonic).into();
        assert_eq!(names.len(), 4);
    }

    #[test]
    fn atomic_ops() {
        check(
            AtomicOp::MNEMONICS,
            11,
            AtomicOp::mnemonic,
            AtomicOp::from_mnemonic,
        );
    }

    #[test]
    fn mem_orders() {
        check(
            MemOrder::MNEMONICS,
            5,
            MemOrder::mnemonic,
            MemOrder::from_mnemonic,
        );
    }

    #[test]
    fn rt_fns() {
        check(RtFn::MNEMONICS, 338, RtFn::mnemonic, RtFn::from_mnemonic);
    }

    #[test]
    fn arm_events() {
        let names: HashSet<_> = [
            ArmEvent::Fork,
            ArmEvent::Enter(0),
            ArmEvent::Exit,
            ArmEvent::Join,
            ArmEvent::Leave,
        ]
        .map(ArmEvent::mnemonic)
        .into();
        assert_eq!(names.len(), 5);
    }
}
