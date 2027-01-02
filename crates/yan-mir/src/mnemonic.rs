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

/// [`mnemonics!`] for [`RtFn`], with each runtime function's arity and results beside its
/// mnemonic: `/ n` is the operands an `Inst::Rt` passes it, `-> r` the values it returns, 0 or 1.
/// This table is the one place that says how many: the validator checks calls against it (I104,
/// R1118), the machine refuses a call that disagrees, and the cranelift backend's signature table
/// is tested against it.
macro_rules! rt_fns {
    { $($v:ident = $name:literal / $arity:literal -> $results:literal,)* } => {
        mnemonics!(RtFn { $($v = $name,)* });

        impl RtFn {
            /// The number of operands a call of this function passes (`Inst::Rt`'s `args`).
            pub fn arity(self) -> usize {
                match self {
                    $(RtFn::$v => $arity,)*
                }
            }

            /// The number of values this function returns, which a call binds (`Inst::Rt`'s
            /// `dst`): 0 or 1.
            pub fn results(self) -> usize {
                match self {
                    $(RtFn::$v => $results,)*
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
    Print = "print" / 1 -> 0,
    Eprint = "eprint" / 1 -> 0,
    FailMain = "fail_main" / 2 -> 0,
    ReadLine = "read_line" / 0 -> 1,
    ReadAll = "read_all" / 0 -> 1,
    FsRead = "fs_read" / 2 -> 1,
    FsListDir = "fs_list_dir" / 2 -> 1,
    FsReadOs = "fs_read_os" / 2 -> 1,
    FsReadDir = "fs_read_dir" / 2 -> 1,
    FsFake = "fs_fake" / 2 -> 1,
    FsFailedAt = "fs_failed_at" / 0 -> 1,
    FsOnly = "fs_only" / 2 -> 1,
    FsSub = "fs_sub" / 2 -> 1,
    LogNew = "log_new" / 2 -> 1,
    LogSpan = "log_span" / 3 -> 1,
    LogEvent = "log_event" / 4 -> 0,
    MetricsCounter = "metrics_counter" / 3 -> 1,
    MetricsFloat = "metrics_float" / 4 -> 1,
    RecStart = "rec_start" / 1 -> 1,
    RecThrough = "rec_through" / 3 -> 0,
    RecPart = "rec_part" / 2 -> 1,
    RecBuild = "rec_build" / 2 -> 0,
    ReplayNew = "replay_new" / 2 -> 1,
    ReplayDiv = "replay_div" / 1 -> 1,
    RandNextOp = "rand_next_op" / 1 -> 1,
    HookArg = "hook_arg" / 2 -> 0,
    HookBegin = "hook_begin" / 3 -> 1,
    HookEnd = "hook_end" / 6 -> 0,
    HookEndF = "hook_end_f" / 4 -> 0,
    HookOut = "hook_out" / 1 -> 1,
    HookOutF = "hook_out_f" / 0 -> 1,
    HookPick = "hook_pick" / 2 -> 1,
    HookRefuse = "hook_refuse" / 4 -> 0,
    HookFill = "hook_fill" / 1 -> 0,
    HookPermute = "hook_permute" / 1 -> 0,
    SecretExpose = "secret_expose" / 1 -> 0,
    CryptoFill = "crypto_fill" / 1 -> 0,
    CryptoBytes = "crypto_bytes" / 1 -> 1,
    Civil = "civil" / 11 -> 1,
    CivilOut = "civil_out" / 1 -> 1,
    CivilOutF = "civil_out_f" / 1 -> 1,
    ZoneLookup = "zone_lookup" / 1 -> 1,
    ZoneId = "zone_id" / 1 -> 1,
    EnvFake = "env_fake" / 3 -> 1,
    EnvOnly = "env_only" / 2 -> 1,
    EnvArgs = "env_args" / 1 -> 1,
    EnvVar = "env_var" / 2 -> 1,
    EnvVars = "env_vars" / 1 -> 1,
    EnvZone = "env_zone" / 1 -> 1,
    FsReason = "fs_reason" / 0 -> 1,
    Concat = "concat" / 2 -> 1,
    ShowI64 = "show_i64" / 1 -> 1,
    ShowU64 = "show_u64" / 1 -> 1,
    ShowPtr = "show_ptr" / 1 -> 1,
    ShowF64 = "show_f64" / 1 -> 1,
    DivI64 = "div_i64" / 2 -> 1,
    DivU64 = "div_u64" / 2 -> 1,
    ShowBool = "show_bool" / 1 -> 1,
    Repr = "repr" / 1 -> 1,
    StrEq = "str_eq" / 2 -> 1,
    StrRepeat = "str_repeat" / 2 -> 1,
    ShowFixed = "show_fixed" / 2 -> 1,
    ShowFloat = "show_float" / 3 -> 1,
    GraphemeCount = "grapheme_count" / 1 -> 1,
    RandSeeded = "rand_seeded" / 2 -> 1,
    RandSeededAt = "rand_seeded_at" / 3 -> 1,
    RandState = "rand_state" / 1 -> 1,
    RandRestore = "rand_restore" / 1 -> 1,
    FaultSim = "fault_sim" / 1 -> 1,
    FaultNever = "fault_never" / 0 -> 1,
    FaultMaybe = "fault_maybe" / 2 -> 1,
    RandSplit = "rand_split" / 2 -> 1,
    RandTake = "rand_take" / 1 -> 1,
    RandBranch = "rand_branch" / 3 -> 1,
    RandNext = "rand_next" / 1 -> 1,
    RandF64 = "rand_f64" / 1 -> 1,
    RandBelow = "rand_below" / 2 -> 1,
    StrPartition = "str_partition" / 3 -> 1,
    CharCount = "char_count" / 1 -> 1,
    ByteLen = "byte_len" / 1 -> 1,
    IntOf = "int_of" / 1 -> 1,
    FloatOf = "float_of" / 1 -> 1,
    TruncF64 = "trunc_f64" / 1 -> 1,
    RoundF64 = "round_f64" / 1 -> 1,
    IntToF64 = "int_to_f64" / 1 -> 1,
    AbsI64 = "abs_i64" / 1 -> 1,
    AbsF64 = "abs_f64" / 1 -> 1,
    Floor = "floor" / 1 -> 1,
    Ceil = "ceil" / 1 -> 1,
    TruncF = "trunc_f" / 1 -> 1,
    NextUp = "next_up" / 1 -> 1,
    NextDown = "next_down" / 1 -> 1,
    Fmod = "fmod" / 2 -> 1,
    Pown = "pown" / 2 -> 1,
    Pow = "pow" / 2 -> 1,
    Ldexp = "ldexp" / 2 -> 1,
    FrexpM = "frexp_m" / 1 -> 1,
    FrexpE = "frexp_e" / 1 -> 1,
    RemquoQ = "remquo_q" / 2 -> 1,
    StrSplit = "str_split" / 3 -> 1,
    StrPieceFrom = "str_piece_from" / 4 -> 1,
    StrPieceTo = "str_piece_to" / 4 -> 1,
    StrPiece = "str_piece" / 3 -> 1,
    StrSplitLines = "str_split_lines" / 1 -> 1,
    StrUpper = "str_upper" / 1 -> 1,
    StrLower = "str_lower" / 1 -> 1,
    StrStrip = "str_strip" / 1 -> 1,
    StrStarts = "str_starts" / 2 -> 1,
    StrEnds = "str_ends" / 2 -> 1,
    StrContains = "str_contains" / 2 -> 1,
    StrContainsChar = "str_contains_char" / 2 -> 1,
    StrReplace = "str_replace" / 3 -> 1,
    StrJoin = "str_join" / 2 -> 1,
    BytesOfStr = "bytes_of_str" / 1 -> 1,
    BytesFromStr = "bytes_from_str" / 1 -> 1,
    RegexCheck = "regex_check" / 1 -> 1,
    RegexEscape = "regex_escape" / 1 -> 1,
    RegexSplit = "regex_split" / 2 -> 1,
    RegexSub = "regex_sub" / 3 -> 1,
    RegexFind = "regex_find" / 4 -> 1,
    RegexFindAll = "regex_find_all" / 2 -> 1,
    RegexGroupCount = "regex_group_count" / 1 -> 1,
    RegexNoGroup = "regex_no_group" / 1 -> 0,
    CharStr = "char_str" / 1 -> 1,
    StrChars = "str_chars" / 1 -> 1,
    CharAt = "char_at" / 2 -> 1,
    CharPred = "char_pred" / 2 -> 1,
    StrPred = "str_pred" / 2 -> 1,
    StrCount = "str_count" / 2 -> 1,
    ChrCheck = "chr_check" / 1 -> 1,
    PathNew = "path_new" / 2 -> 1,
    PathOp = "path_op" / 3 -> 1,
    PathWith = "path_with" / 4 -> 1,
    PathJoin = "path_join" / 3 -> 1,
    PathIsAbsolute = "path_is_absolute" / 2 -> 1,
    PathStartsWith = "path_starts_with" / 3 -> 1,
    PathRelativeTo = "path_relative_to" / 3 -> 1,
    PathParts = "path_parts" / 2 -> 1,
    PathWinPart = "path_win_part" / 2 -> 1,
    PathToPosix = "path_to_posix" / 1 -> 1,
    WinPathEq = "win_path_eq" / 2 -> 1,
    BytesFromList = "bytes_from_list" / 1 -> 1,
    BytesFree = "bytes_free" / 1 -> 0,
    BytesCopy = "bytes_copy" / 1 -> 1,
    BytesSet = "bytes_set" / 3 -> 0,
    BytesPush = "bytes_push" / 2 -> 0,
    BytesExtend = "bytes_extend" / 2 -> 0,
    BytesPop = "bytes_pop" / 1 -> 1,
    BytesClear = "bytes_clear" / 1 -> 0,
    BytesLen = "bytes_len" / 1 -> 1,
    BytesData = "bytes_data" / 1 -> 1,
    BytesConcat = "bytes_concat" / 2 -> 1,
    BytesToList = "bytes_to_list" / 1 -> 1,
    BytesStarts = "bytes_starts" / 2 -> 1,
    BytesEnds = "bytes_ends" / 2 -> 1,
    BytesHex = "bytes_hex" / 1 -> 1,
    BytesLossy = "bytes_lossy" / 1 -> 1,
    BytesRepr = "bytes_repr" / 1 -> 1,
    BigFromInt = "big_from_int" / 1 -> 1,
    BigBin = "big_bin" / 3 -> 1,
    BigCmp = "big_cmp" / 3 -> 1,
    BigShift = "big_shift" / 3 -> 1,
    BigPow = "big_pow" / 2 -> 1,
    BigNot = "big_not" / 1 -> 1,
    BigToF64 = "big_to_f64" / 1 -> 1,
    BigToI64 = "big_to_i64" / 1 -> 1,
    BigTruncF64 = "big_trunc_f64" / 1 -> 1,
    BigBits = "big_bits" / 2 -> 1,
    BigStr = "big_str" / 1 -> 1,
    TimeOp = "time_op" / 5 -> 1,
    WideOp = "wide_op" / 5 -> 1,
    WideToF64 = "wide_to_f64" / 3 -> 1,
    WideTruncF64 = "wide_trunc_f64" / 2 -> 1,
    WideConv = "wide_conv" / 3 -> 1,
    TimeF64 = "time_f64" / 5 -> 1,
    TimeShow = "time_show" / 3 -> 1,
    BytesIndex = "bytes_index" / 2 -> 1,
    BytesByte = "bytes_byte" / 2 -> 1,
    BytesAt = "bytes_at" / 2 -> 1,
    BytesFind = "bytes_find" / 2 -> 1,
    BytesSlice = "bytes_slice" / 3 -> 1,
    MapFindPart = "map_find_part" / 4 -> 1,
    Utf8Check = "utf8_check" / 1 -> 1,
    HexCheck = "hex_check" / 1 -> 1,
    HexDecode = "hex_decode" / 1 -> 1,
    Base64 = "base64" / 3 -> 1,
    Base64Check = "base64_check" / 2 -> 1,
    Base64Decode = "base64_decode" / 2 -> 1,
    EncodingErrorShow = "encoding_error_show" / 2 -> 1,
    KeyCmp = "key_cmp" / 3 -> 1,
    ListInsert = "list_insert" / 2 -> 1,
    ListReserve = "list_reserve" / 2 -> 1,
    ListRemove = "list_remove" / 2 -> 0,
    ListSliceExact = "list_slice_exact" / 3 -> 1,
    ParseInt = "parse_int" / 2 -> 1,
    ParseFloat = "parse_float" / 2 -> 1,
    Math1 = "math1" / 2 -> 1,
    Math2 = "math2" / 3 -> 1,
    Rounded = "rounded" / 5 -> 1,
    DotExact = "dot_exact" / 3 -> 1,
    SumF64 = "sum_f64" / 2 -> 1,
    Copysign = "copysign" / 2 -> 1,
    FloatCmp = "float_cmp" / 2 -> 1,
    StrCmp = "str_cmp" / 2 -> 1,
    IsNan = "is_nan" / 1 -> 1,
    IsInf = "is_inf" / 1 -> 1,
    IsFinite = "is_finite" / 1 -> 1,
    RoundEven = "roundeven" / 1 -> 1,
    RoundAway = "round_away" / 1 -> 1,
    Sqrt = "sqrt" / 1 -> 1,
    Logb = "logb" / 1 -> 1,
    F64ToBits = "f64_to_bits" / 1 -> 1,
    FloatHex = "float_hex" / 1 -> 1,
    ParseHexFloat = "parse_hex_float" / 2 -> 1,
    F64FromBits = "f64_from_bits" / 1 -> 1,
    ListNew = "list_new" / 2 -> 1,
    ListFilled = "list_filled" / 3 -> 1,
    ListStoreAs = "list_store_as" / 3 -> 0,
    ListPush = "list_push" / 2 -> 1,
    ListLen = "list_len" / 1 -> 1,
    ListData = "list_data" / 1 -> 1,
    ListAt = "list_at" / 3 -> 1,
    ListCopy = "list_copy" / 1 -> 1,
    ListRepeat = "list_repeat" / 2 -> 1,
    MapNew = "map_new" / 3 -> 1,
    MapFind = "map_find" / 2 -> 1,
    MapMissing = "map_missing" / 5 -> 0,
    SortedMissing = "sorted_missing" / 5 -> 0,
    AssertText = "assert_text" / 4 -> 1,
    MapPush = "map_push" / 2 -> 1,
    MapRemove = "map_remove" / 3 -> 1,
    MapLen = "map_len" / 1 -> 1,
    MapAt = "map_at" / 2 -> 1,
    HeapUp = "heap_up" / 2 -> 0,
    HeapFix = "heap_fix" / 2 -> 0,
    HeapPop = "heap_pop" / 3 -> 1,
    HeapPushPop = "heap_push_pop" / 4 -> 0,
    HeapSort = "heap_sort" / 2 -> 0,
    KeyEq = "key_eq" / 3 -> 1,
    ListReverse = "list_reverse" / 1 -> 0,
    StrSlice = "str_slice" / 7 -> 1,
    StrViewCount = "str_view_count" / 3 -> 1,
    StrViewByte = "str_view_byte" / 4 -> 1,
    StrViewCopy = "str_view_copy" / 3 -> 1,
    StrOfC = "str_of_c" / 2 -> 1,
    StrToC = "str_to_c" / 1 -> 1,
    ListLend = "list_lend" / 3 -> 0,
    WorldHandler = "world_handler" / 2 -> 1,
    StrIndexAtByte = "str_index_at_byte" / 2 -> 1,
    StrIndexAtChar = "str_index_at_char" / 2 -> 1,
    StrAfter = "str_after" / 2 -> 1,
    StrBefore = "str_before" / 2 -> 1,
    StrBytes = "str_bytes" / 3 -> 1,
    StrCharAtIndex = "str_char_at_index" / 2 -> 1,
    StrViewBytes = "str_view_bytes" / 5 -> 1,
    StrFind = "str_find" / 4 -> 1,
    StrRfind = "str_rfind" / 4 -> 1,
    ListSlice = "list_slice" / 7 -> 1,
    Select = "select" / 3 -> 1,
    DqLimit = "dq_limit" / 2 -> 0,
    DqMaxlen = "dq_maxlen" / 1 -> 1,
    DqPush = "dq_push" / 4 -> 1,
    DqPop = "dq_pop" / 3 -> 1,
    DqExtend = "dq_extend" / 2 -> 1,
    DqRotate = "dq_rotate" / 2 -> 0,
    DqTake = "dq_take" / 1 -> 1,
    DqContains = "dq_contains" / 3 -> 1,
    DqSuffix = "dq_suffix" / 1 -> 1,
    MapCopy = "map_copy" / 1 -> 1,
    MapFree = "map_free" / 1 -> 0,
    JsonParse = "json_parse" / 3 -> 0,
    JsonDump = "json_dump" / 2 -> 1,
    JsonErrorShow = "json_error_show" / 1 -> 1,
    JsonParseValue = "json_parse_value" / 4 -> 0,
    JsonDumpValue = "json_dump_value" / 3 -> 1,
    JsonPosition = "json_position" / 3 -> 1,
    CsvParse = "csv_parse" / 4 -> 0,
    CsvDump = "csv_dump" / 3 -> 1,
    CsvErrorShow = "csv_error_show" / 1 -> 1,
    WireRoundtrip = "wire_roundtrip" / 5 -> 1,
    Alloc = "alloc" / 1 -> 1,
    AllocUninit = "alloc_uninit" / 1 -> 1,
    HeapAlloc = "heap_alloc" / 2 -> 1,
    HeapRemap = "heap_remap" / 4 -> 1,
    HeapFree = "heap_free" / 3 -> 0,
    HeapCopy = "heap_copy" / 3 -> 0,
    HeapBind = "heap_bind" / 3 -> 0,
    HeapUnbind = "heap_unbind" / 0 -> 0,
    HeapHost = "heap_host" / 1 -> 0,
    AbortBind = "abort_bind" / 2 -> 0,
    LazySlot = "lazy_slot" / 2 -> 1,
    LazyWait = "lazy_wait" / 1 -> 0,
    LazyInit = "lazy_init" / 1 -> 0,
    ClosureAlloc = "closure_alloc" / 3 -> 1,
    ClosureCopy = "closure_copy" / 1 -> 1,
    StrFree = "str_free" / 1 -> 0,
    ListFree = "list_free" / 1 -> 0,
    EnvFree = "env_free" / 1 -> 0,
    EnvTake = "env_take" / 1 -> 0,
    ArenaNew = "arena_new" / 0 -> 1,
    ArenaAlloc = "arena_alloc" / 3 -> 1,
    ArenaFree = "arena_free" / 1 -> 0,
    ChanNew = "chan_new" / 3 -> 1,
    ChanSend = "chan_send" / 5 -> 1,
    ChanRecv = "chan_recv" / 5 -> 1,
    ChanTrySend = "chan_try_send" / 5 -> 1,
    ChanTryRecv = "chan_try_recv" / 5 -> 1,
    FutexWait = "futex_wait" / 4 -> 1,
    Explore = "explore" / 3 -> 1,
    FutexNotify = "futex_notify" / 2 -> 0,
    SelectWait = "select_wait" / 4 -> 1,
    ChanDrain = "chan_drain" / 5 -> 1,
    ChanDrop = "chan_drop" / 2 -> 0,
    ChanDropSender = "chan_drop_sender" / 2 -> 0,
    ChanClone = "chan_clone" / 2 -> 1,
    ChanCloneSender = "chan_clone_sender" / 2 -> 1,
    ParBegin = "par_begin" / 2 -> 1,
    ParNext = "par_next" / 1 -> 1,
    ParTaskEnd = "par_task_end" / 1 -> 0,
    ParExitKind = "par_exit_kind" / 1 -> 0,
    ParCancel = "par_cancel" / 1 -> 1,
    ParEnd = "par_end" / 1 -> 0,
    PoolBegin = "pool_begin" / 1 -> 1,
    PoolRun = "pool_run" / 2 -> 1,
    PoolWait = "pool_wait" / 1 -> 1,
    PoolFlag = "pool_flag" / 0 -> 1,
    FreesAtExit = "frees_at_exit" / 0 -> 1,
    PoolStop = "pool_stop" / 0 -> 0,
    HoldBegin = "hold_begin" / 0 -> 0,
    HoldEnd = "hold_end" / 0 -> 0,
    ActorSpawn = "actor_spawn" / 9 -> 1,
    ActorTake = "actor_take" / 3 -> 1,
    ActorPut = "actor_put" / 2 -> 0,
    ActorLend = "actor_lend" / 2 -> 1,
    ActorRetake = "actor_retake" / 4 -> 1,
    ActorGive = "actor_give" / 2 -> 1,
    ActorSend = "actor_send" / 7 -> 1,
    ActorArg = "actor_arg" / 1 -> 1,
    ActorRan = "actor_ran" / 0 -> 0,
    ActorIdle = "actor_idle" / 0 -> 1,
    ActorCrash = "actor_crash" / 2 -> 0,
    ActorReason = "actor_reason" / 1 -> 1,
    ActorReasonText = "actor_reason_text" / 1 -> 1,
    ActorRestartNext = "actor_restart_next" / 0 -> 1,
    ActorRestarted = "actor_restarted" / 2 -> 0,
    SupBegin = "sup_begin" / 4 -> 1,
    SupEnd = "sup_end" / 0 -> 0,
    SupEndTo = "sup_end_to" / 1 -> 0,
    DeadlineBegin = "deadline_begin" / 3 -> 1,
    ShieldBegin = "shield_begin" / 3 -> 1,
    ShieldHit = "shield_hit" / 0 -> 1,
    DeadlineEnd = "deadline_end" / 0 -> 0,
    DeadlineEndTo = "deadline_end_to" / 1 -> 0,
    ScopeCurrent = "scope_current" / 0 -> 1,
    ScopeDrain = "scope_drain" / 3 -> 0,
    ScopeDraining = "scope_draining" / 1 -> 1,
    FfiCall = "ffi_call" / 19 -> 1,
    FfiCallF64 = "ffi_call_f64" / 19 -> 1,
    FfiCallRecord = "ffi_call_record" / 6 -> 1,
    FfiCode = "ffi_code" / 0 -> 1,
    SimNew = "sim_new" / 3 -> 1,
    SimBegin = "sim_begin" / 2 -> 1,
    ClusterNodes = "cluster_nodes" / 0 -> 1,
    ClusterSelfNode = "cluster_self_node" / 0 -> 1,
    ClusterPlace = "cluster_place" / 1 -> 0,
    ClusterLeave = "cluster_leave" / 0 -> 0,
    ClusterReach = "cluster_reach" / 1 -> 0,
    ClusterFaultSend = "cluster_fault_send" / 1 -> 0,
    SimPct = "sim_pct" / 3 -> 0,
    ProcAmbient = "proc_ambient" / 0 -> 0,
    ClusterReplied = "cluster_replied" / 0 -> 1,
    SimCheck = "sim_check" / 3 -> 0,
    ClusterMonitor = "cluster_monitor" / 3 -> 0,
    ClusterGroup = "cluster_group" / 2 -> 1,
    GroupJoin = "group_join" / 2 -> 0,
    GroupLeave = "group_leave" / 2 -> 0,
    GroupMembers = "group_members" / 1 -> 1,
    ClusterSendMismatch = "cluster_send_mismatch" / 1 -> 0,
    ClusterAdmit = "cluster_admit" / 1 -> 0,
    ClusterArrive = "cluster_arrive" / 1 -> 1,
    CostBegin = "cost_begin" / 3 -> 1,
    CostEnd = "cost_end" / 1 -> 0,
    CostCount = "cost_count" / 2 -> 0,
    PropChoice = "prop_choice" / 2 -> 1,
    PropTarget = "prop_target" / 1 -> 0,
    PropAssume = "prop_assume" / 1 -> 0,
}

impl ArmEvent {
    pub fn mnemonic(self) -> &'static str {
        match self {
            ArmEvent::Fork => "fork",
            ArmEvent::Enter(_) => "enter",
            ArmEvent::Exit => "exit",
            ArmEvent::Join => "join",
            ArmEvent::Leave => "leave",
            ArmEvent::Alters => "alters",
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
        check(RtFn::MNEMONICS, 386, RtFn::mnemonic, RtFn::from_mnemonic);
    }

    #[test]
    fn arm_events() {
        let names: HashSet<_> = [
            ArmEvent::Fork,
            ArmEvent::Enter(0),
            ArmEvent::Exit,
            ArmEvent::Join,
            ArmEvent::Leave,
            ArmEvent::Alters,
        ]
        .map(ArmEvent::mnemonic)
        .into();
        assert_eq!(names.len(), 6);
    }
}
