//! Record and replay state of native code (7.6, R305). `record(caps)` starts a recorder that
//! logs the hooked operations of the capabilities it names (RFC 0176 D3); `replay(trace)` makes
//! a table of entries that stands in for a handler, whose id is `REPLAY_BASE` plus the table
//! index. Results are `Dyn` slots (`tracewire`), so a trace replays on either backend.

use crate::os::HashMap;
use crate::os::Mutex;
#[allow(unused_imports)]
use crate::os::prelude::*;

use crate::abi::{List, leak, leak_list, str_block, str_list};
use crate::actor::unsupported;
use crate::map::{Map, yan_rt_map_push};
use crate::tracewire::{
    BOOL, BYTES, DATA, DICT, DURATION, FLOAT, INSTANT, INT, LIST, MONO, OPAQUE, SECRET, STR, TUPLE,
    UNIT, WIDE, data, digest, from_outcome, outcome, redacted_text,
};
use crate::wire::Val;

pub const REPLAY_BASE: i64 = 1 << 62;
/// Words of a `TraceEntry`: task, index, capability, operation, argument digest, result.
const ENTRY_WORDS: usize = 6;

/// A native value the codec records: the scalar shapes of a capability operation.
pub enum Slot<'a> {
    Unit,
    Bool(bool),
    Int(i64),
    /// An unsigned word: beyond 63 bits it is a `Wide`, as the interpreter records it.
    Uint(u64),
    Float(f64),
    Str(&'a str),
    Bytes(&'a [u8]),
    Duration(i64),
    Instant(i64),
    Mono(i64),
    StrList(Vec<&'a str>),
    /// The pairs of a `dict[str, str]`, in insertion order.
    StrDict(Vec<(&'a str, &'a str)>),
    /// `Option`: `Some(str)`, or `None` for no text.
    OptStr(Option<&'a str>),
    /// `Option[Secret[str]]`: the secret's content when present, which the redaction hook turns
    /// into its hash before it is recorded.
    OptSecret(Option<&'a str>),
    /// A failing `fs` operation: the `FsError` with its path and reason.
    FsErr(&'a str, &'a str),
    /// A `log` `Level` by its rank: `DebugLevel` to `ErrorLevel`.
    Level(i64),
    /// A `list[tuple[str, str]]`.
    StrPairs(Vec<(String, String)>),
    /// A value of any shape [`crate::dynslots`] reads, already as its `Dyn`.
    Dyn(Val),
    /// A `Command`: its program and arguments, every other field at its default.
    Command(&'a str, Vec<&'a str>),
    /// A finished `proc.run`: the `Output` with its exit code, signal, stdout and stderr.
    ProcOut(Option<i64>, Option<i64>, &'a [u8], &'a [u8]),
    /// A failing `proc.run`: the `ProcError` with its program, reason tag and message.
    ProcErr(&'a str, usize, &'a str),
    /// A `Node`: its id.
    Node(&'a str),
    /// A `list[Node]` in view order.
    NodeList(Vec<&'a str>),
    /// A value the codec records as the opaque `value`.
    Opaque,
    /// A handler, which the codec records by its kind only.
    Handler,
}

/// The `ProcReason` variants, by tag.
const REASONS: [&str; 4] = ["NotFound", "PermissionDenied", "OsError", "Unconfined"];

fn opt_int(v: Option<i64>) -> Val {
    match v {
        None => data("None", vec![]),
        Some(n) => data("Some", vec![("value", Slot::Int(n).to_dyn())]),
    }
}

const LEVELS: [&str; 4] = ["DebugLevel", "InfoLevel", "WarnLevel", "ErrorLevel"];

impl Slot<'_> {
    fn to_dyn(&self) -> Val {
        match self {
            Slot::Unit => Val::Variant(UNIT, vec![]),
            Slot::Bool(b) => Val::Variant(BOOL, vec![Val::Bool(*b)]),
            Slot::Int(n) => Val::Variant(INT, vec![Val::Int(*n)]),
            Slot::Uint(n) => match i64::try_from(*n) {
                Ok(n) => Val::Variant(INT, vec![Val::Int(n)]),
                Err(_) => Val::Variant(WIDE, vec![Val::Str(n.to_string())]),
            },
            Slot::Float(x) => Val::Variant(FLOAT, vec![Val::Float(*x)]),
            Slot::Str(s) => Val::Variant(STR, vec![Val::Str((*s).to_owned())]),
            Slot::Bytes(b) => Val::Variant(BYTES, vec![Val::Bytes(b.to_vec())]),
            Slot::Duration(n) => Val::Variant(DURATION, vec![Val::Int(*n)]),
            Slot::Instant(n) => Val::Variant(INSTANT, vec![Val::Int(*n)]),
            Slot::Mono(n) => Val::Variant(MONO, vec![Val::Int(*n)]),
            Slot::StrList(xs) => Val::Variant(
                LIST,
                vec![Val::List(
                    xs.iter().map(|x| Slot::Str(x).to_dyn()).collect(),
                )],
            ),
            Slot::StrDict(kv) => Val::Variant(
                DICT,
                vec![Val::List(
                    kv.iter()
                        .map(|(k, v)| {
                            Val::Tuple(vec![Slot::Str(k).to_dyn(), Slot::Str(v).to_dyn()])
                        })
                        .collect(),
                )],
            ),
            Slot::OptSecret(None) => data("None", vec![]),
            Slot::OptSecret(Some(s)) => data(
                "Some",
                vec![(
                    "value",
                    crate::tracewire::unredacted_secret(Slot::Str(s).to_dyn()),
                )],
            ),
            Slot::OptStr(None) => data("None", vec![]),
            Slot::OptStr(Some(s)) => data("Some", vec![("value", Slot::Str(s).to_dyn())]),
            Slot::Dyn(v) => v.clone(),
            Slot::Node(id) => data("Node", vec![("id", Slot::Str(id).to_dyn())]),
            Slot::NodeList(ids) => Val::Variant(
                LIST,
                vec![Val::List(
                    ids.iter().map(|i| Slot::Node(i).to_dyn()).collect(),
                )],
            ),
            Slot::Opaque => Val::Variant(OPAQUE, vec![Val::Str("value".into())]),
            Slot::Handler => Val::Variant(OPAQUE, vec![Val::Str("handler".into())]),
            Slot::Level(r) => data(LEVELS[(*r as usize).min(3)], vec![]),
            Slot::StrPairs(kv) => Val::Variant(
                LIST,
                vec![Val::List(
                    kv.iter()
                        .map(|(k, v)| {
                            Val::Variant(
                                TUPLE,
                                vec![Val::List(vec![
                                    Slot::Str(k).to_dyn(),
                                    Slot::Str(v).to_dyn(),
                                ])],
                            )
                        })
                        .collect(),
                )],
            ),
            Slot::Command(program, args) => data(
                "proc.Command",
                vec![
                    ("program", Slot::Str(program).to_dyn()),
                    ("args", Slot::StrList(args.clone()).to_dyn()),
                    ("vars", Val::Variant(LIST, vec![Val::List(vec![])])),
                    ("clear_env", Slot::Bool(false).to_dyn()),
                    ("cwd", Slot::Unit.to_dyn()),
                    ("input", Slot::Unit.to_dyn()),
                    ("unconfined", Slot::Bool(false).to_dyn()),
                ],
            ),
            Slot::ProcOut(code, signal, stdout, stderr) => data(
                "Output",
                vec![
                    ("code", opt_int(*code)),
                    ("signal", opt_int(*signal)),
                    ("stdout", Slot::Bytes(stdout).to_dyn()),
                    ("stderr", Slot::Bytes(stderr).to_dyn()),
                ],
            ),
            Slot::ProcErr(program, reason, message) => data(
                "ProcError",
                vec![
                    ("program", Slot::Str(program).to_dyn()),
                    ("reason", data(REASONS[(*reason).min(3)], vec![])),
                    ("message", Slot::Str(message).to_dyn()),
                ],
            ),
            Slot::FsErr(path, reason) => data(
                "FsError",
                vec![
                    ("path", Slot::Str(path).to_dyn()),
                    ("reason", Slot::Str(reason).to_dyn()),
                ],
            ),
        }
    }
}

/// A recorded unsigned word read back as a native word.
pub fn uint_of(v: &Val) -> Option<i64> {
    match v {
        Val::Variant(INT, f) => match f[..] {
            [Val::Int(n)] => Some(n),
            _ => None,
        },
        Val::Variant(WIDE, f) => match &f[..] {
            [Val::Str(s)] => s.parse::<u64>().ok().map(|n| n as i64),
            _ => None,
        },
        _ => None,
    }
}

/// The running task's path as a trace names it: the indices of `par concurrent` tasks joined
/// by `.`, empty for the root task (R398).
fn task_path() -> String {
    dotted(&crate::sched::path())
}

fn dotted(path: &[usize]) -> String {
    path.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

struct Entry {
    task: String,
    index: i128,
    capability: String,
    op: String,
    args: i128,
    result: Vec<u8>,
}

#[derive(Default)]
struct Rec {
    /// The capabilities whose operations it logs, as `record(caps)` names them; `None` for the
    /// recorder of `yan run --record`, which logs every operation.
    caps: Option<Vec<String>>,
    /// The handlers `record(caps)` was given, by capability; it logs an operation run under one
    /// of them or under a handler derived from one (RFC 0176 D3, #3678).
    through: Vec<(String, i64)>,
    entries: Vec<Entry>,
    next: HashMap<String, i128>,
    /// The polls of each task since its last entry ([`crate::waits`]).
    polls: HashMap<String, crate::waits::Polls>,
    /// The handlers the operations ran under and their seeds, as the header names them.
    bound: crate::tracewire::Bound,
}

/// One `replay(trace)` handler: each task's entries and how many of them it has consumed.
struct Table {
    streams: HashMap<String, Vec<Entry>>,
    cursor: HashMap<String, usize>,
}

struct Divergence {
    task: String,
    index: usize,
    expected: String,
    got: String,
}

/// The recorders that are on. Nested recorders each log from their start (#2497): the trace
/// file of `yan run --record` stays complete, and the trace of an in-program `record(caps)`
/// holds the operations of its capabilities since it began.
struct Recs {
    /// The recorder of `yan run --record`, which writes the trace file.
    run: Option<Rec>,
    /// The recorders the program made with `record(caps)`, by `Recorder.id`.
    made: Vec<Rec>,
}

impl Recs {
    fn on(&self) -> bool {
        self.run.is_some() || !self.made.is_empty()
    }

    fn all(&mut self) -> impl Iterator<Item = &mut Rec> {
        self.run.iter_mut().chain(self.made.iter_mut())
    }
}

struct State {
    recs: Recs,
    tables: Vec<Table>,
    diverged: Option<Divergence>,
}

static STATE: Mutex<State> = Mutex::new(State {
    recs: Recs {
        run: None,
        made: Vec::new(),
    },
    tables: Vec::new(),
    diverged: None,
});

fn state() -> crate::os::MutexGuard<'static, State> {
    STATE.lock().expect("the replay state")
}

pub(crate) fn registered(h: i64) -> bool {
    h.checked_sub(REPLAY_BASE)
        .and_then(|i| usize::try_from(i).ok())
        .is_some_and(|i| i < state().tables.len())
}

fn describe(capability: &str, op: &str, args: i128) -> String {
    format!("{capability}.{op}({args})")
}

/// How a hooked operation runs.
pub enum Run {
    /// On its own handler; the digest of its arguments when a recorder is on.
    Live(Option<i128>),
    /// Under `replay`: the recorded outcome, whether it succeeded and its `Dyn` value.
    Replayed(bool, Val),
    /// Under `replay`, and the operation differs from the next entry (`ReplayDiverged`).
    Diverged,
}

/// The start of operation `capability.op` under handler `h` with `args`.
pub fn begin(h: i64, capability: &str, op: &str, args: &[Slot]) -> Run {
    begin_checked(h, capability, op, args).unwrap_or_else(|message| unsupported(message))
}

fn begin_checked(h: i64, capability: &str, op: &str, args: &[Slot]) -> Result<Run, &'static str> {
    let mut st = state();
    if h < REPLAY_BASE {
        return Ok(if st.recs.on() {
            Run::Live(Some(digest(
                capability,
                args.iter().map(Slot::to_dyn).collect(),
            )))
        } else {
            Run::Live(None)
        });
    }
    st.diverged = None;
    let args = digest(capability, args.iter().map(Slot::to_dyn).collect());
    let got = describe(capability, op, args);
    let Some(t) = st.tables.get_mut((h - REPLAY_BASE) as usize) else {
        return Err("replay of a handler that is not a trace");
    };
    let task = task_path();
    let index = *t.cursor.entry(task.clone()).or_default();
    let divergence = match t.streams.get(&task).and_then(|s| s.get(index)) {
        None => Some(("end of trace".to_owned(), got)),
        Some(e) if (e.capability.as_str(), e.op.as_str(), e.args) != (capability, op, args) => {
            Some((describe(&e.capability, &e.op, e.args), got))
        }
        Some(_) => None,
    };
    if let Some((expected, got)) = divergence {
        st.diverged = Some(Divergence {
            task,
            index,
            expected,
            got,
        });
        return Ok(Run::Diverged);
    }
    *t.cursor.entry(task.clone()).or_default() += 1;
    from_outcome(&t.streams[&task][index].result)
        .map(|(ok, v)| Run::Replayed(ok, v))
        .ok_or("replay of a result that is not canonical Wire bytes")
}

/// A live operation's end: logs it, in every recorder that is on, when `begin` said one is.
pub fn end(h: i64, digest: Option<i128>, capability: &str, op: &str, binding: &str, r: Slot) {
    let Some(args) = digest else { return };
    let seed = match capability {
        "rand" => crate::rand::seed_of(h),
        "cluster" if h < REPLAY_BASE => crate::cluster::sim_seed(h).map(|s| s as u64),
        "fault" => crate::fault::seed_of(h),
        _ => None,
    };
    let result = outcome(
        capability,
        !matches!(r, Slot::FsErr(..) | Slot::ProcErr(..)),
        r.to_dyn(),
    );
    let op = Op {
        task: task_path(),
        capability,
        lineage: lineage(capability, h),
        op,
        args,
        binding: format!("{capability}={binding}"),
        seed,
        result,
    };
    state().recs.log(&op);
}

/// One live operation as the recorders log it.
struct Op<'a> {
    task: String,
    capability: &'a str,
    /// The handler it ran under and each handler that one derives from, nearest first.
    lineage: Vec<i64>,
    op: &'a str,
    args: i128,
    /// `capability=handler`, as the header names it.
    binding: String,
    seed: Option<u64>,
    result: Vec<u8>,
}

impl Recs {
    fn log(&mut self, o: &Op) {
        for rec in self.all() {
            if rec.caps.is_some()
                && !rec
                    .through
                    .iter()
                    .any(|(c, h)| c == o.capability && o.lineage.contains(h))
            {
                continue;
            }
            rec.bound.note(&o.binding, o.seed);
            rec.push(&o.task, o.capability, o.op, o.args, o.result.clone());
        }
    }
}

impl Rec {
    fn push(&mut self, task: &str, capability: &str, op: &str, args: i128, result: Vec<u8>) {
        self.polls.remove(task);
        let index = self.next.entry(task.to_owned()).or_default();
        self.entries.push(Entry {
            task: task.to_owned(),
            index: *index,
            capability: capability.into(),
            op: op.into(),
            args,
            result,
        });
        *index += 1;
    }
}

/// The running task polls `op` in a run that records a trace file.
pub(crate) fn poll(op: crate::waits::Op) {
    if let Some(rec) = state().recs.run.as_mut() {
        rec.polls.entry(task_path()).or_default().poll(op);
    }
}

/// `op` of task `task` ended so in a run that records a trace file.
pub(crate) fn ended(task: Vec<usize>, op: crate::waits::Op, end: crate::waits::End) {
    if let Some(rec) = state().recs.run.as_mut() {
        let task = dotted(&task);
        let polls = rec.polls.get(&task).map_or(0, |p| p.of(op));
        rec.push(
            &task,
            crate::waits::CAPABILITY,
            op.name(),
            0,
            crate::waits::encode(polls, end),
        );
    }
}

fn toolchain() -> String {
    format!(
        "{}.{}",
        env!("CARGO_PKG_VERSION_MAJOR"),
        env!("CARGO_PKG_VERSION_MINOR")
    )
}

/// The handler `h` of `capability` and each handler it derives from, nearest first: `fs.only`,
/// `fs.sub`, `env.only`, `rand.split` and `log.span` derive one (RFC 0176 D3).
fn lineage(capability: &str, h: i64) -> Vec<i64> {
    let parent = |h: i64| -> Option<i64> {
        let u = u64::try_from(h).ok()?;
        let p = match capability {
            #[cfg(feature = "hosted")]
            "fs" => crate::fshandler::parent(u)?,
            "env" => crate::envhandler::parent(u)?,
            "log" => crate::loghandler::parent(u)?,
            "rand" => return crate::rand::parent(h),
            _ => return None,
        };
        i64::try_from(p).ok()
    };
    let mut out = vec![h];
    while let Some(p) = parent(*out.last().expect("one")) {
        out.push(p);
    }
    out
}

/// `record_through(r, capability, handle)`: recorder `id` also logs the operations run under
/// handler `h` of `capability` and under the handlers derived from it (RFC 0176 D3).
///
/// # Safety
/// `capability` is a live `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_rec_through(id: i64, capability: *const String, h: i64) {
    // SAFETY: the caller's contract.
    let capability = unsafe { &*capability }.clone();
    let mut st = state();
    let rec = usize::try_from(id)
        .ok()
        .and_then(|i| st.recs.made.get_mut(i))
        .unwrap_or_else(|| unsupported("`record_through` of a value that is not a `Recorder`"));
    rec.through.push((capability, h));
}

/// `record(caps)`: a fresh recorder of the capabilities `caps` names, beside any that are on;
/// its `Recorder.id`.
///
/// # Safety
/// `caps` is a `List` of `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_rec_start(caps: *const List) -> i64 {
    // SAFETY: the caller's contract.
    let caps = unsafe { caps.as_ref() }
        .map(|l| {
            l.slots()
                .iter()
                // SAFETY: each word of `caps` is a live `Str` block.
                .map(|w| unsafe { &*(*w as *const String) }.clone())
                .collect()
        })
        .unwrap_or_else(|| unsupported("`record` of a value that is not a list of capabilities"));
    let made = &mut state().recs.made;
    made.push(Rec {
        caps: Some(caps),
        ..Rec::default()
    });
    made.len() as i64 - 1
}

#[cfg(feature = "hosted")]
static RECORD_TO: crate::os::OnceLock<std::path::PathBuf> = crate::os::OnceLock::new();

#[cfg(feature = "hosted")]
extern "C" fn write_record() {
    if let Some(path) = RECORD_TO.get()
        && let Err(e) = std::fs::write(path, record_file())
    {
        eprintln!("cannot write `{}`: {e}", path.display());
    }
}

/// `yan run --record`: records from the start of the run and writes the trace to `path` when
/// the process ends, however it ends (normal exit, `exit`, a panic's exit).
#[cfg(feature = "hosted")]
pub fn record_run(path: std::path::PathBuf) {
    #[cfg(unix)]
    use libc::atexit;
    #[cfg(not(unix))]
    unsafe extern "C" {
        fn atexit(f: extern "C" fn()) -> core::ffi::c_int;
    }
    state().recs.run = Some(Rec::default());
    crate::waits::record();
    RECORD_TO.get_or_init(|| path);
    // SAFETY: `write_record` is a plain `extern "C"` function with no arguments.
    unsafe { atexit(write_record) };
}

/// The trace file of the recording (7.6): header, then every entry of the root task.
pub fn record_file() -> Vec<u8> {
    let st = state();
    let rec = st.recs.run.as_ref().expect("a recording");
    crate::tracewire::file(&crate::tracewire::File {
        toolchain: &toolchain(),
        build: &crate::tracewire::build(),
        bound: &rec.bound,
        entries: rec
            .entries
            .iter()
            .map(|e| {
                (
                    e.task.clone(),
                    e.index,
                    e.capability.clone(),
                    e.op.clone(),
                    e.args,
                    e.result.clone(),
                )
            })
            .collect(),
    })
}

fn strs(xs: &[String]) -> i64 {
    let l = leak_list(List::images(
        1,
        xs.iter().map(|x| str_block(x) as u64).collect(),
    ));
    l as i64
}

/// Names the build of this executable, which each trace it makes carries: the edition and the
/// identity hashes of its root items, one to a line.
///
/// # Safety
/// Both are live `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_rec_build(edition: *const String, roots: *const String) {
    // SAFETY: the caller's contract.
    let [edition, roots] = [edition, roots].map(|s| unsafe { &*s }.clone());
    crate::tracewire::set_build(crate::tracewire::Build {
        edition,
        roots: roots.lines().map(str::to_owned).collect(),
    });
}

/// A part of `trace()`'s `Trace` of recorder `id`, built as a native block, in the order of the
/// fields of `TraceHeader` and `Trace`: 0 the toolchain, 1 the root item hashes, 2 the edition,
/// 3 the bindings, 4 the seeds, 5 the entries.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_rec_part(id: i64, part: i64) -> i64 {
    let st = state();
    let Some(rec) = usize::try_from(id).ok().and_then(|i| st.recs.made.get(i)) else {
        unsupported("`trace` of a recorder that `record` did not make");
    };
    match part {
        0 => str_block(&toolchain()) as i64,
        1 => strs(&crate::tracewire::build().roots),
        2 => str_block(&crate::tracewire::build().edition) as i64,
        3 => strs(rec.bound.bindings()),
        4 => leak_list(List::images(1, rec.bound.seeds())) as i64,
        _ => {
            let mut data = Vec::new();
            for e in &rec.entries {
                data.extend([
                    str_block(&e.task) as u64,
                    e.index as u64,
                    str_block(&e.capability) as u64,
                    str_block(&e.op) as u64,
                    e.args as u64,
                    leak(e.result.clone()) as u64,
                ]);
            }
            leak_list(List::images(ENTRY_WORDS, data)) as i64
        }
    }
}

/// `replay(trace)`: a handler for the trace's entries, given as the native `list[TraceEntry]`.
///
/// `live` is a `List` of `Str` blocks naming the capabilities whose entries are skipped, or null.
///
/// # Safety
/// `entries` is a `List` of `TraceEntry` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_replay_new(entries: *const List, live: *const List) -> i64 {
    // SAFETY: the caller's contract.
    let l = unsafe { &*entries };
    // SAFETY: a non-null `live` is a `List` of `Str` blocks.
    let live: Vec<&String> = unsafe { live.as_ref() }.map_or_else(Vec::new, |l| {
        l.slots()
            .iter()
            .map(|w| unsafe { &*(*w as *const String) })
            .collect()
    });
    let mut streams: HashMap<String, Vec<Entry>> = HashMap::new();
    for e in l.slots().chunks(ENTRY_WORDS) {
        // SAFETY: each pointer word of an entry is a live `Str` or `Bytes` block.
        let (task, capability, op, result) = unsafe {
            (
                &*(e[0] as *const String),
                &*(e[2] as *const String),
                &*(e[3] as *const String),
                &*(e[5] as *const Vec<u8>),
            )
        };
        if live.contains(&capability) {
            continue;
        }
        streams.entry(task.clone()).or_default().push(Entry {
            task: task.clone(),
            index: e[1] as i64 as i128,
            capability: capability.clone(),
            op: op.clone(),
            args: i128::from(e[4] as i64),
            result: result.clone(),
        });
    }
    let mut st = state();
    st.tables.push(Table {
        streams,
        cursor: HashMap::new(),
    });
    REPLAY_BASE + st.tables.len() as i64 - 1
}

/// A field of the `ReplayDiverged` the last replayed operation fails with: 0 the task, 1 the
/// index, 2 the expected operation, 3 the got operation; 4 is 1 when that operation diverged.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_replay_div(part: i64) -> i64 {
    if !RECORDS {
        return 0;
    }
    let st = state();
    if part == 4 {
        return i64::from(st.diverged.is_some());
    }
    let Some(d) = &st.diverged else {
        unsupported("`ReplayDiverged` without a divergence");
    };
    match part {
        0 => str_block(&d.task) as i64,
        1 => d.index as i64,
        2 => str_block(&d.expected) as i64,
        _ => str_block(&d.got) as i64,
    }
}

/// The operation index and the message of a `diverged` panic for the last replayed operation,
/// when it diverged (R1202): native code raises the panic at the site key `diverged`, and the
/// runtime, which holds the divergence, names the task, the index and both operations.
pub(crate) fn divergence_text() -> Option<(usize, String)> {
    let st = state();
    let d = st.diverged.as_ref()?;
    let m = crate::panic_text::diverged(d.index, &d.task, &d.expected, &d.got);
    Some((d.index, m))
}

crate::os::per_thread! {
    /// The arguments pushed for the next hooked operation, and its digest while it runs live.
    static HOOK: core::cell::RefCell<Hook> = const { core::cell::RefCell::new(Hook::new()) };
}

struct Hook {
    args: Vec<(i64, i64)>,
    digest: Option<i128>,
    out: Option<Val>,
    /// The replayed outcome is a failure (only an `fs` operation records one).
    failed: bool,
}

impl Hook {
    const fn new() -> Self {
        Self {
            args: Vec::new(),
            digest: None,
            out: None,
            failed: false,
        }
    }
}

/// A recorder is on or a `replay` was made: plain `par` then runs its arms inline, so the
/// entries of one task keep their order and arms need no path of their own.
pub fn active() -> bool {
    let st = state();
    st.recs.on() || !st.tables.is_empty()
}

/// Whether the program can record or replay. One without an operating system has no `std.replay`,
/// so what only a recording runs is left out of it.
const RECORDS: bool = cfg!(feature = "hosted");

fn recording(h: i64) -> bool {
    RECORDS && (h >= REPLAY_BASE || state().recs.on())
}

/// What only a replay calls.
fn replaying() {
    if !RECORDS {
        unsupported("a replay without an operating system");
    }
}

/// A hooked operation's argument, in order: kind 0 an int, 1 a `Str` block, 2 a `Duration` or
/// 3 a `Mono` by its low word, 5 a `log` level's rank, 6 a `list[tuple[str, str]]` block, 8 a
/// `bytearray` (recorded as the opaque `value`), 9 a `list[str]` block, 10 then 11 a `Command`'s
/// program and argument list, 14 then 15 the schemas of a value of one slot (a `Str` block of
/// [`crate::dynslots`] JSON) and that slot. Kind 4 follows a time argument with its high word,
/// which must be the sign of the low one: the codec records 64-bit nanoseconds.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hook_arg(kind: i64, word: i64) {
    if !RECORDS {
        return;
    }
    HOOK.with(|h| {
        let mut h = h.borrow_mut();
        if kind == 4 {
            let lo = h.args.last().map_or(0, |a| a.1);
            check_wide(word, lo);
        } else {
            h.args.push((kind, word));
        }
    });
}

fn check_wide(hi: i64, lo: i64) {
    if hi != lo >> 63 {
        unsupported("record or replay of a time beyond 64 bits of nanoseconds");
    }
}

fn name<'a>(p: *const String) -> &'a str {
    // SAFETY: the lowering passes a `Str` block literal.
    unsafe { &*p }
}

/// The start of a hooked operation: 0 runs it live, 1 means `yan_rt_hook_out` holds the recorded
/// result, 2 that the replay diverged.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hook_begin(h: i64, capability: *const String, op: *const String) -> i64 {
    if !RECORDS {
        return 0;
    }
    let args = HOOK.with(|k| core::mem::take(&mut k.borrow_mut().args));
    let (capability, op) = (name(capability), name(op));
    if !recording(h) {
        return 0;
    }
    let slots: Vec<Slot> = args
        .iter()
        .enumerate()
        .filter(|(_, a)| !matches!(a.0, 11 | 14))
        .map(|(i, &(k, w))| match k {
            // A `Command`: its program, with its argument list (kind 11) right after.
            10 => Slot::Command(
                name(w as *const String),
                // SAFETY: the lowering passes the `list[str]` block of the command as kind 11.
                unsafe { &*(args[i + 1].1 as *const List) }
                    .slots()
                    .iter()
                    .map(|&p| name(p as *const String))
                    .collect(),
            ),
            1 => Slot::Str(name(w as *const String)),
            2 => Slot::Duration(w),
            3 => Slot::Mono(w),
            // SAFETY: the lowering passes a `list[tuple[str, str]]` block for kind 6.
            6 => Slot::StrPairs(unsafe { crate::loghandler::pairs(w as *const List) }),
            5 => Slot::Level(w),
            // A `bytearray` argument: the codec records it as the opaque `value`.
            8 => Slot::Opaque,
            // SAFETY: the lowering passes a `list[str]` block for kind 9.
            9 => Slot::StrList(
                unsafe { &*(w as *const List) }
                    .slots()
                    .iter()
                    .map(|&p| name(p as *const String))
                    .collect(),
            ),
            15 => {
                let sc = crate::wireslots::schemas(name(args[i - 1].1 as *const String));
                // SAFETY: the lowering stages the schemas as kind 14 right before, and the value
                // in kind 15 is the one slot of their root type.
                Slot::Dyn(unsafe { crate::dynslots::read(&sc, &[w as u64]) })
            }
            _ => Slot::Int(w),
        })
        .collect();
    match begin(h, capability, op, &slots) {
        Run::Live(d) => {
            HOOK.with(|k| k.borrow_mut().digest = d);
            0
        }
        Run::Replayed(ok, v) if ok || matches!(capability, "fs" | "proc") => {
            HOOK.with(|k| {
                let mut k = k.borrow_mut();
                k.out = Some(v);
                k.failed = !ok;
            });
            1
        }
        Run::Replayed(..) => unsupported(&format!("replay of a failing `{op}`")),
        Run::Diverged => 2,
    }
}

/// The handler a trace header names for `capability` bound to `h`: `Seeded` for a seeded `rand`,
/// `Sim` for `cluster`, `FaultHandler` for a `never()` or `sim(seed)` fault handler, `live` for
/// a host handler, as the interpreter names them.
pub(crate) fn binding(h: i64, capability: &str) -> &'static str {
    if capability == "rand" && crate::rand::is_seeded(h) {
        "Seeded"
    } else if capability == "fault" && crate::fault::is_made(h) {
        "FaultHandler"
    } else if capability == "cluster" {
        "Sim"
    } else {
        "live"
    }
}

fn finish(h: i64, capability: *const String, op: *const String, r: Slot) {
    if !RECORDS {
        return;
    }
    let digest = HOOK.with(|k| k.borrow_mut().digest.take());
    let (capability, op) = (name(capability), name(op));
    end(h, digest, capability, op, binding(h, capability), r);
}

/// The end of a live hooked operation whose result is `kind` 0 unit, 1 int, 2 bool, 3 `str`
/// (`a` the block), 4 `str | None` (`a` the tag, `b` the block), 5 `Instant` or 6 `Mono` (`a` the
/// low word, `b` the high), 7 `list[str]` (`a` the block), 8 `dict[str, str]` (`a` the block),
/// 9 a failing `fs` operation (`a` the path block, `b` the reason block), 11 `bytes` (`a` the block),
/// 12 a handler, 13 `Secret[str] | None` (`a` whether present, `b` the content's block), 15 a `Node` (`a` its id block),
/// 16 a `list[Node]` (`a` the block of id blocks), 17 a value of any shape [`crate::dynslots`]
/// reads (`a` a block of its slots, `b` the `Str` block of its schemas' JSON), 18 a
/// `rand.shuffle` of the list block `a`, recorded as its permutation from the swap indices
/// staged as kind 30 ([`crate::rand::permutation`]).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hook_end(
    h: i64,
    capability: *const String,
    op: *const String,
    kind: i64,
    a: i64,
    b: i64,
) {
    if !RECORDS {
        return;
    }
    let r = match kind {
        0 => Slot::Unit,
        1 => Slot::Int(a),
        2 => Slot::Bool(a != 0),
        3 => Slot::Str(name(a as *const String)),
        // SAFETY: the lowering passes a `bytes` block.
        11 => Slot::Bytes(unsafe { &*(a as *const Vec<u8>) }),
        12 => Slot::Handler,
        13 => Slot::OptSecret((a != 0).then(|| name(b as *const String))),
        5 | 6 => {
            check_wide(b, a);
            if kind == 5 {
                Slot::Instant(a)
            } else {
                Slot::Mono(a)
            }
        }
        9 => Slot::FsErr(name(a as *const String), name(b as *const String)),
        14 => {
            let w = HOOK.with(|k| core::mem::take(&mut k.borrow_mut().args));
            let word = |kind: i64| w.iter().find(|x| x.0 == kind).map_or(0, |x| x.1);
            let opt = |present: i64, v: i64| (word(present) != 0).then(|| word(v));
            // SAFETY: the lowering stages `bytes` blocks for the output kinds 24 and 25.
            let bytes = |kind: i64| unsafe { &*(word(kind) as *const Vec<u8>) };
            let r = if a != 0 {
                Slot::ProcOut(opt(20, 21), opt(22, 23), bytes(24), bytes(25))
            } else {
                Slot::ProcErr(
                    name(word(26) as *const String),
                    word(27) as usize,
                    name(word(28) as *const String),
                )
            };
            finish(h, capability, op, r);
            return;
        }
        7 | 16 => {
            // SAFETY: the lowering passes a `list[str]` or `list[Node]` block.
            let l = unsafe { &*(a as *const List) };
            let xs: Vec<&str> = l
                .slots()
                .iter()
                .map(|&p| name(p as *const String))
                .collect();
            let r = if kind == 7 {
                Slot::StrList(xs)
            } else {
                Slot::NodeList(xs)
            };
            finish(h, capability, op, r);
            return;
        }
        15 => Slot::Node(name(a as *const String)),
        18 => {
            // The swap indices `rand.shuffle` staged as kind 30, taken even off the record.
            let w = HOOK.with(|k| core::mem::take(&mut k.borrow_mut().args));
            let js = w.iter().filter(|x| x.0 == 30).map(|x| x.1 as usize);
            // SAFETY: the lowering passes the shuffled list's block.
            let n = unsafe { crate::abi::yan_rt_list_len(a as *const List) } as usize;
            let p = crate::rand::permutation(n, js);
            let p = p.iter().map(|&i| Slot::Int(i as i64).to_dyn()).collect();
            finish(
                h,
                capability,
                op,
                Slot::Dyn(Val::Variant(LIST, vec![Val::List(p)])),
            );
            return;
        }
        17 => {
            // Read only for the recorder: a live run off the record keeps its value as it is.
            if HOOK.with(|k| k.borrow().digest.is_none()) {
                finish(h, capability, op, Slot::Unit);
                return;
            }
            let sc = crate::wireslots::schemas(name(b as *const String));
            // SAFETY: the lowering passes a block of exactly the root type's slots.
            let w =
                unsafe { crate::abi::codec_input(a as *const u64, crate::dynslots::width(&sc)) };
            // SAFETY: the slots hold a live value of the root type.
            let v = unsafe { crate::dynslots::read(&sc, w) };
            finish(h, capability, op, Slot::Dyn(v));
            return;
        }
        8 => {
            // SAFETY: the lowering passes a `dict[str, str]` block.
            let m = unsafe { &*(a as *const Map) };
            let kv: Vec<(&str, &str)> = m
                .slots()
                .chunks(2)
                .map(|e| (name(e[0] as *const String), name(e[1] as *const String)))
                .collect();
            finish(h, capability, op, Slot::StrDict(kv));
            return;
        }
        _ => Slot::OptStr((a != 0).then(|| name(b as *const String))),
    };
    finish(h, capability, op, r);
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hook_end_f(h: i64, capability: *const String, op: *const String, x: f64) {
    finish(h, capability, op, Slot::Float(x));
}

fn bad<T>() -> T {
    unsupported("replay of a result of another type")
}

fn out() -> Val {
    replaying();
    HOOK.with(|k| k.borrow_mut().out.take())
        .unwrap_or_else(|| unsupported("a replayed result that is missing"))
}

fn str_field(v: &Val) -> Option<&str> {
    match v {
        Val::Variant(STR, f) => match &f[..] {
            [Val::Str(s)] => Some(s),
            _ => None,
        },
        _ => None,
    }
}

/// The id of a recorded `Node`.
fn node_id(v: &Val) -> Option<&str> {
    match v {
        Val::Variant(DATA, f) => match &f[..] {
            [Val::Str(n), Val::List(fs)] if n == "Node" => match fs.first() {
                Some(Val::Tuple(p)) => p.get(1).and_then(str_field),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// The replayed result as a word: an int or bool as is, a `str` as a new block; kind 4 reads a
/// `str | None`, as 0 for `None`; 5 and 6 the low word of an `Instant` or `Mono`; 7 and 8 a new
/// `list[str]` or `dict[str, str]` block; 9 whether the replayed outcome is a failing `fs` one
/// (read without consuming it), 10 its reason as a new block, 11 a new `bytes` block, 15 a `Node`'s
/// id as a new `str` block, 16 a `list[Node]` as a new `list[str]` block.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hook_out(kind: i64) -> i64 {
    replaying();
    if kind == 9 {
        return i64::from(HOOK.with(|k| k.borrow().failed));
    }
    if (20..=28).contains(&kind) {
        return proc_word(kind);
    }
    let v = out();
    match (kind, &v) {
        (0, _) => 0,
        (1, _) => uint_of(&v).unwrap_or_else(bad),
        (2, Val::Variant(BOOL, f)) => match f[..] {
            [Val::Bool(b)] => i64::from(b),
            _ => bad(),
        },
        (3, _) => str_block(str_field(&v).unwrap_or_else(bad)) as i64,
        (15, _) => str_block(node_id(&v).unwrap_or_else(bad)) as i64,
        (16, Val::Variant(LIST, f)) => match &f[..] {
            [Val::List(xs)] => {
                let xs: Vec<&str> = xs.iter().map(|x| node_id(x).unwrap_or_else(bad)).collect();
                str_list(xs.into_iter()) as i64
            }
            _ => bad(),
        },
        (11, Val::Variant(BYTES, f)) => match &f[..] {
            [Val::Bytes(b)] => crate::abi::leak(b.clone()) as i64,
            _ => bad(),
        },
        (10, Val::Variant(DATA, f)) => match &f[..] {
            [Val::Str(n), Val::List(fs)] if n == "FsError" => match fs.get(1) {
                Some(Val::Tuple(p)) => {
                    str_block(p.get(1).and_then(str_field).unwrap_or_else(bad)) as i64
                }
                _ => bad(),
            },
            _ => bad(),
        },
        (5 | 6, Val::Variant(k, f)) if *k == if kind == 5 { INSTANT } else { MONO } => {
            match f[..] {
                [Val::Int(n)] => n,
                _ => bad(),
            }
        }
        (7, Val::Variant(LIST, f)) => match &f[..] {
            [Val::List(xs)] => {
                let xs: Vec<&str> = xs
                    .iter()
                    .map(|x| str_field(x).unwrap_or_else(bad))
                    .collect();
                str_list(xs.into_iter()) as i64
            }
            _ => bad(),
        },
        (8, Val::Variant(DICT, f)) => match &f[..] {
            [Val::List(kv)] => {
                let pairs: Vec<(&str, &str)> = kv
                    .iter()
                    .map(|e| {
                        let Val::Tuple(p) = e else { bad() };
                        let [k, v] = &p[..] else { bad() };
                        (
                            str_field(k).unwrap_or_else(bad),
                            str_field(v).unwrap_or_else(bad),
                        )
                    })
                    .collect();
                // The map refuses a duplicate key as a program panic, so a trace that holds one
                // is refused here, as a replay error, before any block is built.
                let mut keys = crate::os::HashSet::new();
                if !pairs.iter().all(|(k, _)| keys.insert(*k)) {
                    unsupported("replay of a `dict` with a duplicate key");
                }
                let m = Map::new("s", 1, 1);
                for (k, v) in pairs {
                    let key = [str_block(k) as u64];
                    // SAFETY: `m` is fresh; the value slot is valid until the next push.
                    unsafe { *yan_rt_map_push(m, key.as_ptr()) = str_block(v) as u64 };
                }
                m as i64
            }
            _ => bad(),
        },
        (4, Val::Variant(DATA, f)) => match &f[..] {
            [Val::Str(n), Val::List(fs)] if n == "None" && fs.is_empty() => 0,
            [Val::Str(n), Val::List(fs)] if n == "Some" => match &fs[..] {
                [Val::Tuple(p)] => {
                    str_block(p.get(1).and_then(str_field).unwrap_or_else(bad)) as i64
                }
                _ => bad(),
            },
            _ => bad(),
        },
        (12, Val::Variant(DATA, f)) => match &f[..] {
            [Val::Str(n), Val::List(fs)] if n == "None" && fs.is_empty() => 0,
            // A secret is recorded as its hash: a present one replays as the redacted text,
            // which `expose` refuses.
            [Val::Str(n), Val::List(fs)] if n == "Some" => match &fs[..] {
                [Val::Tuple(p)] => match p.get(1) {
                    Some(Val::Variant(SECRET, h)) => match &h[..] {
                        [Val::Bytes(h)] => str_block(&redacted_text(h)) as i64,
                        _ => bad(),
                    },
                    _ => bad(),
                },
                _ => bad(),
            },
            _ => bad(),
        },
        _ => bad(),
    }
}

/// One word of a replayed `proc.run` outcome, read without consuming it: 20 and 22 whether the
/// exit code or the signal is present, 21 and 23 its value, 24 and 25 stdout and stderr as new
/// `bytes` blocks, 26 and 28 a `ProcError`'s program and message as new blocks, 27 its reason tag.
fn proc_word(kind: i64) -> i64 {
    let v = HOOK.with(|k| k.borrow().out.clone()).unwrap_or_else(bad);
    let Val::Variant(DATA, f) = &v else { bad() };
    let [Val::Str(_), Val::List(fs)] = &f[..] else {
        bad()
    };
    let field = |n: usize| match fs.get(n) {
        Some(Val::Tuple(p)) => p.get(1).unwrap_or_else(bad),
        _ => bad(),
    };
    let opt = |v: &Val| match v {
        Val::Variant(DATA, f) => match &f[..] {
            [Val::Str(n), Val::List(fs)] if n == "None" && fs.is_empty() => None,
            [Val::Str(n), Val::List(fs)] if n == "Some" => match &fs[..] {
                [Val::Tuple(p)] => p.get(1).and_then(uint_of),
                _ => bad(),
            },
            _ => bad(),
        },
        _ => bad(),
    };
    let blob = |v: &Val| match v {
        Val::Variant(BYTES, f) => match &f[..] {
            [Val::Bytes(b)] => crate::abi::leak(b.clone()) as i64,
            _ => bad(),
        },
        _ => bad(),
    };
    match kind {
        20 => i64::from(opt(field(0)).is_some()),
        21 => opt(field(0)).unwrap_or(0),
        22 => i64::from(opt(field(1)).is_some()),
        23 => opt(field(1)).unwrap_or(0),
        24 => blob(field(2)),
        25 => blob(field(3)),
        26 => str_block(str_field(field(0)).unwrap_or_else(bad)) as i64,
        27 => match field(1) {
            Val::Variant(DATA, f) => match &f[..] {
                [Val::Str(n), _] => REASONS.iter().position(|r| r == n).unwrap_or_else(bad) as i64,
                _ => bad(),
            },
            _ => bad(),
        },
        _ => str_block(str_field(field(2)).unwrap_or_else(bad)) as i64,
    }
}

/// The replayed `bytes` result into the `bytearray` block `buf`, which must have its length.
///
/// # Safety
/// `buf` is a `bytearray` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_hook_fill(buf: *mut Vec<u8>) {
    let Val::Variant(BYTES, f) = out() else { bad() };
    let [Val::Bytes(b)] = &f[..] else { bad() };
    // SAFETY: the caller's contract.
    let buf = unsafe { &mut *buf };
    if b.len() != buf.len() {
        unsupported(&format!(
            "replay of `crypto_rand.fill_bytes`: the buffer holds {} bytes, the trace {}",
            buf.len(),
            b.len()
        ));
    }
    buf.copy_from_slice(b);
}

/// Replay of `rand.shuffle`: the recorded permutation reorders the list block `l` in place
/// (7.6, R305). Each element moves whole, so ownership is unchanged.
///
/// # Safety
/// `l` is a `List` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_hook_permute(l: *mut List) {
    let Val::Variant(LIST, f) = out() else { bad() };
    let [Val::List(xs)] = &f[..] else { bad() };
    // A word that is not an index is -1, which no permutation holds.
    let xs: Vec<i64> = xs.iter().map(|x| uint_of(x).unwrap_or(-1)).collect();
    // SAFETY: the caller's contract.
    let n = unsafe { crate::abi::yan_rt_list_len(l) } as usize;
    // SAFETY: as above.
    let l = unsafe { &mut *l };
    match crate::rand::recorded_permutation(&xs, n) {
        Ok(p) => l.permute(&p),
        Err(why) => unsupported(&why),
    }
}

/// The replayed result, a value of any shape [`crate::dynslots`] lays out, into `into`; `schema`
/// is the `Str` block of its schemas' JSON.
///
/// # Safety
/// `into` has room for the root type's slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_hook_out_dyn(into: *mut u64, schema: *const String, capacity: u64) {
    replaying();
    let capacity = capacity as usize;
    let sc = crate::wireslots::schemas(name(schema));
    if crate::dynslots::width(&sc) != capacity {
        unsupported("a replay schema whose width differs from its destination");
    }
    let slots = crate::dynslots::lay_out(&sc, out()).unwrap_or_else(bad);
    if slots.len() != capacity {
        unsupported("a replay result whose width differs from its destination");
    }
    // SAFETY: the caller's contract.
    unsafe { crate::abi::store_slots(into, slots) };
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hook_out_f() -> f64 {
    match out() {
        Val::Variant(FLOAT, f) => match f[..] {
            [Val::Float(x)] => x,
            _ => bad(),
        },
        _ => bad(),
    }
}

/// `expose` of a `Secret[str]` whose content is the block `s`: panics `diverged` when the secret
/// was replayed from a trace, which holds only its hash (7.6, 17.4).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_secret_expose(s: *const String) {
    if crate::tracewire::is_redacted(name(s)) {
        crate::actor::panic_with("diverged", crate::tracewire::REDACTED_EXPOSE);
    }
}

/// An operation that no hook records yet: fails loudly when a recorder or `replay` is on. `why`
/// is what native code cannot record, or empty.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hook_refuse(
    h: i64,
    capability: *const String,
    op: *const String,
    why: *const String,
) {
    if recording(h) {
        let (capability, op, why) = (name(capability), name(op), name(why));
        if why.is_empty() {
            unsupported(&format!("record or replay of `{capability}.{op}` (#1979)"));
        }
        unsupported(&format!("record or replay of `{capability}.{op}`: {why}"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn draw(task: &str) -> Op<'static> {
        Op {
            task: task.into(),
            capability: "rand",
            lineage: vec![0],
            op: "below",
            args: 0,
            binding: "rand=Seeded".into(),
            seed: Some(3),
            result: Vec::new(),
        }
    }

    /// Nested recorders each log every operation from their start (#2497): the run's recorder
    /// keeps what came before a program's `record(caps)`, and each program recorder indexes from 0.
    #[test]
    fn malformed_outcome_releases_state_before_recording_shutdown() {
        const CHILD: &str = "YAN_TEST_REPLAY_SHUTDOWN_PATH";
        if let Some(path) = std::env::var_os(CHILD) {
            record_run(path.into());
            let h = {
                let mut st = state();
                let h = REPLAY_BASE + st.tables.len() as i64;
                let entry = Entry {
                    task: task_path(),
                    index: 0,
                    capability: "rand".into(),
                    op: "next_u64".into(),
                    args: digest("rand", vec![]),
                    result: vec![],
                };
                st.tables.push(Table {
                    streams: HashMap::from([(entry.task.clone(), vec![entry])]),
                    cursor: HashMap::new(),
                });
                h
            };
            let _ = begin(h, "rand", "next_u64", &[]);
            panic!("an invalid outcome must stop replay");
        }

        let file = std::env::temp_dir().join(format!("yan-replay-shutdown-{}", std::process::id()));
        let _ = std::fs::remove_file(&file);
        let mut child = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "replay::tests::malformed_outcome_releases_state_before_recording_shutdown",
            ])
            .env(CHILD, &file)
            .stdout(std::process::Stdio::null())
            .spawn()
            .unwrap();
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if std::time::Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                panic!("recording shutdown did not finish");
            }
            std::thread::sleep(std::time::Duration::from_millis(10));
        };
        let trace = std::fs::read(&file);
        let _ = std::fs::remove_file(file);
        assert_eq!(status.code(), Some(2));
        assert!(!trace.expect("exit callback wrote the recording").is_empty());
    }

    #[test]
    fn nested_recorders_each_log_from_their_start() {
        let mut recs = Recs {
            run: Some(Rec::default()),
            made: Vec::new(),
        };
        recs.log(&draw(""));
        recs.made.push(Rec::default());
        recs.log(&draw(""));
        recs.made.push(Rec::default());
        recs.log(&draw(""));
        recs.log(&draw("0"));
        let count = |r: &Rec| r.entries.len();
        let run = recs.run.as_ref().expect("the run's recorder");
        assert_eq!(
            (count(run), count(&recs.made[0]), count(&recs.made[1])),
            (4, 3, 2)
        );
        let indices: Vec<(&str, i128)> = recs.made[1]
            .entries
            .iter()
            .map(|e| (e.task.as_str(), e.index))
            .collect();
        assert_eq!(indices, [("", 0), ("0", 0)]);
        assert_eq!(recs.made[1].bound.bindings(), ["rand=Seeded"]);
        assert_eq!(recs.made[1].bound.seeds(), [3]);
    }

    /// A recorder logs only the operations run under the handlers `record(caps)` was given and
    /// those derived from them, and its header names only their bindings; the run's recorder
    /// still logs every one (RFC 0176 D3, #3678).
    #[test]
    fn a_recorder_logs_only_the_handlers_it_was_given() {
        let mut recs = Recs {
            run: Some(Rec::default()),
            made: vec![Rec {
                caps: Some(vec!["metrics".into()]),
                through: vec![("metrics".into(), 4)],
                ..Rec::default()
            }],
        };
        let metrics = |lineage: Vec<i64>| Op {
            capability: "metrics",
            op: "counter",
            lineage,
            binding: "metrics=DiscardMetrics".into(),
            seed: None,
            ..draw("")
        };
        recs.log(&draw(""));
        recs.log(&metrics(vec![4]));
        recs.log(&metrics(vec![5]));
        recs.log(&metrics(vec![6, 4]));
        let run = recs.run.as_ref().expect("the run's recorder");
        assert_eq!((run.entries.len(), recs.made[0].entries.len()), (4, 2));
        let rec = &recs.made[0];
        assert_eq!(
            (rec.entries[0].capability.as_str(), rec.entries[0].index),
            ("metrics", 0)
        );
        assert_eq!(rec.bound.bindings(), ["metrics=DiscardMetrics"]);
        assert!(rec.bound.seeds().is_empty());
    }

    #[test]
    fn a_replayed_dict_with_a_duplicate_key_is_a_replay_error() {
        const CHILD: &str = "YAN_TEST_REPLAY_DUPLICATE_DICT";
        const NAME: &str = "replay::tests::a_replayed_dict_with_a_duplicate_key_is_a_replay_error";
        if std::env::var_os(CHILD).is_some() {
            let pair = |k, v| Val::Tuple(vec![Slot::Str(k).to_dyn(), Slot::Str(v).to_dyn()]);
            let dict = Val::Variant(DICT, vec![Val::List(vec![pair("a", "1"), pair("a", "2")])]);
            HOOK.with(|h| h.borrow_mut().out = Some(dict));
            yan_rt_hook_out(8);
            panic!("a duplicate key must stop replay");
        }
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", NAME, "--nocapture"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{stderr}");
        assert!(
            stderr.contains("replay of a `dict` with a duplicate key"),
            "{stderr}"
        );
    }

    /// A `replay` handler stands in for every branch of a `par`, and is no seeded handler, so
    /// a header never names it `Seeded` (#2495).
    #[test]
    fn a_replay_handler_splits_into_itself() {
        let h = {
            let mut st = state();
            let h = REPLAY_BASE + st.tables.len() as i64;
            st.tables.push(Table {
                streams: HashMap::new(),
                cursor: HashMap::new(),
            });
            h
        };
        assert_eq!(crate::rand::branch(h, 0, 1), Ok(h));
        assert_eq!(binding(h, "rand"), "live");
        assert_eq!(binding(0, "rand"), "live");
        let s = crate::rand::seeded(u64::MAX, false);
        assert_eq!(binding(s, "rand"), "Seeded");
        let b = crate::rand::branch(s, 0, 0).unwrap();
        assert_ne!(b, s);
        assert_eq!(binding(b, "rand"), "Seeded");
    }

    /// The digest of `metrics.counter("hits", 2)`, pinned: the interpreter asserts the same
    /// number, so a trace replays across backends.
    pub const COUNTER_DIGEST: i128 = 7_801_101_558_306_293_586;

    #[test]
    fn a_digest_is_over_the_wire_bytes_of_the_arguments() {
        let d = digest(
            "metrics",
            [Slot::Str("hits"), Slot::Int(2)]
                .iter()
                .map(Slot::to_dyn)
                .collect(),
        );
        assert_eq!(d, COUNTER_DIGEST);
    }

    /// The digest of `proc.run(Command("git", ["--version"]))`, pinned: the interpreter asserts
    /// the same number.
    pub const COMMAND_DIGEST: i128 = 1_127_572_574_985_189_565;

    #[test]
    fn a_command_digests_as_the_interpreter_command_record() {
        let d = digest(
            "proc",
            vec![Slot::Command("git", vec!["--version"]).to_dyn()],
        );
        assert_eq!(d, COMMAND_DIGEST);
    }

    #[test]
    fn a_replayed_shuffle_moves_whole_elements_in_the_recorded_order() {
        let p = Val::List([1, 2, 0].map(|i| Slot::Int(i).to_dyn()).to_vec());
        HOOK.with(|k| k.borrow_mut().out = Some(Val::Variant(LIST, vec![p])));
        let mut l = List::images(2, vec![10, 11, 20, 21, 30, 31]);
        // SAFETY: `l` is a `List`.
        unsafe { yan_rt_hook_permute(&mut l) };
        assert_eq!(l.slots()[..], [20, 21, 30, 31, 10, 11]);
    }

    #[test]
    fn a_word_beyond_63_bits_is_a_wide_and_reads_back() {
        let v = Slot::Uint(u64::MAX).to_dyn();
        assert!(matches!(v, Val::Variant(WIDE, _)));
        assert_eq!(uint_of(&v), Some(-1));
        assert_eq!(uint_of(&Slot::Uint(7).to_dyn()), Some(7));
    }

    #[test]
    fn times_and_text_collections_are_recorded_as_the_codec_values() {
        for (slot, kind) in [
            (Slot::Duration(7), DURATION),
            (Slot::Instant(7), INSTANT),
            (Slot::Mono(7), MONO),
        ] {
            assert!(matches!(slot.to_dyn(), Val::Variant(k, _) if k == kind));
        }
        let d = Slot::StrDict(vec![("A", "1")]).to_dyn();
        assert!(
            matches!(&d, Val::Variant(DICT, f) if matches!(&f[0], Val::List(kv) if kv.len() == 1))
        );
        let l = outcome("io", true, Slot::StrList(vec!["x", "y"]).to_dyn());
        assert_eq!(
            from_outcome(&l).unwrap().1,
            Slot::StrList(vec!["x", "y"]).to_dyn()
        );
    }

    #[test]
    fn an_optional_text_is_recorded_as_the_option_data() {
        assert!(matches!(Slot::OptStr(None).to_dyn(), Val::Variant(DATA, _)));
        let some = outcome("io", true, Slot::OptStr(Some("x")).to_dyn());
        let (_, v) = from_outcome(&some).unwrap();
        assert_eq!(v, Slot::OptStr(Some("x")).to_dyn());
    }

    #[test]
    fn a_recorded_outcome_reads_back() {
        let bytes = outcome("io", true, Slot::Uint(5).to_dyn());
        let (ok, v) = from_outcome(&bytes).unwrap();
        assert!(ok);
        assert_eq!(uint_of(&v), Some(5));
    }

    #[test]
    fn a_secret_is_recorded_as_its_hash_and_replays_as_the_redacted_text() {
        let bytes = outcome("env", true, Slot::OptSecret(Some("hunter2")).to_dyn());
        assert!(!bytes.windows(7).any(|w| w == b"hunter2"));
        let again = outcome("env", true, Slot::OptSecret(Some("hunter2")).to_dyn());
        assert_eq!(bytes, again);
        let other = outcome("env", true, Slot::OptSecret(Some("hunter3")).to_dyn());
        assert_ne!(bytes, other);
        HOOK.with(|k| k.borrow_mut().out = Some(from_outcome(&bytes).unwrap().1));
        let p = yan_rt_hook_out(12) as *const String;
        // SAFETY: `hook_out` made a fresh `Str` block.
        let text = unsafe { &*p };
        assert!(crate::tracewire::is_redacted(text));
        assert!(!text.contains("hunter2"));
    }
}
