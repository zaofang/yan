//! Record and replay state of native code (7.6, R305). `record()` starts a recorder that
//! logs every hooked capability operation; `replay(trace)` makes a table of entries that
//! stands in for a handler, whose id is `REPLAY_BASE` plus the table index. Results are `Dyn`
//! slots (`tracewire`), so a trace replays on either backend.

use std::sync::Mutex;

use crate::abi::{List, leak, str_block};
use crate::actor::unsupported;
use crate::tracewire::{BOOL, BYTES, FLOAT, INT, STR, UNIT, WIDE, digest, from_outcome, outcome};
use crate::wire::Val;

pub const REPLAY_BASE: i64 = 1 << 40;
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
}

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

struct Entry {
    capability: String,
    op: String,
    args: i128,
    result: Vec<u8>,
}

#[derive(Default)]
struct Rec {
    entries: Vec<Entry>,
    bindings: Vec<String>,
    seeds: Vec<i64>,
}

struct Table {
    entries: Vec<Entry>,
    cursor: usize,
}

struct Divergence {
    index: usize,
    expected: String,
    got: String,
}

struct State {
    rec: Option<Rec>,
    tables: Vec<Table>,
    diverged: Option<Divergence>,
}

static STATE: Mutex<State> = Mutex::new(State {
    rec: None,
    tables: Vec::new(),
    diverged: None,
});

fn state() -> std::sync::MutexGuard<'static, State> {
    STATE.lock().expect("the replay state")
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
    let mut st = state();
    if h < REPLAY_BASE {
        return match st.rec {
            Some(_) => Run::Live(Some(digest(args.iter().map(Slot::to_dyn).collect()))),
            None => Run::Live(None),
        };
    }
    st.diverged = None;
    let args = digest(args.iter().map(Slot::to_dyn).collect());
    let got = describe(capability, op, args);
    let st = &mut *st;
    let Some(t) = st.tables.get_mut((h - REPLAY_BASE) as usize) else {
        unsupported("replay of a handler that is not a trace");
    };
    let index = t.cursor;
    let divergence = match t.entries.get(index) {
        None => Some(("end of trace".to_owned(), got)),
        Some(e) if (e.capability.as_str(), e.op.as_str(), e.args) != (capability, op, args) => {
            Some((describe(&e.capability, &e.op, e.args), got))
        }
        Some(_) => None,
    };
    if let Some((expected, got)) = divergence {
        st.diverged = Some(Divergence {
            index,
            expected,
            got,
        });
        return Run::Diverged;
    }
    t.cursor += 1;
    match from_outcome(&t.entries[index].result) {
        Some((ok, v)) => Run::Replayed(ok, v),
        None => unsupported("replay of a result that is not canonical Wire bytes"),
    }
}

/// A live operation's end: logs it when `begin` said a recorder is on.
pub fn end(h: i64, digest: Option<i128>, capability: &str, op: &str, binding: &str, r: Slot) {
    let Some(args) = digest else { return };
    let mut st = state();
    let Some(rec) = &mut st.rec else { return };
    let b = format!("{capability}={binding}");
    if !rec.bindings.contains(&b) {
        rec.bindings.push(b);
    }
    if let Some(seed) = crate::rand::seed_of(h).filter(|_| capability == "rand")
        && !rec.seeds.contains(&seed)
    {
        rec.seeds.push(seed);
    }
    rec.entries.push(Entry {
        capability: capability.into(),
        op: op.into(),
        args,
        result: outcome(true, r.to_dyn()),
    });
}

fn toolchain() -> String {
    format!(
        "{}.{}",
        env!("CARGO_PKG_VERSION_MAJOR"),
        env!("CARGO_PKG_VERSION_MINOR")
    )
}

/// `record()`: a fresh recorder.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_rec_start() -> i64 {
    state().rec = Some(Rec::default());
    0
}

fn strs(xs: &[String]) -> i64 {
    let l = leak(List {
        words: 1,
        data: xs.iter().map(|x| str_block(x) as u64).collect(),
        limit: -1,
    });
    l as i64
}

/// A part of `trace()`'s `Trace`, built as a native block: 0 the toolchain, 1 the bindings,
/// 2 the seeds, 3 the entries.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_rec_part(part: i64) -> i64 {
    let st = state();
    let Some(rec) = &st.rec else {
        unsupported("`trace` without a `record`");
    };
    match part {
        0 => str_block(&toolchain()) as i64,
        1 => strs(&rec.bindings),
        2 => leak(List {
            words: 1,
            data: rec.seeds.iter().map(|s| *s as u64).collect(),
            limit: -1,
        }) as i64,
        _ => {
            let mut data = Vec::new();
            for (i, e) in rec.entries.iter().enumerate() {
                data.extend([
                    str_block("") as u64,
                    i as u64,
                    str_block(&e.capability) as u64,
                    str_block(&e.op) as u64,
                    e.args as u64,
                    leak(e.result.clone()) as u64,
                ]);
            }
            leak(List {
                words: ENTRY_WORDS,
                data,
                limit: -1,
            }) as i64
        }
    }
}

/// `replay(trace)`: a handler for the trace's entries, given as the native `list[TraceEntry]`.
///
/// # Safety
/// `entries` is a `List` of `TraceEntry` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_replay_new(entries: *const List) -> i64 {
    // SAFETY: the caller's contract.
    let l = unsafe { &*entries };
    let mut out = Vec::new();
    for e in l.data.chunks(ENTRY_WORDS) {
        // SAFETY: each pointer word of an entry is a live `Str` or `Bytes` block.
        let (task, capability, op, result) = unsafe {
            (
                &*(e[0] as *const String),
                &*(e[2] as *const String),
                &*(e[3] as *const String),
                &*(e[5] as *const Vec<u8>),
            )
        };
        if !task.is_empty() {
            unsupported("replay of a trace with task paths");
        }
        out.push(Entry {
            capability: capability.clone(),
            op: op.clone(),
            args: i128::from(e[4] as i64),
            result: result.clone(),
        });
    }
    let mut st = state();
    st.tables.push(Table {
        entries: out,
        cursor: 0,
    });
    REPLAY_BASE + st.tables.len() as i64 - 1
}

/// A field of the `ReplayDiverged` the last replayed operation fails with: 0 the task, 1 the
/// index, 2 the expected operation, 3 the got operation; 4 is 1 when that operation diverged.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_replay_div(part: i64) -> i64 {
    let st = state();
    if part == 4 {
        return i64::from(st.diverged.is_some());
    }
    let Some(d) = &st.diverged else {
        unsupported("`ReplayDiverged` without a divergence");
    };
    match part {
        0 => str_block("") as i64,
        1 => d.index as i64,
        2 => str_block(&d.expected) as i64,
        _ => str_block(&d.got) as i64,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The digest of `metrics.counter("hits", 2)`, pinned: the interpreter asserts the same
    /// number, so a trace replays across backends.
    pub const COUNTER_DIGEST: i128 = 7_801_101_558_306_293_586;

    #[test]
    fn a_digest_is_over_the_wire_bytes_of_the_arguments() {
        let d = digest(
            [Slot::Str("hits"), Slot::Int(2)]
                .iter()
                .map(Slot::to_dyn)
                .collect(),
        );
        assert_eq!(d, COUNTER_DIGEST);
    }

    #[test]
    fn a_word_beyond_63_bits_is_a_wide_and_reads_back() {
        let v = Slot::Uint(u64::MAX).to_dyn();
        assert!(matches!(v, Val::Variant(WIDE, _)));
        assert_eq!(uint_of(&v), Some(-1));
        assert_eq!(uint_of(&Slot::Uint(7).to_dyn()), Some(7));
    }

    #[test]
    fn a_recorded_outcome_reads_back() {
        let bytes = outcome(true, Slot::Uint(5).to_dyn());
        let (ok, v) = from_outcome(&bytes).unwrap();
        assert!(ok);
        assert_eq!(uint_of(&v), Some(5));
    }
}
