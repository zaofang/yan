//! The replay handler (7.6, R305): `replay(trace)` feeds a `Trace` back to the capability
//! operations of a run and fails `ReplayDiverged` at the first one that differs.

use std::collections::HashMap;

use yan_std::registry::{Id, entry, id::*};

use super::bind::{Bind, bad_args};
use super::{Interp, R, Value, tracewire, unsupported};

struct Entry {
    capability: String,
    op: String,
    args: i128,
    result: Vec<u8>,
}

/// One `replay(trace)` handler: each task's entries and how many of them it has consumed.
pub(crate) struct Replay {
    streams: HashMap<Vec<usize>, Vec<Entry>>,
    cursor: HashMap<Vec<usize>, usize>,
    /// A `replay(trace)` the program made, rather than the replay of a trace file that stands in
    /// for the live capabilities (R306). A recorder does not log what the program's replay
    /// serves (#2490).
    pub(crate) made: bool,
    /// For the replay of a trace file, the handler the file's header binds each capability to,
    /// which the replay stands in for (#2496).
    bound: HashMap<String, String>,
}

pub(crate) const HANDLER: &str = "ReplayHandler";

/// `live` names the capabilities whose entries `replay` skips: they run on their own handlers.
fn parse(trace: &Value, live: &[String]) -> Option<Replay> {
    let Value::Data { fields, .. } = trace else {
        return None;
    };
    let [_, (_, Value::List(entries))] = &fields[..] else {
        return None;
    };
    let mut streams: HashMap<Vec<usize>, Vec<Entry>> = HashMap::new();
    for e in entries.iter() {
        let Value::Data { fields, .. } = e else {
            return None;
        };
        let [
            (_, Value::Str(task)),
            _,
            (_, Value::Str(capability)),
            (_, Value::Str(op)),
            (_, Value::Int(args)),
            (_, Value::Bytes(result)),
        ] = &fields[..]
        else {
            return None;
        };
        if live.iter().any(|l| l == capability.as_ref()) {
            continue;
        }
        let task = if task.is_empty() {
            Vec::new()
        } else {
            task.split('.')
                .map(|i| i.parse().ok())
                .collect::<Option<_>>()?
        };
        streams.entry(task).or_default().push(Entry {
            capability: capability.to_string(),
            op: op.to_string(),
            args: *args,
            result: result.to_vec(),
        });
    }
    Some(Replay {
        streams,
        cursor: HashMap::new(),
        made: true,
        bound: HashMap::new(),
    })
}

/// The `Replay` of a trace file (7.6), for the debugger (R306), which feeds it every capability
/// `main` takes: the entries of a capability bound only to handlers the program makes itself
/// (`seeded`, `fake_fs`) are skipped, since those handlers run again as they ran. A capability
/// bound both live and to such a handler cannot be told apart entry by entry, so it is refused.
/// The identity hashes of the root items a trace file's header names (R305).
pub fn roots(bytes: &[u8]) -> Result<Vec<String>, String> {
    use yan_rt::wire::{Limits, Val, decode};
    let lim = Limits {
        depth: 16,
        bytes: bytes.len(),
        len: usize::MAX,
    };
    let bad = || "not a trace file (7.6)".to_owned();
    let Ok(Val::Record(f)) = decode(&yan_rt::tracewire::schemas("File"), bytes, lim) else {
        return Err(bad());
    };
    let Some(Val::List(roots)) = f.get(1) else {
        return Err(bad());
    };
    roots
        .iter()
        .map(|r| match r {
            Val::Str(s) => Ok(s.clone()),
            _ => Err(bad()),
        })
        .collect()
}

pub(crate) fn from_file(bytes: &[u8]) -> Result<Replay, String> {
    use yan_rt::wire::{Limits, Val, decode};
    let lim = Limits {
        depth: 16,
        bytes: bytes.len(),
        len: usize::MAX,
    };
    let bad = || "not a trace file (7.6)".to_owned();
    let Ok(Val::Record(f)) = decode(&yan_rt::tracewire::schemas("File"), bytes, lim) else {
        return Err(bad());
    };
    let [
        Val::Str(toolchain),
        _roots,
        _edition,
        Val::List(bindings),
        _seeds,
        Val::List(entries),
    ] = &f[..]
    else {
        return Err(bad());
    };
    if *toolchain != crate::record::toolchain() {
        return Err(format!(
            "the trace was written by toolchain {toolchain}, and a trace replays only on the minor that wrote it (20.2)"
        ));
    }
    let mut live: Vec<&str> = Vec::new();
    let mut made: Vec<&str> = Vec::new();
    let mut bound = HashMap::new();
    for b in bindings {
        let Val::Str(b) = b else { return Err(bad()) };
        let (cap, handler) = b.split_once('=').ok_or_else(bad)?;
        bound
            .entry(cap.to_owned())
            .or_insert_with(|| handler.to_owned());
        if handler == "live" {
            &mut live
        } else {
            &mut made
        }
        .push(cap);
    }
    if let Some(c) = live.iter().find(|c| made.contains(c)) {
        return Err(format!(
            "not supported yet: replaying a trace that binds `{c}` both live and to a handler the program makes (R306)"
        ));
    }
    let mut streams: HashMap<Vec<usize>, Vec<Entry>> = HashMap::new();
    for e in entries {
        let Val::Record(e) = e else { return Err(bad()) };
        let [
            Val::Str(task),
            _,
            Val::Str(capability),
            Val::Str(op),
            Val::Int(args),
            Val::Bytes(result),
        ] = &e[..]
        else {
            return Err(bad());
        };
        if made.contains(&capability.as_str()) {
            continue;
        }
        let task = if task.is_empty() {
            Vec::new()
        } else {
            task.split('.')
                .map(|i| i.parse().ok())
                .collect::<Option<_>>()
                .ok_or_else(bad)?
        };
        streams.entry(task).or_default().push(Entry {
            capability: capability.clone(),
            op: op.clone(),
            args: i128::from(*args),
            result: result.clone(),
        });
    }
    Ok(Replay {
        streams,
        cursor: HashMap::new(),
        made: false,
        bound,
    })
}

/// A replay handler value for replay `id`, which stands in for a capability.
pub(crate) fn handler_value(id: usize) -> Value {
    Value::Data {
        name: HANDLER.into(),
        fields: vec![("id".into(), Value::Int(id as i128))],
    }
}

/// The replay a call's handler argument names, if it is one.
pub(crate) fn handler(args: &[Value]) -> Option<usize> {
    match args.first() {
        Some(Value::Data { name, fields }) if name == HANDLER => match &fields[..] {
            [(_, Value::Int(i))] => Some(*i as usize),
            _ => None,
        },
        _ => None,
    }
}

fn diverged(task: &[usize], index: usize, expected: String, got: String) -> Value {
    let task = task
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(".");
    Value::Data {
        name: crate::std_origin::name("test", "ReplayDiverged"),
        fields: vec![
            ("task".into(), Value::Str(task.into())),
            ("index".into(), Value::Int(index as i128)),
            ("expected".into(), Value::Str(expected.into())),
            ("got".into(), Value::Str(got.into())),
        ],
    }
}

/// The operation as a trace entry names it: `capability.op(args digest)`.
fn describe(capability: &str, op: &str, args: i128) -> String {
    format!("{capability}.{op}({args})")
}

impl Replay {
    /// The capability, the operation and the result of the next entry of `task`.
    pub(crate) fn next(&self, task: &[usize]) -> Option<(&str, &str, &[u8])> {
        let at = self.cursor.get(task).copied().unwrap_or(0);
        let e = self.streams.get(task)?.get(at)?;
        Some((&e.capability, &e.op, &e.result))
    }

    /// The next entry of `task` is used up.
    pub(crate) fn skip(&mut self, task: &[usize]) {
        *self.cursor.entry(task.to_vec()).or_default() += 1;
    }

    /// The index of the next entry of `task`, and that entry as a divergence names it.
    pub(crate) fn expected(&self, task: &[usize]) -> (usize, String) {
        let at = self.cursor.get(task).copied().unwrap_or(0);
        let entry = self.streams.get(task).and_then(|s| s.get(at));
        let named = |e: &Entry| describe(&e.capability, &e.op, e.args);
        (at, entry.map_or_else(|| "end of trace".into(), named))
    }

    /// The handler a trace header names for `capability` served by this replay: the one the
    /// trace file recorded, `live` when it recorded none.
    pub(crate) fn stands_for(&self, capability: &str) -> &str {
        self.bound.get(capability).map_or("live", String::as_str)
    }

    /// The recorded outcome of the next operation of `task`, which must be `id` with the
    /// arguments `given`, whose digest is `args`.
    fn step(
        &mut self,
        id: Id,
        task: &[usize],
        args: i128,
        given: &[Value],
    ) -> R<Result<Value, Value>> {
        let path = entry(id).path;
        let mut parts = path.splitn(3, '.').skip(1);
        let (capability, op) = (parts.next().unwrap_or(""), parts.next().unwrap_or(""));
        let got = describe(capability, op, args);
        let next = self.cursor.entry(task.to_vec()).or_default();
        let index = *next;
        let Some(e) = self.streams.get(task).and_then(|s| s.get(index)) else {
            return Ok(Err(diverged(task, index, "end of trace".into(), got)));
        };
        if (e.capability.as_str(), e.op.as_str(), e.args) != (capability, op, args) {
            let expected = describe(&e.capability, &e.op, e.args);
            return Ok(Err(diverged(task, index, expected, got)));
        }
        *next += 1;
        if tracewire::is_handler_op(id) {
            return Ok(Ok(Value::Unit));
        }
        if id == STD_RAND_CHOICE {
            return crate::rand::chosen(given, &e.result).map(Ok);
        }
        match tracewire::from_outcome(&e.result) {
            Ok(Ok(Value::List(xs))) if id == STD_FS_LIST_DIR => Ok(Ok(Value::List(
                xs.iter()
                    .map(|x| match x {
                        Value::Str(s) => Value::Path(s.clone()),
                        x => x.clone(),
                    })
                    .collect(),
            ))),
            Ok(Ok(Value::Str(z))) if id == STD_ENV_LOCAL_ZONE => match crate::civil::lookup(&z) {
                Some(v) => Ok(Ok(v)),
                None => unsupported(format!("replay of `{path}`: zone `{z}`")),
            },
            Ok(r) => Ok(r),
            Err(why) => unsupported(format!("replay of `{path}`: {why}")),
        }
    }
}

impl Interp<'_> {
    pub(crate) fn replay_step(
        &mut self,
        handler: usize,
        id: Id,
        task: &[usize],
        args: i128,
        given: &[Value],
    ) -> R<Result<Value, Value>> {
        let r = self.replays[handler].step(id, task, args, given)?;
        if !self.replays[handler].made {
            self.waits.entry();
        }
        // A deadline that cut the operation short was the shield's own inside one (R812).
        if let Err(e) = &r
            && crate::waits::end_of(e) == yan_rt::waits::End::Timeout
        {
            self.shield_hit.set(self.shielded);
        }
        // A derived handler replays from the same trace, so its own operations are fed too.
        Ok(match r {
            Ok(_) if tracewire::is_handler_op(id) => Ok(Value::Data {
                name: HANDLER.into(),
                fields: vec![("id".into(), Value::Int(handler as i128))],
            }),
            r => r,
        })
    }
}

/// The strings of the `live` list argument, when `replay` was given one.
fn live_names(rest: &[Value]) -> Vec<String> {
    match rest.first() {
        Some(Value::List(xs)) => xs
            .iter()
            .filter_map(|x| match x {
                Value::Str(s) => Some(s.to_string()),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

pub(super) static BINDS: &[(Id, Bind)] = &[(
    STD_TEST_REPLAY,
    Bind::Cap(|it, a| match a {
        [trace, rest @ ..] => match parse(trace, &live_names(rest)) {
            Some(r) => {
                it.replays.push(r);
                Ok(Value::Data {
                    name: HANDLER.into(),
                    fields: vec![("id".into(), Value::Int(it.replays.len() as i128 - 1))],
                })
            }
            None => bad_args(STD_TEST_REPLAY),
        },
        _ => bad_args(STD_TEST_REPLAY),
    }),
)];
