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
        streams.entry(self::task(task)?).or_default().push(Entry {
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
    })
}

/// The identity hashes of the root items a trace file's header names (R305).
pub fn roots(bytes: &[u8]) -> Result<Vec<String>, String> {
    yan_rt::tracewire::read(bytes, &crate::record::toolchain()).map(|t| t.roots)
}

/// The `Replay` of a trace file (7.6), for the debugger (R306), which feeds it every capability
/// `main` takes.
pub(crate) fn from_file(bytes: &[u8]) -> Result<Replay, String> {
    let t = yan_rt::tracewire::read(bytes, &crate::record::toolchain())?;
    let mut streams: HashMap<Vec<usize>, Vec<Entry>> = HashMap::new();
    for e in t.entries {
        let task = task(&e.task).ok_or("not a trace file (7.6)")?;
        streams.entry(task).or_default().push(Entry {
            capability: e.capability,
            op: e.op,
            args: e.args,
            result: e.result,
        });
    }
    Ok(Replay {
        streams,
        cursor: HashMap::new(),
        made: false,
    })
}

/// The path of the task that a trace names `path`.
fn task(path: &str) -> Option<Vec<usize>> {
    (path.split('.').filter(|_| !path.is_empty()))
        .map(|i| i.parse().ok())
        .collect()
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

/// Whether the fail type `t` is `ReplayDiverged` or a union with it (R1201).
pub(crate) fn declared(t: &yan_core::ast::Type) -> bool {
    use yan_core::ast::Type;
    match t {
        Type::Union(ms) => ms.iter().any(declared),
        Type::Refined { ty, .. } => declared(ty),
        Type::Named(n) => is_diverged(&yan_core::std_origin::value_name(&n.path)),
        _ => false,
    }
}

/// Whether `name` is the record `ReplayDiverged` of std.
pub(crate) fn is_diverged(name: &str) -> bool {
    crate::std_origin::is(name, "test", "ReplayDiverged")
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

    /// The panic of a run that ended before the trace of a file did: the first entry left, by task.
    pub(crate) fn ended(&self) -> R<()> {
        let at = |t: &[usize]| self.cursor.get(t).copied().unwrap_or(0);
        let left = self.streams.iter().filter(|(t, s)| at(t) < s.len());
        let Some(task) = left.map(|(t, _)| t).min() else {
            return Ok(());
        };
        let (index, expected) = self.expected(task);
        let (task, got) = (
            crate::record::task_path(task),
            yan_rt::panic_text::END_OF_RUN,
        );
        crate::panic_with(
            "diverged",
            yan_rt::panic_text::diverged(index, &task, &expected, got),
        )
    }

    /// The recorded result of the next operation of `task`, which must be `id` with arguments of
    /// digest `args`, or how the two differ.
    pub(crate) fn take(&mut self, id: Id, task: &[usize], args: i128) -> Result<&[u8], Value> {
        let (capability, op) = crate::record::split(id);
        let next = self.cursor.entry(task.to_vec()).or_default();
        match self.streams.get(task).and_then(|s| s.get(*next)) {
            Some(e) if (e.capability.as_str(), e.op.as_str(), e.args) == (capability, op, args) => {
                *next += 1;
                Ok(&e.result)
            }
            _ => {
                let (index, expected) = self.expected(task);
                Err(diverged(
                    task,
                    index,
                    expected,
                    describe(capability, op, args),
                ))
            }
        }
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
        let result = match self.take(id, task, args) {
            Ok(r) => r,
            Err(d) => return Ok(Err(d)),
        };
        if tracewire::is_handler_op(id) {
            return Ok(Ok(Value::Unit));
        }
        if id == STD_RAND_CHOICE {
            return crate::rand::chosen(given, result).map(Ok);
        }
        match tracewire::from_outcome(result) {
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
        crate::crypto_rand::check(id, given)?;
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
