//! The recorder (7.6, R305): `record()` starts logging every capability operation the run
//! performs, and `trace()` returns the log as a `Trace`.

use std::collections::HashMap;

use yan_std::registry::{Effect, Id, entry, id::*};

use super::bind::{Bind, bad_args};
use super::{Value, tracewire};

/// A task path as a trace names it: indices joined by `.`.
pub(crate) fn task_path(task: &[usize]) -> String {
    task.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

struct Entry {
    task: Vec<usize>,
    index: i128,
    id: Id,
    args: i128,
    /// The `Outcome` as canonical `Wire` bytes (`tracewire`).
    result: Vec<u8>,
}

#[derive(Default)]
pub(crate) struct Rec {
    entries: Vec<Entry>,
    next: HashMap<Vec<usize>, i128>,
    /// `capability=handler` for each handler an operation ran under, in first-use order.
    bindings: Vec<String>,
    seeds: Vec<i64>,
}

/// `std.<module>.<op>` as its capability and operation.
pub(crate) fn split(id: Id) -> (&'static str, &'static str) {
    let mut parts = entry(id).path.splitn(3, '.').skip(1);
    (parts.next().unwrap_or(""), parts.next().unwrap_or(""))
}

/// The toolchain minor that writes a trace; a trace replays on the minor that wrote it (20.2).
pub(crate) fn toolchain() -> String {
    format!(
        "{}.{}",
        env!("CARGO_PKG_VERSION_MAJOR"),
        env!("CARGO_PKG_VERSION_MINOR")
    )
}

/// Whether std function `id` is a capability operation: one a trace records and the wall-clock
/// profile times (R305, R307).
pub(crate) fn is_capability_op(id: Id) -> bool {
    entry(id).effect == Effect::Cap
}

/// The digest of a capability operation's arguments, without its handler; none for a call that
/// is not a capability operation.
pub(crate) fn digest(id: Id, args: &[Value]) -> Option<i128> {
    if !is_capability_op(id) {
        return None;
    }
    let args = args.get(1..).unwrap_or_default();
    Some(yan_rt::tracewire::digest(
        split(id).0,
        args.iter().map(tracewire::to_dyn).collect(),
    ))
}

impl Rec {
    /// Logs one operation run under `handler`, its result after the capability's redaction hook
    /// (`yan_rt::tracewire::HOOKS`): a `Secret` is recorded as the hash of its content.
    pub(crate) fn log(
        &mut self,
        id: Id,
        handler: &Value,
        task: &[usize],
        args: i128,
        r: &Result<Value, Value>,
    ) {
        self.bind(split(id).0, handler);
        let next = self.next.entry(task.to_vec()).or_default();
        let index = *next;
        *next += 1;
        let capability = split(id).0;
        let result = match r {
            Ok(_) if tracewire::is_handler_op(id) => tracewire::handler_outcome(capability),
            _ => tracewire::outcome(capability, r),
        };
        if crate::cov::mode() == crate::cov::Mode::Debug {
            let (capability, op) = split(id);
            crate::debug::sink::cap(task_path(task), index, capability, op);
        }
        self.entries.push(Entry {
            task: task.to_vec(),
            index,
            id,
            args,
            result,
        });
    }

    fn bind(&mut self, capability: &str, handler: &Value) {
        let (name, seed) = match handler {
            Value::Cap(_) => ("live", None),
            Value::Data { name, fields } => (
                name.as_str(),
                fields.iter().find_map(|(n, v)| match (n.as_str(), v) {
                    ("seed", Value::Int(s)) => i64::try_from(*s).ok(),
                    _ => None,
                }),
            ),
            _ => ("handler", None),
        };
        let b = format!("{capability}={name}");
        if !self.bindings.contains(&b) {
            self.bindings.push(b);
        }
        if let Some(s) = seed
            && !self.seeds.contains(&s)
        {
            self.seeds.push(s);
        }
    }

    /// The trace file `yan run --record` writes (7.6): header, then every entry.
    pub(crate) fn file(&self) -> Vec<u8> {
        yan_rt::tracewire::file(&yan_rt::tracewire::File {
            toolchain: &toolchain(),
            build: &yan_rt::tracewire::build(),
            bindings: &self.bindings,
            seeds: &self.seeds,
            entries: self
                .entries
                .iter()
                .map(|e| {
                    let (capability, op) = split(e.id);
                    (
                        task_path(&e.task),
                        e.index,
                        capability.into(),
                        op.into(),
                        e.args,
                        e.result.clone(),
                    )
                })
                .collect(),
        })
    }

    fn trace(&self) -> Value {
        let entries = self
            .entries
            .iter()
            .map(|e| {
                let (capability, op) = split(e.id);
                let task = task_path(&e.task);
                Value::Data {
                    name: "TraceEntry".into(),
                    fields: vec![
                        ("task".into(), Value::Str(task.into())),
                        ("index".into(), Value::Int(e.index)),
                        ("capability".into(), Value::Str(capability.into())),
                        ("op".into(), Value::Str(op.into())),
                        ("args".into(), Value::Int(e.args)),
                        ("result".into(), Value::Bytes(e.result.as_slice().into())),
                    ],
                }
            })
            .collect();
        let strs =
            |xs: &[String]| Value::List(xs.iter().map(|x| Value::Str(x.as_str().into())).collect());
        let build = yan_rt::tracewire::build();
        let header = Value::Data {
            name: "TraceHeader".into(),
            fields: vec![
                ("toolchain".into(), Value::Str(toolchain().into())),
                ("roots".into(), strs(&build.roots)),
                ("edition".into(), Value::Str(build.edition.as_str().into())),
                ("bindings".into(), strs(&self.bindings)),
                (
                    "seeds".into(),
                    Value::List(self.seeds.iter().map(|s| Value::Int((*s).into())).collect()),
                ),
            ],
        };
        Value::Data {
            name: "Trace".into(),
            fields: vec![
                ("header".into(), header),
                ("entries".into(), Value::List(entries)),
            ],
        }
    }
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_TEST_RECORD,
        Bind::Cap(|it, _| {
            it.rec = Some(Rec::default());
            Ok(Value::Data {
                name: "Recorder".into(),
                fields: vec![("id".into(), Value::Int(0))],
            })
        }),
    ),
    (
        STD_TEST_TRACE,
        Bind::Cap(|it, a| match (a, &it.rec) {
            ([Value::Data { .. }], Some(rec)) => Ok(rec.trace()),
            _ => bad_args(STD_TEST_TRACE),
        }),
    ),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_capability_operation_has_a_redaction_hook() {
        let missing: Vec<&str> = yan_std::registry::ENTRIES
            .iter()
            .enumerate()
            .filter(|(_, e)| e.effect == Effect::Cap)
            .map(|(i, _)| split(Id(i as u16)).0)
            .filter(|c| yan_rt::tracewire::hook(c).is_none())
            .collect();
        assert!(missing.is_empty(), "no redaction hook: {missing:?}");
    }

    #[test]
    fn the_digest_of_a_counter_matches_the_native_runtime() {
        let args = [Value::Int(0), Value::Str("hits".into()), Value::Int(2)];
        assert_eq!(
            digest(STD_METRICS_COUNTER, &args),
            Some(7_801_101_558_306_293_586)
        );
    }

    #[test]
    fn the_digest_of_a_command_matches_the_native_runtime() {
        let cmd = crate::proc::command(
            Value::Str("git".into()),
            Value::List([Value::Str("--version".into())].into_iter().collect()),
        );
        assert_eq!(
            digest(STD_PROC_RUN, &[Value::Unit, cmd]),
            Some(1_127_572_574_985_189_565)
        );
    }
}
