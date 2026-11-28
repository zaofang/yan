//! The recorder (7.6, R305): `record()` starts logging every capability operation the run
//! performs, and `trace()` returns the log as a `Trace`.

use std::collections::HashMap;
use std::hash::Hasher as _;

use yan_std::registry::{Effect, Id, entry, id::*};

use super::bind::{Bind, bad_args};
use super::{Fnv, Value};

struct Entry {
    task: Vec<usize>,
    index: i128,
    id: Id,
    args: i128,
    result: String,
}

#[derive(Default)]
pub(crate) struct Rec {
    entries: Vec<Entry>,
    next: HashMap<Vec<usize>, i128>,
}

/// The digest of a capability operation's arguments, without its handler; none for a call that
/// is not a capability operation.
pub(crate) fn digest(id: Id, args: &[Value]) -> Option<i128> {
    if entry(id).effect != Effect::Cap {
        return None;
    }
    let mut h = Fnv::default();
    h.write(format!("{:?}", args.get(1..).unwrap_or_default()).as_bytes());
    Some(i128::from(h.finish() >> 1))
}

impl Rec {
    pub(crate) fn log(&mut self, id: Id, task: &[usize], args: i128, r: &Result<Value, Value>) {
        let next = self.next.entry(task.to_vec()).or_default();
        let index = *next;
        *next += 1;
        // The canonical `Wire` encoding of the result is a later slice (#1965); until then it is
        // the result's debug text.
        let result = match r {
            Ok(v) => format!("{v:?}"),
            Err(v) => format!("fail {v:?}"),
        };
        self.entries.push(Entry {
            task: task.to_vec(),
            index,
            id,
            args,
            result,
        });
    }

    fn trace(&self) -> Value {
        let entries = self
            .entries
            .iter()
            .map(|e| {
                // `std.<module>.<op>`
                let path = entry(e.id).path;
                let mut parts = path.splitn(3, '.').skip(1);
                let (capability, op) = (parts.next().unwrap_or(""), parts.next().unwrap_or(""));
                let task = e
                    .task
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join(".");
                Value::Data {
                    name: "TraceEntry".into(),
                    fields: vec![
                        ("task".into(), Value::Str(task.into())),
                        ("index".into(), Value::Int(e.index)),
                        ("capability".into(), Value::Str(capability.into())),
                        ("op".into(), Value::Str(op.into())),
                        ("args".into(), Value::Int(e.args)),
                        ("result".into(), Value::Bytes(e.result.as_bytes().into())),
                    ],
                }
            })
            .collect();
        Value::Data {
            name: "Trace".into(),
            fields: vec![("entries".into(), Value::List(entries))],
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
