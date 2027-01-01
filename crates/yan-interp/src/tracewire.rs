//! The `Value` side of the trace codec (7.6, R305): a capability result or argument as a `Dyn`.
//! The schemas, the digest and the file are `yan_rt::tracewire`, which native code shares.

use std::rc::Rc;

use yan_rt::dynslots::{big, civil, deque, int, nanos};
use yan_rt::tracewire::*;
use yan_rt::wire::Val;
use yan_std::registry::{Id, id::*};

use super::{Key, Value};

fn items(xs: impl Iterator<Item = Val>) -> Vec<Val> {
    xs.collect()
}

pub(crate) fn to_dyn(v: &Value) -> Val {
    let opaque = |k: &str| Val::Variant(OPAQUE, vec![Val::Str(k.into())]);
    match v {
        Value::Unit => Val::Variant(UNIT, vec![]),
        Value::Bool(b) => Val::Variant(BOOL, vec![Val::Bool(*b)]),
        // A number is what it is whatever its type.
        Value::Int(i) => int(*i),
        Value::U128(n) => big(&n.to_string()),
        Value::BigInt(n) => big(&n.to_string()),
        Value::Float(f) => Val::Variant(FLOAT, vec![Val::Float(*f)]),
        Value::F32(f) => Val::Variant(FLOAT, vec![Val::Float((*f).into())]),
        Value::Char(c) => Val::Variant(CHAR, vec![Val::Char(*c)]),
        // A path is recorded as its text; `fs.list_dir` replay restores the `Path`.
        Value::Str(s) | Value::Path(s) => Val::Variant(STR, vec![Val::Str(s.to_string())]),
        Value::WindowsPath(w) => Val::Variant(STR, vec![Val::Str(w.text.to_string())]),
        Value::Bytes(b) => Val::Variant(BYTES, vec![Val::Bytes(b.to_vec())]),
        Value::ByteArray(b) => Val::Variant(BYTES, vec![Val::Bytes(b.clone())]),
        // A heap is its array.
        Value::List(xs) | Value::Heap(xs) => {
            Val::Variant(LIST, vec![Val::List(items(xs.iter().map(to_dyn)))])
        }
        Value::Deque(xs, maxlen) => deque(
            items(xs.iter().map(to_dyn)),
            maxlen.map_or(-1, |n| n as i64),
        ),
        // The collections that a record of lists holds are recorded as that record.
        Value::SortedMap(xs) => {
            let list = |x: fn(&(Value, Value)) -> &Value| {
                Val::Variant(
                    LIST,
                    vec![Val::List(items(xs.iter().map(|e| to_dyn(x(e)))))],
                )
            };
            let (keys, vals) = (list(|e| &e.0), list(|e| &e.1));
            data("SortedMap", vec![("keys", keys), ("vals", vals)])
        }
        Value::SortedSet(xs) => {
            let xs = Val::Variant(LIST, vec![Val::List(items(xs.iter().map(to_dyn)))]);
            data("SortedSet", vec![("items", xs)])
        }
        Value::Tuple(xs) => Val::Variant(TUPLE, vec![Val::List(items(xs.iter().map(to_dyn)))]),
        Value::Set(xs) => {
            Val::Variant(SET, vec![Val::List(items(xs.iter().map(|k| to_dyn(&k.0))))])
        }
        Value::Dict(d) => Val::Variant(
            DICT,
            vec![Val::List(items(
                d.iter()
                    .map(|(k, v)| Val::Tuple(vec![to_dyn(&k.0), to_dyn(v)])),
            ))],
        ),
        // Trace identity participates in digests but decodes as plain data.
        Value::Net(kind, id) => to_dyn(&crate::data(kind.name(), "id", Value::Int(*id as i128))),
        Value::Data { name, fields } => Val::Variant(
            DATA,
            vec![
                Val::Str(name.to_string()),
                Val::List(items(fields.iter().map(|(n, v)| {
                    Val::Tuple(vec![Val::Str(n.to_string()), to_dyn(v)])
                }))),
            ],
        ),
        // The capability's redaction hook replaces the content with its hash before recording.
        Value::Secret(v) => unredacted_secret(to_dyn(v)),
        // A zone is recorded as its ID; `env.local_zone` replay restores it.
        Value::Zone(z) => Val::Variant(STR, vec![Val::Str(z.id().to_owned())]),
        Value::Duration(n) => nanos(*n, DURATION),
        Value::Instant(n) => nanos(*n, INSTANT),
        Value::Mono(n) => nanos(*n, MONO),
        Value::PlainDate(d) => civil("PlainDate", &d.to_string()),
        Value::PlainTime(t) => civil("PlainTime", &t.to_string()),
        Value::PlainDateTime(dt) => civil("PlainDateTime", &dt.to_string()),
        Value::Period(p) => {
            let of = |i: usize| int(p[i].into());
            let fs = vec![
                ("years", of(0)),
                ("months", of(1)),
                ("weeks", of(2)),
                ("days", of(3)),
            ];
            data("Period", fs)
        }
        Value::Cap(_) => opaque("capability"),
        Value::Closure(_) => opaque("closure"),
        Value::Iter(_) => opaque("iterator"),
        _ => opaque("value"),
    }
}

/// The recorded outcome of an operation of `capability`: its value, or the failure it returned.
pub(crate) fn outcome(capability: &str, r: &Result<Value, Value>) -> Vec<u8> {
    match r {
        Ok(v) => yan_rt::tracewire::outcome(capability, true, to_dyn(v)),
        Err(v) => yan_rt::tracewire::outcome(capability, false, to_dyn(v)),
    }
}

/// The operations whose result is a handler: it has no recorded form, only the kind.
pub(crate) fn is_handler_op(id: Id) -> bool {
    matches!(
        id,
        STD_RAND_SPLIT | STD_LOG_SPAN | STD_ENV_ONLY | STD_FS_ONLY | STD_FS_SUB
    )
}

/// The recorded result of a handler operation; replay hands back the replay handler instead.
pub(crate) fn handler_outcome(capability: &str) -> Vec<u8> {
    yan_rt::tracewire::outcome(
        capability,
        true,
        Val::Variant(OPAQUE, vec![Val::Str("handler".into())]),
    )
}

fn str_of(v: &Val) -> Option<&str> {
    match v {
        Val::Str(s) => Some(s),
        _ => None,
    }
}

fn from_dyn(v: Val) -> Option<Value> {
    let Val::Variant(k, mut f) = v else {
        return None;
    };
    let list = |v: Val| match v {
        Val::List(xs) => Some(xs),
        _ => None,
    };
    let one = |f: &mut Vec<Val>| (!f.is_empty()).then(|| f.remove(0));
    Some(match k {
        UNIT => Value::Unit,
        BOOL => match one(&mut f)? {
            Val::Bool(b) => Value::Bool(b),
            _ => return None,
        },
        INT => match one(&mut f)? {
            Val::Int(n) => Value::Int(n.into()),
            _ => return None,
        },
        FLOAT => match one(&mut f)? {
            Val::Float(x) => Value::Float(x),
            _ => return None,
        },
        CHAR => match one(&mut f)? {
            Val::Char(c) => Value::Char(c),
            _ => return None,
        },
        STR => Value::Str(str_of(&one(&mut f)?)?.into()),
        BYTES => match one(&mut f)? {
            Val::Bytes(b) => Value::Bytes(b.into()),
            _ => return None,
        },
        LIST => Value::List(
            list(one(&mut f)?)?
                .into_iter()
                .map(from_dyn)
                .collect::<Option<_>>()?,
        ),
        TUPLE => Value::Tuple(
            list(one(&mut f)?)?
                .into_iter()
                .map(from_dyn)
                .collect::<Option<_>>()?,
        ),
        SET => {
            let mut entries = indexmap::IndexSet::default();
            for value in list(one(&mut f)?)? {
                if !entries.insert(Key(from_dyn(value)?)) {
                    return None;
                }
            }
            Value::Set(entries)
        }
        DICT => {
            let mut entries = indexmap::IndexMap::default();
            for pair in list(one(&mut f)?)? {
                let Val::Tuple(mut pair) = pair else {
                    return None;
                };
                if pair.len() != 2 {
                    return None;
                }
                let value = from_dyn(pair.pop()?)?;
                if entries.insert(Key(from_dyn(pair.pop()?)?), value).is_some() {
                    return None;
                }
            }
            Value::Dict(entries)
        }
        DATA => {
            let name = str_of(&one(&mut f)?)?.to_owned();
            let fields = list(one(&mut f)?)?
                .into_iter()
                .map(|p| match p {
                    Val::Tuple(mut p) if p.len() == 2 => {
                        let v = from_dyn(p.pop()?)?;
                        Some((str_of(&p[0])?.into(), v))
                    }
                    _ => None,
                })
                .collect::<Option<_>>()?;
            Value::Data {
                name: name.as_str().into(),
                fields,
            }
        }
        // The trace holds the hash only: the secret replays as the redacted text, which
        // `expose` refuses.
        SECRET => match one(&mut f)? {
            Val::Bytes(h) => Value::Secret(Rc::new(Value::Str(redacted_text(&h).into()))),
            _ => return None,
        },
        WIDE => Value::Int(str_of(&one(&mut f)?)?.parse().ok()?),
        DURATION | INSTANT | MONO => {
            let Val::Int(n) = one(&mut f)? else {
                return None;
            };
            match k {
                DURATION => Value::Duration(n.into()),
                INSTANT => Value::Instant(n.into()),
                _ => Value::Mono(n.into()),
            }
        }
        _ => return None,
    })
}

/// What a recorded result decodes to; `Err` names a result that cannot be fed back.
pub(crate) fn from_outcome(bytes: &[u8]) -> Result<Result<Value, Value>, String> {
    let (ok, v) = yan_rt::tracewire::from_outcome(bytes)
        .ok_or_else(|| "a result that is not canonical Wire bytes".to_owned())?;
    let v = from_dyn(v).ok_or("a result with no recorded form (an opaque value)".to_owned())?;
    Ok(if ok { Ok(v) } else { Err(v) })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn data(name: &str, fields: Vec<(&str, Value)>) -> Value {
        Value::Data {
            name: name.into(),
            fields: fields.into_iter().map(|(n, v)| (n.into(), v)).collect(),
        }
    }

    #[test]
    fn an_outcome_decodes_to_the_value_it_encoded() {
        let ok = Ok(Value::Tuple(vec![
            Value::Int(-3),
            Value::Int(i128::MAX),
            Value::Str("a".into()),
            Value::List(vec![Value::Bool(true), Value::Unit]),
            data("Some", vec![("value", Value::Float(1.5))]),
            Value::Duration(7),
        ]));
        assert_eq!(from_outcome(&outcome("io", &ok)), Ok(ok));
        let fail = Err(data("Closed", vec![]));
        assert_eq!(from_outcome(&outcome("io", &fail)), Ok(fail));
    }

    #[test]
    fn equal_results_give_equal_bytes() {
        let r = Ok(data("P", vec![("x", Value::Float(f64::NAN))]));
        assert_eq!(outcome("io", &r), outcome("io", &r.clone()));
    }

    #[test]
    fn a_secret_is_recorded_as_its_hash_and_replays_redacted() {
        let r = Ok(Value::Secret(Rc::new(Value::Str("hunter2".into()))));
        let bytes = outcome("env", &r);
        assert!(!bytes.windows(7).any(|w| w == b"hunter2"));
        let Ok(Ok(Value::Secret(back))) = from_outcome(&bytes) else {
            panic!("a secret")
        };
        assert!(matches!(&*back, Value::Str(s) if yan_rt::tracewire::is_redacted(s)));
    }

    #[test]
    fn a_value_with_no_recorded_form_cannot_be_fed_back() {
        let r = Ok(Value::Cap("fs".into()));
        assert!(from_outcome(&outcome("fs", &r)).is_err());
    }
}
