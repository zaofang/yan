//! The canonical `Wire` bytes of a trace (7.6, R305): a capability result as an `Outcome`, and a
//! whole trace file. Both use fixed schemas, so a result decodes without knowing its type.

use std::rc::Rc;

use yan_rt::wire::{Def, Limits, Schema, Schemas, Val, decode, encode};

use super::{Key, Value};

fn dyn_() -> Schema {
    Schema::Named("Dyn".into())
}

fn list_of_dyn() -> Schema {
    Schema::List(Box::new(dyn_()))
}

/// Variant indices of `Dyn`, in declaration order.
const UNIT: usize = 0;
const BOOL: usize = 1;
const INT: usize = 2;
const FLOAT: usize = 3;
const CHAR: usize = 4;
const STR: usize = 5;
const BYTES: usize = 6;
const LIST: usize = 7;
const TUPLE: usize = 8;
const SET: usize = 9;
const DICT: usize = 10;
const DATA: usize = 11;
const SECRET: usize = 12;
const WIDE: usize = 13;
const DURATION: usize = 14;
const INSTANT: usize = 15;
const MONO: usize = 16;
const OPAQUE: usize = 17;

fn field(n: &str, t: Schema) -> (String, Schema) {
    (n.into(), t)
}

fn schemas(root: &str) -> Schemas {
    let v = |n: &str, f: Vec<(String, Schema)>| (n.to_owned(), f);
    let dyn_def = Def::Sum(vec![
        v("Unit", vec![]),
        v("Bool", vec![field("value", Schema::Bool)]),
        v("Int", vec![field("value", Schema::Int)]),
        v("Float", vec![field("value", Schema::Float)]),
        v("Char", vec![field("value", Schema::Char)]),
        v("Str", vec![field("value", Schema::Str)]),
        v("Bytes", vec![field("value", Schema::Bytes)]),
        v("List", vec![field("items", list_of_dyn())]),
        v("Tuple", vec![field("items", list_of_dyn())]),
        v("Set", vec![field("items", list_of_dyn())]),
        v(
            "Dict",
            vec![field(
                "items",
                Schema::List(Box::new(Schema::Tuple(vec![dyn_(), dyn_()]))),
            )],
        ),
        v(
            "Data",
            vec![
                field("name", Schema::Str),
                field(
                    "fields",
                    Schema::List(Box::new(Schema::Tuple(vec![Schema::Str, dyn_()]))),
                ),
            ],
        ),
        // A `Secret[T]` is recorded without its content (the redaction hook).
        v("Secret", vec![]),
        // An integer beyond 64 bits, in decimal.
        v("Wide", vec![field("value", Schema::Str)]),
        v("Duration", vec![field("nanos", Schema::Int)]),
        v("Instant", vec![field("nanos", Schema::Int)]),
        v("Mono", vec![field("nanos", Schema::Int)]),
        // A value with no recorded form; replay of it is refused.
        v("Opaque", vec![field("kind", Schema::Str)]),
    ]);
    let outcome = Def::Sum(vec![
        v("Ok", vec![field("value", dyn_())]),
        v("Fail", vec![field("value", dyn_())]),
    ]);
    let entry = Def::Record(vec![
        field("task", Schema::Str),
        field("index", Schema::Int),
        field("capability", Schema::Str),
        field("op", Schema::Str),
        field("args", Schema::Int),
        field("result", Schema::Bytes),
    ]);
    let file = Def::Record(vec![
        field("toolchain", Schema::Str),
        field("bindings", Schema::List(Box::new(Schema::Str))),
        field("seeds", Schema::List(Box::new(Schema::Int))),
        field(
            "entries",
            Schema::List(Box::new(Schema::Named("Entry".into()))),
        ),
    ]);
    Schemas {
        root: root.into(),
        defs: [
            ("Dyn".to_owned(), dyn_def),
            ("Outcome".to_owned(), outcome),
            ("Entry".to_owned(), entry),
            ("File".to_owned(), file),
        ]
        .into(),
    }
}

fn items(xs: impl Iterator<Item = Val>) -> Vec<Val> {
    xs.collect()
}

fn nanos(n: i128, kind: usize) -> Val {
    match i64::try_from(n) {
        Ok(n) => Val::Variant(kind, vec![Val::Int(n)]),
        Err(_) => Val::Variant(OPAQUE, vec![Val::Str("time beyond 64 bits".into())]),
    }
}

fn to_dyn(v: &Value) -> Val {
    let opaque = |k: &str| Val::Variant(OPAQUE, vec![Val::Str(k.into())]);
    match v {
        Value::Unit => Val::Variant(UNIT, vec![]),
        Value::Bool(b) => Val::Variant(BOOL, vec![Val::Bool(*b)]),
        Value::Int(i) => match i64::try_from(*i) {
            Ok(n) => Val::Variant(INT, vec![Val::Int(n)]),
            Err(_) => Val::Variant(WIDE, vec![Val::Str(i.to_string())]),
        },
        Value::Float(f) => Val::Variant(FLOAT, vec![Val::Float(*f)]),
        Value::Char(c) => Val::Variant(CHAR, vec![Val::Char(*c)]),
        Value::Str(s) => Val::Variant(STR, vec![Val::Str(s.to_string())]),
        Value::Bytes(b) => Val::Variant(BYTES, vec![Val::Bytes(b.to_vec())]),
        Value::List(xs) => Val::Variant(LIST, vec![Val::List(items(xs.iter().map(to_dyn)))]),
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
        Value::Data { name, fields } => Val::Variant(
            DATA,
            vec![
                Val::Str(name.to_string()),
                Val::List(items(fields.iter().map(|(n, v)| {
                    Val::Tuple(vec![Val::Str(n.to_string()), to_dyn(v)])
                }))),
            ],
        ),
        Value::Secret(_) => Val::Variant(SECRET, vec![]),
        Value::Duration(n) => nanos(*n, DURATION),
        Value::Instant(n) => nanos(*n, INSTANT),
        Value::Mono(n) => nanos(*n, MONO),
        Value::Cap(_) => opaque("capability"),
        Value::Closure(_) => opaque("closure"),
        Value::Iter(_) => opaque("iterator"),
        _ => opaque("value"),
    }
}

/// The recorded outcome of an operation: its value, or the failure it returned.
pub(crate) fn outcome(r: &Result<Value, Value>) -> Vec<u8> {
    let (k, v) = match r {
        Ok(v) => (0, v),
        Err(v) => (1, v),
    };
    encode(&schemas("Outcome"), &Val::Variant(k, vec![to_dyn(v)]))
        .expect("a value of the fixed schema")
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
        SET => Value::Set(
            list(one(&mut f)?)?
                .into_iter()
                .map(|x| from_dyn(x).map(Key))
                .collect::<Option<_>>()?,
        ),
        DICT => Value::Dict(
            list(one(&mut f)?)?
                .into_iter()
                .map(|p| match p {
                    Val::Tuple(mut p) if p.len() == 2 => {
                        let v = from_dyn(p.pop()?)?;
                        Some((Key(from_dyn(p.pop()?)?), v))
                    }
                    _ => None,
                })
                .collect::<Option<_>>()?,
        ),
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
        SECRET => Value::Secret(Rc::new(Value::Unit)),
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
    let bad = || "a result that is not canonical Wire bytes".to_owned();
    let Val::Variant(k, mut f) =
        decode(&schemas("Outcome"), bytes, Limits::default()).map_err(|_| bad())?
    else {
        return Err(bad());
    };
    let v = from_dyn(f.pop().ok_or_else(bad)?)
        .ok_or("a result with no recorded form (an opaque value)".to_owned())?;
    Ok(if k == 0 { Ok(v) } else { Err(v) })
}

/// A trace file: the header and each entry, as `Wire` bytes.
pub(crate) struct File<'a> {
    pub toolchain: &'a str,
    pub bindings: &'a [String],
    pub seeds: &'a [i64],
    /// Each entry's task path, index, capability, operation, argument digest and result.
    pub entries: Vec<(String, i128, String, String, i128, Vec<u8>)>,
}

pub(crate) fn file(f: &File) -> Vec<u8> {
    let entries = f
        .entries
        .iter()
        .map(|(task, index, capability, op, args, result)| {
            Val::Record(vec![
                Val::Str(task.clone()),
                Val::Int(*index as i64),
                Val::Str(capability.clone()),
                Val::Str(op.clone()),
                Val::Int(*args as i64),
                Val::Bytes(result.clone()),
            ])
        })
        .collect();
    let v = Val::Record(vec![
        Val::Str(f.toolchain.into()),
        Val::List(f.bindings.iter().map(|b| Val::Str(b.clone())).collect()),
        Val::List(f.seeds.iter().map(|s| Val::Int(*s)).collect()),
        Val::List(entries),
    ]);
    encode(&schemas("File"), &v).expect("a value of the fixed schema")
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
        assert_eq!(from_outcome(&outcome(&ok)), Ok(ok));
        let fail = Err(data("Closed", vec![]));
        assert_eq!(from_outcome(&outcome(&fail)), Ok(fail));
    }

    #[test]
    fn equal_results_give_equal_bytes() {
        let r = Ok(data("P", vec![("x", Value::Float(f64::NAN))]));
        assert_eq!(outcome(&r), outcome(&r.clone()));
    }

    #[test]
    fn a_secret_is_recorded_without_its_content() {
        let r = Ok(Value::Secret(Rc::new(Value::Str("hunter2".into()))));
        let bytes = outcome(&r);
        assert!(!bytes.windows(7).any(|w| w == b"hunter2"));
    }

    #[test]
    fn a_value_with_no_recorded_form_cannot_be_fed_back() {
        let r = Ok(Value::Cap("fs".into()));
        assert!(from_outcome(&outcome(&r)).is_err());
    }
}
