//! The canonical `Wire` bytes of a trace (7.6, R305), shared by both backends: a capability
//! result as an `Outcome`, an argument digest, and a whole trace file. All use fixed schemas, so
//! a result decodes without knowing its type.

use crate::wire::{Def, Limits, Schema, Schemas, Val, decode, encode};

fn dyn_() -> Schema {
    Schema::Named("Dyn".into())
}

fn list_of_dyn() -> Schema {
    Schema::List(Box::new(dyn_()))
}

/// Variant indices of `Dyn`, in declaration order.
pub const UNIT: usize = 0;
pub const BOOL: usize = 1;
pub const INT: usize = 2;
pub const FLOAT: usize = 3;
pub const CHAR: usize = 4;
pub const STR: usize = 5;
pub const BYTES: usize = 6;
pub const LIST: usize = 7;
pub const TUPLE: usize = 8;
pub const SET: usize = 9;
pub const DICT: usize = 10;
pub const DATA: usize = 11;
pub const SECRET: usize = 12;
pub const WIDE: usize = 13;
pub const DURATION: usize = 14;
pub const INSTANT: usize = 15;
pub const MONO: usize = 16;
pub const OPAQUE: usize = 17;

fn field(n: &str, t: Schema) -> (String, Schema) {
    (n.into(), t)
}

pub fn schemas(root: &str) -> Schemas {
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

/// The canonical bytes of an outcome whose value is the `Dyn` `v`.
pub fn outcome(ok: bool, v: Val) -> Vec<u8> {
    let k = usize::from(!ok);
    encode(&schemas("Outcome"), &Val::Variant(k, vec![v])).expect("a value of the fixed schema")
}

/// The outcome in `bytes`: whether it succeeded, and its `Dyn` value.
pub fn from_outcome(bytes: &[u8]) -> Option<(bool, Val)> {
    let Val::Variant(k, mut f) = decode(&schemas("Outcome"), bytes, Limits::default()).ok()? else {
        return None;
    };
    Some((k == 0, f.pop()?))
}

/// The digest of an operation's arguments (its handler excluded): FNV-1a of the canonical bytes of
/// the `Dyn` list of the arguments, so both backends agree on it.
pub fn digest(args: Vec<Val>) -> i128 {
    let bytes = encode(&schemas("Dyn"), &Val::Variant(LIST, vec![Val::List(args)]))
        .expect("a value of the fixed schema");
    let mut h = 0xcbf2_9ce4_8422_2325_u64;
    for b in bytes {
        h = (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
    }
    i128::from(h >> 1)
}

/// A trace file: the header and each entry, as `Wire` bytes.
pub struct File<'a> {
    pub toolchain: &'a str,
    pub bindings: &'a [String],
    pub seeds: &'a [i64],
    /// Each entry's task path, index, capability, operation, argument digest and result.
    pub entries: Vec<(String, i128, String, String, i128, Vec<u8>)>,
}

pub fn file(f: &File) -> Vec<u8> {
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
