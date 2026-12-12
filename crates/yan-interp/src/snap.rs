//! Snapshots (R302): `std.test.snap(v)` takes `v` as its canonical Yan Core literal and
//! `std.test.snap_text(s)` takes raw text, in call order. The interpreter only collects them;
//! `yan test` compares them with the stored files.
//!
//! The literal is a 3.5 `ConstVal`, built by [`literal`], which stage-0 materialization (10.4)
//! uses too: records and variants by reflection as `Name { field: v }`, floats as `str` shows
//! them (shortest round-trip), and the other built-in types as calls of their Yan Core name over
//! their parts, a dict's entries in insertion order.

use std::cell::RefCell;

use yan_core::ast::{AttrArg, ConstVal as C, Literal as L};
use yan_names::{Surface, type_name};
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::{R, Value, panic_with};

/// One snapshot a test took.
#[derive(Clone, Debug, PartialEq)]
pub struct Snap {
    /// The stored text: the literal and a newline, or the raw text.
    pub text: String,
    /// Taken by `snap_text`, stored as is rather than as a literal.
    pub raw: bool,
}

thread_local! {
    /// The snapshots of the running test, in call order; none outside `yan test`.
    static TAKEN: RefCell<Option<Vec<Snap>>> = const { RefCell::new(None) };
}

/// Start collecting the snapshots of a test on this thread.
pub(crate) fn begin() {
    TAKEN.set(Some(Vec::new()));
}

/// The snapshots taken since [`begin`], which ends collecting.
pub(crate) fn take() -> Vec<Snap> {
    TAKEN.take().unwrap_or_default()
}

fn store(id: Id, snap: Snap) -> R<Value> {
    let name = if id == STD_TEST_SNAP {
        "snap"
    } else {
        "snap_text"
    };
    if super::prop::in_case() {
        // Every case draws other inputs, so one stored file cannot hold them all.
        return panic_with(
            "contract",
            format!("`{name}` in a property test: snapshot a fixed input in a plain test (R302)"),
        );
    }
    TAKEN.with_borrow_mut(|t| match t {
        Some(t) => {
            t.push(snap);
            Ok(Value::Unit)
        }
        None => panic_with(
            "contract",
            format!("`{name}` outside a test: snapshots are taken under `yan test` (R302)"),
        ),
    })
}

/// `std.test.snap` and `std.test.snap_text` (R302).
pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_TEST_SNAP,
        Bind::Plain(|a| match a {
            [v] => match literal(v) {
                Ok(c) => store(
                    STD_TEST_SNAP,
                    Snap {
                        text: yan_core::const_text(&c) + "\n",
                        raw: false,
                    },
                ),
                Err(what) => panic_with(
                    "contract",
                    format!("`snap` cannot store {what} as a literal (R302)"),
                ),
            },
            _ => bad_args(STD_TEST_SNAP),
        }),
    ),
    (
        STD_TEST_SNAP_TEXT,
        Bind::Plain(|a| match a {
            [Value::Str(s)] => store(
                STD_TEST_SNAP_TEXT,
                Snap {
                    text: s.to_string(),
                    raw: true,
                },
            ),
            _ => bad_args(STD_TEST_SNAP_TEXT),
        }),
    ),
];

/// The float as a Yan Core literal: the digits `str` shows (shortest round-trip), with an
/// infinity as `1e999`, the literal std.math writes it with, since `inf` is no literal; NaN has
/// none and is `nan`, as `str` shows it.
fn float(f: f64) -> String {
    if f.is_infinite() {
        return if f > 0.0 { "1e999" } else { "-1e999" }.into();
    }
    yan_rt::fmt::float_repr(f)
}

/// An `f32` as a Yan Core literal: its shortest binary32 digits, which read back at `f32` as the
/// same value, as [`float`] writes a `float`.
fn float32(f: f32) -> String {
    if f.is_infinite() {
        return if f > 0.0 { "1e999" } else { "-1e999" }.into();
    }
    yan_rt::fmt::float32_repr(f)
}

/// A call of the Yan Core name of built-in type `yag` (16.3) over `args`.
fn call(yag: &str, args: Vec<C>) -> C {
    let name = type_name(yag, Surface::Yag, Surface::Yir).expect("a built-in type");
    C::Call(
        vec![name.to_owned()],
        args.into_iter()
            .map(|value| AttrArg { name: None, value })
            .collect(),
    )
}

fn int(n: impl ToString) -> C {
    C::Lit(L::Int(n.to_string()))
}

fn text(s: impl ToString) -> C {
    C::Lit(L::Str(s.to_string()))
}

/// `v` as its canonical Yan Core literal, or what kind of value has none: a function, an
/// iterator, a capability, a type, a pointer or an arena.
pub(crate) fn literal(v: &Value) -> Result<C, &'static str> {
    let all = |xs: &mut dyn Iterator<Item = &Value>| xs.map(literal).collect::<Result<Vec<_>, _>>();
    let pairs = |xs: &mut dyn Iterator<Item = (&Value, &Value)>| {
        xs.map(|(k, v)| Ok::<_, &'static str>(C::Tuple(vec![literal(k)?, literal(v)?])))
            .collect::<Result<Vec<_>, _>>()
    };
    Ok(match v {
        Value::Unit => C::Lit(L::Unit),
        Value::Bool(b) => C::Lit(L::Bool(*b)),
        Value::Int(n) => int(n),
        Value::U128(n) => int(n),
        Value::BigInt(n) => int(n),
        Value::Float(f) => C::Lit(L::Float(float(*f))),
        Value::F32(f) => C::Lit(L::Float(float32(*f))),
        Value::Char(c) => C::Lit(L::Char(*c)),
        Value::Str(s) => text(s),
        Value::List(xs) => C::List(all(&mut xs.iter())?),
        // A view's literal is the list of the elements it borrows.
        Value::View(run) => C::List(all(&mut run.elems().iter())?),
        Value::MutView { .. } => return Err("a mutable view"),
        Value::StrView(t) => text(t.as_str()),
        Value::Tuple(xs) => C::Tuple(all(&mut xs.iter())?),
        Value::Data { name, fields } => C::Path {
            path: name.split('.').map(str::to_owned).collect(),
            fields: Some(
                fields
                    .iter()
                    .map(|(n, x)| Ok::<_, &'static str>((n.to_string(), literal(x)?)))
                    .collect::<Result<_, _>>()?,
            ),
        },
        Value::Dict(d) => call("dict", pairs(&mut d.iter().map(|(k, v)| (&k.0, v)))?),
        Value::Set(s) => call("set", all(&mut s.iter().map(|k| &k.0))?),
        Value::Deque(d, max) => {
            let C::Call(path, mut args) = call("deque", all(&mut d.iter())?) else {
                unreachable!("a call")
            };
            if let Some(m) = max {
                args.push(AttrArg {
                    name: Some("maxlen".into()),
                    value: int(m),
                });
            }
            C::Call(path, args)
        }
        // A heap shows its elements in the order `pop` gives them, not its array order.
        Value::Heap(h) => call("heap", all(&mut super::collections::ascending(h).iter())?),
        Value::SortedMap(m) => call("sorted_dict", pairs(&mut m.iter().map(|(k, v)| (k, v)))?),
        Value::SortedSet(s) => call("sorted_set", all(&mut s.iter())?),
        Value::Bytes(b) => call("bytes", b.iter().map(int).collect()),
        Value::ByteArray(b) => call("bytearray", b.iter().map(int).collect()),
        Value::Path(_) => call("Path", vec![text(super::path::text(v))]),
        Value::WindowsPath(_) => call("WindowsPath", vec![text(super::path::text(v))]),
        // A secret never leaves redaction (RFC 0019 D7), so a snapshot holds none of it.
        Value::Secret(_) => call("Secret", Vec::new()),
        Value::Duration(n) => call("Duration", vec![int(n)]),
        Value::Instant(n) => call("Instant", vec![int(n)]),
        Value::Mono(n) => call("MonoInstant", vec![int(n)]),
        Value::PlainDate(d) => call("PlainDate", vec![text(d)]),
        Value::PlainTime(t) => call("PlainTime", vec![text(t)]),
        Value::PlainDateTime(dt) => call("PlainDateTime", vec![text(dt)]),
        Value::Period(p) => call("Period", p.iter().map(int).collect()),
        Value::Zone(z) => call("TimeZone", vec![text(z.id())]),
        Value::Dyn(_, x) => literal(x)?,
        Value::Closure(_) => return Err("a function value"),
        Value::Iter(_) => return Err("an iterator"),
        Value::Net(_, _) | Value::Seeded { .. } | Value::Cap(_) => return Err("a capability"),
        Value::Type(_) => return Err("a `Type`"),
        Value::Ptr(_) => return Err("a `Ptr`"),
        Value::Arena(_) => return Err("an `Arena`"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text_of(v: &Value) -> String {
        yan_core::const_text(&literal(v).unwrap())
    }

    #[test]
    fn literals_parse_back_to_themselves() {
        let rec = Value::Data {
            name: "P".into(),
            fields: vec![
                ("x".into(), Value::Float(2f64.powi(-24))),
                ("s".into(), Value::Str("a\n\"".into())),
            ],
        };
        let mut d = indexmap::IndexMap::default();
        d.insert(super::super::Key(Value::Str("b".into())), Value::Int(1));
        d.insert(super::super::Key(Value::Str("a".into())), Value::Int(-2));
        let cases = [
            (rec, "P { x: 5.960464477539063e-08, s: \"a\\n\\\"\" }"),
            (Value::Dict(d), "Map((\"b\", 1), (\"a\", -2))"),
            (
                Value::List(vec![
                    Value::Float(f64::INFINITY),
                    Value::Float(-0.0),
                    Value::Float(1e16),
                ]),
                "[1e999, -0.0, 1e+16]",
            ),
            (
                Value::Deque([Value::Unit].into(), Some(3)),
                "Deque((), maxlen = 3)",
            ),
            (Value::Bytes([97, 0].into()), "Bytes(97, 0)"),
            (
                Value::Data {
                    name: "None".into(),
                    fields: Vec::new(),
                },
                "None {}",
            ),
        ];
        for (v, want) in cases {
            let t = text_of(&v);
            assert_eq!(t, want);
            let back = yan_core::parse_const(&t).unwrap();
            assert_eq!(yan_core::const_text(&back), t);
        }
    }

    #[test]
    fn values_without_a_literal_are_named() {
        assert_eq!(literal(&Value::Cap("io".into())), Err("a capability"));
    }
}
