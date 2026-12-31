//! A native value of any shape a trace records, as its `Dyn` (7.6, R305) and back. The lowering
//! describes the value's shape as `Wire` schemas whose root is the record [`ROOT`] of one field of
//! that shape (`yan-mir`'s `lower/hook/dyn_schema.rs`); the slots are read and laid out again by
//! the walk of [`crate::wireslots`], and the typed value maps to the `Dyn` the interpreter records
//! (`yan-interp/src/tracewire.rs`): a record is `Data` named by its type (an instance by the name
//! it was declared with, as `show` names it), a variant of a sum is `Data` named by the variant,
//! and a tuple, list, dict and set are `Tuple`, `List`, `Dict` and `Set`.

use crate::jsonslots::Slot;
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::tracewire::{BOOL, CHAR, DATA, DICT, FLOAT, INT, LIST, SET, STR, TUPLE, UNIT, data};
use crate::wire::{Def, Schema, Schemas, Val};
use crate::wireslots::{self, Raw};

/// The name of the root record, whose one field has the shape of the recorded value.
pub const ROOT: &str = "$";

/// The tag is unique within the schema; the suffix preserves the source name for Wire and map keys.
pub fn definition_key(id: usize, name: &str) -> String {
    format!("${id}:{name}")
}

pub(crate) fn source_name(key: &str) -> &str {
    key.strip_prefix('$')
        .and_then(|key| key.split_once(':'))
        .map_or(key, |(_, name)| name)
}

/// The shape of the recorded value: the root record's one field.
fn root(sc: &Schemas) -> &Schema {
    match sc.defs.get(&sc.root) {
        Some(Def::Record(fs)) if sc.root == ROOT && fs.len() == 1 => &fs[0].1,
        _ => panic!("a trace schema's root is the record `{ROOT}` of one field"),
    }
}

/// The name a record's `Data` carries: its definition's, without an instance's arguments.
fn record_name(def: &str) -> &str {
    let name = source_name(def);
    name.split('[').next().unwrap_or(name)
}

fn def<'a>(sc: &'a Schemas, n: &str) -> &'a Def {
    sc.defs
        .get(n)
        .unwrap_or_else(|| panic!("a trace schema defines `{n}`"))
}

/// The `Dyn` of `v`, a value of type `t`.
fn to_dyn(sc: &Schemas, t: &Schema, v: Val) -> Val {
    let each =
        |e: &Schema, xs: Vec<Val>| Val::List(xs.into_iter().map(|x| to_dyn(sc, e, x)).collect());
    fn named<'a>(sc: &Schemas, fs: &'a [(String, Schema)], xs: Vec<Val>) -> Vec<(&'a str, Val)> {
        fs.iter()
            .zip(xs)
            .map(|((n, t), x)| (n.as_str(), to_dyn(sc, t, x)))
            .collect()
    }
    match (t, v) {
        (Schema::Unit, _) => Val::Variant(UNIT, vec![]),
        (_, Val::Bool(b)) => Val::Variant(BOOL, vec![Val::Bool(b)]),
        (_, Val::Int(n)) => Val::Variant(INT, vec![Val::Int(n)]),
        (_, Val::Float(x)) => Val::Variant(FLOAT, vec![Val::Float(x)]),
        (_, Val::Char(c)) => Val::Variant(CHAR, vec![Val::Char(c)]),
        (_, Val::Str(s)) => Val::Variant(STR, vec![Val::Str(s)]),
        (Schema::List(e), Val::List(xs)) => Val::Variant(LIST, vec![each(e, xs)]),
        (Schema::Set(e), Val::List(xs)) => Val::Variant(SET, vec![each(e, xs)]),
        (Schema::Tuple(ts), Val::Tuple(xs)) => Val::Variant(
            TUPLE,
            vec![Val::List(
                ts.iter().zip(xs).map(|(t, x)| to_dyn(sc, t, x)).collect(),
            )],
        ),
        (Schema::Dict(k, e), Val::Dict(kv)) => Val::Variant(
            DICT,
            vec![Val::List(
                kv.into_iter()
                    .map(|(a, b)| Val::Tuple(vec![to_dyn(sc, k, a), to_dyn(sc, e, b)]))
                    .collect(),
            )],
        ),
        (Schema::Named(n), Val::Record(xs)) => {
            let Def::Record(fs) = def(sc, n) else {
                unreachable!("a record")
            };
            data(record_name(n), named(sc, fs, xs))
        }
        (Schema::Named(n), Val::Variant(k, xs)) => {
            let Def::Sum(vs) = def(sc, n) else {
                unreachable!("a sum")
            };
            data(&vs[k].0, named(sc, &vs[k].1, xs))
        }
        (t, v) => unreachable!("{v:?} is not a value of {t:?}"),
    }
}

/// The value of type `t` that the `Dyn` `d` records; none when `d` records a value of another type.
fn from_dyn(sc: &Schemas, t: &Schema, d: Val) -> Option<Val> {
    let Val::Variant(k, f) = d else {
        return None;
    };
    let one = || <[Val; 1]>::try_from(f.clone()).ok().map(|[v]| v);
    let items = |v: Option<Val>| match v {
        Some(Val::List(xs)) => Some(xs),
        _ => None,
    };
    let fields = |fs: &[(String, Schema)], xs: Vec<Val>| {
        if fs.len() != xs.len() {
            return None;
        }
        fs.iter()
            .zip(xs)
            .map(|((n, t), x)| match x {
                Val::Tuple(mut p) if p.len() == 2 && p[0] == Val::Str(n.clone()) => {
                    from_dyn(sc, t, p.pop()?)
                }
                _ => None,
            })
            .collect::<Option<Vec<_>>>()
    };
    Some(match (t, k) {
        (Schema::Unit, UNIT) if f.is_empty() => Val::Unit,
        (Schema::Bool, BOOL) => match one()? {
            b @ Val::Bool(_) => b,
            _ => return None,
        },
        (Schema::Int, INT) => match one()? {
            n @ Val::Int(_) => n,
            _ => return None,
        },
        (Schema::Float, FLOAT) => match one()? {
            x @ Val::Float(_) => x,
            _ => return None,
        },
        (Schema::Char, CHAR) => match one()? {
            c @ Val::Char(_) => c,
            _ => return None,
        },
        (Schema::Str, STR) => match one()? {
            s @ Val::Str(_) => s,
            _ => return None,
        },
        (Schema::List(e), LIST) | (Schema::Set(e), SET) => Val::List(
            items(one())?
                .into_iter()
                .map(|x| from_dyn(sc, e, x))
                .collect::<Option<_>>()?,
        ),
        (Schema::Tuple(ts), TUPLE) => {
            let xs = items(one())?;
            if xs.len() != ts.len() {
                return None;
            }
            Val::Tuple(
                ts.iter()
                    .zip(xs)
                    .map(|(t, x)| from_dyn(sc, t, x))
                    .collect::<Option<_>>()?,
            )
        }
        (Schema::Dict(kt, vt), DICT) => Val::Dict(
            items(one())?
                .into_iter()
                .map(|p| match p {
                    Val::Tuple(mut p) if p.len() == 2 => {
                        let v = from_dyn(sc, vt, p.pop()?)?;
                        Some((from_dyn(sc, kt, p.pop()?)?, v))
                    }
                    _ => None,
                })
                .collect::<Option<_>>()?,
        ),
        (Schema::Named(n), DATA) => {
            let [Val::Str(name), Val::List(xs)] = <[Val; 2]>::try_from(f).ok()? else {
                return None;
            };
            match def(sc, n) {
                Def::Record(fs) if name == record_name(n) => Val::Record(fields(fs, xs)?),
                Def::Record(_) => return None,
                Def::Sum(vs) => {
                    let k = vs.iter().position(|(v, _)| *v == name)?;
                    Val::Variant(k, fields(&vs[k].1, xs)?)
                }
            }
        }
        _ => return None,
    })
}

/// The slot count of the recorded value.
pub fn width(sc: &Schemas) -> usize {
    wireslots::width(sc, root(sc))
}

/// The `Dyn` of the value in `w`.
///
/// # Safety
/// `w` holds a value of the schema's root field type, exactly its slots; its `Str`, `List` and
/// `Map` slots point to live blocks.
pub unsafe fn read(sc: &Schemas, w: &[u64]) -> Val {
    let Ok(v) = wireslots::read(&Raw, sc, root(sc), w);
    to_dyn(sc, root(sc), v)
}

/// The slots of the value the `Dyn` `d` records, laid out as the root field type; none when `d`
/// records a value of another type.
pub fn lay_out(sc: &Schemas, d: Val) -> Option<Vec<Slot>> {
    let v = from_dyn(sc, root(sc), d)?;
    let mut out = Vec::new();
    wireslots::write(sc, root(sc), v, &mut out);
    crate::jsonslots::unique_map_keys(&out).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn schemas(json: &str) -> Schemas {
        serde_json::from_str(json).unwrap()
    }

    #[test]
    fn decoded_duplicate_keys_do_not_reach_materialization() {
        let sc =
            schemas(r#"{"root":"$","defs":{"$":{"Record":[["x",{"Dict":["Float","Str"]}]]}}}"#);
        let dict = |pairs| to_dyn(&sc, root(&sc), Val::Dict(pairs));
        let first = (Val::Float(0.0), Val::Str("first".into()));
        let next = (Val::Float(1.0), Val::Str("next".into()));
        assert!(lay_out(&sc, dict(vec![first.clone(), next])).is_some());
        let duplicate = (Val::Float(-0.0), Val::Str("duplicate".into()));
        assert!(lay_out(&sc, dict(vec![first, duplicate])).is_none());

        let mut index = crate::map::KeyIndex::default();
        assert_eq!(index.push(vec![0]), Some(0));
        assert_eq!(index.push(vec![0]), None);
        assert_eq!(index.push(vec![1]), Some(1));
        assert_eq!(index.find(&[0]), Some(0));
    }

    /// A record `P(x: int, s: char)` and `Option[int]` in a tuple, as the lowering describes it.
    const SCHEMAS: &str = r#"{"root":"$","defs":{
        "$":{"Record":[["value",{"Tuple":[{"Named":"geo.P[int]"},{"Named":"Option#0"},"Bool","Float"]}]]},
        "geo.P[int]":{"Record":[["x","Int"],["c","Char"]]},
        "Option#0":{"Sum":[["Some",[["value","Int"]]],["None",[]]]}}}"#;

    #[test]
    fn a_tuple_of_a_record_and_an_option_is_the_interpreters_dyn_and_lays_out_again() {
        let sc = schemas(SCHEMAS);
        let w = [7, u64::from('é'), 1, 0, 1, 2.5f64.to_bits()];
        assert_eq!(width(&sc), w.len());
        // SAFETY: no pointer slots.
        let d = unsafe { read(&sc, &w) };
        let int = |n| Val::Variant(INT, vec![Val::Int(n)]);
        let want = Val::Variant(
            TUPLE,
            vec![Val::List(vec![
                data(
                    "geo.P",
                    vec![
                        ("x", int(7)),
                        ("c", Val::Variant(CHAR, vec![Val::Char('é')])),
                    ],
                ),
                data("None", vec![]),
                Val::Variant(BOOL, vec![Val::Bool(true)]),
                Val::Variant(FLOAT, vec![Val::Float(2.5)]),
            ])],
        );
        assert_eq!(d, want);
        let back: Vec<u64> = lay_out(&sc, d)
            .unwrap()
            .into_iter()
            .map(|s| match s {
                Slot::Word(x) => x,
                s => panic!("{s:?}"),
            })
            .collect();
        assert_eq!(back, w);
    }

    #[test]
    fn a_dyn_of_another_type_does_not_lay_out() {
        let sc = schemas(SCHEMAS);
        let int = Val::Variant(INT, vec![Val::Int(1)]);
        assert_eq!(lay_out(&sc, int), None);
        let wrong = Val::Variant(
            TUPLE,
            vec![Val::List(vec![
                data("geo.Q", vec![]),
                data("None", vec![]),
                Val::Variant(BOOL, vec![Val::Bool(true)]),
                Val::Variant(FLOAT, vec![Val::Float(2.5)]),
            ])],
        );
        assert_eq!(lay_out(&sc, wrong), None);
    }
}
