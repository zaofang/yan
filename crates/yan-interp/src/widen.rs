//! `widen` (R1266, RFC 0134 D3). A newtype is a one-field record here, so the interpreter takes
//! each newtype at a position where the target has its base type out of its record.

use std::collections::{HashMap, HashSet};

use yan_core::ast::{Item, ItemKind, Name, TArg, Type};
use yan_core::facts::{Body, Decl};

use crate::{Key, Value};

/// The std collections whose elements `widen` reaches, by their Yan Core names.
/// A record's or variant's fields, by name.
type Fields = Vec<(Name, Type)>;

const COLLECTIONS: [&str; 7] = [
    "List",
    "Set",
    "Map",
    "Deque",
    "Heap",
    "SortedMap",
    "SortedSet",
];

/// What `widen` does at one position of a value.
#[derive(Clone, Debug)]
pub(crate) enum Widen {
    Keep,
    /// A newtype record: its `value`, widened.
    Unwrap(Box<Widen>),
    /// A tuple's elements.
    Tuple(Vec<Widen>),
    /// A record's or sum variant's fields, by record or variant name.
    Fields(HashMap<Name, Vec<Widen>>),
    /// A std collection's elements by its type arguments: a list, set, deque, heap or sorted set
    /// by the first, a dict's or sorted map's keys and values by the first two.
    Args(Vec<Widen>),
}

pub(crate) struct Decls {
    decls: HashMap<String, Decl>,
    newtypes: HashSet<String>,
}

impl Decls {
    pub(crate) fn of(items: &[Item]) -> Self {
        let all = || yan_core::prelude::items().iter().chain(items);
        Decls {
            decls: all()
                .filter_map(|it| yan_core::facts::decl(&it.attrs, &it.kind))
                .collect(),
            newtypes: all()
                .filter(|it| it.attrs.iter().any(|a| a.name == "newtype"))
                .filter_map(|it| match &it.kind {
                    ItemKind::Record(r) => Some(r.path.join(".")),
                    _ => None,
                })
                .collect(),
        }
    }

    /// How a value of `src` becomes one of `dst`; an error names what the interpreter cannot widen.
    pub(crate) fn plan(&self, src: &Type, dst: &Type) -> Result<Widen, String> {
        if src == dst {
            return Ok(Widen::Keep);
        }
        let fail = || {
            Err(format!(
                "`widen` from `{}` to `{}`",
                yan_core::type_text(src),
                yan_core::type_text(dst)
            ))
        };
        // A literal-sized `Array` widens as the list it is stored as, at the same sizes
        // (RFC 0206 D2).
        if let (Some((a, _)), Some((b, _))) = (
            yan_core::array::literal_ty(src),
            yan_core::array::literal_ty(dst),
        ) && a == b
            && let (Some(s), Some(d)) =
                (yan_core::array::storage(src), yan_core::array::storage(dst))
        {
            return self.plan(&s, &d);
        }
        match (src, dst) {
            (Type::Refined { ty, .. }, _) => self.plan(ty, dst),
            (Type::Tuple(s), Type::Tuple(d)) if s.len() == d.len() => {
                let ps = s
                    .iter()
                    .zip(d)
                    .map(|(a, b)| self.plan(a, b))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(keep_or(ps, Widen::Tuple))
            }
            (Type::Named(s), Type::Named(d))
                if s.path == d.path && s.args.len() == d.args.len() =>
            {
                let mut ps = Vec::new();
                for (a, b) in s.args.iter().zip(&d.args) {
                    match (a, b) {
                        (TArg::Type(a), TArg::Type(b)) => ps.push(self.plan(a, b)?),
                        (a, b) if a == b => ps.push(Widen::Keep),
                        _ => return fail(),
                    }
                }
                if ps.iter().all(|p| matches!(p, Widen::Keep)) {
                    return Ok(Widen::Keep);
                }
                let name = s.path.join(".");
                let Some(decl) = self.decls.get(&name) else {
                    return if COLLECTIONS.contains(&name.as_str()) {
                        Ok(Widen::Args(ps))
                    } else {
                        fail()
                    };
                };
                let (from, to) = (decl.at(&s.args), decl.at(&d.args));
                // The name its values carry: a std copy's full path (#4188).
                let short = yan_core::std_origin::value_name(&s.path);
                let shapes: Vec<(Name, Fields, Fields)> = match (from, to) {
                    (Body::Record(a), Body::Record(b)) => vec![(short, a, b)],
                    (Body::Sum(a), Body::Sum(b)) => a
                        .into_iter()
                        .zip(b)
                        .map(|((v, a), (_, b))| (v, a, b))
                        .collect(),
                    _ => return fail(),
                };
                let mut fields = HashMap::new();
                for (v, a, b) in shapes {
                    let ps = a
                        .iter()
                        .zip(&b)
                        .map(|((_, a), (_, b))| self.plan(a, b))
                        .collect::<Result<Vec<_>, _>>()?;
                    fields.insert(v, ps);
                }
                Ok(Widen::Fields(fields))
            }
            (Type::Named(s), _) => {
                let name = s.path.join(".");
                match self.decls.get(&name).map(|d| d.at(&s.args)) {
                    Some(Body::Newtype(t)) => self.plan(&t, dst),
                    Some(Body::Record(fs)) if fs.len() == 1 && self.newtypes.contains(&name) => {
                        Ok(Widen::Unwrap(Box::new(self.plan(&fs[0].1, dst)?)))
                    }
                    _ => fail(),
                }
            }
            _ => fail(),
        }
    }
}

fn keep_or(ps: Vec<Widen>, f: fn(Vec<Widen>) -> Widen) -> Widen {
    if ps.iter().all(|p| matches!(p, Widen::Keep)) {
        Widen::Keep
    } else {
        f(ps)
    }
}

/// `v` widened by `p`.
pub(crate) fn apply(v: Value, p: &Widen) -> Value {
    let each = |xs: Vec<Value>, p: &Widen| xs.into_iter().map(|x| apply(x, p)).collect();
    match (p, v) {
        (Widen::Keep, v) => v,
        (Widen::Unwrap(p), Value::Data { mut fields, .. }) if fields.len() == 1 => {
            apply(fields.remove(0).1, p)
        }
        (Widen::Tuple(ps), Value::Tuple(xs)) => {
            Value::Tuple(xs.into_iter().zip(ps).map(|(x, p)| apply(x, p)).collect())
        }
        (Widen::Fields(m), Value::Data { name, fields }) => {
            let fields = match m.get(name.as_str()) {
                Some(ps) => fields
                    .into_iter()
                    .zip(ps)
                    .map(|((n, x), p)| (n, apply(x, p)))
                    .collect(),
                None => fields,
            };
            Value::Data { name, fields }
        }
        (Widen::Args(ps), v) => {
            let (a, b) = (&ps[0], ps.get(1).unwrap_or(&Widen::Keep));
            match v {
                Value::List(xs) => Value::List(each(xs, a)),
                Value::Heap(xs) => Value::Heap(each(xs, a)),
                Value::SortedSet(xs) => Value::SortedSet(each(xs, a)),
                Value::Deque(xs, max) => {
                    Value::Deque(xs.into_iter().map(|x| apply(x, a)).collect(), max)
                }
                Value::Set(s) => Value::Set(s.into_iter().map(|k| Key(apply(k.0, a))).collect()),
                Value::Dict(m) => Value::Dict(
                    m.into_iter()
                        .map(|(k, v)| (Key(apply(k.0, a)), apply(v, b)))
                        .collect(),
                ),
                Value::SortedMap(kv) => Value::SortedMap(
                    kv.into_iter()
                        .map(|(k, v)| (apply(k, a), apply(v, b)))
                        .collect(),
                ),
                v => unreachable!("`widen` checked that a {v:?} holds no newtype"),
            }
        }
        (p, v) => unreachable!("`widen` planned {p:?} for {v:?}"),
    }
}
