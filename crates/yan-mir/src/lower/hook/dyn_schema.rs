//! The `Wire` schemas by which a trace records a native value of a given shape (7.6, R305): the
//! runtime reads the value's slots and lays them out again through them (`yan_rt::dynslots`),
//! over the slot walk the `Remote` codec uses (`yan_rt::wireslots`). Only shapes whose slots hold
//! what the interpreter's value holds are described: `()`, `bool`, `int`, `float`, `char`, `str`,
//! lists, dicts, sets and tuples of them, and the records and sums the program or the prelude
//! declares. Any other shape is refused with a phrase naming it, so the operation fails loudly
//! when a recorder or `replay` is on.

use std::collections::BTreeMap;

use yan_rt::wire::{Def, Schema, Schemas};

use super::super::shape::{Shape, Types, prelude_decl};
use super::super::{I64, Ty};

struct Builder<'t, 'm> {
    types: &'t Types<'m>,
    remote: bool,
    defs: BTreeMap<String, Def>,
    /// Canonical keys for the compiled shapes, independent of user-chosen names.
    named: Vec<(Shape, String)>,
    /// How lists hold the elements that are not their images.
    elems: Vec<(Schema, String)>,
}

/// The schemas, as the JSON `yan_rt::wireslots::schemas` reads, of a value of shape `s`; or a
/// phrase naming the part of the shape a trace cannot record natively.
pub(in crate::lower) fn schemas(types: &Types, s: &Shape) -> Result<String, String> {
    build(types, s, false)
}

/// The same layout walk for the Remote wire ABI, including Result and failure unions.
pub(in crate::lower) fn remote(types: &Types, s: &Shape) -> Result<String, String> {
    build(types, s, true)
}

fn build(types: &Types, s: &Shape, remote: bool) -> Result<String, String> {
    let mut b = Builder {
        remote,
        types,
        defs: BTreeMap::new(),
        named: Vec::new(),
        elems: Vec::new(),
    };
    let value = b.schema(s)?;
    let root = yan_rt::dynslots::ROOT.to_owned();
    b.defs
        .insert(root.clone(), Def::Record(vec![("value".into(), value)]));
    Ok(yan_rt::wireslots::schemas_json(&Schemas {
        root,
        defs: b.defs,
        elems: b.elems,
    }))
}

/// The name a type was declared with: a generic instance's, without its arguments.
fn declared(name: &str) -> &str {
    name.split('[').next().unwrap_or(name)
}

impl Builder<'_, '_> {
    fn key(&mut self, s: &Shape, name: &str) -> (String, bool) {
        if let Some((_, key)) = self.named.iter().find(|(t, _)| t == s) {
            return (key.clone(), false);
        }
        let key = yan_rt::dynslots::definition_key(self.named.len(), name);
        self.named.push((s.clone(), key.clone()));
        (key, true)
    }

    fn fields(&mut self, fs: &[(String, Shape)]) -> Result<Vec<(String, Schema)>, String> {
        fs.iter()
            .map(|(n, s)| Ok((n.clone(), self.schema(s)?)))
            .collect()
    }

    fn schema(&mut self, s: &Shape) -> Result<Schema, String> {
        let boxed = |me: &mut Self, s: &Shape| me.schema(s).map(Box::new);
        Ok(match s {
            Shape::Scalar(Ty::Unit) => Schema::Unit,
            Shape::Scalar(Ty::Bool) => Schema::Bool,
            Shape::Scalar(I64) => Schema::Int,
            Shape::Scalar(Ty::F64) => Schema::Float,
            Shape::Char => Schema::Char,
            Shape::Str => Schema::Str,
            Shape::List(e) => {
                let (t, at) = (boxed(self, e)?, self.types.layouts.mem(e).elem);
                if !at.is_image() && !self.elems.iter().any(|(u, _)| *u == *t) {
                    self.elems.push(((*t).clone(), at.to_string()));
                }
                Schema::List(t)
            }
            Shape::Set(k) => Schema::Set(boxed(self, k)?),
            Shape::Map(k, v) => Schema::Dict(boxed(self, k)?, boxed(self, v)?),
            Shape::Tuple(ts) if !ts.is_empty() => Schema::Tuple(
                ts.iter()
                    .map(|t| self.schema(t))
                    .collect::<Result<_, _>>()?,
            ),
            Shape::Rec(name, fs) if self.types.recs.contains_key(declared(name)) => {
                let (key, fresh) = self.key(s, name);
                if fresh {
                    let fs = self.fields(fs)?;
                    self.defs.insert(key.clone(), Def::Record(fs));
                }
                Schema::Named(key)
            }
            Shape::Sum(name, vs) if self.remote && name == "Option" => match vs.as_slice() {
                [(some, fs), (none, empty)]
                    if some == "Some" && none == "None" && fs.len() == 1 && empty.is_empty() =>
                {
                    Schema::Option(boxed(self, &fs[0].1)?)
                }
                _ => return Err(refused(s)),
            },
            Shape::Sum(name, vs)
                if (self.remote && matches!(name.as_str(), "Union" | "Result"))
                    || self.types.sums.contains_key(declared(name))
                    || (name != "Union" && prelude_decl(name).is_some()) =>
            {
                let (key, fresh) = self.key(s, name);
                if !fresh {
                    return Ok(Schema::Named(key));
                }
                let vs = vs
                    .iter()
                    .map(|(v, fs)| Ok((v.clone(), self.fields(fs)?)))
                    .collect::<Result<_, String>>()?;
                self.defs.insert(key.clone(), Def::Sum(vs));
                Schema::Named(key)
            }
            _ => return Err(refused(s)),
        })
    }
}

/// What a trace cannot record natively in a value of shape `s`.
fn refused(s: &Shape) -> String {
    match s {
        Shape::Scalar(Ty::Int(t)) => format!(
            "an `{}{}`",
            if t.signed { 'i' } else { 'u' },
            t.storage_bytes() * 8
        ),
        Shape::Bytes | Shape::ByteArray => "a `bytes` or `bytearray`".into(),
        Shape::BigInt => "a `bigint`".into(),
        Shape::Path | Shape::WinPath => "a path".into(),
        Shape::Heap(_) => "a `heap`".into(),
        Shape::Deque(_) => "a `deque`".into(),
        Shape::Tuple(_) => "an empty tuple".into(),
        Shape::Sum(n, _) if n == "Union" => "a union".into(),
        Shape::Rec(n, _) | Shape::Sum(n, _) => format!("a `{}`", declared(n)),
        Shape::Named(k) | Shape::Boxed(k) => format!("the recursive type `{}`", declared(&k.0)),
        Shape::Fn(..) => "a function".into(),
        _ => "a value of this type".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    fn types() -> Types<'static> {
        Types {
            recs: HashMap::new(),
            sums: HashMap::new(),
            externs: HashMap::new(),
            ctors: Default::default(),
            captures: HashMap::new(),
            known: HashMap::new(),
            layouts: Default::default(),
            traits: Default::default(),
        }
    }

    fn option(t: Shape) -> Shape {
        Shape::Sum(
            "Option".into(),
            vec![
                ("Some".into(), vec![("value".into(), t)]),
                ("None".into(), vec![]),
            ],
        )
    }

    #[test]
    fn a_tuple_of_prelude_options_names_one_sum_per_instance() {
        let s = Shape::Tuple(vec![
            option(Shape::Scalar(I64)),
            option(Shape::Str),
            option(Shape::Scalar(I64)),
            Shape::Char,
        ]);
        let sc = yan_rt::wireslots::schemas(&schemas(&types(), &s).unwrap());
        assert_eq!(sc.root, yan_rt::dynslots::ROOT);
        let Def::Record(fs) = &sc.defs[&sc.root] else {
            panic!("the root is a record")
        };
        let named = |n: &str| Schema::Named(n.into());
        assert_eq!(
            fs[..],
            [(
                "value".into(),
                Schema::Tuple(vec![
                    named("$0:Option"),
                    named("$1:Option"),
                    named("$0:Option"),
                    Schema::Char
                ])
            )]
        );
        assert_eq!(sc.defs.len(), 3);
        assert_eq!(yan_rt::dynslots::width(&sc), 2 + 2 + 2 + 1);
    }

    #[test]
    fn the_layouts_of_list_elements_that_are_not_images_are_listed_once() {
        let list = |s: Shape| Shape::List(Box::new(s));
        let b = Shape::Scalar(Ty::Bool);
        let s = Shape::Tuple(vec![list(b.clone()), list(list(b)), list(Shape::Str)]);
        let sc = yan_rt::wireslots::schemas(&schemas(&types(), &s).unwrap());
        assert_eq!(sc.elems, [(Schema::Bool, "1 0u1".into())]);
    }

    #[test]
    fn different_layouts_with_one_record_name_have_distinct_keys() {
        let types = types();
        let mut builder = Builder {
            types: &types,
            remote: false,
            defs: BTreeMap::new(),
            named: Vec::new(),
            elems: Vec::new(),
        };
        let k = |b: &mut Builder, fields| b.key(&Shape::Rec("R".into(), fields), "R").0;
        assert_ne!(
            k(&mut builder, vec![]),
            k(&mut builder, vec![("s".into(), Shape::Str)])
        );
    }

    #[test]
    fn the_schemas_are_the_same_text_each_time() {
        let s = Shape::Tuple(vec![option(Shape::Scalar(I64)), option(Shape::Str)]);
        assert_eq!(schemas(&types(), &s), schemas(&types(), &s));
    }

    #[test]
    fn a_shape_native_code_does_not_record_is_refused_by_name() {
        let refused = |s: Shape| schemas(&types(), &Shape::List(Box::new(s))).unwrap_err();
        assert_eq!(refused(Shape::Bytes), "a `bytes` or `bytearray`");
        assert_eq!(refused(Shape::BigInt), "a `bigint`");
        assert_eq!(refused(Shape::Tuple(vec![])), "an empty tuple");
        assert_eq!(
            refused(Shape::Rec("Duration".into(), vec![])),
            "a `Duration`"
        );
        assert_eq!(
            refused(Shape::Tuple(vec![
                Shape::Str,
                Shape::Heap(Box::new(Shape::Str))
            ])),
            "a `heap`"
        );
    }
}
