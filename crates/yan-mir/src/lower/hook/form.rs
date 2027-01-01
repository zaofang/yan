//! The `Form` by which a trace records a native value of a given shape (7.6, R305): what its
//! slots hold, so that the runtime gives the `Dyn` that the interpreter records for the same value
//! (`yan_rt::dynslots`). A shape with no recorded form (a function, a capability, a pointer) is
//! refused with a phrase naming it, so the operation fails loudly when a recorder or `replay` is on.

use std::collections::BTreeMap;

use yan_rt::dynslots::{Def, Form, Forms};
use yan_rt::tracewire::{DURATION, INSTANT, MONO};

use super::super::Ty;
use super::super::shape::{Shape, Types};

struct Builder<'t, 'm> {
    types: &'t Types<'m>,
    defs: BTreeMap<String, Def>,
    /// The key of each record and sum met so far, by its shape: two types may share a name.
    named: Vec<(Shape, String)>,
}

/// The form, as the JSON the runtime reads, of a value of shape `s`; or a phrase naming the part
/// of the shape a trace cannot record.
pub(in crate::lower) fn form(types: &Types, s: &Shape) -> Result<String, String> {
    let mut b = Builder {
        types,
        defs: BTreeMap::new(),
        named: Vec::new(),
    };
    let root = b.form(s)?;
    let defs = b.defs;
    Ok(Forms { root, defs }.json())
}

/// The name a type was declared with: a generic instance's, without its arguments.
fn declared(name: &str) -> &str {
    name.split('[').next().unwrap_or(name)
}

impl Builder<'_, '_> {
    fn fields(&mut self, fs: &[(String, Shape)]) -> Result<Vec<(String, Form)>, String> {
        fs.iter()
            .map(|(n, s)| Ok((n.clone(), self.form(s)?)))
            .collect()
    }

    /// The definition of `s`, which `def` makes where it is the first of its shape.
    fn define(
        &mut self,
        s: &Shape,
        name: &str,
        def: impl FnOnce(&mut Self) -> Result<Def, String>,
    ) -> Result<Form, String> {
        if let Some((_, key)) = self.named.iter().find(|(t, _)| t == s) {
            return Ok(Form::Named(key.clone()));
        }
        let key = format!("{}:{name}", self.named.len());
        self.named.push((s.clone(), key.clone()));
        let def = def(self)?;
        self.defs.insert(key.clone(), def);
        Ok(Form::Named(key))
    }

    /// What the `Dyn` of a value of `f` may begin with. A member of a union is recorded as
    /// itself, so two members that share one would be one.
    fn heads(&self, f: &Form) -> Vec<String> {
        let word = |w: &str| vec![w.to_owned()];
        match f {
            Form::Int(_) | Form::Wide(_) | Form::BigInt => word("int"),
            Form::Str | Form::Zone => word("str"),
            Form::List(_) => word("list"),
            Form::Set(_) => word("set"),
            Form::Dict(..) => word("dict"),
            Form::Tuple(_) => word("tuple"),
            Form::Named(k) => match self.defs.get(k) {
                Some(Def::Record(n, _)) => vec![format!("data {n}")],
                Some(Def::Sum(vs)) => vs.iter().map(|(v, _)| format!("data {v}")).collect(),
                // Of a definition still being built: as if it were any of them.
                None => word("data"),
            },
            Form::Boxed(f) => self.heads(f),
            Form::Union(fs) => fs.iter().flat_map(|f| self.heads(f)).collect(),
            Form::Secret(_) => word("secret"),
            f => vec![format!("{f:?}")],
        }
    }

    fn form(&mut self, s: &Shape) -> Result<Form, String> {
        if let Some(name) = self.types.built_in(s)
            && let Some(f) = self.built_in(name, s)
        {
            return f;
        }
        let boxed = |me: &mut Self, s: &Shape| me.form(s).map(Box::new);
        Ok(match s {
            Shape::Scalar(Ty::Unit) => Form::Unit,
            Shape::Scalar(Ty::Bool) => Form::Bool,
            Shape::Scalar(Ty::Int(t)) => Form::Int(t.signed),
            Shape::Scalar(Ty::F64) => Form::Float,
            Shape::Char => Form::Char,
            Shape::Str | Shape::Path | Shape::WinPath => Form::Str,
            Shape::Bytes | Shape::ByteArray => Form::Bytes,
            Shape::BigInt => Form::BigInt,
            Shape::List(e) | Shape::Heap(e) => Form::List(boxed(self, e)?),
            Shape::Deque(e) => Form::Deque(boxed(self, e)?),
            Shape::Set(k) => Form::Set(boxed(self, k)?),
            Shape::Map(k, v) => Form::Dict(boxed(self, k)?, boxed(self, v)?),
            Shape::Tuple(ts) => {
                Form::Tuple(ts.iter().map(|t| self.form(t)).collect::<Result<_, _>>()?)
            }
            Shape::Rec(name, fs) => self.define(s, name, |me| {
                Ok(Def::Record(declared(name).into(), me.fields(fs)?))
            })?,
            Shape::Sum(name, vs) if name == "Union" => {
                let mut members = Vec::new();
                for (_, fs) in vs {
                    let [(_, t)] = fs.as_slice() else {
                        return Err("a union".into());
                    };
                    let f = self.form(t)?;
                    let heads = self.heads(&f);
                    if members.iter().any(|m| {
                        let of = self.heads(m);
                        of.iter().any(|h| heads.contains(h))
                    }) {
                        return Err("a union of two types that a trace does not tell apart".into());
                    }
                    members.push(f);
                }
                Form::Union(members)
            }
            Shape::Sum(name, vs) => self.define(s, name, |me| {
                let vs = (vs.iter()).map(|(v, fs)| Ok((v.clone(), me.fields(fs)?)));
                Ok(Def::Sum(vs.collect::<Result<_, String>>()?))
            })?,
            Shape::Named(k) => self.form(k.get())?,
            Shape::Boxed(k) => Form::Boxed(boxed(self, k.get())?),
            Shape::Fn(..) => return Err("a function".into()),
            _ => return Err("a value of this type".into()),
        })
    }

    /// The form of the built-in std type `name` that `s` is, where the interpreter holds it as
    /// one value.
    fn built_in(&mut self, name: &str, s: &Shape) -> Option<Result<Form, String>> {
        Some(Ok(match name {
            "i128" => Form::Wide(true),
            "u128" => Form::Wide(false),
            "Duration" => Form::Nanos(DURATION),
            "Instant" => Form::Nanos(INSTANT),
            "MonoInstant" => Form::Nanos(MONO),
            "PlainDate" => Form::Civil(name.into(), 0, 1),
            "PlainTime" => Form::Civil(name.into(), 1, 1),
            "PlainDateTime" => Form::Civil(name.into(), 2, 2),
            "TimeZone" => Form::Zone,
            "Command" => Form::Command,
            // Named as the interpreter names its own value of them.
            "Period" | "SortedMap" | "SortedSet" => {
                let Shape::Rec(_, fs) = s else { return None };
                return Some(
                    self.define(s, name, |me| Ok(Def::Record(name.into(), me.fields(fs)?))),
                );
            }
            "Secret" => {
                let Shape::Rec(_, fs) = s else { return None };
                match self.form(&fs[0].1) {
                    Ok(f) => Form::Secret(Box::new(f)),
                    Err(e) => return Some(Err(e)),
                }
            }
            _ => return None,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::I64;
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
        let some = ("Some".into(), vec![("value".into(), t)]);
        Shape::Sum("Option".into(), vec![some, ("None".into(), vec![])])
    }

    fn of(s: &Shape) -> Result<Forms, String> {
        form(&types(), s).map(|f| Forms::parse(&f))
    }

    #[test]
    fn a_tuple_of_options_names_one_sum_per_instance() {
        let (a, b) = (option(Shape::Scalar(I64)), option(Shape::Str));
        let f = of(&Shape::Tuple(vec![a.clone(), b, a, Shape::Char])).unwrap();
        let named = |n: &str| Form::Named(n.into());
        let want = vec![
            named("0:Option"),
            named("1:Option"),
            named("0:Option"),
            Form::Char,
        ];
        assert_eq!(f.root, Form::Tuple(want));
        assert_eq!(f.defs.len(), 2);
    }

    #[test]
    fn two_layouts_of_one_name_are_two_definitions() {
        let rec = |fs| Shape::Rec("R".into(), fs);
        let two = Shape::Tuple(vec![rec(vec![]), rec(vec![("s".into(), Shape::Str)])]);
        assert_eq!(of(&two).unwrap().defs.len(), 2);
    }

    #[test]
    fn a_shape_with_no_recorded_form_is_refused_by_name() {
        let f = Shape::Fn(vec![], Box::new(Shape::Str));
        let list = |s: Shape| Shape::List(Box::new(s));
        assert_eq!(of(&list(f)), Err("a function".into()));
        assert_eq!(of(&Shape::Ptr), Err("a value of this type".into()));
        let member = |n: &str, t: Shape| (n.to_owned(), vec![("value".to_owned(), t)]);
        let union = |a, b| Shape::Sum("Union".into(), vec![member("a", a), member("b", b)]);
        assert!(of(&union(Shape::Str, Shape::Bytes)).is_ok());
        assert_eq!(
            of(&union(Shape::Str, Shape::Path)),
            Err("a union of two types that a trace does not tell apart".into())
        );
    }
}
