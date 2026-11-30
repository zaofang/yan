//! `std.meta` (10.4, RFC 0051 D1, D2): `Type` handles and `info`.

use std::collections::HashMap;
use std::rc::Rc;

use yan_core::ast::*;
use yan_std::registry::{
    Id,
    id::{
        STD_META_CONST_ITEM, STD_META_DERIVED_IMPL, STD_META_INFO, STD_META_NEWTYPE,
        STD_META_RECORD_TYPE, STD_META_SUM_TYPE, STD_META_TYPE_ITEM,
    },
};

use crate::bind::Bind;
use crate::{R, Value, panic_with, unsupported};

/// Reflection's question to the elaborator, which owns the visibility predicate (RFC 0103 D2,
/// D3): is a field declared `vis` in `record` visible from the module where `item` is written?
/// `reified_in` is the item whose reifier call declared `record`, for a reified one.
pub type Access<'a> = dyn Fn(&str, &str, Option<&str>, Vis) -> bool + Sync + 'a;

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_META_INFO,
        Bind::Site(|vm, item, a| info(vm.access, item, a)),
    ),
    (
        STD_META_RECORD_TYPE,
        Bind::Site(|_, item, a| reify(item, a, Reifier::Record)),
    ),
    (
        STD_META_SUM_TYPE,
        Bind::Site(|_, item, a| reify(item, a, Reifier::Sum)),
    ),
    (
        STD_META_NEWTYPE,
        Bind::Site(|_, item, a| reify(item, a, Reifier::Newtype)),
    ),
    (
        STD_META_TYPE_ITEM,
        Bind::Plain(|a| decl("type", &["ty"], a)),
    ),
    (
        STD_META_CONST_ITEM,
        Bind::Plain(|a| decl("const", &["name", "value", "ty"], a)),
    ),
    (
        STD_META_DERIVED_IMPL,
        Bind::Plain(|a| decl("impl", &["tr", "ty"], a)),
    ),
];

/// The records, sums, newtypes and traits of a module, by path, with their annotations.
#[derive(Debug, Default)]
pub(crate) struct Types {
    decls: HashMap<Name, (Vec<Attr>, ItemKind)>,
    /// The declarations `record_type`, `sum_type` and `newtype` made, in dependency order, each
    /// with the item its reifier call is written in (RFC 0103 D3.4).
    reified: Vec<(Name, String)>,
}

impl Types {
    fn reified_in(&self, name: &str) -> Option<&str> {
        self.reified
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, item)| item.as_str())
    }
}

impl Types {
    pub(crate) fn of(m: &Module) -> Self {
        let decls = m
            .items
            .iter()
            .filter_map(|it| {
                let path = match &it.kind {
                    ItemKind::Record(r) => &r.path,
                    ItemKind::Sum(s) => &s.path,
                    ItemKind::Newtype(n) => &n.path,
                    ItemKind::Trait(t) => &t.path,
                    _ => return None,
                };
                Some((path.join("."), (it.attrs.clone(), it.kind.clone())))
            })
            .collect();
        Types {
            decls,
            reified: Vec::new(),
        }
    }
}

/// A resolved type and the declarations `info` reads it against.
#[derive(Debug)]
pub(crate) struct Handle {
    pub ty: Type,
    types: Rc<Types>,
}

/// Handles compare by type identity: the resolved type, not the table it came with.
impl PartialEq for Handle {
    fn eq(&self, other: &Self) -> bool {
        self.ty == other.ty
    }
}

pub(crate) fn handle(ty: Type, types: &Rc<Types>) -> Value {
    Value::Type(Rc::new(Handle {
        ty,
        types: types.clone(),
    }))
}

fn data(name: &str, fields: Vec<(&str, Value)>) -> Value {
    Value::Data {
        name: name.into(),
        fields: fields.into_iter().map(|(n, v)| (n.into(), v)).collect(),
    }
}

fn s(x: &str) -> Value {
    Value::Str(x.into())
}

/// `std.meta.info(t)`, written in `item`.
fn info(access: Option<&Access>, item: &str, args: &[Value]) -> R<Value> {
    let [Value::Type(h)] = args else {
        return unsupported("`std.meta.info` without a type");
    };
    let t = |ty: &Type| handle(ty.clone(), &h.types);
    let ts = |tys: &[Type]| Value::List(tys.iter().map(t).collect());
    let one =
        |variant: &str, record: &str, fields| data(variant, vec![("info", data(record, fields))]);
    Ok(match &h.ty {
        Type::Tuple(xs) => data("Tuple", vec![("elems", ts(xs))]),
        Type::Fn(f) => data(
            "Fn",
            vec![(
                "info",
                fn_info(
                    f.params.iter().map(|(_, p)| p),
                    &f.ret,
                    f.fail.as_deref(),
                    match &f.uses {
                        Some(CapSet::Names(ns)) => ns.clone(),
                        _ => Vec::new(),
                    },
                    &h.types,
                ),
            )],
        ),
        Type::Named(n) => {
            let name = n.path.join(".");
            let args: Vec<Type> = n
                .args
                .iter()
                .filter_map(|a| match a {
                    TArg::Type(x) => Some(x.clone()),
                    TArg::Nat(_) => None,
                })
                .collect();
            match h.types.decls.get(&name) {
                Some((_, ItemKind::Trait(tr))) => {
                    let methods = tr
                        .sigs
                        .iter()
                        .map(|f| {
                            data(
                                "MethodInfo",
                                vec![("name", s(&f.path.join("."))), ("sig", sig(f, &h.types))],
                            )
                        })
                        .collect();
                    return Ok(one(
                        "Trait",
                        "TraitInfo",
                        vec![("name", s(&name)), ("methods", Value::List(methods))],
                    ));
                }
                Some((attrs, kind)) => {
                    let visible =
                        |vis| access.is_none_or(|a| a(item, &name, h.types.reified_in(&name), vis));
                    return declared(&name, &args, attrs, kind, &h.types, &visible);
                }
                None => {}
            }
            if let Some((bits, signed, float)) = scalar(&name) {
                return Ok(one(
                    "Scalar",
                    "ScalarInfo",
                    vec![
                        ("name", s(&name)),
                        ("bits", Value::Int(bits)),
                        ("signed", Value::Bool(signed)),
                        ("float", Value::Bool(float)),
                    ],
                ));
            }
            match (name.as_str(), args.as_slice()) {
                ("Option", [x]) => data("Optional", vec![("inner", t(x))]),
                ("View" | "MutView", [x]) => one(
                    "View",
                    "ViewInfo",
                    vec![("elem", t(x)), ("mutable", Value::Bool(name == "MutView"))],
                ),
                ("Array", [.., elem]) => {
                    let axes = n.args[..n.args.len() - 1]
                        .iter()
                        .map(|a| match a {
                            TArg::Nat(k) => match k.parse() {
                                Ok(k) => data("Positional", vec![("size", Value::Int(k))]),
                                Err(_) => data("Variable", vec![("name", s(k))]),
                            },
                            TArg::Type(l) => data("Labelled", vec![("label", t(l))]),
                        })
                        .collect();
                    one(
                        "Array",
                        "ArrayInfo",
                        vec![("elem", t(elem)), ("axes", Value::List(axes))],
                    )
                }
                _ => one(
                    "Builtin",
                    "BuiltinInfo",
                    vec![("name", s(&name)), ("args", ts(&args))],
                ),
            }
        }
        _ => return unsupported("`std.meta.info` of this type"),
    })
}

/// An `FnInfo`: parameter types, return, failures and capabilities.
fn fn_info<'a>(
    params: impl Iterator<Item = &'a Type>,
    ret: &Type,
    fail: Option<&Type>,
    uses: Vec<Name>,
    types: &Rc<Types>,
) -> Value {
    let t = |ty: &Type| handle(ty.clone(), types);
    let fails = match fail {
        None => Vec::new(),
        Some(Type::Union(xs)) => xs.iter().map(t).collect(),
        Some(x) => vec![t(x)],
    };
    data(
        "FnInfo",
        vec![
            ("params", Value::List(params.map(t).collect())),
            ("ret", t(ret)),
            ("fails", Value::List(fails)),
            ("uses", Value::List(uses.iter().map(|n| s(n)).collect())),
        ],
    )
}

/// The `FnInfo` of a trait method's signature; capability parameters are its `uses`.
fn sig(f: &FnDef, types: &Rc<Types>) -> Value {
    let mut uses = Vec::new();
    let mut params = Vec::new();
    for p in &f.params {
        match p {
            Param::Value { ty, .. } => params.push(ty),
            Param::Cap { ty, .. } => uses.push(ty.path.join(".")),
        }
    }
    fn_info(params.into_iter(), &f.ret, f.fail.as_ref(), uses, types)
}

/// Bits, signedness and floatness of a scalar by its Yan Core name.
fn scalar(n: &str) -> Option<(i128, bool, bool)> {
    Some(match n {
        "bool" => (1, false, false),
        "char" => (32, false, false),
        "Addr" => (64, false, false),
        "f32" => (32, true, true),
        "f64" => (64, true, true),
        _ => {
            let (signed, bits) = n.split_at(1);
            let bits: i128 = bits.parse().ok()?;
            match signed {
                "i" => (bits, true, false),
                "u" => (bits, false, false),
                _ => return None,
            }
        }
    })
}

/// `ty` with the type parameters `ps` replaced by `args`.
fn subst(ty: &Type, ps: &[TParam], args: &[Type]) -> Type {
    let args: Vec<TArg> = args.iter().cloned().map(TArg::Type).collect();
    yan_core::subst::apply(ty, ps, &args)
}

fn annotations(attrs: &[Attr]) -> Value {
    Value::List(
        attrs
            .iter()
            .map(|a| data("Annotation", vec![("name", s(&a.name))]))
            .collect(),
    )
}

/// A record, sum or newtype of the module, applied to `args`.
fn declared(
    name: &str,
    args: &[Type],
    attrs: &[Attr],
    kind: &ItemKind,
    types: &Rc<Types>,
    visible: &dyn Fn(Vis) -> bool,
) -> R<Value> {
    let params = || Value::List(args.iter().map(|a| handle(a.clone(), types)).collect());
    let fields = |ps: &[TParam], fs: &[&Field]| {
        Value::List(
            fs.iter()
                .map(|f| {
                    data(
                        "FieldInfo",
                        vec![
                            ("name", s(&f.name)),
                            ("ty", handle(subst(&f.ty, ps, args), types)),
                            ("vis", data(vis_name(f.vis), Vec::new())),
                            ("annotations", annotations(&f.attrs)),
                        ],
                    )
                })
                .collect(),
        )
    };
    let wrap = |variant: &str, record: &str, fs| data(variant, vec![("info", data(record, fs))]);
    let marked = attrs.iter().any(|a| a.name == "newtype");
    let attrs: Vec<Attr> = attrs
        .iter()
        .filter(|a| a.name != "newtype")
        .cloned()
        .collect();
    let attrs = attrs.as_slice();
    Ok(match kind {
        ItemKind::Record(r)
            if marked && matches!(r.fields.as_slice(), [f] if f.name == "value") =>
        {
            wrap(
                "Newtype",
                "NewtypeInfo",
                vec![
                    ("name", s(name)),
                    (
                        "inner",
                        handle(subst(&r.fields[0].ty, &r.tparams, args), types),
                    ),
                    ("annotations", annotations(attrs)),
                ],
            )
        }
        ItemKind::Record(r) => {
            let seen: Vec<&Field> = r.fields.iter().filter(|f| visible(f.vis)).collect();
            wrap(
                "Record",
                "RecordInfo",
                vec![
                    ("name", s(name)),
                    ("params", params()),
                    ("fields", fields(&r.tparams, &seen)),
                    ("annotations", annotations(attrs)),
                    // Absent for default layout (RFC 0083 D3); `@layout` types report theirs from L1.
                    ("layout", data("None", Vec::new())),
                    ("hidden", Value::Int((r.fields.len() - seen.len()) as i128)),
                ],
            )
        }
        ItemKind::Sum(su) => wrap(
            "Sum",
            "SumInfo",
            vec![
                ("name", s(name)),
                ("params", params()),
                (
                    "variants",
                    Value::List(
                        su.variants
                            .iter()
                            .map(|v| {
                                data(
                                    "VariantInfo",
                                    vec![
                                        ("name", s(&v.name)),
                                        (
                                            "fields",
                                            fields(
                                                &su.tparams,
                                                &v.fields.iter().flatten().collect::<Vec<_>>(),
                                            ),
                                        ),
                                    ],
                                )
                            })
                            .collect(),
                    ),
                ),
                ("annotations", annotations(attrs)),
                ("layout", data("None", Vec::new())),
            ],
        ),
        ItemKind::Newtype(n) => wrap(
            "Newtype",
            "NewtypeInfo",
            vec![
                ("name", s(name)),
                ("inner", handle(subst(&n.ty, &n.tparams, args), types)),
                ("annotations", annotations(attrs)),
            ],
        ),
        _ => unreachable!("traits are described by `info`"),
    })
}

/// What a stage-0 `Type` result stands for: the type and the declarations it was reified from.
pub(crate) fn reified(v: &Value) -> Option<crate::Reified> {
    let Value::Type(h) = v else { return None };
    Some(crate::Reified {
        ty: h.ty.clone(),
        decls: h
            .types
            .reified
            .iter()
            .map(|(n, _)| h.types.decls[n].clone())
            .map(|(attrs, kind)| Item {
                attrs,
                kind,
                span: yan_diag::Span::default(),
            })
            .collect(),
        written_in: h
            .types
            .reified
            .iter()
            .map(|(_, item)| item.clone())
            .collect(),
    })
}

const VIS: [(&str, Vis); 3] = [
    ("Private", Vis::Private),
    ("Pkg", Vis::Pkg),
    ("Pub", Vis::Pub),
];

fn vis_name(vis: Vis) -> &'static str {
    VIS.iter()
        .find(|(_, v)| *v == vis)
        .expect("every level is listed")
        .0
}

fn vis_of(v: Option<&Value>) -> Option<Vis> {
    let Some(Value::Data { name, .. }) = v else {
        return None;
    };
    VIS.iter().find(|(n, _)| *n == &**name).map(|(_, v)| *v)
}

#[derive(Clone, Copy)]
enum Reifier {
    Record,
    Sum,
    Newtype,
}

fn field<'a>(v: &'a Value, name: &str) -> Option<&'a Value> {
    let Value::Data { fields, .. } = v else {
        return None;
    };
    fields.iter().find(|(n, _)| n == name).map(|(_, v)| v)
}

fn text(v: Option<&Value>) -> Option<String> {
    match v {
        Some(Value::Str(x)) => Some(x.to_string()),
        _ => None,
    }
}

fn items(v: Option<&Value>) -> Option<&[Value]> {
    match v {
        Some(Value::List(xs)) => Some(xs),
        _ => None,
    }
}

/// The handles inside `v`'s declarations are merged into `into`, so a reified type keeps the
/// declarations of the reified types it mentions.
fn merge(into: &mut Types, from: &Types) {
    for (n, item) in &from.reified {
        if !into.decls.contains_key(n) {
            into.decls.insert(n.clone(), from.decls[n].clone());
            into.reified.push((n.clone(), item.clone()));
        }
    }
    for (n, d) in &from.decls {
        into.decls.entry(n.clone()).or_insert_with(|| d.clone());
    }
}

fn fields_of(
    list: &[Value],
    into: &mut Types,
    owner: &str,
    what: &str,
) -> R<Vec<yan_core::ast::Field>> {
    let mut out: Vec<yan_core::ast::Field> = Vec::new();
    for f in list {
        let (Some(name), Some(Value::Type(h)), Some(vis)) = (
            text(field(f, "name")),
            field(f, "ty"),
            vis_of(field(f, "vis")),
        ) else {
            return unsupported("a `FieldInfo` that is not name, ty, vis and annotations");
        };
        if out.iter().any(|g| g.name == name) {
            return panic_with(
                "reify",
                format!("{what} `{owner}` has two fields named `{name}`"),
            );
        }
        merge(into, &h.types);
        out.push(yan_core::ast::Field {
            attrs: attrs_of(field(f, "annotations")),
            vis,
            name,
            ty: h.ty.clone(),
            default: None,
        });
    }
    Ok(out)
}

fn attrs_of(v: Option<&Value>) -> Vec<Attr> {
    items(v)
        .into_iter()
        .flatten()
        .filter_map(|a| text(field(a, "name")))
        .map(|name| Attr { name, args: None })
        .collect()
}

/// `record_type`, `sum_type` and `newtype` (RFC 0051 D3): a nominal type named after the
/// reflection record. Its checking is the elaborator's, which declares it like a written type.
fn reify(item: &str, args: &[Value], how: Reifier) -> R<Value> {
    let [info] = args else {
        return unsupported("a reifier without one reflection record");
    };
    let Some(name) = text(field(info, "name")) else {
        return unsupported("a reflection record without a `name`");
    };
    let mut types = Types::default();
    let tparams = Vec::new();
    let kind = match how {
        Reifier::Record => {
            let Some(fs) = items(field(info, "fields")) else {
                return unsupported("a `RecordInfo` without `fields`");
            };
            ItemKind::Record(Record {
                vis: Vis::Pub,
                path: vec![name.clone()],
                tparams,
                fields: fields_of(fs, &mut types, &name, "record")?,
            })
        }
        Reifier::Sum => {
            let Some(vs) = items(field(info, "variants")) else {
                return unsupported("a `SumInfo` without `variants`");
            };
            let mut variants: Vec<Variant> = Vec::new();
            for v in vs {
                let Some(label) = text(field(v, "name")) else {
                    return unsupported("a `VariantInfo` without a `name`");
                };
                if variants.iter().any(|w| w.name == label) {
                    return panic_with(
                        "reify",
                        format!("sum `{name}` has two variants named `{label}`"),
                    );
                }
                let fs = items(field(v, "fields")).unwrap_or(&[]);
                let fs = fields_of(fs, &mut types, &name, "variant")?;
                variants.push(Variant {
                    name: label,
                    fields: (!fs.is_empty()).then_some(fs),
                });
            }
            ItemKind::Sum(Sum {
                vis: Vis::Pub,
                path: vec![name.clone()],
                tparams,
                variants,
            })
        }
        Reifier::Newtype => {
            let Some(Value::Type(inner)) = field(info, "inner") else {
                return unsupported("a `NewtypeInfo` without `inner`");
            };
            merge(&mut types, &inner.types);
            ItemKind::Newtype(Newtype {
                vis: Vis::Pub,
                path: vec![name.clone()],
                tparams,
                ty: inner.ty.clone(),
                pred: None,
            })
        }
    };
    let attrs = attrs_of(field(info, "annotations"));
    let ty = Type::Named(Named {
        path: vec![name.clone()],
        args: Vec::new(),
    });
    types.decls.insert(name.clone(), (attrs, kind));
    types.reified.push((name, item.to_owned()));
    Ok(Value::Type(Rc::new(Handle {
        ty,
        types: Rc::new(types),
    })))
}

/// A `Decl` (RFC 0104 D3): its kind and the constructor's arguments. `const_item` gets the
/// handle of its type argument as a last argument from the compiler.
fn decl(kind: &str, names: &[&str], args: &[Value]) -> R<Value> {
    if args.len() != names.len() {
        return unsupported(format!("a `{kind}` `Decl` without its arguments"));
    }
    let mut fields = vec![("kind", s(kind))];
    fields.extend(names.iter().copied().zip(args.iter().cloned()));
    Ok(data("Decl", fields))
}

/// The items a stage-0 `list[Decl]` adds, in order; none when `v` is not such a list. A `Decl`
/// that no constructor built is `Forged`.
pub(crate) fn decls(v: &Value) -> Option<Vec<crate::DeclOut>> {
    let Value::List(xs) = v else { return None };
    if xs.is_empty()
        || !xs
            .iter()
            .all(|x| matches!(x, Value::Data { name, .. } if &**name == "Decl"))
    {
        return None;
    }
    let handle = |x: &Value, f: &str| match field(x, f) {
        Some(Value::Type(h)) => Some(h.clone()),
        _ => None,
    };
    Some(
        xs.iter()
            .map(|x| {
                let kind = text(field(x, "kind"));
                match kind.as_deref() {
                    Some("type") => handle(x, "ty")
                        .and_then(|h| reified(&Value::Type(h)))
                        .map(crate::DeclOut::Type),
                    Some("impl") => {
                        handle(x, "tr")
                            .zip(handle(x, "ty"))
                            .map(|(tr, ty)| crate::DeclOut::Impl {
                                tr: tr.ty.clone(),
                                ty: ty.ty.clone(),
                            })
                    }
                    Some("const") => text(field(x, "name"))
                        .zip(handle(x, "ty"))
                        .zip(field(x, "value"))
                        .map(|((name, ty), value)| crate::DeclOut::Const {
                            name,
                            ty: ty.ty.clone(),
                            value: match crate::materialize(value) {
                                crate::Stage0::Value(c) => Ok(c),
                                crate::Stage0::NotMaterializable(k) => Err(k),
                                _ => Err("this value"),
                            },
                        }),
                    _ => None,
                }
                .unwrap_or(crate::DeclOut::Forged)
            })
            .collect(),
    )
}
