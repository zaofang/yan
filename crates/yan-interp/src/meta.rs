//! `std.meta` (10.4, RFC 0051 D1, D2): `Type` handles and `info`.

use std::collections::{HashMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;

use yan_core::ast::*;
use yan_core::subst;
use yan_core::target::Target;
use yan_std::registry::{
    Id,
    id::{
        STD_MEM_ALIGN_OF, STD_MEM_OFFSET_OF, STD_MEM_SIZE_OF, STD_META_CONST_ITEM,
        STD_META_DERIVED_IMPL, STD_META_IMPLEMENTS, STD_META_INFO, STD_META_NEWTYPE,
        STD_META_RECORD_TYPE, STD_META_SUM_TYPE, STD_META_TYPE_ITEM,
    },
};

use crate::bind::Bind;
use crate::{R, Value, panic_with, unsupported};

/// Reflection's question to the elaborator, which owns the visibility predicate (RFC 0103 D2,
/// D3): is a field declared `vis` in `record` visible from the module where `item` is written?
/// `reified_in` is the item whose reifier call declared `record`, for a reified one.
pub type Access<'a> = dyn Fn(&str, &str, Option<&str>, Vis) -> bool + Sync + 'a;

/// The panic kinds of a layout query with no answer, which the elaborator reports as E914, E915
/// and E203 (RFC 0083 D3).
pub const LAYOUT_DEFAULT: &str = "layout_default";
pub const NO_LAYOUT: &str = "no_layout";
pub const NO_FIELD: &str = "no_field";

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_MEM_SIZE_OF,
        Bind::Site(|vm, _, a| mem(a, |l| l.size, vm.host_deadline())),
    ),
    (
        STD_MEM_ALIGN_OF,
        Bind::Site(|vm, _, a| mem(a, |l| l.align, vm.host_deadline())),
    ),
    (
        STD_MEM_OFFSET_OF,
        Bind::Site(|vm, _, a| offset_of(a, vm.host_deadline())),
    ),
    (
        STD_META_INFO,
        Bind::Site(|vm, item, a| info(vm.stage0_access, item, a, vm.host_deadline())),
    ),
    (STD_META_IMPLEMENTS, Bind::Cap(implements)),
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
    /// The parameters of the declaration this run reflects on (RFC 0107 D3). A run has one such
    /// declaration, so a parameter's name stands for its declaration and position.
    params: Vec<TParam>,
    /// The `impl` items of the module: trait path, the impl's parameters and its for-type.
    impls: Vec<(Path, Vec<TParam>, Type)>,
}

// A fingerprint selects a bucket. Structural equality still decides cache hits.
type CachedCheck = (Type, Named, Option<Option<bool>>);
struct TraitChecks<'a, 'o> {
    it: &'a mut crate::Interp<'o>,
    cache: HashMap<u64, Vec<CachedCheck>>,
}

// The derived AST hash visits node discriminants, collection lengths and string bytes.
// Allow a full inline AST node plus a bucket/growth margin for every hash write.
struct CacheKey {
    hash: DefaultHasher,
    bytes: usize,
}

impl Hasher for CacheKey {
    fn finish(&self) -> u64 {
        self.hash.finish()
    }

    fn write(&mut self, bytes: &[u8]) {
        self.hash.write(bytes);
        self.bytes = self
            .bytes
            .saturating_add(bytes.len().saturating_add(4 * std::mem::size_of::<Expr>()));
    }
}

impl Types {
    /// A bound on trait `have` satisfies trait `want`: the same trait, or one `have` requires
    /// through its supertraits (RFC 0112).
    fn implies(&self, have: &[Name], want: &[Name], it: &mut crate::Interp) -> R<bool> {
        // Borrow paths from the declarations and charge each edge, including duplicates.
        let eq = ["Eq".to_owned()];
        let mut left = it.remaining_heap();
        crate::value_storage::take(&mut left, 1, 4 * std::mem::size_of::<&[Name]>())?;
        let mut seen = HashSet::from([have]);
        let mut queue = vec![have];
        let mut k = 0;
        while k < queue.len() {
            it.budget_step()?;
            let path = queue[k];
            k += 1;
            let std_ord = path == ["Ord"] && !self.decls.contains_key("Ord");
            if path == want || (std_ord && want == ["TotalOrd"]) {
                return Ok(true);
            }
            let supers = match self.decls.get(&path.join(".")) {
                Some((_, ItemKind::Trait(t))) => t.supers.as_slice(),
                _ => &[],
            };
            for s in supers
                .iter()
                .map(|s| s.path.as_slice())
                .chain(std_ord.then_some(eq.as_slice()))
            {
                it.budget_step()?;
                if !seen.contains(s) {
                    crate::value_storage::take(&mut left, 1, 4 * std::mem::size_of::<&[Name]>())?;
                    seen.insert(s);
                    queue.push(s);
                }
            }
        }
        Ok(false)
    }

    /// `ty` is declared in this module and implements trait `tr`, by an `impl` or a `@derive`;
    /// `None` for a type this module does not declare, or when a bound of the matching impl asks
    /// that of such a type.
    fn conforms(
        &self,
        ty: &Type,
        tr: &Named,
        cx: &mut TraitChecks<'_, '_>,
        depth: usize,
    ) -> R<Option<bool>> {
        cx.it.budget_step()?;
        if depth
            >= cx
                .it
                .limits
                .map_or(crate::Limits::default().depth, |(l, ..)| l.depth)
        {
            return Err(crate::Stop::Limit("depth"));
        }
        let mut size = CacheKey {
            hash: DefaultHasher::new(),
            bytes: 0,
        };
        (ty, tr).hash(&mut size);
        let key = size.finish();
        if let Some((_, _, ready)) = cx
            .cache
            .get(&key)
            .and_then(|xs| xs.iter().find(|(t, r, _)| t == ty && r == tr))
        {
            return ready.ok_or_else(|| {
                crate::Stop::Unsupported("cyclic trait implementation check".into())
            });
        }
        // Account for cloned AST nodes and the bucket before any cache allocation.
        crate::allocation(1, size.bytes, cx.it.remaining_heap())?;
        let entries = cx.cache.entry(key).or_default();
        let slot = entries.len();
        entries.push((ty.clone(), tr.clone(), None));
        let result = self.conforms_uncached(ty, &tr.path, cx, depth)?;
        cx.cache.get_mut(&key).expect("inserted above")[slot].2 = Some(result);
        cx.it.check_heap()?;
        Ok(result)
    }

    fn conforms_uncached(
        &self,
        ty: &Type,
        tr: &[Name],
        cx: &mut TraitChecks<'_, '_>,
        depth: usize,
    ) -> R<Option<bool>> {
        let Type::Named(n) = ty else { return Ok(None) };
        let Some((attrs, _)) = self.decls.get(&n.path.join(".")) else {
            return Ok(None);
        };
        let derived = attrs.iter().any(|a| {
            a.name == "derive"
                && a.args.iter().flatten().any(|x| {
                    // `@derive(Ord)` gives `TotalOrd` too (RFC 0169 D3).
                    matches!(&x.value, ConstVal::Path { path, fields: None }
                        if path == tr || (*path == ["Ord"] && tr == ["TotalOrd"]))
                })
        });
        if derived {
            return Ok(Some(true));
        }
        // One impl whose for-type matches, and its bounds hold for the matched arguments
        // (10.2, RFC 0114).
        for (t, ps, f) in &self.impls {
            cx.it.budget_step()?;
            if t != tr {
                continue;
            }
            let mut env = subst::Env::new();
            if !subst::matches(f, ty, ps, &mut env) {
                continue;
            }
            for p in ps {
                let Some(TArg::Type(a)) = env.get(&p.name) else {
                    continue;
                };
                for b in &p.bounds {
                    cx.it.budget_step()?;
                    // The matching table resolves path-only impls, as before.
                    if !b.args.is_empty() {
                        return Ok(None);
                    }
                    match self.conforms(a, b, cx, depth + 1)? {
                        Some(false) => return Ok(Some(false)),
                        Some(true) => {}
                        None => {
                            let mut written = false;
                            for (t, ps, f) in &self.impls {
                                cx.it.budget_step()?;
                                if *t == b.path && ps.is_empty() && f == a {
                                    written = true;
                                    break;
                                }
                            }
                            if !written {
                                return Ok(None);
                            }
                        }
                    }
                }
            }
            return Ok(Some(true));
        }
        Ok(Some(false))
    }

    /// The parameter `ty` is a handle to.
    fn param(&self, ty: &Type) -> Option<&TParam> {
        match ty {
            Type::Named(Named { path, args }) if args.is_empty() => match path.as_slice() {
                [name] => self.params.iter().find(|p| p.name == *name),
                _ => None,
            },
            _ => None,
        }
    }

    /// The declaration of `name` as the layout facts read it (RFC 0083 D1).
    fn decl(&self, name: &str) -> Option<yan_core::facts::Decl> {
        let (attrs, kind) = self.decls.get(name)?;
        yan_core::facts::decl(attrs, kind).map(|(_, d)| d)
    }

    /// The fixed layout of `ty` (5.2), or the panic that stops stage 0 for a type without one.
    fn layout(
        &self,
        ty: &Type,
        deadline: Option<std::time::Instant>,
    ) -> R<yan_mir::layout::Layout> {
        use yan_mir::layout::NoLayout;
        match yan_mir::layout::fixed_with(&|n| self.decl(n), Target::current(), ty, &|| {
            deadline.is_some_and(|at| std::time::Instant::now() >= at)
        }) {
            Ok(l) => Ok(l),
            Err(NoLayout::Default) => panic_with(
                LAYOUT_DEFAULT,
                format!(
                    "`{}` has default layout, which only an ffi module or std may observe",
                    yan_core::type_text(ty)
                ),
            ),
            Err(NoLayout::Resource) => Err(crate::Stop::Limit("layout traversal")),
            Err(NoLayout::None) => panic_with(
                NO_LAYOUT,
                format!("`{}` has no layout to ask for", yan_core::type_text(ty)),
            ),
        }
    }

    fn reified_in(&self, name: &str) -> Option<&str> {
        self.reified
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, item)| item.as_str())
    }
}

impl Types {
    /// The declarations of `m`, over the parameters of its function `entry`.
    pub(crate) fn of(m: &Module, entry: Option<&str>) -> Self {
        let params = entry
            .and_then(|e| {
                m.items.iter().find_map(|it| match &it.kind {
                    ItemKind::Fn(f) if f.path == [e] => Some(f.tparams.clone()),
                    _ => None,
                })
            })
            .unwrap_or_default();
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
        let impls = m
            .items
            .iter()
            .filter_map(|it| match &it.kind {
                ItemKind::Impl(i) => {
                    Some((i.trait_.path.clone(), i.tparams.clone(), i.for_ty.clone()))
                }
                _ => None,
            })
            .collect();
        Types {
            decls,
            reified: Vec::new(),
            params,
            impls,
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

/// `core.mem.size_of` and `align_of` of a `Type` value; a written type folds before it runs.
fn mem(
    args: &[Value],
    get: fn(&yan_mir::layout::Layout) -> u64,
    deadline: Option<std::time::Instant>,
) -> R<Value> {
    let [Value::Type(h)] = args else {
        return unsupported("`core.mem` without a type");
    };
    Ok(Value::Int(get(&h.types.layout(&h.ty, deadline)?).into()))
}

fn offset_of(args: &[Value], deadline: Option<std::time::Instant>) -> R<Value> {
    let [Value::Type(h), Value::Str(f)] = args else {
        return unsupported("`core.mem.offset_of` without a type and a field name");
    };
    let l = h.types.layout(&h.ty, deadline)?;
    let text = yan_core::type_text(&h.ty);
    let names = match h.types.decl(&path_of(&h.ty)).map(|d| d.body) {
        Some(yan_core::facts::Body::Record(fs)) if !l.offsets.is_empty() => fs,
        _ => Vec::new(),
    };
    match names.iter().position(|(n, _)| **n == **f) {
        Some(k) => Ok(Value::Int(l.offsets[k].into())),
        None => panic_with(NO_FIELD, format!("`{text}` has no field `{f}`")),
    }
}

/// `info(t).layout` (17.3): the fixed layout of `ty`, or `None` for default layout (RFC 0083 D3).
fn layout_info(ty: &Type, types: &Types, deadline: Option<std::time::Instant>) -> R<Value> {
    Ok(match types.layout(ty, deadline) {
        Ok(l) => {
            let offsets = l.offsets.iter().map(|&o| Value::Int(o.into())).collect();
            let l = rec(
                "Layout",
                vec![
                    ("size", Value::Int(l.size.into())),
                    ("align", Value::Int(l.align.into())),
                    ("offsets", Value::List(offsets)),
                ],
            );
            data("Some", vec![("value", l)])
        }
        Err(crate::Stop::Panic(_)) => data("None", Vec::new()),
        Err(e) => return Err(e),
    })
}

/// A value of std.meta's record `name`, by the name it carries in the running program
/// (`crate::std_origin`, #4188).
fn rec(name: &str, fields: Vec<(&str, Value)>) -> Value {
    data(&crate::std_origin::name("meta", name), fields)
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
fn info(
    access: Option<&Access>,
    item: &str,
    args: &[Value],
    deadline: Option<std::time::Instant>,
) -> R<Value> {
    let [Value::Type(h)] = args else {
        return unsupported("`std.meta.info` without a type");
    };
    let t = |ty: &Type| handle(ty.clone(), &h.types);
    let ts = |tys: &[Type]| Value::List(tys.iter().map(t).collect());
    let one =
        |variant: &str, record: &str, fields| data(variant, vec![("info", rec(record, fields))]);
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
        ty if let Some(p) = h.types.param(ty) => {
            let kind = match p.kind {
                Kind::Type => "Type",
                Kind::Nat => "Nat",
                Kind::Dim => "Dim",
            };
            let bounds: Vec<Type> = p.bounds.iter().cloned().map(Type::Named).collect();
            one(
                "Param",
                "ParamInfo",
                vec![
                    ("name", s(&p.name)),
                    ("kind", data(kind, Vec::new())),
                    ("bounds", ts(&bounds)),
                ],
            )
        }
        Type::Named(n)
            if let [k] = n.path.as_slice()
                && let Ok(v) = k.replace('_', "").parse::<i128>() =>
        {
            data("Literal", vec![("value", Value::Int(v))])
        }
        Type::Named(n) => {
            let name = n.path.join(".");
            let targs = &n.args;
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
                            rec(
                                "MethodInfo",
                                vec![("name", s(&f.path.join("."))), ("sig", sig(f, &h.types))],
                            )
                        })
                        .collect();
                    let supers: Vec<Type> = tr.supers.iter().cloned().map(Type::Named).collect();
                    return Ok(one(
                        "Trait",
                        "TraitInfo",
                        vec![
                            ("name", s(&name)),
                            ("methods", Value::List(methods)),
                            ("supers", ts(&supers)),
                        ],
                    ));
                }
                None if matches!(
                    name.as_str(),
                    "Eq" | "Ord" | "TotalOrd" | "Hash" | "Show" | "Default"
                ) =>
                {
                    // A std trait is not a declared item, so it lists no methods (R1271).
                    let supers: Vec<Type> = if name == "Ord" {
                        vec![Type::Named(Named {
                            path: vec!["Eq".to_owned()],
                            args: Vec::new(),
                        })]
                    } else {
                        Vec::new()
                    };
                    return Ok(one(
                        "Trait",
                        "TraitInfo",
                        vec![
                            ("name", s(&name)),
                            ("methods", Value::List(Vec::new())),
                            ("supers", ts(&supers)),
                        ],
                    ));
                }
                Some((attrs, kind)) => {
                    let visible =
                        |vis| access.is_none_or(|a| a(item, &name, h.types.reified_in(&name), vis));
                    return declared(&name, targs, attrs, kind, &h.types, &visible, deadline);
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
    rec(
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
fn subst(ty: &Type, ps: &[TParam], args: &[TArg]) -> Type {
    yan_core::subst::apply(ty, ps, args)
}

/// The type a `Nat` argument reads as in a handle: a name that is the literal's digits.
fn literal(k: &str) -> Type {
    Type::Named(Named {
        path: vec![k.to_owned()],
        args: Vec::new(),
    })
}

fn annotations(attrs: &[Attr]) -> Value {
    Value::List(
        attrs
            .iter()
            .map(|a| rec("Annotation", vec![("name", s(&a.name))]))
            .collect(),
    )
}

/// A record, sum or newtype of the module, applied to `args`.
fn declared(
    name: &str,
    args: &[TArg],
    attrs: &[Attr],
    kind: &ItemKind,
    types: &Rc<Types>,
    visible: &dyn Fn(Vis) -> bool,
    deadline: Option<std::time::Instant>,
) -> R<Value> {
    // A `Nat` argument is the handle of its literal, so `params` lines up with the declaration's.
    let params = || {
        Value::List(
            args.iter()
                .map(|a| match a {
                    TArg::Type(t) => handle(t.clone(), types),
                    TArg::Nat(k) => handle(literal(k), types),
                })
                .collect(),
        )
    };
    let fields = |ps: &[TParam], fs: &[&Field]| {
        Value::List(
            fs.iter()
                .map(|f| {
                    rec(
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
    let wrap = |variant: &str, record: &str, fs| data(variant, vec![("info", rec(record, fs))]);
    let applied = || {
        Type::Named(Named {
            path: name.split('.').map(Into::into).collect(),
            args: args.to_vec(),
        })
    };
    let marked = attrs.iter().any(|a| a.name == "newtype");
    // `layout` is reported as `info.layout`, not as an annotation.
    let attrs: Vec<Attr> = attrs
        .iter()
        .filter(|a| a.name != "newtype" && a.name != "layout")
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
                    ("layout", layout_info(&applied(), types, deadline)?),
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
                                rec(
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
                ("layout", layout_info(&applied(), types, deadline)?),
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
    if into.params.is_empty() {
        into.params.clone_from(&from.params);
    }
}

/// The parameters of the run that `ty` names, in order of first mention.
fn mentioned<'a>(ty: &Type, scope: &'a [TParam], out: &mut Vec<&'a TParam>) {
    match ty {
        Type::Named(n) => {
            if let ([name], []) = (n.path.as_slice(), n.args.as_slice())
                && let Some(p) = scope.iter().find(|p| p.name == *name)
                && !out.contains(&p)
            {
                out.push(p);
            }
            for a in &n.args {
                if let TArg::Type(t) = a {
                    mentioned(t, scope, out);
                }
            }
        }
        Type::Tuple(xs) | Type::Union(xs) => xs.iter().for_each(|x| mentioned(x, scope, out)),
        Type::Fn(f) => {
            f.params.iter().for_each(|(_, p)| mentioned(p, scope, out));
            mentioned(&f.ret, scope, out);
        }
        Type::Dyn(_) | Type::Refined { .. } => {}
    }
}

/// D4: the parameters a reified type is generic over, from the `params` of its reflection
/// record: all parameter handles, or none.
fn tparams_of(info: &Value, into: &mut Types, name: &str) -> R<Vec<TParam>> {
    let mut out: Vec<TParam> = Vec::new();
    let list = items(field(info, "params")).unwrap_or(&[]);
    let handles = list.iter().filter_map(|v| match v {
        Value::Type(h) => Some(h),
        _ => None,
    });
    for h in handles {
        merge(into, &h.types);
        let Some(p) = h.types.param(&h.ty) else {
            // An instance's arguments declare nothing, as before RFC 0107.
            if out.is_empty() {
                continue;
            }
            return mixed(name);
        };
        if out.contains(p) {
            return panic_with(
                PARAMS,
                format!(
                    "`params` of `{name}` names the parameter `{}` twice",
                    p.name
                ),
            );
        }
        out.push(p.clone());
    }
    if !out.is_empty() && out.len() != list.len() {
        return mixed(name);
    }
    Ok(out)
}

fn mixed<T>(name: &str) -> R<T> {
    panic_with(
        PARAMS,
        format!(
            "`params` of `{name}` mixes parameter handles with other types; a generic type is declared from parameter handles only"
        ),
    )
}

/// The panic kind of a reifier call that breaks the parameter rule of RFC 0107 D4.
pub const PARAMS: &str = "reify_params";

/// The panic kind of a reifier call that declares a type or variant name 13.1 does not allow
/// (E112, RFC 0176 D4).
pub const TYPE_NAME: &str = "reify_type_name";

/// The panic kind of a reifier call that declares a field name 13.1 does not allow (E110,
/// RFC 0176 D4).
pub const FIELD_NAME: &str = "reify_field_name";

/// RFC 0176 D4: a reified type or variant name has the shape 13.1 gives a written one, so it reads
/// back in canonical text and every backend spells it the same.
fn type_name(name: &str, what: &str) -> R<()> {
    if yan_names::is_type_name(name) {
        return Ok(());
    }
    panic_with(
        TYPE_NAME,
        yan_diag::message(
            "E112.reified",
            &[("what", what), ("n", &name.escape_debug().to_string())],
        ),
    )
}

/// RFC 0176 D4: a reified field name has the shape 13.1 gives a written value name.
fn field_name(name: &str, owner: &str) -> R<()> {
    if yan_names::is_value_name(name) {
        return Ok(());
    }
    panic_with(
        FIELD_NAME,
        yan_diag::message(
            "E110.reified",
            &[("owner", owner), ("n", &name.escape_debug().to_string())],
        ),
    )
}

/// D4: every parameter the declaration's types name is one of its own.
fn closed(kind: &ItemKind, tparams: &[TParam], scope: &[TParam], name: &str) -> R<()> {
    let mut used = Vec::new();
    let mut see =
        |fs: &[yan_core::ast::Field]| fs.iter().for_each(|f| mentioned(&f.ty, scope, &mut used));
    match kind {
        ItemKind::Record(r) => see(&r.fields),
        ItemKind::Sum(s) => s
            .variants
            .iter()
            .flat_map(|v| &v.fields)
            .for_each(|fs| see(fs)),
        ItemKind::Newtype(n) => mentioned(&n.ty, scope, &mut used),
        _ => {}
    }
    match used.into_iter().find(|p| !tparams.contains(p)) {
        None => Ok(()),
        Some(p) => panic_with(
            PARAMS,
            format!(
                "`{name}` names the parameter `{}`, which is not in its `params`",
                p.name
            ),
        ),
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
        field_name(&name, owner)?;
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
    let what = match how {
        Reifier::Record => "record",
        Reifier::Sum => "sum",
        Reifier::Newtype => "newtype",
    };
    type_name(&name, what)?;
    let mut types = Types::default();
    let tparams = match how {
        Reifier::Newtype => Vec::new(),
        Reifier::Record | Reifier::Sum => tparams_of(info, &mut types, &name)?,
    };
    let args = tparams
        .iter()
        .map(|p| match p.kind {
            Kind::Type => TArg::Type(Type::Named(Named {
                path: vec![p.name.clone()],
                args: Vec::new(),
            })),
            Kind::Nat | Kind::Dim => TArg::Nat(p.name.clone()),
        })
        .collect();
    let kind = match how {
        Reifier::Record => {
            let Some(fs) = items(field(info, "fields")) else {
                return unsupported("a `RecordInfo` without `fields`");
            };
            ItemKind::Record(Record {
                vis: Vis::Pub,
                path: vec![name.clone()],
                tparams: tparams.clone(),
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
                type_name(&label, "variant")?;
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
                tparams: tparams.clone(),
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
                tparams: Vec::new(),
                ty: inner.ty.clone(),
                pred: None,
            })
        }
    };
    closed(&kind, &tparams, &types.params, &name)?;
    let attrs = attrs_of(field(info, "annotations"));
    let ty = Type::Named(Named {
        path: vec![name.clone()],
        args,
    });
    types.decls.insert(name.clone(), (attrs, kind));
    types.reified.push((name, item.to_owned()));
    Ok(Value::Type(Rc::new(Handle {
        ty,
        types: Rc::new(types),
    })))
}

/// `std.meta.implements(p, tr)` (RFC 0107 D5): a bound of parameter `p` is `tr` or has it as a
/// supertrait (RFC 0112), or
/// `p` is a type of this module with an `impl` or `@derive` of `tr`.
fn implements(it: &mut crate::Interp, args: &mut [Value]) -> R<Value> {
    let [Value::Type(p), Value::Type(tr)] = args else {
        return unsupported("`std.meta.implements` without two types");
    };
    let Type::Named(t) = &tr.ty else {
        return unsupported("`std.meta.implements` of a trait that is not a named type");
    };
    if let Some(param) = p.types.param(&p.ty) {
        for b in &param.bounds {
            if p.types.implies(&b.path, &t.path, it)? && (b.path != t.path || b.args == t.args) {
                return Ok(Value::Bool(true));
            }
        }
        return Ok(Value::Bool(false));
    }
    match p.types.conforms(
        &p.ty,
        t,
        &mut TraitChecks {
            it,
            cache: HashMap::new(),
        },
        0,
    )? {
        Some(b) => Ok(Value::Bool(b)),
        None => unsupported("`std.meta.implements` of a type this module does not declare"),
    }
}

/// A `Decl` (RFC 0104 D3): its kind and the constructor's arguments. `const_item` gets the
/// handle of its type argument as a last argument from the compiler.
fn decl(kind: &str, names: &[&str], args: &[Value]) -> R<Value> {
    if args.len() != names.len() {
        return unsupported(format!("a `{kind}` `Decl` without its arguments"));
    }
    let mut fields = vec![("kind", s(kind))];
    fields.extend(names.iter().copied().zip(args.iter().cloned()));
    Ok(rec("Decl", fields))
}

/// The items a stage-0 `list[Decl]` adds, in order; none when `v` is not such a list. A `Decl`
/// that no constructor built is `Forged`.
pub(crate) fn decls(v: &Value) -> Option<Vec<crate::DeclOut>> {
    let Value::List(xs) = v else { return None };
    if xs.is_empty()
        || !xs
            .iter()
            .all(|x| matches!(x, Value::Data { name, .. } if crate::std_origin::is(name, "meta", "Decl")))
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

/// The declared path a named type instantiates.
fn path_of(t: &yan_core::ast::Type) -> String {
    match t {
        yan_core::ast::Type::Named(n) => n.path.join("."),
        _ => String::new(),
    }
}

#[cfg(test)]
#[test]
fn trait_cache_remembers_complete_instantiations_and_meters_hits() {
    let m = crate::selftest::checked_module(
        "record R[T: Type] { pub x: T }\ntrait Flag {}\nimpl Flag for R[i64] {}\n",
    );
    let types = Types::of(&m, None);
    let trait_ = Named {
        path: vec!["Flag".into()],
        args: vec![],
    };
    let ty = |s: &str| {
        Type::Named(Named {
            path: vec!["R".into()],
            args: vec![TArg::Type(Type::Named(Named {
                path: vec![s.into()],
                args: vec![],
            }))],
        })
    };
    let mut out = std::io::sink();
    let mut it = crate::Interp::new(&mut out);
    let l = crate::Limits {
        steps: 5,
        ..crate::Limits::default()
    };
    it.limits = Some((l, 0, 0, yan_rt::heap::live()));
    let mut cx = TraitChecks {
        it: &mut it,
        cache: HashMap::new(),
    };
    assert_eq!(
        types.conforms(&ty("i64"), &trait_, &mut cx, 0).unwrap(),
        Some(true)
    );
    assert_eq!(
        types.conforms(&ty("bool"), &trait_, &mut cx, 0).unwrap(),
        Some(false)
    );
    assert_eq!(
        types.conforms(&ty("i64"), &trait_, &mut cx, 0).unwrap(),
        Some(true)
    );
    assert!(matches!(
        types.conforms(&ty("i64"), &trait_, &mut cx, 0),
        Err(crate::Stop::Limit("steps"))
    ));
}

#[cfg(test)]
#[test]
fn supertrait_edges_are_charged_before_expansion() {
    let m = crate::selftest::checked_module("trait Ordish {}\ntrait Parent {}\n");
    let mut types = Types::of(&m, None);
    let (_, ItemKind::Trait(t)) = types.decls.get_mut("Parent").unwrap() else {
        panic!("expected trait");
    };
    t.supers = (0..32)
        .map(|_| Named {
            path: vec!["Ordish".into()],
            args: vec![],
        })
        .collect();
    let mut out = std::io::sink();
    let mut it = crate::Interp::new(&mut out);
    it.limits = Some((
        crate::Limits {
            steps: 2,
            ..crate::Limits::default()
        },
        0,
        0,
        yan_rt::heap::live(),
    ));
    assert!(matches!(
        types.implies(&["Parent".into()], &["Ordish".into()], &mut it),
        Err(crate::Stop::Limit("steps"))
    ));
}

#[cfg(test)]
#[test]
fn trait_cache_refuses_a_large_key_even_with_no_impls() {
    let m = crate::selftest::checked_module("record R[T: Type] { pub x: T }\ntrait Flag {}\n");
    let types = Types::of(&m, None);
    let tr = Named {
        path: vec!["Flag".into()],
        args: vec![],
    };
    let ty = Type::Named(Named {
        path: vec!["R".into()],
        args: vec![TArg::Type(Type::Tuple(vec![Type::Named(tr.clone()); 1024]))],
    });
    let mut out = std::io::sink();
    let mut it = crate::Interp::new(&mut out);
    it.limits = Some((
        crate::Limits {
            heap: 1024,
            ..crate::Limits::default()
        },
        0,
        0,
        yan_rt::heap::live(),
    ));
    let mut cx = TraitChecks {
        it: &mut it,
        cache: HashMap::new(),
    };
    assert!(matches!(
        types.conforms(&ty, &tr, &mut cx, 0),
        Err(crate::Stop::Limit("heap"))
    ));
    assert!(cx.cache.is_empty());
}
