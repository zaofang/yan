//! Structural type facts (RFC 0083 D1; #1502 items 4, 9, 10): Send, Sync, Freeze and the layout
//! class of a type, folded once over its declarations. Every site that asks one of these asks
//! here (practice 12); `auto_traits` reads its result.

use std::collections::{HashMap, HashSet};

use crate::ast::{
    Arg, Attr, AttrArg, Block, ConstVal, Field, Item, ItemKind, Literal, Name, Named, TArg, TParam,
    Test, Type,
};
use crate::subst;

/// The layout a `@layout` attribute fixes (5.2, RFC 0083 D5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Base {
    /// Declaration order; on a sum, a tag of `tag` bits (the smallest that holds the variants
    /// when `None`), then the variants overlaid.
    Ordered {
        tag: Option<u32>,
    },
    C,
    Transparent,
    /// One `uN`, the fields packed into it LSB first.
    Bits(u32),
}

/// A `@layout` attribute: its base, and the `packed(n)` and `align(n)` that modify `ordered`
/// and `c`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Repr {
    pub base: Base,
    pub packed: Option<u64>,
    pub align: Option<u64>,
}

fn path(n: &str) -> ConstVal {
    ConstVal::Path {
        path: vec![n.into()],
        fields: None,
    }
}

fn call(n: &str, name: Option<&str>, v: ConstVal) -> AttrArg {
    AttrArg {
        name: None,
        value: ConstVal::Call(
            vec![n.into()],
            vec![AttrArg {
                name: name.map(Into::into),
                value: v,
            }],
        ),
    }
}

fn int(n: u64) -> ConstVal {
    ConstVal::Lit(Literal::Int(n.to_string()))
}

impl Repr {
    /// The Yan Core attribute, `@layout(ordered, packed(2))`.
    pub fn attr(&self) -> Attr {
        let unsigned = |n: u32| path(&format!("u{n}"));
        let mut args = vec![match self.base {
            Base::Ordered { tag: None } => AttrArg {
                name: None,
                value: path("ordered"),
            },
            Base::Ordered { tag: Some(n) } => call("ordered", Some("tag"), unsigned(n)),
            Base::C => AttrArg {
                name: None,
                value: path("c"),
            },
            Base::Transparent => AttrArg {
                name: None,
                value: path("transparent"),
            },
            Base::Bits(n) => call("bits", None, unsigned(n)),
        }];
        args.extend(self.packed.map(|n| call("packed", None, int(n))));
        args.extend(self.align.map(|n| call("align", None, int(n))));
        Attr {
            name: "layout".into(),
            args: Some(args),
        }
    }

    /// The `@layout` among `attrs`, as [`Repr::attr`] writes it.
    pub fn of(attrs: &[Attr]) -> Option<Repr> {
        let a = attrs.iter().find(|a| a.name == "layout")?;
        let bits = |v: &ConstVal| match v {
            ConstVal::Path { path, .. } => path.last()?.strip_prefix('u')?.parse().ok(),
            _ => None,
        };
        let num = |v: &ConstVal| match v {
            ConstVal::Lit(Literal::Int(n)) => n.parse().ok(),
            _ => None,
        };
        let mut r = Repr {
            base: Base::Ordered { tag: None },
            packed: None,
            align: None,
        };
        for x in a.args.as_deref()? {
            match &x.value {
                ConstVal::Path { path, .. } => match path.last()?.as_str() {
                    "ordered" => r.base = Base::Ordered { tag: None },
                    "c" => r.base = Base::C,
                    "transparent" => r.base = Base::Transparent,
                    _ => return None,
                },
                ConstVal::Call(f, a) => {
                    let v = &a.first()?.value;
                    match f.last()?.as_str() {
                        "ordered" => r.base = Base::Ordered { tag: bits(v) },
                        "bits" => r.base = Base::Bits(bits(v)?),
                        "packed" => r.packed = num(v),
                        "align" => r.align = num(v),
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        Some(r)
    }
}

/// What a record, sum or newtype declares, as the facts read it.
#[derive(Clone, Debug)]
pub enum Body {
    Record(Vec<(Name, Type)>),
    Sum(Vec<(Name, Vec<(Name, Type)>)>),
    Newtype(Type),
    /// A capability trait used as a type (7.1): it has no layout (RFC 0083 D8). The capability of
    /// a `@thread_affine` library is neither Send nor Sync (RFC 0135 D4).
    Capability {
        thread_affine: bool,
    },
}

#[derive(Clone, Debug)]
pub struct Decl {
    pub params: Vec<TParam>,
    pub body: Body,
    pub repr: Option<Repr>,
}

impl Decl {
    /// The body at type arguments `args`.
    pub fn at(&self, args: &[TArg]) -> Body {
        if self.params.is_empty() {
            return self.body.clone();
        }
        let s = |t: &Type| subst::apply(t, &self.params, args);
        let fields = |fs: &[(Name, Type)]| fs.iter().map(|(n, t)| (n.clone(), s(t))).collect();
        match &self.body {
            Body::Record(fs) => Body::Record(fields(fs)),
            Body::Sum(vs) => Body::Sum(vs.iter().map(|(n, fs)| (n.clone(), fields(fs))).collect()),
            Body::Newtype(t) => Body::Newtype(s(t)),
            Body::Capability { thread_affine } => Body::Capability {
                thread_affine: *thread_affine,
            },
        }
    }

    fn parts(&self, args: &[TArg]) -> Vec<Type> {
        match self.at(args) {
            Body::Record(fs) => fs.into_iter().map(|(_, t)| t).collect(),
            Body::Sum(vs) => vs
                .into_iter()
                .flat_map(|(_, fs)| fs)
                .map(|(_, t)| t)
                .collect(),
            Body::Newtype(t) => vec![t],
            Body::Capability { .. } => Vec::new(),
        }
    }
}

/// The declaration of a user type by name; `None` for a name the caller does not declare (a type
/// parameter, a std type).
pub type Decls<'a> = &'a dyn Fn(&str) -> Option<Decl>;

/// The records, sums and newtypes among `items`, by path.
pub fn decls(items: &[Item]) -> HashMap<String, Decl> {
    items
        .iter()
        .filter_map(|it| decl(&it.attrs, &it.kind))
        .collect()
}

/// The declaration an item makes, with its path, when it is a record, sum or newtype.
pub fn decl(attrs: &[Attr], kind: &ItemKind) -> Option<(String, Decl)> {
    let fields = |fs: &[Field]| fs.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
    let (path, params, body) = match kind {
        ItemKind::Record(r) => (&r.path, &r.tparams, Body::Record(fields(&r.fields))),
        ItemKind::Sum(s) => {
            let vs = s.variants.iter().map(|v| {
                let fs = v.fields.as_deref().map(fields).unwrap_or_default();
                (v.name.clone(), fs)
            });
            (&s.path, &s.tparams, Body::Sum(vs.collect()))
        }
        ItemKind::Newtype(n) => (&n.path, &n.tparams, Body::Newtype(n.ty.clone())),
        ItemKind::Extern(x) if attrs.iter().any(|a| a.name == "thread_affine") => {
            let d = Decl {
                params: Vec::new(),
                body: Body::Capability {
                    thread_affine: true,
                },
                repr: None,
            };
            return Some((capability_type(&x.lib), d));
        }
        _ => return None,
    };
    let d = Decl {
        params: params.clone(),
        body,
        repr: Repr::of(attrs),
    };
    Some((path.join("."), d))
}

/// The capability trait a `uses` name or library stands for: `io` is `Io`, `user_store` is
/// `UserStore` (7.1, 12.2).
pub fn capability_type(name: &str) -> String {
    name.split('_')
        .map(|w| {
            let mut c = w.chars();
            c.next()
                .map(|f| f.to_uppercase().chain(c).collect::<String>())
                .unwrap_or_default()
        })
        .collect()
}

/// The authority an extern item requires (12.2); `uses none` is the explicit purity claim.
pub fn foreign_capability(lib: &str, uses_none: bool) -> Option<Named> {
    (!uses_none).then(|| Named {
        path: vec![capability_type(lib)],
        args: vec![],
    })
}

/// The binding a capability trait gets by default: `UserStore` binds as `user_store`.
pub fn capability_binding(t: &str) -> String {
    let mut out = String::new();
    for (i, ch) in t.chars().enumerate() {
        if ch.is_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.extend(ch.to_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

/// The layout classes of RFC 0083 D1, ordered so that an aggregate has the greatest class of its
/// parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    /// A function of the type alone: equal on every target and release.
    Portable,
    /// A function of the type and the target's C ABI.
    Target,
    /// Unspecified to programs (D2); observable only in ffi modules and std.
    Default,
    /// No layout a program may observe: a capability or `dyn` type (D3, D8).
    None,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    pub send: bool,
    pub sync: bool,
    /// No `Mutex` reachable without going through another handle (R1041).
    pub freeze: bool,
    pub class: Class,
}

const UNIT: Facts = Facts {
    send: true,
    sync: true,
    freeze: true,
    class: Class::Portable,
};

impl Facts {
    fn and(self, o: Self) -> Self {
        Facts {
            send: self.send && o.send,
            sync: self.sync && o.sync,
            freeze: self.freeze && o.freeze,
            class: self.class.max(o.class),
        }
    }

    fn class(self, class: Class) -> Self {
        Facts { class, ..self }
    }
}

/// `(size, align)` in bytes of a portable scalar by its Yan Core name (RFC 0083 D4).
pub fn scalar(name: &str) -> Option<(u64, u64)> {
    let bytes = |bits: u32| u64::from(bits).div_ceil(8).next_power_of_two().min(16);
    let n = match name {
        "bool" => 1,
        "char" => 4,
        "Unit" => return Some((0, 1)),
        "f16" | "bf16" => 2,
        "f32" => 4,
        "f64" => 8,
        "f128" | "dec128" => 16,
        _ => {
            let (sign, bits) = name.split_at_checked(1)?;
            if !matches!(sign, "i" | "u") || bits.starts_with('0') {
                return None;
            }
            let bits: u32 = bits.parse().ok().filter(|b| (1..=128).contains(b))?;
            bytes(bits)
        }
    };
    Some((n, n))
}

/// Layout inspection stopped because its input exceeded the traversal budget or was cancelled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraversalLimit;

/// The work available to one layout query, shared by facts and layout construction.
pub struct Traversal<'a> {
    remaining: Option<usize>,
    cancelled: &'a dyn Fn() -> bool,
}

impl<'a> Traversal<'a> {
    pub fn bounded(cancelled: &'a dyn Fn() -> bool) -> Self {
        Self {
            remaining: Some(65_536),
            cancelled,
        }
    }

    pub fn visit(&mut self, depth: usize) -> Result<(), TraversalLimit> {
        if let Some(remaining) = &mut self.remaining {
            if depth >= 64 || *remaining == 0 || (self.cancelled)() {
                return Err(TraversalLimit);
            }
            *remaining -= 1;
        }
        Ok(())
    }

    /// Bound the work of hashing/cloning an instantiated key, including type arguments
    /// nested inside refinement predicates.
    pub fn key(&mut self, ty: &Type, depth: usize) -> Result<(), TraversalLimit> {
        crate::depth::walk(ty, depth, |depth| self.visit(depth))
    }
}

/// The facts of `t`.
pub fn facts(d: Decls, t: &Type) -> Facts {
    let mut traversal = Traversal {
        remaining: None,
        cancelled: &|| false,
    };
    facts_with(d, t, &mut traversal).expect("unchecked traversal has no resource limit")
}

pub fn facts_with(
    d: Decls,
    t: &Type,
    traversal: &mut Traversal<'_>,
) -> Result<Facts, TraversalLimit> {
    Walk {
        d,
        traversal,
        open: Vec::new(),
        cache: HashMap::new(),
        cycles: 0,
    }
    .walk(t, 0)
}

struct Walk<'a, 'b, 'c> {
    d: Decls<'a>,
    traversal: &'b mut Traversal<'c>,
    open: Vec<(String, HashSet<String>)>,
    // Cached folds include their dependencies so a lookup cannot mask an ancestor cut.
    cache: HashMap<Type, (Facts, HashSet<String>)>,
    cycles: usize,
}

impl Walk<'_, '_, '_> {
    fn fold<'t>(
        &mut self,
        ts: impl IntoIterator<Item = &'t Type>,
        depth: usize,
    ) -> Result<Facts, TraversalLimit> {
        ts.into_iter()
            .try_fold(UNIT, |acc, t| Ok(acc.and(self.walk(t, depth)?)))
    }

    fn walk(&mut self, t: &Type, depth: usize) -> Result<Facts, TraversalLimit> {
        self.traversal.visit(depth)?;
        Ok(match t {
            Type::Named(n) => {
                let targs: Vec<&Type> = n
                    .args
                    .iter()
                    .filter_map(|a| match a {
                        TArg::Type(t) => Some(t),
                        TArg::Nat(_) => None,
                    })
                    .collect();
                let args = self.fold(targs.iter().copied(), depth + 1)?;
                let last = n.path.last().map(String::as_str).unwrap_or_default();
                let handle = args.class(Class::Default);
                match last {
                    "Rc" | "Weak" | "MutexGuard" => {
                        return Ok(Facts {
                            send: false,
                            sync: false,
                            ..handle
                        });
                    }
                    // A handle sends messages; the actor owns its state, so `T` is never shared.
                    "Actor" => {
                        return Ok(Facts {
                            send: true,
                            sync: true,
                            ..handle
                        });
                    }
                    "Cell" => {
                        return Ok(Facts {
                            sync: false,
                            ..handle
                        });
                    }
                    "Mutex" => {
                        return Ok(Facts {
                            sync: args.send,
                            freeze: false,
                            ..handle
                        });
                    }
                    "Once" | "Lazy" => {
                        return Ok(Facts {
                            sync: args.send,
                            ..handle
                        });
                    }
                    // Every clone reaches the one value, from whichever task holds it.
                    "Arc" => {
                        let both = args.send && args.sync;
                        return Ok(Facts {
                            send: both,
                            sync: both,
                            ..handle
                        });
                    }
                    _ => {}
                }
                let name = n.path.join(".");
                if let Some((_, deps)) = self.open.last_mut() {
                    deps.insert(name.clone());
                }
                if self.open.iter().any(|(open, _)| open == &name) {
                    self.cycles += 1;
                    // Thread affinity is observed before cutting a declaration cycle.
                    if let Some(Decl {
                        body: Body::Capability { thread_affine },
                        ..
                    }) = (self.d)(&name)
                    {
                        return Ok(Facts {
                            send: args.send && !thread_affine,
                            sync: args.sync && !thread_affine,
                            ..args.class(Class::None)
                        });
                    }
                    return Ok(args);
                }
                self.traversal.key(t, depth)?;
                if let Some((parts, deps)) = self.cache.get(t)
                    && self.open.iter().all(|(name, _)| !deps.contains(name))
                {
                    if let Some((_, parent)) = self.open.last_mut() {
                        parent.extend(deps.iter().cloned());
                    }
                    return Ok(args.and(*parts).class(parts.class));
                }
                if let Some(decl) = (self.d)(&name) {
                    if let Body::Capability { thread_affine } = decl.body {
                        return Ok(Facts {
                            send: args.send && !thread_affine,
                            sync: args.sync && !thread_affine,
                            ..args.class(Class::None)
                        });
                    }
                    let before = self.cycles;
                    self.open.push((name, HashSet::new()));
                    let parts = self.fold(&decl.parts(&n.args), depth + 1)?;
                    let (_, deps) = self.open.pop().expect("the declaration is open");
                    if let Some((_, parent)) = self.open.last_mut() {
                        parent.extend(deps.iter().cloned());
                    }
                    let floor = match (&decl.body, decl.repr.map(|r| r.base)) {
                        (Body::Newtype(_), _) => Class::Portable,
                        (_, Some(Base::C)) => Class::Target,
                        (_, Some(_)) => Class::Portable,
                        (_, None) => Class::Default,
                    };
                    let parts = parts.class(parts.class.max(floor));
                    if self.cycles == before {
                        self.cache.insert(t.clone(), (parts, deps));
                    }
                    return Ok(args.and(parts).class(parts.class));
                }
                if scalar(last).is_some() {
                    return Ok(UNIT);
                }
                match last {
                    "Addr" | "Ptr" | "Owned" => args.class(Class::Target),
                    // The `Option` forms of 12.4 have C pointer layout.
                    "Option"
                        if matches!(targs.as_slice(), [Type::Named(x)]
                        if matches!(x.path.last().map(String::as_str), Some("Ptr" | "Owned"))) =>
                    {
                        args.class(Class::Target)
                    }
                    _ if yan_std::registry::is_capability(last) => args.class(Class::None),
                    _ => handle,
                }
            }
            Type::Tuple(ts) | Type::Union(ts) => {
                let f = self.fold(ts, depth + 1)?;
                f.class(f.class.max(Class::Default))
            }
            Type::Refined { ty, .. } => self.walk(ty, depth + 1)?,
            Type::Fn(_) => UNIT.class(Class::Default),
            Type::Dyn(_) => UNIT.class(Class::None),
        })
    }
}

/// The capability arguments the calls of `b` name, closures in it included.
pub fn cap_args(b: &Block) -> Vec<Name> {
    let mut out: Vec<Name> = Vec::new();
    walk_body(b, &mut |_, n| {
        if let crate::path::Node::Arg(Arg::Cap(name, _)) = n
            && !out.contains(name)
        {
            out.push(name.clone());
        }
    });
    out
}
/// Whether a call in the body (including its closures) names `path`.
pub fn calls(b: &Block, path: &str) -> bool {
    let mut found = false;
    walk_body(b, &mut |_, n| {
        if let crate::path::Node::Call(c) = n {
            found |= c.path.iter().map(String::as_str).eq(path.split('.'));
        }
    });
    found
}

fn walk_body(b: &Block, f: &mut impl FnMut(&[u32], crate::path::Node)) {
    let item = Item {
        attrs: Vec::new(),
        kind: ItemKind::Test(Test {
            path: Vec::new(),
            body: b.clone(),
        }),
        span: Default::default(),
    };
    crate::path::walk(&item, f);
}

#[cfg(test)]
mod selftest {
    use super::*;
    use crate::ast::Named;

    fn named(n: &str, args: Vec<Type>) -> Type {
        Type::Named(Named {
            path: vec![n.into()],
            args: args.into_iter().map(TArg::Type).collect(),
        })
    }

    fn rec(fs: Vec<Type>, repr: Option<Base>) -> Decl {
        Decl {
            params: Vec::new(),
            body: Body::Record(
                fs.into_iter()
                    .enumerate()
                    .map(|(i, t)| (format!("f{i}"), t))
                    .collect(),
            ),
            repr: repr.map(|base| Repr {
                base,
                packed: None,
                align: None,
            }),
        }
    }

    fn decls(n: &str) -> Option<Decl> {
        let u8 = || named("u8", vec![]);
        let ordered = Some(Base::Ordered { tag: None });
        Some(match n {
            "P" => rec(vec![u8(), named("i32", vec![])], ordered),
            "Plain" => rec(vec![u8()], None),
            "C" => rec(
                vec![named("P", vec![]), named("Ptr", vec![u8()])],
                Some(Base::C),
            ),
            "Bad" => rec(vec![named("Plain", vec![])], ordered),
            "Cap" => rec(vec![named("Io", vec![])], ordered),
            "N" => Decl {
                params: Vec::new(),
                body: Body::Newtype(named("P", vec![])),
                repr: None,
            },
            _ => return None,
        })
    }

    fn class(t: Type) -> Class {
        facts(&decls, &t).class
    }

    #[test]
    fn layout_class_folds_over_fields() {
        assert_eq!(class(named("u8", vec![])), Class::Portable);
        assert_eq!(class(named("P", vec![])), Class::Portable);
        assert_eq!(class(named("N", vec![])), Class::Portable);
        assert_eq!(class(named("Plain", vec![])), Class::Default);
        assert_eq!(class(named("C", vec![])), Class::Target);
        assert_eq!(class(named("Bad", vec![])), Class::Default);
        assert_eq!(class(named("Cap", vec![])), Class::None);
        assert_eq!(class(named("Io", vec![])), Class::None);
        assert_eq!(
            class(Type::Tuple(vec![named("u8", vec![])])),
            Class::Default
        );
        assert_eq!(class(named("Str", vec![])), Class::Default);
    }

    #[test]
    fn scalar_sizes_follow_d4() {
        assert_eq!(scalar("bool"), Some((1, 1)));
        assert_eq!(scalar("char"), Some((4, 4)));
        assert_eq!(scalar("u3"), Some((1, 1)));
        assert_eq!(scalar("i24"), Some((4, 4)));
        assert_eq!(scalar("u128"), Some((16, 16)));
        assert_eq!(scalar("Unit"), Some((0, 1)));
        assert_eq!(scalar("Str"), None);
        assert_eq!(scalar("Addr"), None);
    }

    #[test]
    fn repr_round_trips_through_its_attribute() {
        for r in [
            Repr {
                base: Base::Ordered { tag: Some(16) },
                packed: Some(2),
                align: None,
            },
            Repr {
                base: Base::C,
                packed: None,
                align: Some(16),
            },
            Repr {
                base: Base::Bits(8),
                packed: None,
                align: None,
            },
            Repr {
                base: Base::Transparent,
                packed: None,
                align: None,
            },
        ] {
            assert_eq!(Repr::of(&[r.attr()]), Some(r));
        }
    }
}
