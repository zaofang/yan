//! Structural type facts (RFC 0083 D1; #1502 items 4, 9, 10): Send, Sync, Freeze and the layout
//! class of a type, folded once over its declarations. Every site that asks one of these asks
//! here (practice 12); `auto_traits` reads its result.

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ast::{
    Arg, Attr, AttrArg, Block, ConstVal, Conv, Extern, Field, Impl, Item, ItemKind, Literal, Name,
    Named, Rhs, StmtKind, TArg, TParam, Type, XItem,
};
use crate::subst;

/// The variant that `yan-opt` adds to a C enum for a value that none of its variants names
/// (12.3, R1647). Its field `value` is that integer. No program can write the name.
pub const UNNAMED: &str = "<unnamed>";

/// The integer type of a C enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CInt {
    pub bits: u32,
    pub signed: bool,
}

impl CInt {
    /// The type named `i8` to `u64`.
    pub fn of(name: &str) -> Option<CInt> {
        let (sign, bits) = name.split_at_checked(1)?;
        let bits = bits.parse().ok().filter(|b| [8, 16, 32, 64].contains(b))?;
        matches!(sign, "i" | "u").then_some(CInt {
            bits,
            signed: sign == "i",
        })
    }

    pub fn name(self) -> String {
        format!("{}{}", if self.signed { 'i' } else { 'u' }, self.bits)
    }
}

/// The layout a `@layout` attribute fixes (5.2, RFC 0083 D5).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Base {
    /// Declaration order; on a sum, a tag of `tag` bits (the smallest that holds the variants
    /// when `None`), then the variants overlaid.
    Ordered {
        tag: Option<u32>,
    },
    /// What the C compiler gives; the integer `tag` of an enum (12.3), C's `int` when `None`.
    C {
        tag: Option<CInt>,
    },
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
            Base::C { tag: None } => AttrArg {
                name: None,
                value: path("c"),
            },
            Base::C { tag: Some(t) } => call("c", Some("tag"), path(&t.name())),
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
                    "c" => r.base = Base::C { tag: None },
                    "transparent" => r.base = Base::Transparent,
                    _ => return None,
                },
                ConstVal::Call(f, a) => {
                    let v = &a.first()?.value;
                    match f.last()?.as_str() {
                        "ordered" => r.base = Base::Ordered { tag: bits(v) },
                        "c" => {
                            let ConstVal::Path { path, .. } = v else {
                                return None;
                            };
                            let tag = Some(CInt::of(path.last()?)?);
                            r.base = Base::C { tag };
                        }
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

    /// The integer that a value of `body` is in C, when it is a C enum: a `@layout(c)` sum none of
    /// whose variants has a field (12.3).
    pub fn c_enum(&self, body: &Body) -> Option<CInt> {
        let (Base::C { tag }, Body::Sum(vs)) = (self.base, body) else {
            return None;
        };
        let int = CInt {
            bits: 32,
            signed: true,
        };
        let plain = |(n, fs): &(String, Vec<_>)| fs.is_empty() || n == UNNAMED;
        vs.iter().all(plain).then_some(tag.unwrap_or(int))
    }
}

/// A field of a `@layout(bits(uN))` record, whose value is one `uN` in Yan Core. The attribute
/// keeps the fields, `@layout(bits(u16, on: u1, len: i15))`, so the record can still be shown.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitField {
    pub name: Name,
    /// The lowest bit of the field in the `uN`.
    pub offset: u32,
    pub width: u32,
    pub signed: bool,
}

impl BitField {
    /// The field of the packed `word`.
    pub fn of(&self, word: u64) -> i128 {
        let up = 64 - self.width;
        let top = word << (up - self.offset);
        if self.signed {
            ((top as i64) >> up).into()
        } else {
            (top >> up).into()
        }
    }

    /// Adds fields of these names and integer types, lowest first, to the `bits` in `a`.
    pub fn write<'a>(a: &mut Attr, fields: impl Iterator<Item = (&'a str, &'a str)>) {
        if let Some([bits, ..]) = a.args.as_deref_mut()
            && let ConstVal::Call(_, args) = &mut bits.value
        {
            args.extend(fields.map(|(n, t)| AttrArg {
                name: Some(n.into()),
                value: path(t),
            }));
        }
    }

    /// The fields that the `@layout(bits(..))` among `attrs` keeps.
    pub fn read(attrs: &[Attr]) -> Option<Vec<BitField>> {
        let a = attrs.iter().find(|a| a.name == "layout")?;
        let [bits, ..] = a.args.as_deref()? else {
            return None;
        };
        let ConstVal::Call(f, args) = &bits.value else {
            return None;
        };
        if f.last()? != "bits" {
            return None;
        }
        let mut offset = 0;
        let fields = args[1..].iter().map(|x| {
            let ConstVal::Path { path, .. } = &x.value else {
                return None;
            };
            let (sign, width) = path.last()?.split_at_checked(1)?;
            let width = width
                .parse()
                .ok()
                .filter(|w| (1..=64 - offset).contains(w))?;
            let field = BitField {
                name: x.name.clone()?,
                offset,
                width,
                signed: sign == "i",
            };
            offset += width;
            Some(field)
        });
        fields
            .collect::<Option<Vec<_>>>()
            .filter(|fs| !fs.is_empty())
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
    pub claims: Vec<Claim>,
}

impl Decl {
    /// The integer of a C enum ([`Repr::c_enum`]).
    pub fn c_enum(&self) -> Option<CInt> {
        self.repr.as_ref()?.c_enum(&self.body)
    }
}

/// An `unsafe impl Send` or `unsafe impl Sync` for the type, which holds what its parts do not
/// (6.4): of each instance its for-type matches, where the bounds on Send and Sync hold (10.2).
#[derive(Clone, Debug)]
pub struct Claim {
    /// Of Send, else of Sync.
    pub send: bool,
    pub params: Vec<TParam>,
    pub for_ty: Type,
}

impl Claim {
    /// What the impl `i` claims, and of which declaration.
    fn of(i: &Impl) -> Option<(String, Claim)> {
        let ([tr], true, Type::Named(n)) = (i.trait_.path.as_slice(), i.is_unsafe, &i.for_ty)
        else {
            return None;
        };
        let send = match tr.as_str() {
            "Send" => true,
            "Sync" => false,
            _ => return None,
        };
        let claim = Claim {
            send,
            params: i.tparams.clone(),
            for_ty: i.for_ty.clone(),
        };
        Some((n.path.join("."), claim))
    }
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
}

/// The declaration of a user type by name; `None` for a name the caller does not declare (a type
/// parameter, a std type).
pub type Decls<'a> = &'a dyn Fn(&str) -> Option<Decl>;

/// The records, sums and newtypes among `items`, by path, each with what the module's impls claim
/// of it.
pub fn decls(items: &[Item]) -> HashMap<String, Decl> {
    let mut out: HashMap<String, Decl> = items
        .iter()
        .filter_map(|it| decl(&it.attrs, &it.kind))
        .collect();
    for it in items {
        if let ItemKind::Impl(i) = &it.kind
            && let Some((name, claim)) = Claim::of(i)
            && let Some(d) = out.get_mut(&name)
        {
            d.claims.push(claim);
        }
    }
    out
}

/// The function that `yan-opt` makes of the predicates that the arguments of tool `f` must satisfy.
/// It takes them and gives the path of the first false one, after `$`, with what is wrong there.
pub fn tool_check(f: &str) -> String {
    format!("{f}.__arguments")
}

/// The declaration an item makes, with its path, when it is a record, sum or newtype. What the
/// module's impls claim of it is not in it ([`decls`]).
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
                claims: Vec::new(),
            };
            return Some((capability_type(&x.lib), d));
        }
        _ => return None,
    };
    let d = Decl {
        params: params.clone(),
        body,
        repr: Repr::of(attrs),
        claims: Vec::new(),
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

/// The capability trait a `uses` name stands for: a written trait (`uses Kv as cache`) is
/// itself, a binding name is its [`capability_type`] (7.1).
pub fn uses_trait(name: &str) -> String {
    if name.chars().next().is_some_and(char::is_uppercase) {
        name.to_owned()
    } else {
        capability_type(name)
    }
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
    /// It is, holds or addresses a capability, which nothing outside the program may see (D8).
    pub capability: bool,
}

const UNIT: Facts = Facts {
    send: true,
    sync: true,
    freeze: true,
    class: Class::Portable,
    capability: false,
};

impl Facts {
    fn and(self, o: Self) -> Self {
        Facts {
            send: self.send && o.send,
            sync: self.sync && o.sync,
            freeze: self.freeze && o.freeze,
            class: self.class.max(o.class),
            capability: self.capability || o.capability,
        }
    }

    fn of_capability(self) -> Self {
        Facts {
            capability: true,
            ..self.class(Class::None)
        }
    }

    /// The facts of an address of what `self` describes: C's pointer layout, unless it would let
    /// C reach a capability.
    fn address(self) -> Self {
        self.class(match self.capability {
            true => Class::None,
            false => Class::Target,
        })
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

    /// Instantiate one field at a time, charging the template and every replacement before
    /// cloning. Callers charge the type arguments before constructing the substitution environment.
    pub fn instantiate<'t>(
        &mut self,
        field: &'t Type,
        env: &subst::Env,
        depth: usize,
    ) -> Result<Cow<'t, Type>, TraversalLimit> {
        if env.is_empty() {
            return Ok(Cow::Borrowed(field));
        }
        self.key(field, depth)?;
        let mut ty = field.clone();
        subst::ty_checked(&mut ty, env, &mut |_| {}, &mut |replacement| {
            self.key(replacement, depth)
        })?;
        Ok(Cow::Owned(ty))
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
        pushes: 0,
    }
    .walk(t, 0)
}

/// The declarations one fold opened, shared with every fold that reused it, so a query keeps
/// one node per cached declaration rather than a copy of its transitive dependencies.
struct Deps {
    name: String,
    parts: Vec<Rc<Deps>>,
    /// `pushes` when none of these declarations was open; still true while nothing is pushed.
    disjoint: Cell<Option<usize>>,
}

// Chains of cached folds can be far deeper than any one fold, so release them without recursion.
impl Drop for Deps {
    fn drop(&mut self) {
        let mut parts = std::mem::take(&mut self.parts);
        while let Some(part) = parts.pop() {
            if let Ok(mut part) = Rc::try_unwrap(part) {
                parts.append(&mut part.parts);
            }
        }
    }
}

/// One open declaration and the distinct folds it depends on.
struct Open {
    name: String,
    parts: Vec<Rc<Deps>>,
    seen: HashSet<*const Deps>,
}

/// Whether impls claim Send and Sync of a type (6.4).
#[derive(Clone, Copy, Default)]
struct Claimed {
    send: bool,
    sync: bool,
}

impl Claimed {
    /// The facts `f` of a type's arguments and parts, with what is claimed of the type.
    fn over(self, f: Facts) -> Facts {
        Facts {
            send: f.send || self.send,
            sync: f.sync || self.sync,
            ..f
        }
    }
}

/// The std handle types whose facts are fixed by name (6.4), unless a declaration shadows one.
const BUILTIN_HANDLES: [&str; 11] = [
    "Rc",
    "Weak",
    "MutexGuard",
    "Actor",
    "Cell",
    "Mutex",
    "Lazy",
    "Once",
    "Atomic",
    "RwLock",
    "Arc",
];

struct Walk<'a, 'b, 'c> {
    d: Decls<'a>,
    traversal: &'b mut Traversal<'c>,
    open: Vec<Open>,
    // Cached folds include their dependencies so a lookup cannot mask an ancestor cut.
    cache: HashMap<Type, (Facts, Claimed, Rc<Deps>)>,
    cycles: usize,
    pushes: usize,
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

    /// Whether a cached fold stands for a fresh one here: none of the declarations it opened is
    /// open now. A node found disjoint stays so until the next push, so shared nodes are checked
    /// once per push rather than once per path.
    /// The check keeps its own stack: a chain of cached folds can be far deeper than any one fold.
    fn reusable(&mut self, deps: &Rc<Deps>, depth: usize) -> Result<bool, TraversalLimit> {
        let mut stack: Vec<(Rc<Deps>, usize)> = Vec::new();
        let mut next = Some(Rc::clone(deps));
        loop {
            if let Some(node) = next.take()
                && node.disjoint.get() != Some(self.pushes)
            {
                self.traversal.visit(depth)?;
                if self.open.iter().any(|open| open.name == node.name) {
                    return Ok(false);
                }
                stack.push((node, 0));
            }
            let Some((node, i)) = stack.last_mut() else {
                return Ok(true);
            };
            if let Some(part) = node.parts.get(*i) {
                *i += 1;
                next = Some(Rc::clone(part));
            } else {
                node.disjoint.set(Some(self.pushes));
                stack.pop();
            }
        }
    }

    /// Record that the innermost open declaration depends on `deps`, once per distinct fold.
    fn depend(&mut self, deps: &Rc<Deps>) {
        if let Some(open) = self.open.last_mut()
            && open.seen.insert(Rc::as_ptr(deps))
        {
            open.parts.push(Rc::clone(deps));
        }
    }

    fn parts(&mut self, decl: &Decl, args: &[TArg], depth: usize) -> Result<Facts, TraversalLimit> {
        let env = subst::env(&decl.params, args);
        let fold_field = |this: &mut Self, acc: Facts, field: &Type| {
            let field = this.traversal.instantiate(field, &env, depth)?;
            Ok(acc.and(this.walk(&field, depth)?))
        };
        match &decl.body {
            Body::Record(fields) => fields
                .iter()
                .try_fold(UNIT, |acc, (_, field)| fold_field(self, acc, field)),
            Body::Sum(variants) => variants.iter().try_fold(UNIT, |acc, (_, fields)| {
                self.traversal.visit(depth)?;
                fields
                    .iter()
                    .try_fold(acc, |acc, (_, field)| fold_field(self, acc, field))
            }),
            Body::Newtype(field) => fold_field(self, UNIT, field),
            Body::Capability { .. } => Ok(UNIT),
        }
    }

    /// What the impls of `decl` claim of its instance `t`.
    fn claimed(&mut self, decl: &Decl, t: &Type, depth: usize) -> Result<Claimed, TraversalLimit> {
        let mut out = Claimed::default();
        for c in &decl.claims {
            let mut env = subst::Env::new();
            let mut holds = subst::matches(&c.for_ty, t, &c.params, &mut env);
            for p in &c.params {
                let Some(TArg::Type(a)) = env.get(&p.name) else {
                    continue;
                };
                for b in &p.bounds {
                    holds = holds
                        && match b.path.as_slice() {
                            [b] if b == "Send" => self.walk(a, depth)?.send,
                            [b] if b == "Sync" => self.walk(a, depth)?.sync,
                            _ => true,
                        };
                }
            }
            out.send |= holds && c.send;
            out.sync |= holds && !c.send;
        }
        Ok(out)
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
                let mut last = n.path.last().map(String::as_str).unwrap_or_default();
                // a declared type is never a builtin of the same name
                if BUILTIN_HANDLES.contains(&last) && (self.d)(&n.path.join(".")).is_some() {
                    last = "";
                }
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
                    // Each of these holds a `RawCell`, so none is Freeze (6.4).
                    "Cell" => {
                        return Ok(Facts {
                            sync: false,
                            freeze: false,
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
                    // A `Lazy` runs its one initializer once and every reader waits for it, so its
                    // cell is not observable state (R1323).
                    "Lazy" => {
                        return Ok(Facts {
                            sync: args.send,
                            ..handle
                        });
                    }
                    "Once" => {
                        return Ok(Facts {
                            sync: args.send,
                            freeze: false,
                            ..handle
                        });
                    }
                    "Atomic" | "RwLock" => {
                        return Ok(Facts {
                            freeze: false,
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
                if self.open.iter().any(|open| open.name == name) {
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
                            ..args.of_capability()
                        });
                    }
                    return Ok(args);
                }
                self.traversal.key(t, depth)?;
                if let Some((parts, claimed, deps)) = self.cache.get(t).cloned()
                    && self.reusable(&deps, depth)?
                {
                    self.depend(&deps);
                    return Ok(claimed.over(args.and(parts).class(parts.class)));
                }
                if let Some(decl) = (self.d)(&name) {
                    if let Body::Capability { thread_affine } = decl.body {
                        return Ok(Facts {
                            send: args.send && !thread_affine,
                            sync: args.sync && !thread_affine,
                            ..args.of_capability()
                        });
                    }
                    let before = self.cycles;
                    self.pushes += 1;
                    self.open.push(Open {
                        name,
                        parts: Vec::new(),
                        seen: HashSet::new(),
                    });
                    let parts = self.parts(&decl, &n.args, depth + 1)?;
                    let claimed = self.claimed(&decl, t, depth + 1)?;
                    let Open {
                        name,
                        parts: children,
                        ..
                    } = self.open.pop().expect("the declaration is open");
                    let clean = self.cycles == before;
                    // A clean fold met no open declaration, so it is disjoint from what is open now.
                    let deps = Rc::new(Deps {
                        name,
                        parts: children,
                        disjoint: Cell::new(clean.then_some(self.pushes)),
                    });
                    self.depend(&deps);
                    let floor = match (&decl.body, decl.repr.map(|r| r.base)) {
                        (Body::Newtype(_), _) => Class::Portable,
                        (_, Some(Base::C { .. })) => Class::Target,
                        (_, Some(_)) => Class::Portable,
                        (_, None) => Class::Default,
                    };
                    let parts = parts.class(parts.class.max(floor));
                    if clean {
                        self.cache.insert(t.clone(), (parts, claimed, deps));
                    }
                    return Ok(claimed.over(args.and(parts).class(parts.class)));
                }
                if scalar(last).is_some() {
                    return Ok(UNIT);
                }
                match last {
                    "Addr" => args.address(),
                    // What a pointer reaches, another task may be writing (6.4).
                    "Ptr" | "Owned" => Facts {
                        send: false,
                        sync: false,
                        ..args.address()
                    },
                    // `set` writes the target through a `let` reference, as through a pointer (4.7).
                    "Ref" => Facts {
                        send: false,
                        sync: false,
                        ..handle
                    },
                    // Nothing keeps two tasks from writing it at once (6.4).
                    "RawCell" => Facts {
                        sync: false,
                        freeze: false,
                        ..handle
                    },
                    // Its allocations are not synchronized (5.5, R1287).
                    "Arena" => Facts {
                        sync: false,
                        ..handle
                    },
                    // The `Option` forms of 12.4 have C pointer layout.
                    "Option"
                        if matches!(targs.as_slice(), [Type::Named(x)]
                        if matches!(x.path.last().map(String::as_str), Some("Ptr" | "Owned"))) =>
                    {
                        args.address()
                    }
                    _ if yan_std::registry::is_capability(last) => args.of_capability(),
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
    crate::path::walk_body(b, &mut |_, n| {
        if let crate::path::Node::Arg(Arg::Cap(name, _)) = n
            && !out.contains(name)
        {
            out.push(name.clone());
        }
    });
    out
}

/// The names that closures of `b`, at any depth, capture by reference (4.6).
pub fn by_ref_captures(b: &Block) -> HashSet<Name> {
    let mut out = HashSet::new();
    crate::path::walk_body(b, &mut |_, n| {
        if let crate::path::Node::Stmt(s) = n
            && let StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) =
                &s.kind
            && let Rhs::Closure(c) = rhs
        {
            let by_ref = c.captures.iter().filter(|(conv, ..)| *conv == Conv::Inout);
            out.extend(by_ref.map(|(_, n, _)| n.clone()));
        }
    });
    out
}

/// The `Owned[T, free]` types of the results of `x`'s functions, each with the path of `free`
/// (12.5): itself or under an `Option`.
pub fn owned(x: &Extern) -> impl Iterator<Item = (&Type, String)> {
    x.items.iter().filter_map(|i| match i {
        XItem::Fn { ret, .. } => owned_type(ret),
        _ => None,
    })
}

/// `t` when it is an `Owned[T, free]`, or what it is an `Option` of, and the path of `free`.
pub fn owned_type(t: &Type) -> Option<(&Type, String)> {
    let Type::Named(n) = t else { return None };
    match (n.path.last()?.as_str(), n.args.as_slice()) {
        ("Owned", [_, TArg::Type(Type::Named(f))]) => Some((t, f.path.join("."))),
        ("Option", [TArg::Type(t)]) => owned_type(t),
        _ => None,
    }
}

/// Whether a call in the body (including its closures) names `path`.
pub fn calls(b: &Block, path: &str) -> bool {
    let mut found = false;
    crate::path::walk_body(b, &mut |_, n| {
        if let crate::path::Node::Call(c) = n {
            found |= c.path.iter().map(String::as_str).eq(path.split('.'));
        }
    });
    found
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
            claims: Vec::new(),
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
                Some(Base::C { tag: None }),
            ),
            "Bad" => rec(vec![named("Plain", vec![])], ordered),
            "Cap" => rec(vec![named("Io", vec![])], ordered),
            "N" => Decl {
                params: Vec::new(),
                body: Body::Newtype(named("P", vec![])),
                repr: None,
                claims: Vec::new(),
            },
            _ => return None,
        })
    }

    fn class(t: Type) -> Class {
        facts(&decls, &t).class
    }

    #[test]
    fn bounded_facts_charge_substitution_even_inside_function_leaves() {
        use crate::ast::{Conv, FnType, Kind};
        let d = |name: &str| {
            (name == "R").then(|| {
                let mut decl = rec(vec![named("T", vec![]); 8], None);
                decl.params.push(TParam {
                    comptime: false,
                    name: "T".into(),
                    kind: Kind::Type,
                    bounds: vec![],
                });
                decl
            })
        };
        let arg = Type::Fn(FnType {
            par: false,
            once: false,
            params: vec![(Conv::Let, named("u8", vec![])); 16],
            ret: Box::new(named("Unit", vec![])),
            uses: None,
            fail: None,
        });
        let t = named("R", vec![arg]);
        let mut budget = Traversal {
            remaining: Some(96),
            cancelled: &|| false,
        };
        assert_eq!(facts_with(&d, &t, &mut budget), Err(TraversalLimit));
        assert_eq!(
            facts_with(&d, &t, &mut Traversal::bounded(&|| false)),
            Ok(facts(&d, &t))
        );
    }

    #[test]
    fn shared_declarations_are_folded_once() {
        // `D0 { u8 }`, `Di { D(i-1), D(i-1) }`: 2^30 paths, 31 declarations.
        let body_reads = std::cell::Cell::new(0);
        let declarations = |n: &str| {
            let i: usize = n.strip_prefix('D')?.parse().ok()?;
            body_reads.set(body_reads.get() + 1);
            let field = match i {
                0 => named("u8", vec![]),
                _ => named(&format!("D{}", i - 1), vec![]),
            };
            Some(rec(vec![field; 2], None))
        };
        let t = named("D30", vec![]);
        let result = facts(&declarations, &t);
        assert_eq!(body_reads.replace(0), 31);
        assert_eq!(
            facts_with(&declarations, &t, &mut Traversal::bounded(&|| false)),
            Ok(result)
        );
        assert_eq!(body_reads.get(), 31);
    }

    #[test]
    fn repeated_fields_record_one_dependency() {
        let declarations = |n: &str| match n {
            "Leaf" => Some(rec(vec![named("u8", vec![])], None)),
            "Wide" => Some(rec(vec![named("Leaf", vec![]); 1_000], None)),
            _ => None,
        };
        let mut traversal = Traversal::bounded(&|| false);
        let mut walk = Walk {
            d: &declarations,
            traversal: &mut traversal,
            open: Vec::new(),
            cache: HashMap::new(),
            cycles: 0,
            pushes: 0,
        };
        let wide = named("Wide", vec![]);
        walk.walk(&wide, 0).expect("within budget");
        assert_eq!(walk.cache[&wide].2.parts.len(), 1);
    }

    #[test]
    fn a_deep_chain_of_cached_folds_is_checked_and_released_without_recursion() {
        let mut deps = Rc::new(Deps {
            name: "C0".into(),
            parts: Vec::new(),
            disjoint: Cell::new(None),
        });
        for i in 1..1_000_000 {
            deps = Rc::new(Deps {
                name: format!("C{i}"),
                parts: vec![deps],
                disjoint: Cell::new(None),
            });
        }
        let declarations = |_: &str| None;
        let mut traversal = Traversal {
            remaining: None,
            cancelled: &|| false,
        };
        let mut walk = Walk {
            d: &declarations,
            traversal: &mut traversal,
            open: Vec::new(),
            cache: HashMap::new(),
            cycles: 0,
            pushes: 1,
        };
        assert_eq!(walk.reusable(&deps, 0), Ok(true));
        drop(deps);
    }

    #[test]
    fn a_reused_fold_does_not_mask_an_open_declaration() {
        let wrap_reads = std::cell::Cell::new(0);
        let declarations = |n: &str| match n {
            "Box2" => {
                let mut decl = rec(vec![named("T", vec![])], None);
                decl.params.push(TParam {
                    comptime: false,
                    name: "T".into(),
                    kind: crate::ast::Kind::Type,
                    bounds: vec![],
                });
                Some(decl)
            }
            "Wrap" => {
                wrap_reads.set(wrap_reads.get() + 1);
                Some(rec(vec![named("Box2", vec![named("u8", vec![])])], None))
            }
            "First" => Some(rec(
                vec![
                    named("Wrap", vec![]),
                    named("Box2", vec![named("Wrap", vec![])]),
                ],
                None,
            )),
            "Last" => Some(rec(
                vec![
                    named("Box2", vec![named("Wrap", vec![])]),
                    named("Wrap", vec![]),
                ],
                None,
            )),
            _ => None,
        };
        // `Wrap` reaches `Box2`, so its cached fold cannot stand in while `Box2<Wrap>` is open.
        let first = facts(&declarations, &named("First", vec![]));
        assert_eq!(wrap_reads.replace(0), 2);
        assert_eq!(facts(&declarations, &named("Last", vec![])), first);
        assert_eq!(wrap_reads.get(), 2);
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
        for cap in ["Cap", "Io"] {
            let ptr = named("Ptr", vec![named(cap, vec![])]);
            assert_eq!(class(ptr.clone()), Class::None);
            assert_eq!(class(named("Option", vec![ptr])), Class::None);
        }
        let bad = named("Ptr", vec![named("Bad", vec![])]);
        assert_eq!(class(bad), Class::Target);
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
                base: Base::C { tag: None },
                packed: None,
                align: Some(16),
            },
            Repr {
                base: Base::C {
                    tag: CInt::of("i8"),
                },
                packed: None,
                align: None,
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

    #[test]
    fn a_c_enum_is_a_c_sum_without_fields() {
        let int = |attr: &str, body: &str| {
            let src = format!("module t\n\n@layout({attr})\nsum S {{ {body} }}\n");
            let (m, d) = crate::parse("t.yir", &src);
            let m = m.unwrap_or_else(|| panic!("{d:?}"));
            super::decls(&m.items)["S"].c_enum().map(CInt::name)
        };
        assert_eq!(int("c", "A, B").as_deref(), Some("i32"));
        assert_eq!(int("c(tag = u8)", "A, B").as_deref(), Some("u8"));
        assert_eq!(int("c", "A { x: u8 }, B"), None);
        assert_eq!(int("ordered", "A, B"), None);
    }

    /// `unsafe impl` claims one trait of the instances its bounds hold for (6.4, 10.2).
    #[test]
    fn a_claim_holds_where_its_bounds_do() {
        let (m, d) = crate::parse(
            "t.yir",
            "module t

record P { p: Ptr[i64] }

unsafe impl Sync for P {}

record Cellar[T: Type] { v: T, p: Ptr[T], next: Option[Cellar[T]] }

unsafe impl[T: Type is Send] Send for Cellar[T] {}

record Fixed[T: Type] { p: Ptr[T] }

unsafe impl Send for Fixed[i64] {}
",
        );
        assert!(d.is_empty(), "{d:?}");
        let ds = super::decls(&m.expect("parses").items);
        let of = |t: &str| {
            let t = crate::parse_type(t).expect("a type");
            let f = facts(&|n| ds.get(n).cloned(), &t);
            (f.send, f.sync)
        };
        assert_eq!(of("P"), (false, true));
        assert_eq!(of("Cellar[i64]"), (true, false));
        assert_eq!(of("Cellar[Rc[i64]]"), (false, false));
        assert_eq!(of("Cellar[P]"), (false, false));
        assert_eq!(of("List[Cellar[i64]]"), (true, false));
        assert_eq!(of("Fixed[i64]"), (true, false));
        assert_eq!(of("Fixed[bool]"), (false, false));
    }
}
