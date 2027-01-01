//! The derived `Arbitrary` of every type (R301) as Yan Core. For each type a property test
//! draws, [`derive`] writes a function that builds a value of it from the test's choice sequence,
//! read through one host primitive, `prop_choice(kind, bound)` ([`CHOICE`], [`kind`]). The host
//! keeps the sequence (prefix, random stream, the record of draws and bounds); everything that
//! turns choices into values is here, so a choice sequence means the same arguments on every
//! engine that runs these functions (#4092).
//!
//! Smaller choices give simpler values, so shrinking a sequence reaches zero, `False`, empty and
//! the first variant (the Hypothesis model; MacIver and Donaldson, ECOOP 2020).

mod ranges;

use std::collections::HashMap;
use std::fmt::Write as _;

use crate::ast::{self, Call, ConstVal, Field, Item, ItemKind, Module, Path, TArg, TParam, Type};
use crate::path::Node;

/// The intrinsic every generator reads its choices through: `prop_choice(kind, bound)`, a `u64`.
pub const CHOICE: &str = "prop_choice";

/// The attribute of a test that names the function that draws each argument whose parameter has
/// a default: `@draws(k = f)`. A function it names takes nothing and returns the argument.
pub const DRAWS: &str = "draws";

/// The name of the function the elaborator makes for the default of parameter `p` of the test
/// `test`.
pub fn draw_name(test: &str, p: &str) -> String {
    format!("{test}._yan_{p}")
}

/// Whether the function `name` is one of those ([`draw_name`]), which is no test itself.
pub fn is_draw(name: &str) -> bool {
    (name.rsplit_once('.')).is_some_and(|(_, last)| last.starts_with("_yan_"))
}

/// The first argument of [`CHOICE`].
pub mod kind {
    /// A choice in `[0, bound]`, uniform when fresh.
    pub const UNIFORM: u64 = 0;
    /// A choice in `[0, bound]` that, when fresh, is `bound` one time in sixteen and otherwise
    /// has a bit width uniform up to that of `bound`, so small and extreme magnitudes both come
    /// up.
    pub const BIASED: u64 = 1;
    /// A character's choice in `[0, bound]`, `bound` being `ASCII.len() + SCALARS`: when fresh,
    /// an index into [`super::ASCII`] seven times in eight, otherwise past it by a scalar value.
    pub const CHAR: u64 = 2;
    /// No choice: one step of the run's budget, charged for each value and each collection
    /// element drawn. Returns 0.
    pub const STEP: u64 = 3;
    /// No choice: the generator reached a type with none; `bound` indexes
    /// [`super::Arbitrary::missing`]. Does not return.
    pub const MISSING: u64 = 4;
    /// No choice: no value drawn satisfies its refined type's predicate, so the case is
    /// discarded. Returns 0.
    pub const REFUSED: u64 = 5;
}

/// Nesting below which a sum still picks recursive variants and collections still grow fast.
pub const MAX_DEPTH: i64 = 4;
/// The most elements a collection draws.
pub const MAX_LEN: i64 = 32;
/// How many values are drawn for a refined type before the case is given up.
pub const MAX_TRIES: i64 = 100;
/// Printable ASCII in the order a shrunk character should prefer.
pub const ASCII: &[u8] = b"a0bcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ123456789 \
    !\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~\n\t\0";
/// A character choice past [`ASCII`] is that many plus a scalar value up to this one.
pub const SCALARS: u64 = 0x10_FFFF;
/// The deepest type a generator is written for. Yan Core text nests at most 32 deep, blocks
/// included, and a generator writes its type inside a few blocks and one more type. Only a sum
/// that nests itself at ever larger type arguments (`Nest[List[T]]` inside `Nest[T]`) has no
/// deepest type, and it stops here.
const MAX_NESTING: usize = 24;

/// The generators of one property test's parameters.
pub struct Arbitrary {
    /// The record and sum items of the test's module and the generator functions; each takes
    /// `depth: i64` and returns a value of its type.
    pub module: Module,
    /// The function that draws each value parameter, in order, called with depth 0.
    pub params: Vec<String>,
    /// What [`kind::MISSING`] reports, by its bound: `no generator for `T` yet`.
    pub missing: Vec<String>,
    /// The std types the generators name that the test's module need not declare: a draw of a
    /// character fails over a surrogate with [`CHAR_ERROR`]. An engine with a layout for every
    /// type takes their declarations from the std (`yan_elab::std_types`).
    pub std_types: Vec<&'static str>,
    /// The function that stands for `gen.any[T]()`, by `T`: [`derived_calls`] calls it instead.
    pub any: Vec<(Type, String)>,
    /// Whether a generator runs code of the module, which holds it then: a parameter's default or
    /// the predicate of a refined type. What only draws derived values needs no pass over it.
    pub code: bool,
}

/// The failure of `std.prelude.chr`, which the draw of a character reads.
pub const CHAR_ERROR: &str = "EncodingError";

/// What draws a value parameter: the generator derived for its type, or the function that the
/// test's [`DRAWS`] names.
pub enum Param<'a> {
    Derived(&'a Type),
    Drawn(&'a Type, &'a Path),
}

/// The value parameters of the test `it`, in order.
pub fn params(it: &Item) -> Vec<Param<'_>> {
    let ItemKind::Fn(def) = &it.kind else {
        return Vec::new();
    };
    let draws = (it.attrs.iter().find(|a| a.name == DRAWS)).and_then(|a| a.args.as_deref());
    let drawn = |name: &str| {
        draws.into_iter().flatten().find_map(|a| match &a.value {
            ConstVal::Path { path, .. } if a.name.as_deref() == Some(name) => Some(path),
            _ => None,
        })
    };
    (def.params.iter())
        .filter_map(|p| match p {
            ast::Param::Value { name, ty, .. } => Some(match drawn(name) {
                Some(f) => Param::Drawn(ty, f),
                None => Param::Derived(ty),
            }),
            ast::Param::Cap { .. } => None,
        })
        .collect()
}

/// The generators of the value parameters `params`, whose records and sums `m` declares. `Err`
/// when the emitted Core does not parse, which is a bug here.
pub fn derive(m: &Module, params: &[Param]) -> Result<Arbitrary, String> {
    let (mut e, names) = write(m, params);
    if let Some(t) = e.too_deep {
        return Err(format!(
            "no generator for `{}` yet: its type nests deeper than {MAX_NESTING}",
            crate::type_text(&t)
        ));
    }
    let mut std_types = Vec::new();
    if e.char_fn {
        e.char_raw();
        std_types.push(CHAR_ERROR);
    }
    for (name, int, range) in std::mem::take(&mut e.ints) {
        e.int_raw(&name, &int, range);
    }
    let (parsed, diags) = crate::parse("arbitrary.yir", &format!("module arbitrary\n{}", e.out));
    let parsed = match parsed {
        Some(p) if diags.is_empty() => p,
        _ => return Err(format!("the derived generators do not parse: {diags:?}")),
    };
    let mut items: Vec<_> = m
        .items
        .iter()
        .filter(|i| match i.kind {
            ItemKind::Record(_) | ItemKind::Sum(_) => true,
            // What a default or the predicate of a refined type may call.
            ItemKind::Fn(_) | ItemKind::Impl(_) | ItemKind::Trait(_) | ItemKind::Const(_) => e.code,
            _ => false,
        })
        .cloned()
        .collect();
    derived_calls(&mut items, &e.any);
    items.extend(parsed.items);
    Ok(Arbitrary {
        any: e.any,
        code: e.code,
        module: Module {
            header: Vec::new(),
            path: m.path.clone(),
            items,
        },
        params: names,
        missing: e.missing,
        std_types,
    })
}

/// `gen.any[T]()`'s `T`, when `c` is such a call.
fn any_of(c: &Call) -> Option<&Type> {
    match (c.path.as_slice(), c.targs.as_slice()) {
        ([g, any], [TArg::Type(t)]) if g == "gen" && any == "any" => Some(t),
        _ => None,
    }
}

/// Calls the derived generator `any` has for each `gen.any[T]()` in `items`.
pub fn derived_calls(items: &mut [Item], any: &[(Type, String)]) {
    if any.is_empty() {
        return;
    }
    for it in items {
        crate::path::calls_mut(it, &mut |c| {
            let f = any_of(c).and_then(|t| any.iter().find(|(a, _)| a == t));
            if let Some((_, f)) = f {
                c.path = vec![f.as_str().into()];
                c.targs.clear();
            }
        });
    }
}

/// The value functions of `params` and every type inside them, and their names; stops at the
/// first type past [`MAX_NESTING`].
fn write<'m>(m: &'m Module, params: &[Param]) -> (Emit<'m>, Vec<String>) {
    let mut e = Emit {
        m,
        p: prefix(m),
        fns: HashMap::new(),
        todo: Vec::new(),
        ints: Vec::new(),
        char_fn: false,
        code: false,
        any: Vec::new(),
        ranged: 0,
        missing: Vec::new(),
        too_deep: None,
        out: String::new(),
    };
    let names = (params.iter().enumerate())
        .map(|(k, p)| match p {
            Param::Derived(t) => e.value_fn(t),
            Param::Drawn(t, f) => e.drawn(k, t, f),
        })
        .collect();
    if e.code {
        let mut of = Vec::new();
        for it in &m.items {
            crate::path::walk(it, &mut |_, n| {
                if let Node::Call(c) = n
                    && let Some(t) = any_of(c)
                    && !of.contains(t)
                {
                    of.push(t.clone());
                }
            });
        }
        for t in of {
            e.any(t);
        }
    }
    // A type past the nesting limit fails the whole derive, so nothing queued is written after
    // it: a sum that nests itself at larger arguments queues more types at every level.
    while e.too_deep.is_none()
        && let Some((t, name)) = e.todo.pop()
    {
        e.value(&t, &name);
    }
    (e, names)
}

/// A name prefix no item of `m` starts with.
fn prefix(m: &Module) -> String {
    let mut p = String::from("arb_");
    while m
        .items
        .iter()
        .filter_map(item_name)
        .any(|n| n.starts_with(&p))
    {
        p.push('_');
    }
    p
}

fn item_name(i: &crate::ast::Item) -> Option<&str> {
    match &i.kind {
        ItemKind::Fn(d) | ItemKind::Gen(d) => d.path.first(),
        ItemKind::Record(r) => r.path.first(),
        ItemKind::Sum(s) => s.path.first(),
        ItemKind::Newtype(n) => n.path.first(),
        ItemKind::Trait(t) => t.path.first(),
        ItemKind::Const(c) => c.path.first(),
        _ => None,
    }
    .map(String::as_str)
}

/// How deep `t` nests: 1 for a type with no type inside it.
fn nesting(t: &Type) -> usize {
    let most = |ts: &mut dyn Iterator<Item = &Type>| ts.map(nesting).max().unwrap_or(0);
    let args = |n: &crate::ast::Named| {
        most(&mut n.args.iter().filter_map(|a| match a {
            TArg::Type(t) => Some(t),
            TArg::Nat(_) => None,
        }))
    };
    1 + match t {
        Type::Named(n) | Type::Dyn(n) => args(n),
        Type::Tuple(ts) | Type::Union(ts) => most(&mut ts.iter()),
        Type::Fn(f) => most(&mut f.params.iter().map(|(_, t)| t).chain([&*f.ret])),
        Type::Refined { ty, .. } => nesting(ty),
    }
}

/// Whether `t` names the type at `path` anywhere inside it.
fn mentions(t: &Type, path: &[String]) -> bool {
    match t {
        Type::Named(n) => {
            n.path == path
                || n.args
                    .iter()
                    .any(|a| matches!(a, TArg::Type(t) if mentions(t, path)))
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| mentions(t, path)),
        Type::Refined { ty, .. } => mentions(ty, path),
        Type::Dyn(_) | Type::Fn(_) => false,
    }
}

struct Emit<'m> {
    m: &'m Module,
    p: String,
    /// The value function of each type met so far.
    fns: HashMap<Type, String>,
    todo: Vec<(Type, String)>,
    /// The stepless draw functions of integers that are wanted: each one's name, its type and
    /// the range it draws from.
    ints: Vec<(String, String, (i128, i128))>,
    char_fn: bool,
    /// Whether a generator runs code of the module: a parameter's default or the predicate of a
    /// refined type.
    code: bool,
    any: Vec<(Type, String)>,
    /// The functions [`Emit::ranged`] has made.
    ranged: usize,
    missing: Vec<String>,
    /// The first type met that nests deeper than [`MAX_NESTING`].
    too_deep: Option<Type>,
    out: String,
}

/// One function body being written: its lines and next temporary.
#[derive(Default)]
struct Body {
    lines: String,
    n: usize,
}

impl Body {
    fn tmp(&mut self) -> String {
        self.n += 1;
        format!("_g{}", self.n)
    }

    fn line(&mut self, s: impl AsRef<str>) {
        self.lines.push_str("    ");
        self.lines.push_str(s.as_ref());
        self.lines.push('\n');
    }

    /// `let x: ty = rhs`, returning `x`.
    fn let_(&mut self, ty: &str, rhs: impl AsRef<str>) -> String {
        let x = self.tmp();
        self.line(format!("let {x}: {ty} = {}", rhs.as_ref()));
        x
    }

    /// A choice of `kind` in `[0, bound]`, `bound` an atom.
    fn choice(&mut self, kind: u64, bound: impl std::fmt::Display) -> String {
        self.let_("u64", format!("{CHOICE}(let {kind}, let {bound})"))
    }

    fn step(&mut self) {
        self.choice(kind::STEP, 0);
    }
}

/// `t` as a generator writes it: a refined type as its base, which its values are drawn at.
fn ty(t: &Type) -> String {
    match t {
        Type::Refined { ty: base, .. } => ty(base),
        t => crate::type_text(t),
    }
}

impl Emit<'_> {
    /// The name of the function that draws a `t`, queued for writing if new.
    fn value_fn(&mut self, t: &Type) -> String {
        if let Some(f) = self.fns.get(t) {
            return f.clone();
        }
        if nesting(t) > MAX_NESTING {
            self.too_deep.get_or_insert_with(|| t.clone());
            return String::new();
        }
        let f = format!("{}{}", self.p, self.fns.len());
        self.fns.insert(t.clone(), f.clone());
        self.todo.push((t.clone(), f.clone()));
        f
    }

    /// The stepless function that draws an integer of type `int`.
    fn int_fn(&mut self, int: &str) -> String {
        let all = crate::intrinsics::int_range(int).expect("an integer type");
        self.int_in(format!("{}int_{int}", self.p), int, all)
    }

    /// The stepless function `name`, which draws an integer of type `int` inside `range`.
    fn int_in(&mut self, name: String, int: &str, range: (i128, i128)) -> String {
        if !self.ints.iter().any(|(n, ..)| *n == name) {
            self.ints.push((name.clone(), int.to_owned(), range));
        }
        name
    }

    fn char_name(&mut self) -> String {
        self.char_fn = true;
        format!("{}char", self.p)
    }

    fn func(&mut self, name: &str, params: &str, ret: &str, b: Body) {
        let _ = writeln!(self.out, "fn {name}({params}) -> {ret} {{\n{}}}", b.lines);
    }

    /// Ends `b` where the type `t` has no generator.
    fn missing(&mut self, b: &mut Body, t: &Type) {
        let k = self.missing.len();
        self.missing
            .push(format!("no generator for `{}` yet", crate::type_text(t)));
        b.choice(kind::MISSING, k);
        b.line("unreachable");
    }

    /// The function `name` that draws a `t` at nesting `depth`: one step, then the value.
    fn value(&mut self, t: &Type, name: &str) {
        let mut b = Body::default();
        let tt = ty(t);
        b.step();
        let Type::Named(n) = t else {
            match t {
                Type::Tuple(ts) => {
                    let d1 = deeper(&mut b);
                    let xs: Vec<String> = ts
                        .iter()
                        .map(|t| {
                            let f = self.value_fn(t);
                            b.let_(&ty(t), format!("{f}(let {d1})"))
                        })
                        .collect();
                    let r = b.let_(&tt, format!("({})", xs.join(", ")));
                    b.line(format!("ret {r}"));
                }
                Type::Refined {
                    name: value,
                    ty: base,
                    pred,
                } => self.refined(&mut b, value, base, pred),
                _ => self.missing(&mut b, t),
            }
            return self.func(name, "let depth: i64", &tt, b);
        };
        let args: Vec<Option<&Type>> = n
            .args
            .iter()
            .map(|a| match a {
                TArg::Type(t) => Some(t),
                TArg::Nat(_) => None,
            })
            .collect();
        // The `k`th type argument, or `None` when the type lacks it.
        let arg = |k: usize| args.get(k).copied().flatten();
        let path = n.path.join(".");
        if crate::intrinsics::int_range(&path).is_some() {
            let f = self.int_fn(&path);
            let r = b.let_(&tt, format!("{f}()"));
            b.line(format!("ret {r}"));
            return self.func(name, "let depth: i64", &tt, b);
        }
        // A literal-sized `Array` is its row-major list of exactly the product of its sizes
        // (11.2, RFC 0206 D3): shrinking lowers the elements, never the length.
        if let Some((dims, e)) = crate::array::literal(n) {
            let (f, et) = (self.value_fn(e), ty(e));
            let xs = b.tmp();
            b.line(format!("var {xs}: List[{et}] = std.list.new[{et}]()"));
            exactly(&mut b, dims.iter().product(), |b, d| {
                let x = b.let_(&et, format!("{f}(let {d})"));
                b.line(format!("std.list.append[{et}](inout {xs}, sink {x})"));
            });
            b.line(format!("ret {xs}"));
            return self.func(name, "let depth: i64", &tt, b);
        }
        match (path.as_str(), arg(0), arg(1)) {
            ("Unit", ..) => b.line("ret ()"),
            ("bool", ..) => {
                let c = b.choice(kind::UNIFORM, 1);
                let r = b.let_("bool", format!("eq_u64(let {c}, let 1)"));
                b.line(format!("ret {r}"));
            }
            ("f64", ..) => {
                let r = float(&mut b, false);
                b.line(format!("ret {r}"));
            }
            ("f32", ..) => {
                let r = float(&mut b, true);
                b.line(format!("ret {r}"));
            }
            ("u128", ..) => {
                let r = magnitude(&mut b, u128::MAX);
                b.line(format!("ret {r}"));
            }
            ("char", ..) => {
                let f = self.char_name();
                let r = b.let_("char", format!("{f}()"));
                b.line(format!("ret {r}"));
            }
            ("Str", ..) => {
                let f = self.char_name();
                let s = b.tmp();
                b.line(format!("var {s}: Str = \"\""));
                elems(&mut b, |b, _| {
                    let c = b.let_("char", format!("{f}()"));
                    let t = b.let_("Str", format!("std.fmt.show[char](let {c})"));
                    b.line(format!("{s} = std.text.concat(let {s}, let {t})"));
                });
                b.line(format!("ret {s}"));
            }
            ("Bytes", ..) => {
                let f = self.int_fn("u8");
                let xs = b.tmp();
                b.line(format!("var {xs}: List[u8] = std.list.new[u8]()"));
                elems(&mut b, |b, _| {
                    let x = b.let_("u8", format!("{f}()"));
                    b.line(format!("std.list.append[u8](inout {xs}, sink {x})"));
                });
                let r = b.let_("Bytes", format!("std.encoding.from_list(let {xs})"));
                b.line(format!("ret {r}"));
            }
            ("List" | "Deque" | "Heap" | "SortedSet", Some(e), _) => {
                let (f, et) = (self.value_fn(e), ty(e));
                let xs = b.tmp();
                b.line(format!("var {xs}: List[{et}] = std.list.new[{et}]()"));
                elems(&mut b, |b, d| {
                    let x = b.let_(&et, format!("{f}(let {d})"));
                    b.line(format!("std.list.append[{et}](inout {xs}, sink {x})"));
                });
                let r = match path.as_str() {
                    "List" => xs,
                    "Deque" => b.let_(&tt, format!("std.prelude.deque[{et}](sink {xs})")),
                    "Heap" => b.let_(&tt, format!("std.prelude.heap[{et}](sink {xs})")),
                    _ => b.let_(&tt, format!("std.prelude.sorted_set[{et}](sink {xs})")),
                };
                b.line(format!("ret {r}"));
            }
            ("Set", Some(e), _) => {
                let (f, et) = (self.value_fn(e), ty(e));
                let s = b.tmp();
                b.line(format!("var {s}: {tt} = std.set.new[{et}]()"));
                elems(&mut b, |b, d| {
                    let x = b.let_(&et, format!("{f}(let {d})"));
                    b.line(format!("std.set.add[{et}](inout {s}, sink {x})"));
                });
                b.line(format!("ret {s}"));
            }
            ("Map" | "SortedMap", Some(k), Some(v)) => {
                let (fk, kt) = (self.value_fn(k), ty(k));
                let (fv, vt) = (self.value_fn(v), ty(v));
                let d = b.tmp();
                let sorted = path == "SortedMap";
                let new = if sorted {
                    "std.prelude.sorted_dict"
                } else {
                    "std.dict.new"
                };
                b.line(format!("var {d}: {tt} = {new}[{kt}, {vt}]()"));
                elems(&mut b, |b, dd| {
                    let x = b.let_(&kt, format!("{fk}(let {dd})"));
                    let y = b.let_(&vt, format!("{fv}(let {dd})"));
                    if sorted {
                        // A key drawn again keeps its first value, as a stable sort and dedup do.
                        b.let_(
                            &vt,
                            format!(
                                "std.collections.sorted_dict.setdefault[{kt}, {vt}](inout {d}, sink {x}, sink {y})"
                            ),
                        );
                    } else {
                        b.line(format!(
                            "std.dict.insert[{kt}, {vt}](inout {d}, sink {x}, sink {y})"
                        ));
                    }
                });
                b.line(format!("ret {d}"));
            }
            ("Result", Some(ok), Some(err)) => {
                let c = b.choice(kind::UNIFORM, 1);
                let z = b.let_("bool", format!("eq_u64(let {c}, let 0)"));
                let d1 = deeper(&mut b);
                let (fo, fe) = (self.value_fn(ok), self.value_fn(err));
                b.line(format!("if {z} {{"));
                let x = b.let_(&ty(ok), format!("{fo}(let {d1})"));
                let r = b.let_(&tt, format!("Ok {{ value: {x} }}"));
                b.line(format!("ret {r}"));
                b.line("}");
                let x = b.let_(&ty(err), format!("{fe}(let {d1})"));
                let r = b.let_(&tt, format!("Err {{ error: {x} }}"));
                b.line(format!("ret {r}"));
            }
            ("Option", Some(some), _) => {
                let c = b.choice(kind::UNIFORM, 3);
                let z = b.let_("bool", format!("eq_u64(let {c}, let 0)"));
                b.line(format!("if {z} {{"));
                let r = b.let_(&tt, "None");
                b.line(format!("ret {r}"));
                b.line("}");
                let d1 = deeper(&mut b);
                let f = self.value_fn(some);
                let x = b.let_(&ty(some), format!("{f}(let {d1})"));
                let r = b.let_(&tt, format!("Some {{ value: {x} }}"));
                b.line(format!("ret {r}"));
            }
            ("List" | "Deque" | "Heap" | "SortedSet" | "Set" | "Map" | "SortedMap", ..)
            | ("Result" | "Option", ..) => self.missing(&mut b, t),
            _ => self.data(&mut b, t, &n.path, &n.args),
        }
        self.func(name, "let depth: i64", &tt, b);
    }

    /// A record or sum of the module at `path`, or a missing generator when it names neither.
    fn data(&mut self, b: &mut Body, t: &Type, path: &[String], args: &[TArg]) {
        let item = self.m.items.iter().find_map(|i| match &i.kind {
            ItemKind::Record(r) if r.path == path => Some(&i.kind),
            ItemKind::Sum(s) if s.path == path => Some(&i.kind),
            _ => None,
        });
        let tt = ty(t);
        let targs = if args.is_empty() {
            String::new()
        } else {
            let ts: Vec<String> = args
                .iter()
                .map(|a| match a {
                    TArg::Type(t) => ty(t),
                    TArg::Nat(n) => n.clone(),
                })
                .collect();
            format!("[{}]", ts.join(", "))
        };
        let joined = path.join(".");
        match item {
            Some(ItemKind::Record(r)) => {
                let d1 = deeper(b);
                let fields = self.fields(b, &d1, &r.fields, &r.tparams, args);
                let r = b.let_(&tt, format!("{joined}{targs} {{ {fields} }}"));
                b.line(format!("ret {r}"));
            }
            Some(ItemKind::Sum(s)) => {
                // Deep down, only variants that do not nest the sum again, when it has any.
                let flat: Vec<usize> = (0..s.variants.len())
                    .filter(|&k| {
                        s.variants[k]
                            .fields
                            .iter()
                            .flatten()
                            .all(|f| !mentions(&f.ty, path))
                    })
                    .collect();
                let all: Vec<usize> = (0..s.variants.len()).collect();
                let pick = |b: &mut Body, this: &mut Self, pick: &[usize]| {
                    let c = b.choice(kind::UNIFORM, pick.len() as u64 - 1);
                    b.line(format!("match {c} {{"));
                    for (i, &k) in pick.iter().enumerate() {
                        let v = &s.variants[k];
                        if i + 1 == pick.len() {
                            b.line("_ => {");
                        } else {
                            b.line(format!("{i} => {{"));
                        }
                        let d1 = deeper(b);
                        let fs = v.fields.as_deref().unwrap_or_default();
                        let fields = this.fields(b, &d1, fs, &s.tparams, args);
                        let r = b.let_(&tt, format!("{joined}.{}{targs} {{ {fields} }}", v.name));
                        b.line(format!("ret {r}"));
                        b.line("}");
                    }
                    b.line("}");
                };
                if s.variants.is_empty() {
                    return self.missing(b, t);
                }
                if !flat.is_empty() && flat.len() < all.len() {
                    let deep = b.let_("bool", format!("ge_i64(let depth, let {MAX_DEPTH})"));
                    b.line(format!("if {deep} {{"));
                    pick(b, self, &flat);
                    b.line("}");
                }
                pick(b, self, &all);
                b.line("unreachable");
            }
            _ => self.missing(b, t),
        }
    }

    /// The function that draws parameter `k`, a `t`, with the test's own `f`: one step, then
    /// its value.
    fn drawn(&mut self, k: usize, t: &Type, f: &Path) -> String {
        self.code = true;
        let mut b = Body::default();
        b.step();
        let r = b.let_(&ty(t), format!("{}()", f.join(".")));
        b.line(format!("ret {r}"));
        let name = format!("{}drawn{k}", self.p);
        self.func(&name, "let depth: i64", &ty(t), b);
        name
    }

    /// The function that stands for `gen.any[t]()`.
    fn any(&mut self, t: Type) {
        let (f, tt) = (self.value_fn(&t), ty(&t));
        let mut b = Body::default();
        b.line(format!("let _draw: Fn() -> {tt} = fn []() -> {tt} {{"));
        let r = b.let_(&tt, format!("{f}(let 0)"));
        b.line(format!("ret {r}"));
        b.line("}");
        let g = b.let_(
            &format!("Gen[{tt}]"),
            format!("Gen[{tt}] {{ draw: _draw }}"),
        );
        b.line(format!("ret {g}"));
        let name = format!("{}any{}", self.p, self.any.len());
        self.func(&name, "", &format!("Gen[{tt}]"), b);
        self.any.push((t, name));
    }

    /// Draws values of `base` until one satisfies `pred`, which reads it as `value`.
    fn refined(&mut self, b: &mut Body, value: &str, base: &Type, pred: &crate::ast::Expr) {
        self.code = true;
        let draw = match self.ranged(value, base, pred) {
            Some(f) => format!("{f}()"),
            None => format!("{}(let depth)", self.value_fn(base)),
        };
        let tries = b.tmp();
        b.line(format!("var {tries}: i64 = 0"));
        b.line("loop 'again {");
        b.line(format!("let {value}: {} = {draw}", ty(base)));
        let holds = b.let_("bool", crate::expr_text(pred));
        b.line(format!("if {holds} {{\n ret {value}\n}}"));
        b.line(format!("{tries} = add_checked_i64(let {tries}, let 1)"));
        let over = b.let_("bool", format!("ge_i64(let {tries}, let {MAX_TRIES})"));
        b.line(format!("if {over} {{"));
        b.choice(kind::REFUSED, 0);
        b.line(format!("ret {value}\n}}\n}}"));
    }

    /// The function that draws an integer type `base` inside the ranges that the comparisons of
    /// `pred` leave it, or none where they leave it whole or `base` is no such type.
    fn ranged(&mut self, value: &str, base: &Type, pred: &ast::Expr) -> Option<String> {
        let Type::Named(n) = base else { return None };
        let int = n.path.join(".");
        let all = crate::intrinsics::int_range(&int)?;
        let ranges = ranges::of(self.m, value, pred, all);
        if ranges.is_empty() || ranges == [all] {
            return None;
        }
        self.ranged += 1;
        let name = format!("{}in{}", self.p, self.ranged);
        let mut b = Body::default();
        b.step();
        let c = b.choice(kind::UNIFORM, ranges.len() as u64 - 1);
        b.line(format!("match {c} {{"));
        for (i, r) in ranges.iter().enumerate() {
            let f = self.int_in(format!("{name}_{i}"), &int, *r);
            b.line(match i + 1 == ranges.len() {
                true => "_ => {".to_owned(),
                false => format!("{i} => {{"),
            });
            let x = b.let_(&int, format!("{f}()"));
            b.line(format!("ret {x}\n}}"));
        }
        b.line("}");
        self.func(&name, "", &int, b);
        Some(name)
    }

    /// Draws `fs` of a record or variant at `d1`, in order, with `ps` bound to `args`: the
    /// field list of a constructor.
    fn fields(
        &mut self,
        b: &mut Body,
        d1: &str,
        fs: &[Field],
        ps: &[TParam],
        args: &[TArg],
    ) -> String {
        let mut out = Vec::new();
        for f in fs {
            let t = crate::subst::apply(&f.ty, ps, args);
            let g = self.value_fn(&t);
            let x = b.let_(&ty(&t), format!("{g}(let {d1})"));
            out.push(format!("{}: {x}", f.name));
        }
        out.join(", ")
    }

    /// The stepless draw `name` of an integer of type `int` from `lo` to `hi`: a sign, then the
    /// distance from the one nearest zero, so every integer takes the same choices and lowering
    /// them moves it toward zero.
    fn int_raw(&mut self, name: &str, int: &str, (lo, hi): (i128, i128)) {
        let mut b = Body::default();
        if lo > 0 || hi < 0 {
            b.choice(kind::UNIFORM, 0);
            let m = magnitude(&mut b, hi.abs_diff(lo));
            let m = b.let_("i128", format!("checked_as_u128_i128(let {m})"));
            let v = match lo > 0 {
                true => format!("add_checked_i128(let {lo}, let {m})"),
                false => format!("sub_checked_i128(let {hi}, let {m})"),
            };
            let v = b.let_("i128", v);
            let r = match int {
                "i128" => v,
                _ => b.let_(int, format!("checked_as_i128_{int}(let {v})")),
            };
            b.line(format!("ret {r}"));
            return self.func(name, "", int, b);
        }
        let (up, down) = (hi.unsigned_abs(), lo.unsigned_abs());
        let s = b.choice(kind::UNIFORM, u64::from(up > 0 && down > 0));
        // The magnitude at `room`, negated when `neg`, as an `int`.
        let signed = |b: &mut Body, room: u128, neg: bool| {
            let m = magnitude(b, room);
            let v = if !neg {
                b.let_("i128", format!("checked_as_u128_i128(let {m})"))
            } else if room <= i128::MAX as u128 {
                let wide = b.let_("i128", format!("checked_as_u128_i128(let {m})"));
                b.let_("i128", format!("sub_checked_i128(let 0, let {wide})"))
            } else {
                // `-m` for `m` up to 2^127, `int128`'s least value: `-(m - 1) - 1`, or 0.
                let v = b.tmp();
                b.line(format!("var {v}: i128 = 0"));
                let zero = b.let_("u128", "0");
                let nz = b.let_("bool", format!("ne_u128(let {m}, let {zero})"));
                b.line(format!("if {nz} {{"));
                let one = b.let_("u128", "1");
                let less = b.let_("u128", format!("sub_checked_u128(let {m}, let {one})"));
                let wide = b.let_("i128", format!("checked_as_u128_i128(let {less})"));
                let neg = b.let_("i128", format!("sub_checked_i128(let 0, let {wide})"));
                b.line(format!("{v} = sub_checked_i128(let {neg}, let 1)"));
                b.line("}");
                v
            };
            let r = if int == "i128" {
                v
            } else {
                b.let_(int, format!("checked_as_i128_{int}(let {v})"))
            };
            b.line(format!("ret {r}"));
        };
        if up == 0 {
            signed(&mut b, down, true);
        } else {
            let neg = b.let_("bool", format!("eq_u64(let {s}, let 1)"));
            b.line(format!("if {neg} {{"));
            signed(&mut b, down, true);
            b.line("}");
            signed(&mut b, up, false);
        }
        self.func(name, "", int, b);
    }

    /// The stepless draw of a character: printable ASCII first, then every other scalar value;
    /// a surrogate is U+FFFD.
    fn char_raw(&mut self) {
        let mut b = Body::default();
        let n = ASCII.len() as u64;
        let c = b.choice(kind::CHAR, n + SCALARS);
        let code = b.tmp();
        b.line(format!("var {code}: i64 = 0"));
        let ascii = b.let_("bool", format!("lt_u64(let {c}, let {n})"));
        b.line(format!("if {ascii} {{"));
        b.line(format!("match {c} {{"));
        for (i, ch) in ASCII.iter().enumerate() {
            b.line(format!("{i} => {{"));
            b.line(format!("{code} = {ch}"));
            b.line("}");
        }
        b.line("_ => {");
        b.line("unreachable");
        b.line("}");
        b.line("}");
        b.line("} else {");
        let u = b.let_("u64", format!("sub_checked_u64(let {c}, let {n})"));
        b.line(format!("{code} = checked_as_u64_i64(let {u})"));
        b.line("}");
        let r = b.let_(
            &format!("Result[char, {CHAR_ERROR}]"),
            format!("try std.prelude.chr(let {code})"),
        );
        b.line(format!("match {r} {{"));
        b.line("Ok { value: _ch } => {");
        b.line("ret _ch");
        b.line("}");
        b.line("Err { error: _ } => {");
        let f = b.let_("char", "'\\u{FFFD}'");
        b.line(format!("ret {f}"));
        b.line("}");
        b.line("}");
        let name = format!("{}char", self.p);
        self.func(&name, "", "char", b);
    }
}

/// `depth + 1`.
fn deeper(b: &mut Body) -> String {
    b.let_("i64", "add_checked_i64(let depth, let 1)")
}

/// Exactly `count` elements, each drawn by `one` at the depth it is given, after its step.
fn exactly(b: &mut Body, count: u64, one: impl FnOnce(&mut Body, &str)) {
    let d1 = deeper(b);
    let n = b.tmp();
    b.line(format!("var {n}: i64 = 0"));
    let l = b.tmp();
    b.line(format!("loop '{l} {{"));
    let full = b.let_("bool", format!("ge_i64(let {n}, let {count})"));
    b.line(format!("if {full} {{"));
    b.line(format!("break '{l}"));
    b.line("}");
    b.step();
    one(b, &d1);
    b.line(format!("{n} = add_checked_i64(let {n}, let 1)"));
    b.line("}");
}

/// Elements while a continue choice is nonzero, at most [`MAX_LEN`]: zeroing one ends the
/// collection there. `one` draws an element at the depth it is given, after its step.
fn elems(b: &mut Body, one: impl FnOnce(&mut Body, &str)) {
    let deep = b.let_("bool", format!("ge_i64(let depth, let {MAX_DEPTH})"));
    let more = b.tmp();
    b.line(format!("var {more}: u64 = 7"));
    b.line(format!("if {deep} {{"));
    b.line(format!("{more} = 1"));
    b.line("}");
    let d1 = deeper(b);
    let n = b.tmp();
    b.line(format!("var {n}: i64 = 0"));
    let l = b.tmp();
    b.line(format!("loop '{l} {{"));
    let full = b.let_("bool", format!("ge_i64(let {n}, let {MAX_LEN})"));
    b.line(format!("if {full} {{"));
    b.line(format!("break '{l}"));
    b.line("}");
    let c = b.choice(kind::UNIFORM, &more);
    let stop = b.let_("bool", format!("eq_u64(let {c}, let 0)"));
    b.line(format!("if {stop} {{"));
    b.line(format!("break '{l}"));
    b.line("}");
    b.step();
    one(b, &d1);
    b.line(format!("{n} = add_checked_i64(let {n}, let 1)"));
    b.line("}");
}

/// A distance from zero in `0..=room`, small ones first, as a `u128`.
fn magnitude(b: &mut Body, room: u128) -> String {
    match u64::try_from(room) {
        Ok(r) => {
            let m = b.choice(kind::BIASED, r);
            b.let_("u128", format!("checked_as_u64_u128(let {m})"))
        }
        Err(_) => {
            let top = (room >> 64) as u64;
            let high = b.choice(kind::BIASED, top);
            let low = b.choice(kind::BIASED, u64::MAX);
            let h = b.let_("u128", format!("checked_as_u64_u128(let {high})"));
            let l = b.let_("u128", format!("checked_as_u64_u128(let {low})"));
            let k = b.let_("u128", "64");
            let hs = b.let_("u128", format!("shl_u128(let {h}, let {k})"));
            let v = b.let_("u128", format!("or_u128(let {hs}, let {l})"));
            if room == u128::MAX {
                return v;
            }
            let cap = b.let_("u128", room.to_string());
            let over = b.let_("bool", format!("gt_u128(let {v}, let {cap})"));
            let r = b.tmp();
            b.line(format!("var {r}: u128 = {v}"));
            b.line(format!("if {over} {{"));
            b.line(format!("{r} = {cap}"));
            b.line("}");
            r
        }
    }
}

/// A float: a kind, zero for a finite value, then its sign, whole part, fraction width and
/// fraction, drawn for every kind so lowering the kind keeps the sequence's length. An `f32`
/// (`single`) is the `f64` rounded to nearest, ties to even, its NaN the canonical one.
fn float(b: &mut Body, single: bool) -> String {
    let k = b.choice(kind::UNIFORM, 31);
    let sign = b.choice(kind::UNIFORM, 1);
    let neg = b.let_("bool", format!("eq_u64(let {sign}, let 1)"));
    let whole = b.choice(kind::BIASED, (1u64 << 20) - 1);
    let width = b.choice(kind::UNIFORM, 52);
    let one = b.let_("u64", "1");
    let scale = b.let_("u64", format!("shl_u64(let {one}, let {width})"));
    let room = b.let_("u64", format!("sub_checked_u64(let {scale}, let 1)"));
    let frac = b.choice(kind::BIASED, &room);
    let fw = b.let_("f64", format!("to_f64_u64(let {whole})"));
    let ff = b.let_("f64", format!("to_f64_u64(let {frac})"));
    let fs = b.let_("f64", format!("to_f64_u64(let {scale})"));
    let fq = b.let_("f64", format!("div_f64(let {ff}, let {fs})"));
    let ft = if single { "f32" } else { "f64" };
    let x = b.tmp();
    let zero = b.let_(ft, "0.0");
    b.line(format!("var {x}: {ft} = {zero}"));
    b.line(format!("match {k} {{"));
    // NaN, infinity, the largest finite value and the least normal one, then zero.
    b.line("31 => {");
    let nan = b.let_(ft, format!("div_{ft}(let {zero}, let {zero})"));
    if single {
        // An `f32` NaN keeps no sign.
        b.line(format!("ret {nan}"));
    } else {
        b.line(format!("{x} = {nan}"));
    }
    b.line("}");
    b.line("30 => {");
    let one_f = b.let_(ft, "1.0");
    let inf = b.let_(ft, format!("div_{ft}(let {one_f}, let {zero})"));
    b.line(format!("{x} = {inf}"));
    b.line("}");
    b.line("29 => {");
    if single {
        // Past `f32`'s range: infinity.
        let one_f = b.let_(ft, "1.0");
        let inf = b.let_(ft, format!("div_{ft}(let {one_f}, let {zero})"));
        b.line(format!("{x} = {inf}"));
    } else {
        let max = b.let_(ft, "1.7976931348623157e308");
        b.line(format!("{x} = {max}"));
    }
    b.line("}");
    b.line("28 => {");
    if !single {
        let min = b.let_(ft, "2.2250738585072014e-308");
        b.line(format!("{x} = {min}"));
    }
    // Below `f32`'s range: zero.
    b.line("}");
    b.line("27 => {");
    b.line("}");
    b.line("_ => {");
    let sum = b.let_("f64", format!("add_f64(let {fw}, let {fq})"));
    if single {
        let r = round_f32(b, &sum);
        b.line(format!("{x} = {r}"));
    } else {
        b.line(format!("{x} = {sum}"));
    }
    b.line("}");
    b.line("}");
    b.line(format!("if {neg} {{"));
    b.line(format!("{x} = neg_{ft}(let {x})"));
    b.line("}");
    x
}

/// The `f32` nearest the finite `f64` `x`, ties to even, for `x` zero or in `[2^-52, 2^21)`,
/// where every result is zero or normal. Yan has no conversion between float formats, so the
/// rounding is done on `x`'s bits and the result is assembled from powers of two, each step
/// exact.
fn round_f32(b: &mut Body, x: &str) -> String {
    let r = b.tmp();
    let zero = b.let_("f32", "0.0");
    b.line(format!("var {r}: f32 = {zero}"));
    let fz = b.let_("f64", "0.0");
    let nz = b.let_("bool", format!("ne_f64(let {x}, let {fz})"));
    b.line(format!("if {nz} {{"));
    let bits = b.let_("u64", format!("std.math.to_bits(let {x})"));
    let e0 = b.let_("u64", format!("shr_u64(let {bits}, let 52)"));
    let low = b.let_("u64", format!("and_u64(let {bits}, let 4503599627370495)"));
    let m = b.let_("u64", format!("or_u64(let {low}, let 4503599627370496)"));
    let q = b.tmp();
    b.line(format!("var {q}: u64 = shr_u64(let {m}, let 29)"));
    let rest = b.let_("u64", format!("and_u64(let {m}, let 536870911)"));
    let above = b.let_("bool", format!("gt_u64(let {rest}, let 268435456)"));
    let tie = b.let_("bool", format!("eq_u64(let {rest}, let 268435456)"));
    let odd0 = b.let_("u64", format!("and_u64(let {q}, let 1)"));
    let odd = b.let_("bool", format!("eq_u64(let {odd0}, let 1)"));
    let even_up = b.let_("bool", format!("and_bool(let {tie}, let {odd})"));
    let up = b.let_("bool", format!("or_bool(let {above}, let {even_up})"));
    let e = b.tmp();
    b.line(format!("var {e}: i64 = checked_as_u64_i64(let {e0})"));
    b.line(format!("if {up} {{"));
    b.line(format!("{q} = add_checked_u64(let {q}, let 1)"));
    let carry = b.let_("bool", format!("eq_u64(let {q}, let 16777216)"));
    b.line(format!("if {carry} {{"));
    b.line(format!("{q} = 8388608"));
    b.line(format!("{e} = add_checked_i64(let {e}, let 1)"));
    b.line("}");
    b.line("}");
    // `q` as an `f32`, bit by bit.
    let bit = b.tmp();
    let one = b.let_("f32", "1.0");
    let two = b.let_("f32", "2.0");
    let half = b.let_("f32", "0.5");
    b.line(format!("var {bit}: f32 = {one}"));
    let l = b.tmp();
    b.line(format!("loop '{l} {{"));
    let done = b.let_("bool", format!("eq_u64(let {q}, let 0)"));
    b.line(format!("if {done} {{"));
    b.line(format!("break '{l}"));
    b.line("}");
    let lsb0 = b.let_("u64", format!("and_u64(let {q}, let 1)"));
    let lsb = b.let_("bool", format!("eq_u64(let {lsb0}, let 1)"));
    b.line(format!("if {lsb} {{"));
    b.line(format!("{r} = add_f32(let {r}, let {bit})"));
    b.line("}");
    b.line(format!("{bit} = mul_f32(let {bit}, let {two})"));
    b.line(format!("{q} = shr_u64(let {q}, let 1)"));
    b.line("}");
    // Times 2^(e - 1023 - 23), the exponent of `q`'s last bit.
    let p = b.tmp();
    b.line(format!("var {p}: i64 = sub_checked_i64(let {e}, let 1046)"));
    let l = b.tmp();
    b.line(format!("loop '{l} {{"));
    let low = b.let_("bool", format!("ge_i64(let {p}, let 0)"));
    b.line(format!("if {low} {{"));
    b.line(format!("break '{l}"));
    b.line("}");
    b.line(format!("{r} = mul_f32(let {r}, let {half})"));
    b.line(format!("{p} = add_checked_i64(let {p}, let 1)"));
    b.line("}");
    let l = b.tmp();
    b.line(format!("loop '{l} {{"));
    let high = b.let_("bool", format!("le_i64(let {p}, let 0)"));
    b.line(format!("if {high} {{"));
    b.line(format!("break '{l}"));
    b.line("}");
    b.line(format!("{r} = mul_f32(let {r}, let {two})"));
    b.line(format!("{p} = sub_checked_i64(let {p}, let 1)"));
    b.line("}");
    b.line("}");
    r
}

#[cfg(test)]
mod tests {
    use crate::ast::{Named, Type};

    #[test]
    fn generator_names_avoid_the_modules_items() {
        let (m, d) = crate::parse("t.yir", "module t\nrecord arb_0 { a: i64 }\n");
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let t = Type::Named(Named {
            path: vec!["arb_0".into()],
            args: Vec::new(),
        });
        let a = super::derive(&m, &[super::Param::Derived(&t)]).expect("derives");
        assert_eq!(a.params, ["arb__0"]);
        assert!(a.missing.is_empty());
    }

    /// A sum that nests itself at a larger type argument has no deepest type to write for: the
    /// writing stops at `MAX_NESTING` and says so.
    #[test]
    fn a_polymorphically_recursive_sum_stops_at_the_nesting_limit() {
        let src = "module t\nsum Nest[T: Type] { Leaf { v: T }, Deep { n: Nest[List[T]] } }\n";
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let t = Type::Named(Named {
            path: vec!["Nest".into()],
            args: vec![crate::ast::TArg::Type(Type::Named(Named {
                path: vec!["u8".into()],
                args: Vec::new(),
            }))],
        });
        let e = super::derive(&m, &[super::Param::Derived(&t)])
            .err()
            .expect("too deep");
        assert!(e.contains("nests deeper than"), "{e}");
    }

    /// Two recursive variants at larger type arguments: the writing stops at the first type
    /// past `MAX_NESTING` rather than expanding every queued sibling, which grows as 2^depth.
    #[test]
    fn a_branching_polymorphic_sum_stops_promptly() {
        let src = "module t\nsum Nest[T: Type] { Leaf, A { n: Nest[List[T]] }, B { n: Nest[Option[T]] } }\n";
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let t = Type::Named(Named {
            path: vec!["Nest".into()],
            args: vec![crate::ast::TArg::Type(Type::Named(Named {
                path: vec!["u8".into()],
                args: Vec::new(),
            }))],
        });
        let (tx, rx) = std::sync::mpsc::channel();
        let (m2, t2) = (m.clone(), t.clone());
        std::thread::spawn(move || {
            let _ = tx.send(super::derive(&m2, &[super::Param::Derived(&t2)]).err());
        });
        let e = rx
            .recv_timeout(std::time::Duration::from_secs(30))
            .expect("derive returns within 30 s")
            .expect("too deep");
        assert!(e.contains("nests deeper than"), "{e}");
        // One chain of instances down to the limit, each with its few element types.
        let (w, _) = super::write(&m, &[super::Param::Derived(&t)]);
        assert!(
            w.fns.len() < 4 * super::MAX_NESTING,
            "{} types",
            w.fns.len()
        );
    }
}
