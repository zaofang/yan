//! Yan Agent types during elaboration and their Yan Core spelling.

use std::fmt;

use yan_core::ast::{self as y, Named, TArg};
use yan_names::{Surface, type_name};

use crate::stdlib::built_in::spelled;

/// An `Array` axis (11.2): positional, a literal size or a size variable, or labelled.
#[derive(Clone, Debug, PartialEq)]
pub enum Axis {
    Size(String),
    Label(Ty),
}

/// The kind of a function type: `par` may run in several tasks at once (R436), `once` is consumed
/// by its call (R815). `par` is below plain below `once`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FnKind {
    pub par: bool,
    pub once: bool,
}

impl FnKind {
    pub const PAR: FnKind = FnKind {
        par: true,
        once: false,
    };

    /// Whether a value of kind `self` may stand where kind `want` is expected, as far as `par`
    /// goes. A `once` value where a plain one is expected is E328, which the checker reports on
    /// Yan Core for every surface, so it is not a type mismatch here.
    pub fn fits(self, want: FnKind) -> bool {
        self.par || !want.par
    }
}

impl fmt::Display for FnKind {
    /// The prefix as written, with its trailing space: `par `, `once `, `par once ` or nothing.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.par {
            f.write_str("par ")?;
        }
        if self.once {
            f.write_str("once ")?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ty {
    Int,
    Float,
    /// Arbitrary precision; not `Copy`.
    BigInt,
    Bool,
    Str,
    Char,
    /// A sized scalar other than `int` and `float`, by its Yan name (`i32`, `u8`, `f32`).
    Fixed(&'static str),
    Unit,
    Never,
    List(Box<Ty>),
    /// `View[T]` (4.5): a read-only borrow of a contiguous run of a list's elements. A view owns
    /// nothing, so it is trivially copyable (4.2 rule 2); a `List[T]` coerces to it.
    View(Box<Ty>),
    /// `MutView[T]` (4.5): a borrow of a contiguous run of a list's elements for reading and
    /// writing, made from `&xs` where one is expected. Copying one copies where it points; two in
    /// one call over one source are E402.
    MutView(Box<Ty>),
    /// `StrView` (4.5): a read-only borrow of a contiguous run of a `str`'s chars. Like a
    /// `View`, it owns nothing and is trivially copyable; a `str` coerces to it.
    StrView,
    Dict(Box<Ty>, Box<Ty>),
    Set(Box<Ty>),
    /// A std.collections type by its Yan Agent name (see [`COLLECTIONS`]), with its arguments.
    Coll(&'static str, Vec<Ty>),
    Tuple(Vec<Ty>),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    /// An anonymous union of nominal error types, only after `fail` (8.1).
    Union(Vec<Ty>),
    /// A record, sum or newtype of this module.
    Data(String),
    /// An instance of a generic sum of this module, at its type arguments (`Maybe[i64]`).
    Inst(String, Vec<Ty>),
    /// A type parameter of the enclosing function, or `Self` in a trait.
    Param(String),
    /// A `Nat` argument of a generic record or sum (`Vec[3]`), as written.
    Nat(String),
    /// `Callable[[params], ret]`, with its kind: `par` (R436) and `once` (R815) prefixes, and
    /// the failure its type writes, `Callable[[params], ret, fail(E)]` (R373, R1339): each call
    /// of such a value is a fallible call with that failure. Last, the `uses` it writes, which
    /// Yan Core compares where a value meets the type (R1555, [`crate::fn_uses`]).
    Fn(
        FnKind,
        Vec<Ty>,
        Box<Ty>,
        Option<Box<Ty>>,
        crate::fn_uses::Uses,
    ),
    /// A `core.ffi` type in an ffi module (12.3, 12.5): `Ptr[T]`, `CStr`, `View[T]` and so on.
    Foreign(&'static str, Vec<Ty>),
    /// `Array[a1, ..., an, T]` (11.2): each axis, a size or a label type.
    Array(Vec<Axis>, Box<Ty>),
    /// A stage-0 type handle (10.4, RFC 0051 D1).
    Type,
    /// `dyn Trait[args]` (R1004, RFC 0127): the trait's path, joined by `.`, and its arguments.
    Dyn(String, Vec<Ty>),
    /// Produced after an error was reported; compatible with every type.
    Err,
}

/// Each std.collections type, by its Yan Agent name; its Yan Core name is in the projection table.
pub const COLLECTIONS: [&str; 43] = [
    "deque",
    "iter",
    "heap",
    "sorted_dict",
    "sorted_set",
    "bytes",
    "bytearray",
    "Path",
    "WindowsPath",
    "Secret",
    "Command",
    "TcpListener",
    "TcpStream",
    "Duration",
    "Instant",
    "MonoInstant",
    "PlainDate",
    "PlainTime",
    "PlainDateTime",
    "Period",
    "TimeZone",
    "Rc",
    "Arc",
    "Cell",
    "Arena",
    "Ref",
    "Atomic",
    "Mutex",
    "MutexGuard",
    "Once",
    "Lazy",
    "Sender",
    "Receiver",
    "Actor",
    "SendOnly",
    "Undelivered",
    "Remote",
    "Lub",
    "Max",
    "Entity",
    "Group",
    "Locale",
    "StrIndex",
];

/// Whether the arguments `got` are the invariant arguments `want`. An open one is settled with the
/// call's type arguments.
fn same(got: &[Ty], want: &[Ty]) -> bool {
    got.len() == want.len()
        && (got.iter().zip(want)).all(|(a, b)| a.fits(b) && (b.open() || b.fits(a)))
}

/// The union of `members` in canonical order without duplicates; one member is itself.
pub fn union(mut members: Vec<Ty>) -> Ty {
    members.sort_by_cached_key(Ty::to_string);
    members.dedup();
    match members.len() {
        1 => members.pop().expect("one member"),
        _ => Ty::Union(members),
    }
}

/// `name` as a std.collections type, with its `&'static` spelling and arity.
pub fn collection(name: &str) -> Option<(&'static str, usize)> {
    let n = COLLECTIONS.iter().find(|n| **n == name)?;
    let row = yan_names::type_row(n, Surface::Yag).expect("in the projection table");
    Some((n, row.arity))
}

/// The built-in type HIR names `n` (its Yan Core spelling, 16.3) with arguments `a`.
pub fn builtin(n: &str, a: &[Ty]) -> Option<Ty> {
    Some(match (n, a) {
        ("i64", []) => Ty::Int,
        ("f64", []) => Ty::Float,
        // Elaborated Yan still spells it `bigint`, and raise brings that back.
        ("BigInt" | "bigint", []) => Ty::BigInt,
        ("bool", []) => Ty::Bool,
        ("Str", []) => Ty::Str,
        ("char", []) => Ty::Char,
        // `Addr` is the target's address-width integer, `u64` on the 64-bit targets (3.2).
        ("Addr", []) => Ty::Fixed(yan_core::target::Target::current().addr_word()),
        (n, []) if fixed(n).is_some() => Ty::Fixed(fixed(n)?),
        ("List", [t]) => Ty::List(Box::new(t.clone())),
        ("View", [t]) => Ty::View(Box::new(t.clone())),
        ("MutView", [t]) => Ty::MutView(Box::new(t.clone())),
        ("StrView", []) => Ty::StrView,
        ("Set", [t]) => Ty::Set(Box::new(t.clone())),
        ("Map", [k, v]) => Ty::Dict(Box::new(k.clone()), Box::new(v.clone())),
        ("tuple", ts) => Ty::Tuple(ts.to_vec()),
        ("Option", [t]) => Ty::Option(Box::new(t.clone())),
        ("Result", [t, e]) => Ty::Result(Box::new(t.clone()), Box::new(e.clone())),
        // `Actor[S]` is `Actor[S, Block]` (R974).
        ("Actor", [s]) => Ty::Coll("Actor", vec![s.clone(), Ty::Data("Block".into())]),
        (n, ts) => match collection(type_name(n, Surface::Yir, Surface::Yag)?)? {
            (c, k) if k == ts.len() => Ty::Coll(c, ts.to_vec()),
            _ => return None,
        },
    })
}

fn named(name: &str, args: Vec<y::Type>) -> y::Type {
    y::Type::Named(Named {
        path: vec![name.to_owned()],
        args: args.into_iter().map(TArg::Type).collect(),
    })
}

impl Ty {
    /// The sizes of an `Array` whose axes are all positional literals.
    pub fn dims(&self) -> Option<Vec<i64>> {
        match self {
            Ty::Array(axes, _) => axes
                .iter()
                .map(|a| match a {
                    Axis::Size(n) => n.replace('_', "").parse().ok(),
                    Axis::Label(_) => None,
                })
                .collect(),
            _ => None,
        }
    }

    /// An error union with its members in the one printed order, by spelling (RFC 0108 D1).
    pub fn canonical(&self) -> Ty {
        match self {
            Ty::Union(ms) => union(ms.clone()),
            t => t.clone(),
        }
    }

    pub fn core(&self) -> y::Type {
        match self {
            Ty::Int => named("i64", vec![]),
            Ty::Float => named("f64", vec![]),
            Ty::BigInt => named("bigint", vec![]),
            Ty::Bool => named("bool", vec![]),
            Ty::Str => named(&spelled("Str"), vec![]),
            Ty::Char => named("char", vec![]),
            Ty::Fixed(n) => named(n, vec![]),
            Ty::Unit => named(&spelled("Unit"), vec![]),
            Ty::Type => named("Type", vec![]),
            Ty::Never | Ty::Err => named("Never", vec![]),
            Ty::List(t) => named("List", vec![t.core()]),
            Ty::View(t) => named("View", vec![t.core()]),
            Ty::MutView(t) => named("MutView", vec![t.core()]),
            Ty::StrView => named("StrView", vec![]),
            Ty::Dict(k, v) => named("Map", vec![k.core(), v.core()]),
            Ty::Set(t) => named("Set", vec![t.core()]),
            // Dimensions are checked during elaboration; Yan Core holds the number (11.4).
            Ty::Coll("Quantity", ts) => ts[0].core(),
            // A vector is the tuple of its lanes (11.3, R1673).
            Ty::Coll("Vec", _) => crate::lower::simd::stored(self).expect("a vector").core(),
            // `Actor[S, Block]` is spelled `Actor[S]` (R974).
            Ty::Coll("Actor", ts) if ts[1] == Ty::Data("Block".into()) => {
                named("Actor", vec![ts[0].core()])
            }
            // A built-in beside a module's own type of its name is spelled by its full path
            // (R1498, #4189).
            Ty::Coll(n, ts) => {
                let y = type_name(n, Surface::Yag, Surface::Yir).expect("a collection");
                named(&spelled(y), ts.iter().map(Ty::core).collect())
            }
            Ty::Tuple(ts) => y::Type::Tuple(ts.iter().map(Ty::core).collect()),
            Ty::Option(t) => named("Option", vec![t.core()]),
            Ty::Result(t, e) => named("Result", vec![t.core(), e.core()]),
            Ty::Union(ts) => y::Type::Union(ts.iter().map(Ty::core).collect()),
            Ty::Data(n) | Ty::Param(n) | Ty::Nat(n) => named(n, vec![]),
            Ty::Inst(n, ts) => y::Type::Named(Named {
                path: vec![n.clone()],
                args: ts.iter().map(Ty::targ).collect(),
            }),
            // `CStr` beside a module's own type of its name is `std.ffi.CStr` (RFC 0234 D1).
            Ty::Foreign(n, ts) => named(&spelled(n), ts.iter().map(Ty::core).collect()),
            // Literal sizes stay in the type, in decimal; the storage is the row-major list,
            // which `yan_core::array` decides for every pass (11.2, RFC 0206 D1).
            Ty::Array(_, t) if let Some(dims) = self.dims() => yan_core::array::spell(
                &dims.iter().map(|&d| d as u64).collect::<Vec<_>>(),
                t.core(),
            ),
            Ty::Array(axes, t) => y::Type::Named(Named {
                path: vec!["Array".into()],
                args: axes
                    .iter()
                    .map(|a| match a {
                        Axis::Size(n) => TArg::Nat(n.clone()),
                        Axis::Label(l) => l.targ(),
                    })
                    .chain([t.targ()])
                    .collect(),
            }),
            Ty::Dyn(t, ts) => y::Type::Dyn(Named {
                path: t.split('.').map(str::to_owned).collect(),
                args: ts.iter().map(Ty::targ).collect(),
            }),
            Ty::Fn(k, ps, r, e, u) => y::Type::Fn(y::FnType {
                par: k.par,
                once: k.once,
                params: ps.iter().map(|t| (y::Conv::Let, t.core())).collect(),
                ret: Box::new(r.core()),
                uses: u.clone(),
                fail: e.as_ref().map(|e| Box::new(e.core())),
            }),
        }
    }

    pub fn targ(&self) -> TArg {
        match self {
            Ty::Nat(n) => TArg::Nat(n.clone()),
            t => TArg::Type(t.core()),
        }
    }

    pub fn is_copy(&self) -> bool {
        match self {
            Ty::Int
            | Ty::Float
            | Ty::Bool
            | Ty::Char
            | Ty::Fixed(_)
            | Ty::Unit
            | Ty::Type
            | Ty::Never
            | Ty::Err => true,
            // A view is a borrow: copying it copies where it points, never the elements (4.2).
            Ty::View(_) | Ty::MutView(_) | Ty::StrView => true,
            Ty::Tuple(ts) => ts.iter().all(Ty::is_copy),
            Ty::Coll("Quantity", ts) => ts[0].is_copy(),
            // A byte offset (RFC 0175 D1), and a vector of scalars (11.3).
            Ty::Coll("StrIndex" | "Vec", _) => true,
            _ => false,
        }
    }

    /// Whether a value of the type is or holds a borrow, a view or a `Ref` (4.5, 4.7), whose copy
    /// borrows what the original does.
    pub fn borrows(&self) -> bool {
        match self {
            Ty::View(_) | Ty::MutView(_) | Ty::StrView | Ty::Coll("Ref", _) => true,
            Ty::Tuple(ts) => ts.iter().any(Ty::borrows),
            Ty::Option(t) => t.borrows(),
            _ => false,
        }
    }

    /// How many `Option` levels wrap the type.
    pub fn option_depth(&self) -> usize {
        match self {
            Ty::Option(t) => 1 + t.option_depth(),
            _ => 0,
        }
    }

    /// `self` can stand where `want` is expected.
    pub fn fits(&self, want: &Ty) -> bool {
        match (self, want) {
            (Ty::Err | Ty::Never, _) | (_, Ty::Err) => true,
            // Checked when the call's type arguments are inferred.
            (_, Ty::Param(_)) => true,
            (Ty::List(a), Ty::List(b)) | (Ty::Set(a), Ty::Set(b)) => a.fits(b),
            // A list is a view of all its elements; `View` is read-only, so its element type is
            // covariant as a list's is (4.5, conformance assumption A2).
            (Ty::List(a) | Ty::View(a) | Ty::MutView(a), Ty::View(b)) => a.fits(b),
            // A `str` is a view of all its chars (4.5).
            (Ty::Str | Ty::StrView, Ty::StrView) => true,
            // A `bytes` is a view of all its bytes (4.5).
            (Ty::Coll("bytes", _), Ty::View(b)) => Ty::Fixed("u8").fits(b),
            // A `MutView` is written through, so its element type is invariant. An open one is
            // settled with the call's type arguments.
            (Ty::MutView(a), Ty::MutView(b)) => a.fits(b) && (b.open() || b.fits(a)),
            // A level is never added or dropped without `Some` (R794); `inject` adds it.
            (Ty::Option(a), Ty::Option(b)) => a.option_depth() == b.option_depth() && a.fits(b),
            (Ty::Dict(a, b), Ty::Dict(c, d)) => a.fits(c) && b.fits(d),
            // The error type is invariant: no implicit widening of a `Result` (RFC 0108 D3).
            (Ty::Result(a, b), Ty::Result(c, d)) => a.fits(c) && b.fits(d) && d.fits(b),
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.fits(y))
            }
            (Ty::Coll(m, a), Ty::Coll(n, b)) => {
                m == n && a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.fits(y))
            }
            (Ty::Inst(m, a), Ty::Inst(n, b)) => {
                m == n && a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.fits(y))
            }
            // A pointer is written through, and a method of a `dyn` value takes and returns its
            // trait's arguments, so both are invariant in them.
            (Ty::Foreign(m, a), Ty::Foreign(n, b)) => m == n && same(a, b),
            (Ty::Dyn(m, a), Ty::Dyn(n, b)) => m == n && same(a, b),
            // `uses` is compared in Yan Core, where a value meets a function type (R1555).
            (Ty::Fn(p, a, r, e, _), Ty::Fn(q, b, s, f, _)) => {
                p.fits(*q)
                    && a.len() == b.len()
                    && a.iter().zip(b).all(|(x, y)| x.fits(y))
                    && r.fits(s)
                    && fail_fits(e.as_deref(), f.as_deref())
            }
            // A size that is a name is a `Nat` parameter, bound where the arguments are unified.
            (Ty::Array(a, x), Ty::Array(b, y)) => {
                a.len() == b.len()
                    && a.iter().zip(b).all(|(p, q)| match (p, q) {
                        (Axis::Size(p), Axis::Size(q)) => {
                            p == q || !q.starts_with(|c: char| c.is_ascii_digit())
                        }
                        (Axis::Label(p), Axis::Label(q)) => p.fits(q),
                        _ => false,
                    })
                    && x.fits(y)
            }
            (a, Ty::Option(b)) => a.option_depth() == b.option_depth() && a.fits(b),
            (Ty::Union(xs), Ty::Union(ys)) => xs.iter().all(|x| ys.contains(x)),
            (a, Ty::Union(ms)) => ms.contains(a),
            (a, b) => a == b,
        }
    }

    /// A binary floating-point type: `float` or a sized one (`f16`, `bf16`, `f32`, `f64`, `f128`).
    pub fn is_float(&self) -> bool {
        matches!(
            self,
            Ty::Float | Ty::Fixed("f16" | "bf16" | "f32" | "f64" | "f128")
        )
    }

    /// The suffix of the Y4 intrinsic for this scalar, if it has one.
    pub fn scalar(&self) -> Option<&'static str> {
        match self {
            Ty::Int => Some("i64"),
            Ty::Float => Some("f64"),
            Ty::BigInt => Some("bigint"),
            Ty::Bool => Some("bool"),
            Ty::Fixed(n) => Some(n),
            _ => None,
        }
    }

    /// The std module that declares this type's methods (R475).
    pub fn module(&self) -> Option<&'static str> {
        match self {
            Ty::Str | Ty::Char | Ty::Coll("StrIndex", _) => Some("text"),
            Ty::List(_) => Some("list"),
            Ty::View(_) => Some("slices"),
            Ty::MutView(_) => Some("mut_slices"),
            Ty::StrView => Some("str_slices"),
            Ty::Dict(..) => Some("dict"),
            Ty::Set(_) => Some("set"),
            Ty::Coll("deque", _) => Some("collections.deque"),
            Ty::Coll("heap", _) => Some("collections.heap"),
            Ty::Coll("sorted_dict", _) => Some("collections.sorted_dict"),
            Ty::Coll("iter", _) => Some("iter.ops"),
            Ty::Coll("bytes", _) => Some("encoding"),
            Ty::Coll("bytearray", _) => Some("encoding.bytearray"),
            Ty::Coll("Path", _) => Some("path"),
            Ty::Coll("Secret", _) => Some("env"),
            Ty::Coll("Command", _) => Some("proc"),
            Ty::Coll("TcpListener", _) => Some("net.listener"),
            Ty::Coll("TcpStream", _) => Some("net.stream"),
            Ty::Coll("WindowsPath", _) => Some("path.windows"),
            Ty::Coll("Duration", _) => Some("time.duration"),
            Ty::Coll("Instant", _) => Some("time.instant"),
            Ty::Coll("MonoInstant", _) => Some("time.mono"),
            Ty::Coll("PlainDate", _) => Some("time.date"),
            Ty::Coll("PlainTime", _) => Some("time.plain_time"),
            Ty::Coll("PlainDateTime", _) => Some("time.plain_date_time"),
            Ty::Coll("Period", _) => Some("time.period"),
            Ty::Coll("TimeZone", _) => Some("time.zone"),
            Ty::Coll("Rc", _) => Some("rc"),
            Ty::Coll("Arc", _) => Some("sync.arc"),
            Ty::Coll("Cell", _) => Some("sync.cell"),
            Ty::Coll("Arena", _) => Some("arena"),
            Ty::Coll("Ref", _) => Some("arena.ref"),
            Ty::Coll("Atomic", _) => Some("sync.atomic"),
            Ty::Coll("Mutex", _) => Some("sync.mutex"),
            Ty::Coll("MutexGuard", _) => Some("sync.mutex.guard"),
            Ty::Coll("Once", _) => Some("sync.once"),
            Ty::Coll("Lazy", _) => Some("sync.lazy"),
            Ty::Coll("Sender", _) => Some("chan.sender"),
            Ty::Coll("Receiver", _) => Some("chan.receiver"),
            Ty::Coll("Actor" | "SendOnly" | "Undelivered", _) => Some("actor"),
            Ty::Coll("Group", _) => Some("cluster.group"),
            Ty::Coll("Lub", _) => Some("lattice"),
            Ty::Coll("Max", _) => Some("lattice.max"),
            Ty::Coll("Locale", _) => Some("i18n"),
            Ty::Coll(_, _) => Some("collections.sorted_set"),
            Ty::Int | Ty::Float | Ty::BigInt | Ty::Bool | Ty::Fixed(_) => Some("num"),
            Ty::Option(_) | Ty::Result(..) => Some("result"),
            Ty::Foreign("Ptr" | "Owned", _) => Some("ptr"),
            Ty::Foreign("RawCell", _) => Some("raw_cell"),
            Ty::Foreign("Uninit", _) => Some("uninit"),
            _ => None,
        }
    }

    /// Binds the type parameters in `self` to the matching parts of `got`. A part already
    /// reported as an error binds its parameter to `Err` until a real type comes, so the call's
    /// result is an error too and not a free parameter (#3182).
    pub fn unify(&self, got: &Ty, map: &mut Vec<(String, Ty)>) {
        match (self, got) {
            (Ty::Param(n), t) if *t != Ty::Never => match map.iter_mut().find(|(m, _)| m == n) {
                None => map.push((n.clone(), t.clone())),
                Some((_, b)) if *b == Ty::Err => *b = t.clone(),
                Some(_) => {}
            },
            (_, Ty::Err | Ty::Never) => {}
            (Ty::List(a), Ty::List(b))
            | (Ty::View(a), Ty::View(b) | Ty::List(b) | Ty::MutView(b))
            | (Ty::MutView(a), Ty::MutView(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::Option(a), Ty::Option(b)) => a.unify(b, map),
            (Ty::Dict(a, b), Ty::Dict(c, d)) | (Ty::Result(a, b), Ty::Result(c, d)) => {
                a.unify(c, map);
                b.unify(d, map);
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => a.iter().zip(b).for_each(|(x, y)| x.unify(y, map)),
            (Ty::Inst(m, a), Ty::Inst(n, b)) | (Ty::Dyn(m, a), Ty::Dyn(n, b)) if m == n => {
                a.iter().zip(b).for_each(|(x, y)| x.unify(y, map))
            }
            (Ty::Coll(m, a), Ty::Coll(n, b)) | (Ty::Foreign(m, a), Ty::Foreign(n, b)) if m == n => {
                a.iter().zip(b).for_each(|(x, y)| x.unify(y, map))
            }
            (Ty::Fn(_, a, r, e, _), Ty::Fn(_, b, s, f, _)) => {
                a.iter().zip(b).for_each(|(x, y)| x.unify(y, map));
                r.unify(s, map);
                if let (Some(e), Some(f)) = (e, f) {
                    e.unify(f, map);
                }
            }
            (Ty::Option(a), b) => a.unify(b, map),
            (Ty::Array(a, x), Ty::Array(b, y)) => {
                for (p, q) in a.iter().zip(b) {
                    match (p, q) {
                        (Axis::Size(n), Axis::Size(v)) if !map.iter().any(|(m, _)| m == n) => {
                            map.push((n.clone(), Ty::Nat(v.clone())))
                        }
                        (Axis::Label(p), Axis::Label(q)) => p.unify(q, map),
                        _ => {}
                    }
                }
                x.unify(y, map);
            }
            _ => {}
        }
    }

    /// Whether `self` names a type parameter, which a call's arguments still bind.
    pub fn open(&self) -> bool {
        match self {
            Ty::Param(_) => true,
            Ty::List(t) | Ty::View(t) | Ty::MutView(t) | Ty::Set(t) | Ty::Option(t) => t.open(),
            Ty::Dict(a, b) | Ty::Result(a, b) => a.open() || b.open(),
            Ty::Tuple(ts)
            | Ty::Coll(_, ts)
            | Ty::Inst(_, ts)
            | Ty::Foreign(_, ts)
            | Ty::Dyn(_, ts) => ts.iter().any(Ty::open),
            Ty::Fn(_, ps, r, e, _) => {
                r.open() || ps.iter().any(Ty::open) || e.as_ref().is_some_and(|e| e.open())
            }
            Ty::Array(axes, t) => {
                t.open()
                    || axes.iter().any(|a| match a {
                        Axis::Size(n) => !n.starts_with(|c: char| c.is_ascii_digit()),
                        Axis::Label(l) => l.open(),
                    })
            }
            _ => false,
        }
    }

    pub fn mentions(&self, p: &str) -> bool {
        match self {
            Ty::Param(n) => n == p,
            Ty::List(t) | Ty::View(t) | Ty::MutView(t) | Ty::Set(t) | Ty::Option(t) => {
                t.mentions(p)
            }
            Ty::Dict(a, b) | Ty::Result(a, b) => a.mentions(p) || b.mentions(p),
            Ty::Tuple(ts)
            | Ty::Coll(_, ts)
            | Ty::Inst(_, ts)
            | Ty::Foreign(_, ts)
            | Ty::Dyn(_, ts) => ts.iter().any(|t| t.mentions(p)),
            Ty::Fn(_, ps, r, e, _) => {
                r.mentions(p)
                    || ps.iter().any(|t| t.mentions(p))
                    || e.as_ref().is_some_and(|e| e.mentions(p))
            }
            _ => false,
        }
    }

    pub fn subst(&self, map: &[(String, Ty)]) -> Ty {
        let s = |t: &Ty| Box::new(t.subst(map));
        match self {
            Ty::Param(n) => map
                .iter()
                .find(|(m, _)| m == n)
                .map_or_else(|| self.clone(), |(_, t)| t.clone()),
            Ty::List(t) => Ty::List(s(t)),
            Ty::View(t) => Ty::View(s(t)),
            Ty::MutView(t) => Ty::MutView(s(t)),
            Ty::Set(t) => Ty::Set(s(t)),
            Ty::Option(t) => Ty::Option(s(t)),
            Ty::Dict(k, v) => Ty::Dict(s(k), s(v)),
            Ty::Result(t, e) => Ty::Result(s(t), s(e)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.subst(map)).collect()),
            Ty::Coll(n, ts) => Ty::Coll(n, ts.iter().map(|t| t.subst(map)).collect()),
            Ty::Inst(n, ts) => Ty::Inst(n.clone(), ts.iter().map(|t| t.subst(map)).collect()),
            Ty::Foreign(n, ts) => Ty::Foreign(n, ts.iter().map(|t| t.subst(map)).collect()),
            Ty::Dyn(n, ts) => Ty::Dyn(n.clone(), ts.iter().map(|t| t.subst(map)).collect()),
            Ty::Fn(p, ps, r, e, u) => Ty::Fn(
                *p,
                ps.iter().map(|t| t.subst(map)).collect(),
                s(r),
                e.as_deref().map(s),
                u.clone(),
            ),
            Ty::Array(axes, t) => {
                let axes = axes
                    .iter()
                    .map(|a| match a {
                        Axis::Size(n) => match map.iter().find(|(m, _)| m == n) {
                            Some((_, Ty::Nat(v))) => Axis::Size(v.clone()),
                            _ => a.clone(),
                        },
                        Axis::Label(l) => Axis::Label(l.subst(map)),
                    })
                    .collect();
                Ty::Array(axes, s(t))
            }
            t => t.clone(),
        }
    }

    pub fn elem(&self) -> Option<&Ty> {
        match self {
            Ty::List(t) | Ty::View(t) | Ty::MutView(t) | Ty::Set(t) | Ty::Option(t) => Some(t),
            Ty::Coll(n, ts) if *n != "sorted_dict" => ts.first(),
            _ => None,
        }
    }
}

impl Ty {
    /// The type as Yan spells it (16.3); `Display` gives Yan Agent's spelling.
    pub fn yn(&self) -> String {
        let all = |ts: &[Ty]| ts.iter().map(Ty::yn).collect::<Vec<_>>().join(", ");
        let named = |n: &str| {
            type_name(n, Surface::Yag, Surface::Yn)
                .unwrap_or(n)
                .to_owned()
        };
        match self {
            Ty::Unit => "()".into(),
            Ty::List(t) => format!("List[{}]", t.yn()),
            Ty::View(t) => format!("View[{}]", t.yn()),
            Ty::MutView(t) => format!("MutView[{}]", t.yn()),
            Ty::Set(t) => format!("Set[{}]", t.yn()),
            Ty::Dict(k, v) => format!("Map[{}, {}]", k.yn(), v.yn()),
            Ty::Tuple(ts) => format!("({})", all(ts)),
            Ty::Coll(n, ts) | Ty::Foreign(n, ts) if ts.is_empty() => named(n),
            Ty::Coll(n, ts) | Ty::Foreign(n, ts) => format!("{}[{}]", named(n), all(ts)),
            Ty::Option(t) if matches!(**t, Ty::Union(_) | Ty::Fn(..)) => format!("({})?", t.yn()),
            Ty::Option(t) => format!("{}?", t.yn()),
            Ty::Result(t, e) => format!("Result[{}, {}]", t.yn(), e.canonical().yn()),
            Ty::Union(ts) => ts.iter().map(Ty::yn).collect::<Vec<_>>().join(" | "),
            Ty::Dyn(t, ts) if ts.is_empty() => format!("dyn {t}"),
            Ty::Dyn(t, ts) => format!("dyn {t}[{}]", all(ts)),
            Ty::Fn(p, ps, r, None, u) => {
                let u = crate::fn_uses::yn_suffix(u);
                format!("{p}({}) -> {}{u}", all(ps), r.yn())
            }
            Ty::Fn(p, ps, r, Some(e), u) => {
                let u = crate::fn_uses::yn_suffix(u);
                format!("{p}({}) -> {} fail {}{u}", all(ps), r.yn(), e.yn())
            }
            t => named(&t.to_string()),
        }
    }
}

impl std::fmt::Display for Ty {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Ty::Array(axes, t) => {
                write!(f, "Array[")?;
                for a in axes {
                    match a {
                        Axis::Size(n) => write!(f, "{n}, ")?,
                        Axis::Label(l) => write!(f, "{l}, ")?,
                    }
                }
                write!(f, "{t}]")
            }
            Ty::Int => write!(f, "int"),
            Ty::Float => write!(f, "float"),
            Ty::BigInt => write!(f, "bigint"),
            Ty::Bool => write!(f, "bool"),
            Ty::Str => write!(f, "str"),
            Ty::Char => write!(f, "char"),
            Ty::Fixed(n) => {
                let (signed, bits) = n.split_at(1);
                let base = match signed {
                    "i" => "int",
                    "u" => "uint",
                    _ => "float",
                };
                write!(f, "{base}{bits}")
            }
            Ty::Unit => write!(f, "None"),
            Ty::Never => write!(f, "Never"),
            Ty::Type => write!(f, "Type"),
            Ty::Err => write!(f, "?"),
            Ty::List(t) => write!(f, "list[{t}]"),
            Ty::View(t) => write!(f, "View[{t}]"),
            Ty::MutView(t) => write!(f, "MutView[{t}]"),
            Ty::StrView => write!(f, "StrView"),
            Ty::Dict(k, v) => write!(f, "dict[{k}, {v}]"),
            Ty::Set(t) => write!(f, "set[{t}]"),
            Ty::Foreign(n, ts) | Ty::Coll(n, ts) if ts.is_empty() => write!(f, "{n}"),
            Ty::Tuple(ts) | Ty::Coll(_, ts) | Ty::Foreign(_, ts) => {
                let name = match self {
                    Ty::Coll(n, _) | Ty::Foreign(n, _) => n,
                    _ => "tuple",
                };
                write!(f, "{name}[")?;
                for (i, t) in ts.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{t}")?;
                }
                write!(f, "]")
            }
            Ty::Dyn(t, ts) if ts.is_empty() => write!(f, "dyn {t}"),
            Ty::Dyn(t, ts) => {
                let ts: Vec<String> = ts.iter().map(Ty::to_string).collect();
                write!(f, "dyn {t}[{}]", ts.join(", "))
            }
            Ty::Option(t) => write!(f, "{t} | None"),
            Ty::Result(t, e) => write!(f, "Result[{t}, {}]", e.canonical()),
            Ty::Union(ts) => {
                let ts: Vec<String> = ts.iter().map(Ty::to_string).collect();
                write!(f, "{}", ts.join(" | "))
            }
            // The copy of a std type the module shadows, or a std type another holds the bare
            // name of, reads as the module path that names it, `encoding.EncodingError` (R1274,
            // #4110, #4145).
            Ty::Data(n) if crate::stdlib::is_std_path(n) => write!(f, "{}", &n["std.".len()..]),
            Ty::Data(n) | Ty::Param(n) | Ty::Nat(n) => write!(f, "{n}"),
            Ty::Inst(n, ts) => {
                let ts: Vec<String> = ts.iter().map(Ty::to_string).collect();
                write!(f, "{n}[{}]", ts.join(", "))
            }
            Ty::Fn(p, ps, r, e, u) => {
                let ps: Vec<String> = ps.iter().map(Ty::to_string).collect();
                write!(f, "{p}Callable[[{}], {r}", ps.join(", "))?;
                if let Some(e) = e {
                    write!(f, ", fail({e})")?;
                }
                write!(f, "{}]", crate::fn_uses::yag_suffix(u))
            }
        }
    }
}

/// Whether a function value failing with `have` may stand where one failing with `want` is
/// expected: a failure type is a result, so covariant, and each member it raises must be one the
/// expected type admits (4.6, R1339). A value that cannot fail fits any.
fn fail_fits(have: Option<&Ty>, want: Option<&Ty>) -> bool {
    let members = |t: &Ty| match t {
        Ty::Union(ms) => ms.clone(),
        t => vec![t.clone()],
    };
    match (have, want) {
        (None, _) | (Some(Ty::Err), _) | (_, Some(Ty::Err)) => true,
        (Some(_), None) => false,
        (Some(h), Some(w)) => {
            let w = members(w);
            members(h).iter().all(|m| w.iter().any(|n| m.fits(n)))
        }
    }
}

/// The sized scalars the elaborator lowers, by their Yan Core names (16.3).
pub fn fixed(name: &str) -> Option<&'static str> {
    const LOWERED: [&str; 9] = ["i8", "i16", "i32", "i128", "u8", "u16", "u32", "u64", "f32"];
    LOWERED.iter().find(|n| **n == name).copied().or_else(|| {
        yan_names::type_row(name, Surface::Yn)
            .map(|r| r.yir)
            .filter(|n| {
                n[1..]
                    .parse::<u8>()
                    .is_ok_and(|b| !matches!(b, 8 | 16 | 32 | 64))
            })
    })
}
