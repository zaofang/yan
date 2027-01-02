//! What a body does before a handler of `alloc` is bound (5.5, 7.3): the first expression that
//! needs memory outside every `with alloc = ...` block, and the bodies it calls there. Platform
//! `freestanding` has no other heap (`freestanding`).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::mem;

use yan_callgraph::{Edge, Graph};
use yan_core::ast::*;
use yan_core::sharing::built_in_type;
use yan_core::target::Target;
use yan_diag::Span;
use yan_std::{Tier, intrinsics, registry};

use super::{Cx, Kind, own};

/// The heap functions of `std.ptr`, which `Global` serves its blocks from: of the `core` tier,
/// and yet the handler of `alloc` is where their blocks come from.
const HEAP: [&str; 2] = ["std.ptr.heap_alloc", "std.ptr.heap_remap"];

/// The function that makes the handler of `alloc` of an allocator (RFC 0249).
const SERVING: &str = "mem.serving";

/// Std types that hold no memory whatever their arguments are.
const BARE: [&str; 11] = [
    "Ptr", "Addr", "Vec", "Duration", "Instant", "Ordering", "Never", "View", "MutView", "StrView",
    "Ref",
];

/// Std types that hold memory where an argument does.
const OF_ARGS: [&str; 4] = ["Option", "Result", "RawCell", "Uninit"];

/// Std types that hold no function, or none that their arguments do not. A `Ptr` is one: `unsafe`
/// code can put a function behind it under another type.
const NO_FN: [&str; 28] = [
    "Str",
    "Bytes",
    "BigInt",
    "Addr",
    "Duration",
    "Instant",
    "Ordering",
    "Never",
    "StrView",
    "List",
    "Dict",
    "Set",
    "Array",
    "Vec",
    "Range",
    "Option",
    "Result",
    "Ptr",
    "View",
    "MutView",
    "Ref",
    "Arena",
    "Cell",
    "RawCell",
    "Uninit",
    "Atomic",
    "Mutex",
    "MutexGuard",
];

/// The types of a module that hold no block of `alloc`, in a field or a payload, those that may
/// hold a function, and the constructors that box a field: one whose type leads back to its own
/// (5.1).
pub(crate) struct Bare {
    types: HashSet<String>,
    /// The module's types by whether a value may hold a function that its arguments do not.
    fns: HashMap<String, bool>,
    boxes: HashSet<String>,
    /// Whether a function can be kept in a `lazy` item, which outlives every block.
    lazy_fn: bool,
    /// Whether the target has memory for `Global` that no handler gives (R1622).
    global: bool,
}

impl Bare {
    pub(crate) fn new(m: &Module) -> Self {
        let last = |p: &Path| p.last().cloned().unwrap_or_default();
        // Each constructor's type, name and fields.
        let mut ctors: Vec<(String, String, Vec<&Type>)> = Vec::new();
        for it in &m.items {
            match &it.kind {
                ItemKind::Record(r) => {
                    let n = last(&r.path);
                    ctors.push((n.clone(), n, r.fields.iter().map(|f| &f.ty).collect()));
                }
                ItemKind::Sum(s) => ctors.extend(s.variants.iter().map(|v| {
                    let fields = v.fields.iter().flatten().map(|f| &f.ty);
                    (last(&s.path), v.name.clone(), fields.collect())
                })),
                ItemKind::Newtype(n) => ctors.push((last(&n.path), last(&n.path), vec![&n.ty])),
                _ => {}
            }
        }
        let mut bare = Bare {
            types: HashSet::new(),
            fns: ctors.iter().map(|(t, ..)| (t.clone(), false)).collect(),
            boxes: HashSet::new(),
            lazy_fn: false,
            global: (Target::current().freestanding.as_ref()).is_some_and(|b| b.memory_grows),
        };
        let params: HashMap<String, &[TParam]> = (m.items.iter())
            .filter_map(|it| match &it.kind {
                ItemKind::Record(r) => Some((last(&r.path), r.tparams.as_slice())),
                ItemKind::Sum(s) => Some((last(&s.path), s.tparams.as_slice())),
                _ => None,
            })
            .collect();
        // The least fixed point here too: a type holds one if a field leads to one.
        while let Some(t) = (ctors.iter())
            .filter(|(t, ..)| !bare.fns[t])
            .find(|(t, _, fs)| {
                let own = params.get(t).copied().unwrap_or_default();
                fs.iter().any(|f| bare.holds_fn(f, own))
            })
            .map(|(t, ..)| t.clone())
        {
            bare.fns.insert(t, true);
        }
        bare.lazy_fn = (m.items.iter())
            .any(|it| matches!(&it.kind, ItemKind::Lazy(l) if bare.holds_fn(&l.ty, &[])));
        // The least fixed point, so a type that leads back to itself is not in it.
        let names: BTreeSet<&String> = ctors.iter().map(|(t, ..)| t).collect();
        loop {
            let holds_none = |t: &String| {
                let own = ctors.iter().filter(|(o, ..)| o == t);
                own.flat_map(|(_, _, fs)| fs).all(|f| bare.holds_none(f))
            };
            let more: Vec<String> = (names.iter())
                .filter(|t| !bare.types.contains(**t) && holds_none(t))
                .map(|t| (*t).clone())
                .collect();
            if more.is_empty() {
                break;
            }
            bare.types.extend(more);
        }
        for (owner, name, fields) in &ctors {
            // Every type a field of this constructor leads to.
            let mut led: HashSet<String> = HashSet::new();
            let mut left = fields.clone();
            while let Some(t) = left.pop() {
                for (o, ..) in &ctors {
                    if !led.contains(o) && own::mentions(t, &HashSet::from([o.clone()])) {
                        led.insert(o.clone());
                        left.extend(
                            (ctors.iter())
                                .filter(|(p, ..)| p == o)
                                .flat_map(|(_, _, f)| f),
                        );
                    }
                }
            }
            if led.contains(owner) {
                bare.boxes.insert(name.clone());
            }
        }
        bare
    }

    /// Whether a value of type `t` may hold a function, or something that runs later as one does.
    /// The type parameters `own` stand for arguments, which are asked about where they are given.
    fn holds_fn(&self, t: &Type, own: &[TParam]) -> bool {
        match t {
            Type::Named(n) => {
                let args =
                    || (n.args.iter()).any(|a| matches!(a, TArg::Type(t) if self.holds_fn(t, own)));
                match n.path.as_slice() {
                    [p] if own.iter().any(|q| q.name == *p) => false,
                    [b] if intrinsics::is_int(b) || own::COPY_SCALARS.contains(&b.as_str()) => {
                        false
                    }
                    path => {
                        let known = path.last().and_then(|b| self.fns.get(b)).copied();
                        let std = || !matches!(path, [b] if NO_FN.contains(&b.as_str()));
                        known.unwrap_or_else(std) || args()
                    }
                }
            }
            Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| self.holds_fn(t, own)),
            Type::Refined { ty, .. } => self.holds_fn(ty, own),
            Type::Dyn(_) | Type::Fn(_) => true,
        }
    }

    /// Whether no value of type `t` holds a block. A closure's captures count where it is made.
    fn holds_none(&self, t: &Type) -> bool {
        match t {
            Type::Named(n) => {
                let args =
                    || (n.args.iter()).all(|a| !matches!(a, TArg::Type(t) if !self.holds_none(t)));
                match n.path.as_slice() {
                    _ if n.path.last().is_some_and(|b| self.types.contains(b)) => args(),
                    [b] if OF_ARGS.contains(&b.as_str()) => args(),
                    [b] => {
                        intrinsics::is_int(b)
                            || own::COPY_SCALARS.contains(&b.as_str())
                            || BARE.contains(&b.as_str())
                    }
                    _ => false,
                }
            }
            Type::Tuple(ts) | Type::Union(ts) => ts.iter().all(|t| self.holds_none(t)),
            Type::Refined { ty, .. } => self.holds_none(ty),
            Type::Dyn(_) => false,
            Type::Fn(_) => true,
        }
    }
}

/// What each body of a module does outside every `with alloc = ...` block.
#[derive(Default)]
pub(crate) struct Bodies {
    /// The first expression that needs memory and the item it is in, by the body's key.
    first: HashMap<String, (Span, String)>,
    calls: Graph,
}

impl Bodies {
    pub(crate) fn add(
        &mut self,
        key: &str,
        item: &str,
        own: &Unserved,
        callees: &HashSet<(String, Edge)>,
    ) {
        let mut to = callees.clone();
        to.extend(own.made.callees.iter().cloned());
        if !own.handlers.is_empty() {
            to.retain(|(k, _)| k != SERVING);
            to.extend(own.handlers.iter().cloned());
        }
        self.calls.add_fn(key, to, Vec::new());
        if let Some(at) = own.made.first {
            (self.first.entry(key.to_owned())).or_insert((at, item.to_owned()));
        }
    }

    /// Whether the body `key` itself needs memory outside every such block.
    pub(crate) fn needs(&self, key: &str) -> bool {
        self.first.contains_key(key)
    }

    /// The first expression that needs memory in each body that `main` reaches along calls made
    /// outside every such block, in source order.
    pub(crate) fn reached(&self) -> Vec<&(Span, String)> {
        let mut out: Vec<_> = (self.calls.reachable(["main"]).into_iter())
            .filter_map(|k| self.first.get(k))
            .collect();
        out.sort_by_key(|(at, _)| (at.line, at.col));
        out
    }
}

/// What a function that is made and may be called later does with the handler of `alloc` it is
/// called under: a closure, or a value of a generator.
#[derive(Clone, Default)]
struct Made {
    /// The first expression that needs memory.
    first: Option<Span>,
    callees: HashSet<(String, Edge)>,
}

impl Made {
    fn join(&mut self, other: Made) {
        self.note(other.first);
        self.callees.extend(other.callees);
    }

    fn note(&mut self, at: Option<Span>) {
        let line = |s: &Span| (s.line, s.col);
        self.first = self.first.into_iter().chain(at).min_by_key(line);
    }
}

/// A `with alloc = ...` block that the walk is in.
#[derive(Default)]
struct Served {
    /// The bindings and the join points from outside it.
    outer: HashSet<yan_flow::Binding>,
    jps: HashSet<Name>,
    /// Whether a function that is made in it may be called after it: something that may hold one
    /// is written, or handed to a call, that outlives the block.
    leaves: bool,
    /// The functions made in it.
    made: Made,
}

/// What one body does outside every `with alloc = ...` block.
#[derive(Default)]
pub(crate) struct Unserved {
    /// What it does itself, and the functions it makes and names as values; the bodies it calls
    /// are in `Cx::callees`.
    made: Made,
    /// The blocks of `with alloc = ...` that the walk is in.
    blocks: Vec<Served>,
    /// The bodies called in the blocks of `with alloc = ...`, which are not.
    pub(crate) served: HashSet<(String, Edge)>,
    /// The operations of the allocators bound, in place of [`SERVING`], which reaches every
    /// allocator of the module.
    handlers: HashSet<(String, Edge)>,
}

impl Cx<'_, '_> {
    /// Runs `body`, the block of `with alloc = ...`: nothing in it is unserved, but for a function
    /// made in it that can leave it, since its body runs where it is called.
    pub(crate) fn served(&mut self, body: impl FnOnce(&mut Self)) {
        let Some(bare) = &self.g.bare else {
            return body(self);
        };
        let outside = mem::take(&mut self.callees);
        self.unserved.blocks.push(Served {
            outer: self.env.values().map(|b| b.id).collect(),
            jps: self.jps.keys().cloned().collect(),
            leaves: bare.lazy_fn || self.fail.as_ref().is_some_and(|t| bare.holds_fn(t, &[])),
            made: Made::default(),
        });
        body(self);
        let block = self.unserved.blocks.pop();
        let inside = mem::replace(&mut self.callees, outside);
        self.unserved.served.extend(inside);
        if let Some(b) = block.filter(|b| b.leaves) {
            let outer = self.unserved.blocks.last_mut().map(|o| &mut o.made);
            outer.unwrap_or(&mut self.unserved.made).join(b.made);
        }
    }

    /// Runs `body`, the walk of a closure's body: made in a block of `with alloc = ...`, it is
    /// called there or, if it can leave, under another handler.
    pub(crate) fn makes(&mut self, body: impl FnOnce(&mut Self)) {
        if self.unserved.blocks.is_empty() {
            return body(self);
        }
        let blocks = mem::take(&mut self.unserved.blocks);
        let own = mem::take(&mut self.unserved.made);
        let outside = mem::take(&mut self.callees);
        body(self);
        let inside = mem::replace(&mut self.callees, outside);
        let mut made = mem::replace(&mut self.unserved.made, own);
        self.unserved.blocks = blocks;
        made.callees.extend(inside.iter().cloned());
        self.callees.extend(inside);
        self.made(made);
    }

    fn made(&mut self, made: Made) {
        let block = self.unserved.blocks.last_mut().map(|b| &mut b.made);
        block.unwrap_or(&mut self.unserved.made).join(made);
    }

    /// Notes the body `key`, which runs after it is named or called here: a function of the module
    /// used as a value, or a generator.
    pub(crate) fn made_of(&mut self, key: &str) {
        if self.g.bare.is_some() {
            self.made(Made {
                first: None,
                callees: HashSet::from([(key.to_owned(), Edge::Dyn)]),
            });
        }
    }

    /// Notes a use of the binding `n`: one from outside a block that may hold a function can take
    /// one out of it. A function that the block only reads can if a parameter may hold one, since
    /// it may store what it is given.
    pub(crate) fn outer_used(&mut self, n: &Name, written: bool) {
        let (Some(bare), Some(b)) = (&self.g.bare, self.env.get(n)) else {
            return;
        };
        let takes = match (&b.ty, b.kind == Kind::Cap) {
            (Some(Type::Named(t)), true) => !built_in_type(&t.path.join(".")),
            (_, true) => true,
            (Some(Type::Fn(f)), _) => {
                written || f.params.iter().any(|(_, t)| bare.holds_fn(t, &[]))
            }
            (Some(t), _) => bare.holds_fn(t, &[]),
            (None, _) => true,
        };
        if takes {
            let blocks = self.unserved.blocks.iter_mut();
            (blocks.filter(|s| s.outer.contains(&b.id))).for_each(|s| s.leaves = true);
        }
    }

    /// Notes that a value of type `t` leaves the blocks the walk is in, all of them or, for the
    /// argument of a jump, those that the join point `to` is outside.
    pub(crate) fn taken_out(&mut self, t: Option<&Type>, to: Option<&Name>) {
        let Some(bare) = &self.g.bare else {
            return;
        };
        if t.is_none_or(|t| bare.holds_fn(t, &[])) {
            let blocks = self.unserved.blocks.iter_mut();
            (blocks.filter(|s| to.is_none_or(|j| s.jps.contains(j)))).for_each(|s| s.leaves = true);
        }
    }

    /// [`Self::taken_out`] of the value of `a`.
    pub(crate) fn atom_taken_out(&mut self, a: &Atom, to: Option<&Name>) {
        if let Atom::Name(n, _) = a
            && !self.unserved.blocks.is_empty()
        {
            let t = self.root_ty(n);
            self.taken_out(t.as_ref(), to);
        }
    }

    /// What the platform's lack of a heap is checked against, where no handler of `alloc` is bound.
    fn bare(&self) -> Option<&Bare> {
        (self.g.bare.as_ref()).filter(|_| self.unserved.blocks.is_empty())
    }

    pub(crate) fn needs_heap(&mut self, at: Span) {
        if self.bare().is_some() {
            self.unserved.made.note(Some(at));
        }
    }

    /// Notes a copy of a value of type `t`.
    pub(crate) fn copy_unserved(&mut self, t: &Type, at: Span) {
        if self.bare().is_some_and(|b| !b.holds_none(t)) {
            self.needs_heap(at);
        }
    }

    /// Notes `rhs`, a value made at `at`, if it boxes: a `dyn` value, a constructor of a type that
    /// leads back to itself, or a closure over a value that holds a block, which it copies.
    pub(crate) fn box_unserved(&mut self, rhs: &Rhs, at: Span) {
        let Some(bare) = self.bare() else {
            return;
        };
        let needs = match rhs {
            Rhs::Dyn { .. } => true,
            Rhs::Ctor(Ctor::Named { path, .. }) => {
                (path.last()).is_some_and(|n| bare.boxes.contains(n))
            }
            Rhs::Closure(c) => (c.captures.iter()).any(|(cv, n, _)| {
                let t = self.env.get(n).and_then(|b| b.ty.as_ref());
                *cv != Conv::Inout && t.is_none_or(|t| !bare.holds_none(t))
            }),
            _ => false,
        };
        if needs {
            self.needs_heap(at);
        }
    }

    /// Notes the call `c` of the body `key`: one that binds an allocator runs that one's
    /// operations, with the handler bound outside.
    pub(crate) fn handler_unserved(&mut self, c: &Call, key: &str) {
        if key == SERVING
            && self.bare().is_some()
            && let [TArg::Type(Type::Named(t))] = c.targs.as_slice()
        {
            for op in ["alloc", "resize", "remap", "free"] {
                let name = format!("{}.{op}", t.path.join("."));
                let to = self.g.methods.targets(&self.g.module, &name, None);
                self.unserved.handlers.extend(to);
            }
        }
    }

    /// Notes the call `c` of a std function with result `ret`: one of the `alloc` tier needs
    /// memory if its result or an argument it changes may hold a block, and one of the `core`
    /// tier needs none (17.1), but for the heap itself. An operation of a capability runs a
    /// handler of the module for it.
    pub(crate) fn std_call_unserved(&mut self, c: &Call, name: &str, ret: Option<&Type>) {
        let Some(bare) = self.bare() else {
            return;
        };
        if let Some(cap) = (registry::id(name)).and_then(|id| registry::entry(id).capability) {
            let op = format!("{cap}.{}", c.path.last().map_or("", String::as_str));
            let to = self.g.methods.targets(&self.g.module, &op, None);
            self.callees.extend(to);
            return;
        }
        let holds = |t: Option<&Type>| t.is_none_or(|t| !bare.holds_none(t));
        let needs = match super::freestanding::std_module(&c.path) {
            Some((_, Tier::Alloc)) => {
                holds(ret)
                    || (c.args.iter()).any(|a| match a {
                        Arg::Value(Conv::Inout, Atom::Name(n, _), _) => {
                            holds(self.env.get(n).and_then(|b| b.ty.as_ref()))
                        }
                        Arg::Place(..) => true,
                        _ => false,
                    })
            }
            _ => HEAP.contains(&name) && !bare.global,
        };
        if needs {
            self.needs_heap(c.span);
        }
    }
}
