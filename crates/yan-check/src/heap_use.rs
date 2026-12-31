//! What a body does before a handler of `alloc` is bound (5.5, 7.3): the first expression that
//! needs memory outside every `with alloc = ...` block, and the bodies it calls there. Platform
//! `freestanding` has no other heap (`freestanding`).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::mem;

use yan_callgraph::{Edge, Graph};
use yan_core::ast::*;
use yan_diag::Span;
use yan_std::{Tier, intrinsics, registry};

use super::{Cx, own};

/// The heap functions of `std.ptr`, which `Global` serves its blocks from: of the `core` tier,
/// and yet the handler of `alloc` is where their blocks come from.
const HEAP: [&str; 2] = ["std.ptr.heap_alloc", "std.ptr.heap_remap"];

/// The function that makes the handler of `alloc` of an allocator (RFC 0249).
const SERVING: &str = "mem.serving";

/// Std types that hold no memory whatever their arguments are.
const BARE: [&str; 12] = [
    "Ptr", "Addr", "RawCell", "Vec", "Duration", "Instant", "Ordering", "Never", "View", "MutView",
    "StrView", "Ref",
];

/// Std types that hold memory where an argument does.
const OF_ARGS: [&str; 2] = ["Option", "Result"];

/// The types of a module that hold no block of `alloc`, in a field or a payload, and the
/// constructors that box a field: one whose type leads back to its own (5.1).
pub(crate) struct Bare {
    types: HashSet<String>,
    boxes: HashSet<String>,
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
            boxes: HashSet::new(),
        };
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
        if !own.handlers.is_empty() {
            to.retain(|(k, _)| k != SERVING);
            to.extend(own.handlers.iter().cloned());
        }
        self.calls.add_fn(key, to, Vec::new());
        if let Some(at) = own.first {
            (self.first.entry(key.to_owned())).or_insert((at, item.to_owned()));
        }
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

/// What one body does outside every `with alloc = ...` block.
#[derive(Default)]
pub(crate) struct Unserved {
    /// The first expression that needs memory.
    pub(crate) first: Option<Span>,
    /// The bodies called in the blocks of `with alloc = ...`, which are not.
    pub(crate) served: HashSet<(String, Edge)>,
    /// The operations of the allocators bound, in place of [`SERVING`], which reaches every
    /// allocator of the module.
    handlers: HashSet<(String, Edge)>,
}

impl Cx<'_, '_> {
    /// Runs `body`, the block of `with alloc = ...`: nothing in it is unserved.
    pub(crate) fn served(&mut self, body: impl FnOnce(&mut Self)) {
        let outside = mem::take(&mut self.callees);
        self.served_depth += 1;
        body(self);
        self.served_depth -= 1;
        let inside = mem::replace(&mut self.callees, outside);
        self.unserved.served.extend(inside);
    }

    /// What the platform's lack of a heap is checked against, where no handler of `alloc` is bound.
    fn bare(&self) -> Option<&Bare> {
        self.g.bare.as_ref().filter(|_| self.served_depth == 0)
    }

    pub(crate) fn needs_heap(&mut self, at: Span) {
        if self.bare().is_some() {
            let first = self.unserved.first.get_or_insert(at);
            if (at.line, at.col) < (first.line, first.col) {
                *first = at;
            }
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
            _ => HEAP.contains(&name),
        };
        if needs {
            self.needs_heap(c.span);
        }
    }
}
