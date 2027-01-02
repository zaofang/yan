//! E320: the `kernel` profile (17.1, R320, R1712), on each `@kernel` function and every body it
//! reaches: functions, methods, std functions and those of other modules, which Yan Core has in
//! one graph with every call resolved. A rule names the bodies that break it, so a new rule is a
//! row of [`RULES`].

use std::collections::{BTreeSet, HashSet};

use yan_callgraph::{Edge, Graph};
use yan_core::ast::{FnDef, ItemKind, Module, Param, TArg, TParam, Type};
use yan_core::attrs::KERNEL;
use yan_core::path::{Node, walk_body};
use yan_diag::{Diagnostic, message};
use yan_std::intrinsics;

use super::{Globals, error, heap_use, inst, qualified};

/// What a kernel may reach.
struct Reach<'a, 'm> {
    g: &'a Globals<'m>,
    graph: Graph,
    unserved: &'a heap_use::Bodies,
    /// The generic bodies that a call gives a type no device has, by the calling body.
    given: Vec<(&'a str, &'a str)>,
}

/// Whether the body of this key breaks a rule.
type Broken = fn(&Reach, &str, &FnDef) -> bool;

/// Each rule's text, by its message key, in the order they are reported.
const RULES: [(&str, Broken); 7] = [
    ("profile.rule_capability_but_gpu", |_, _, f| {
        (f.params.iter()).any(|p| matches!(p, Param::Cap { ty, .. } if ty.path != ["Gpu"]))
    }),
    ("profile.rule_forbid_alloc", |r, k, _| r.unserved.needs(k)),
    ("profile.rule_forbid_rc", |_, _, f| calls(f, counts)),
    ("profile.rule_no_recursion", |r, k, _| {
        r.graph.recursive(k, &[])
    }),
    ("profile.rule_no_extern", |r, _, f| {
        calls(f, |p| r.g.foreign.contains_key(p))
    }),
    ("profile.rule_no_dyn", |_, _, f| {
        !std(f) && signature(f).any(indirect)
    }),
    ("profile.rule_gpu_types", |r, k, f| {
        !std(f)
            && (r.given.iter().any(|(_, to)| *to == k)
                || signature(f).any(|t| !r.on_device(t, &f.tparams, &mut HashSet::new())))
    }),
];

/// Whether `m` has a function the profile applies to.
pub(crate) fn any(m: &Module) -> bool {
    m.items.iter().any(marked)
}

fn marked(it: &yan_core::ast::Item) -> bool {
    it.attrs.iter().any(|a| a.name == KERNEL)
}

/// An operation of a reference count (5.7, R447).
fn counts(path: &str) -> bool {
    path.starts_with("std.") && path.ends_with(".share")
}

fn calls(f: &FnDef, hit: impl Fn(&str) -> bool) -> bool {
    let mut found = false;
    if let Some(b) = &f.body {
        walk_body(b, &mut |_, n| {
            found |= matches!(n, Node::Call(c) if hit(&c.path.join(".")));
        });
    }
    found
}

/// A function of std: its signature is the toolchain's, and what it does is checked as any body is.
fn std(f: &FnDef) -> bool {
    f.path.first().is_some_and(|p| p == "std")
}

fn signature(f: &FnDef) -> impl Iterator<Item = &Type> {
    (f.params.iter())
        .filter_map(|p| match p {
            Param::Value { ty, .. } => Some(ty),
            _ => None,
        })
        .chain([&f.ret])
}

/// A trait object or a function value: a call through one has no callee that the device can know.
fn indirect(t: &Type) -> bool {
    match t {
        Type::Dyn(_) | Type::Fn(_) => true,
        Type::Named(n) => (n.args.iter()).any(|a| matches!(a, TArg::Type(t) if indirect(t))),
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(indirect),
        Type::Refined { ty, .. } => indirect(ty),
    }
}

/// The types of std that a device has, scalars apart.
const CONTAINERS: [&str; 5] = ["Vec", "Array", "DeviceArray", "Tile", "Unit"];

impl Reach<'_, '_> {
    /// Whether `t` is a scalar, a container of those or a record or tuple of those. A type
    /// parameter of `own` is asked about where it is given, and an indirect type by its own rule.
    fn on_device(&self, t: &Type, own: &[TParam], seen: &mut HashSet<String>) -> bool {
        let n = match t {
            Type::Named(n) => n,
            Type::Tuple(ts) => return ts.iter().all(|t| self.on_device(t, own, seen)),
            Type::Refined { ty, .. } => return self.on_device(ty, own, seen),
            Type::Dyn(_) | Type::Fn(_) => return true,
            Type::Union(_) => return false,
        };
        let path = n.path.join(".");
        let args = |seen: &mut HashSet<String>| {
            (n.args.iter()).all(|a| !matches!(a, TArg::Type(t) if !self.on_device(t, own, seen)))
        };
        if let Some(r) = self.g.records.get(&path) {
            return args(seen)
                && (!seen.insert(path)
                    || (r.fields.iter()).all(|f| self.on_device(&f.ty, &r.tparams, seen)));
        }
        let name = path.as_str();
        let small = intrinsics::is_int(name) && !name.ends_with("128");
        let scalar = small || matches!(name, "bool" | "f16" | "bf16" | "f32" | "f64");
        scalar || ((own.iter().any(|p| p.name == name) || CONTAINERS.contains(&name)) && args(seen))
    }
}

/// E320 at each `@kernel` function of `m` for each rule and each body it reaches that breaks it.
/// `calls` are the generic calls and `bound` the body that each call through a bound runs, by the
/// caller that fixes its type, so the graph follows that method and no other of the name.
pub(super) fn check(
    g: &Globals,
    (file, src): (&str, &str),
    (calls, bound): (&[inst::GenericCall], &BTreeSet<(String, String)>),
    graph: &Graph,
    unserved: &heap_use::Bodies,
    module: &str,
) -> Vec<Diagnostic> {
    let mut exact = graph.without(Edge::Dyn);
    for (from, to) in bound {
        exact.add_fn(from, HashSet::from([(to.clone(), Edge::Call)]), Vec::new());
    }
    let mut all = Reach {
        g,
        graph: exact,
        unserved,
        given: Vec::new(),
    };
    let mut out = Vec::new();
    for it in g.ast.items.iter().filter(|it| marked(it)) {
        let ItemKind::Fn(k) = &it.kind else {
            continue;
        };
        let name = k.path.join(".");
        let reached: BTreeSet<String> = (all.graph.reachable([name.as_str()]).into_iter())
            .map(str::to_owned)
            .collect();
        all.given = (calls.iter())
            .filter(|c| reached.contains(&c.caller))
            .filter(|c| {
                let own = g.body(&c.caller).map_or(&[][..], |(_, f, _)| &f.tparams);
                (c.targs.iter().flatten()).any(
                    |a| matches!(a, TArg::Type(t) if !all.on_device(t, own, &mut HashSet::new())),
                )
            })
            .map(|c| (c.caller.as_str(), c.callee.as_str()))
            .collect();
        let bodies = reached.iter().filter_map(|k| Some((k, g.body(k)?.1)));
        for (rule, broken) in RULES {
            for (key, _) in bodies.clone().filter(|(k, f)| broken(&all, k, f)) {
                let at = if *key == name {
                    String::new()
                } else {
                    message("profile.in_callee", &[("by", key)])
                };
                let msg = message(
                    "profile.kernel_breaks_profile",
                    &[
                        ("name", &name),
                        ("profile", KERNEL),
                        ("rule", &message(rule, &[])),
                        ("at", &at),
                    ],
                );
                let item = qualified(module, &name);
                out.push(error(file, src, &item, "E320", k.name_span, msg));
            }
        }
    }
    out
}
