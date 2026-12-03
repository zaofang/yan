//! Impl methods and trait default bodies as call-graph nodes (#2739). Each body enters
//! `yan_callgraph::Graph` under the key a call resolves to: `Type.m` for a method of an impl
//! for `Type` (the interpreter's key for the same body), `Trait.m` for a trait's default body.
//! A call the elaborator resolved (`W.work(..)`), or whose receiver has a module type with that
//! method, is a `Call` edge to one key. A call through a bound or a `dyn` value has no static
//! target: it is a `Dyn` edge to every body of that method the module has (class hierarchy
//! analysis), which E714 and E318 follow and E602 does not (decision #2747).

use std::collections::{BTreeMap, HashMap};

use super::{Cx, Edge, base, type_text};
use yan_core::ast::{Arg, Atom, Call, FnDef, Item, ItemKind, Type};

/// The module's method bodies by key, and which bodies a method name can reach.
#[derive(Default)]
pub(crate) struct Methods<'m> {
    /// Each body by its graph key, in key order.
    pub defs: BTreeMap<String, &'m FnDef>,
    /// A method's name to its bodies: the trait it belongs to, if any, and the body's key.
    by_name: HashMap<String, Vec<(Option<String>, String)>>,
}

/// The graph key of method `f` of an impl for `for_ty`.
pub(crate) fn impl_key(for_ty: &Type, f: &FnDef) -> String {
    let ty = base(for_ty).map_or_else(|| type_text(for_ty), str::to_owned);
    format!("{ty}.{}", f.path.join("."))
}

impl<'m> Methods<'m> {
    pub(crate) fn new(items: &'m [Item]) -> Self {
        let mut m = Methods::default();
        for it in items {
            match &it.kind {
                ItemKind::Impl(i) => {
                    let tr = i.trait_.path.join(".");
                    for f in &i.fns {
                        m.add(
                            (!tr.is_empty()).then(|| tr.clone()),
                            impl_key(&i.for_ty, f),
                            f,
                        );
                    }
                }
                ItemKind::Trait(t) => {
                    let tr = t.path.join(".");
                    for f in t.sigs.iter().filter(|f| f.body.is_some()) {
                        m.add(Some(tr.clone()), format!("{tr}.{}", f.path.join(".")), f);
                    }
                }
                _ => {}
            }
        }
        m
    }

    fn add(&mut self, tr: Option<String>, key: String, f: &'m FnDef) {
        let name = f.path.join(".");
        self.by_name
            .entry(name)
            .or_default()
            .push((tr, key.clone()));
        self.defs.insert(key, f);
    }

    /// The bodies a call of `name` reaches, and how; `receiver` is the type of its first
    /// argument when known. `module` is stripped from a qualified name.
    pub(crate) fn targets(
        &self,
        module: &str,
        name: &str,
        receiver: Option<&Type>,
    ) -> Vec<(String, Edge)> {
        let name = name.strip_prefix(&format!("{module}.")).unwrap_or(name);
        let (qual, m) = match name.rsplit_once('.') {
            Some((q, m)) => (Some(q), m),
            None => (None, name),
        };
        let Some(bodies) = self.by_name.get(m) else {
            return Vec::new();
        };
        let is_trait = |q: &str| bodies.iter().any(|(t, _)| t.as_deref() == Some(q));
        match qual {
            // `W.work`: the elaborator resolved the call to the impl for `W`.
            Some(q) if !is_trait(q) => {
                return self
                    .defs
                    .contains_key(name)
                    .then(|| (name.to_owned(), Edge::Call))
                    .into_iter()
                    .collect();
            }
            _ => {}
        }
        // `work(let x)` or `Work.work(let x)`: dispatched on the receiver.
        let of_trait = |t: &Option<String>| qual.is_none() || t.as_deref() == qual;
        if let Some(key) = receiver
            .and_then(base)
            .map(|b| format!("{b}.{m}"))
            .filter(|k| bodies.iter().any(|(t, b)| b == k && of_trait(t)))
        {
            return vec![(key, Edge::Call)];
        }
        bodies
            .iter()
            .filter(|(t, _)| of_trait(t))
            .map(|(_, k)| (k.clone(), Edge::Dyn))
            .collect()
    }
}

impl Cx<'_, '_> {
    /// The method bodies `c` reaches (#2739).
    pub(crate) fn method_targets(&self, c: &Call) -> Vec<(String, Edge)> {
        // The receiver is the first value argument; capabilities come first.
        let receiver = match c.args.iter().find(|a| matches!(a, Arg::Value(..))) {
            Some(Arg::Value(_, Atom::Name(n, _), _)) => self.env.get(n).and_then(|b| b.ty.as_ref()),
            _ => None,
        };
        self.g
            .methods
            .targets(&self.g.module, &c.path.join("."), receiver)
    }

    /// Records the edges of a call of a method body, and its task roots in a `par` branch.
    pub(crate) fn method_call(&mut self, c: &Call) {
        for (key, edge) in self.method_targets(c) {
            if self.task_depth > 0 {
                self.task_calls.insert(key.clone());
            }
            let edge = if edge == Edge::Call { self.edge } else { edge };
            self.callees.insert((key, edge));
        }
    }
}

#[cfg(test)]
mod tests {
    fn codes(body: &str, release: bool, code: &str) -> Vec<u32> {
        let src = format!("module t\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(
            d.is_empty(),
            "{:?}",
            d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
        );
        let mut out: Vec<u32> = super::super::check_in("t.yir", &src, &m.expect("parses"), release)
            .into_iter()
            .filter(|d| d.code == code)
            .map(|d| d.span.line)
            .collect();
        out.sort_unstable();
        out
    }

    /// `leaf` holds an initializer that prints (line 11 after the module line); `W.work` and `Box.work` call it.
    const TYPES: &str = "fn init(cap io: Io) -> i64 {
    std.io.print(cap io, let \"init\")
    ret 1
}
fn leaf(cap io: Io, let o: Once[i64]) -> i64 {
    let f: Fn() -> i64 = fn []() -> i64 {
        let v: i64 = init(cap io)
        ret v
    }
    let r: i64 = std.sync.once.get_or_init[i64](let o, let f)
    ret r
}
record W { n: i64 }
record Box[T: Type] { v: T }
trait Work {
    fn work(let self: Self, let o: Once[i64]) -> Unit
}
impl Work for W {
    fn work(cap io: Io, let self: W, let o: Once[i64]) -> Unit {
        let r: i64 = leaf(cap io, let o)
        ret ()
    }
}
impl[T: Type] Work for Box[T] {
    fn work(cap io: Io, let self: Box[T], let o: Once[i64]) -> Unit {
        let r: i64 = leaf(cap io, let o)
        ret ()
    }
}
";

    fn in_par(setup: &str, call: &str) -> String {
        format!(
            "{TYPES}fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
{setup}    par {{
        {{
            {call}
        }}
        {{
            std.io.print(cap io, let \"b\")
        }}
    }}
    ret ()
}}
"
        )
    }

    #[test]
    fn a_call_resolves_to_one_body_or_dispatches_to_each() {
        use super::{Edge, Methods};
        use yan_core::ast::{Named, Type};
        let src = format!("module t\n{TYPES}");
        let m = yan_core::parse("t.yir", &src).0.expect("parses");
        let ms = Methods::new(&m.items);
        let ty = |n: &str| {
            Type::Named(Named {
                path: vec![n.to_owned()],
                args: Vec::new(),
            })
        };
        let call = |k: &str| vec![(k.to_owned(), Edge::Call)];
        assert_eq!(ms.targets("t", "W.work", None), call("W.work"));
        assert_eq!(ms.targets("t", "t.Box.work", None), call("Box.work"));
        assert_eq!(ms.targets("t", "work", Some(&ty("Box"))), call("Box.work"));
        assert_eq!(ms.targets("t", "Work.work", Some(&ty("W"))), call("W.work"));
        let mut dyns = ms.targets("t", "Work.work", Some(&ty("T")));
        dyns.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let each = [("Box.work", Edge::Dyn), ("W.work", Edge::Dyn)];
        assert_eq!(dyns, each.map(|(k, e)| (k.to_owned(), e)));
        assert!(ms.targets("t", "V.work", None).is_empty());
        assert!(ms.targets("t", "leaf", None).is_empty());
    }

    #[test]
    fn a_task_reaches_an_initializer_through_a_method() {
        let w = "    let w: W = W { n: 1 }\n";
        let resolved = in_par(w, "W.work(cap io, let w, let o)");
        assert_eq!(codes(&resolved, false, "E714"), [11]);
        // A generic receiver's call is dispatched on its type, `Box.work`.
        let b = "    let b: Box[i64] = Box[i64] { v: 1 }\n";
        let dispatched = in_par(b, "work(cap io, let b, let o)");
        assert_eq!(codes(&dispatched, false, "E714"), [11]);
    }

    #[test]
    fn a_call_through_a_bound_reaches_every_body_of_the_method() {
        let src = format!(
            "{TYPES}fn run[T: Type is Work](cap io: Io, let x: T, let o: Once[i64]) -> Unit {{
    Work.work(cap io, let x, let o)
    ret ()
}}
fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    let w: W = W {{ n: 1 }}
    par {{
        {{
            run[W](cap io, let w, let o)
        }}
        {{
            std.io.print(cap io, let \"b\")
        }}
    }}
    ret ()
}}
"
        );
        assert_eq!(codes(&src, false, "E714"), [11]);
    }

    #[test]
    fn a_method_called_outside_every_task_is_not_checked() {
        let src = format!(
            "{TYPES}fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    let w: W = W {{ n: 1 }}
    W.work(cap io, let w, let o)
    W.work(cap io, let w, let o)
    ret ()
}}
"
        );
        assert!(codes(&src, false, "E714").is_empty());
    }

    #[test]
    fn recursion_through_a_method_needs_decreases_but_dispatch_is_not_recursion() {
        let src = "record W { n: i64 }
trait Step {
    fn step(let self: Self, let k: i64) -> i64
}
impl Step for W {
    fn step(let self: W, let k: i64) -> i64 {
        let r: i64 = f(let k)
        ret r
    }
}
fn f(let k: i64) -> i64
    requires ge_i64(let k, let 0)
{
    let w: W = W { n: 1 }
    let r: i64 = W.step(let w, let k)
    ret r
}
record V { n: i64 }
impl Step for V {
    fn step(let self: V, let k: i64) -> i64 {
        let r: i64 = g[V](let self)
        ret r
    }
}
fn g[T: Type is Step](let x: T) -> i64 {
    let r: i64 = Step.step(let x, let 1)
    ret r
}
";
        // `W.step` and `f` call each other; `g` and `V.step` meet only through `g`'s dispatched
        // call, which is not a cycle through function bodies.
        assert_eq!(codes(src, false, "E602"), [7, 12]);
    }

    #[test]
    fn release_reaches_toolchain_through_a_method() {
        let src = "record W { n: i64 }
trait Ask {
    fn ask(let self: Self) -> i64
}
impl Ask for W {
    fn ask(cap toolchain: Toolchain, let self: W) -> i64 {
        ret 0
    }
}
fn main(cap toolchain: Toolchain) -> i64 {
    let w: W = W { n: 1 }
    let n: i64 = W.ask(cap toolchain, let w)
    ret n
}
";
        assert_eq!(codes(src, true, "E318"), [7, 11]);
        assert!(codes(src, false, "E318").is_empty());
    }
}
