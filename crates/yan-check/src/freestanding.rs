//! A program for platform `freestanding` (7.3, 17.1): no handler is bound before `main`, and
//! nothing it reaches is of the `std` tier.

use std::collections::HashSet;

use yan_callgraph::Graph;
use yan_core::ast::{
    Arg, Atom, Call, Conv, FnDef, ItemKind, Named, Param, Pat, Rhs, Stmt, StmtKind,
};
use yan_core::path::{Node, walk, walk_body};
use yan_core::sharing::built_in_type;
use yan_core::target::Target;
use yan_diag::{Diagnostic, message};
use yan_std::Tier;

use super::{Globals, error, heap_use};

/// Capabilities no handler serves: markers without operations (7.1).
const MARKERS: [&str; 2] = ["nondet", "shield"];

/// The `std` module below `std.` that `path` names an item of, and its tier.
pub(crate) fn std_module(path: &[String]) -> Option<(&'static str, Tier)> {
    let (first, rest) = path.split_first()?;
    let rest = rest.join(".");
    (yan_std::SOURCES.iter().zip(yan_std::TIERS))
        .filter(|((m, _), _)| {
            first == "std" && (rest.strip_prefix(m)).is_some_and(|r| r.starts_with('.'))
        })
        .map(|((m, _), t)| (*m, *t))
        .max_by_key(|(m, _)| m.len())
}

/// The first call in `f` that `of` gives something for, with what it gives.
fn first_call<T>(f: &FnDef, of: impl Fn(&Call) -> Option<T>) -> Option<(&Call, T)> {
    let mut first: Option<(&Call, T)> = None;
    walk_body(f.body.as_ref()?, &mut |_, n| {
        if let Node::Call(c) = n
            && (first.as_ref())
                .is_none_or(|(a, _)| (c.span.line, c.span.col) < (a.span.line, a.span.col))
            && let Some(t) = of(c)
        {
            first = Some((c, t));
        }
    });
    first
}

fn hosted(c: &Call) -> Option<&'static str> {
    let (module, tier) = std_module(&c.path)?;
    (tier == Tier::Std).then_some(module)
}

/// E301 for each capability of `main` or of an `@export` function whose trait the program declares, or
/// has a copy of from the std sources in Yan: no platform and no `yan_world` has a handler for one
/// (7.3, 12.7).
pub(super) fn unbound(g: &Globals, (file, src): (&str, &str), module: &str) -> Vec<Diagnostic> {
    let main = g.body("main").map(|(_, f, _)| (f, "E301.main_binds_none"));
    let exports = g.ast.items.iter().filter_map(|it| match &it.kind {
        ItemKind::Fn(f) if yan_core::attrs::exported(it).is_some() => {
            Some((f, "E301.export_binds_none"))
        }
        _ => None,
    });
    let mut out = Vec::new();
    for (f, why) in main.into_iter().chain(exports) {
        for p in &f.params {
            if let Param::Cap { name, ty, .. } = p
                && own(g, ty)
            {
                let msg = message(why, &[("cap", name)]);
                let item = format!("{module}.{}", f.path.join("."));
                out.push(error(file, src, &item, "E301", f.name_span, msg));
            }
        }
    }
    out
}

/// Whether the module holds the trait of the capability `t`, one that the std sources in Yan Agent
/// do not declare.
fn own(g: &Globals, t: &Named) -> bool {
    yan_core::sharing::declared_by(&t.path, g.traits.keys()).is_some_and(|t| !g.is_std_trait(t))
}

/// E301 for a `main` whose manifest names no function for a panic to call (`no_abort`), for each
/// capability of `main` that the platform would have to bind and for the first expression of a
/// function that needs memory before `alloc` is bound, and E320 at the first call of each
/// `std`-tier module in a function `main` reaches. A target without an operating system has no
/// library to load, so a call of a foreign function is E320 there too, one per function.
pub(super) fn check(
    g: &Globals,
    (file, src): (&str, &str),
    graph: &Graph,
    unserved: &heap_use::Bodies,
    module: &str,
    no_abort: bool,
) -> Vec<Diagnostic> {
    let Some((_, main, _)) = g.body("main") else {
        return Vec::new();
    };
    let item = |f: &FnDef| format!("{module}.{}", f.path.join("."));
    let mut out = Vec::new();
    if no_abort {
        out.push(error(
            file,
            src,
            &item(main),
            "E301",
            main.name_span,
            message("E301.freestanding_no_abort", &[]),
        ));
    }
    for p in &main.params {
        let Param::Cap { name, ty, .. } = p else {
            continue;
        };
        if built_in_type(&ty.path.join(".")) && !own(g, ty) && !MARKERS.contains(&name.as_str()) {
            out.push(error(
                file,
                src,
                &item(main),
                "E301",
                main.name_span,
                message("E301.freestanding_binds_none", &[("cap", name)]),
            ));
        }
    }
    for (at, item) in unserved.reached() {
        out.push(error(
            file,
            src,
            item,
            "E301",
            *at,
            message("E301.freestanding_needs_heap", &[]),
        ));
    }
    let mut reached: Vec<&FnDef> = (graph.reachable(["main"]).into_iter())
        .filter_map(|k| g.body(k).map(|(_, f, _)| f))
        .collect();
    reached.sort_by_key(|f| (f.name_span.line, f.name_span.col));
    let mut named = HashSet::new();
    for f in reached {
        if let Some((c, m)) = first_call(f, hosted)
            && named.insert(m)
        {
            out.push(error(
                file,
                src,
                &item(f),
                "E320",
                c.span,
                message("E320.freestanding_reaches_std", &[("module", m)]),
            ));
        }
        let foreign = |c: &Call| {
            let name = c.path.join(".");
            g.foreign.contains_key(&name).then_some(name)
        };
        if Target::current().freestanding.is_some()
            && let Some((c, name)) = first_call(f, foreign)
        {
            out.push(error(
                file,
                src,
                &item(f),
                "E320",
                c.span,
                message(
                    "E320.no_foreign_library",
                    &[("name", &name), ("target", &Target::current().name)],
                ),
            ));
        }
    }
    out
}

/// The call that gives the runtime the program's `abort` handler (17.1, RFC 0251).
const ABORT: &str = "std.panic.handled_by";

/// E200 for each call of [`ABORT`] but the one that elaboration writes from the manifest: the first
/// thing `main` does on platform `freestanding`, with a function of the module or a closure that
/// captures nothing. The runtime keeps the handler for the whole run, so one that captures would
/// outlive what it holds.
pub(super) fn abort_calls(
    g: &Globals,
    (file, src): (&str, &str),
    freestanding: bool,
    module: &str,
) -> Vec<Diagnostic> {
    let main = g.body("main").and_then(|(_, f, _)| f.body.as_ref());
    let written = (main.filter(|_| freestanding)).and_then(|b| from_manifest(g, &b.stmts));
    let mut out = Vec::new();
    for it in &g.ast.items {
        walk(it, &mut |_, n| {
            if let Node::Call(c) = n
                && c.path.join(".") == ABORT
                && !written.is_some_and(|w| std::ptr::eq(w, c))
            {
                let msg = message("E200.abort_handler", &[]);
                out.push(error(file, src, module, "E200", c.span, msg));
            }
        });
    }
    out
}

/// The call of [`ABORT`] that `stmts`, the body of `main`, starts with, as elaboration writes it.
fn from_manifest<'m>(g: &Globals, stmts: &'m [Stmt]) -> Option<&'m Call> {
    let (handler, rest) = match stmts {
        [
            Stmt {
                kind:
                    StmtKind::Let {
                        mutable: false,
                        pat: Pat::Bind(n),
                        rhs: Rhs::Closure(c),
                        ..
                    },
                ..
            },
            rest @ ..,
        ] if c.captures.is_empty() => (Some(n), rest),
        _ => (None, stmts),
    };
    let StmtKind::Rhs(Rhs::Call(c)) = &rest.first()?.kind else {
        return None;
    };
    let [Arg::Value(Conv::Let, Atom::Name(n, _), _)] = c.args.as_slice() else {
        return None;
    };
    let item = handler.is_none() && g.function(n).is_some();
    (c.path.join(".") == ABORT && (handler == Some(n) || item)).then_some(c)
}
