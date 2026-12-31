//! A program for platform `freestanding` (7.3, 17.1): no handler is bound before `main`, and
//! nothing it reaches is of the `std` tier.

use std::collections::HashSet;

use yan_callgraph::Graph;
use yan_core::ast::{Call, FnDef, Param};
use yan_core::path::{Node, walk_body};
use yan_core::sharing::built_in_type;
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

fn hosted_call(f: &FnDef) -> Option<(&Call, &'static str)> {
    let mut first: Option<(&Call, &'static str)> = None;
    walk_body(f.body.as_ref()?, &mut |_, n| {
        if let Node::Call(c) = n
            && let Some((module, Tier::Std)) = std_module(&c.path)
            && first.is_none_or(|(a, _)| (c.span.line, c.span.col) < (a.span.line, a.span.col))
        {
            first = Some((c, module));
        }
    });
    first
}

/// E301 for each capability of `main` that the platform would have to bind and for the first
/// expression of a function that needs memory before `alloc` is bound, and E320 at the first
/// call of each `std`-tier module in a function `main` reaches.
pub(super) fn check(
    g: &Globals,
    (file, src): (&str, &str),
    graph: &Graph,
    unserved: &heap_use::Bodies,
    module: &str,
) -> Vec<Diagnostic> {
    let Some((_, main, _)) = g.body("main") else {
        return Vec::new();
    };
    let item = |f: &FnDef| format!("{module}.{}", f.path.join("."));
    let mut out = Vec::new();
    for p in &main.params {
        let Param::Cap { name, ty, .. } = p else {
            continue;
        };
        if built_in_type(&ty.path.join(".")) && !MARKERS.contains(&name.as_str()) {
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
        if let Some((c, m)) = hosted_call(f)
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
    }
    out
}
