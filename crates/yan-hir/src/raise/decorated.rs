//! Item decorators that elaboration reads and Yan Core does not keep as written: `@capability`,
//! `@export`, `@messages`, `@deny`, `@help` and `@prove`, and every decorator of a method (#2808). Each rides on its item as a `Decorator` mark, which raise
//! prints at its written position while it fits the item; one that does not is dropped. A trait
//! that a function of the module takes as a `cap` is a capability whatever the marks say, so it
//! prints `@capability` without one, as a raise without marks must (R842).

use super::*;
use yan_surface::{DecoratorArg, DecoratorValue};

thread_local! {
    /// The traits the module being raised takes as a `cap` parameter.
    static CAPABILITIES: RefCell<HashSet<String>> = RefCell::default();
}

/// Records the traits `m`'s functions, impl methods and trait signatures take as a `cap`,
/// before its items are raised.
pub(super) fn declare(m: &y::Module) {
    let mut out = HashSet::new();
    let mut add = |f: &y::FnDef| {
        for p in &f.params {
            if let y::Param::Cap { ty, .. } = p
                && let [t] = ty.path.as_slice()
            {
                out.insert(t.clone());
            }
        }
    };
    for it in &m.items {
        match &it.kind {
            y::ItemKind::Fn(f) => add(f),
            y::ItemKind::Impl(i) => i.fns.iter().for_each(&mut add),
            y::ItemKind::Trait(t) => t.sigs.iter().for_each(&mut add),
            _ => {}
        }
    }
    CAPABILITIES.with(|c| *c.borrow_mut() = out);
}

/// Inserts the decorators of `it`'s `Decorator` marks into `out` at their written positions,
/// each while it fits `kind`; `derived` are the traits its `@derive` prints. `exported` is the C name
/// that Yan Core has for it, so an `@export` with another is not the one that it was made from.
pub(super) fn insert(
    marks: &Marks,
    kind: &ItemKind,
    derived: &[String],
    exported: Option<&str>,
    out: &mut Vec<Decorator>,
) {
    let mut found = marks.root(|m| match m {
        Mark::Decorator(k, n, args) => Some((*k, n.clone(), args.clone())),
        _ => None,
    });
    found.retain(|(_, n, args)| fits(n, args.as_deref(), kind, derived));
    let capability = match kind {
        ItemKind::Trait(t) => CAPABILITIES.with(|c| c.borrow().contains(&t.name)),
        _ => false,
    };
    if capability && !found.iter().any(|(_, n, _)| n == "capability") {
        found.push((0, "capability".into(), None));
    }
    if let ItemKind::Func(f) = kind {
        let given = |args: &Option<Vec<DecoratorArg>>| match args.as_deref() {
            Some([DecoratorArg { value, .. }]) => match value {
                DecoratorValue::Str(s) | DecoratorValue::Name(s) => s.clone(),
            },
            _ => f.name.clone(),
        };
        found.retain(|(_, n, args)| n != "export" || exported == Some(&*given(args)));
        if let Some(symbol) = exported.filter(|_| !found.iter().any(|(_, n, _)| n == "export")) {
            let name = DecoratorArg {
                name: Some("name".into()),
                value: DecoratorValue::Str(symbol.into()),
            };
            found.push((
                out.len(),
                "export".into(),
                (symbol != f.name).then(|| vec![name]),
            ));
        }
    }
    found.sort_by_key(|(k, _, _)| *k);
    for (k, n, args) in found {
        let d = Decorator {
            path: vec![n],
            args: args.map(|xs| xs.iter().map(arg).collect()),
            span: AT,
        };
        out.insert(k.min(out.len()), d);
    }
}

/// The decorators of method `f` of the item as its `MethodDecorator` marks give them, in
/// written order, each while it is one a method may carry with the arguments elaboration reads
/// (10.2): `@prove`, `@inline` and `@constant_time` take none, `@deny`, `@expect` and `@forbid`
/// one or more codes; a mark that fits no decorator is dropped (R840).
pub(super) fn method(marks: &Marks, f: &str) -> Vec<Decorator> {
    let mut found = marks.root(|m| match m {
        Mark::MethodDecorator(g, k, n, args) if g == f => Some((*k, n.clone(), args.clone())),
        _ => None,
    });
    found.retain(|(_, n, args)| match n.as_str() {
        "prove" | "inline" | "constant_time" => args.is_none(),
        "deny" | "expect" | "forbid" => args.as_deref().is_some_and(|xs| {
            !xs.is_empty()
                && xs
                    .iter()
                    .all(|a| a.name.is_none() && matches!(a.value, DecoratorValue::Name(_)))
        }),
        "deprecated" => true,
        _ => false,
    });
    found.sort_by_key(|(k, _, _)| *k);
    found
        .into_iter()
        .map(|(_, n, args)| Decorator {
            path: vec![n],
            args: args.map(|xs| xs.iter().map(arg).collect()),
            span: AT,
        })
        .collect()
}

/// Whether decorator `n` with `args` applies to an item of `kind` (10.6) with the arguments
/// elaboration reads.
fn fits(n: &str, args: Option<&[DecoratorArg]>, kind: &ItemKind, derived: &[String]) -> bool {
    let keyword = |want: Option<&str>| {
        args.unwrap_or_default().iter().all(|a| {
            matches!(a.value, DecoratorValue::Str(_))
                && a.name.is_some()
                && want.is_none_or(|w| a.name.as_deref() == Some(w))
        })
    };
    match n {
        "capability" => matches!(kind, ItemKind::Trait(_)) && args.is_none(),
        "prove" => matches!(kind, ItemKind::Func(_)) && args.is_none(),
        "export" => {
            matches!(kind, ItemKind::Func(_))
                && keyword(Some("name"))
                && args.unwrap_or_default().len() <= 1
        }
        "messages" => {
            matches!(kind, ItemKind::Record(_))
                && keyword(Some("source"))
                && args.is_some_and(|a| a.len() == 1)
        }
        "deny" => args.is_some_and(|xs| {
            !xs.is_empty()
                && xs
                    .iter()
                    .all(|a| a.name.is_none() && matches!(a.value, DecoratorValue::Name(_)))
        }),
        "help" => {
            matches!(kind, ItemKind::Record(_))
                && derived.iter().any(|t| t == "Cli")
                && keyword(None)
        }
        _ => false,
    }
}

fn arg(a: &DecoratorArg) -> Arg {
    let x = match &a.value {
        DecoratorValue::Str(s) => e(ExprKind::Lit(Lit::Str {
            prefix: String::new(),
            value: s.clone(),
        })),
        DecoratorValue::Name(n) => name(n),
    };
    Arg {
        name: a.name.clone(),
        kind: ArgKind::Expr(x),
        span: AT,
    }
}
