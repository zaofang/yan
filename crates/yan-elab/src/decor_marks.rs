//! The `Decorator` spelling marks (16.5): an item decorator that elaboration reads and Yan Core
//! does not keep rides on the item as a mark, so raise prints it back. Each records its position
//! among the item's written decorators, its name and its arguments as written.

use yan_hir as j;
use yan_surface::{DecoratorArg, DecoratorValue, Mark, Trivia, TriviaTable};

/// The item decorators a `Decorator` mark records: those elaboration reads and drops, whose
/// arguments are string literals or bare names. `@derive` and `@wire` have their own marks, and
/// the attributes Yan Core keeps (R1354) print from Yan Core.
const MARKED: [&str; 7] = [
    "capability",
    "deny",
    "export",
    "help",
    "messages",
    "prove",
    "test_support",
];

/// The decorators a method may carry (10.2, RFC 0111, RFC 0125); Yan Core keeps none on a
/// method, so each written one is a `MethodDecorator` mark.
const METHOD: [&str; 7] = [
    "constant_time",
    "deny",
    "deprecated",
    "expect",
    "forbid",
    "inline",
    "prove",
];

/// The `Decorator` marks of `it`'s written decorators, in written order, then the
/// `MethodDecorator` marks of its methods' (#2808). A decorator with an
/// argument of another shape has none; elaboration reports such a one (E269, E278).
pub(crate) fn marks(it: &j::Item) -> Vec<Mark> {
    let mut out: Vec<Mark> = recorded(&it.decorators, &MARKED)
        .map(|(k, n, args)| Mark::Decorator(k, n, args))
        .collect();
    let fns = match &it.kind {
        j::ItemKind::Trait(t) => t.sigs.as_slice(),
        j::ItemKind::Impl(i) => i.fns.as_slice(),
        _ => &[],
    };
    for (decs, f) in fns {
        out.extend(
            recorded(decs, &METHOD)
                .map(|(k, n, args)| Mark::MethodDecorator(f.name.clone(), k, n, args)),
        );
    }
    out
}

/// Each of `decs` named in `names` whose arguments are string literals or bare names: its
/// position among `decs`, its name and its arguments.
fn recorded<'d>(
    decs: &'d [j::Decorator],
    names: &'d [&str],
) -> impl Iterator<Item = (usize, String, Option<Vec<DecoratorArg>>)> + 'd {
    decs.iter().enumerate().filter_map(|(k, d)| {
        let [n] = d.path.as_slice() else {
            return None;
        };
        if !names.contains(&n.as_str()) {
            return None;
        }
        let args = match &d.args {
            None => None,
            Some(xs) => Some(xs.iter().map(arg).collect::<Option<Vec<_>>>()?),
        };
        Some((k, n.clone(), args))
    })
}

/// Whether a lowered item carried `@test_support` in the source (R300).
pub fn test_support(table: &TriviaTable, item: &yan_core::hash::Hashed) -> bool {
    table.at(&item.identity.to_string(), &[]).iter().any(|trivia| {
        matches!(trivia, Trivia::Mark(Mark::Decorator(_, name, _)) if name == "test_support")
    })
}

fn arg(a: &j::Arg) -> Option<DecoratorArg> {
    let j::ArgKind::Expr(x) = &a.kind else {
        return None;
    };
    let value = match &x.kind {
        j::ExprKind::Lit(j::Lit::Str { value, .. }) => DecoratorValue::Str(value.clone()),
        j::ExprKind::Name(n) => DecoratorValue::Name(n.clone()),
        _ => return None,
    };
    Some(DecoratorArg {
        name: a.name.clone(),
        value,
    })
}
