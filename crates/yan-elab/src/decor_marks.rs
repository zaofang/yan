//! The `Decorator` spelling marks (16.5): an item decorator that elaboration reads and Yan Core
//! does not keep rides on the item as a mark, so raise prints it back. Each records its position
//! among the item's written decorators, its name and its arguments as written.

use yan_hir as j;
use yan_surface::{DecoratorArg, DecoratorValue, Mark, Trivia, TriviaTable};

/// The item decorators a `Decorator` mark records: those elaboration reads and drops, whose
/// arguments are string literals or bare names. `@derive` and `@wire` have their own marks, and
/// the attributes Yan Core keeps (R1354) print from Yan Core.
const MARKED: [&str; 6] = [
    "capability",
    "deny",
    "export",
    "help",
    "messages",
    "test_support",
];

/// The `Decorator` marks of `it`'s written decorators, in written order. A decorator with an
/// argument of another shape has none; elaboration reports such a one (E269, E278).
pub(crate) fn marks(it: &j::Item) -> Vec<Mark> {
    it.decorators
        .iter()
        .enumerate()
        .filter_map(|(k, d)| {
            let [n] = d.path.as_slice() else {
                return None;
            };
            if !MARKED.contains(&n.as_str()) {
                return None;
            }
            let args = match &d.args {
                None => None,
                Some(xs) => Some(xs.iter().map(arg).collect::<Option<Vec<_>>>()?),
            };
            Some(Mark::Decorator(k, n.clone(), args))
        })
        .collect()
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
