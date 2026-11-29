//! `replay(trace, live: [...])` handler recognition (7.6, E316).

use yan_diag::Span;
use yan_hir as j;

/// The `live:` entries of a `replay(...)` call whose capability is not `@output_only`, by the
/// `output_only` test on the capability name.
pub(super) fn live_non_output(
    h: &j::Expr,
    output_only: impl Fn(&str) -> bool,
) -> Vec<(String, Span)> {
    let j::ExprKind::Call(f, args) = &h.kind else {
        return Vec::new();
    };
    if !matches!(&f.kind, j::ExprKind::Name(n) if n == "replay") {
        return Vec::new();
    }
    let Some(j::ArgKind::Expr(j::Expr {
        kind: j::ExprKind::List(items),
        ..
    })) = args
        .iter()
        .find(|a| a.name.as_deref() == Some("live"))
        .map(|a| &a.kind)
    else {
        return Vec::new();
    };
    items
        .iter()
        .filter_map(|e| match &e.kind {
            j::ExprKind::Name(n) => Some((n.to_string(), e.span)),
            j::ExprKind::Lit(j::Lit::Str { value, .. }) => Some((value.clone(), e.span)),
            _ => None,
        })
        .filter(|(n, _)| !output_only(n))
        .collect()
}

/// `replay(trace, live: [metrics])` names capability handles (RFC 0102 D1): each name element
/// of the `live` list becomes the text of its binding, which is what both backends match
/// entries by.
/// A text element is returned by span: `live` takes handles, not strings (E201).
pub(super) fn live_handles_as_names(args: &[j::Arg]) -> (Vec<j::Arg>, Vec<Span>) {
    let mut texts = Vec::new();
    let args = args
        .iter()
        .map(|a| {
            let mut a = a.clone();
            if a.name.as_deref() == Some("live")
                && let j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::List(items),
                    ..
                }) = &mut a.kind
            {
                for e in items.iter_mut() {
                    match &e.kind {
                        j::ExprKind::Name(n) => {
                            e.kind = j::ExprKind::Lit(j::Lit::Str {
                                prefix: String::new(),
                                value: n.to_string(),
                            });
                        }
                        j::ExprKind::Lit(j::Lit::Str { .. }) => texts.push(e.span),
                        _ => {}
                    }
                }
            }
            a
        })
        .collect();
    (args, texts)
}
