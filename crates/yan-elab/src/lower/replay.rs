//! `replay(trace, live: [...])` handler recognition (7.6, E316), and the capability handles
//! `record(caps)` and `live:` take (R1150, RFC 0176 D3).

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;

use super::Lower;

impl Lower<'_, '_, '_> {
    /// The capability that handle `n` names, when `n` is a capability the function holds, in its
    /// `uses` or bound by an enclosing `with`, and not shadowed by a local: a recorder records, and
    /// `live` runs, only what the caller holds (R1439, R1150). `record` gives the name a trace
    /// gives it (`rand`, `crypto_rand`); `live` the written name, which `replay` matches.
    pub(super) fn capability_named(&self, n: &str, which: Handles) -> Option<String> {
        let held = !self.locals.contains_key(n)
            && (self.sig.caps.iter().any(|c| c == n) || self.handlers.iter().any(|c| c == n));
        held.then(|| match which {
            Handles::Live => n.to_owned(),
            Handles::Record => crate::cap_binding(&self.sig.cap_trait(n)),
        })
    }
}

impl Lower<'_, '_, '_> {
    /// After `record(caps)`, `record_through(r, capability, handle)` for each handle of the list,
    /// so each backend records the operations performed through that handler and the handlers
    /// derived from it, not every handler of the capability (RFC 0176 D3, #3678).
    pub(super) fn record_through(
        &mut self,
        rec: &y::Atom,
        handles: &[(String, String)],
        at: Span,
    ) -> super::R<()> {
        for (n, capability) in handles {
            let e = j::Expr {
                kind: j::ExprKind::Name(n.clone()),
                span: at,
                paren: false,
            };
            // A generic application lists its type arguments (3, #4600): `H` is the handle's.
            let (h, t) = self.atom(&e, None)?;
            let c = super::call(
                "std.test.record_through",
                vec![t.targ()],
                vec![
                    super::let_arg(rec.clone()),
                    super::let_arg(y::Atom::Lit(y::Literal::Str(capability.clone()), at)),
                    super::let_arg(h),
                ],
                at,
            );
            self.emit(y::StmtKind::Rhs(y::Rhs::Call(c)), at);
        }
        Ok(())
    }
}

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

/// Which handle list a `std.test` call takes: `record(caps)`'s or `replay(trace, live: [...])`'s.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Handles {
    /// `record(caps)` (RFC 0176 D3): the first positional argument or `caps:`. Each element is a
    /// capability handle the caller holds; anything else is E201.
    Record,
    /// `replay(trace, live: [...])` (R1150, RFC 0102 D1): each named element is a capability
    /// handle the caller holds; text, a local or a capability it does not hold is E201.
    Live,
}

/// The arguments of a `record(caps)` or `replay(trace, live: [...])` call with each capability
/// handle of the list replaced by the text of its capability (`name_of`), which is what both
/// backends match operations and trace entries by. An element that is not a handle is returned
/// by span (E201): for `live`, a text element or a name `name_of` does not map; for `record`, any
/// element `name_of` does not map, and the argument itself when it is not a list literal, whose
/// elements cannot be checked.
pub(super) fn handles_as_names(
    args: &[j::Arg],
    which: Handles,
    mut name_of: impl FnMut(&str) -> Option<String>,
) -> (Vec<j::Arg>, Vec<Span>) {
    let mut bad = Vec::new();
    let mut positional = 0;
    let args = args
        .iter()
        .map(|a| {
            let mut a = a.clone();
            let listed = match (which, a.name.as_deref()) {
                (Handles::Live, Some("live")) | (Handles::Record, Some("caps")) => true,
                (Handles::Record, None) => {
                    positional += 1;
                    positional == 1
                }
                _ => false,
            };
            if !listed {
                return a;
            }
            match &mut a.kind {
                j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::List(items),
                    ..
                }) => {
                    for e in items.iter_mut() {
                        let name = match &e.kind {
                            j::ExprKind::Name(n) => name_of(n),
                            j::ExprKind::Lit(j::Lit::Str { .. }) => None,
                            // `live` leaves any other element to the type of its parameter.
                            _ if which == Handles::Live => continue,
                            _ => None,
                        };
                        if name.is_none() {
                            bad.push(e.span);
                        }
                        // A refused element stands as empty text, so the E201 is its only
                        // diagnostic.
                        e.kind = j::ExprKind::Lit(j::Lit::Str {
                            prefix: String::new(),
                            value: name.unwrap_or_default(),
                        });
                    }
                }
                j::ArgKind::Expr(e) | j::ArgKind::Ref(e) if which == Handles::Record => {
                    bad.push(e.span);
                }
                _ => {}
            }
            a
        })
        .collect();
    (args, bad)
}
