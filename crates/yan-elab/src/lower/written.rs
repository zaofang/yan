//! The names an expression may write while it runs, which decide what an argument reads where it
//! stands (RFC 0191 D2). The borrow rules are the loan analysis's in `yan-check` (RFC 0191
//! D5.1); the two that only the source shows are in `source_form.rs`.

use super::*;

impl Lower<'_, '_, '_> {
    /// The names `es` may write: what they lend with `&`, pass with `become` or bind, and, if
    /// they call anything, each `var` parameter a lambda captures by reference (4.6).
    pub(super) fn may_write<'e>(
        &self,
        es: impl IntoIterator<Item = &'e j::Expr>,
    ) -> HashSet<String> {
        let es: Vec<&j::Expr> = es.into_iter().collect();
        let mut out = written_names(es.iter().copied());
        if !self.inout_captured.is_empty() {
            let mut calls = false;
            for e in &es {
                walk(e, &mut |x| calls |= matches!(x.kind, j::ExprKind::Call(..)));
            }
            if calls {
                out.extend(self.inout_captured.iter().cloned());
            }
        }
        out
    }
}

/// Whether `e` calls anything.
pub(super) fn has_call(e: &j::Expr) -> bool {
    let mut found = false;
    walk(e, &mut |x| found |= matches!(x.kind, j::ExprKind::Call(..)));
    found
}

/// The locals whose value evaluating `es` may change or rebind between two of its reads: the
/// root of a place lent with `&` (an `inout` or `MutView` argument, `reset(&k)`), of a method's
/// receiver (a `var self` method writes it) or of a value passed with `become`, and a name a
/// comprehension or fallback binds over part of the statement.
fn written_names<'e>(es: impl IntoIterator<Item = &'e j::Expr>) -> HashSet<String> {
    let mut out = HashSet::new();
    for e in es {
        walk(e, &mut |x| match &x.kind {
            j::ExprKind::Call(f, args) => {
                if let j::ExprKind::Attr(r, ..) = &f.kind
                    && let Some((n, _)) = root_name(r)
                {
                    out.insert(n);
                }
                out.extend(args_written(args));
            }
            j::ExprKind::Comp { target, .. } => out.extend(target.iter().cloned()),
            j::ExprKind::Fallback(_, fb) => {
                if let j::Fallback::Bind(n, _) = &**fb {
                    out.insert(n.clone());
                }
            }
            _ => {}
        });
    }
    out
}

/// Adds to `out` each of `inout` that a lambda in `stmts` names, so captures by reference.
pub(in crate::lower) fn inout_captures(
    stmts: &[j::Stmt],
    inout: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    for s in stmts {
        for e in crate::lower::stmt_exprs(s) {
            walk(e, &mut |x| {
                if let j::ExprKind::Lambda(ps, body) = &x.kind {
                    walk(body, &mut |y| {
                        if let j::ExprKind::Name(n) = &y.kind
                            && inout.contains(n)
                            && !ps.contains(n)
                        {
                            out.insert(n.clone());
                        }
                    });
                }
            });
        }
        for b in crate::lower::sub_blocks(s) {
            inout_captures(b, inout, out);
        }
    }
}

/// The roots of the arguments of `args` lent with `&` or passed with `become`.
pub(super) fn args_written(args: &[j::Arg]) -> impl Iterator<Item = String> + '_ {
    args.iter().filter_map(|a| match &a.kind {
        j::ArgKind::Ref(x) | j::ArgKind::Become(x) => root_name(x).map(|(n, _)| n),
        j::ArgKind::Expr(_) => None,
    })
}

/// The local at the root of a place (`x`, `x.f`, `x[i].g`) and where that name is read.
pub(super) fn root_name(e: &j::Expr) -> Option<(String, Span)> {
    match &e.kind {
        j::ExprKind::Name(n) => Some((n.clone(), e.span)),
        j::ExprKind::Attr(b, ..) | j::ExprKind::Index(b, _) | j::ExprKind::Slice(b, ..) => {
            root_name(b)
        }
        _ => None,
    }
}
