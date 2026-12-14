//! N37 for a bound name (R831, RFC 0189 D1): a name bound without annotation to an `iter` call
//! result is collected at the binding when the body uses it as a list, and the iterator can be
//! collected, since its sources are finite.

use super::*;

/// Methods `list` has and `iter` lacks.
const LIST_ONLY: [&str; 9] = [
    "sort", "reverse", "append", "extend", "insert", "pop", "remove", "clear", "get",
];

/// Names used as `n[i]`, `n[a:b]`, `len(n)`, `n.len()`, or with a method of [`LIST_ONLY`].
pub(super) fn listed_names(stmts: &[j::Stmt], out: &mut HashSet<String>) {
    use j::ExprKind as K;
    for s in stmts {
        for e in stmt_exprs(s) {
            walk(e, &mut |e| {
                let b = match &e.kind {
                    K::Index(b, _) | K::Slice(b, ..) => b,
                    K::Call(f, args) => match (&f.kind, args.as_slice()) {
                        (K::Name(n), [a]) if n == "len" => match &a.kind {
                            j::ArgKind::Expr(x) => x,
                            _ => return,
                        },
                        (K::Attr(b, m, _), []) if m == "len" => b,
                        (K::Attr(b, m, _), _) if LIST_ONLY.contains(&m.as_str()) => b,
                        _ => return,
                    },
                    _ => return,
                };
                if let K::Name(n) = &b.kind {
                    out.insert(n.clone());
                }
            });
        }
        for b in sub_blocks(s) {
            listed_names(b, out);
        }
    }
}

/// Whether `e` reaches an unbounded source of `std.iter` (R509): `iter.count(...)`, or
/// `iter.repeat(x)` without `n`. Collecting one would not end.
pub(super) fn unbounded(e: &j::Expr) -> bool {
    let mut hit = false;
    walk(e, &mut |x| {
        if let j::ExprKind::Call(f, args) = &x.kind
            && let j::ExprKind::Attr(m, name, _) = &f.kind
            && matches!(&m.kind, j::ExprKind::Name(n) if n == "iter")
        {
            let sized = args.len() > 1 || args.iter().any(|a| a.name.as_deref() == Some("n"));
            hit |= name == "count" || name == "repeat" && !sized;
        }
    });
    hit
}
