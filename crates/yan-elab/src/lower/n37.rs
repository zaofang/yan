//! N37 for a bound name (R831, RFC 0189 D1): a name bound without annotation to an `iter` call
//! result is collected at the binding when the body uses it as a list, and the iterator can be
//! collected, since its sources are finite.

use super::*;

/// The body's N37 state.
#[derive(Default)]
pub(super) struct N37 {
    /// Names the body uses as a list, which N37 collects when bound to an `iter`.
    pub listed: HashSet<String>,
    /// Set while a value that reaches an unbounded source is stored: nothing collects it.
    pub off: bool,
}

/// Methods `list` has and `iter` lacks.
const LIST_ONLY: [&str; 9] = [
    "sort", "reverse", "append", "extend", "insert", "pop", "remove", "clear", "get",
];

/// Names used as `n[i]`, `n[a:b]`, `len(n)`, `n.len()`, or with a method of [`LIST_ONLY`] that
/// no function of the module answers (`module_fn`): an `iter` receiver already reaches that
/// function (17.2, R1028), and collecting would send the call to `list`'s method. A lambda or
/// comprehension variable of the same name is another binding.
pub(super) fn listed_names(
    stmts: &[j::Stmt],
    module_fn: &dyn Fn(&str) -> bool,
    out: &mut HashSet<String>,
) {
    use j::ExprKind as K;
    for s in stmts {
        for e in stmt_exprs(s) {
            super::subexprs::walk_scoped(e, &mut Vec::new(), &mut |e, bound| {
                let b = match &e.kind {
                    K::Index(b, _) | K::Slice(b, ..) => b,
                    K::Call(f, args) => match (&f.kind, args.as_slice()) {
                        (K::Name(n), [a]) if n == "len" => match &a.kind {
                            j::ArgKind::Expr(x) => x,
                            _ => return,
                        },
                        (K::Attr(b, m, _), []) if m == "len" => b,
                        (K::Attr(b, m, _), _)
                            if LIST_ONLY.contains(&m.as_str()) && !module_fn(m) =>
                        {
                            b
                        }
                        _ => return,
                    },
                    _ => return,
                };
                if let K::Name(n) = &b.kind
                    && !bound.contains(&n.as_str())
                {
                    out.insert(n.clone());
                }
            });
        }
        for b in sub_blocks(s) {
            listed_names(b, module_fn, out);
        }
    }
}

/// Whether `e` reaches an unbounded source of `std.iter` (R509): `iter.count(...)`, or
/// `iter.repeat(x)` without `n` or with `n=None`. Collecting one would not end.
pub(super) fn unbounded(e: &j::Expr) -> bool {
    let mut hit = false;
    walk(e, &mut |x| {
        if let j::ExprKind::Call(f, args) = &x.kind
            && let j::ExprKind::Attr(m, name, _) = &f.kind
            && matches!(&m.kind, j::ExprKind::Name(n) if n == "iter")
        {
            let none = |a: &j::Arg| matches!(&a.kind, j::ArgKind::Expr(e) if matches!(e.kind, j::ExprKind::Lit(j::Lit::None)));
            let sized = args.iter().enumerate().any(|(i, a)| {
                (a.name.as_deref() == Some("n") || a.name.is_none() && i == 1) && !none(a)
            });
            hit |= name == "count" || name == "repeat" && !sized;
        }
    });
    hit
}
