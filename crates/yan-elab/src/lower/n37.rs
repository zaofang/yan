//! N37 for a bound name (R831, RFC 0189 D1): a name bound without annotation to an `iter` call
//! result is collected at the binding when the body uses it as a list, and the iterator can be
//! collected, since its sources are finite.

use super::*;

/// The body's N37 state.
#[derive(Default)]
pub(super) struct N37 {
    /// Names N37 collects when bound to an `iter`: the body uses them as a list, and no
    /// binding of them reaches an unbounded source.
    pub listed: HashSet<String>,
    /// Names a binding of which reaches an unbounded source, directly or through such a name.
    unbounded: HashSet<String>,
    /// Set while a statement that reaches an unbounded source is lowered: nothing collects.
    pub off: bool,
}

impl N37 {
    /// The state for a body whose module answers a method call with a function of its own
    /// where `module_fn` holds.
    pub(super) fn new(stmts: &[j::Stmt], module_fn: &dyn Fn(&str) -> bool) -> Self {
        let mut listed = HashSet::new();
        listed_names(stmts, module_fn, &mut Vec::new(), &mut listed);
        let mut binds = Vec::new();
        bindings(stmts, &mut binds);
        let mut unbounded = HashSet::new();
        loop {
            let known = unbounded.len();
            for (n, v) in &binds {
                if !unbounded.contains(*n) && reaches(v, &unbounded) {
                    unbounded.insert(n.to_string());
                }
            }
            if unbounded.len() == known {
                break;
            }
        }
        listed.retain(|n| !unbounded.contains(n));
        N37 {
            listed,
            unbounded,
            off: false,
        }
    }

    /// Whether `s` reads an unbounded source, or a name that may hold one, outside its blocks.
    pub(super) fn reaches(&self, s: &j::Stmt) -> bool {
        stmt_exprs(s)
            .into_iter()
            .any(|e| reaches(e, &self.unbounded))
    }
}

/// The names a body assigns, with the value each is assigned.
fn bindings<'a>(stmts: &'a [j::Stmt], out: &mut Vec<(&'a str, &'a j::Expr)>) {
    use j::ExprKind as E;
    for s in stmts {
        match &s.kind {
            j::StmtKind::Assign { target, value, .. } => match (&target.kind, &value.kind) {
                (E::Name(n), _) => out.push((n, value)),
                (E::Tuple(ts), E::Tuple(vs)) if ts.len() == vs.len() => {
                    for (t, v) in ts.iter().zip(vs) {
                        if let E::Name(n) = &t.kind {
                            out.push((n, v));
                        }
                    }
                }
                (E::Tuple(ts), _) => {
                    for t in ts {
                        if let E::Name(n) = &t.kind {
                            out.push((n, value));
                        }
                    }
                }
                _ => {}
            },
            j::StmtKind::Bind { target, value, .. } => out.push((target, value)),
            _ => {}
        }
        for b in sub_blocks(s) {
            bindings(b, out);
        }
    }
}

/// Methods `list` has and `iter` lacks.
const LIST_ONLY: [&str; 9] = [
    "sort", "reverse", "append", "extend", "insert", "pop", "remove", "clear", "get",
];

/// Names used as `n[i]`, `n[a:b]`, `len(n)`, `n.len()`, or with a method of [`LIST_ONLY`] that
/// no function of the module answers (`module_fn`): an `iter` receiver already reaches that
/// function (17.2, R1028), and collecting would send the call to `list`'s method. A lambda or
/// comprehension variable, loop target, `with` name or case binding of the same name is another
/// binding (`shadow` holds those in scope).
fn listed_names(
    stmts: &[j::Stmt],
    module_fn: &dyn Fn(&str) -> bool,
    shadow: &mut Vec<String>,
    out: &mut HashSet<String>,
) {
    for s in stmts {
        // Each case's names hold for its own guard and body alone (matching.rs).
        if let j::StmtKind::Match { scrutinee, cases } = &s.kind {
            listed_in(scrutinee, module_fn, shadow, out);
            for c in cases {
                let depth = shadow.len();
                shadow.extend(crate::bounds::pat_names(&c.pat));
                if let Some(g) = &c.guard {
                    listed_in(g, module_fn, shadow, out);
                }
                listed_names(&c.body.stmts, module_fn, shadow, out);
                shadow.truncate(depth);
            }
            continue;
        }
        for e in stmt_exprs(s) {
            listed_in(e, module_fn, shadow, out);
        }
        let scoped = scoped_names(s);
        let depth = shadow.len();
        shadow.extend(scoped);
        for b in sub_blocks(s) {
            listed_names(b, module_fn, shadow, out);
        }
        shadow.truncate(depth);
    }
}

/// The names `e` uses as a list, by the rules of [`listed_names`].
fn listed_in(
    e: &j::Expr,
    module_fn: &dyn Fn(&str) -> bool,
    shadow: &[String],
    out: &mut HashSet<String>,
) {
    use j::ExprKind as K;
    super::subexprs::walk_scoped(e, &mut Vec::new(), &mut |e, bound| {
        let b = match &e.kind {
            K::Index(b, _) | K::Slice(b, ..) => b,
            K::Call(f, args) => match (&f.kind, args.as_slice()) {
                (K::Name(n), [a]) if n == "len" => match &a.kind {
                    j::ArgKind::Expr(x) => x,
                    _ => return,
                },
                (K::Attr(b, m, _), []) if m == "len" => b,
                (K::Attr(b, m, _), _) if LIST_ONLY.contains(&m.as_str()) && !module_fn(m) => b,
                _ => return,
            },
            _ => return,
        };
        if let K::Name(n) = &b.kind
            && !bound.contains(&n.as_str())
            && !shadow.contains(n)
        {
            out.insert(n.clone());
        }
    });
}

/// Names a statement other than `match` binds for its blocks alone.
fn scoped_names(s: &j::Stmt) -> Vec<String> {
    use j::StmtKind as K;
    match &s.kind {
        K::For { target, .. }
        | K::Par {
            body: j::ParBody::For { target, .. },
            ..
        } => target.clone(),
        K::StageFor { target, .. }
        | K::With {
            kind: j::WithKind::Bind(target, _),
            ..
        } => vec![target.clone()],
        _ => Vec::new(),
    }
}

/// Whether `e` reaches an unbounded source of `std.iter` (R509), or a name of `names`:
/// `iter.count(...)`, or `iter.repeat(x, n)` whose `n` is not a non-negative integer literal: a
/// value that may be `None` repeats forever. Collecting one would not end.
fn reaches(e: &j::Expr, names: &HashSet<String>) -> bool {
    let mut hit = false;
    super::subexprs::walk_scoped(e, &mut Vec::new(), &mut |x, bound| {
        if let j::ExprKind::Name(n) = &x.kind {
            hit |= names.contains(n) && !bound.contains(&n.as_str());
        }
        if let j::ExprKind::Call(f, args) = &x.kind
            && let j::ExprKind::Attr(m, name, _) = &f.kind
            && matches!(&m.kind, j::ExprKind::Name(n) if n == "iter")
        {
            let literal = |a: &j::Arg| matches!(&a.kind, j::ArgKind::Expr(e) if matches!(&e.kind, j::ExprKind::Lit(j::Lit::Int(v)) if !v.starts_with('-')));
            let sized = args.iter().enumerate().any(|(i, a)| {
                (a.name.as_deref() == Some("n") || a.name.is_none() && i == 1) && literal(a)
            });
            hit |= name == "count" || name == "repeat" && !sized;
        }
    });
    hit
}
