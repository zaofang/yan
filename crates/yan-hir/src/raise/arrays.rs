//! Literal-sized arrays back to Yan Agent and Yan (11.2, RFC 0206 D4). Yan Core keeps an
//! `Array[d.., T]`'s sizes in its type and stores its elements as one flat list, built by
//! appends and indexed at the row-major offset `std.array.offset2` folds axis by axis. Raise
//! prints the type as written; this pass, run on a raised function body, gives the rest its
//! written form, so the raised module elaborates to the same Yan Core (16.5, laws 1 and 3):
//!
//! - a flat list literal where a literal-sized array of rank 2 or more is expected (a binding of
//!   an array local, a `return`, an argument of a module function, a field of a module record,
//!   and inside a list, dict, tuple or option literal of arrays) nests by row, as the surfaces
//!   require (R463);
//! - without marks to go by (the bare raise of RFC 0034 D7), the first binding of a local whose
//!   type holds an array to a literal keeps that type, since a list literal alone is a list;
//! - an index that is the offset chain elaboration writes for `a[(i, j, ..)]` prints as that
//!   tuple index.

use super::*;

/// What the pass needs of the module: module functions' value parameters and results, and
/// module records' fields, by bare name.
#[derive(Default)]
struct Decls {
    fns: HashMap<String, (Vec<(String, y::Type)>, y::Type)>,
    records: HashMap<String, Vec<(String, y::Type)>>,
}

thread_local! {
    /// The declarations of the module being raised.
    static DECLS: RefCell<Decls> = RefCell::default();
}

/// Records the functions and records of `m`, before its items are raised.
pub(super) fn declare(m: &y::Module) {
    let mut d = Decls::default();
    for it in &m.items {
        match &it.kind {
            y::ItemKind::Fn(f) => {
                let params = (f.params.iter())
                    .filter_map(|p| match p {
                        y::Param::Value { name, ty, .. } => Some((name.clone(), ty.clone())),
                        y::Param::Cap { .. } => None,
                    })
                    .collect();
                d.fns.insert(last(&f.path), (params, f.ret.clone()));
            }
            y::ItemKind::Record(r) => {
                let fields = (r.fields.iter())
                    .map(|f| (f.name.clone(), f.ty.clone()))
                    .collect();
                d.records.insert(last(&r.path), fields);
            }
            _ => {}
        }
    }
    DECLS.with(|s| *s.borrow_mut() = d);
}

/// The pass over the raised body `ss` of a function with value parameters `params`, result
/// `ret` and locals `types`.
pub(super) fn body(
    ss: &mut [Stmt],
    params: &[y::Param],
    ret: &y::Type,
    types: &HashMap<String, y::Type>,
    sourced: bool,
) {
    let mut bound: HashSet<String> = (params.iter())
        .filter_map(|p| match p {
            y::Param::Value { name, .. } => Some(name.clone()),
            y::Param::Cap { .. } => None,
        })
        .collect();
    DECLS.with(|d| stmts(ss, ret, types, sourced, &d.borrow(), &mut bound));
}

fn stmts(
    ss: &mut [Stmt],
    ret: &y::Type,
    types: &HashMap<String, y::Type>,
    sourced: bool,
    d: &Decls,
    bound: &mut HashSet<String>,
) {
    for s in ss {
        match &mut s.kind {
            StmtKind::Assign {
                target:
                    Expr {
                        kind: ExprKind::Name(n),
                        ..
                    },
                ty,
                value,
            } => {
                if let Some(t) = types.get(n.as_str()) {
                    let literal = matches!(
                        value.kind,
                        ExprKind::List(_) | ExprKind::Dict(_) | ExprKind::Tuple(_)
                    );
                    nest(value, t);
                    // A list literal alone is a list: without marks to go by, the first binding
                    // keeps a type that holds an array (with marks, `Annotated` says).
                    if literal
                        && !sourced
                        && mentions(t)
                        && ty.is_none()
                        && !bound.contains(n.as_str())
                        && let Ok(t) = super::ty(t)
                    {
                        *ty = Some(t);
                    }
                }
                bound.insert(n.clone());
            }
            StmtKind::Return(Some(v)) => nest(v, ret),
            _ => {}
        }
        for x in exprs(&mut s.kind) {
            expr(x, types, d);
        }
        for b in blocks(&mut s.kind) {
            stmts(b, ret, types, sourced, d, bound);
        }
    }
}

/// Whether `t` is or holds a literal-sized array.
fn mentions(t: &y::Type) -> bool {
    match t {
        y::Type::Named(n) => {
            yan_core::array::literal(n).is_some()
                || n.args
                    .iter()
                    .any(|a| matches!(a, y::TArg::Type(t) if mentions(t)))
        }
        y::Type::Tuple(ts) | y::Type::Union(ts) => ts.iter().any(mentions),
        y::Type::Refined { ty, .. } => mentions(ty),
        y::Type::Dyn(_) | y::Type::Fn(_) => false,
    }
}

/// The expressions of a statement, outside its nested blocks.
fn exprs(k: &mut StmtKind) -> Vec<&mut Expr> {
    match k {
        StmtKind::Expr(e)
        | StmtKind::Become(e)
        | StmtKind::Fail(e)
        | StmtKind::Assert(e)
        | StmtKind::Yield(e) => vec![e],
        StmtKind::Return(e) => e.iter_mut().collect(),
        StmtKind::Assign { target, value, .. } | StmtKind::AugAssign { target, value, .. } => {
            vec![target, value]
        }
        StmtKind::Bind { value, .. } | StmtKind::Ghost { value, .. } => vec![value],
        StmtKind::If { arms, .. } => arms.iter_mut().map(|(c, _)| c).collect(),
        StmtKind::While { cond, .. } => vec![cond],
        StmtKind::For { iter, .. } => vec![iter],
        StmtKind::Match { scrutinee, .. } => vec![scrutinee],
        _ => Vec::new(),
    }
}

/// An expression, its children first: arguments and fields where a module function or record
/// expects an array, and the offset chain of an array index.
fn expr(x: &mut Expr, types: &HashMap<String, y::Type>, d: &Decls) {
    children_mut(x, &mut |c| expr(c, types, d));
    match &mut x.kind {
        ExprKind::Call(f, args) => {
            let (name, skip) = match &f.kind {
                ExprKind::Name(n) => (n.as_str(), 0),
                // `x.f(..)`: the receiver is the first parameter.
                ExprKind::Attr(_, n, _) => (n.as_str(), 1),
                _ => return,
            };
            let expected: Vec<(String, y::Type)> = match (d.fns.get(name), d.records.get(name)) {
                (Some((ps, _)), _) => ps.iter().skip(skip).cloned().collect(),
                (None, Some(fs)) if skip == 0 => fs.clone(),
                _ => return,
            };
            for (k, a) in args.iter_mut().enumerate() {
                let ArgKind::Expr(v) = &mut a.kind else {
                    continue;
                };
                let want = match &a.name {
                    Some(n) => expected.iter().find(|(p, _)| p == n),
                    None => expected.get(k),
                };
                if let Some((_, t)) = want {
                    nest(v, t);
                }
            }
        }
        ExprKind::Index(base, i) => {
            let known = match &base.kind {
                ExprKind::Name(n) => types.get(n.as_str()).map(yan_core::array::literal_ty),
                _ => None,
            };
            if let Some((is, dims)) = chain(i)
                && is.len() >= 2
                && match known {
                    Some(Some((ds, _))) => ds == dims,
                    Some(None) => false,
                    None => true,
                }
            {
                // In parentheses, `g[(i, j)]`, as the axes have been printed; a bare tuple
                // prints bare (13.2 `postfix`, #2830).
                **i = Expr {
                    paren: true,
                    ..e(ExprKind::Tuple(is))
                };
            }
        }
        _ => {}
    }
}

/// `v` nested by row when it is a flat list literal of every element of `t`, a literal-sized
/// array of rank 2 or more, and likewise inside a list, dict, tuple or option literal of such
/// arrays.
fn nest(v: &mut Expr, t: &y::Type) {
    let Some((dims, _)) = yan_core::array::literal_ty(t) else {
        return inside(v, t);
    };
    let ExprKind::List(xs) = &v.kind else {
        return;
    };
    let total: u64 = dims.iter().product();
    if dims.len() < 2 || u64::try_from(xs.len()).ok() != Some(total) {
        return;
    }
    let mut flat = std::mem::take(match &mut v.kind {
        ExprKind::List(xs) => xs,
        _ => unreachable!("a list"),
    })
    .into_iter();
    v.kind = rows(&mut flat, &dims);
}

/// [`nest`] in the elements of a literal of a built-in container of `t`.
fn inside(v: &mut Expr, t: &y::Type) {
    let arg = |n: &y::Named, k: usize| match n.args.get(k) {
        Some(y::TArg::Type(t)) => Some(t.clone()),
        _ => None,
    };
    match (t, &mut v.kind) {
        (y::Type::Named(n), ExprKind::List(xs)) if n.path == ["List"] => {
            if let Some(e) = arg(n, 0) {
                xs.iter_mut().for_each(|x| nest(x, &e));
            }
        }
        (y::Type::Named(n), ExprKind::Dict(kvs)) if n.path == ["Map"] => {
            if let (Some(k), Some(e)) = (arg(n, 0), arg(n, 1)) {
                for (a, b) in kvs {
                    nest(a, &k);
                    nest(b, &e);
                }
            }
        }
        (y::Type::Named(n), _) if n.path == ["Option"] => {
            if let Some(e) = arg(n, 0) {
                nest(v, &e);
            }
        }
        (y::Type::Tuple(ts), ExprKind::Tuple(xs)) if ts.len() == xs.len() => {
            xs.iter_mut().zip(ts).for_each(|(x, t)| nest(x, t));
        }
        _ => {}
    }
}

/// The next `dims`-shaped grid of elements of `flat`, row-major.
fn rows(flat: &mut impl Iterator<Item = Expr>, dims: &[u64]) -> ExprKind {
    match dims {
        [n] => ExprKind::List(flat.take(*n as usize).collect()),
        [n, rest @ ..] => ExprKind::List((0..*n).map(|_| e(rows(flat, rest))).collect()),
        [] => unreachable!("an array has an axis"),
    }
}

/// The indices and sizes of an offset chain: `std.array.offset2(off, i, extent, size)` with
/// `off` the chain of the axes before (or `0` before the first) and `extent` the product of
/// their sizes, as elaboration writes `a[(i, j, ..)]`.
fn chain(x: &Expr) -> Option<(Vec<Expr>, Vec<u64>)> {
    let ExprKind::Call(f, args) = &x.kind else {
        return None;
    };
    if !matches!(
        dotted(f).as_deref(),
        Some("array.offset2" | "std.array.offset2")
    ) {
        return None;
    }
    let [off, i, extent, size] = args.as_slice() else {
        return None;
    };
    let int = |a: &Arg| match &plain(a)?.kind {
        ExprKind::Lit(Lit::Int(n)) => n.parse::<u64>().ok(),
        _ => None,
    };
    let (extent, size) = (int(extent)?, int(size)?);
    let (mut is, mut dims) = if int(off) == Some(0) && extent == 1 {
        (Vec::new(), Vec::new())
    } else {
        let (is, dims) = chain(plain(off)?)?;
        (extent == dims.iter().product::<u64>()).then_some((is, dims))?
    };
    is.push(plain(i)?.clone());
    dims.push(size);
    Some((is, dims))
}

/// The expression of a positional argument.
fn plain(a: &Arg) -> Option<&Expr> {
    match (&a.name, &a.kind) {
        (None, ArgKind::Expr(x)) => Some(x),
        _ => None,
    }
}

/// `a.b.c` of a name and its attributes.
fn dotted(x: &Expr) -> Option<String> {
    match &x.kind {
        ExprKind::Name(n) => Some(n.clone()),
        ExprKind::Attr(b, n, _) => Some(format!("{}.{n}", dotted(b)?)),
        _ => None,
    }
}
