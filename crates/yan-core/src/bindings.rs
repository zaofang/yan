//! The types of the names a pattern binds, from the type of the value it matches. A trait
//! method dispatches on the declared type of its first argument, so the passes that resolve
//! one statically (instantiating generic impls, the interpreter) follow pattern bindings here.

use crate::ast::*;
use crate::subst;
use std::collections::HashSet;

/// Where a pattern stands, which decides what a bare name in it means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    /// The whole pattern of a `let`: a name there always binds, so `let A: S = s` declares a
    /// local `A` even where a variant without fields is named `A`, as the checker binds it.
    Let,
    /// A `match` arm's pattern, or a part of any pattern: a name of a variant without fields
    /// there tests for that variant and binds nothing.
    Test,
}

impl Site {
    /// Whether a bare name at this site binds, where `unit` says whether it names a variant
    /// without fields. The one rule every pass that renames or types binders follows.
    pub fn binds(self, unit: impl FnOnce() -> bool) -> bool {
        self == Site::Let || !unit()
    }
}

/// Calls `out` with each name `p` binds and its type, when the matched value has type `t` and
/// `p` stands at `site`. A refinement binds as its base type does, and its binder keeps it.
pub fn bind<'p>(
    m: &Module,
    p: &'p Pat,
    t: &Type,
    site: Site,
    out: &mut dyn FnMut(&'p Name, &Type),
) {
    let part = Site::Test;
    match (p, t) {
        (Pat::Bind(n), _) => {
            if site.binds(|| matches!(t, Type::Named(sum) if is_unit(m, sum, n))) {
                out(n, t)
            }
        }
        (_, Type::Refined { ty, .. }) => bind(m, p, ty, site, out),
        (Pat::Tuple(ps), Type::Tuple(ts)) => ps
            .iter()
            .zip(ts)
            .for_each(|(p, t)| bind(m, p, t, part, out)),
        (Pat::Or(ps), _) => ps.iter().for_each(|p| bind(m, p, t, part, out)),
        (Pat::Slice { elems, rest }, Type::Named(n)) => {
            if let Some(TArg::Type(e)) = n.args.first() {
                elems.iter().for_each(|p| bind(m, p, e, part, out));
            }
            if let Some(Some(r)) = rest {
                out(r, t);
            }
        }
        (
            Pat::Ctor {
                path,
                fields: Some((fs, _)),
            },
            Type::Named(n),
        ) => {
            let ctor = path.last().expect("paths are non-empty");
            for (f, sub) in fs {
                if let Some(ft) = field(m, n, ctor, f) {
                    bind(m, sub, &ft, part, out);
                }
            }
        }
        _ => {}
    }
}

/// Whether `name` is a variant without fields of the sum type `n`.
fn is_unit(m: &Module, n: &Named, name: &str) -> bool {
    match item(m, n) {
        Some(ItemKind::Sum(s)) => (s.variants.iter())
            .any(|v| v.name == name && v.fields.as_deref().is_none_or(<[Field]>::is_empty)),
        _ => false,
    }
}

/// The record or sum `n` names: the one declared at its whole path, else one whose last segment
/// is its last, as a name the module refers to unqualified.
pub(crate) fn item<'m>(m: &'m Module, n: &Named) -> Option<&'m ItemKind> {
    let head = n.path.last()?;
    let path = |k: &'m ItemKind| match k {
        ItemKind::Record(r) => Some(&r.path),
        ItemKind::Sum(s) => Some(&s.path),
        _ => None,
    };
    let items = || (crate::prelude::items().iter().chain(&m.items)).map(|it| &it.kind);
    (items().find(|k| path(k) == Some(&n.path)))
        .or_else(|| items().find(|k| path(k).and_then(|p| p.last()) == Some(head)))
}

/// The type of field `f` of constructor `ctor` in a value of type `n`.
pub(crate) fn field(m: &Module, n: &Named, ctor: &str, f: &str) -> Option<Type> {
    let (tparams, fields) = match item(m, n)? {
        ItemKind::Record(r) => (&r.tparams, &r.fields),
        ItemKind::Sum(s) => {
            let v = s.variants.iter().find(|v| v.name == ctor)?;
            (&s.tparams, v.fields.as_ref()?)
        }
        _ => return None,
    };
    let field = fields.iter().find(|x| x.name == f)?;
    Some(subst::apply(&field.ty, tparams, &n.args))
}

/// The join points a block jumps to that no block within it declares (`Block.jumpsOut`).
fn jumps_out(b: &Block) -> Vec<&str> {
    let mut out = Vec::new();
    for s in &b.stmts {
        let inner: Vec<&Block> = match &s.kind {
            StmtKind::Jump { name, .. } => {
                out.push(name.as_str());
                continue;
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                std::iter::once(then).chain(els).collect()
            }
            StmtKind::Match { arms, .. } => arms.iter().map(|(_, b)| b).collect(),
            StmtKind::Loop { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => vec![body],
            StmtKind::Par { blocks, .. } => blocks.iter().collect(),
            _ => Vec::new(),
        };
        out.extend(inner.into_iter().flat_map(jumps_out));
    }
    let declared: Vec<&str> = (b.stmts.iter())
        .filter_map(|s| match &s.kind {
            StmtKind::Jp { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect();
    out.retain(|k| !declared.contains(k));
    out
}

/// A `par` whose branches jump to no join point outside them exports what its branches bind
/// to the enclosing block (`parExports`), so their bindings are no boundary.
pub fn par_exports(blocks: &[Block]) -> bool {
    blocks.iter().all(|b| jumps_out(b).is_empty())
}

/// The join points of the `par` branch `b` whose bodies are part of the branch rather than
/// scopes of their own: those at the top of the branch and, recursively, those at the top of
/// such a body. A binding the surface writes at the top of a branch (`v = f() else d`) lands in
/// the body of a join point there, and a nested `else` (`v = (f() else e -> d) else d`) puts
/// that join point at the top of another (#4279). What these bodies bind is what the branch
/// binds: visible after the `par` (9.2) and owned to the end of the enclosing block, so the
/// ownership fact (`yan-opt` `owned`), the drop pass, its check (`yan-check` `post`) and the
/// join point rewrite (`yan-opt` `joins`) declare these bodies into the enclosing scope. Join
/// points anywhere else in the branch (in an arm, a loop or any other nested block) keep a scope
/// of their own. Identified by address.
pub fn branch_jps(b: &Block) -> HashSet<*const Stmt> {
    let mut out = HashSet::new();
    let mut todo = vec![b];
    while let Some(b) = todo.pop() {
        for s in &b.stmts {
            if let StmtKind::Jp { body, .. } = &s.kind {
                out.insert(std::ptr::from_ref(s));
                todo.push(body);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_variant_without_fields_binds_nothing() {
        let (m, d) = crate::parse(
            "t.yir",
            "module t\nsum S { A, B { x: i64 } }\nfn f() -> Unit {\n    ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let s = Type::Named(Named {
            path: vec!["S".into()],
            args: Vec::new(),
        });
        let names = |p: &Pat| {
            let mut out = Vec::new();
            bind(&m, p, &s, Site::Test, &mut |n, _| out.push(n.clone()));
            out
        };
        assert!(names(&Pat::Bind("A".into())).is_empty());
        assert_eq!(names(&Pat::Bind("a".into())), ["a"]);
        // `B` has a field, so a name `B` is a binder.
        assert_eq!(names(&Pat::Bind("B".into())), ["B"]);
    }

    #[test]
    fn a_branch_holds_the_join_points_at_its_top_and_at_the_top_of_their_bodies() {
        // `k2` and `k6` (a nested `else`, #4279) are part of the branch; `k9`, in an arm, is not.
        let (m, d) = crate::parse(
            "t.yir",
            "module t\nfn f(let c: bool) -> Unit {\n par {\n  {\n   jp k2(let a: i64) {\n\
             jp k6(let b: i64) {\n     let v: i64 = b\n    }\n    if c {\n\
             jp k9() {\n      let w: i64 = a\n     }\n     jump k9()\n    }\n    jump k6(a)\n\
             }\n   jump k2(1)\n  }\n }\n ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let ItemKind::Fn(f) = &m.items[0].kind else {
            panic!("a function")
        };
        let body = f.body.as_ref().expect("a body");
        let StmtKind::Par { blocks, .. } = &body.stmts[0].kind else {
            panic!("a par")
        };
        let jps = branch_jps(&blocks[0]);
        let StmtKind::Jp { body: k2, .. } = &blocks[0].stmts[0].kind else {
            panic!("k2")
        };
        assert_eq!(jps.len(), 2);
        assert!(jps.contains(&std::ptr::from_ref(&blocks[0].stmts[0])));
        assert!(jps.contains(&std::ptr::from_ref(&k2.stmts[0])));
    }

    #[test]
    fn a_let_binds_its_name_even_where_a_variant_has_it() {
        let (m, d) = crate::parse("t.yir", "module t\nsum S { A, B }\n");
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let s = Type::Named(Named {
            path: vec!["S".into()],
            args: Vec::new(),
        });
        let names = |p: &Pat, site| {
            let mut out = Vec::new();
            bind(&m, p, &s, site, &mut |n, t| {
                out.push((n.clone(), t.clone()))
            });
            out
        };
        assert_eq!(
            names(&Pat::Bind("A".into()), Site::Let),
            [("A".into(), s.clone())]
        );
        assert!(names(&Pat::Bind("A".into()), Site::Test).is_empty());
        // Only the whole pattern of a `let` is a binder whatever its name: a part tests.
        let pair = Type::Tuple(vec![s.clone(), s.clone()]);
        let mut out = Vec::new();
        let p = Pat::Tuple(vec![Pat::Bind("A".into()), Pat::Bind("x".into())]);
        bind(&m, &p, &pair, Site::Let, &mut |n, _| out.push(n.clone()));
        assert_eq!(out, ["x"]);
    }
}
