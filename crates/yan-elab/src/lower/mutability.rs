//! Which locals a body makes mutable (R214, R421), and the mutable `case` binders that follow
//! from it (#4514).
//!
//! The first `x = e` in a function binds `x`, so a name is mutable when the function assigns
//! it again. A name a `for` target or a `case` pattern binds has no such first assignment: its
//! binder binds it, so it is mutable when its scope (the loop's body; the case's guard and arm)
//! assigns it at all, or does anything else R421 counts. Yan declares mutability instead (15.3),
//! so there a binder is never inferred mutable.

use super::*;

/// R421: a local is mutable when the function assigns it again, assigns through it, passes
/// it as `&x`, or calls a method with a `var` receiver on it. With `binders` (Yan Agent), a name
/// a `for` target or a `case` pattern binds is mutable when its scope does any of these, a
/// first `x = e` there included. `receivers`: a method's receiver counts.
pub(super) fn mutables(
    g: &Globals,
    stmts: &[j::Stmt],
    (binders, receivers): (bool, bool),
    assigned: &mut HashMap<String, usize>,
    out: &mut HashSet<String>,
) {
    for s in stmts {
        match &s.kind {
            j::StmtKind::Assign { target, .. } => {
                let names: Vec<&j::Expr> = match &target.kind {
                    j::ExprKind::Tuple(ts) => ts.iter().collect(),
                    _ => vec![target],
                };
                for t in names {
                    match &t.kind {
                        j::ExprKind::Name(n) => *assigned.entry(n.clone()).or_default() += 1,
                        _ => {
                            if let Some(r) = root(t) {
                                out.insert(r.to_owned());
                            }
                        }
                    }
                }
            }
            j::StmtKind::AugAssign { target, .. } => {
                if let Some(r) = root(target) {
                    out.insert(r.to_owned());
                }
            }
            j::StmtKind::Bind {
                mutable: true,
                target,
                ..
            } => {
                out.insert(target.clone());
            }
            _ => {}
        }
        for e in stmt_exprs(s) {
            changes(g, e, receivers, out);
        }
        if binders {
            for (names, guard, body) in scopes(s) {
                let mut a = HashMap::new();
                let mut o = HashSet::new();
                mutables(g, body, (binders, receivers), &mut a, &mut o);
                if let Some(e) = guard {
                    changes(g, e, receivers, &mut o);
                }
                out.extend(
                    names
                        .into_iter()
                        .filter(|n| a.contains_key(n) || o.contains(n)),
                );
            }
        }
        for b in sub_blocks(s) {
            mutables(g, b, (binders, receivers), assigned, out);
        }
    }
}

/// The roots `e` passes as `&x`, or uses as the receiver of a method with a `var` receiver.
fn changes(g: &Globals, e: &j::Expr, receivers: bool, out: &mut HashSet<String>) {
    walk(e, &mut |e| {
        if let j::ExprKind::Call(f, args) = &e.kind {
            for a in args {
                if let j::ArgKind::Ref(x) = &a.kind
                    && let Some(r) = view::ref_root(x)
                {
                    out.insert(r.to_owned());
                }
            }
            if receivers
                && let j::ExprKind::Attr(recv, m, _) = &f.kind
                && let Some(r) = root(recv)
            {
                let var_first = g
                    .fns
                    .get(m)
                    .and_then(|s| s.params.first())
                    .is_some_and(|p| p.conv == Conv::Inout);
                if var_first || MUTATING.contains(&m.as_str()) || crate::stdlib::mutates_receiver(m)
                {
                    out.insert(r.to_owned());
                }
            }
        }
    });
}

type Scope<'s> = (Vec<String>, Option<&'s j::Expr>, &'s [j::Stmt]);

/// The names each binder of `s` binds, with the scope they are bound in: a `for` target in the
/// loop's body, a `case` pattern's names (an `as` name among them) in the case's guard and arm.
/// A bare name of a pattern that tests for a variant is among them; it is no binder, and a
/// write to it in the arm is a write to a local of that name, which is mutable anyway.
fn scopes(s: &j::Stmt) -> Vec<Scope<'_>> {
    use j::StmtKind as K;
    match &s.kind {
        K::For { target, body, .. }
        | K::Par {
            body: j::ParBody::For { target, body, .. },
            ..
        } => vec![(target.clone(), None, body)],
        K::Match { cases, .. } => cases
            .iter()
            .map(|c| {
                (
                    bounds::pat_names(&c.pat),
                    c.guard.as_ref(),
                    &c.body.stmts[..],
                )
            })
            .collect(),
        _ => Vec::new(),
    }
}

impl Lower<'_, '_, '_> {
    /// Whether the first `n = e`, with `rhs` of type `ty` for `e`, binds a `var`. A call on an
    /// actor handle is a message that changes the actor and never the handle, whatever its handler
    /// does to `self`, so a name for a handle held in another value stays that (R1670).
    pub(super) fn binds_var(&self, n: &str, rhs: &Rhs, ty: &Ty) -> bool {
        let of = |t: &Ty| matches!(t, Ty::Coll("Actor" | "SendOnly", _));
        let handle = of(ty) || matches!(ty, Ty::Coll("Remote", ts) if ts.first().is_some_and(of));
        let part = matches!(rhs, Rhs::Proj(p) if !p.projs.is_empty());
        self.mutable.contains(n) && !(part && handle && self.only_called.contains(n))
    }

    /// The binders of case pattern `p` (`binds`, of the names R214 makes mutable, in Yan Agent)
    /// renamed in `p` to generated names, which `binds` then names: Yan Core binds a pattern's
    /// names immutably, so `rebind_mutable` binds each such name `var` to its generated one at
    /// the head of the arm, and raise prints the pair as the binder (#4514). With the written
    /// name and its generated one, in `binds` order.
    pub(super) fn mutable_binders(
        &mut self,
        p: &mut y::Pat,
        binds: &mut [(String, Ty)],
    ) -> Vec<(String, String)> {
        if self.cx.yn {
            return Vec::new();
        }
        let mut out = Vec::new();
        for (n, _) in binds.iter_mut() {
            if !self.mutable.contains(n.as_str()) {
                continue;
            }
            let fresh = self.fresh("b");
            rename(p, n, &fresh);
            out.push((mem::replace(n, fresh.clone()), fresh));
        }
        out
    }

    /// Whether the `as` name `n` of a case is bound `var`: in Yan Agent, when R214 makes it
    /// mutable.
    pub(super) fn mutable_alias(&self, n: &str) -> bool {
        !self.cx.yn && self.mutable.contains(n)
    }

    /// `var n = b` for each written name `n` and its generated binder `b` from
    /// `mutable_binders`, once `b` is declared; `copy b` where `b` views a list element and is
    /// not `Copy`, as a `for` target's `var` holds a copy of its element.
    pub(super) fn rebind_mutable(&mut self, renamed: Vec<(String, String)>, at: Span) {
        for (n, b) in renamed {
            let Some(ty) = self.locals.get(&b).map(|l| l.ty.clone()) else {
                continue;
            };
            let rhs = if self.element_view(&b).is_some() && !ty.is_copy() {
                Rhs::Copy(Place {
                    root: b,
                    root_span: at,
                    projs: Vec::new(),
                })
            } else {
                Rhs::Atom(Atom::Name(b, at))
            };
            self.bind(&n, true, &ty, rhs, at, at);
        }
    }
}

/// `p` with binder `from` named `to`.
fn rename(p: &mut y::Pat, from: &str, to: &str) {
    match p {
        y::Pat::Bind(n) if n == from => *n = to.to_owned(),
        y::Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs.iter_mut().for_each(|(_, q)| rename(q, from, to)),
        y::Pat::Tuple(ps) | y::Pat::Or(ps) => ps.iter_mut().for_each(|q| rename(q, from, to)),
        y::Pat::Slice { elems, rest } => {
            elems.iter_mut().for_each(|q| rename(q, from, to));
            if let Some(Some(n)) = rest
                && n == from
            {
                *n = to.to_owned();
            }
        }
        y::Pat::Bind(_)
        | y::Pat::Wild
        | y::Pat::Lit(_)
        | y::Pat::Range(..)
        | y::Pat::Ctor { fields: None, .. } => {}
    }
}
