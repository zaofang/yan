//! `&` of a field or element (R903): the call takes a temporary standing for the place, `inout`,
//! and the temporary is stored back into the place right after the statement that makes the
//! call. That is the one copy-back point (#2995): an argument (`f(&xs[i])`) and a method
//! receiver (`xs[i].append(x)`) both register here, and `emit` stores back when it emits the
//! call. A call that propagates its failure (`f(&xs[i])?`) is caught as a `Result` first, so
//! the store runs before the failure leaves (R765). A call in a `while` condition or on the
//! right of `and`/`or` is emitted where it runs, so its copy-back runs exactly when the call
//! does.

use super::*;

impl Lower<'_, '_, '_> {
    /// A temporary for the place `p` of type `t`, for a call to take `inout`. It aliases the
    /// place (a projection moves nothing), and the call's statement stores it back.
    pub(super) fn lend_place(&mut self, p: Place, t: &Ty, at: Span) -> Atom {
        let n = self.fresh("w");
        self.bind(&n, true, t, Rhs::Proj(p.clone()), at, at);
        self.writeback.push((n.clone(), p, at));
        Atom::Name(n, at)
    }

    /// `&x` of an optional `x` narrowed to the local `m`: the call writes `m`, and its statement
    /// stores `m` back into `x`, so the write reaches `x` and ends its narrowing after the branch.
    /// A value that is not copied would be moved out of `m` by the store; #3348 tracks that case.
    pub(super) fn write_narrowed_back(&mut self, e: &j::Expr, m: &str, t: &Ty, at: Span) {
        if let j::ExprKind::Name(n) = &e.kind
            && self.narrowed(n) == Some(m)
            && t.is_copy()
        {
            let place = Place {
                root: n.clone(),
                root_span: e.span,
                projs: Vec::new(),
            };
            self.writeback.push((m.to_owned(), place, at));
        }
    }

    /// Whether `c` takes a lent temporary, which its statement stores back.
    pub(super) fn lends(&self, c: &y::Call) -> bool {
        c.args.iter().any(|a| {
            matches!(a, Arg::Value(Conv::Inout, Atom::Name(n, _), _)
                if self.writeback.iter().any(|(t, ..)| t == n))
        })
    }

    /// Whether `c` takes a lent temporary that its statement stores back into `root`.
    pub(super) fn lends_to(&self, c: &y::Call, root: &str) -> bool {
        c.args.iter().any(|a| {
            matches!(a, Arg::Value(Conv::Inout, Atom::Name(n, _), _)
                if self.writeback.iter().any(|(t, p, _)| t == n && p.root == root))
        })
    }

    /// After `emit` pushed a statement: the copy-back of each lent temporary its call takes
    /// `inout`.
    pub(super) fn copy_back(&mut self) {
        if self.writeback.is_empty() {
            return;
        }
        let Some(last) = self.out.last() else { return };
        let call = match &last.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                match rhs {
                    Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => c,
                    _ => return,
                }
            }
            _ => return,
        };
        let lent: Vec<String> = call
            .args
            .iter()
            .filter_map(|a| match a {
                Arg::Value(Conv::Inout, Atom::Name(n, _), _) => Some(n.clone()),
                _ => None,
            })
            .collect();
        for n in lent {
            let Some(k) = self.writeback.iter().position(|(t, ..)| *t == n) else {
                continue;
            };
            let (t, place, at) = self.writeback.remove(k);
            // The temp aliases the place: a projection moves nothing, so the place keeps
            // its owner and nothing is dropped or double-owned.
            let mut rhs = Rhs::Proj(Place {
                root: t.clone(),
                root_span: at,
                projs: Vec::new(),
            });
            // A narrowed optional takes its value back as `Some`.
            if place.projs.is_empty()
                && let (Some(to), Some(from)) = (self.locals.get(&place.root), self.locals.get(&t))
                && to.ty != from.ty
            {
                let (to, from) = (to.ty.clone(), from.ty.clone());
                rhs = self.inject(rhs, from, Some(&to), at).0;
            }
            self.emit(
                StmtKind::Assign {
                    place,
                    rhs,
                    rhs_span: at,
                },
                at,
            );
        }
    }
}
