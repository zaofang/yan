//! What an arm of a plain `par` changes of the names bound outside the block. On the pool an arm
//! can run though one before it leaves (RFC 0086 D8), and in source order it never ran then, so
//! the caller must keep each of those names as it was: [`crate::pool`] has such an arm wait for
//! those before it that can leave (#5074).

use super::*;
use yan_check::own;

/// The names an arm binds.
#[derive(Default)]
struct Bound<'m> {
    tys: Tys<'m>,
    /// What a name that a projection or a pattern binds is a part of.
    part_of: HashMap<&'m str, &'m str>,
}

impl<'m> Bound<'m> {
    fn of(b: &'m y::Block) -> Self {
        let mut out = Self::default();
        yan_core::path::walk_body(b, &mut |_, n| {
            if let yan_core::path::Node::Stmt(s) = n {
                out.stmt(&s.kind);
            }
        });
        out
    }

    fn stmt(&mut self, k: &'m y::StmtKind) {
        match k {
            y::StmtKind::Let {
                pat: y::Pat::Bind(n),
                ty,
                rhs,
                ..
            } => {
                self.tys.insert(n.clone(), ty);
                if let y::Rhs::Proj(p) = rhs {
                    self.part(n, &p.root);
                }
            }
            y::StmtKind::Let {
                pat,
                rhs: y::Rhs::Proj(y::Place { root, .. }) | y::Rhs::Atom(y::Atom::Name(root, _)),
                ..
            } => self.pat(pat, root),
            y::StmtKind::Match {
                scrutinee: y::Atom::Name(root, _),
                arms,
            } => arms.iter().for_each(|(p, _)| self.pat(p, root)),
            _ => {}
        }
    }

    fn pat(&mut self, p: &'m y::Pat, root: &'m str) {
        match p {
            y::Pat::Bind(n) => self.part(n, root),
            y::Pat::Ctor {
                fields: Some((fs, _)),
                ..
            } => fs.iter().for_each(|(_, p)| self.pat(p, root)),
            y::Pat::Tuple(ps) | y::Pat::Or(ps) => ps.iter().for_each(|p| self.pat(p, root)),
            y::Pat::Slice { elems, rest } => {
                elems.iter().for_each(|p| self.pat(p, root));
                for n in rest.iter().flatten() {
                    self.part(n, root);
                }
            }
            _ => {}
        }
    }

    /// `n` is a part of `root`.
    fn part(&mut self, n: &'m str, root: &'m str) {
        self.part_of.insert(n, self.root(root));
    }

    /// The name that owns the value of `n`.
    fn root<'n>(&self, n: &'n str) -> &'n str
    where
        'm: 'n,
    {
        self.part_of.get(n).copied().unwrap_or(n)
    }
}

impl<'m> Fn<'_, 'm> {
    /// Whether arm `b`, before it is lowered, may move or drop a value that a name from outside
    /// it owns, or write one that is not in the name's own words.
    pub(super) fn alters(&self, b: &'m y::Block) -> bool {
        self.block_alters(b, &Bound::of(b))
    }

    fn block_alters(&self, b: &'m y::Block, bound: &Bound<'m>) -> bool {
        // A drop before a `return` or `fail` waits for the caller (`unwind.rs`).
        let leaves = matches!(
            b.stmts.last().map(|s| &s.kind),
            Some(y::StmtKind::Ret(_) | y::StmtKind::Fail(_))
        );
        b.stmts.iter().any(|s| match &s.kind {
            y::StmtKind::Drop(_) if leaves => false,
            k => self.stmt_alters(k, bound) || self.reaches_out(s, bound),
        })
    }

    fn stmt_alters(&self, k: &'m y::StmtKind, bound: &Bound<'m>) -> bool {
        let rhs = match k {
            y::StmtKind::Assign { place, rhs, .. } => {
                if self.kept(&place.root, bound) {
                    return true;
                }
                Some(rhs)
            }
            y::StmtKind::Let { rhs, .. } | y::StmtKind::Rhs(rhs) => Some(rhs),
            _ => None,
        };
        let c = own::consumption(k, &HashMap::new());
        let partial = c.partial.iter().map(|(n, _)| n);
        if c.whole.iter().any(|n| self.moves(n, bound))
            || partial.into_iter().any(|n| self.kept(n, bound))
        {
            return true;
        }
        let lends = |c: &y::Call| {
            c.args.iter().any(|a| match a {
                y::Arg::Value(y::Conv::Inout, y::Atom::Name(n, _), _) => self.kept(n, bound),
                y::Arg::Place(p, _) => self.kept(&p.root, bound),
                _ => false,
            })
        };
        let by_rhs = rhs.is_some_and(|r| match r {
            y::Rhs::Call(c) | y::Rhs::Try(c) | y::Rhs::Propagate { call: c, .. } => lends(c),
            y::Rhs::Closure(c) => {
                (c.captures.iter()).any(|(conv, n, _)| *conv != y::Conv::Let && self.kept(n, bound))
            }
            _ => false,
        });
        let inner: Vec<&y::Block> = match k {
            y::StmtKind::If { then, els, .. } | y::StmtKind::ComptimeIf { then, els, .. } => {
                std::iter::once(then).chain(els).collect()
            }
            y::StmtKind::Match { arms, .. } => arms.iter().map(|(_, b)| b).collect(),
            y::StmtKind::Loop { body, .. }
            | y::StmtKind::Jp { body, .. }
            | y::StmtKind::With { body, .. }
            | y::StmtKind::Deadline { body, .. }
            | y::StmtKind::ComptimeFor { body, .. }
            | y::StmtKind::Unsafe(body) => vec![body],
            _ => Vec::new(),
        };
        by_rhs
            || matches!(k, y::StmtKind::Become(c) if lends(c))
            || inner.into_iter().any(|b| self.block_alters(b, bound))
    }

    /// A move of `n` takes a value from a name outside the arm.
    fn moves(&self, n: &str, bound: &Bound<'m>) -> bool {
        let copy = |t: &&y::Type| self.types.ctors.is_copy(t);
        !bound.tys.get(n).is_some_and(copy) && self.kept(n, bound)
    }

    /// `n` is, or is a part of, a name outside the arm whose value a write changes for others
    /// too: it is not all in the name's own words.
    fn kept(&self, n: &str, bound: &Bound<'m>) -> bool {
        let root = bound.root(n);
        let Some(v) = self.names.get(root) else {
            return false;
        };
        self.by_ref.contains(root) || self.has_heap(&v.shape) || borrows(&v.shape)
    }

    /// `s` names a value from outside the arm that memory can be written through, such as a
    /// `MutView`, a pointer or a closure.
    fn reaches_out(&self, s: &'m y::Stmt, bound: &Bound<'m>) -> bool {
        let mut found = false;
        yan_core::reads::names(s, &mut |n| {
            let root = bound.root(n);
            let Some(v) = self.names.get(root) else {
                return;
            };
            let read_only =
                |t: &&y::Type| self.types.ctors.is_view(t) && !self.types.ctors.is_mut_view(t);
            found |= borrows(&v.shape) && !self.tys.get(root).is_some_and(read_only);
        });
        found
    }
}

/// A value of shape `s` can reach memory that it does not own.
fn borrows(s: &Shape) -> bool {
    match s {
        Shape::View(_) | Shape::Ptr | Shape::Ref(_) | Shape::Fn(..) => true,
        Shape::Rec(_, fs) => fs.iter().any(|(_, s)| borrows(s)),
        Shape::Tuple(ss) => ss.iter().any(borrows),
        Shape::Sum(_, vs) => vs.iter().flat_map(|(_, fs)| fs).any(|(_, s)| borrows(s)),
        _ => false,
    }
}
