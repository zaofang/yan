//! A failing closure's fact follows the values written from it (4.6, R1199, #2686): a copy, a
//! move, an `Option` that carries it, an iterator that holds it, a `var` it is assigned to and a
//! join point's parameter (an `if` or `match` result). The sources are
//! [`yan_core::failing::sources`], the checker's too (`Binding::fails`), so "carries a failure"
//! has one representation; a direct call of any of these is a fallible call as the original's.

use super::*;

impl Lower<'_, '_, '_> {
    /// The failing closures that `ty` bound to `rhs` takes on from its sources, as one: the union
    /// of their failures in the order of R1173, and the first raise. Each source passes its
    /// closure into the new local, which answers for it from now on.
    pub(super) fn failing_from(&mut self, rhs: &Rhs, ty: &y::Type) -> Option<FailingClosure> {
        let names: Vec<String> = yan_core::failing::sources(ty, rhs)
            .into_iter()
            .map(str::to_owned)
            .collect();
        self.failing_join_of(&names)
    }

    /// The failing closures among the locals `names`, joined; each is passed.
    fn failing_join_of(&mut self, names: &[String]) -> Option<FailingClosure> {
        let mut out: Option<FailingClosure> = None;
        for n in names {
            let Some(f) = self.failing.get_mut(n) else {
                continue;
            };
            f.passed = true;
            let f = FailingClosure {
                passed: false,
                ..f.clone()
            };
            out = Some(match out {
                None => f,
                Some(h) => joined(h, &f),
            });
        }
        out
    }

    /// `root` also carries `f` from now on (a `var` written twice, a join point jumped to from
    /// two branches): its failure is the union, flow-insensitively, as the checker's.
    fn failing_gain(&mut self, root: &str, f: FailingClosure) {
        let now = match self.failing.remove(root) {
            Some(h) => FailingClosure {
                passed: h.passed && f.passed,
                ..joined(h, &f)
            },
            None => f,
        };
        self.failing.insert(root.to_owned(), now);
    }

    /// A statement about to be emitted: `x = rhs` writes the failure `rhs` carries into `x`
    /// (a `var` that an `if` or `match` result is assigned to, or one reassigned). A write to a
    /// field stores it, which the checker refuses (E426).
    pub(super) fn failing_emit(&mut self, kind: &StmtKind) {
        let StmtKind::Assign { place, rhs, .. } = kind else {
            return;
        };
        if !place.projs.is_empty() {
            return;
        }
        let Some(ty) = self.locals.get(&place.root).map(|l| l.ty.core()) else {
            return;
        };
        if let Some(f) = self.failing_bound(rhs, &ty) {
            self.failing_gain(&place.root, f);
        }
    }

    /// The join point `k`, whose parameter is `v`, is jumped to from `branch`: `v` carries the
    /// failures of the locals the jumps pass it.
    pub(super) fn failing_join(&mut self, branch: &y::Stmt, k: &str, v: &str) {
        let mut names = Vec::new();
        jump_args(std::slice::from_ref(branch), k, &mut names);
        if let Some(f) = self.failing_join_of(&names) {
            self.failing_gain(v, f);
        }
    }
}

impl Lower<'_, '_, '_> {
    /// Whether this function's `fail` is being inferred (15.3, [`crate::infer_fail`]).
    pub(super) fn inferring(&self) -> bool {
        self.cx
            .inferring
            .as_ref()
            .is_some_and(|i| i.item == self.item)
    }

    /// `e` passes up out of a function whose `fail` is being inferred: it is counted, unless
    /// inference does not count the raise being lowered. Whether inference took it, in place of
    /// E310; a raise inside a lambda is the lambda's own failure (R1200), not taken here.
    pub(super) fn infer_raise(&mut self, e: &Ty) -> bool {
        if self.raised.is_some() || !self.inferring() {
            return false;
        }
        if let Some(i) = &mut self.cx.inferring
            && !i.skip
        {
            i.raised.push(e.clone());
        }
        true
    }

    /// `lower` with its raise left uncounted by inference when `skip`: a `?` on a std,
    /// capability or method call, or on a `Result` value (#2698 D3).
    pub(super) fn infer_skipping<T>(
        &mut self,
        skip: bool,
        lower: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let outer = self
            .cx
            .inferring
            .as_mut()
            .map(|i| std::mem::replace(&mut i.skip, skip));
        let r = lower(self);
        if let (Some(i), Some(outer)) = (&mut self.cx.inferring, outer) {
            i.skip = outer;
        }
        r
    }

    /// Whether inference counts `?` on a call of `f`: a module function or a failing closure
    /// this function writes, called by its bare name.
    pub(super) fn infer_counts(&self, f: &j::Expr) -> bool {
        match &f.kind {
            j::ExprKind::Name(n) => {
                self.failing.contains_key(n)
                    || (!self.value_bound(n)
                        && self.g.fns.contains_key(n)
                        && !self.g.std_fns.contains(n))
            }
            _ => false,
        }
    }
}

/// `h` and `f` as one failing closure: the union of their failures, `h`'s members first
/// (R1173), and the first raise.
fn joined(mut h: FailingClosure, f: &FailingClosure) -> FailingClosure {
    let members = |t: &Ty| match t {
        Ty::Union(ms) => ms.clone(),
        t => vec![t.clone()],
    };
    let mut ms = yan_core::failing::call_fail(&members(&h.fail), &members(&f.fail));
    h.fail = if ms.len() == 1 {
        ms.remove(0)
    } else {
        Ty::Union(ms)
    };
    h.raise = h.raise.or_else(|| f.raise.clone());
    h
}

/// The locals passed to `k` by the jumps among `stmts` and the blocks inside them.
fn jump_args(stmts: &[y::Stmt], k: &str, out: &mut Vec<String>) {
    for s in stmts {
        let blocks: Vec<&y::Block> = match &s.kind {
            StmtKind::Jump { name, args } if name == k => {
                for a in args {
                    if let Atom::Name(n, _) = a {
                        out.push(n.clone());
                    }
                }
                Vec::new()
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                std::iter::once(then).chain(els).collect()
            }
            StmtKind::Match { arms, .. } => arms.iter().map(|(_, b)| b).collect(),
            StmtKind::Par { blocks, .. } => blocks.iter().collect(),
            StmtKind::Loop { body, .. }
            | StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Unsafe(body) => vec![body],
            _ => Vec::new(),
        };
        for b in blocks {
            jump_args(&b.stmts, k, out);
        }
    }
}
