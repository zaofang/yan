//! The type an expression lowers to, read by lowering it once and undoing that lowering.

use super::*;

impl Lower<'_, '_, '_> {
    /// The type `e` lowers to. Its code, the join points it opens, its errors and the bindings
    /// it makes are discarded, a lambda it binds at its first call included, as are the
    /// copy-backs it queues, so lowering `e` again runs it once and binds what it binds (#3168).
    pub(super) fn probe(&mut self, e: &j::Expr) -> Option<Ty> {
        // A literal binds and moves nothing.
        if let j::ExprKind::Lit(_) = &e.kind {
            let (start, diags) = (self.out.len(), self.cx.diags.len());
            let r = self.atom(e, None);
            self.out.truncate(start);
            self.cx.diags.truncate(diags);
            return r.ok().map(|(_, t)| t).filter(|t| *t != Ty::Err);
        }
        self.probe_by(|l| l.atom(e, None))
    }

    /// The type `e` lowers to with each name in `narrow` narrowed first, as a conditional's arm
    /// lowers it (`arm`), undone as `probe` undoes it.
    pub(super) fn probe_narrowed(
        &mut self,
        e: &j::Expr,
        narrow: &[(String, Ty)],
        at: Span,
    ) -> Option<Ty> {
        if narrow.is_empty() {
            return self.probe(e);
        }
        self.probe_by(|l| {
            for (n, inner) in narrow {
                l.narrow_to(n, inner.clone(), at);
            }
            l.atom(e, None)
        })
    }

    fn probe_by(&mut self, f: impl FnOnce(&mut Self) -> R<(Atom, Ty)>) -> Option<Ty> {
        let (start, diags) = (self.out.len(), self.cx.diags.len());
        let joins = self.joins.last().map_or(0, Vec::len);
        let (bound, calls) = (self.bound.len(), self.fn_calls.len());
        let pending = self.pending.clone();
        let locals = self.locals.clone();
        let scopes = self.scopes.clone();
        let mutable = self.mutable.clone();
        let writeback = self.writeback.clone();
        let narrowed = self.narrow.len();
        let r = f(self);
        // A conditional opens a join point, which takes the code before it.
        if let Some(js) = self.joins.last_mut()
            && js.len() > joins
        {
            self.out = js.drain(joins..).next().expect("a new join point").before;
        }
        self.out.truncate(start);
        self.cx.diags.truncate(diags);
        self.bound.truncate(bound);
        self.fn_calls.truncate(calls);
        self.pending = pending;
        self.locals = locals;
        self.scopes = scopes;
        self.mutable = mutable;
        self.writeback = writeback;
        self.narrow.truncate(narrowed);
        match r {
            Ok((_, Ty::Err)) | Err(_) => None,
            Ok((_, t)) => Some(t),
        }
    }
}
