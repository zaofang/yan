//! The type an expression lowers to, read by lowering it once and undoing that lowering.

use super::*;

impl Lower<'_, '_, '_> {
    /// The type `e` lowers to. Its code, the join points it opens, its errors and the bindings
    /// it makes are discarded, a lambda it binds at its first call included, as are the
    /// copy-backs it queues, so lowering `e` again runs it once and binds what it binds (#3168).
    pub(super) fn probe(&mut self, e: &j::Expr) -> Option<Ty> {
        let (start, diags) = (self.out.len(), self.cx.diags.len());
        // A literal binds and moves nothing.
        if let j::ExprKind::Lit(_) = &e.kind {
            let r = self.atom(e, None);
            self.out.truncate(start);
            self.cx.diags.truncate(diags);
            return r.ok().map(|(_, t)| t).filter(|t| *t != Ty::Err);
        }
        let joins = self.joins.last().map_or(0, Vec::len);
        let (bound, calls) = (self.bound.len(), self.fn_calls.len());
        let pending = self.pending.clone();
        let locals = self.locals.clone();
        let scopes = self.scopes.clone();
        let mutable = self.mutable.clone();
        let writeback = self.writeback.clone();
        let r = self.atom(e, None);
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
        match r {
            Ok((_, Ty::Err)) | Err(_) => None,
            Ok((_, t)) => Some(t),
        }
    }
}
