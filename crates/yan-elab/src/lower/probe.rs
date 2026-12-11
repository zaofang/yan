//! The type an expression lowers to, read by lowering it once and undoing that lowering; and a
//! lowering kept only when it reports no error.

use super::*;

/// What lowering an expression changes, saved to undo it.
pub(super) struct Saved {
    out: usize,
    diags: usize,
    joins: usize,
    bound: usize,
    calls: usize,
    arg_tys: usize,
    narrow: Vec<(String, String, usize, Option<u32>)>,
    pending: HashMap<String, (j::Expr, j::Expr)>,
    locals: HashMap<String, Local>,
    scopes: Vec<Vec<(String, Option<Local>)>>,
    mutable: HashSet<String>,
    writeback: Vec<(String, Place, Span)>,
    gone: HashMap<String, Ty>,
    ghosts: HashSet<String>,
    failing: HashMap<String, FailingClosure>,
    passes_failing: Option<FailingClosure>,
    raised: Option<Vec<(Ty, Span)>>,
    own_fail: Option<(Ty, (Ty, Span))>,
    borrows: HashMap<String, Vec<String>>,
    open: HashMap<String, Span>,
}

impl Lower<'_, '_, '_> {
    /// The type `e` lowers to. Its code, the join points it opens, its errors and the bindings
    /// it makes are discarded, a lambda it binds at its first call included, as are the
    /// copy-backs it queues and the failures it passes, so lowering `e` again runs it once and
    /// binds what it binds (#3168).
    pub(super) fn probe(&mut self, e: &j::Expr) -> Option<Ty> {
        // A literal binds and moves nothing.
        if let j::ExprKind::Lit(_) = &e.kind {
            let (start, diags) = (self.out.len(), self.cx.diags.len());
            let r = self.atom(e, None);
            self.out.truncate(start);
            self.cx.diags.truncate(diags);
            return r.ok().map(|(_, t)| t).filter(|t| *t != Ty::Err);
        }
        let saved = self.save();
        let r = self.atom(e, None);
        self.restore(saved);
        match r {
            Ok((_, Ty::Err)) | Err(_) => None,
            Ok((_, t)) => Some(t),
        }
    }

    /// `f`'s lowering, kept when it reports no error and undone, as `probe` undoes it, when it
    /// does.
    pub(super) fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> Option<T> {
        let saved = self.save();
        match f(self) {
            Ok(t)
                if !self.cx.diags[saved.diags..]
                    .iter()
                    .any(|d| d.code.starts_with('E')) =>
            {
                Some(t)
            }
            _ => {
                self.restore(saved);
                None
            }
        }
    }

    /// Whether `f` lowers with no error; its lowering is undone either way.
    pub(super) fn passes(&mut self, f: impl FnOnce(&mut Self) -> R<()>) -> bool {
        let saved = self.save();
        let ok = f(self).is_ok()
            && !self.cx.diags[saved.diags..]
                .iter()
                .any(|d| d.code.starts_with('E'));
        self.restore(saved);
        ok
    }

    fn save(&self) -> Saved {
        Saved {
            out: self.out.len(),
            diags: self.cx.diags.len(),
            joins: self.joins.last().map_or(0, Vec::len),
            bound: self.bound.len(),
            calls: self.fn_calls.len(),
            arg_tys: self.arg_tys.len(),
            // Entries are removed as well as pushed, so a length cannot restore it.
            narrow: self.narrow.clone(),
            pending: self.pending.clone(),
            locals: self.locals.clone(),
            scopes: self.scopes.clone(),
            mutable: self.mutable.clone(),
            writeback: self.writeback.clone(),
            gone: self.gone.clone(),
            ghosts: self.ghosts.clone(),
            failing: self.failing.clone(),
            passes_failing: self.passes_failing.clone(),
            raised: self.raised.clone(),
            own_fail: self.own_fail.clone(),
            borrows: self.borrows.clone(),
            open: self.open.clone(),
        }
    }

    fn restore(&mut self, s: Saved) {
        // A conditional opens a join point, which takes the code before it.
        if let Some(js) = self.joins.last_mut()
            && js.len() > s.joins
        {
            self.out = js.drain(s.joins..).next().expect("a new join point").before;
        }
        self.out.truncate(s.out);
        self.cx.diags.truncate(s.diags);
        self.bound.truncate(s.bound);
        self.fn_calls.truncate(s.calls);
        self.arg_tys.truncate(s.arg_tys);
        self.narrow = s.narrow;
        self.pending = s.pending;
        self.locals = s.locals;
        self.scopes = s.scopes;
        self.mutable = s.mutable;
        self.writeback = s.writeback;
        self.gone = s.gone;
        self.ghosts = s.ghosts;
        self.failing = s.failing;
        self.passes_failing = s.passes_failing;
        self.raised = s.raised;
        self.own_fail = s.own_fail;
        self.borrows = s.borrows;
        self.open = s.open;
    }
}
