//! A failure carried outside the type (4.6, RFC 0166). A fail-transparent closure, an `Option`
//! carrying one and an iterator holding one fail with a fact this function keeps per local
//! (`Binding::fails`), not with their type, so a call of one is checked only here. Such a value
//! may not leave the function: returned, stored, passed to a `sink` parameter or yielded, it is
//! E426. A closure bound at a function type with `fail` records its failure and is not
//! transparent, so it may escape.

use super::{Cx, How, error};
use yan_core::ast::{Name, Rhs, Type};
use yan_core::failing::{call_fail_type, sources, transparent};
use yan_core::type_text;
use yan_diag::Span;

/// An escaping use of a local that carries no failure yet: name, place, and how it escapes
/// (`None`: yielded).
pub(crate) type Escape = (Name, Span, Option<How>);

impl Cx<'_, '_> {
    /// The locals whose failure a local bound at `ty` to `rhs` takes on
    /// ([`yan_core::failing::sources`]). Their use there passes the fact into the new local,
    /// whose own escape is checked, so it is not an escape.
    pub(crate) fn failing_sources(ty: &Type, rhs: &Rhs) -> Vec<Name> {
        sources(ty, rhs).into_iter().map(str::to_owned).collect()
    }

    /// The failure a local bound at `ty` to `rhs` carries outside its type: a closure's when it
    /// is fail-transparent, else the union of its sources' ([`Cx::failing_sources`]).
    pub(crate) fn failing_of(&self, ty: &Type, rhs: &Rhs) -> Option<Type> {
        if let Rhs::Closure(c) = rhs {
            return transparent(ty, c, self.def.fail.as_ref());
        }
        Self::failing_sources(ty, rhs)
            .iter()
            .filter_map(|n| self.env.get(n)?.fails.clone())
            .reduce(|h, f| call_fail_type(Some(&h), &f))
    }

    /// `n` is written to the local `root` (a join point's parameter, a `var` that an `if` or
    /// `match` result is assigned to, or a local bound to it), or to a field of `root` when
    /// `field`. The local carries `n`'s failure, now or once `n` carries one; a field stores it.
    pub(crate) fn failing_assign(&mut self, root: &Name, field: bool, n: &Name, at: Span) {
        if field {
            self.failing_escape(n, at, Some(How::Store));
            return;
        }
        self.fail_edges.push((n.clone(), root.clone()));
        if let Some(e) = self.env.get(n).and_then(|b| b.fails.clone()) {
            self.failing_gain(root, &e);
        }
    }

    /// `root` carries the failure `e` too: so do the locals written from it, and its escaping
    /// uses checked before now are E426.
    fn failing_gain(&mut self, root: &Name, e: &Type) {
        let Some(b) = self.env.get_mut(root) else {
            return;
        };
        let now = match &b.fails {
            Some(h) => call_fail_type(Some(h), e),
            None => e.clone(),
        };
        // Already carried: nothing new reaches the locals written from it.
        if b.fails.as_ref().map(type_text) == Some(type_text(&now)) {
            return;
        }
        b.fails = Some(now.clone());
        let (hit, rest) = std::mem::take(&mut self.pending_escapes)
            .into_iter()
            .partition(|(m, ..)| m == root);
        self.pending_escapes = rest;
        for (m, at, how) in hit {
            self.escaped(&m, at, how);
        }
        let to: Vec<Name> = self
            .fail_edges
            .iter()
            .filter(|(s, _)| s == root)
            .map(|(_, d)| d.clone())
            .collect();
        for d in to {
            self.failing_gain(&d, &now);
        }
    }

    /// A closure's body is checked in the scope of its own bindings: its waiting escapes and its
    /// writes end with it, so a parameter that shares a name with a later local of the function
    /// is not taken for it.
    pub(crate) fn failing_enter_body(&mut self) -> (Vec<Escape>, usize) {
        (
            std::mem::take(&mut self.pending_escapes),
            self.fail_edges.len(),
        )
    }

    pub(crate) fn failing_leave_body(&mut self, (pending, edges): (Vec<Escape>, usize)) {
        self.pending_escapes = pending;
        self.fail_edges.truncate(edges);
    }

    /// `n` is used at `at` as `how`, or yielded when `how` is `None`: E426 when it carries a
    /// failure outside its type and the use lets it leave the function. A join point's body is
    /// checked before the jumps that give its parameter a value, so a use of a local that does
    /// not carry one yet waits for [`Cx::failing_assign`].
    pub(crate) fn failing_escape(&mut self, n: &Name, at: Span, how: Option<How>) {
        // A value that hides a `@linear` one leaves the function at the same uses (R1531).
        if matches!(how, None | Some(How::Ret | How::Store)) {
            self.linear_escape(n, at);
        }
        if !matches!(how, None | Some(How::Ret | How::Store | How::Sink))
            || self.passing.contains(n)
        {
            return;
        }
        match self.env.get(n).map(|b| b.fails.is_some()) {
            Some(true) => self.escaped(n, at, how),
            Some(false) => self.pending_escapes.push((n.clone(), at, how)),
            None => {}
        }
    }

    fn escaped(&mut self, n: &Name, at: Span, how: Option<How>) {
        let Some(b) = self.env.get(n) else {
            return;
        };
        let Some(fail) = b.fails.clone() else {
            return;
        };
        if !self.reported.insert(format!("E426:{n}")) {
            return;
        }
        let why = match how {
            None => "E426.yielded",
            Some(How::Ret) => "E426.returned",
            Some(How::Store) => "E426.stored",
            _ => "E426.sink",
        };
        let made = b.span;
        let is = |p: &str| match &b.ty {
            Some(Type::Named(t)) => t.path.len() == 1 && t.path[0] == p,
            _ => false,
        };
        let (iter, opt) = (is("Iter"), is("Option"));
        // A local the elaborator named (`_t2`) has no name in the source.
        let what = match (iter, opt, n.starts_with('_')) {
            (true, _, true) => yan_diag::message("E426.this_iterator", &[]),
            (true, _, false) => yan_diag::message("E426.iterator_named", &[("n", n.as_str())]),
            (_, true, true) => yan_diag::message("E426.this_value", &[]),
            (_, true, false) => yan_diag::message("E426.value_named", &[("n", n.as_str())]),
            (_, _, true) => yan_diag::message("check.this_closure", &[]),
            _ => yan_diag::message("check.closure_named", &[("n", n.as_str())]),
        };
        let msg = yan_diag::message(
            "E426",
            &[
                ("what", &what),
                ("e", &type_text(&fail)),
                ("why", &yan_diag::message(why, &[])),
            ],
        );
        let help = yan_diag::message(
            if iter {
                "E426.help_iterator"
            } else {
                "E426.help_closure"
            },
            &[],
        );
        let d = error(self.file, self.src, &self.item, "E426", at, msg)
            .with_label(made, "made here")
            .with_note(help);
        self.diags.push(d);
    }
}
