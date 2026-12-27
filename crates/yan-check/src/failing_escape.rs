//! A failure carried outside the type (4.6, RFC 0166). A fail-transparent closure, an `Option`
//! carrying one and an iterator holding one fail with a fact this function keeps per local
//! (`Binding::fails`), not with their type, so a call of one is checked only here. Such a value
//! may not leave the function: returned, stored, passed to a `sink` parameter or yielded, it is
//! E426. A closure bound at a function type with `fail` records its failure and is not
//! transparent, so it may escape. A call's result and its `var` arguments that a parameter
//! passes the closure on to (R1435, `carried`) carry its failure too, and a parameter the
//! caller reads back lets out what it carries as a store does (RFC 0219).

use super::{Cx, How, error, views};
use yan_core::ast::{Name, Place, Rhs, Type};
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
            return transparent(ty, c, self.fail.as_ref());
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
        self.failing_write(root, false, n, at);
    }

    /// The value `rhs` makes, of type `ty` when known, is written to `root`, or to a field of it
    /// when `field`: it may be the closures the call it makes passes on to its result (R1435),
    /// when its type can hold one, or a part, which can hold a closure, of a value that carries
    /// a failure, so it carries their failures (RFC 0219 D1, R1550).
    pub(crate) fn failing_write_held(
        &mut self,
        root: &Name,
        field: bool,
        ty: Option<&Type>,
        rhs: &Rhs,
    ) {
        let part = match rhs {
            // The store back of a place lent to a call (`yan_core::lent`) is the whole variable.
            Rhs::Proj(p) if p.projs.is_empty() => vec![(p.root.clone(), p.root_span)],
            // A part read through a view is read from the places the view lends (#4369).
            Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p)
                if !p.projs.is_empty() && ty.is_some_and(|t| self.can_hold_closure(t)) =>
            {
                let lent = ty.is_some_and(|t| !views::holds_view(self.g, t));
                let roots = if lent {
                    self.read_through(&p.root)
                } else {
                    vec![p.root.clone()]
                };
                roots.into_iter().map(|n| (n, p.root_span)).collect()
            }
            _ => Vec::new(),
        };
        // A value of a type that cannot hold a closure carries none of its failure (R1550).
        let passed = match ty {
            Some(t) if !self.can_hold_closure(t) => Vec::new(),
            _ => self.passed_on(rhs),
        };
        for (n, at) in passed.into_iter().chain(part) {
            self.failing_write(root, field, &n, at);
        }
    }

    /// `rhs` is assigned at `at` to `place`, of type `ty` when known: the place carries the
    /// failure of a fail-transparent closure literal, of the locals the value is written from
    /// ([`yan_core::failing::sources`]: a copy, a move, an `Option` holding the closure, an
    /// iterator; R1339) and of those [`Cx::failing_write_held`] adds. A name is
    /// [`Cx::failing_assign`]'s. A field, or a parameter the caller reads back, stores it.
    pub(crate) fn failing_assign_rhs(
        &mut self,
        place: &Place,
        ty: Option<&Type>,
        rhs: &Rhs,
        at: Span,
    ) {
        let (root, field) = (&place.root, !place.projs.is_empty());
        let unknown = Type::Tuple(Vec::new());
        let ty_or = ty.unwrap_or(&unknown);
        match rhs {
            Rhs::Atom(_) => {}
            Rhs::Closure(c) => {
                if let Some(e) = transparent(ty_or, c, self.fail.as_ref()) {
                    if field || self.hands_back(root) {
                        self.failing_report(None, ty, e, at, at, Some(How::Store));
                    } else {
                        for r in self.writes_into(root) {
                            self.failing_gain(&r, &e);
                        }
                    }
                }
            }
            _ => {
                for n in Self::failing_sources(ty_or, rhs) {
                    self.failing_write(root, field, &n, at);
                }
            }
        }
        self.failing_write_held(root, field, ty, rhs);
    }

    /// A write into `root` writes a parameter its caller reads back after the call (R1528):
    /// `root` itself, or a place a unique view it is lends ([`Cx::writes_into`], RFC 0221 D2).
    fn hands_back(&self, root: &Name) -> bool {
        (self.writes_into(root).iter())
            .any(|r| self.env.get(r).is_some_and(|b| self.handed_back(b)))
    }

    /// `n`, or a value that may be its closure, is written to `root` (or a field of it when
    /// `field`): `root`, and each binding the write writes ([`Cx::writes_into`]), carries `n`'s
    /// failure from now on. A field stores it, and so does a parameter the caller reads back,
    /// which every exit hands back (RFC 0219 D2, R1528, RFC 0221 D2).
    pub(crate) fn failing_write(&mut self, root: &Name, field: bool, n: &Name, at: Span) {
        if field || self.hands_back(root) {
            self.failing_leaves(n, at, Some(How::Store));
            return;
        }
        for r in self.writes_into(root) {
            self.fail_edges.push((n.clone(), r.clone()));
            if let Some(e) = self.env.get(n).and_then(|b| b.fails.clone()) {
                self.failing_gain(&r, &e);
            }
        }
    }

    /// The unique view `root` lends new places at `at` ([`Cx::relend`]): the failure it carries
    /// reaches them, and is stored when one is a parameter the caller reads back (RFC 0221 D2).
    pub(crate) fn failing_relend(&mut self, root: &Name, at: Span) {
        let Some(e) = self.env.get(root).and_then(|b| b.fails.clone()) else {
            return;
        };
        if self.hands_back(root) {
            self.escaped(root, at, Some(How::Store));
            return;
        }
        for r in self.writes_into(root) {
            self.failing_gain(&r, &e);
        }
    }

    /// The view `root` lends `places` from now on ([`Cx::relend`]): each local read through it
    /// before, or through a view of it, carries their failures too, as it would had it been read
    /// after (#4369). A place it already lends is written through it, not read.
    pub(crate) fn failing_reread(&mut self, root: &Name, places: &[Name]) {
        let lent = self.writes_into(root);
        let mut readers: Vec<Name> = Vec::new();
        let (mut seen, mut work) = (vec![root.clone()], vec![root.clone()]);
        while let Some(v) = work.pop() {
            let to: Vec<Name> = (self.fail_edges.iter())
                .filter(|(s, d)| *s == v && !lent.contains(d))
                .map(|(_, d)| d.clone())
                .collect();
            for d in to {
                let view = (self.env.get(&d)).is_some_and(|b| self.is_view(&d, b.id));
                if !view {
                    if !readers.contains(&d) {
                        readers.push(d);
                    }
                } else if !seen.contains(&d) {
                    seen.push(d.clone());
                    work.push(d);
                }
            }
        }
        for q in places {
            for d in &readers {
                if !self.fail_edges.contains(&(q.clone(), d.clone())) {
                    self.fail_edges.push((q.clone(), d.clone()));
                }
                if let Some(e) = self.env.get(q).and_then(|b| b.fails.clone()) {
                    self.failing_gain(d, &e);
                }
            }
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
        self.failing_leaves(n, at, how);
    }

    /// [`Cx::failing_escape`] of the failure alone.
    fn failing_leaves(&mut self, n: &Name, at: Span, how: Option<How>) {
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
        let (made, ty) = (b.span, b.ty.clone());
        self.failing_report(Some(n), ty.as_ref(), fail, made, at, how);
    }

    /// E426 at `at` for the local `n` (`None`: a closure literal), of type `ty`, made at `made`,
    /// that carries `fail` outside its type and leaves the function as `how`.
    fn failing_report(
        &mut self,
        n: Option<&Name>,
        ty: Option<&Type>,
        fail: Type,
        made: Span,
        at: Span,
        how: Option<How>,
    ) {
        let why = match how {
            None => "E426.yielded",
            Some(How::Ret) => "E426.returned",
            Some(How::Store) => "E426.stored",
            _ => "E426.sink",
        };
        let is = |p: &str| match ty {
            Some(Type::Named(t)) => t.path.len() == 1 && t.path[0] == p,
            _ => false,
        };
        // A value that may hold a closure (RFC 0219 D1) is not one.
        let (iter, opt) = (
            is("Iter"),
            !is("Iter") && !matches!(ty, None | Some(Type::Fn(_))),
        );
        // A local the elaborator named (`_t2`) has no name in the source.
        let n = n.map(Name::as_str).filter(|n| !n.starts_with('_'));
        let what = match (iter, opt, n) {
            (true, _, None) => yan_diag::message("E426.this_iterator", &[]),
            (true, _, Some(n)) => yan_diag::message("E426.iterator_named", &[("n", n)]),
            (_, true, None) => yan_diag::message("E426.this_value", &[]),
            (_, true, Some(n)) => yan_diag::message("E426.value_named", &[("n", n)]),
            (_, _, None) => yan_diag::message("check.this_closure", &[]),
            (_, _, Some(n)) => yan_diag::message("check.closure_named", &[("n", n)]),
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
