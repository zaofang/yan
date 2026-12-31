//! What a value holds of the closures it may be (7.2, RFC 0215): the closure a literal makes, a
//! copy of a binding, a field or element written with one, and what a call passes on of the
//! closures it is given. A parameter whose type does not show what it holds passes its argument
//! on to the call's result and to each `var` argument that can hold it, decided at the caller
//! from the signature (R1435, `passing`), a std callee's from its declaration, so a std container
//! holds what is put into it and a read of one gives it back. The capabilities a closure captures
//! go with it: a value that may hold the closure, a closure that captures one included, escapes
//! with them, E306 at the capture as for the closure (R467, R1525), and is checked at a later
//! callee as the closure is, E301 (R1526). An `inout` or `MutView` parameter is handed back at every exit, so a
//! closure it holds escapes the call (R1433, R1528). A captured borrow travels as the closure's
//! origin in `loans`, so its E406 stays with the closure and its store through a parameter, or
//! the return of a closure that captures that closure, is E414 there. A `MutView` argument is
//! written as a `var` one is: the list under it holds what the call passes to it, and a write
//! through a unique view, by a callee or in place, writes the places the view lends (RFC 0221).
//! A view holds none of the closures of what it lends, so that it never makes them look like they
//! escape; a read through it, an element or field, an argument a call passes on or a capture,
//! reads the places it lends and takes what they hold, now and once it lends more (#4369). It has
//! their auto traits and the capabilities their closures capture (`Via::Lent`), as a reference
//! has its referent's, so a `par` branch that borrows it and a callee given it are checked as for
//! the places themselves (R1066, R1025, #4376).
//! A part of such a value, read by a projection or bound by a pattern, holds what the whole holds
//! only when its type can hold a closure (R1550, RFC 0225), and a tuple or record holds what its
//! parts hold (R1462). The captures that keep a closure from an auto trait go with it too: a value
//! that may hold it is checked as the closure is, at a `par` argument, a send and a `par` branch
//! (6.4, R436, R1292; `closure_auto`).
//!
//! What a binding holds can grow after a value was written from it: a join point's body is
//! checked before the jumps that give its parameters their values, and a loop jumps back to a
//! join point from its own body (R764). So each write keeps an edge from the bindings it takes
//! from to the one written, and what a source gains later its targets gain too, as a failure
//! does (`fail_edges`); a call checked before such a gain is checked again for the capabilities
//! gained (E301, R1526). A binding's holdings stay the one record of what it holds.

use std::borrow::Cow;
use std::collections::HashMap;

use super::passing::{self, Sig};
use super::{Binding, Cx, Globals, Kind, inst, loans, markers, pat_names, views};
use yan_core::ast::{
    Arg, Atom, Call, CapSet, Closure, Conv, Ctor, FnDef, FnType, Name, Named, Param, Pat, Place,
    Rhs, Type,
};
use yan_diag::Span;

/// What a value holds of the closures it may be: the captures that make it non-escaping, and
/// the capabilities it captures; and the bindings it takes them from, whose later gains it
/// gains too.
#[derive(Clone, Default)]
pub(super) struct Held {
    pub(super) bad: Vec<(&'static str, Span)>,
    pub(super) caps: Vec<(Name, Type)>,
    /// The captures that keep the closures it may be from an auto trait, through inner closures
    /// too: a closure has the auto traits of what it captures (6.4, R1041).
    pub(super) auto: Vec<(Auto, Name)>,
    pub(super) from: Vec<(Name, Via)>,
}

impl Held {
    fn is_empty(&self) -> bool {
        self.bad.is_empty() && self.caps.is_empty() && self.auto.is_empty()
    }
}

/// An auto trait a closure lacks by one of its captures (6.4), or what it may do when called.
#[derive(Clone, PartialEq)]
pub(crate) enum Auto {
    Send,
    Sync,
    Freeze,
    /// It holds a value of a type that names a type parameter, of the text given: the calls that
    /// instantiate it say which auto traits it lacks (`inst`, #4801).
    Open,
    /// It may change something outside itself when called (8.4, `changes`), by the capture or the
    /// operation named.
    Effect,
    /// The same, by the shared value named, which it captures or is given.
    Shared,
    /// The same, as far as its caller can see: the function named made it.
    Made,
    /// It may be a `dyn` value, or hold a value of a type parameter, whose impls say what it does.
    Boxed(std::rc::Rc<super::changes::Boxed>),
    /// It may be what the parameter of this index of the function holds, which its callers know.
    Given(u16),
}

/// What of a source's holdings a value written from it takes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Via {
    /// A copy, a move or a part of it: all of it.
    Whole,
    /// A value that holds the closures it may be without being it: a call's result or `var`
    /// argument it passes on to (R1435), or a closure that captures it, which lets them out
    /// when it escapes (7.2). Their captured capabilities, E306 at the capture included
    /// (R467, R1525), and not their borrows, which `loans` follows as sources (E414, R1525).
    Inner,
    /// A tuple or record built from it (R1462): the capabilities its closures capture. A
    /// capture that keeps them from escaping is reported at the part, which the build stores.
    Part,
    /// A view that lends it: the auto traits its closures lack and the capabilities they
    /// capture, which a branch that borrows the view or a callee given it reaches, and none of
    /// the captures that keep them from escaping, since the view does not hold them (#4376).
    Lent,
}

impl Via {
    /// What a value written from a source that holds `h` takes of it; every way takes the
    /// auto traits its closures lack, since it may be them (R1292).
    fn take(self, h: &Held) -> Held {
        let bad = match self {
            Via::Whole => h.bad.clone(),
            Via::Inner => (h.bad.iter())
                .filter(|(c, _)| *c == "E306")
                .copied()
                .collect(),
            Via::Part | Via::Lent => Vec::new(),
        };
        Held {
            bad,
            caps: h.caps.clone(),
            auto: h.auto.clone(),
            from: Vec::new(),
        }
    }
}

/// A write from the binding `from` into the binding `to` (name and id): what `from` gains
/// later, `to` gains too, as `via` takes it.
pub(super) struct HoldEdge {
    from: yan_flow::Binding,
    to: (Name, yan_flow::Binding),
    via: Via,
}

/// A call checked against a binding's captured capabilities (E301, R1025, R1526): the binding,
/// the capability types the callee declares, the argument's place and the callee's path, or a
/// binding or parameter at a function type with `uses none`, which declares none (RFC 0229 D2),
/// with what it names. A capability the binding gains later is checked against it then.
pub(super) struct CapCheck {
    arg: yan_flow::Binding,
    declared: Vec<Type>,
    at: Span,
    path: String,
    uses_none: bool,
}

/// Whether `t` is a function type with `uses none`, which forbids every capability (7.2).
fn says_uses_none(t: &Type) -> bool {
    matches!(t, Type::Fn(f) if f.uses == Some(CapSet::None))
}

/// The call a right-hand side makes, whose result is the value bound (or its `Result`).
fn call_of(rhs: &Rhs) -> Option<&Call> {
    match rhs {
        Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => Some(c),
        _ => None,
    }
}

/// The binding an argument names, whole or through a field or element it writes.
fn arg_name(a: &Arg) -> Option<&Name> {
    match a {
        Arg::Value(_, Atom::Name(n, _), _) => Some(n),
        Arg::Place(p, _) => Some(&p.root),
        _ => None,
    }
}

/// What a callee writes through a parameter of type `t`: the list under a `MutView`, else the
/// value whole (R1433, RFC 0221 D1).
fn under_view<'t>(g: &Globals<'_>, t: &'t Type) -> Cow<'t, Type> {
    match t {
        Type::Named(n) if g.ctors.is_mut_view(t) => Cow::Owned(Type::Named(Named {
            path: vec!["List".to_owned()],
            args: n.args.clone(),
        })),
        _ => Cow::Borrowed(t),
    }
}

fn arg_span(a: &Arg) -> Span {
    match a {
        Arg::Value(_, Atom::Name(_, sp), _) => *sp,
        Arg::Value(_, _, sp) | Arg::Place(_, sp) | Arg::Cap(_, sp) => *sp,
    }
}

impl Cx<'_, '_> {
    /// Whether a value of type `t` can hold a closure in this body ([`views::holds_closure`]):
    /// one whose type cannot holds none of a closure's captures or its failure (R1536, R1550).
    pub(super) fn can_hold_closure(&self, t: &Type) -> bool {
        let tparams = inst::tparams(self.def, self.outer).map(|q| q.name.clone());
        views::holds_closure(self.g, t, &tparams.collect())
    }

    /// What the value `rhs` makes, bound or written at type `ty` when known, holds of the
    /// closures it may be: a closure literal's own captures; a copy's, a part's of the value it
    /// is read from (as a part has the whole's origin, 4.5); and what a call passes on to its
    /// result (R1525, R1526). A value whose type cannot hold a closure holds none, whatever the
    /// value it is a part of holds (R1550). `at` is the place of `rhs`, where a closure literal
    /// captures its markers, `nondet` and `shield` (7.2).
    pub(super) fn holds(&self, rhs: &Rhs, ty: Option<&Type>, at: Span) -> Held {
        if ty.is_some_and(|t| !self.can_hold_closure(t)) {
            return Held::default();
        }
        let name = match rhs {
            Rhs::Closure(c) => return self.closure_holds(c, at),
            Rhs::Atom(Atom::Name(n, _)) => n,
            Rhs::Copy(p) | Rhs::Move(p) | Rhs::Proj(p) => {
                let mut held = Held::default();
                for m in self.read_roots(p, ty) {
                    Self::join(&mut held, self.taken(&m, Via::Whole));
                }
                return held;
            }
            Rhs::Ctor(c) => return self.parts_hold(c),
            Rhs::Dyn { place, .. } => {
                let auto = self.boxed(place, ty);
                return Held {
                    auto,
                    ..Held::default()
                };
            }
            _ => {
                let mut held = self.rhs_holds(rhs);
                if let Some(c) = call_of(rhs) {
                    extend(&mut held.auto, self.made_elsewhere(c, ty));
                }
                return held;
            }
        };
        self.taken(name, Via::Whole)
    }

    /// The bindings a read through the binding `n` reads: `n`, and the places it lends when it is
    /// a view, through views of views ([`Cx::lent_by`]). A view holds none of their closures
    /// itself (R1551), so a value read through it takes what they hold (#4369).
    pub(super) fn read_through(&self, n: &Name) -> Vec<Name> {
        self.writes_into(n)
    }

    /// The bindings the value read from the place `p`, of type `ty` when known, is read from: its
    /// root, and the places the root lends for an element or field of a view ([`Cx::read_through`]).
    /// A copy of a view whole, or a part that is itself a view, lends them instead (`lent_by`).
    fn read_roots(&self, p: &Place, ty: Option<&Type>) -> Vec<Name> {
        let whole = p.projs.is_empty() || ty.is_some_and(|t| views::holds_view(self.g, t));
        if whole {
            return vec![p.root.clone()];
        }
        self.read_through(&p.root)
    }

    /// What a tuple or record holds: what its parts hold, as it has their origins (R1462).
    fn parts_hold(&self, c: &Ctor) -> Held {
        let parts: Vec<&Atom> = match c {
            Ctor::Tuple(xs) => xs.iter().collect(),
            Ctor::Named { fields, .. } => fields.iter().map(|(_, a)| a).collect(),
        };
        let mut held = Held::default();
        for a in parts {
            if let Atom::Name(n, _) = a {
                Self::join(&mut held, self.taken(n, Via::Part));
            }
        }
        held
    }

    /// What a value written from the binding `n` takes of it, as `via` says, with `n` as its
    /// source.
    fn taken(&self, n: &Name, via: Via) -> Held {
        let Some(b) = self.env.get(n) else {
            return Held::default();
        };
        let mut held = via.take(&Self::held_by(b));
        held.from.push((n.clone(), via));
        held
    }

    /// What the binding `b` holds, without its sources.
    fn held_by(b: &Binding) -> Held {
        Held {
            bad: b.bad_captures.clone(),
            caps: b.cap_captures.clone(),
            auto: b.auto_captures.clone(),
            from: Vec::new(),
        }
    }

    /// Add what `x` holds to `held`.
    fn join(held: &mut Held, x: Held) {
        extend(&mut held.bad, x.bad);
        extend(&mut held.caps, x.caps);
        extend(&mut held.auto, x.auto);
        extend(&mut held.from, x.from);
    }

    /// The binders of the pattern `p`, matched against a value of type `ty` when known that
    /// holds `whole` and is written from the locals `from` (a `let` or a `match` arm), are
    /// parts of it: each holds `whole` too, and carries the failures of `from` (R1536), unless
    /// its type cannot hold a closure (R1550).
    pub(super) fn pattern_holds(
        &mut self,
        p: &Pat,
        ty: Option<&Type>,
        whole: &Held,
        from: &[(Name, Span)],
    ) {
        if whole.is_empty() && whole.from.is_empty() && from.is_empty() {
            return;
        }
        let mut typed = HashMap::new();
        self.field_binders(p, ty, &mut typed);
        let mut names = Vec::new();
        pat_names(p, &mut names, self.g.ctors.variants());
        for n in names {
            if typed.get(&n).is_some_and(|t| !self.can_hold_closure(t)) {
                continue;
            }
            self.gain(&n, whole.clone());
            for (m, at) in from {
                self.failing_write(&n, false, m, *at);
            }
        }
    }

    /// The locals a value `rhs` makes is written from, as a pattern's binders read them
    /// ([`Cx::pattern_holds`]): the one it is copied, moved or read from, or those the call it
    /// makes passes on to its result (R1435).
    pub(super) fn written_from(&self, rhs: &Rhs) -> Vec<(Name, Span)> {
        match rhs {
            Rhs::Atom(Atom::Name(n, sp)) => vec![(n.clone(), *sp)],
            Rhs::Copy(p) | Rhs::Move(p) | Rhs::Proj(p) => (self.read_roots(p, None).into_iter())
                .map(|n| (n, p.root_span))
                .collect(),
            _ => self.passed_on(rhs),
        }
    }

    /// The captures that keep the closure `c` from escaping: a capability (E306, R467), an
    /// `inout` capture or one whose type holds a borrow (E406).
    fn bad_captures(&self, c: &Closure) -> Vec<(&'static str, Span)> {
        (c.captures.iter())
            .filter_map(|(cv, n, sp)| {
                let b = self.env.get(n);
                if b.is_some_and(|b| b.kind == Kind::Cap) {
                    return Some(("E306", *sp));
                }
                let borrows = (b.and_then(|b| b.ty.as_ref()))
                    .is_some_and(|t| views::holds_ref(&self.g.ctors, t));
                (*cv == Conv::Inout || borrows).then_some(("E406", *sp))
            })
            .collect()
    }

    /// What the closure `c`, made at `at`, holds: the captures that keep it from escaping, and
    /// the capabilities it captures, by name or by passing one of the enclosing scope to a call
    /// in its body, and its markers, `nondet` and `shield` (R1025), directly or through a value it captures that
    /// may hold a closure: a capability that closure captures escapes with
    /// `c`, E306 at that capture (7.2, R467, R1525); and the captures that keep it from an auto
    /// trait, by its type or by reference, through a closure it captures too, a capability its
    /// body passes on held like a capture (6.4, RFC 0135 D4).
    fn closure_holds(&self, c: &Closure, at: Span) -> Held {
        let mut held = Held {
            bad: self.bad_captures(c),
            ..Held::default()
        };
        for (conv, n, _) in &c.captures {
            match self.env.get(n) {
                Some(b) if b.kind == Kind::Cap => {
                    extend(&mut held.caps, b.ty.clone().map(|t| (n.clone(), t)));
                }
                // A closure that captures a view may read through it (#4369).
                Some(_) => {
                    for m in self.read_through(n) {
                        Self::join(&mut held, self.taken(&m, Via::Inner));
                    }
                }
                None => {}
            }
            extend(&mut held.auto, self.capture_auto(*conv, n));
        }
        for (n, _) in self.body_caps(c) {
            extend(&mut held.auto, self.own_auto(&n));
        }
        // A capability of the enclosing scope its body passes to a call is captured as one it
        // names is (7.2, 4.6): E306 at the first pass, and checked at a callee (R1025).
        for (n, ty, at) in self.body_cap_uses(c) {
            let named = c.captures.iter().any(|(_, m, _)| *m == n);
            if named || self.env.get(&n).is_none_or(|b| b.kind != Kind::Cap) {
                continue;
            }
            extend(&mut held.bad, [("E306", at)]);
            extend(&mut held.caps, [(n, Type::Named(ty))]);
        }
        // A body that runs an operation that depends on other tasks (6.5) captures the
        // enclosing scope's `nondet` the same way (7.2), and one that opens a `shield` block its
        // `shield` (9.4): E306 at the closure, unless a call in its body passes it on, which is
        // reported there.
        for (n, ty) in markers(c) {
            let passed = held.caps.iter().any(|(m, _)| *m == n);
            if !passed && self.env.get(&n).is_some_and(|b| b.kind == Kind::Cap) {
                extend(&mut held.bad, [("E306", at)]);
            }
            extend(&mut held.caps, [(n, ty)]);
        }
        extend(&mut held.auto, self.closure_effects(c, &held.caps));
        held
    }

    /// The binding is a parameter its caller reads back after the call: an `inout` one, or a
    /// `MutView` one, which writes the caller's elements. Every exit hands it back, so what it
    /// holds escapes the call as a returned value does (R1433, R1528).
    pub(super) fn handed_back(&self, b: &Binding) -> bool {
        let (true, Kind::Param(conv)) = (b.param, b.kind) else {
            return false;
        };
        let unique = (b.ty.as_ref()).is_some_and(|t| views::holds_mut_view(self.g, t));
        loans::writes_back(Some(conv), unique)
    }

    /// The places a view bound at `ty` to `rhs` lends: those the call that makes it lends it from
    /// (`views::lent_positions`, the borrow sources `loans` follows), the binding it is copied or
    /// read from, or the parts a tuple or record is built from, as a value has its parts' origins
    /// (R1462). A read through it reads them (#4369), and a write through a unique view writes
    /// them (RFC 0221 D1). Empty for a type that holds no view.
    pub(super) fn lent_by(&self, ty: &Type, rhs: &Rhs) -> Vec<Name> {
        if !views::holds_view(self.g, ty) {
            return Vec::new();
        }
        let parts = match rhs {
            Rhs::Ctor(Ctor::Tuple(xs)) => xs.iter().collect(),
            Rhs::Ctor(Ctor::Named { fields, .. }) => fields.iter().map(|(_, a)| a).collect(),
            _ => Vec::new(),
        };
        if !parts.is_empty() {
            return (parts.into_iter())
                .filter_map(|a| match a {
                    Atom::Name(n, _) => Some(n.clone()),
                    Atom::Lit(..) => None,
                })
                .collect();
        }
        let name = match rhs {
            Rhs::Atom(Atom::Name(n, _)) => n,
            Rhs::Copy(p) | Rhs::Move(p) | Rhs::Proj(p) => &p.root,
            _ => {
                let Some(c) = call_of(rhs) else {
                    return Vec::new();
                };
                let at = views::lent_positions(self.g, c, |x| self.env.contains_key(x));
                return (at.unwrap_or_default().into_iter())
                    .filter_map(|k| arg_name(c.args.get(k)?).cloned())
                    .collect();
            }
        };
        vec![name.clone()]
    }

    /// The view `n` lends `places`: it has the auto traits their closures lack and the
    /// capabilities they capture, now and once they gain more (`Via::Lent`), when its type can
    /// hold a closure (R1550), as a reference has its referent's auto traits and capture set
    /// (#4376).
    pub(super) fn lend_held(&mut self, n: &Name, places: &[Name]) {
        let can =
            (self.env.get(n).and_then(|b| b.ty.as_ref())).is_some_and(|t| self.can_hold_closure(t));
        if !can {
            return;
        }
        for p in places {
            let held = self.taken(p, Via::Lent);
            self.gain(n, held);
        }
    }

    /// The unique view `root` is written whole at `at` from `rhs` (an assignment, or a jump to a
    /// join point whose parameter it is): it lends what that value lends too, and keeps the
    /// places it lent before. A join point's body is checked before its jumps, so what was
    /// written through `root` already reaches the places it now lends (RFC 0221).
    pub(super) fn relend(&mut self, root: &Name, rhs: &Rhs, at: Span) {
        let Some(ty) = self.env.get(root).and_then(|b| b.ty.clone()) else {
            return;
        };
        let lends = self.lent_by(&ty, rhs);
        let Some(b) = self.env.get_mut(root) else {
            return;
        };
        let new: Vec<Name> = (lends.iter())
            .filter(|n| !b.lends.contains(n))
            .cloned()
            .collect();
        if new.is_empty() {
            return;
        }
        extend(&mut b.lends, lends);
        self.lend_held(root, &new);
        // What `root` gains later, the places it now lends gain too.
        let held = self.taken(root, Via::Whole);
        self.hold(root, held);
        self.failing_relend(root, at);
        // What was read through it before, it read from them too (#4369).
        let places: Vec<Name> = new.iter().flat_map(|n| self.read_through(n)).collect();
        self.reread(root, &places);
        self.failing_reread(root, &places);
    }

    /// The view `root` lends `places` from now on: each value read through it before, or through
    /// a view of it, reads them too, as a join point's body, or a loop's, is checked before the
    /// write that gives its view more to lend (R764, #4369). A place it already lends is written
    /// through it, not read.
    fn reread(&mut self, root: &Name, places: &[Name]) {
        let Some(rid) = self.env.get(root).map(|b| b.id) else {
            return;
        };
        let lent: Vec<yan_flow::Binding> = (self.writes_into(root).iter())
            .filter_map(|n| self.env.get(n).map(|b| b.id))
            .collect();
        let mut readers: Vec<((Name, yan_flow::Binding), Via)> = Vec::new();
        let (mut seen, mut work) = (vec![rid], vec![rid]);
        while let Some(v) = work.pop() {
            for e in self.hold_edges.iter().filter(|e| e.from == v) {
                if lent.contains(&e.to.1) {
                    continue;
                }
                if self.is_view(&e.to.0, e.to.1) {
                    if !seen.contains(&e.to.1) {
                        seen.push(e.to.1);
                        work.push(e.to.1);
                    }
                    continue;
                }
                extend(&mut readers, [(e.to.clone(), e.via)]);
            }
        }
        for q in places {
            let Some((qid, held)) = self.env.get(q).map(|b| (b.id, Self::held_by(b))) else {
                continue;
            };
            for ((n, id), via) in &readers {
                let known = (self.hold_edges.iter())
                    .any(|e| e.from == qid && e.to.1 == *id && e.via == *via);
                if !known && qid != *id {
                    self.hold_edges.push(HoldEdge {
                        from: qid,
                        to: (n.clone(), *id),
                        via: *via,
                    });
                }
                self.spread(n.clone(), *id, via.take(&held));
            }
        }
    }

    /// Whether the binding `n` with id `id`, in scope or not, is bound at a type that holds a
    /// view, which lends what it is read from rather than holding it ([`Cx::lent_by`]).
    pub(super) fn is_view(&self, n: &Name, id: yan_flow::Binding) -> bool {
        let in_env = self.env.get(n).filter(|b| b.id == id);
        let retired = (self.retired.iter()).find(|(m, b, _)| m == n && b.id == id);
        let stashed = (self.jp_stash.iter()).find(|(m, b, _)| m == n && b.id == id);
        let b = in_env
            .or(retired.map(|(_, b, _)| b))
            .or(stashed.map(|(_, b, _)| b));
        (b.and_then(|b| b.ty.as_ref())).is_some_and(|t| views::holds_view(self.g, t))
    }

    /// The bindings a write into `root` writes: `root`, and the places a unique view it is
    /// lends, through views of views (RFC 0221 D1).
    pub(super) fn writes_into(&self, root: &Name) -> Vec<Name> {
        let mut out = vec![root.clone()];
        let mut k = 0;
        while let Some(n) = out.get(k).cloned() {
            k += 1;
            if let Some(b) = self.env.get(&n) {
                extend(&mut out, b.lends.iter().cloned());
            }
        }
        out
    }

    /// A write into `root` stores a value that holds `held`: `root` holds it from now on, and so
    /// does each binding the write writes ([`Cx::writes_into`]).
    pub(super) fn hold(&mut self, root: &Name, held: Held) {
        for r in self.writes_into(root) {
            self.gain(&r, held.clone());
        }
    }

    /// The binding `n` in scope is written a value that holds `held`: it holds that from now on,
    /// and what the sources of `held` gain later it gains too. What it gains, the bindings
    /// written from it gain, and a call checked against it is checked for the capabilities it
    /// gains (E301).
    pub(super) fn gain(&mut self, n: &Name, held: Held) {
        let Some(id) = self.env.get(n).map(|b| b.id) else {
            return;
        };
        for (m, via) in &held.from {
            let Some(from) = self.env.get(m).map(|b| b.id) else {
                continue;
            };
            let known =
                (self.hold_edges.iter()).any(|e| e.from == from && e.to.1 == id && e.via == *via);
            if from != id && !known {
                self.hold_edges.push(HoldEdge {
                    from,
                    to: (n.clone(), id),
                    via: *via,
                });
            }
        }
        self.spread(n.clone(), id, held);
    }

    /// The binding `n` with id `id` gains `held`, and so do the bindings written from it, as
    /// their edges take it; a call checked against one is checked for what it gains.
    fn spread(&mut self, n: Name, id: yan_flow::Binding, held: Held) {
        let mut work = vec![(n, id, held)];
        while let Some((n, id, held)) = work.pop() {
            let new = self.add_held(&n, id, &held);
            if new.is_empty() {
                continue;
            }
            self.recheck_caps(id, &new.caps);
            self.recheck_auto(id, &new.auto);
            for e in self.hold_edges.iter().filter(|e| e.from == id) {
                work.push((e.to.0.clone(), e.to.1, e.via.take(&new)));
            }
        }
    }

    /// Add what `held` holds to every record of the binding `n` with id `id`: in scope, hidden
    /// after its join point's body, held for a `par`'s exports or out of scope. Returns what
    /// was new.
    fn add_held(&mut self, n: &Name, id: yan_flow::Binding, held: &Held) -> Held {
        let Held {
            bad, caps, auto, ..
        } = held;
        let mut new = Held::default();
        let is = |b: &Binding| b.id == id;
        let in_env = self.env.get_mut(n).filter(|b| is(b)).into_iter();
        let retired = (self.retired.iter_mut()).filter(|(m, b, _)| m == n && is(b));
        let stashed = (self.jp_stash.iter_mut()).filter(|(m, b, _)| m == n && is(b));
        let records = in_env
            .chain(retired.map(|(_, b, _)| b))
            .chain(stashed.map(|(_, b, _)| b));
        for b in records {
            let fresh = bad.iter().filter(|x| !b.bad_captures.contains(x));
            extend(&mut new.bad, fresh.copied());
            let fresh = caps.iter().filter(|x| !b.cap_captures.contains(x));
            extend(&mut new.caps, fresh.cloned());
            let fresh = auto.iter().filter(|x| !b.auto_captures.contains(x));
            extend(&mut new.auto, fresh.cloned());
            extend(&mut b.bad_captures, bad.iter().copied());
            extend(&mut b.cap_captures, caps.iter().cloned());
            extend(&mut b.auto_captures, auto.iter().cloned());
        }
        new
    }

    /// A closure's body is checked in the scope of its own bindings: its writes end with it.
    pub(super) fn held_enter_body(&self) -> (usize, usize, usize) {
        (
            self.hold_edges.len(),
            self.cap_checks.len(),
            self.auto_checks.len(),
        )
    }

    pub(super) fn held_leave_body(&mut self, (edges, checks, autos): (usize, usize, usize)) {
        self.hold_edges.truncate(edges);
        self.cap_checks.truncate(checks);
        self.auto_checks.truncate(autos);
    }

    /// E301: a closure argument that captures a capability the callee does not declare. The
    /// callee is checked per closure it is given (4.6), so a `uses none` function cannot run
    /// the effects of its argument (R1025); a value that may hold the closure is checked as it
    /// is, now and for what it gains later (R1526). A std callee is monomorphized per closure,
    /// and so is its capability set (4.6): its instance declares what the closure captures,
    /// whether the module carries its body (`std.list.map`) or it is an intrinsic, which no
    /// signature here checks. An argument at a parameter of a function type with `uses none`
    /// may hold none, whatever the callee declares (RFC 0229 D2).
    pub(super) fn closure_caps(&mut self, c: &Call, path: &str, f: &FnDef) {
        if path.starts_with("std.") {
            return;
        }
        let declared: Vec<Type> = (f.params.iter())
            .filter_map(|p| match p {
                Param::Cap { ty, .. } => Some(Type::Named(ty.clone())),
                Param::Value { .. } => None,
            })
            .collect();
        let aligned = c.args.len() == f.params.len();
        let none = |k: usize| match f.params.get(k).filter(|_| aligned) {
            Some(Param::Value { name, ty, .. }) if says_uses_none(ty) => {
                Some(format!("parameter `{name}` of `{path}`"))
            }
            _ => None,
        };
        self.arg_caps(c, path, &declared, none);
    }

    /// E301 at a call of the function value `name` of type `ft`: a closure argument, or a value
    /// that may hold one, captures a capability the type does not name in `uses`, as at a
    /// declared callee (R1025, R1526), since a call of the value passes only those from the
    /// caller's scope (R1555); one at a parameter of the type that says `uses none` may capture
    /// none (RFC 0229 D2). The type of a capability the type names is that of the binding the
    /// call passes, which the call checks is in scope (`Cx::cap_in_scope`).
    pub(super) fn value_closure_caps(&mut self, c: &Call, name: &Name, ft: &FnType) {
        let declared: Vec<Type> = (super::body_caps::called(ft).iter())
            .filter_map(|n| self.env.get(n).filter(|b| b.kind == Kind::Cap))
            .filter_map(|b| b.ty.clone())
            .collect();
        let aligned = c.args.len() == ft.params.len();
        let none = |k: usize| match ft.params.get(k).filter(|_| aligned) {
            Some((_, ty)) if says_uses_none(ty) => Some(format!("parameter {} of `{name}`", k + 1)),
            _ => None,
        };
        self.arg_caps(c, name, &declared, none);
    }

    /// The call checks of `c`'s arguments that name a binding (`CapCheck`): against `declared`,
    /// or against nothing where `none` names the argument's parameter as one of a function type
    /// with `uses none`.
    fn arg_caps(
        &mut self,
        c: &Call,
        path: &str,
        declared: &[Type],
        none: impl Fn(usize) -> Option<String>,
    ) {
        for (k, a) in c.args.iter().enumerate() {
            let Arg::Value(_, Atom::Name(n, sp), _) = a else {
                continue;
            };
            let Some(b) = self.env.get(n) else {
                continue;
            };
            let (arg, caps) = (b.id, b.cap_captures.clone());
            let none = none(k);
            self.cap_checks.push(CapCheck {
                arg,
                declared: if none.is_some() {
                    Vec::new()
                } else {
                    declared.to_vec()
                },
                at: *sp,
                uses_none: none.is_some(),
                path: none.unwrap_or_else(|| path.to_owned()),
            });
            self.undeclared_caps(self.cap_checks.len() - 1, &caps);
        }
    }

    /// E301 for each capability the binding `n`, bound at type `ty`, holds or gains later, when
    /// `ty` is a function type with `uses none`, which forbids every capability (7.2, RFC 0229
    /// D2): a closure bound there may capture none, as one given to a callee may capture only
    /// what the callee declares (R1025, R1526).
    pub(super) fn bound_uses_none(&mut self, n: &Name, ty: &Type, at: Span) {
        if !says_uses_none(ty) {
            return;
        }
        let Some(b) = self.env.get(n) else {
            return;
        };
        let (arg, caps) = (b.id, b.cap_captures.clone());
        self.cap_checks.push(CapCheck {
            arg,
            declared: Vec::new(),
            at,
            path: format!("`{n}`"),
            uses_none: true,
        });
        self.undeclared_caps(self.cap_checks.len() - 1, &caps);
    }

    /// The binding `id` gained the capabilities `caps`: each call checked against it before now
    /// is checked for them (R1526).
    fn recheck_caps(&mut self, id: yan_flow::Binding, caps: &[(Name, Type)]) {
        for k in 0..self.cap_checks.len() {
            if self.cap_checks[k].arg == id {
                self.undeclared_caps(k, caps);
            }
        }
    }

    /// E301 at the place of the call check `k` for each of `caps` its callee does not declare.
    fn undeclared_caps(&mut self, k: usize, caps: &[(Name, Type)]) {
        for (cap, ty) in caps {
            let check = &self.cap_checks[k];
            if check.declared.contains(ty) {
                continue;
            }
            let (at, path) = (check.at, check.path.clone());
            let key = if check.uses_none {
                "E301.closure_captures_uses_none"
            } else {
                "E301.closure_captures_capability"
            };
            let msg = yan_diag::message(key, &[("cap", &cap.to_string()), ("path", &path)]);
            self.err("E301", at, msg);
        }
    }

    /// The bindings the arguments of `c`, a call of `sig`, name at parameters that pass into a
    /// value of type `to` (`skip` excepted), each with its argument's place (R1435).
    /// A view argument passes on what is read through it ([`Cx::read_through`]), unless `to` is
    /// itself a view, which lends it (#4369).
    fn passed_args(
        &self,
        c: &Call,
        sig: &Sig<'_>,
        to: &Type,
        skip: Option<usize>,
    ) -> Vec<(Name, Span)> {
        let lends = views::holds_view(self.g, to);
        let mut out = Vec::new();
        for k in sig.passing(self.g, to) {
            let Some(a) = c.args.get(k).filter(|_| Some(k) != skip) else {
                continue;
            };
            let Some(n) = arg_name(a) else {
                continue;
            };
            let names = if lends {
                vec![n.clone()]
            } else {
                self.read_through(n)
            };
            extend(&mut out, names.into_iter().map(|n| (n, arg_span(a))));
        }
        out
    }

    /// What the arguments of `c`, a call of `sig`, at parameters that pass into a value of type
    /// `to` hold (`skip` excepted): the captured capabilities of their closures (R1525, R1526).
    fn passed(&self, c: &Call, sig: &Sig<'_>, to: &Type, skip: Option<usize>) -> Held {
        let mut held = Held::default();
        for (n, _) in self.passed_args(c, sig, to, skip) {
            Self::join(&mut held, self.taken(&n, Via::Inner));
        }
        held
    }

    /// The call `rhs` makes, with its callee's signature and result (`passing::callee`).
    fn passing_call<'r>(&self, rhs: &'r Rhs) -> Option<(&'r Call, Sig<'_>)> {
        let c = call_of(rhs)?;
        Some((c, passing::callee(self.g, c)?))
    }

    /// What the value `rhs` makes may hold of the closures the call it makes is given (R1525,
    /// R1526).
    /// A `become` call takes its arguments `sink` (E420), where a closure escapes already.
    pub(super) fn rhs_holds(&self, rhs: &Rhs) -> Held {
        match self.passing_call(rhs) {
            Some((c, sig)) => match &sig.ret {
                Some(ret) => self.passed(c, &sig, ret, None),
                None => Held::default(),
            },
            None => Held::default(),
        }
    }

    /// The bindings whose closures the value `rhs` makes may be, as the call it makes passes
    /// them on to its result (R1435), each with its argument's place: the value carries their
    /// failures outside its type (RFC 0219 D1).
    pub(super) fn passed_on(&self, rhs: &Rhs) -> Vec<(Name, Span)> {
        match self.passing_call(rhs) {
            Some((c, sig)) => match &sig.ret {
                Some(ret) => self.passed_args(c, &sig, ret, None),
                None => Vec::new(),
            },
            None => Vec::new(),
        }
    }

    /// Each `var` argument of `c`, and the list under each `MutView` one, holds after the call
    /// what the other arguments its parameter can reach hold (R1525, R1526), and carries their
    /// failures (RFC 0219 D1, RFC 0221), when its type can hold a closure (R1550).
    pub(super) fn pass_to_var_args(&mut self, c: &Call) {
        let Some(sig) = passing::callee(self.g, c) else {
            return;
        };
        for (k, (a, p)) in c.args.iter().zip(&sig.params).enumerate() {
            let Some((conv, ty)) = p else {
                continue;
            };
            // The parameters whose writes the caller sees (R1433).
            let unique = views::holds_mut_view(self.g, ty);
            let Some(root) = arg_name(a).filter(|_| loans::writes_back(Some(*conv), unique)) else {
                continue;
            };
            // A value whose type cannot hold a closure holds none of what is written into it
            // (R1550).
            let root_ty = self.env.get(root).and_then(|b| b.ty.as_ref());
            if root_ty.is_some_and(|t| !self.can_hold_closure(&under_view(self.g, t))) {
                continue;
            }
            let to = under_view(self.g, ty);
            let held = self.passed(c, &sig, &to, Some(k));
            self.hold(root, held);
            let field = matches!(a, Arg::Place(..));
            for (n, at) in self.passed_args(c, &sig, &to, Some(k)) {
                self.failing_write(root, field, &n, at);
            }
        }
    }
}

/// Add what `xs` has that `to` lacks, once: one closure reaches a value by many paths.
pub(super) fn extend<T: PartialEq>(to: &mut Vec<T>, xs: impl IntoIterator<Item = T>) {
    for x in xs {
        if !to.contains(&x) {
            to.push(x);
        }
    }
}
