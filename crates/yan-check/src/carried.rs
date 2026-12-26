//! What a value holds of the closures it may be (7.2, RFC 0215): the closure a literal makes, a
//! copy of a binding, a field or element written with one, and what a call passes on of the
//! closures it is given. A parameter whose type does not show what it holds passes its argument
//! on to the call's result and to each `var` argument that can hold it, decided at the caller
//! from the signature (R1435, `loans::passing`). The capabilities a closure captures go with it:
//! a value that may hold the closure escapes with them, E306 at the capture as for the closure
//! (R1525), and is checked at a later callee as the closure is, E301 (R1526). An `inout` or
//! `MutView` parameter is handed back at every exit, so a closure it holds escapes the call
//! (R1433, R1528). A captured borrow travels as the closure's origin in `loans`, so its E406
//! stays with the closure and its store through a parameter is E414 there. A `MutView` argument
//! is written as a `var` one is: the list under it holds what the call passes to it, and a write
//! through a unique view, by a callee or in place, writes the places the view lends (RFC 0221).
//! A part of such a value, read by a projection or bound by a pattern, holds what the whole holds
//! only when its type can hold a closure (R1550, RFC 0225).

use std::borrow::Cow;
use std::collections::HashMap;

use super::{Binding, Cx, Globals, Kind, inst, loans, nondet_marker, pat_names, views};
use yan_core::ast::{Arg, Atom, Call, Closure, Conv, Ctor, Name, Named, Param, Pat, Rhs, Type};
use yan_diag::Span;

/// What a value holds of the closures it may be: the captures that make it non-escaping, and
/// the capabilities it captures.
pub(super) type Held = (Vec<(&'static str, Span)>, Vec<(Name, Type)>);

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
    /// value it is a part of holds (R1550).
    pub(super) fn holds(&self, rhs: &Rhs, ty: Option<&Type>) -> Held {
        if ty.is_some_and(|t| !self.can_hold_closure(t)) {
            return Held::default();
        }
        let name = match rhs {
            Rhs::Closure(c) => return (self.bad_captures(c), self.cap_captures(c)),
            Rhs::Atom(Atom::Name(n, _)) => n,
            Rhs::Copy(p) | Rhs::Move(p) | Rhs::Proj(p) => &p.root,
            _ => return self.rhs_holds(rhs),
        };
        self.env.get(name).map_or_else(Held::default, |b| {
            (b.bad_captures.clone(), b.cap_captures.clone())
        })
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
        if whole.0.is_empty() && whole.1.is_empty() && from.is_empty() {
            return;
        }
        let mut typed = HashMap::new();
        self.field_binders(p, ty, &mut typed);
        let mut names = Vec::new();
        pat_names(p, &mut names, &self.g.variant_of);
        for n in names {
            if typed.get(&n).is_some_and(|t| !self.can_hold_closure(t)) {
                continue;
            }
            if let Some(b) = self.env.get_mut(&n) {
                extend(&mut b.bad_captures, whole.0.iter().cloned());
                extend(&mut b.cap_captures, whole.1.iter().cloned());
            }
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
            Rhs::Copy(p) | Rhs::Move(p) | Rhs::Proj(p) => vec![(p.root.clone(), p.root_span)],
            _ => (self.passed_on(rhs).into_iter())
                .map(|(n, at)| (n.clone(), at))
                .collect(),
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

    /// The capabilities the closure `c` captures, directly or through a closure it captures,
    /// and its `nondet` marker (R1025).
    fn cap_captures(&self, c: &Closure) -> Vec<(Name, Type)> {
        (c.captures.iter())
            .flat_map(|(_, n, _)| match self.env.get(n) {
                Some(b) if b.kind == Kind::Cap => {
                    b.ty.clone().map(|t| (n.clone(), t)).into_iter().collect()
                }
                Some(b) => b.cap_captures.clone(),
                None => Vec::new(),
            })
            .chain(nondet_marker(c))
            .collect()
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

    /// The bindings whose elements a unique view bound at `ty` to `rhs` writes: the places the
    /// call that makes it lends it from (`views::lent_positions`), the binding it is copied or
    /// read from, or the parts a tuple or record is built from, as a value has its parts' origins
    /// (R1462; RFC 0221 D1). Empty for a type that holds no `MutView`.
    pub(super) fn lent_by(&self, ty: &Type, rhs: &Rhs) -> Vec<Name> {
        if !views::holds_mut_view(self.g, ty) {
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
        if lends.iter().all(|n| b.lends.contains(n)) {
            return;
        }
        extend(&mut b.lends, lends);
        let held = (b.bad_captures.clone(), b.cap_captures.clone());
        self.hold(root, held);
        self.failing_relend(root, at);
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
    pub(super) fn hold(&mut self, root: &Name, (bad, caps): Held) {
        for r in self.writes_into(root) {
            if let Some(b) = self.env.get_mut(&r) {
                extend(&mut b.bad_captures, bad.iter().cloned());
                extend(&mut b.cap_captures, caps.iter().cloned());
            }
        }
    }

    /// The bindings the arguments of `c` name at parameters that pass into a value of type `to`
    /// (`skip` excepted), each with its argument's place (R1435).
    fn passed_args<'c>(
        &self,
        c: &'c Call,
        to: &Type,
        skip: Option<usize>,
    ) -> Vec<(&'c Name, Span)> {
        let Some(f) = loans::passing_callee(self.g, c) else {
            return Vec::new();
        };
        (loans::passing(self.g, f, to).into_iter())
            .filter(|&k| Some(k) != skip)
            .filter_map(|k| {
                let a = c.args.get(k)?;
                Some((arg_name(a)?, arg_span(a)))
            })
            .collect()
    }

    /// What the arguments of `c` at parameters that pass into a value of type `to` hold
    /// (`skip` excepted): the captured capabilities of their closures (R1525, R1526).
    fn passed(&self, c: &Call, to: &Type, skip: Option<usize>) -> Held {
        let mut held: Held = (Vec::new(), Vec::new());
        for (n, _) in self.passed_args(c, to, skip) {
            let Some(b) = self.env.get(n) else {
                continue;
            };
            let bad = b.bad_captures.iter().filter(|(code, _)| *code == "E306");
            extend(&mut held.0, bad.cloned());
            extend(&mut held.1, b.cap_captures.iter().cloned());
        }
        held
    }

    /// What the value `rhs` makes may hold of the closures the call it makes is given (R1525,
    /// R1526).
    /// A `become` call takes its arguments `sink` (E420), where a closure escapes already.
    pub(super) fn rhs_holds(&self, rhs: &Rhs) -> Held {
        let call = call_of(rhs).and_then(|c| Some((c, loans::passing_callee(self.g, c)?)));
        match call {
            Some((c, f)) => self.passed(c, &f.ret, None),
            None => (Vec::new(), Vec::new()),
        }
    }

    /// The bindings whose closures the value `rhs` makes may be, as the call it makes passes
    /// them on to its result (R1435), each with its argument's place: the value carries their
    /// failures outside its type (RFC 0219 D1).
    pub(super) fn passed_on<'r>(&self, rhs: &'r Rhs) -> Vec<(&'r Name, Span)> {
        let call = call_of(rhs).and_then(|c| Some((c, loans::passing_callee(self.g, c)?)));
        match call {
            Some((c, f)) => self.passed_args(c, &f.ret, None),
            None => Vec::new(),
        }
    }

    /// Each `var` argument of `c`, and the list under each `MutView` one, holds after the call
    /// what the other arguments its parameter can reach hold (R1525, R1526), and carries their
    /// failures (RFC 0219 D1, RFC 0221).
    pub(super) fn pass_to_var_args(&mut self, c: &Call) {
        let Some(f) = loans::passing_callee(self.g, c) else {
            return;
        };
        for (k, (a, p)) in c.args.iter().zip(&f.params).enumerate() {
            let Param::Value { conv, ty, .. } = p else {
                continue;
            };
            // The parameters whose writes the caller sees (R1433).
            let unique = views::holds_mut_view(self.g, ty);
            let Some(root) = arg_name(a).filter(|_| loans::writes_back(Some(*conv), unique)) else {
                continue;
            };
            let to = under_view(self.g, ty);
            let held = self.passed(c, &to, Some(k));
            self.hold(root, held);
            let field = matches!(a, Arg::Place(..));
            for (n, at) in self.passed_args(c, &to, Some(k)) {
                self.failing_write(root, field, n, at);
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
