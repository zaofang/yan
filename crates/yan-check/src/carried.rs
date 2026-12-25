//! What a value holds of the closures it may be (7.2, RFC 0215): the closure a literal makes, a
//! copy of a binding, a field or element written with one, and what a call passes on of the
//! closures it is given. A parameter whose type does not show what it holds passes its argument
//! on to the call's result and to each `var` argument that can hold it, decided at the caller
//! from the signature (R1435, `loans::passing`). The capabilities a closure captures go with it:
//! a value that may hold the closure escapes with them, E306 at the capture as for the closure
//! (R1525), and is checked at a later callee as the closure is, E301 (R1526). An `inout` or
//! `MutView` parameter is handed back at every exit, so a closure it holds escapes the call
//! (R1433, R1528). A captured borrow travels as the closure's origin in `loans`, so its E406
//! stays with the closure and its store through a parameter is E414 there.

use super::{Binding, Cx, Kind, loans, nondet_marker, views};
use yan_core::ast::{Arg, Atom, Call, Closure, Conv, Name, Param, Rhs, Type};
use yan_diag::Span;

/// What a value holds of the closures it may be: the captures that make it non-escaping, and
/// the capabilities it captures.
type Held = (Vec<(&'static str, Span)>, Vec<(Name, Type)>);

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

impl Cx<'_, '_> {
    /// What the value `rhs` makes holds of the closures it may be: a closure literal's own
    /// captures; a copy's, a part's of the value it is read from (as a part has the whole's
    /// origin, 4.5); and what a call passes on to its result (R1525, R1526).
    pub(super) fn holds(&self, rhs: &Rhs) -> Held {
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

    /// What the arguments of `c` at parameters that pass into a value of type `to` hold
    /// (`skip` excepted): the captured capabilities of their closures (R1525, R1526).
    fn passed(&self, c: &Call, to: &Type, skip: Option<usize>) -> Held {
        let mut held: Held = (Vec::new(), Vec::new());
        let Some(f) = loans::passing_callee(self.g, c) else {
            return held;
        };
        for k in loans::passing(self.g, f, to) {
            let Some(b) = (Some(k) != skip)
                .then(|| c.args.get(k).and_then(arg_name))
                .flatten()
                .and_then(|n| self.env.get(n))
            else {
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

    /// Each `var` argument of `c` holds after the call what the other arguments its parameter
    /// can reach hold (R1525, R1526).
    pub(super) fn pass_to_var_args(&mut self, c: &Call) {
        let Some(f) = loans::passing_callee(self.g, c) else {
            return;
        };
        for (k, (a, p)) in c.args.iter().zip(&f.params).enumerate() {
            let (Arg::Value(Conv::Inout, ..) | Arg::Place(..), Param::Value { ty, .. }) = (a, p)
            else {
                continue;
            };
            let (bad, caps) = self.passed(c, ty, Some(k));
            if let Some(b) = arg_name(a).and_then(|n| self.env.get_mut(n)) {
                extend(&mut b.bad_captures, bad);
                extend(&mut b.cap_captures, caps);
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
