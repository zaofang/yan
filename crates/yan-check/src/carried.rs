//! What a call passes on of the closures it is given (RFC 0215). A parameter whose type does not
//! show what it holds passes its argument on to the call's result and to each `var` argument
//! that can hold it, decided at the caller from the signature (R1435, `loans::passing`). The
//! capabilities a closure captures go with it: a value that may hold the closure escapes with
//! them, E306 at the capture as for the closure (R1525), and is checked at a later callee as the
//! closure is, E301 (R1526). A captured borrow travels as the closure's origin in `loans`, so its
//! E406 stays with the closure.

use super::{Cx, loans};
use yan_core::ast::{Arg, Atom, Call, Conv, Name, Param, Rhs, Type};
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
fn extend<T: PartialEq>(to: &mut Vec<T>, xs: impl IntoIterator<Item = T>) {
    for x in xs {
        if !to.contains(&x) {
            to.push(x);
        }
    }
}
