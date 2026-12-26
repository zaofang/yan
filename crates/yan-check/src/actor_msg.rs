//! Actor messages are Send (6.4): a handler call `h.f(args)` (R435) and a one-way send
//! `actor.send(h).f(args)` (R813) carry their arguments to the actor's task, so each closure an
//! argument may be is checked as a closure sent on a channel is, by what it holds of its
//! captures (`closure_auto`, R1292, R1550, R1551), and by its own type as a channel payload is
//! (`Cx::sends`, R1040): E415 when it is not Send, decided at the calls that instantiate the
//! body when the type names one of its type parameters (#4371, #4372).
//!
//! An actor's state crosses too (R1552, #4373): `std.actor.spawn_as[S, P](sink state, ..)`
//! moves the state into the actor, and `std.actor.start[S, P](sink start, ..)` hands the
//! supervisor the start closure, which holds the `ChildSpec`'s arguments and makes the state `S`
//! at each start and restart, so the state's type and what the state or the closure holds are
//! checked as a payload is. A handler call's reply (R1553), `std.actor.reply[T, F](sink outcome)`,
//! carries the handler's result `T` and failure `F` back to the caller's task, so both are
//! checked by type.
//!
//! Core spells a handler call as the elaborator lowers it: `std.actor.take(h)` takes the state,
//! the `Ok` arm binds it and copies it into a `var`, and the handler is called with that `var` as
//! its `inout` first argument. A one-way send moves the arguments into the tuple that
//! `std.actor.send` takes.

use yan_core::ast::{Arg, Atom, Call, Conv, Name, Pat, Rhs, TArg};

use super::{Cx, closure_auto::Need};

impl Cx<'_, '_> {
    /// The binding `n` is bound to `rhs`: it is an actor's state taken for a message, or the
    /// result that holds it, when `rhs` takes it or copies one that is. A binding of any other
    /// value is not, so a name bound again is fresh.
    pub(super) fn actor_take(&mut self, n: &Name, rhs: &Rhs) {
        let taken = match rhs {
            Rhs::Call(c) => c.path.join(".") == "std.actor.take",
            Rhs::Atom(Atom::Name(o, _)) => self.actor_taken.contains(o),
            _ => false,
        };
        if taken {
            self.actor_taken.insert(n.clone());
        } else {
            self.actor_taken.remove(n);
        }
    }

    /// A `match` on the result of taking an actor's state binds the state in its `Ok` arm.
    pub(super) fn actor_arms<'p>(&mut self, scrutinee: &Atom, pats: impl Iterator<Item = &'p Pat>) {
        if !matches!(scrutinee, Atom::Name(r, _) if self.actor_taken.contains(r)) {
            return;
        }
        for p in pats {
            if let Pat::Ctor {
                path,
                fields: Some((fields, _)),
            } = p
                && matches!(path.as_slice(), [ok] if ok == "Ok")
                && let [(_, Pat::Bind(o))] = fields.as_slice()
            {
                self.actor_taken.insert(o.clone());
            }
        }
    }

    /// Check each argument a call carries to an actor: every value argument after the state of
    /// a handler call (a `@reentrant` handler's lending call also passes the handle, which is
    /// Send), and the arguments of a one-way send after the handle.
    pub(super) fn actor_message(&mut self, c: &Call, name: &str) {
        if self.actor_state(c, name) {
            return;
        }
        let message = name == "std.actor.send"
            || c.path.first().is_some_and(|p| p != "std")
                && matches!(c.args.first(), Some(Arg::Value(Conv::Inout, Atom::Name(s, _), _))
                    if self.actor_taken.contains(s));
        if !message {
            return;
        }
        for a in c.args.iter().skip(1) {
            if let Arg::Value(_, Atom::Name(n, sp), _) = a {
                if let Some(t) = self.env.get(n).and_then(|b| b.ty.clone()) {
                    self.sends(&t, *sp);
                }
                self.auto_check(n, *sp, Need::sent());
            }
        }
    }

    /// Check what a spawn, a start or a reply carries to another task: the state of a spawn,
    /// the state a start makes and the closure that holds its arguments, by their types and the
    /// closures they hold; a reply's result and failure by their types. Whether `c` was one.
    fn actor_state(&mut self, c: &Call, name: &str) -> bool {
        let (types, held): (&[TArg], bool) = match name {
            // The state `S` (the policy `P` is a fieldless std type).
            "std.actor.spawn_as" | "std.actor.start" => (c.targs.get(..1).unwrap_or(&[]), true),
            // The result `T` and the failure `F`.
            "std.actor.reply" => (&c.targs, false),
            _ => return false,
        };
        let Some(Arg::Value(_, a, _)) = c.args.first() else {
            return true;
        };
        let at = a.span();
        for t in types {
            if let TArg::Type(t) = t {
                self.sends(t, at);
            }
        }
        if held && let Atom::Name(n, sp) = a {
            self.auto_check(n, *sp, Need::sent());
        }
        true
    }
}
