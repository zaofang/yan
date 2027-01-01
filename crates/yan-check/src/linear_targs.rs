//! A generic body is checked once, with its type parameters read as holding nothing `@linear`
//! (10.1). Whether it copies a value of one, or leaves one unconsumed, is read from the body: it
//! is checked once more with the parameter read as `@linear`, the question R1530 asks of a value
//! parameter (`keeps`). A call that gives such a parameter a type that holds a `@linear` value is
//! E428 where the body copies a value of it and E412 where it leaves one unconsumed (R1535).
//! A std function with no body in the module is read from its signature instead: a result or
//! `inout` parameter that holds the type argument's values, made from `let` parameters only,
//! is a copy of them, and a `sink` parameter that nothing gives back is dropped. The arena
//! intrinsics are read so too (#4534).

use yan_core::ast::{Call, TArg, Type};
use yan_core::type_text;
use yan_diag::Span;
use yan_std::registry::{self, Mode};

use crate::Cx;
use crate::inst::tparams;
use crate::keeps::{Seed, Verdict};

impl<'g, 'm> Cx<'g, 'm> {
    /// R1535: the call at `at` of module body `key`, at type arguments `targs` in the order of
    /// `inst::tparams`.
    pub(crate) fn linear_targs(&mut self, key: &str, targs: &[Option<TArg>], at: Span) {
        let g = self.g;
        let Some((key, f, outer)) = g.body(key) else {
            return;
        };
        if f.body.is_none() {
            return;
        }
        for (p, a) in tparams(f, outer).zip(targs) {
            let Some(TArg::Type(t)) = a else { continue };
            if !self.copy_holds_linear(t) {
                continue;
            }
            let (code, msg) = match self.verdict(key, Seed::TParam(p.name.clone()), f, outer) {
                Verdict::Copies => ("E428", "E428.copies_tparam"),
                Verdict::Drops if self.is_linear(t) => ("E412", "E412.drops_tparam"),
                _ => continue,
            };
            let (t, p) = (type_text(t), p.name.as_str());
            self.err(
                code,
                at,
                yan_diag::message(msg, &[("t", &t), ("f", key), ("p", p)]),
            );
            return;
        }
    }

    /// R1535 for a call of std function `id` with no body in the module: its signature at the
    /// call's type arguments says what it does with them.
    pub(crate) fn linear_std_targs(&mut self, c: &Call, id: registry::Id) {
        let Some(TArg::Type(_)) = c.targs.first() else {
            return;
        };
        if !(c.targs.iter()).any(|a| matches!(a, TArg::Type(t) if self.copy_holds_linear(t))) {
            return;
        }
        let own = |n: &str| self.g.declares_type(n);
        let types = yan_core::std_call::params_in(id, &c.targs, &own);
        let Some(modes) = registry::param_modes(id) else {
            return;
        };
        if types.len() != modes.len() {
            return;
        }
        let holds = |t: &Option<Type>| t.as_ref().is_some_and(|t| self.copy_holds_linear(t));
        let (mut lent, mut kept, mut taken, mut taken_linear) = (false, false, false, false);
        for (t, (_, m)) in types.iter().zip(&modes) {
            match m {
                // A function that reads through a view can copy what it shows.
                Mode::Let => lent |= t.as_ref().is_some_and(|t| self.lends_linear(t)),
                Mode::Var => kept |= holds(t),
                Mode::Take => {
                    taken |= holds(t);
                    taken_linear |= t.as_ref().is_some_and(|t| self.is_linear(t));
                }
                // A capability holds no value of a type argument.
                Mode::Cap => {}
            }
        }
        let ret = yan_core::std_call::result_in(id, &c.targs, &own);
        let gives = holds(&ret);
        // `Ptr.take` moves the value out of where it lies (R1094).
        let moves = id == registry::id::STD_PTR_TAKE;
        let (code, msg) = if gives && lent && !taken && !kept && !moves {
            ("E428", "E428.copies_std")
        } else if taken_linear && !gives && !kept {
            // A reference into where it went (`std.arena.alloc`) gives nothing back: it copies
            // as itself (R1534), and nothing takes the value out through it (4.7, #4534).
            let into = ret.as_ref().is_some_and(|t| self.g.ctors.is_view(t));
            let key = if into {
                "E412.drops_std_into"
            } else {
                "E412.drops_std"
            };
            ("E412", key)
        } else {
            return;
        };
        let name = c.path.join(".");
        self.err(code, c.span, yan_diag::message(msg, &[("f", &name)]));
    }
}
