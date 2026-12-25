//! A closure that owns a `@linear` value is `@linear` and `once` (R816), but its type is only
//! `once`: a function given one cannot see that it must be called exactly once. So such a value
//! stays where its owner can see it (RFC 0217): in its function's locals and the closures that
//! take it by `sink`, or in a parameter its callee keeps to one call (R1530). It is not
//! returned or stored in a value (R1531). Whether a callee keeps a parameter to one call is read
//! from its body: the body must check as it would if the parameter's value were `@linear`
//! (R1530), which is the one linearity analysis of `flow` and `copies_linear`, run once more.

use std::cell::RefCell;
use std::collections::HashMap;

use yan_core::ast::*;
use yan_diag::{Diagnostic, Span};

use crate::{Cx, Kind};

/// What a callee does with a parameter given a value that owns a `@linear` one.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Verdict {
    /// Its body checks as if the value were `@linear`: one call on every path.
    Keeps,
    /// Its body would copy the value (E428).
    Copies,
    /// Its body may leave the value uncalled, or hand it on where nothing keeps it (E412).
    Drops,
}

/// What a verdict reads as `@linear` in a body: a value parameter by its position (R1530), or a
/// type parameter by its name (RFC 0218 D3).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Seed {
    Param(usize),
    TParam(Name),
}

/// The verdicts of the module's bodies, by body and what is read as `@linear` in it, and the
/// walk in progress, so a recursive body is read as keeping its parameter until it is shown not
/// to (a greatest fixed point: a path that only recurses never drops the value).
#[derive(Default)]
pub(crate) struct Keeps {
    verdicts: RefCell<HashMap<(String, Seed), Verdict>>,
    /// The diagnostics of each body checked as written, the baseline a verdict is read against.
    plain: RefCell<HashMap<String, Vec<Diagnostic>>>,
    /// The verdicts being worked out, outermost first, each marked when a verdict below it
    /// assumed one of them; a marked verdict is not kept, as it rests on an assumption.
    stack: RefCell<Vec<((String, Seed), bool)>>,
    /// The bodies whose baseline is being checked.
    busy: RefCell<Vec<String>>,
}

impl Keeps {
    /// Marks every verdict above `depth` on the stack as resting on an assumption.
    fn assumed_from(&self, depth: usize) {
        for frame in self.stack.borrow_mut().iter_mut().skip(depth) {
            frame.1 = true;
        }
    }
}

impl<'g, 'm> Cx<'g, 'm> {
    /// `n` owns a `@linear` value that its type does not show: a closure that took one by
    /// `sink` (R816), or a binding given such a closure. A `@linear` value's own type says so.
    pub(crate) fn hides_linear(&self, n: &Name) -> bool {
        self.carries_linear(n)
            && self
                .env
                .get(n)
                .is_some_and(|b| self.linear(b.ty.as_ref()).is_none())
    }

    /// R1530: each argument that hides a `@linear` value goes to a parameter its callee keeps
    /// to one call, or the call is E428 (the callee copies it) or E412 (it may not call it).
    pub(crate) fn linear_args(&mut self, c: &Call) {
        for (k, a) in c.args.iter().enumerate() {
            let Arg::Value(conv, Atom::Name(n, sp), _) = a else {
                continue;
            };
            if !self.hides_linear(n) {
                continue;
            }
            let name = c.path.join(".");
            let found = (c.path.len() > 1 || !self.env.contains_key(&name))
                .then(|| self.g.function(&name))
                .flatten()
                .filter(|(_, f)| f.body.is_some() && f.params.len() == c.args.len());
            let verdict = match found {
                Some((key, f)) if *conv != Conv::Inout => match &f.params[k] {
                    Param::Value { name: p, .. } => {
                        Some((p.clone(), self.verdict(key, Seed::Param(k), f, &[])))
                    }
                    Param::Cap { .. } => None,
                },
                _ => None,
            };
            let n = n.to_string();
            match verdict {
                Some((_, Verdict::Keeps)) => {}
                Some((p, Verdict::Copies)) => {
                    let msg = yan_diag::message(
                        "E428.hidden_arg",
                        &[("n", &n), ("f", &name), ("p", &p.to_string())],
                    );
                    self.err("E428", *sp, msg);
                }
                Some((p, Verdict::Drops)) => {
                    let msg = yan_diag::message(
                        "E412.hidden_arg",
                        &[("n", &n), ("f", &name), ("p", &p.to_string())],
                    );
                    self.err("E412", *sp, msg);
                }
                None => {
                    let msg =
                        yan_diag::message("E412.hidden_arg_unseen", &[("n", &n), ("f", &name)]);
                    self.err("E412", *sp, msg);
                }
            }
        }
    }

    /// R1531: `n` leaves the function at `at`, as a failing closure does (E426): returned,
    /// failed, stored in a value or a field, yielded, or a `break` or jump value. A value that
    /// hides a `@linear` one stays where its function can keep it to one call, so this is E412.
    pub(crate) fn linear_escape(&mut self, n: &Name, at: Span) {
        if self.hides_linear(n) {
            let msg = yan_diag::message("E412.hidden_escape", &[("n", &n.to_string())]);
            self.err("E412", at, msg);
        }
    }

    /// What the body of `f` (the module body `key`, of an impl with type parameters `outer`)
    /// does with what `seed` names read as `@linear`: it keeps it when its diagnostics are then
    /// its own (R1530), copies it when they add an E428, and drops it otherwise. For a type
    /// parameter only an added E428 or E412 counts (RFC 0218 D3).
    pub(crate) fn verdict(
        &self,
        key: &str,
        seed: Seed,
        f: &'m FnDef,
        outer: &'m [TParam],
    ) -> Verdict {
        let keeps = &self.g.keeps;
        let at = (key.to_owned(), seed.clone());
        if let Some(v) = keeps.verdicts.borrow().get(&at) {
            return *v;
        }
        let depth = keeps.stack.borrow().iter().position(|(x, _)| *x == at);
        if let Some(depth) = depth {
            keeps.assumed_from(depth + 1);
            return Verdict::Keeps;
        }
        if keeps.busy.borrow().iter().any(|b| b == key) {
            keeps.assumed_from(0);
            return Verdict::Keeps;
        }
        keeps.stack.borrow_mut().push((at.clone(), false));
        let plain = self.plain_diags(key, f, outer);
        let mut assumed = self.body_diags(key, f, outer, Some(&seed));
        for d in &plain {
            if let Some(i) = assumed.iter().position(|x| x == d) {
                assumed.remove(i);
            }
        }
        let has = |code: &str| assumed.iter().any(|d| d.code == code);
        let verdict = match (&seed, assumed.first()) {
            (_, None) => Verdict::Keeps,
            (Seed::Param(_), Some(d)) if d.code == "E428" => Verdict::Copies,
            (Seed::Param(_), Some(_)) => Verdict::Drops,
            (Seed::TParam(_), _) if has("E428") => Verdict::Copies,
            (Seed::TParam(_), _) if has("E412") => Verdict::Drops,
            (Seed::TParam(_), _) => Verdict::Keeps,
        };
        let (_, tentative) = keeps.stack.borrow_mut().pop().expect("pushed");
        if !tentative {
            keeps.verdicts.borrow_mut().insert(at, verdict);
        }
        verdict
    }

    fn plain_diags(&self, key: &str, f: &'m FnDef, outer: &'m [TParam]) -> Vec<Diagnostic> {
        let keeps = &self.g.keeps;
        if let Some(ds) = keeps.plain.borrow().get(key) {
            return ds.clone();
        }
        keeps.busy.borrow_mut().push(key.to_owned());
        let ds = self.body_diags(key, f, outer, None);
        keeps.busy.borrow_mut().pop();
        keeps.plain.borrow_mut().insert(key.to_owned(), ds.clone());
        ds
    }

    /// The diagnostics of the module body `key`, with what `seed` names read as owning a
    /// `@linear` value: a `sink` parameter must be consumed on every path, and none may be
    /// copied; a type parameter's values are `@linear` (RFC 0218 D3).
    fn body_diags(
        &self,
        key: &str,
        f: &'m FnDef,
        outer: &'m [TParam],
        seed: Option<&Seed>,
    ) -> Vec<Diagnostic> {
        let item = format!("{}.{key}", self.g.module);
        let mut cx = Cx::new(
            self.g,
            self.file,
            self.src,
            item,
            f,
            self.g.gens.contains(key),
        );
        cx.outer = outer;
        cx.key = key.to_owned();
        if let Some(Seed::TParam(p)) = seed {
            cx.assumed_t = Some(p.clone());
        }
        let assume = match seed {
            Some(Seed::Param(k)) => Some(*k),
            _ => None,
        };
        if let Some(Param::Value { conv, name, .. }) = assume.and_then(|k| f.params.get(k))
            && let Some(id) = cx.env.get(name).map(|b| b.id)
        {
            cx.assumed = Some(id);
            if *conv == Conv::Sink {
                cx.flow.define_closure(id, true);
            }
        }
        cx.contracts(&f.contracts);
        if let Some(b) = &f.body {
            cx.block(b);
        }
        cx.finish();
        cx.flow_findings();
        cx.diags
    }

    /// The `sink` captures of a closure literal that hide a `@linear` value are the body's own
    /// obligation: each must be consumed on every path of the body (R816, R1532). They are
    /// bound afresh in the body, and returned so E327 sees their consumption.
    pub(crate) fn bind_hidden_captures(&mut self, c: &Closure) -> Vec<(yan_flow::Binding, Name)> {
        let hidden: Vec<(Name, Span)> = (c.captures.iter())
            .filter(|(cv, n, _)| *cv == Conv::Sink && self.hides_linear(n))
            .map(|(_, n, sp)| (n.clone(), *sp))
            .collect();
        let mut out = Vec::new();
        for (n, sp) in hidden {
            let ty = self.env.get(&n).and_then(|b| b.ty.clone());
            let id = self.bind(&n, ty, Kind::Let, sp, true).id;
            self.flow.define_closure(id, true);
            out.push((id, n));
        }
        out
    }
}
