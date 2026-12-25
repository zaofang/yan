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

/// The verdicts of the module's bodies, by function and parameter position, and the walk in
/// progress, so a recursive body is read as keeping its parameter until it is shown not to (a
/// greatest fixed point: a path that only recurses never drops the value).
#[derive(Default)]
pub(crate) struct Keeps {
    verdicts: RefCell<HashMap<(String, usize), Verdict>>,
    /// The diagnostics of each body checked as written, the baseline a verdict is read against.
    plain: RefCell<HashMap<String, Vec<Diagnostic>>>,
    /// The verdicts being worked out, outermost first, each marked when a verdict below it
    /// assumed one of them; a marked verdict is not kept, as it rests on an assumption.
    stack: RefCell<Vec<((String, usize), bool)>>,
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
        self.copies_linear(n)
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
                    Param::Value { name: p, .. } => Some((p.clone(), self.verdict(key, k, f))),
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

    /// Whether the body of `f` (the module function `key`) keeps its parameter `k` to one call:
    /// its diagnostics when the parameter's value is read as `@linear` are its own.
    fn verdict(&self, key: &str, k: usize, f: &'m FnDef) -> Verdict {
        let keeps = &self.g.keeps;
        let at = (key.to_owned(), k);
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
        let plain = self.plain_diags(key, f);
        let mut assumed = self.body_diags(key, f, Some(k));
        for d in &plain {
            if let Some(i) = assumed.iter().position(|x| x == d) {
                assumed.remove(i);
            }
        }
        let verdict = match assumed.first() {
            None => Verdict::Keeps,
            Some(d) if d.code == "E428" => Verdict::Copies,
            Some(_) => Verdict::Drops,
        };
        let (_, tentative) = keeps.stack.borrow_mut().pop().expect("pushed");
        if !tentative {
            keeps.verdicts.borrow_mut().insert(at, verdict);
        }
        verdict
    }

    fn plain_diags(&self, key: &str, f: &'m FnDef) -> Vec<Diagnostic> {
        let keeps = &self.g.keeps;
        if let Some(ds) = keeps.plain.borrow().get(key) {
            return ds.clone();
        }
        keeps.busy.borrow_mut().push(key.to_owned());
        let ds = self.body_diags(key, f, None);
        keeps.busy.borrow_mut().pop();
        keeps.plain.borrow_mut().insert(key.to_owned(), ds.clone());
        ds
    }

    /// The diagnostics of the module function `key`'s body, with its parameter `assume` read as
    /// owning a `@linear` value: a `sink` one must be consumed on every path, and none may be
    /// copied.
    fn body_diags(&self, key: &str, f: &'m FnDef, assume: Option<usize>) -> Vec<Diagnostic> {
        let item = format!("{}.{key}", self.g.module);
        let mut cx = Cx::new(
            self.g,
            self.file,
            self.src,
            item,
            f,
            self.g.gens.contains(key),
        );
        cx.key = key.to_owned();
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
