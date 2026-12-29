//! An unsafe operation is legal only inside an `unsafe` block (E903, 3, 12.1, #4584): a call of
//! an extern item marked `unsafe` (12.1), of an `unsafe fn` (R1012) or of an unsafe method
//! (R1289), a dereference of a `Ptr` (`std.ptr.read`, `take` and `write`, 3) and `asm` (12.9).
//! The body of an `unsafe fn` is not an `unsafe` block (R1013), so each unsafe operation in it
//! needs its own; a closure's body is in the block it is written in, as the surfaces lower it.
//! Whether an operation is unsafe is read where it is recorded once: the item's or the
//! signature's own `unsafe` (`XItem::Fn`, `FnDef::is_unsafe`) and the std registry
//! (`yan_std::registry::dereferences_ptr`); the surfaces report the same rule with the same
//! messages at the call.
//!
//! The same recorded unsafety gives the two rules beside E903 (#4587). An `unsafe fn` is not a
//! value (R1016): a module function, an impl method or a trait signature marked `unsafe`, named
//! anywhere but the callee of a call, is E912 at the name, whatever position reads it (a binding,
//! an argument, a field, a return, a jump, a closure's capture or body). An extern item is no
//! `unsafe fn` (12.1), so R1016 leaves it out: the surfaces name one as a value through the
//! closure that calls it, whose call of an `unsafe` item is E903 at the name outside `unsafe`
//! (#4590). Yan Core reports the same E903 at a bare name, in the same positions; an extern item
//! named as a value where that call would be legal is E017, since no backend makes a function
//! value of one yet: Yan Core writes the closure. An impl defines a trait's `unsafe` signature with an
//! `unsafe` method and its safe one with a safe method (R1289): either mismatch is E298 at the
//! method's name, with the surface's messages.

use yan_core::ast::{ItemKind, Module};
use yan_diag::{Diagnostic, Span};

use crate::{Cx, Globals, error};

/// An unsafe operation, by what it names in its diagnostic.
pub(crate) enum Op<'a> {
    /// A call of the extern item of this name.
    Extern(&'a str),
    /// A call of the module's `unsafe fn` of this path.
    Fn(&'a str),
    /// A call of the unsafe method of this name.
    Method(&'a str),
    /// A call of the std function of this path that dereferences a `Ptr`.
    Deref(&'a str),
    Asm,
}

impl Cx<'_, '_> {
    /// E903 at `at` where the operation `op` is outside every `unsafe` block.
    pub(crate) fn unsafe_op(&mut self, at: Span, op: Op<'_>) {
        if self.unsafe_depth > 0 {
            return;
        }
        let msg = match op {
            Op::Extern(name) => yan_diag::message("E903", &[("name", name)]),
            Op::Fn(path) => yan_diag::message("E903.unsafe_fn_call", &[("path", path)]),
            Op::Method(path) => yan_diag::message("E903.unsafe_method_call", &[("path", path)]),
            Op::Deref(path) => {
                let m = path.rsplit('.').next().unwrap_or(path);
                yan_diag::message("E903.dereferences_ptr_call", &[("m", m)])
            }
            Op::Asm => yan_diag::message("E903.asm", &[]),
        };
        self.err("E903", at, msg);
    }
}

impl Cx<'_, '_> {
    /// E912 at `at` where the value read at `n`, through the fields `path`, names an `unsafe fn`
    /// (R1016). Called for a name no binding holds: a module function by its name, or a method by
    /// its `Type.m` or `Trait.m` path, which Yan Core writes as a place on the type's name.
    pub(crate) fn unsafe_value(&mut self, n: &str, path: &[String], at: Span) {
        let mut name = n.to_owned();
        let mut hit = self.names_unsafe_fn(&name);
        for f in path {
            if hit {
                break;
            }
            name = format!("{name}.{f}");
            hit = self.names_unsafe_fn(&name);
        }
        let reported = (self.diags.iter()).any(|d| d.code == "E912" && d.span == at);
        if hit && !reported {
            self.err("E912", at, yan_diag::message("E912", &[("n", &name)]));
        }
        if !hit {
            self.extern_value(n, path, at);
        }
    }

    /// E903 at `at` where the value read at `n`, through the fields `path`, names an extern item
    /// marked `unsafe` outside every `unsafe` block, as the surfaces report the call of their
    /// closure (12.1, #4590); E017 where it names an extern item whose call would be legal there.
    /// A module function of the same name is the call's callee (`Cx::call`), so it is no extern
    /// item here either.
    fn extern_value(&mut self, n: &str, path: &[String], at: Span) {
        let mut name = n.to_owned();
        let mut item = self.extern_item(&name);
        for f in path {
            if item.is_some() {
                break;
            }
            name = format!("{name}.{f}");
            item = self.extern_item(&name);
        }
        let Some(safe) = item else {
            return;
        };
        if (self.diags.iter()).any(|d| matches!(d.code.as_str(), "E903" | "E017") && d.span == at) {
            return;
        }
        if !safe && self.unsafe_depth == 0 {
            self.unsafe_op(at, Op::Extern(&name));
            return;
        }
        let what = format!("the extern item `{name}` as a value (write the closure that calls it)");
        self.err(
            "E017",
            at,
            yan_diag::message("E017.unsupported", &[("what", &what)]),
        );
    }

    /// Whether the extern function item `name` is `safe`, `None` when `name` names no extern
    /// item a call would reach (`Cx::call` takes a module function first).
    fn extern_item(&self, name: &str) -> Option<bool> {
        if self.g.function(name).is_some() {
            return None;
        }
        self.g.foreign.get(name).map(|x| x.safe)
    }

    /// Whether `name` names a function marked `unsafe`: a module function, an impl method or a
    /// trait default body by its key (`methods::Methods::defs`), or a trait signature as `Tr.m`.
    fn names_unsafe_fn(&self, name: &str) -> bool {
        if let Some((_, f)) = self.g.function(name) {
            return f.is_unsafe;
        }
        if let Some(f) = self.g.methods.defs.get(name) {
            return f.is_unsafe;
        }
        let Some((tr, m)) = name.rsplit_once('.') else {
            return false;
        };
        (self.g.traits.get(tr)).is_some_and(|t| {
            (t.sigs.iter()).any(|s| s.is_unsafe && s.path.len() == 1 && s.path[0] == m)
        })
    }
}

/// E298 at each method of an impl in `m` whose `unsafe` differs from its trait signature's
/// (R1289): the trait's own, a sibling module's or a std trait's declaration the module carries
/// (`Globals::traits`). A method the trait does not declare is never `unsafe`. The label marks
/// the signature in a trait that is no std declaration, as the surface marks a local one.
pub(crate) fn impls(g: &Globals, file: &str, src: &str, m: &Module, diags: &mut Vec<Diagnostic>) {
    for it in &m.items {
        let ItemKind::Impl(i) = &it.kind else {
            continue;
        };
        let tr = i.trait_.path.join(".");
        let Some(t) = g.traits.get(&tr) else {
            continue;
        };
        for f in &i.fns {
            let name = f.path.join(".");
            let sig = (t.sigs.iter()).find(|s| s.path.join(".") == name);
            let declared = sig.is_some_and(|s| s.is_unsafe);
            if declared == f.is_unsafe {
                continue;
            }
            let key = match declared {
                true => "E298.unsafe_method",
                false => "E298.safe_method",
            };
            let msg = yan_diag::message(key, &[("name", &name), ("tr", &tr)]);
            let item = format!("{}.{tr}", g.module);
            let mut d = error(file, src, &item, "E298", f.name_span, msg);
            if let Some(s) = sig.filter(|_| !g.is_std_trait(&tr)) {
                d = d.with_label(s.name_span, yan_diag::message("E298.label_declared", &[]));
            }
            diags.push(d);
        }
    }
}
