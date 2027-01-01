//! An unsafe operation is legal only inside an `unsafe` block (E903, 3, 12.1, #4584): a call of
//! an extern item marked `unsafe` (12.1), of an `unsafe fn` (R1012) or of an unsafe method
//! (R1289), a dereference of a `Ptr` (`std.ptr.read`, `take` and `write`, and an
//! atomic operation on a `Ptr[Atomic[T]]`, 3), a read of an `Uninit` (`std.uninit.assume_init`),
//! `asm` (12.9) and, in Yan Core, a binding of `alloc`
//! (R1612), which the surfaces make of an `unsafe impl Allocator`.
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
//! value of one yet: Yan Core writes the closure. Whether an impl method's `unsafe` is its trait
//! signature's (R1289, E298) is part of the one comparison of an impl with its trait (`impls`).

use yan_core::ast::*;
use yan_diag::Span;

use crate::Cx;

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
    /// A call of the std function of this path that reads an `Uninit`.
    Uninit(&'a str),
    Asm,
    /// A binding of `alloc`, whose handler Yan Core writes as the function that the runtime asks
    /// for a block (R1612).
    Alloc,
}

impl Cx<'_, '_> {
    /// Whether `c` is an atomic operation on the word a `Ptr[Atomic[T]]` names (6.2).
    pub(crate) fn on_atomic_ptr(&self, c: &Call) -> bool {
        let Some(Arg::Value(_, Atom::Name(n, _), _)) = c.args.first() else {
            return false;
        };
        yan_std::registry::takes_atomic_word(&c.path.join("."))
            && matches!(self.root_ty(n), Some(Type::Named(t)) if t.path == ["Ptr"])
    }

    /// E903 at `at` where the operation `op` is outside every `unsafe` block.
    pub(crate) fn unsafe_op(&mut self, at: Span, op: Op<'_>) {
        if self.unsafe_depth > 0 {
            return;
        }
        let msg = match op {
            Op::Extern(name) if self.g.statics.contains(name) => {
                yan_diag::message("E903.static", &[("name", name)])
            }
            Op::Extern(name) => yan_diag::message("E903", &[("name", name)]),
            Op::Fn(path) => yan_diag::message("E903.unsafe_fn_call", &[("path", path)]),
            Op::Method(path) => yan_diag::message("E903.unsafe_method_call", &[("path", path)]),
            Op::Deref(path) => {
                let m = path.rsplit('.').next().unwrap_or(path);
                yan_diag::message("E903.dereferences_ptr_call", &[("m", m)])
            }
            Op::Uninit(path) => {
                let m = path.rsplit('.').next().unwrap_or(path);
                yan_diag::message("E903.uninit", &[("m", m)])
            }
            Op::Asm => yan_diag::message("E903.asm", &[]),
            Op::Alloc => yan_diag::message("E903.alloc", &[]),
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

    /// E200 at `at` where the value read at `n`, through the fields `path`, names nothing (3.5,
    /// #4622). A name that begins an item's path, as a type's does in `P.peek`, names an item no
    /// backend has as a value yet (#4591), and so does one of `std`.
    pub(crate) fn unnamed_value(&mut self, n: &str, path: &[String], at: Span) {
        let begins = |q: &[String]| q.len() > 1 && q[0] == n;
        let item = |k: &ItemKind| match k {
            ItemKind::Fn(f) | ItemKind::Gen(f) => begins(&f.path),
            ItemKind::Const(c) => begins(&c.path),
            ItemKind::Lazy(l) => begins(&l.path),
            ItemKind::Extern(_) => true,
            _ => false,
        };
        let begun = n == "std" || self.g.declares_type(n) || self.g.traits.contains_key(n);
        if self.names_nothing(&n.to_owned())
            && self.extern_item(n).is_none()
            && (path.is_empty() || !begun && !self.g.ast.items.iter().any(|it| item(&it.kind)))
            && !(self.diags.iter()).any(|d| d.span == at)
        {
            self.cannot_find(&n.to_owned(), at);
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
        if (self.diags.iter())
            .any(|d| matches!(d.code.as_str(), "E903" | "E017" | "E403") && d.span == at)
        {
            return;
        }
        if !safe && self.unsafe_depth == 0 {
            self.unsafe_op(at, Op::Extern(&name));
            return;
        }
        let what = match self.g.statics.contains(&name) {
            true => format!("the extern static `{name}` as a value (a call of it reads it)"),
            false => {
                format!("the extern item `{name}` as a value (write the closure that calls it)")
            }
        };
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
