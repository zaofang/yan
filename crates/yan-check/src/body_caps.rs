//! The capabilities a closure's body passes to the calls it makes (7.2): each call passes the
//! capabilities its callee needs from the caller's scope, so a closure whose body calls a
//! function that `uses` a capability of the enclosing scope uses that capability as one that
//! names it does. Yan Core passes them as `cap` arguments, which the elaborator adds to calls
//! after it has listed the names the surface captures, so they are not in the closure's capture
//! list. A capability the closure binds itself (a `cap` parameter of it, of a join point or of a
//! closure inside it, or a `with` handler) is its own, not the enclosing scope's. A call of a
//! function value passes the capabilities its type names in `uses` the same way, with no `cap`
//! arguments written ([`called`], #4392).

use std::collections::HashMap;

use crate::own::pat_binders;
use yan_core::ast::{
    Arg, Atom, Block, Call, CapSet, Closure, FnType, Name, Param, Pat, Rhs, StmtKind, Type,
};
use yan_diag::Span;

/// The capabilities a call of a value of type `f` passes from the caller's scope: those its
/// `uses` names (7.2), none for `uses none` or no `uses`.
pub(super) fn called(f: &FnType) -> &[Name] {
    match &f.uses {
        Some(CapSet::Names(ns)) => ns,
        Some(CapSet::None) | None => &[],
    }
}

/// The types of the binders of a pattern over a value of a type: a tuple's elements', a
/// constructor's fields' (`Cx::field_binders`).
pub(super) type Binders<'a> = &'a dyn Fn(&Pat, &Type) -> HashMap<Name, Type>;

/// The names the body of `c` passes as `cap` arguments that it does not bind, closures inside
/// it included, and those a call in it of a function value passes (`called`): each once, at its
/// first pass. `outer` gives the type of a binding of the enclosing scope, by name, and
/// `binders` the types of the names a `let` or `match` pattern binds.
pub(super) fn passed(
    c: &Closure,
    outer: &dyn Fn(&Name) -> Option<Type>,
    binders: Binders<'_>,
) -> Vec<(Name, Span)> {
    let mut w = Walk {
        bound: Vec::new(),
        locals: Vec::new(),
        outer,
        binders,
        out: Vec::new(),
    };
    w.closure(c);
    w.out
}

struct Walk<'a> {
    /// The capabilities bound inside the closure where the walk is, innermost last.
    bound: Vec<Name>,
    /// The values bound inside the closure where the walk is, innermost last, with their types
    /// where known: they hide the enclosing scope's of the same name.
    locals: Vec<(Name, Option<Type>)>,
    outer: &'a dyn Fn(&Name) -> Option<Type>,
    binders: Binders<'a>,
    out: Vec<(Name, Span)>,
}

/// What a call of a value of type `t` passes (`called`): nothing unless it is a function type.
fn passes(t: &Type) -> Vec<Name> {
    match t {
        Type::Fn(f) => called(f).to_vec(),
        _ => Vec::new(),
    }
}

impl Walk<'_> {
    fn scoped(&mut self, params: &[Param], f: impl FnOnce(&mut Self)) {
        let (mark, locals) = (self.bound.len(), self.locals.len());
        for p in params {
            match p {
                Param::Cap { name, .. } => self.bound.push(name.clone()),
                Param::Value { name, ty, .. } => self.locals.push((name.clone(), Some(ty.clone()))),
            }
        }
        f(self);
        self.bound.truncate(mark);
        self.locals.truncate(locals);
    }

    /// Bind the names `p` binds over a value of type `ty`: the whole value's, or each part's
    /// that a tuple or constructor pattern binds (`binders`), as a `let` of that part would; a
    /// name whose type is not known is a value a call of which passes nothing.
    fn bind(&mut self, p: &Pat, ty: Option<&Type>) {
        if let (Pat::Bind(n), Some(t)) = (p, ty) {
            self.locals.push((n.clone(), Some(t.clone())));
            return;
        }
        let mut typed = ty.map(|t| (self.binders)(p, t)).unwrap_or_default();
        let mut names = Vec::new();
        pat_binders(p, &mut names);
        let locals = names.into_iter().map(|n| {
            let t = typed.remove(&n);
            (n, t)
        });
        self.locals.extend(locals);
    }

    /// The type of the value `n` where the walk is, where known.
    fn ty_of(&self, n: &Name) -> Option<Type> {
        match self.locals.iter().rev().find(|(m, _)| m == n) {
            Some((_, t)) => t.clone(),
            None => (self.outer)(n),
        }
    }

    fn pass(&mut self, n: &Name, sp: Span) {
        if !self.bound.contains(n) && !self.out.iter().any(|(m, _)| m == n) {
            self.out.push((n.clone(), sp));
        }
    }

    fn closure(&mut self, c: &Closure) {
        self.scoped(&c.params, |w| w.block(&c.body));
    }

    fn block(&mut self, b: &Block) {
        let locals = self.locals.len();
        for s in &b.stmts {
            match &s.kind {
                StmtKind::Let { pat, ty, rhs, .. } => {
                    self.rhs(rhs);
                    self.bind(pat, Some(ty));
                }
                StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => self.rhs(rhs),
                StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                    self.block(then);
                    if let Some(e) = els {
                        self.block(e);
                    }
                }
                StmtKind::Match { scrutinee, arms } => {
                    // An arm binds parts of the scrutinee, typed by its type (#4398).
                    let ty = match scrutinee {
                        Atom::Name(n, _) => self.ty_of(n),
                        Atom::Lit(..) => None,
                    };
                    for (p, b) in arms {
                        let mark = self.locals.len();
                        self.bind(p, ty.as_ref());
                        self.block(b);
                        self.locals.truncate(mark);
                    }
                }
                StmtKind::Jp { params, body, .. } => self.scoped(params, |w| w.block(body)),
                StmtKind::With { name, body, .. } => {
                    self.bound.push(name.clone());
                    self.block(body);
                    self.bound.pop();
                }
                StmtKind::Loop { body, .. }
                | StmtKind::Deadline { body, .. }
                | StmtKind::ComptimeFor { body, .. }
                | StmtKind::Unsafe(body) => self.block(body),
                StmtKind::Par { blocks, .. } => blocks.iter().for_each(|b| self.block(b)),
                StmtKind::Become(c) => self.call(c),
                _ => {}
            }
        }
        self.locals.truncate(locals);
    }

    fn rhs(&mut self, rhs: &Rhs) {
        match rhs {
            Rhs::Call(c) | Rhs::Propagate { call: c, .. } | Rhs::Try(c) => self.call(c),
            Rhs::Closure(c) => self.closure(c),
            _ => {}
        }
    }

    fn call(&mut self, c: &Call) {
        for a in &c.args {
            if let Arg::Cap(n, sp) = a {
                self.pass(n, *sp);
            }
        }
        if let [n] = c.path.as_slice() {
            let caps = self.ty_of(n).as_ref().map(passes).unwrap_or_default();
            for cap in &caps {
                self.pass(cap, c.span);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::passed;
    use yan_core::ast::{ItemKind, Rhs, StmtKind};

    /// What `passed` gives for the closure bound first in the body of the module's one function.
    fn of(src: &str) -> Vec<String> {
        let (m, d) = yan_core::parse("t.yir", &format!("module t\n{src}"));
        let d: Vec<_> = d.iter().map(|d| d.render_line(None)).collect();
        assert!(d.is_empty(), "{d:?}");
        let m = m.unwrap();
        let Some(ItemKind::Fn(f)) = m.items.first().map(|i| &i.kind) else {
            panic!("no function");
        };
        let body = f.body.as_ref().unwrap();
        let StmtKind::Let {
            rhs: Rhs::Closure(c),
            ..
        } = &body.stmts[0].kind
        else {
            panic!("no closure");
        };
        passed(c, &|_| None, &|_, _| Default::default())
            .into_iter()
            .map(|(n, _)| n)
            .collect()
    }

    /// A closure that passes `io` twice, once from a closure in its body, and `fs` inside a
    /// `with` that binds it, then `tail`.
    fn closure(tail: &str) -> String {
        format!(
            "fn f(cap io: Io, cap fs: Fs) -> Unit {{
    let k: Fn() -> Unit = fn []() -> Unit {{
        std.io.print(cap io, let \"a\")
        let v: Fn() -> Unit = fn []() -> Unit {{
            std.io.print(cap io, let \"b\")
            ret ()
        }}
        with fs = fs {{
            let r: Str = std.fs.read(cap fs, let \"x\")
        }}
{tail}        ret ()
    }}
    ret ()
}}
"
        )
    }

    #[test]
    fn a_capability_the_closure_binds_is_its_own() {
        // `io` once, however often it is passed; `fs` inside the `with` is the closure's own.
        assert_eq!(of(&closure("")), ["io"]);
        // Passed after the `with`, it is the enclosing scope's.
        let tail = "        let r: Str = std.fs.read(cap fs, let \"y\")\n";
        assert_eq!(of(&closure(tail)), ["io", "fs"]);
    }
}
