//! The capabilities a closure's body passes to the calls it makes (7.2): each call passes the
//! capabilities its callee needs from the caller's scope, so a closure whose body calls a
//! function that `uses` a capability of the enclosing scope uses that capability as one that
//! names it does. Yan Core passes them as `cap` arguments, which the elaborator adds to calls
//! after it has listed the names the surface captures, so they are not in the closure's capture
//! list. A capability the closure binds itself (a `cap` parameter of it, of a join point or of a
//! closure inside it, or a `with` handler) is its own, not the enclosing scope's.

use yan_core::ast::{Arg, Block, Call, Closure, Name, Param, Rhs, StmtKind};
use yan_diag::Span;

/// The names the body of `c` passes as `cap` arguments that it does not bind, closures inside
/// it included: each once, at its first pass.
pub(super) fn passed(c: &Closure) -> Vec<(Name, Span)> {
    let mut w = Walk {
        bound: Vec::new(),
        out: Vec::new(),
    };
    w.closure(c);
    w.out
}

struct Walk {
    /// The capabilities bound inside the closure where the walk is, innermost last.
    bound: Vec<Name>,
    out: Vec<(Name, Span)>,
}

impl Walk {
    fn scoped(&mut self, params: &[Param], f: impl FnOnce(&mut Self)) {
        let mark = self.bound.len();
        for p in params {
            if let Param::Cap { name, .. } = p {
                self.bound.push(name.clone());
            }
        }
        f(self);
        self.bound.truncate(mark);
    }

    fn closure(&mut self, c: &Closure) {
        self.scoped(&c.params, |w| w.block(&c.body));
    }

    fn block(&mut self, b: &Block) {
        for s in &b.stmts {
            match &s.kind {
                StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                    self.rhs(rhs);
                }
                StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                    self.block(then);
                    if let Some(e) = els {
                        self.block(e);
                    }
                }
                StmtKind::Match { arms, .. } => arms.iter().for_each(|(_, b)| self.block(b)),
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
            if let Arg::Cap(n, sp) = a
                && !self.bound.contains(n)
                && !self.out.iter().any(|(m, _)| m == n)
            {
                self.out.push((n.clone(), *sp));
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
        passed(c).into_iter().map(|(n, _)| n).collect()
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
