//! E714 (R393): a `Once` or `Lazy` initializer reachable from a task started by `par` uses no
//! capability except `alloc` unless it declares `uses nondet`. The call is checked where it is
//! made when it sits in a `par` branch; otherwise it is held until the call graph says whether a
//! task reaches the function that makes it (`Graph::in_tasks`, #1948).

use super::{Atom, Call, Cx, Diagnostic, Graph, Item, ItemKind, Rhs, Test, error};
use yan_core::ast::{Arg, Closure};
use yan_diag::Span;

/// An initializer outside every `par` branch that breaks R393 if a task reaches its function.
pub(crate) struct Pending {
    /// The function's key in the call graph.
    pub key: String,
    pub item: String,
    pub span: Span,
    pub cap: String,
}

impl Cx<'_, '_> {
    /// The functions and method bodies of this module a closure body calls, for the task roots of a closure that
    /// runs in a task.
    pub(crate) fn body_calls(&self, rhs: &Rhs) -> Vec<String> {
        let c = match rhs {
            Rhs::Closure(c) => c,
            Rhs::Atom(Atom::Name(n, _)) => return self.calls_of(n),
            Rhs::Copy(p) | Rhs::Move(p) if p.projs.is_empty() => return self.calls_of(&p.root),
            _ => return Vec::new(),
        };
        let item = closure_item(c);
        let mut out = Vec::new();
        yan_core::path::walk(&item, &mut |_, n| {
            if let yan_core::path::Node::Call(call) = n {
                match self.g.function(&call.path.join(".")) {
                    Some((key, _)) => out.push(key.to_owned()),
                    None => out.extend(self.method_targets(call).into_iter().map(|(k, _)| k)),
                }
            }
        });
        out
    }

    fn calls_of(&self, n: &str) -> Vec<String> {
        self.env
            .get(n)
            .map(|b| b.body_calls.clone())
            .unwrap_or_default()
    }

    /// The held initializers of the closure a binding of `rhs` copies.
    pub(crate) fn once_of(&self, rhs: &Rhs) -> Vec<Span> {
        let n = match rhs {
            Rhs::Atom(Atom::Name(n, _)) => n,
            Rhs::Copy(p) | Rhs::Move(p) if p.projs.is_empty() => &p.root,
            _ => return Vec::new(),
        };
        self.env
            .get(n)
            .map(|b| b.body_once.clone())
            .unwrap_or_default()
    }

    /// A closure bound to `n` runs in a task: what it calls are task roots, and an initializer
    /// written in its body breaks R393 here, whatever reaches the enclosing function (#2741).
    pub(crate) fn closure_in_task(&mut self, n: &str) {
        let calls = self.calls_of(n);
        self.task_calls.extend(calls);
        let held = self.env.get(n).map(|b| b.body_once.clone());
        for sp in held.unwrap_or_default() {
            if let Some(k) = self.once_pending.iter().position(|p| p.span == sp) {
                let p = self.once_pending.remove(k);
                self.err("E714", p.span, e714_message(&p.cap));
            }
        }
    }

    /// E714 (R393): the initializer of a `Once` or `Lazy` passes on a capability other than
    /// `alloc` and does not declare `uses nondet`. In a task it is reported here; elsewhere it
    /// waits for the call graph (`report`).
    pub(crate) fn once_initializer(&mut self, c: &Call, name: &str) {
        let init = match name {
            "std.sync.once.get_or_init" => 1,
            "std.sync.lazy.Lazy" => 0,
            _ => return,
        };
        let Some(Arg::Value(_, Atom::Name(n, sp), _)) = c.args.get(init) else {
            return;
        };
        let Some(b) = self.env.get(n) else { return };
        if b.body_caps.iter().any(|(_, t)| t == "Nondet") {
            return;
        }
        let Some((cap, _)) = b.body_caps.iter().find(|(_, t)| t != "Alloc") else {
            return;
        };
        let (cap, sp) = (cap.clone(), *sp);
        if self.task_depth > 0 {
            self.err("E714", sp, e714_message(&cap));
        } else {
            self.once_pending.push(Pending {
                key: self.key.clone(),
                item: self.item.clone(),
                span: sp,
                cap,
            });
        }
    }
}

/// A closure body as an item, for `yan_core::path::walk`.
pub(crate) fn closure_item(c: &Closure) -> Item {
    Item {
        attrs: Vec::new(),
        kind: ItemKind::Test(Test {
            path: Vec::new(),
            body: c.body.clone(),
        }),
        span: Span::default(),
    }
}

fn e714_message(cap: &str) -> String {
    yan_diag::message("E714.once_lazy_initializer", &[("cap", cap)])
}

/// The held initializers whose function a task reaches.
pub(crate) fn report(
    graph: &Graph,
    pending: Vec<Pending>,
    file: &str,
    src: &str,
    diags: &mut Vec<Diagnostic>,
) {
    if pending.is_empty() {
        return;
    }
    let tasked = graph.in_tasks();
    for p in pending
        .into_iter()
        .filter(|p| tasked.contains(p.key.as_str()))
    {
        diags.push(error(
            file,
            src,
            &p.item,
            "E714",
            p.span,
            e714_message(&p.cap),
        ));
    }
}

#[cfg(test)]
mod tests {
    fn e714(body: &str) -> Vec<(u32, u32)> {
        let src = format!("module t\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(
            d.is_empty(),
            "{:?}",
            d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
        );
        super::super::check("t.yir", &src, &m.expect("parses"))
            .into_iter()
            .filter(|d| d.code == "E714")
            .map(|d| (d.span.line, d.span.col))
            .collect()
    }

    const INIT: &str = "fn init(cap io: Io) -> i64 {
    std.io.print(cap io, let \"init\")
    ret 1
}
fn leaf(cap io: Io, let o: Once[i64]) -> i64 {
    let f: Fn() -> i64 = fn []() -> i64 {
        let v: i64 = init(cap io)
        ret v
    }
    let r: i64 = std.sync.once.get_or_init[i64](let o, let f)
    ret r
}
fn mid(cap io: Io, let o: Once[i64]) -> i64 {
    let r: i64 = leaf(cap io, let o)
    ret r
}
";

    #[test]
    fn a_task_reaches_the_initializer_through_calls() {
        let src = format!(
            "{INIT}fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    par {{
        {{
            let a: i64 = mid(cap io, let o)
        }}
        {{
            std.io.print(cap io, let \"b\")
        }}
    }}
    ret ()
}}
"
        );
        assert_eq!(e714(&src), [(11, 60)]);
    }

    #[test]
    fn calls_outside_every_task_are_not_checked() {
        let src = format!(
            "{INIT}fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    let a: i64 = mid(cap io, let o)
    let b: i64 = mid(cap io, let o)
    ret ()
}}
"
        );
        assert_eq!(e714(&src), []);
    }

    #[test]
    fn a_closure_run_in_a_branch_or_passed_to_a_par_parameter_is_a_task() {
        let branch = format!(
            "{INIT}fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    let g: Fn() -> i64 = fn [let o]() -> i64 {{
        let r: i64 = mid(cap io, let o)
        ret r
    }}
    par {{
        {{
            let a: i64 = g()
        }}
        {{
            std.io.print(cap io, let \"b\")
        }}
    }}
    ret ()
}}
"
        );
        assert_eq!(e714(&branch), [(11, 60)]);
        let par_param = format!(
            "{INIT}fn twice(let f: par Fn() -> i64) -> i64 {{
    let a: i64 = f()
    ret a
}}
fn main(cap io: Io) -> Unit {{
    let o: Once[i64] = std.sync.once.Once[i64]()
    let g: Fn() -> i64 = fn [let o]() -> i64 {{
        let r: i64 = mid(cap io, let o)
        ret r
    }}
    let a: i64 = twice(let g)
    ret ()
}}
"
        );
        assert_eq!(e714(&par_param), [(11, 60)]);
    }

    /// An initializer written in the closure's own body, in a function no task reaches (#2741).
    #[test]
    fn an_initializer_in_a_closure_body_is_checked_where_the_closure_runs_in_a_task() {
        let init = "fn init(cap io: Io) -> i64 {
    std.io.print(cap io, let \"init\")
    ret 1
}
";
        let body = "    let o: Once[i64] = std.sync.once.Once[i64]()
    let g: Fn() -> i64 = fn [let o]() -> i64 {
        let f: Fn() -> i64 = fn []() -> i64 {
            let v: i64 = init(cap io)
            ret v
        }
        let r: i64 = std.sync.once.get_or_init[i64](let o, let f)
        ret r
    }
";
        let branch = format!(
            "{init}fn main(cap io: Io) -> Unit {{
{body}    par {{
        {{
            let a: i64 = g()
        }}
        {{
            std.io.print(cap io, let \"b\")
        }}
    }}
    ret ()
}}
"
        );
        assert_eq!(e714(&branch), [(13, 64)]);
        let par_param = format!(
            "{init}fn twice(let f: par Fn() -> i64) -> i64 {{
    let a: i64 = f()
    ret a
}}
fn main(cap io: Io) -> Unit {{
{body}    let h: Fn() -> i64 = g
    let a: i64 = twice(let h)
    let b: i64 = twice(let g)
    ret ()
}}
"
        );
        assert_eq!(e714(&par_param), [(17, 64)]);
        let sequential = format!(
            "{init}fn main(cap io: Io) -> Unit {{
{body}    let a: i64 = g()
    ret ()
}}
"
        );
        assert_eq!(e714(&sequential), []);
    }
}
