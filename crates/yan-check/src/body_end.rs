//! A function, method or closure body leaves by `ret`, `fail` or `become`, or never: a path
//! that reaches the end of the body is E201 at the body's last statement, whatever its return
//! type (RFC 0220 D1). A generator's body and a test's end there, an exit that hands the `inout`
//! parameters back (R1528). The question is asked of the move analysis' own control-flow graph
//! ([`crate::flow`]), where a join point body that falls through goes on after the statement
//! that jumped to it (R764) and an `if` on a literal takes only its arm (D2).

use yan_core::ast::{Atom, Block, Literal};
use yan_diag::Span;
use yan_flow::Node;

use crate::Cx;

impl Cx<'_, '_> {
    /// The walk has reached the end of `body`, entered at `entry`, of a function named at
    /// `name`; `ends` when the body may end there, as a generator's or a test's does. That end
    /// is then an exit, which hands the `inout` parameters back (R1528).
    pub(crate) fn body_end(&mut self, entry: Node, body: &Block, name: Span, ends: bool) {
        if !self.flow.reaches_cur(entry) {
            return;
        }
        let at = body.stmts.last().map_or(name, |s| s.span);
        if ends {
            self.hand_back(at);
            return;
        }
        let ret = yan_core::type_text(&self.ret);
        let message = yan_diag::message("E201.falls_off", &[("ret", &ret)]);
        self.err("E201", at, message);
    }

    /// An `if` on `cond`: on a literal, the other arm is walked but no path enters it (D2).
    pub(crate) fn if_arms(&mut self, cond: &Atom, then: &Block, els: Option<&Block>) {
        let Atom::Lit(Literal::Bool(taken), _) = cond else {
            self.branches(std::iter::once(then).chain(els), els.is_none());
            return;
        };
        let live = self.flow.cur;
        let dead = self.flow.node();
        let mut ends = Vec::new();
        for (arm, enters) in [(Some(then), *taken), (els, !*taken)] {
            self.flow.cur = if enters { live } else { dead };
            if let Some(b) = arm {
                self.branches([b], false);
            }
            ends.push(self.flow.cur);
        }
        let join = self.flow.node();
        for n in ends {
            self.flow.edge(n, join);
        }
        self.flow.cur = join;
    }
}

#[cfg(test)]
mod tests {
    fn codes(body: &str) -> Vec<(String, u32, u32)> {
        let src = format!("module t\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        crate::check("t.yir", &src, &m.unwrap())
            .into_iter()
            .map(|d| (d.code, d.span.line, d.span.col))
            .collect()
    }

    fn e201(line: u32, col: u32) -> (String, u32, u32) {
        ("E201".into(), line, col)
    }

    /// D1: a `-> Unit` body, an `if` with no `else` and a closure body each reach their end.
    #[test]
    fn a_path_to_the_end_of_a_body_is_e201() {
        let src = "fn note(cap io: Io) -> Unit {
    std.io.print(cap io, let \"note\")
}
fn pick(let c: bool) -> i64 {
    if c {
        ret 1
    }
}
fn empty() -> Unit {
}
fn make() -> i64 {
    let f: Fn(let i64) -> i64 = fn [](let x: i64) -> i64 {
        let y: i64 = add_checked_i64(let x, let 1)
    }
    let r: i64 = f(let 2)
    ret r
}
";
        assert_eq!(
            codes(src),
            [e201(3, 5), e201(6, 5), e201(10, 4), e201(14, 9)]
        );
    }

    /// D1: a body whose every path exits passes, through `loop`, `match` and `unreachable`.
    #[test]
    fn a_body_every_path_of_which_exits_passes() {
        let src = "sum S { A, B { x: i64 } }
fn f(let s: S) -> i64 {
    match s {
        A => {
            ret 0
        }
        B { x: x } => {
            ret x
        }
    }
}
fn g(let n: i64) -> i64 {
    var i: i64 = 0
    loop 'l {
        let d: bool = ge_i64(let i, let n)
        if d {
            ret i
        }
        i = add_checked_i64(let i, let 1)
    }
}
fn h(let c: bool) -> i64 {
    if c {
        ret 1
    } else {
        unreachable
    }
}
";
        assert_eq!(codes(src), []);
    }

    /// D1: a generator's and a test's body end at their end; the generator hands its `inout`
    /// parameter back there (R1528).
    #[test]
    fn a_generator_end_is_an_exit() {
        let src = "fn eat(sink xs: List[i64]) -> i64 {
    let n: i64 = std.list.len[i64](let xs)
    ret n
}
gen drain(inout xs: List[i64]) -> i64 {
    let n: i64 = eat(sink xs)
    yield n
}
gen up(let n: i64) -> i64 {
    yield n
}
test t {
    assert true
}
";
        assert_eq!(codes(src), [("E401".into(), 8, 5)]);
    }

    /// D2: a join point body that falls through goes on after the statement that jumped to it,
    /// here a `ret`; jumped to by the last statement, it reaches the end.
    #[test]
    fn a_join_point_goes_on_after_the_jump() {
        let src = "fn f(cap io: Io) -> Unit {
    jp k() {
        std.io.print(cap io, let \"body\")
    }
    let c: bool = lt_i64(let 1, let 2)
    if c { jump k() } else { jump k() }
    ret ()
}
fn g(cap io: Io) -> Unit {
    jp k() {
        std.io.print(cap io, let \"body\")
    }
    jp m() {
        jump k()
    }
    let c: bool = lt_i64(let 1, let 2)
    if c { jump m() } else { jump k() }
    ret ()
}
fn h(cap io: Io) -> Unit {
    jp k() {
        std.io.print(cap io, let \"body\")
    }
    let c: bool = lt_i64(let 1, let 2)
    if c { jump k() } else { jump k() }
}
";
        assert_eq!(codes(src), [e201(26, 5)]);
    }

    /// D2: an `if` on a literal enters only the arm it selects, as elaboration's `loop` has it.
    #[test]
    fn an_if_on_a_literal_takes_one_arm() {
        let src = "fn f(let n: i64) -> i64 {
    var i: i64 = 0
    loop 'l {
        if true {
        } else {
            break 'l
        }
        let d: bool = ge_i64(let i, let n)
        if d {
            ret i
        }
        i = add_checked_i64(let i, let 1)
    }
}
fn g() -> i64 {
    if false {
        ret 1
    }
}
";
        assert_eq!(codes(src), [e201(17, 5)]);
    }
}
