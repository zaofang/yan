//! Node paths (RFC 0034 D1): the one walk over an item that elaboration and `raise` share, so the
//! writer and the reader of a trivia mark cannot disagree about where a node is.
//!
//! Child indices: parameter k is `[0, k]`, contract k `[1, k]`, body statement s `[2, s]` and, for
//! the b-th nested block of a statement, `[2, s, b, s']`. The call of a statement is its path plus
//! `0`, argument k of a call is the call's path plus `k`. A literal atom is the path of its
//! parent (an argument, a constructor's field or a tuple's element, or the statement for a
//! right-hand side or for the value of a `ret`, `fail`, `yield` or `break`) plus `0`. For an
//! `impl`, function f is walked under the prefix `[3, f]`. Field k of a named constructor, and
//! element k of a tuple, is its statement's path plus `0, k`. A closure's statement s is its
//! statement's path plus `0, s`. The pattern of arm i of a `match` with n arms is the statement's
//! path plus `n + i` ([`arm_pattern`]), and child k of a pattern (field k of a constructor
//! pattern, element k of a tuple, or-pattern or slice) is the pattern's path plus `k`.

use crate::ast::*;
use yan_diag::Span;

#[derive(Clone, Copy, Debug)]
pub enum Node<'a> {
    Item(&'a Item),
    Param(&'a Param),
    Contract(&'a Contract),
    Stmt(&'a Stmt),
    Call(&'a Call),
    Arg(&'a Arg),
    /// A literal atom, with the span of the atom.
    Literal(&'a Literal, Span),
    /// Field `k` of a named constructor, or element `k` of a tuple.
    Field(&'a Ctor, usize),
    /// A pattern of a `match` arm, or a pattern inside one.
    Pat(&'a Pat),
}

/// The first clause position of each loop of `body` with an `invariant` or `decreases`, keyed by
/// the address of its statement, counted from `first` in source order (R1457): a loop's
/// invariants, then its `decreases`. A closure numbers its own loops.
pub fn loop_clauses(body: &Block, first: u32) -> std::collections::HashMap<*const Stmt, u32> {
    fn go(b: &Block, next: &mut u32, out: &mut std::collections::HashMap<*const Stmt, u32>) {
        for st in &b.stmts {
            match &st.kind {
                StmtKind::Loop {
                    invariants,
                    decreases,
                    body,
                    ..
                } => {
                    if !invariants.is_empty() || !decreases.is_empty() {
                        out.insert(std::ptr::from_ref(st), *next);
                        *next += invariants.len() as u32 + u32::from(!decreases.is_empty());
                    }
                    go(body, next, out);
                }
                StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                    go(then, next, out);
                    if let Some(e) = els {
                        go(e, next, out);
                    }
                }
                StmtKind::Match { arms, .. } => arms.iter().for_each(|(_, b)| go(b, next, out)),
                StmtKind::Jp { body, .. }
                | StmtKind::With { body, .. }
                | StmtKind::Deadline { body, .. }
                | StmtKind::ComptimeFor { body, .. }
                | StmtKind::Unsafe(body) => go(body, next, out),
                StmtKind::Par { blocks, .. } => blocks.iter().for_each(|b| go(b, next, out)),
                _ => {}
            }
        }
    }
    let mut out = std::collections::HashMap::new();
    go(body, &mut { first }, &mut out);
    out
}

/// The child index, under its `match` statement, of the pattern of arm `i` of `n`: after the
/// arms' blocks, which are the statement's children `0` to `n - 1`.
pub fn arm_pattern(n: usize, i: usize) -> u32 {
    (n + i) as u32
}

/// Calls `f` with the path and node of every markable node of `item`, parents first.
pub fn walk<'a>(item: &'a Item, f: &mut impl FnMut(&[u32], Node<'a>)) {
    let mut w = Walker {
        path: Vec::new(),
        f,
    };
    w.visit(Node::Item(item));
    match &item.kind {
        ItemKind::Fn(d) | ItemKind::Gen(d) => w.func(d),
        ItemKind::Inst(i) => w.func(&i.def),
        ItemKind::Test(t) => w.block(2, &t.body),
        ItemKind::Impl(i) => w.methods(&i.fns),
        // A trait's methods with their default bodies (RFC 0115 D1), as an impl's.
        ItemKind::Trait(t) => w.methods(&t.sigs),
        _ => {}
    }
}

/// [`walk`] over the nodes of the body `b`, with the paths they have in a function.
pub fn walk_body<'a>(b: &'a Block, f: &mut impl FnMut(&[u32], Node<'a>)) {
    let mut w = Walker {
        path: Vec::new(),
        f,
    };
    w.block(2, b);
}

/// Calls `f` with each call of the bodies of `item`, in order.
pub fn calls_mut(item: &mut Item, f: &mut impl FnMut(&mut Call)) {
    let mut func = |d: &mut FnDef| {
        if let Some(b) = &mut d.body {
            block_calls(b, f);
        }
    };
    match &mut item.kind {
        ItemKind::Fn(d) | ItemKind::Gen(d) => func(d),
        ItemKind::Inst(i) => func(&mut i.def),
        ItemKind::Impl(i) => i.fns.iter_mut().for_each(func),
        ItemKind::Trait(t) => t.sigs.iter_mut().for_each(func),
        ItemKind::Test(t) => block_calls(&mut t.body, f),
        _ => {}
    }
}

fn block_calls(b: &mut Block, f: &mut impl FnMut(&mut Call)) {
    for s in &mut b.stmts {
        match &mut s.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                match rhs {
                    Rhs::Call(c) | Rhs::Propagate { call: c, .. } | Rhs::Try(c) => f(c),
                    Rhs::Closure(c) => block_calls(&mut c.body, f),
                    _ => {}
                }
            }
            StmtKind::Become(c) => f(c),
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                block_calls(then, f);
                if let Some(e) = els {
                    block_calls(e, f);
                }
            }
            StmtKind::Match { arms, .. } => {
                for (_, b) in arms {
                    block_calls(b, f);
                }
            }
            StmtKind::Loop { body, .. }
            | StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Unsafe(body) => block_calls(body, f),
            StmtKind::Par { blocks, .. } => {
                for b in blocks {
                    block_calls(b, f);
                }
            }
            _ => {}
        }
    }
}

struct Walker<'f, F> {
    path: Vec<u32>,
    f: &'f mut F,
}

impl<'a, F: FnMut(&[u32], Node<'a>)> Walker<'_, F> {
    fn visit(&mut self, n: Node<'a>) {
        (self.f)(&self.path, n);
    }

    fn child(&mut self, k: usize, g: impl FnOnce(&mut Self)) {
        self.path.push(k as u32);
        g(self);
        self.path.pop();
    }

    /// Method `k` of an impl or a trait at `[3, k]`.
    fn methods(&mut self, fns: &'a [FnDef]) {
        for (k, d) in fns.iter().enumerate() {
            self.path.extend([3, k as u32]);
            self.func(d);
            self.path.truncate(self.path.len() - 2);
        }
    }

    fn func(&mut self, d: &'a FnDef) {
        for (k, p) in d.params.iter().enumerate() {
            self.path.extend([0, k as u32]);
            self.visit(Node::Param(p));
            self.path.truncate(self.path.len() - 2);
        }
        for (k, c) in d.contracts.iter().enumerate() {
            self.path.extend([1, k as u32]);
            self.visit(Node::Contract(c));
            self.path.truncate(self.path.len() - 2);
        }
        if let Some(b) = &d.body {
            self.block(2, b);
        }
    }

    /// The statements of `b` at `[.., head, s]`.
    fn block(&mut self, head: u32, b: &'a Block) {
        self.path.push(head);
        self.stmts(b);
        self.path.pop();
    }

    fn stmts(&mut self, b: &'a Block) {
        for (s, st) in b.stmts.iter().enumerate() {
            self.child(s, |w| w.stmt(st));
        }
    }

    /// The b-th nested block of the current statement.
    fn nested(&mut self, b: usize, blk: &'a Block) {
        self.child(b, |w| w.stmts(blk));
    }

    fn stmt(&mut self, st: &'a Stmt) {
        self.visit(Node::Stmt(st));
        match &st.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                self.rhs(rhs)
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                self.nested(0, then);
                if let Some(e) = els {
                    self.nested(1, e);
                }
            }
            StmtKind::Match { arms, .. } => {
                for (i, (p, _)) in arms.iter().enumerate() {
                    self.path.push(arm_pattern(arms.len(), i));
                    self.pat(p);
                    self.path.pop();
                }
                for (i, (_, b)) in arms.iter().enumerate() {
                    self.nested(i, b);
                }
            }
            StmtKind::Loop { body, .. }
            | StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Unsafe(body) => self.nested(0, body),
            StmtKind::Par { blocks, .. } => {
                for (i, b) in blocks.iter().enumerate() {
                    self.nested(i, b);
                }
            }
            StmtKind::Become(c) => self.call(c),
            StmtKind::Ret(a)
            | StmtKind::Fail(a)
            | StmtKind::Yield(a)
            | StmtKind::Break { value: Some(a), .. } => self.literal(a),
            _ => {}
        }
    }

    /// Pattern `p` at the current path, then its children.
    fn pat(&mut self, p: &'a Pat) {
        self.visit(Node::Pat(p));
        let kids: Vec<&Pat> = match p {
            Pat::Ctor {
                fields: Some((fs, _)),
                ..
            } => fs.iter().map(|(_, q)| q).collect(),
            Pat::Tuple(ps) | Pat::Or(ps) | Pat::Slice { elems: ps, .. } => ps.iter().collect(),
            _ => Vec::new(),
        };
        for (k, q) in kids.into_iter().enumerate() {
            self.child(k, |w| w.pat(q));
        }
    }

    fn rhs(&mut self, rhs: &'a Rhs) {
        match rhs {
            Rhs::Atom(Atom::Lit(l, sp)) => self.child(0, |w| w.visit(Node::Literal(l, *sp))),
            Rhs::Call(c) | Rhs::Propagate { call: c, .. } | Rhs::Try(c) => self.call(c),
            // A tuple's elements are its fields, so the marks of an atom join them too (#2836).
            Rhs::Ctor(c) => self.child(0, |w| {
                let n = match c {
                    Ctor::Named { fields, .. } => fields.len(),
                    Ctor::Tuple(xs) => xs.len(),
                };
                for k in 0..n {
                    w.child(k, |w| {
                        w.visit(Node::Field(c, k));
                        w.literal(c.atom(k));
                    });
                }
            }),
            Rhs::Closure(c) => self.child(0, |w| w.stmts(&c.body)),
            _ => {}
        }
    }

    /// Atom `a`, when it is a literal, as child 0 of the current node.
    fn literal(&mut self, a: &'a Atom) {
        if let Atom::Lit(l, sp) = a {
            self.child(0, |w| w.visit(Node::Literal(l, *sp)));
        }
    }

    fn call(&mut self, c: &'a Call) {
        self.child(0, |w| {
            w.visit(Node::Call(c));
            for (k, a) in c.args.iter().enumerate() {
                w.child(k, |w| {
                    w.visit(Node::Arg(a));
                    if let Arg::Value(_, Atom::Lit(l, sp), _) = a {
                        w.child(0, |w| w.visit(Node::Literal(l, *sp)));
                    }
                });
            }
        });
    }
}

#[cfg(test)]
mod selftest {
    use super::*;

    const SRC: &str = r#"module m

fn f(let a: i64, let b: i64) -> i64
    requires lt_i64(let a, let 10)
{
    let x: i64 = add_checked_i64(let a, let 1)
    let t: bool = true
    if t {
        let y: i64 = add_checked_i64(let x, let b)
        ret y
    } else {
        ret x
    }
}
"#;

    fn paths(src: &str) -> Vec<(Vec<u32>, &'static str)> {
        let m = crate::parse("m.yir", src).0.expect("parses");
        let mut out = Vec::new();
        walk(&m.items[0], &mut |p, n| {
            let k = match n {
                Node::Item(_) => "item",
                Node::Param(_) => "param",
                Node::Contract(_) => "contract",
                Node::Stmt(_) => "stmt",
                Node::Call(_) => "call",
                Node::Arg(_) => "arg",
                Node::Literal(..) => "lit",
                Node::Field(..) => "field",
                Node::Pat(_) => "pat",
            };
            out.push((p.to_vec(), k));
        });
        out
    }

    #[test]
    fn paths_of_each_statement_kind() {
        let got = paths(SRC);
        let has = |p: &[u32], k: &str| got.iter().any(|(q, j)| q == p && *j == k);
        assert!(has(&[], "item"));
        assert!(has(&[0, 1], "param"));
        assert!(has(&[1, 0], "contract"));
        assert!(has(&[2, 0], "stmt"));
        assert!(has(&[2, 0, 0], "call"));
        assert!(has(&[2, 0, 0, 1], "arg"));
        assert!(has(&[2, 0, 0, 1, 0], "lit"));
        assert!(has(&[2, 1, 0], "lit"));
        assert!(has(&[2, 2], "stmt"));
        assert!(has(&[2, 2, 0, 0], "stmt"));
        assert!(has(&[2, 2, 0, 0, 0], "call"));
        assert!(has(&[2, 2, 1, 0], "stmt"));
    }

    const CTORS: &str = r#"module m

fn f(let a: i64) -> i64 {
    let p: P = P { x: 16, y: a }
    let t: Tuple(i64, i64) = (a, 32)
    ret 64
}

record P { x: i64, y: i64 }
"#;

    #[test]
    fn a_literal_field_element_or_returned_value_is_a_literal_node() {
        let got = paths(CTORS);
        let lits: Vec<&[u32]> = got
            .iter()
            .filter(|(_, k)| *k == "lit")
            .map(|(p, _)| p.as_slice())
            .collect();
        assert_eq!(
            lits,
            [&[2, 0, 0, 0, 0][..], &[2, 1, 0, 1, 0][..], &[2, 2, 0][..]]
        );
        assert!(got.iter().any(|(p, k)| p == &[2, 0, 0, 1] && *k == "field"));
        assert!(got.iter().any(|(p, k)| p == &[2, 1, 0, 0] && *k == "field"));
    }

    const MATCH: &str = r#"module m

fn f(let p: P, let q: P) -> i64 {
    match p {
        P { y: a, x: b } => {
            match q {
                P { x: c, y: _ } => { ret c }
            }
        }
    }
}

record P { x: i64, y: i64 }
"#;

    #[test]
    fn match_patterns_follow_the_arms() {
        let got = paths(MATCH);
        let item = got.iter().filter(|(p, _)| p.len() <= 1).count();
        let at = |k: &str| -> Vec<Vec<u32>> {
            got.iter()
                .filter(|(_, j)| *j == k)
                .map(|(p, _)| p.clone())
                .collect()
        };
        assert_eq!(item, 1);
        // One arm: its block is child 0 and its pattern child `1 + 0`; fields below the pattern.
        assert_eq!(
            at("pat"),
            vec![
                vec![2, 0, 1],
                vec![2, 0, 1, 0],
                vec![2, 0, 1, 1],
                vec![2, 0, 0, 0, 1],
                vec![2, 0, 0, 0, 1, 0],
                vec![2, 0, 0, 0, 1, 1],
            ]
        );
        assert!(at("stmt").contains(&vec![2, 0, 0, 0]));
        assert!(at("stmt").contains(&vec![2, 0, 0, 0, 0, 0]));
        let mut seen = std::collections::HashSet::new();
        assert!(got.iter().all(|e| seen.insert(e.0.clone())));
    }

    #[test]
    fn paths_are_unique() {
        let got = paths(SRC);
        let mut seen = std::collections::HashSet::new();
        assert!(got.iter().all(|e| seen.insert(e.clone())));
    }
}
