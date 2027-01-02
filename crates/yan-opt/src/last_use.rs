//! A call that copies a string it only borrows takes it where nothing reads the string later:
//! `std.text.bytes(let s)` becomes `std.text.into_bytes(sink s)` (R1700). Drop elaboration, which
//! runs next, then gives the string no drop.
//!
//! The string is a local that the same block binds to the result of a call, and the block says its
//! name nowhere else: so no view of it and no other path needs it. When a string is freed cannot
//! be told (R385).

use std::collections::HashMap;

use yan_core::ast::*;
use yan_core::bindings::children;
use yan_core::reads::names;

use crate::drops::rhs_mut;
use crate::joins::kids_mut;

const COPIES: [&str; 3] = ["std", "text", "bytes"];

pub(crate) fn module(m: &mut Module) {
    for it in &mut m.items {
        match &mut it.kind {
            ItemKind::Fn(f) | ItemKind::Inst(Inst { def: f, .. }) => func(f),
            ItemKind::Impl(i) => i.fns.iter_mut().for_each(func),
            ItemKind::Test(t) => block(&mut t.body),
            _ => {}
        }
    }
}

fn func(f: &mut FnDef) {
    f.body.iter_mut().for_each(block);
}

fn block(b: &mut Block) {
    let mut said = HashMap::new();
    b.stmts.iter().for_each(|s| count(s, &mut said));
    let once: Vec<Name> = (b.stmts.iter())
        .filter_map(|s| match &s.kind {
            StmtKind::Let {
                pat: Pat::Bind(n),
                rhs: Rhs::Call(_) | Rhs::Try(_) | Rhs::Propagate { .. },
                ..
            } if said.get(n) == Some(&1) => Some(n.clone()),
            _ => None,
        })
        .collect();
    for s in &mut b.stmts {
        if let Some(Rhs::Call(c)) = rhs_mut(&mut s.kind)
            && c.path == COPIES
            && let [Arg::Value(conv @ Conv::Let, Atom::Name(n, _), _)] = &mut c.args[..]
            && once.contains(n)
        {
            *conv = Conv::Sink;
            c.path[2] = "into_bytes".into();
        }
        kids_mut(&mut s.kind)
            .into_iter()
            .for_each(|(b, _)| block(b));
    }
}

/// How often `s` and the blocks in it say each name, beside where it is bound.
fn count(s: &Stmt, said: &mut HashMap<Name, usize>) {
    names(s, &mut |n| *said.entry(n.clone()).or_default() += 1);
    if let StmtKind::Assign { place, .. } = &s.kind {
        *said.entry(place.root.clone()).or_default() += 2;
    }
    children(s)
        .iter()
        .flat_map(|b| &b.stmts)
        .for_each(|s| count(s, said));
}

#[cfg(test)]
mod tests {
    fn after(body: &str) -> String {
        let src = format!(
            "module t\nfn f(let a: i64, let c: bool) -> i64 {{\n{body}    let n: i64 = std.encoding.len(let b)\n    ret n\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        yan_core::print(&crate::optimize("t.yir", &m.expect("a module")).expect("it optimizes"))
    }

    #[test]
    fn a_string_that_nothing_reads_later_is_taken() {
        let out = after(
            "    let s: Str = std.fmt.show[i64](let a)\n    let b: Bytes = std.text.bytes(let s)\n",
        );
        assert!(out.contains("std.text.into_bytes(sink s)"), "{out}");
        assert!(!out.contains("drop s"), "{out}");
    }

    #[test]
    fn a_string_with_another_use_is_copied() {
        for body in [
            "    let s: Str = std.fmt.show[i64](let a)\n    let b: Bytes = std.text.bytes(let s)\n    let k: i64 = std.text.len(let s)\n",
            "    let s: Str = std.fmt.show[i64](let a)\n    let v: StrView = std.text.view(let s)\n    let b: Bytes = std.text.bytes(let s)\n    let k: i64 = std.str_slices.len(let v)\n",
            "    let s: Str = std.fmt.show[i64](let a)\n    let b: Bytes = std.text.bytes(let s)\n    if c {\n        let k: i64 = std.text.len(let s)\n    }\n",
        ] {
            let out = after(body);
            assert!(!out.contains("into_bytes"), "{out}");
        }
    }
}
