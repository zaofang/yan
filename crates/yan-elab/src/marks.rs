//! Spelling marks (RFC 0034 D1, D4). Lowering knows a node by its HIR span and kind, not yet by its
//! final path, because later passes rewrite statements. It records a [`Pending`] mark, and
//! [`place`] moves each one, once the item is built, to the first node in walk order with that
//! span and kind. The span is only this join key inside one elaboration; it is never stored.

use yan_core::ast::{Arg, Atom, Ctor, Item, ItemKind};
use yan_core::path::{Node, walk};
use yan_diag::Span;
use yan_surface::{Inserted, Mark, Trivia, TriviaTable};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The item itself, joined by its span.
    Item,
    Stmt,
    /// Parameter `k` of the item, or of a method, joined by the method's name span (#2808).
    Param(usize),
    /// An `assert` statement.
    Assert,
    Call,
    /// A name atom that was `out`, joined by the span of the atom.
    Out,
    Arg,
    /// Field `k` of a constructor, joined by the span of its atom.
    Field(usize),
    /// A literal, joined by its span.
    Lit,
    /// The value of a call argument or a constructor field, joined by the span of its atom.
    Value,
    /// A pattern of a `match`, joined by the span of the `match` statement. It holds the
    /// pattern's path below the statement, from [`yan_core::path::arm_pattern`] on (#2807).
    Pat(Vec<u32>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Pending {
    pub span: Span,
    pub kind: Kind,
    /// For an argument, the span of its call: a helper call elaboration builds around the same
    /// expression can reuse the argument's span.
    pub call: Option<Span>,
    pub mark: Mark,
}

/// The pending marks of `item`'s elaboration written into `table` under `key`. Returns the
/// marks no node claimed.
pub fn place(
    key: &str,
    item: &Item,
    pending: &[Pending],
    lits: &[(Span, String)],
    origins: &[(Span, Inserted)],
    table: &mut TriviaTable,
) -> Vec<Pending> {
    let mut claimed = vec![false; pending.len()];
    let mut lit_claimed = vec![false; lits.len()];
    let mut origin_claimed = vec![false; origins.len()];
    let mut call = None;
    let mut callee = String::new();
    let mut assign = false;
    // The span and path of the `match` statement whose patterns the walk is in.
    let mut matched: Option<(Span, usize)> = None;
    walk(item, &mut |path, node| {
        let mut cands = Vec::new();
        match node {
            Node::Stmt(s) if matches!(s.kind, yan_core::ast::StmtKind::Assert(_)) => {
                cands.push((Kind::Assert, s.span))
            }
            Node::Stmt(s) => {
                assign = matches!(s.kind, yan_core::ast::StmtKind::Assign { .. });
                if matches!(s.kind, yan_core::ast::StmtKind::Match { .. }) {
                    matched = Some((s.span, path.len()));
                }
                // A copy `copy_out` inserted joins the statement whose right side it is.
                if let yan_core::ast::StmtKind::Let { rhs, .. }
                | yan_core::ast::StmtKind::Assign { rhs, .. } = &s.kind
                    && matches!(rhs, yan_core::ast::Rhs::Copy(_))
                    && let Some(i) = (0..origins.len())
                        .find(|&i| !origin_claimed[i] && origins[i] == (s.span, Inserted::Copy))
                {
                    origin_claimed[i] = true;
                    table.add(key, path.to_vec(), Trivia::Origin(Inserted::Copy));
                }
                cands.push((Kind::Stmt, s.span))
            }
            // A method's parameter, at `[3, f, 0, k]`, is joined by the method's name.
            Node::Param(_) => cands.push(match (&item.kind, path) {
                (ItemKind::Impl(yan_core::ast::Impl { fns, .. }), [3, f, 0, k])
                | (ItemKind::Trait(yan_core::ast::Trait { sigs: fns, .. }), [3, f, 0, k]) => {
                    (Kind::Param(*k as usize), fns[*f as usize].name_span)
                }
                _ => (Kind::Param(path[1] as usize), item.span),
            }),
            Node::Field(Ctor::Named { fields, .. }, k) => {
                let (Atom::Name(_, sp) | Atom::Lit(_, sp)) = &fields[k].1;
                cands.push((Kind::Field(k), *sp));
                cands.push((Kind::Value, *sp));
                if matches!(fields[k].1, Atom::Name(..)) {
                    cands.push((Kind::Out, *sp));
                }
            }
            Node::Literal(_, span) => {
                if let Some(i) = (0..lits.len()).find(|&i| !lit_claimed[i] && lits[i].0 == span) {
                    lit_claimed[i] = true;
                    table.add(key, path.to_vec(), Trivia::Literal(lits[i].1.clone()));
                }
                cands.push((Kind::Lit, span));
            }
            Node::Field(..) => return,
            // A match's patterns are walked right after the statement, before its arms.
            Node::Pat(_) => match matched {
                Some((span, depth)) if path.len() > depth => {
                    cands.push((Kind::Pat(path[depth..].to_vec()), span))
                }
                _ => return,
            },
            Node::Item(i) => cands.push((Kind::Item, i.span)),
            Node::Call(c) => {
                call = Some(c.span);
                callee = c.path.join(".");
                // A conversion joins only a conversion call: the call that computes its operand
                // can share its span, as `count(b)` does in `io.print(count(b))`.
                if let Some(i) = (0..origins.len()).find(|&i| {
                    !origin_claimed[i]
                        && origins[i].0 == c.span
                        && origins[i].1 != Inserted::Copy
                        && (origins[i].1 != Inserted::Conversion || is_conversion(&c.path))
                }) {
                    origin_claimed[i] = true;
                    table.add(key, path.to_vec(), Trivia::Origin(origins[i].1));
                }
                cands.push((Kind::Call, c.span))
            }
            Node::Arg(a) => {
                let (Arg::Value(_, _, s) | Arg::Cap(_, s)) = a;
                cands.push((Kind::Arg, *s));
                if let Arg::Value(_, x, _) = a {
                    cands.push((Kind::Value, x.span()));
                }
                if let Arg::Value(_, Atom::Name(_, sp), _) = a {
                    cands.push((Kind::Out, *sp));
                }
            }
            _ => return,
        };
        // A call lowered twice leaves two nodes with one span and the same marks: each node
        // takes one copy of a mark, so the later copy reaches the later node.
        let mut here: Vec<&Mark> = Vec::new();
        for (kind, span) in cands {
            for (i, p) in pending.iter().enumerate() {
                if !claimed[i]
                    && p.kind == kind
                    && p.span == span
                    && (kind != Kind::Arg || p.call == call)
                    && !here.contains(&&p.mark)
                    && (!matches!(p.mark, Mark::Operator | Mark::Prelude)
                        || kind != Kind::Call
                        || is_pow(&callee)
                        || callee == "std.iter.ops.sum")
                    // The schema mark is for the call that takes the schema, not the `env.args()` before it.
                    && (!matches!(p.mark, Mark::Schema(_))
                        || kind != Kind::Call
                        || callee == "std.cli.parse_args")
                    // A codec call's mark is for the codec call, not one computing its operand.
                    && (!matches!(p.mark, Mark::WireCall { .. })
                        || kind != Kind::Call
                        || matches!(
                            callee.as_str(),
                            "std.json.parse" | "std.json.dump" | "std.csv.parse" | "std.csv.dump"
                        ))
                    // The collect call shares its span with the iterator expression it wraps.
                    && (p.mark != Mark::Lenient("N37".into())
                        || kind != Kind::Call
                        || callee == "std.iter.ops.collect")
                    // An expanded assignment's mark is for the assignment, not a statement
                    // before it that computes part of its right side.
                    && (p.mark != Mark::Expanded || kind != Kind::Stmt || assign)
                    // A byte string's list is built by calls that share the literal's span.
                    && (p.mark != Mark::ByteString
                        || kind != Kind::Call
                        || callee == "std.encoding.from_list")
                    // An alias names the method call, not the lifted `regex.compile` beside it.
                    && (!matches!(p.mark, Mark::Alias(_))
                        || kind != Kind::Call
                        || callee != "std.regex.compile")
                    // The lifted `regex.compile` shares its span with the method call it feeds.
                    && (!(p.mark == Mark::Lenient("N35".into())
                        || matches!(p.mark, Mark::FlagsKeyword | Mark::FlagsPositional))
                        || kind != Kind::Call
                        || (callee.starts_with("std.regex.") && callee != "std.regex.compile"))
                {
                    claimed[i] = true;
                    here.push(&p.mark);
                    table.add(key, path.to_vec(), Trivia::Mark(p.mark.clone()));
                }
            }
        }
    });
    pending
        .iter()
        .zip(claimed)
        .filter(|(_, c)| !c)
        .map(|(p, _)| p.clone())
        .collect()
}

/// A callee that elaboration inserts as a conversion: `float(n)` and `bigint(n)` of an `int`, the
/// `.iter()` of a collection passed as an `iter` argument, and the `show` of a value `print` takes.
fn is_conversion(path: &[String]) -> bool {
    matches!(
        path.join(".").as_str(),
        "std.prelude.float" | "std.prelude.bigint" | "std.fmt.show"
    ) || path.last().is_some_and(|f| f == "iter")
}

/// A callee that `**` or a `str` `+` lowers to.
fn is_pow(callee: &str) -> bool {
    matches!(
        callee,
        "int_pow" | "bigint_pow" | "std.math.pow" | "std.math.pown" | "std.text.concat"
    )
}

#[cfg(test)]
mod selftest {
    use super::*;

    const SRC: &str = "module m\n\nfn f(let a: i64) -> i64 {\n    let x: i64 = add_checked_i64(let a, let 1)\n    ret x\n}\n";

    #[test]
    fn marks_sharing_a_span_and_kind_land_on_the_first_node() {
        let m = yan_core::parse("m.yir", SRC).0.expect("parses");
        let item = &m.items[0];
        let mut call_span = None;
        walk(item, &mut |_, n| {
            if let Node::Call(c) = n {
                call_span = Some(c.span);
            }
        });
        // A statement and its call may share a span; kinds keep them apart.
        let span = call_span.unwrap();
        let pending = [
            Pending {
                span,
                kind: Kind::Call,
                call: None,
                mark: Mark::Method,
            },
            Pending {
                span,
                kind: Kind::Call,
                call: None,
                mark: Mark::Function,
            },
            Pending {
                span,
                kind: Kind::Stmt,
                call: None,
                mark: Mark::Annotated,
            },
        ];
        let mut t = TriviaTable::default();
        let left = place("h", item, &pending, &[], &[], &mut t);
        let at = t.at("h", &[2, 0, 0]);
        // Both call marks share a span and kind, so both land on the first such node.
        assert_eq!(at.len(), 2);
        assert!(left.len() <= 1);
    }

    #[test]
    fn unclaimed_marks_are_returned() {
        let m = yan_core::parse("m.yir", SRC).0.expect("parses");
        let pending = [Pending {
            span: Span::default(),
            kind: Kind::Arg,
            call: None,
            mark: Mark::Keyword,
        }];
        let mut t = TriviaTable::default();
        assert_eq!(place("h", &m.items[0], &pending, &[], &[], &mut t).len(), 1);
        assert_eq!(t.entries().count(), 0);
    }
}
