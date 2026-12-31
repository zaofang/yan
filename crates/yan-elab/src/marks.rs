//! Spelling marks (RFC 0034 D1, D4). Lowering knows a node by its HIR span and kind, not yet by its
//! final path, because later passes rewrite statements. It records a [`Pending`] mark, and
//! [`place`] moves each one, once the item is built, to the first node in walk order with that
//! span and kind. The span is only this join key inside one elaboration; it is never stored.

use std::collections::{HashMap, HashSet};

use yan_core::ast::{Arg, Atom, Ctor, Item, ItemKind};
use yan_core::path::{Node, walk};
use yan_diag::Span;
use yan_surface::{Inserted, Mark, Trivia, TriviaTable, Unplaced};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    /// The item itself, joined by its span.
    Item,
    Stmt,
    /// Parameter `k` of the item, or of a method, joined by the method's name span (#2808).
    Param(usize),
    /// An `assert` statement.
    Assert,
    Call,
    Arg,
    /// Field `k` of a constructor, joined by the span of its atom.
    Field(usize),
    /// A literal, joined by its span.
    Lit,
    /// The value of a call argument or a constructor field, joined by the span of its atom.
    Value,
    /// The right side of a `let` or an assignment, joined by the right side's span (#2808).
    Rhs,
    /// A nullary variant's name, which elaboration can make a `let`'s right side, an atom an
    /// argument or a field takes, or both: the first node of each of [`Kind::Rhs`] and
    /// [`Kind::Value`] takes the mark, and it is placed when either does (#2836).
    RhsOrValue,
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

/// The pending marks, literals and origins of one elaboration, each found by its span. A node looks
/// up only the entries that share its span, so placing a module's marks is linear in its size, not
/// in its size times its marks (#2422).
pub struct Placer<'a> {
    pending: &'a [Pending],
    lits: &'a [(Span, String)],
    origins: &'a [(Span, Inserted)],
    marks_at: HashMap<Span, Vec<usize>>,
    lits_at: HashMap<Span, Vec<usize>>,
    origins_at: HashMap<Span, Vec<usize>>,
}

/// Which pending marks and literal spellings some item's node claimed, one flag each, in the
/// order [`Placer`] holds them.
pub struct Placed {
    marks: Vec<bool>,
    lits: Vec<bool>,
}

/// The indexes of `spans` by span, each list in index order.
fn by_span(spans: impl Iterator<Item = Span>) -> HashMap<Span, Vec<usize>> {
    let mut at: HashMap<Span, Vec<usize>> = HashMap::new();
    for (i, s) in spans.enumerate() {
        at.entry(s).or_default().push(i);
    }
    at
}

impl<'a> Placer<'a> {
    pub fn new(
        pending: &'a [Pending],
        lits: &'a [(Span, String)],
        origins: &'a [(Span, Inserted)],
    ) -> Self {
        Placer {
            pending,
            lits,
            origins,
            marks_at: by_span(pending.iter().map(|p| p.span)),
            lits_at: by_span(lits.iter().map(|l| l.0)),
            origins_at: by_span(origins.iter().map(|o| o.0)),
        }
    }

    /// Nothing placed yet.
    pub fn placed(&self) -> Placed {
        Placed {
            marks: vec![false; self.pending.len()],
            lits: vec![false; self.lits.len()],
        }
    }

    /// Record in `table` each pending mark and literal spelling no item's node claimed (#2836,
    /// law 13): `placed` is what [`Placer::place`] set over every item, and `items` holds each
    /// item's key and span. An entry is put under the last item that starts at or before it, so
    /// `yan view --strict` names both.
    pub fn unplaced(&self, placed: &Placed, items: &[(String, Span)], table: &mut TriviaTable) {
        let start = |s: Span| (s.line, s.col);
        let item = |at: Span| {
            items
                .iter()
                .filter(|(_, s)| start(*s) <= start(at))
                .max_by_key(|(_, s)| start(*s))
                .map_or_else(String::new, |(k, _)| k.clone())
        };
        let text = |s: Span| format!("{}:{}-{}:{}", s.line, s.col, s.end_line, s.end_col);
        let marks = self.pending.iter().zip(&placed.marks).filter(|(_, p)| !**p);
        for (p, _) in marks {
            table.add_unplaced(Unplaced {
                item: item(p.span),
                trivia: Trivia::Mark(p.mark.clone()),
                kind: format!("{:?}", p.kind),
                at: text(p.span),
            });
        }
        let lits = self.lits.iter().zip(&placed.lits).filter(|(_, p)| !**p);
        for ((span, spelling), _) in lits {
            table.add_unplaced(Unplaced {
                item: item(*span),
                trivia: Trivia::Literal(spelling.clone()),
                kind: format!("{:?}", Kind::Lit),
                at: text(*span),
            });
        }
    }

    /// Write the pending marks of `item`'s elaboration into `table` under `key`. `copied` holds
    /// the spans of the copies `copy_out` inserted into `item`, origins after the module's own.
    /// Each mark and literal spelling a node of `item` claims is set in `placed`.
    pub fn place(
        &self,
        key: &str,
        item: &Item,
        copied: &[Span],
        table: &mut TriviaTable,
        placed: &mut Placed,
    ) {
        let Placer {
            pending,
            lits,
            origins,
            ..
        } = *self;
        let none = Vec::new();
        let marks_at = |s: &Span| self.marks_at.get(s).unwrap_or(&none);
        let lits_at = |s: &Span| self.lits_at.get(s).unwrap_or(&none);
        let origins_at = |s: &Span| self.origins_at.get(s).unwrap_or(&none);
        // A mark is claimed once for each kind of node it joins.
        let mut claimed: HashSet<(usize, Kind)> = HashSet::new();
        let mut lit_claimed: HashSet<usize> = HashSet::new();
        let mut origin_claimed: HashSet<usize> = HashSet::new();
        let mut copy_claimed = vec![false; copied.len()];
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
                    // A copy elaboration inserted for a written name is recorded at the
                    // statement or at its right side.
                    if let yan_core::ast::StmtKind::Let { rhs, rhs_span, .. }
                    | yan_core::ast::StmtKind::Assign { rhs, rhs_span, .. } = &s.kind
                        && matches!(rhs, yan_core::ast::Rhs::Copy(_))
                    {
                        let own = [s.span, *rhs_span].iter().find_map(|sp| {
                            origins_at(sp).iter().copied().find(|&i| {
                                !origin_claimed.contains(&i) && origins[i].1 == Inserted::Copy
                            })
                        });
                        let found = match own {
                            Some(i) => origin_claimed.insert(i),
                            None => (0..copied.len())
                                .find(|&j| !copy_claimed[j] && copied[j] == s.span)
                                .map(|j| copy_claimed[j] = true)
                                .is_some(),
                        };
                        if found {
                            table.add(key, path.to_vec(), Trivia::Origin(Inserted::Copy));
                        }
                    }
                    if let yan_core::ast::StmtKind::Let { rhs_span, .. }
                    | yan_core::ast::StmtKind::Assign { rhs_span, .. } = &s.kind
                    {
                        cands.push((Kind::Rhs, *rhs_span));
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
                }
                Node::Literal(_, span) => {
                    let free = |i: &&usize| !lit_claimed.contains(*i);
                    if let Some(&i) = lits_at(&span).iter().find(free) {
                        // Of equal spellings, one no item took yet, as for marks below.
                        let i = lits_at(&span)
                            .iter()
                            .copied()
                            .find(|&j| {
                                placed.lits[i] && !placed.lits[j] && lits[j] == lits[i] && free(&&j)
                            })
                            .unwrap_or(i);
                        lit_claimed.insert(i);
                        placed.lits[i] = true;
                        table.add(key, path.to_vec(), Trivia::Literal(lits[i].1.clone()));
                    }
                    cands.push((Kind::Lit, span));
                }
                // A tuple's element takes the marks of the value it is.
                Node::Field(c @ Ctor::Tuple(_), k) => {
                    let (Atom::Name(_, sp) | Atom::Lit(_, sp)) = c.atom(k);
                    cands.push((Kind::Value, *sp));
                }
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
                    if let Some(&i) = origins_at(&c.span).iter().find(|&&i| {
                        !origin_claimed.contains(&i)
                            && origins[i].1 != Inserted::Copy
                            && (origins[i].1 != Inserted::Conversion || is_conversion(&c.path))
                    }) {
                        origin_claimed.insert(i);
                        table.add(key, path.to_vec(), Trivia::Origin(origins[i].1));
                    }
                    cands.push((Kind::Call, c.span))
                }
                // An argument mark is for an argument the source wrote, a value or a place, the
                // ones raise reads it on. A capability argument is inserted and takes its call's
                // span, which a helper call around a written argument can share, as the
                // `time.monotonic()` of `with timeout(60 * s)` does (#2860).
                Node::Arg(Arg::Cap(..)) => return,
                Node::Arg(Arg::Value(_, x, s)) => {
                    cands.push((Kind::Arg, *s));
                    cands.push((Kind::Value, x.span()));
                }
                Node::Arg(Arg::Place(_, s)) => cands.push((Kind::Arg, *s)),
                _ => return,
            };
            // A call lowered twice leaves two nodes with one span and the same marks: each node
            // takes one copy of a mark, so the later copy reaches the later node.
            let mut here: Vec<&Mark> = Vec::new();
            for (kind, span) in cands {
                let at = marks_at(&span);
                for &i in at {
                    // Items are placed one by one, and each may take a copy another item took:
                    // a std constant's literal keeps its std span in every item that names it.
                    // Of equal copies a node takes one no item took yet, so each copy some node
                    // takes counts as placed (#2836); equal copies write the same mark.
                    let i = if placed.marks[i] {
                        at.iter()
                            .copied()
                            .find(|&j| {
                                !placed.marks[j]
                                    && pending[j] == pending[i]
                                    && !claimed.contains(&(j, kind.clone()))
                            })
                            .unwrap_or(i)
                    } else {
                        i
                    };
                    let p = &pending[i];
                    if !claimed.contains(&(i, kind.clone()))
                    && (p.kind == kind
                        || (p.kind == Kind::RhsOrValue && matches!(kind, Kind::Rhs | Kind::Value)))
                    && (kind != Kind::Arg || p.call == call)
                    && !here.contains(&&p.mark)
                    && (!matches!(p.mark, Mark::Operator | Mark::Prelude)
                        || kind != Kind::Call
                        || is_pow(&callee)
                        || callee == "std.iter.ops.sum"
                        // `==` and `!=` that call a written `Eq`.
                        || callee == "not_bool"
                        || callee.ends_with(".eq"))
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
                        claimed.insert((i, kind.clone()));
                        placed.marks[i] = true;
                        here.push(&p.mark);
                        table.add(key, path.to_vec(), Trivia::Mark(p.mark.clone()));
                    }
                }
            }
        });
    }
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
pub(crate) fn is_pow(callee: &str) -> bool {
    matches!(
        callee,
        "std.prelude.int_pow"
            | "std.prelude.bigint_pow"
            | "std.math.pow"
            | "std.math.pown"
            | "std.text.concat"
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
        let placer = Placer::new(&pending, &[], &[]);
        placer.place("h", item, &[], &mut t, &mut placer.placed());
        let at = t.at("h", &[2, 0, 0]);
        // Both call marks share a span and kind, so both land on the first such node.
        assert_eq!(at.len(), 2);
    }

    #[test]
    fn a_mark_no_node_claims_is_recorded_as_unplaced() {
        let m = yan_core::parse("m.yir", SRC).0.expect("parses");
        let item = &m.items[0];
        let at = Span {
            line: item.span.line,
            col: item.span.col + 1,
            end_line: item.span.line,
            end_col: item.span.col + 2,
        };
        let pending = [Pending {
            span: at,
            kind: Kind::Arg,
            call: None,
            mark: Mark::Keyword,
        }];
        let mut t = TriviaTable::default();
        let placer = Placer::new(&pending, &[], &[]);
        let mut placed = placer.placed();
        placer.place("h", item, &[], &mut t, &mut placed);
        assert_eq!(t.entries().count(), 0);
        placer.unplaced(&placed, &[("h".into(), item.span)], &mut t);
        let u = &t.unplaced()[0];
        let want = Trivia::Mark(Mark::Keyword);
        assert_eq!(
            (u.item.as_str(), &u.trivia, u.kind.as_str()),
            ("h", &want, "Arg")
        );
    }
}
