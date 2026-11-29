//! An Earley chart that grows one token at a time and can be cut back, so a decoder can test the
//! continuations of a prefix without parsing it again (21.3).

use crate::{Grammar, Recognizer, Sym, Term, Tk, matches};
use std::collections::HashSet;

type Item = (usize, usize, usize);

/// A grammar compiled for charts.
pub struct Table(Recognizer);

impl Grammar {
    pub fn table(&self) -> Table {
        Table(Recognizer::new(self))
    }
}

impl Table {
    /// An empty chart deriving the grammar's first rule.
    pub fn chart(&self) -> Chart<'_> {
        Chart::new(&self.0)
    }

    /// Every literal token the grammar names.
    pub fn literals(&self) -> HashSet<&str> {
        let syms = self.0.prods.iter().flat_map(|p| &p.rhs);
        syms.filter_map(|s| match s {
            Sym::Lit(l) => Some(l.as_str()),
            _ => None,
        })
        .collect()
    }
}

#[derive(Clone)]
pub struct Chart<'a> {
    rec: &'a Recognizer,
    sets: Vec<Vec<Item>>,
    seen: Vec<HashSet<Item>>,
}

impl<'a> Chart<'a> {
    pub(crate) fn new(rec: &'a Recognizer) -> Chart<'a> {
        let mut c = Chart {
            rec,
            sets: vec![Vec::new()],
            seen: vec![HashSet::new()],
        };
        for &p in &rec.by_lhs[0] {
            c.add(0, (p, 0, 0));
        }
        c.close();
        c
    }

    fn add(&mut self, k: usize, it: Item) {
        if self.seen[k].insert(it) {
            self.sets[k].push(it);
        }
    }

    /// Predict and complete in the last set.
    fn close(&mut self) {
        let k = self.sets.len() - 1;
        let rec = self.rec;
        let mut j = 0;
        while j < self.sets[k].len() {
            let (p, dot, origin) = self.sets[k][j];
            j += 1;
            match rec.prods[p].rhs.get(dot) {
                Some(Sym::N(x)) => {
                    for &q in &rec.by_lhs[*x] {
                        self.add(k, (q, 0, k));
                    }
                    if rec.nullable[*x] {
                        self.add(k, (p, dot + 1, origin));
                    }
                }
                Some(_) => {}
                None => {
                    let lhs = rec.prods[p].lhs;
                    let mut m = 0;
                    while m < self.sets[origin].len() {
                        let (p2, d2, o2) = self.sets[origin][m];
                        m += 1;
                        if rec.prods[p2].rhs.get(d2) == Some(&Sym::N(lhs)) {
                            self.add(k, (p2, d2 + 1, o2));
                        }
                    }
                }
            }
        }
    }

    /// Tokens pushed so far.
    pub fn len(&self) -> usize {
        self.sets.len() - 1
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Extends the prefix by `tok`. False, with the chart unchanged, when no derivation continues
    /// with it.
    pub fn push(&mut self, tok: &Tk) -> bool {
        let rec = self.rec;
        let last = &self.sets[self.sets.len() - 1];
        let next: Vec<Item> = last
            .iter()
            .filter(|&&(p, dot, _)| rec.prods[p].rhs.get(dot).is_some_and(|s| matches(s, tok)))
            .map(|&(p, dot, origin)| (p, dot + 1, origin))
            .collect();
        if next.is_empty() {
            return false;
        }
        self.seen.push(next.iter().copied().collect());
        self.sets.push(next);
        self.close();
        true
    }

    /// Drops every token after the first `len`.
    pub fn truncate(&mut self, len: usize) {
        self.sets.truncate(len + 1);
        self.seen.truncate(len + 1);
    }

    fn next_syms(&self) -> impl Iterator<Item = &'a Sym> {
        let rec = self.rec;
        let last = &self.sets[self.sets.len() - 1];
        last.iter()
            .filter_map(move |&(p, dot, _)| rec.prods[p].rhs.get(dot))
    }

    /// The literals and the token classes some derivation continues with.
    pub fn expected(&self) -> (Vec<&'a str>, Vec<Term>) {
        let (mut lits, mut terms) = (Vec::new(), Vec::new());
        for s in self.next_syms() {
            match s {
                Sym::Lit(l) if !lits.contains(&l.as_str()) => lits.push(l.as_str()),
                Sym::T(t) if !terms.contains(t) => terms.push(*t),
                _ => {}
            }
        }
        (lits, terms)
    }

    /// Whether some derivation continues with a token that is not layout.
    pub fn expects_text(&self) -> bool {
        self.next_syms().any(|s| match s {
            Sym::Lit(_) => true,
            Sym::T(t) => !matches!(t, Term::Newline | Term::Indent | Term::Dedent),
            Sym::N(_) => false,
        })
    }

    /// Whether the tokens pushed so far are a whole sentence.
    pub fn complete(&self) -> bool {
        let rec = self.rec;
        self.sets[self.sets.len() - 1]
            .iter()
            .any(|&(p, dot, origin)| {
                origin == 0 && rec.prods[p].lhs == 0 && dot == rec.prods[p].rhs.len()
            })
    }
}
