//! An Earley chart that grows one token at a time and can be cut back, so a decoder can test the
//! continuations of a prefix without parsing it again (21.3).

use crate::{Grammar, Recognizer, Sym, Term, Tk, matches};
use std::collections::{HashMap, HashSet};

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

/// A chart prefix exceeded the recognition budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChartLimit;

impl std::fmt::Display for ChartLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("grammar recognition exceeded its chart budget")
    }
}

impl std::error::Error for ChartLimit {}

#[derive(Clone, Copy)]
struct Budget {
    work: usize,
    items: usize,
}

impl Budget {
    const PREFIX: Self = Self {
        work: 4_000_000,
        items: 512_000,
    };

    fn spend(&mut self, work: usize) -> Result<(), ChartLimit> {
        self.work = self.work.checked_sub(work).ok_or(ChartLimit)?;
        Ok(())
    }
}

#[derive(Clone)]
struct Column {
    items: Vec<Item>,
    waiting: HashMap<usize, Vec<Item>>,
    remaining: Budget,
}

impl Column {
    fn new(remaining: Budget) -> Self {
        Self {
            items: Vec::new(),
            waiting: HashMap::new(),
            remaining,
        }
    }
}

#[derive(Clone)]
pub struct Chart<'a> {
    rec: &'a Recognizer,
    sets: Vec<Column>,
    initial_limit: bool,
}

impl<'a> Chart<'a> {
    pub(crate) fn new(rec: &'a Recognizer) -> Chart<'a> {
        Self::with_budget(rec, Budget::PREFIX)
    }

    fn with_budget(rec: &'a Recognizer, budget: Budget) -> Self {
        let mut c = Chart {
            rec,
            sets: vec![Column::new(budget)],
            initial_limit: false,
        };
        if let Some(start) = rec.by_lhs.first() {
            let mut seen = HashSet::new();
            let initialized = start
                .iter()
                .try_for_each(|&p| c.add(0, (p, 0, 0), &mut seen))
                .and_then(|()| c.close(&mut seen));
            if initialized.is_err() {
                c.sets[0] = Column::new(budget);
                c.initial_limit = true;
            }
        }
        c
    }

    fn add(&mut self, k: usize, it: Item, seen: &mut HashSet<Item>) -> Result<(), ChartLimit> {
        let column = &mut self.sets[k];
        column.remaining.spend(1)?;
        if seen.insert(it) {
            column.remaining.items = column.remaining.items.checked_sub(1).ok_or(ChartLimit)?;
            column.items.push(it);
            if let Some(Sym::N(lhs)) = self.rec.prods[it.0].rhs.get(it.1) {
                column.waiting.entry(*lhs).or_default().push(it);
            }
        }
        Ok(())
    }

    /// Predict and complete in the last set.
    fn close(&mut self, seen: &mut HashSet<Item>) -> Result<(), ChartLimit> {
        let k = self.len();
        let rec = self.rec;
        let mut j = 0;
        while j < self.sets[k].items.len() {
            let (p, dot, origin) = self.sets[k].items[j];
            j += 1;
            self.sets[k].remaining.spend(1)?;
            match rec.prods[p].rhs.get(dot) {
                Some(Sym::N(x)) => {
                    for &q in &rec.by_lhs[*x] {
                        self.add(k, (q, 0, k), seen)?;
                    }
                    if rec.nullable[*x] {
                        self.add(k, (p, dot + 1, origin), seen)?;
                    }
                }
                Some(_) => {}
                None => {
                    let lhs = rec.prods[p].lhs;
                    let mut m = 0;
                    // A nullable completion can append new waiters to its own column.
                    while let Some(&(p2, d2, o2)) = self.sets[origin]
                        .waiting
                        .get(&lhs)
                        .and_then(|waiters| waiters.get(m))
                    {
                        m += 1;
                        self.add(k, (p2, d2 + 1, o2), seen)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Tokens pushed so far.
    pub fn len(&self) -> usize {
        self.sets.len() - 1
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Extends the prefix by `tok`. False when the token is rejected, including at the chart limit.
    /// Use `try_push` to distinguish a resource limit from a token mismatch.
    pub fn push(&mut self, tok: &Tk) -> bool {
        self.try_push(tok).unwrap_or(false)
    }

    /// Extends the prefix by `tok`. On rejection or a budget error the chart is unchanged.
    pub fn try_push(&mut self, tok: &Tk) -> Result<bool, ChartLimit> {
        if self.initial_limit {
            return Err(ChartLimit);
        }
        let mut remaining = self.sets[self.len()].remaining;
        remaining.spend(self.sets[self.len()].items.len())?;
        let rec = self.rec;
        let k = self.sets.len();
        self.sets.push(Column::new(remaining));
        let mut seen = HashSet::new();
        let result = (|| {
            for i in 0..self.sets[k - 1].items.len() {
                let (p, dot, origin) = self.sets[k - 1].items[i];
                if rec.prods[p].rhs.get(dot).is_some_and(|s| matches(s, tok)) {
                    self.add(k, (p, dot + 1, origin), &mut seen)?;
                }
            }
            if seen.is_empty() {
                return Ok(false);
            }
            self.close(&mut seen)?;
            Ok(true)
        })();
        if result != Ok(true) {
            self.sets.pop();
        }
        result
    }

    /// Drops every token after the first `len`, restoring that prefix's budget.
    pub fn truncate(&mut self, len: usize) {
        self.sets.truncate(len.saturating_add(1));
    }

    fn next_syms(&self) -> impl Iterator<Item = &'a Sym> {
        let rec = self.rec;
        self.sets[self.len()]
            .items
            .iter()
            .filter_map(move |&(p, dot, _)| rec.prods[p].rhs.get(dot))
    }

    /// The literals and the token classes some derivation continues with.
    pub fn expected(&self) -> (Vec<&'a str>, Vec<Term>) {
        let (mut lits, mut terms) = (Vec::new(), Vec::new());
        let (mut seen_lits, mut seen_terms) = (HashSet::new(), HashSet::new());
        for s in self.next_syms() {
            match s {
                Sym::Lit(l) if seen_lits.insert(l.as_str()) => lits.push(l.as_str()),
                Sym::T(t) if seen_terms.insert(*t) => terms.push(*t),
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
        self.sets[self.len()].items.iter().any(|&(p, dot, origin)| {
            origin == 0 && rec.prods[p].lhs == 0 && dot == rec.prods[p].rhs.len()
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reader_tests::SURFACE;

    #[test]
    fn right_recursive_chart_limits_cumulative_work_and_rolls_back() {
        let grammar = Grammar::parse(r#"start = list "!"; list = "x" [list];"#, &SURFACE).unwrap();
        let table = grammar.table();
        let mut chart = Chart::with_budget(
            &table.0,
            Budget {
                work: 3_000,
                items: 3_000,
            },
        );
        let token = |s: &str| Tk {
            lit: Some(s.to_owned()),
            terms: vec![],
        };
        assert_eq!(chart.try_push(&token("x")), Ok(true));
        assert_eq!(chart.expected().0, vec!["x", "!"]);
        let mut limit = false;
        for _ in 0..80 {
            let len = chart.len();
            match chart.try_push(&token("x")) {
                Ok(true) => {}
                Err(ChartLimit) => {
                    assert_eq!(chart.len(), len);
                    limit = true;
                    break;
                }
                Ok(false) => panic!("valid continuation was rejected"),
            }
        }
        assert!(limit);
        chart.truncate(1);
        assert_eq!(chart.try_push(&token("!")), Ok(true));
        assert!(chart.complete());
    }
}
