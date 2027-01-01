//! A `pre` that an impl states on a method of its trait (8.5 rule 5): a goal with the trait's own
//! as the facts (R345), since a caller that knows only the trait satisfies no more than those.

use super::*;

/// Those of `own` that `given` do not prove.
pub(crate) fn stricter<'e>(own: &[&'e j::Expr], given: &[&j::Expr]) -> Vec<&'e j::Expr> {
    let sites = HashMap::new();
    let mut s = Solver {
        sites: &sites,
        prove: None,
        release: false,
        fresh: 0,
        out: Vec::new(),
        edges: Vec::new(),
    };
    let mut facts = Facts::default();
    for e in given {
        s.assume(e, true, &mut facts);
    }
    let text = |e: &j::Expr| yan_yag::print_expr(e, 0);
    let always = |e: &j::Expr| matches!(e.kind, K::Lit(j::Lit::Bool(true)));
    (own.iter().copied())
        .filter(|e| !always(e))
        .filter(|e| {
            let mut no = Facts::default();
            s.assume(e, false, &mut no);
            // One written as the trait writes it is implied, whatever it calls.
            given.iter().all(|g| text(g) != text(e)) && !s.holds(&facts, no)
        })
        .collect()
}
