//! An impl's method that states a `requires` of its own takes more calls than its trait does, and
//! the trait's `ensures` is owed for those the trait takes (8.5 rule 5, R1633): it holds where the
//! trait's `requires` held on entry. Reading a parameter of that clause later takes its snapshot.

use yan_core::ast::*;

use crate::Cx;

/// The `requires` of trait signature `sig` as an `ensures` of its impl `f` reads them, or nothing
/// when `f` states none of its own or `sig` has no `ensures`. A `let` parameter keeps its entry
/// value (R1523); any other is read as `old_p`.
pub fn on_entry(f: &FnDef, sig: &FnDef) -> Vec<Expr> {
    entry(f, sig).0
}

/// [`on_entry`], and each parameter it reads by its snapshot.
fn entry(f: &FnDef, sig: &FnDef) -> (Vec<Expr>, Vec<Name>) {
    let mut olds = Vec::new();
    let own = (f.contracts.iter()).any(|c| matches!(c, Contract::Requires(_)));
    let owed = (sig.contracts.iter()).any(|c| matches!(c, Contract::Ensures(_)));
    if !own || !owed {
        return (Vec::new(), olds);
    }
    let mut old = |n: &mut Name| {
        let changes = |p: &Param| matches!(p, Param::Value { conv, name, .. } if name == n && *conv != Conv::Let);
        if f.params.iter().any(changes) {
            olds.push(n.clone());
            *n = format!("old_{n}");
        }
    };
    let clauses = (sig.contracts.iter())
        .filter_map(|c| match c {
            Contract::Requires(e) => Some(e.clone()),
            _ => None,
        })
        .map(|mut e| {
            match &mut e {
                Expr::Atom(Atom::Name(n, _)) => old(n),
                Expr::Atom(Atom::Lit(..)) => {}
                Expr::Call(c) => {
                    if let [n] = c.path.as_mut_slice() {
                        old(n);
                    }
                    for a in &mut c.args {
                        if let Arg::Value(_, Atom::Name(n, _), _) = a {
                            old(n);
                        }
                    }
                }
            }
            e
        })
        .collect();
    (clauses, olds)
}

impl Cx<'_, '_> {
    /// E428 at method `f` for a parameter that [`on_entry`] reads by its snapshot and that has
    /// none, or whose snapshot has the name of another parameter.
    pub(crate) fn inherits(&mut self, f: &FnDef, sig: &FnDef) {
        for p in entry(f, sig).1 {
            if self.no_snapshot(&p) || self.env.contains_key(&format!("old_{p}")) {
                let msg = yan_diag::message("E428.trait_entry", &[("p", &p)]);
                self.err("E428", f.name_span, msg);
                return;
            }
        }
    }
}
