//! The traits of the std sources as a module sees them (10.2, #2668): `Sched`, `Log`, `Io` and
//! the rest are declared once, in the std sources, and a module that names one gets the
//! signatures of its methods from that declaration, elaborated as a module trait's are. A value
//! of a type parameter bounded by one calls those methods (R1246), and a written impl of one is
//! checked against them (R1216, in [`crate::impls`]).

use yan_hir as j;

use crate::{Globals, Sig, sig, stdlib};

impl Globals {
    /// The methods of trait `tr`, with `Self` as a type parameter: the module's own trait, or a
    /// trait of the std sources the module names.
    pub(crate) fn trait_sigs(&self, tr: &str) -> Option<&Vec<(String, Sig)>> {
        self.traits.get(tr).or_else(|| self.std_traits.get(tr))
    }
}

/// The method signatures of each std trait `m` names and does not declare. A signature beyond
/// what the elaborator supports is left out, so a call of that method through a bound stays E017
/// (`lower::method`) instead of being typed from a guess.
pub(crate) fn collect(g: &mut Globals, m: &j::Module) {
    let words = stdlib::raw_words(m);
    let mut named: Vec<&str> = words
        .iter()
        .map(String::as_str)
        .filter(|w| !g.trait_params.contains_key(*w) && stdlib::std_trait(w).is_some())
        .collect();
    named.sort_unstable();
    for name in named {
        let Some((module, t)) = stdlib::std_trait(name) else {
            continue;
        };
        let mut cx = stdlib::std_cx(module);
        let outer = std::mem::replace(&mut *g.scope.borrow_mut(), vec!["Self".into()]);
        let ms = t
            .sigs
            .iter()
            .filter_map(|(_, f)| Some((f.name.clone(), sig(g, f, &mut cx).ok()?)))
            .collect();
        *g.scope.borrow_mut() = outer;
        g.std_traits.insert(name.to_owned(), ms);
    }
}

/// Whether std trait `tr` declares a method `m` the module could not be given a signature for,
/// or is a std trait with no declaration to read one from (`Drop`, `Exit`, `Index`): a call of
/// `m` through a bound on it is then E017, not an unresolved name.
pub(crate) fn unsigned(g: &Globals, tr: &str, m: &str) -> bool {
    match stdlib::std_trait(tr) {
        Some((_, t)) => {
            t.sigs.iter().any(|(_, f)| f.name == m)
                && !g
                    .std_traits
                    .get(tr)
                    .is_some_and(|ms| ms.iter().any(|(n, _)| n == m))
        }
        None => crate::bound_names::std_impl(tr),
    }
}
