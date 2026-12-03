//! A method's own type parameters kept apart from the names its call site substitutes into its
//! signature (10.2, R1246, #2691 item 3). A method reached through a bound or a generic impl has
//! `Self` and the trait's or impl's parameters replaced by types of the caller, which name the
//! caller's type parameters; a method type parameter of the same name would then be read as the
//! caller's, so `choice[T](self, xs: List[T]) -> T` called from `pick[T: Picker]` with a
//! `List[str]` was typed `T`. Each of the method's own parameters that such a name could reach is
//! renamed first, as capture-avoiding substitution does.

use crate::Sig;
use crate::ty::Ty;

impl Sig {
    /// Before `map` is substituted into the signature, rename each of its own type parameters
    /// that `map` replaces or that a type of `map` or a name of `scope` (the caller's type
    /// parameters) mentions, to a name none of them uses, in its bounds, parameters, result and
    /// failure type. A size parameter is renamed in array axes too.
    pub(crate) fn rename_own_tparams(&mut self, map: &[(String, Ty)], scope: &[&str]) {
        let used = |n: &str| scope.contains(&n) || map.iter().any(|(k, v)| k == n || v.mentions(n));
        let own: Vec<String> = self.tparams.iter().map(|(n, _)| n.clone()).collect();
        let mut fresh: Vec<String> = Vec::new();
        let mut types = Vec::new();
        let mut sizes = Vec::new();
        for n in own.iter().filter(|n| used(n)) {
            let f = (1..)
                .map(|k| format!("{n}{k}"))
                .find(|f| !used(f) && !own.contains(f) && !fresh.contains(f))
                .expect("a fresh name");
            types.push((n.clone(), Ty::Param(f.clone())));
            sizes.push((n.clone(), Ty::Nat(f.clone())));
            fresh.push(f);
        }
        if fresh.is_empty() {
            return;
        }
        // A type parameter is renamed by the first map, a size in an axis by the second: after
        // the first, the old name occurs only as a size.
        let rename = |t: &Ty| t.subst(&types).subst(&sizes);
        for (n, bounds) in &mut self.tparams {
            if let Some(k) = types.iter().position(|(o, _)| o == n) {
                n.clone_from(&fresh[k]);
            }
            for b in bounds.iter_mut() {
                b.args = b.args.iter().map(rename).collect();
            }
        }
        for p in &mut self.params {
            p.ty = rename(&p.ty);
        }
        self.ret = rename(&self.ret);
        self.fail = self.fail.as_ref().map(rename);
    }
}
