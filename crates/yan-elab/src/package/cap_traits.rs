//! The traits of the user capabilities a linked module uses (7.1, R342, #2371). A capability's
//! sharing class is read from Yan Core, where a user capability is exclusive because the module
//! holds its trait (`yan_core::sharing`). A function copied from a sibling module or a dependency
//! keeps its `uses counter`, and a module may itself use a capability another module declares, so
//! the `@capability` trait of such a capability is copied in through the item queue, as a written
//! path to the trait (`counting.Counter`) would copy it. A foreign library's capability has no
//! trait and a built-in's is std's, so neither copies anything.
//!
//! A `uses` name is only a name, and a library and a user capability can share one (`lib c` and
//! `trait C`). Which one a use means is read from the modules the items that use it come from,
//! their homes: a home that declares the trait or holds the library's extern block decides;
//! otherwise the declarations of the packages of the copies' homes do, or of the module's own
//! package when only its own items use it. A use that both could mean is taken as the user
//! capability, the exclusive class, so a program is never accepted on a sharing it may not have.
//! A use that only a library can mean is recorded ([`super::Linked::cap_libraries`]), and a use
//! that neither can mean names no capability, which elaboration reports (E200, `cap_names`).

use std::collections::{BTreeMap, BTreeSet};

use yan_core::facts::uses_trait;
use yan_core::sharing::built_in_type;
use yan_hir as j;

use super::Linker;

/// Adds to `out` the capability traits the `uses` clauses of `it` name.
fn used_traits(it: &j::Item, out: &mut BTreeSet<String>) {
    let mut add = |f: &j::FuncDef| {
        if let Some(j::Uses::Caps(cs)) = &f.uses {
            // A qualified capability is E017 where it is written.
            out.extend(cs.iter().filter_map(|c| match c.path.as_slice() {
                [n] => Some(uses_trait(n)),
                _ => None,
            }));
        }
    };
    match &it.kind {
        j::ItemKind::Func(f) | j::ItemKind::Sub(f) | j::ItemKind::Lemma(f) => add(f),
        j::ItemKind::Trait(t) => {
            let derived = t.derived.iter().flatten();
            t.sigs.iter().chain(derived).for_each(|(_, f)| add(f));
        }
        j::ItemKind::Impl(i) => i.fns.iter().chain(&i.subs).for_each(|(_, f)| add(f)),
        _ => {}
    }
}

/// Whether `items` declare the `@capability` trait `t`.
fn declares_trait(items: &[j::Item], t: &str) -> bool {
    items.iter().any(|it| {
        matches!(&it.kind, j::ItemKind::Trait(d) if d.name == t)
            && it.decorators.iter().any(|d| d.path == ["capability"])
    })
}

/// Whether `items` hold an extern block of the library whose capability trait is `t` (12.2).
fn holds_library(items: &[j::Item], t: &str) -> bool {
    (items.iter()).any(|it| matches!(&it.kind, j::ItemKind::Extern(x) if uses_trait(&x.lib) == t))
}

/// What a set of modules declares under one capability name.
#[derive(Default)]
struct Found {
    /// The first module that declares the user capability's trait.
    user: Option<String>,
    library: bool,
}

impl Linker<'_> {
    /// Queue the `@capability` trait of each user capability that `own` and `pulled`, the linked
    /// module's own items and its copies so far, use and the module does not declare; whether it
    /// queued one.
    pub(super) fn need_cap_traits(&mut self, own: &[j::Item], pulled: &[j::Item]) -> bool {
        // Each capability, with the homes of the items that use it: the module itself for its
        // own items, the module a copy comes from for the others.
        let mut homes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let this = self.env.this.clone();
        let from = self.copied_from.clone();
        let items = (own.iter().map(|it| (&this, it))).chain(from.iter().zip(pulled));
        for (home, it) in items {
            let mut used = BTreeSet::new();
            used_traits(it, &mut used);
            for t in used {
                homes.entry(t).or_default().insert(home.clone());
            }
        }
        let before = self.queue.len();
        for (t, homes) in homes {
            if built_in_type(&t)
                || own
                    .iter()
                    .any(|it| matches!(&it.kind, j::ItemKind::Trait(d) if d.name == t))
            {
                continue;
            }
            let found = self.user_capability(own, &t, &homes);
            match found.user {
                Some(module) => self.need(&module, &t),
                // What a home or package declares is the library's capability: elaboration
                // finds no extern block of it where R1064 hides the block (`cap_names`).
                None if found.library => {
                    self.cap_libraries.insert(t);
                }
                None => {}
            }
        }
        self.queue.len() > before
    }

    /// What the capability trait `t` that items of `homes` use is: the module whose
    /// `@capability` trait it is, when it is a user capability, or a foreign library's.
    fn user_capability(&mut self, own: &[j::Item], t: &str, homes: &BTreeSet<String>) -> Found {
        let mut found = self.declared_in(own, t, homes.iter().cloned().collect());
        if found.user.is_none() && !found.library {
            // No home declares either: the packages of the homes may. The copies' homes say
            // which capability the module's own uses pass on, so they alone are asked when there
            // are any: a dependency's `uses c` is never a capability of the package using it.
            let env = self.env;
            let this = &env.this;
            let copies: Vec<&String> = homes.iter().filter(|h| *h != this).collect();
            let asked = if copies.is_empty() {
                vec![this]
            } else {
                copies
            };
            let mut scope: Vec<String> = Vec::new();
            for m in asked.iter().flat_map(|h| self.package_modules(h)) {
                if !scope.contains(&m) {
                    scope.push(m);
                }
            }
            found = self.declared_in(own, t, scope);
            // A dependency's ffi modules are never visible (R1064): its libraries, and those of
            // its own dependencies (R1031), are known by name.
            if found.user.is_none() && !found.library {
                found.library = asked.iter().any(|h| self.reaches_library(h, t));
            }
        }
        found
    }

    /// Whether a library whose capability trait is `t` is one of the dependencies' that the
    /// package of `module` reaches: its own dependency's when `module` is one, and every
    /// dependency's for the package's own modules.
    fn reaches_library(&self, module: &str, t: &str) -> bool {
        let names = |d: &super::DepScope| d.libraries.iter().any(|l| uses_trait(l) == t);
        match (module != self.env.this)
            .then(|| self.dep_of(module))
            .flatten()
        {
            Some(d) => names(d),
            None => self.env.deps.iter().any(names),
        }
    }

    /// What `modules` declare under the capability trait `t`, in their order.
    fn declared_in(&mut self, own: &[j::Item], t: &str, modules: Vec<String>) -> Found {
        let mut found = Found::default();
        for m in modules {
            let (user, library) = if m == self.env.this {
                (declares_trait(own, t), holds_library(own, t))
            } else {
                match self.look(&m) {
                    Some(hir) => (declares_trait(&hir.items, t), holds_library(&hir.items, t)),
                    None => (false, false),
                }
            };
            if user && found.user.is_none() {
                found.user = Some(m);
            }
            found.library |= library;
        }
        found
    }

    /// The modules of the package `module` belongs to, as the linked module reaches them: a
    /// dependency's own, or the package's own and, after them, its dependencies'.
    fn package_modules(&self, module: &str) -> Vec<String> {
        let dep = |m: &str| self.dep_of(m).map(|d| d.local.clone());
        let home = if module == self.env.this {
            None
        } else {
            dep(module)
        };
        let own = (self.env.modules.iter()).filter(|m| dep(m) == home);
        let deps = (self.env.modules.iter()).filter(|m| home.is_none() && dep(m).is_some());
        own.chain(deps).cloned().collect()
    }

    /// The HIR of `module`, loaded as [`Linker::module`] loads it, except that one that does not
    /// load is not recorded as unread: a module looked in for a trait it may not hold stops
    /// nothing.
    fn look(&mut self, module: &str) -> Option<&j::Module> {
        if !self.mods.contains_key(module) {
            let m = (self.env.load)(module);
            self.mods.insert(module.to_owned(), m);
        }
        self.mods[module].as_ref()
    }
}
