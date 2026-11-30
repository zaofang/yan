//! Object safety (R1005): the traits a `dyn` type may name.

use std::collections::HashSet;

use crate::ast::{Param, Trait, Type};
use crate::type_text;

/// Why `dyn` of `t` is illegal (E333), or `None` when `t` and every supertrait `get` finds are
/// object-safe. A supertrait `get` cannot find is left to the module that declares it.
pub fn violation<'a>(t: &'a Trait, get: &dyn Fn(&str) -> Option<&'a Trait>) -> Option<String> {
    let mut seen = HashSet::new();
    walk(t, get, &mut seen)
}

fn walk<'a>(
    t: &'a Trait,
    get: &dyn Fn(&str) -> Option<&'a Trait>,
    seen: &mut HashSet<String>,
) -> Option<String> {
    let name = t.path.join(".");
    if !seen.insert(name.clone()) {
        return None;
    }
    if let Some(a) = t.assoc.first() {
        return Some(format!(
            "`{name}` has the associated type `{a}`, which a `dyn` type cannot fix yet"
        ));
    }
    for f in &t.sigs {
        let m = f.path.last().map_or("", String::as_str);
        if !f.tparams.is_empty() {
            return Some(format!("`{name}.{m}` is generic"));
        }
        let selfish = f.params.iter().skip(1).any(|p| match p {
            Param::Value { ty, .. } => names_self(ty),
            Param::Cap { .. } => false,
        });
        if selfish {
            return Some(format!(
                "`{name}.{m}` takes `Self` in a parameter other than `self`"
            ));
        }
        if names_self(&f.ret) {
            return Some(format!("`{name}.{m}` returns `Self`"));
        }
    }
    t.supers
        .iter()
        .filter_map(|s| get(&s.join(".")))
        .find_map(|s| walk(s, get, seen))
}

fn names_self(t: &Type) -> bool {
    type_text(t)
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .any(|w| w == "Self")
}

#[cfg(test)]
mod tests {
    use crate::parse;

    fn verdict(src: &str, name: &str) -> Option<String> {
        let (m, d) = parse("m.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.unwrap();
        let traits: Vec<_> = m
            .items
            .iter()
            .filter_map(|i| match &i.kind {
                crate::ast::ItemKind::Trait(t) => Some(t),
                _ => None,
            })
            .collect();
        let get = |n: &str| traits.iter().copied().find(|t| t.path.join(".") == n);
        super::violation(get(name).unwrap(), &get)
    }

    #[test]
    fn rules_of_r1005() {
        let src = "module m\n\
            trait Area { fn area(let self: Self) -> i64 }\n\
            trait Gen { fn g[T: Type](let self: Self, let x: T) -> i64 }\n\
            trait Eqq { fn same(let self: Self, let o: Self) -> bool }\n\
            trait Mk { fn mk(let self: Self) -> Self }\n\
            trait Sub is Eqq { fn s(let self: Self) -> i64 }\n\
            trait Ok2 is Area { fn b(inout self: Self) -> Unit }\n";
        assert_eq!(verdict(src, "Area"), None);
        assert_eq!(verdict(src, "Ok2"), None);
        assert!(verdict(src, "Gen").unwrap().contains("generic"));
        assert!(verdict(src, "Eqq").unwrap().contains("parameter"));
        assert!(verdict(src, "Mk").unwrap().contains("returns"));
        assert!(verdict(src, "Sub").unwrap().contains("Eqq.same"));
    }
}
