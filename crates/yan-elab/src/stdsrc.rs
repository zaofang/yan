//! Std items written in Yan (RFC 0147): `core.mem`'s `Allocator`, `OutOfMemory` and the functions
//! callers reach them through. A module that names one gets a copy of it and of what it names, as
//! a package module gets the items of its siblings (`package`). Types and traits keep their bare
//! names, as std classes do; a function is copied as `mem.allocate`, the path a call writes.
//! The copies are std code: elaborated as `ffi` code, their spans `PULLED` lines down so their
//! diagnostics are dropped.

use std::collections::HashSet;
use std::sync::{LazyLock, OnceLock};

use yan_hir as j;

use crate::package::{Declared, Home, Homes};

/// A std module written in Yan, as HIR whose spans are `PULLED` lines down.
pub type StdSrc = (&'static str, j::Module);

static LOADER: OnceLock<fn() -> Vec<StdSrc>> = OnceLock::new();

/// Tell the elaborator how to load the std items written in Yan, as [`crate::install_std`].
pub fn install_std_src(load: fn() -> Vec<StdSrc>) {
    let _ = LOADER.set(load);
}

static SRC: LazyLock<Vec<StdSrc>> = LazyLock::new(|| {
    #[cfg(test)]
    install_std_src(yan_db::std_yn_modules);
    LOADER
        .get()
        .expect("yan_elab::install_std_src runs before elaboration")()
});

/// Copy into `m` the std items it names, and the items those name; their homes go in `homes`.
pub(crate) fn include(m: &mut j::Module, homes: &mut Homes) {
    let own: HashSet<String> = m.items.iter().map(|it| it.kind.name().to_owned()).collect();
    let mut words = crate::stdlib::raw_words(m);
    let mut done: HashSet<String> = HashSet::new();
    let mut copies = Vec::new();
    loop {
        let mut more = Vec::new();
        for (module, sm) in SRC.iter() {
            for it in &sm.items {
                let name = it.kind.name();
                let copy = match &it.kind {
                    j::ItemKind::Func(_) => format!("{module}.{name}"),
                    _ => name.to_owned(),
                };
                let named = match &it.kind {
                    j::ItemKind::Func(_) => words.contains(*module) && words.contains(name),
                    _ => words.contains(name),
                };
                if named && !own.contains(&copy) && done.insert(copy.clone()) {
                    let mut it = it.clone();
                    if let j::ItemKind::Func(f) = &mut it.kind {
                        f.name = copy.clone();
                    }
                    homes.insert(
                        copy,
                        Declared {
                            home: Home {
                                package: "std".into(),
                                module: (*module).to_owned(),
                            },
                            vis: it.vis,
                            newtype: false,
                        },
                    );
                    more.push(it);
                }
            }
        }
        if more.is_empty() {
            break;
        }
        words.extend(crate::stdlib::raw_words(&j::Module {
            header: Vec::new(),
            attrs: Vec::new(),
            doc: None,
            items: more.clone(),
            reexports: Vec::new(),
        }));
        copies.append(&mut more);
    }
    copies.append(&mut m.items);
    m.items = copies;
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every span of a std item written in Yan is `PULLED` lines down, so no diagnostic about a
    /// copy reaches the module it is copied into.
    #[test]
    fn spans_are_pulled() {
        for (module, m) in SRC.iter() {
            let text = format!("{m:?}");
            // `line: 3` and `end_line: 3`; `inline: true` is no span.
            let lines = text
                .split("line: ")
                .skip(1)
                .filter_map(|p| p.split(|c: char| !c.is_ascii_digit()).next()?.parse().ok());
            for n in lines {
                let n: u32 = n;
                assert!(n >= crate::package::PULLED, "std.{module}: line {n}");
            }
        }
    }

    fn module(items: Vec<j::Item>) -> j::Module {
        j::Module {
            header: Vec::new(),
            attrs: Vec::new(),
            doc: None,
            items,
            reexports: Vec::new(),
        }
    }

    /// A module gets what it names and what that names, and nothing it defines itself.
    #[test]
    fn copies_what_is_named() {
        let (_, mem) = SRC.iter().find(|(m, _)| *m == "mem").expect("core.mem");
        let alloc = |n: &str| {
            mem.items
                .iter()
                .find(|it| it.kind.name() == n)
                .cloned()
                .expect("in core.mem")
        };
        let names = |m: &j::Module| -> Vec<String> {
            let mut v: Vec<String> = m.items.iter().map(|it| it.kind.name().to_owned()).collect();
            v.sort();
            v
        };
        let mut none = module(Vec::new());
        include(&mut none, &mut Homes::new());
        assert!(none.items.is_empty());

        let mut realloc = alloc("reallocate");
        if let j::ItemKind::Func(f) = &mut realloc.kind {
            f.name = "user".into();
        }
        let mut m = module(vec![realloc]);
        let mut homes = Homes::new();
        include(&mut m, &mut homes);
        assert_eq!(
            names(&m),
            ["Allocator", "OutOfMemory", "mem.allocate", "user"]
        );
        assert_eq!(homes["mem.allocate"].home.package, "std");

        let mut own = module(vec![alloc("OutOfMemory")]);
        include(&mut own, &mut Homes::new());
        assert_eq!(names(&own), ["OutOfMemory"]);
    }
}
