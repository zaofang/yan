//! Std items written in Yan (RFC 0150): `core.mem`'s `Allocator`, `OutOfMemory` and the functions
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

/// The type that `f` takes a value of first, if it has a name.
fn receiver(f: &j::FuncDef) -> Option<&str> {
    match f.params.first()? {
        j::Param::Value {
            ty: j::Type::Named { path, .. },
            ..
        } => path.last().map(String::as_str),
        _ => None,
    }
}

/// The module of the std source written in Yan that declares the type `name`.
fn module_of(name: &str) -> Option<&'static str> {
    (SRC.iter())
        .find(|(_, m)| {
            m.items.iter().any(|it| {
                it.kind.name() == name
                    && !matches!(it.kind, j::ItemKind::Func(_) | j::ItemKind::Sub(_))
            })
        })
        .map(|(module, _)| *module)
}

/// The copy of the function `f` that the module declaring the std type `name` has, where `homes`
/// says that `name` is a copy (17.2, R1028).
pub(crate) fn method(homes: &Homes, name: &str, f: &str) -> Option<String> {
    let module = module_of(name)?;
    let copy = format!("{module}.{f}");
    (homes.get(name)?.home.package == "std" && homes.contains_key(&copy)).then_some(copy)
}

/// The std modules that have items written in Yan.
pub(crate) fn modules() -> impl Iterator<Item = &'static str> {
    SRC.iter().map(|(m, _)| *m)
}

/// The `pub` functions written in Yan of the std module `module`.
pub(crate) fn members(module: &str) -> impl Iterator<Item = &'static str> {
    (SRC.iter().filter(move |(m, _)| *m == module))
        .flat_map(|(_, m)| &m.items)
        .filter_map(|it| match &it.kind {
            j::ItemKind::Func(f) | j::ItemKind::Sub(f) if it.vis.is_pub() => Some(f.name.as_str()),
            _ => None,
        })
}

/// Copy into `m` the std items it names, and the items those name; their homes go in `homes`.
pub(crate) fn include(m: &mut j::Module, homes: &mut Homes) {
    let own: HashSet<String> = m.items.iter().map(|it| it.kind.name().to_owned()).collect();
    let mut words = crate::stdlib::raw_words(m);
    if ["try_append", "try_insert", "try_reserve"]
        .iter()
        .any(|w| words.contains(*w))
    {
        words.insert("mem".into());
    }
    // `uses critical_section` names the capability by its word (7.1).
    for cap in yan_core::sharing::BUILT_IN {
        if words.contains(cap) {
            words.insert(yan_core::facts::capability_type(cap));
        }
    }
    // A test's parameter takes its value from a generator through `gen.drawn` (`test_draws`).
    if words.contains("gen") {
        words.insert("drawn".into());
    }
    let mut done: HashSet<String> = HashSet::new();
    let mut copies = Vec::new();
    loop {
        let mut more = Vec::new();
        for (module, sm) in SRC.iter() {
            for it in &sm.items {
                let name = it.kind.name();
                let copy = match &it.kind {
                    j::ItemKind::Func(_) | j::ItemKind::Sub(_) => format!("{module}.{name}"),
                    j::ItemKind::Impl(i) => crate::package::impl_key(i),
                    _ => name.to_owned(),
                };
                let named = match &it.kind {
                    // A function that takes a value of a copied type first is a method of it.
                    j::ItemKind::Func(f) | j::ItemKind::Sub(f) => {
                        words.contains(name)
                            && (words.contains(*module)
                                || receiver(f).is_some_and(|t| done.contains(t)))
                    }
                    // An impl comes with the type it is for, one of a built-in type with its trait.
                    j::ItemKind::Impl(i) => {
                        let of = match &i.for_ty {
                            j::Type::Named { path, .. } => path.join("."),
                            _ => String::new(),
                        };
                        let of = match sm.items.iter().any(|it| it.kind.name() == of) {
                            true => of,
                            false => i.trait_.join("."),
                        };
                        done.contains(&of)
                    }
                    _ => words.contains(name),
                };
                if named && !own.contains(&copy) && done.insert(copy.clone()) {
                    let mut it = it.clone();
                    // `@since` says something of the std item, not of a copy.
                    it.decorators
                        .retain(|d| d.path.last().is_none_or(|n| n != "since"));
                    if let j::ItemKind::Func(f) | j::ItemKind::Sub(f) = &mut it.kind {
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

    /// A use of each item of a std source, so every body is lowered.
    const USES: &[(&str, &str)] = &[
        (
            "collections",
            "
type Mark = Mark()

main() =
  var p: DensePool[int] = collections.dense_pool()
  var q: Pool[int, Mark] = collections.pool()
  let h = p.insert(1)
  let k = q.insert(1)
  let _ = p.remove(h)
  let _ = q.remove(k)
",
        ),
        (
            "collections.dense_pool",
            "
main() =
  var p: DensePool[int] = collections.dense_pool()
  let h = p.insert(1)
  p.at(h) = p.len()
  let _ = p.get(h)
  let _ = p.values().len() + p.handles().len()
  let _ = p.remove(h)
",
        ),
        (
            "collections.pool",
            "
type Mark = Mark()

main() =
  var p: Pool[int, Mark] = collections.pool()
  let h = p.insert(1)
  p.at(h) = p.len()
  let _ = p.get(h)
  let _ = p.handles()
  let _ = p.remove(h)
",
        ),
        (
            "embedded",
            "
bits(n: CsAtomic[bool]) uses critical_section =
  let _ = n.fetch_and(False)
  let _ = n.fetch_or(True)
  let _ = n.fetch_xor(True)
  n.store(n.load())

main() =
  with critical_section = ProcessSection()
    bits(embedded.cs_atomic(True))
    let n = embedded.cs_atomic(1 as u8)
    let _ = n.fetch_add(1)
    let _ = n.fetch_sub(1)
    let _ = n.fetch_max(1)
    let _ = n.fetch_min(1)
    let _ = n.fetch_update(x -> x)
    let _ = n.compare_exchange(1, 2)
",
        ),
        (
            "mem",
            "
type Fixed = { base: Ptr[u8], cap: int }

-- safety: `alloc` returns the start of `buf` only for a request that fits in it, `free` keeps nothing, and `buf` outlives every use (6.8: targets live)
unsafe impl Allocator for Fixed
  alloc(self, size: int, align: int) -> Ptr[u8] fail OutOfMemory =
    if size > self.cap or align > 1
      fail OutOfMemory()
    self.base
  unsafe free(self, block: Ptr[u8], size: int, align: int) =
    return

main() =
  var buf: List[u8] = [0, 0, 0, 0]
  let a = Fixed(base: buf.as_ptr(), cap: 4)
  let p = mem.allocate(a, size: 2, align: 1) else return
  -- safety: `p` is a live 2-byte block from `a` with alignment 1, and `q` a live 4-byte one (6.8: targets live)
  unsafe
    let q = mem.reallocate(a, p, size: 2, align: 1, new_size: 4) else return
    mem.deallocate(a, q, size: 4, align: 1)
  let g = Global()
  let b = mem.allocate(g, size: 2, align: 1) else return
  -- safety: `b` is a live 2-byte block from `g` with alignment 1 (6.8: targets live)
  unsafe
    mem.deallocate(g, b, size: 2, align: 1)
  var xs: List[int] = []
  with alloc = g
    xs.try_reserve(4) else return
    xs.try_append(1) else return
    xs.try_insert(0, 2) else return
",
        ),
        (
        "gen",
        "
type Point = { x: int, y: int }

test_draws(p: Point = gen.any[Point](), b: bool = gen.just(True), k: int = gen.ints(1, 8).map(k -> k * 2),
    x: float = gen.floats(0.5, 2.0), s: str = gen.text(), t: str = gen.sampled([\"a\"]).filter(s -> s == \"a\"),
    xs: List[int] = gen.lists(gen.ints(0, 9))) =
  assert b and k > 0 and x > 0.0 and s.len() + t.len() + xs.len() + p.x >= p.x
",
        ),
    ];

    /// The std sources elaborate without an error, with a use of each item, since a copy's
    /// diagnostics are dropped wherever it is copied.
    #[test]
    fn sources_elaborate_cleanly() {
        for &(module, file, src) in yan_std::YN_SOURCES {
            let uses = USES
                .iter()
                .find(|(m, _)| *m == module)
                .map(|(_, u)| *u)
                .expect("a use of each std source");
            // The source is elaborated as a user's module gets it: each item it declares, copied in.
            let (std, d) = yan_yn::parse(file, src);
            assert!(d.is_empty(), "std.{module}: {d:?}");
            let (std, _) = yan_yn::lower(file, src, &std).expect("lowers");
            let src = uses;
            let (ast, d) = yan_yn::parse(file, src);
            assert!(d.is_empty(), "std.{module}: {d:?}");
            let (m, d) = yan_yn::lower(file, src, &ast).expect("lowers");
            assert!(d.is_empty(), "std.{module}: {d:?}");
            let mut copied = Homes::new();
            include(&mut m.clone(), &mut copied);
            for it in &std.items {
                let n = match &it.kind {
                    j::ItemKind::Func(f) | j::ItemKind::Sub(f) => format!("{module}.{}", f.name),
                    j::ItemKind::Impl(i) => crate::package::impl_key(i),
                    k => k.name().to_owned(),
                };
                assert!(
                    copied.contains_key(&n),
                    "the use of std.{module} has no `{n}`"
                );
            }
            let opts = crate::Options {
                yn: true,
                ffi: true,
                ..Default::default()
            };
            let (_, d) = crate::elaborate(file, src, &m, opts).expect("elaborates");
            let errors: Vec<_> = d
                .iter()
                .filter(|d| d.severity == yan_diag::Severity::Error)
                .collect();
            assert!(errors.is_empty(), "std.{module}: {errors:?}");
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
            [
                "Allocator",
                "OutOfMemory",
                "mem.allocate",
                "mem.copy_block",
                "user"
            ]
        );
        assert_eq!(homes["mem.allocate"].home.package, "std");

        let mut own = module(vec![alloc("OutOfMemory")]);
        include(&mut own, &mut Homes::new());
        assert_eq!(names(&own), ["OutOfMemory"]);
    }
}
