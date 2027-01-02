//! Where the interpreter's erased types change a result, so that a module must run
//! monomorphized there too (#2925, #2939).

use std::collections::HashSet;

use yan_core::ast::*;
use yan_core::path::{Node, walk};

/// Whether `m` sums a type parameter's values in a generic function that some call instantiates
/// at a type whose sum the interpreter's erased values cannot tell from an `int` one: `f64` or
/// `f32`, whose empty sum is `+0.0` (R1406), or a fixed-width integer other than `int`, whose
/// sum is checked against its own range (3.4, #2939). In the monomorphized module that sum's
/// type argument is concrete. `std.itertools.accumulate`, whose default step adds, sums too.
pub fn has_typed_generic_sums(m: &Module) -> bool {
    let fns: Vec<(String, &FnDef)> = m
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            ItemKind::Fn(d) | ItemKind::Gen(d) if !d.tparams.is_empty() => {
                Some((d.path.join("."), d))
            }
            _ => None,
        })
        .collect();
    let calls_of = |name: &str| -> Vec<&Call> {
        let mut out = Vec::new();
        for it in &m.items {
            if let ItemKind::Fn(d) | ItemKind::Gen(d) = &it.kind
                && d.path.join(".") == name
            {
                walk(it, &mut |_, n| {
                    if let Node::Call(c) = n {
                        out.push(c);
                    }
                });
            }
        }
        out
    };
    // A generic function sums when it calls `std.iter.ops.sum` or `std.itertools.accumulate` at
    // one of its own parameters, or a summing function with a type argument that names one.
    let mut summing: HashSet<String> = HashSet::new();
    loop {
        let before = summing.len();
        for (name, d) in &fns {
            if summing.contains(name) {
                continue;
            }
            let own = |t: &TArg| names_param(t, &d.tparams);
            if calls_of(name).iter().any(|c| {
                let callee = c.path.join(".");
                (SUMS.contains(&callee.as_str()) || summing.contains(&callee))
                    && c.targs.iter().any(own)
            }) {
                summing.insert(name.clone());
            }
        }
        if summing.len() == before {
            break;
        }
    }
    if summing.is_empty() {
        return false;
    }
    let mut found = false;
    for it in &m.items {
        walk(it, &mut |_, n| {
            if let Node::Call(c) = n
                && summing.contains(&c.path.join("."))
                && c.targs.iter().any(sums_apart)
            {
                found = true;
            }
        });
    }
    found
}

/// Whether a generic function or method of `m` opens a cluster group at a type that mentions one
/// of its type parameters (an impl's or a trait's included, and a trait default body's `Self`):
/// the group's element type identity (R1450) is that parameter's instance, which the
/// interpreter's erased body cannot spell.
pub fn has_generic_groups(m: &Module) -> bool {
    m.items.iter().any(|it| {
        let ps = type_params(it);
        if ps.is_empty() {
            return false;
        }
        let mut found = false;
        walk(it, &mut |_, n| {
            if let Node::Call(c) = n
                && c.path.join(".") == "std.cluster.group"
                && c.targs.iter().any(|t| mentions(t, &ps))
            {
                found = true;
            }
        });
        found
    })
}

/// Whether a generic function or method of `m` asserts a comparison made at a type that mentions
/// one of its type parameters (`std.cmp.eq[T]`): the message names each side by its static type,
/// or shows its value or an excerpt (R1492), which only the instance tells, so the interpreter's
/// erased body would name `T` where native code shows the instance's side.
pub fn has_generic_asserts(m: &Module) -> bool {
    m.items.iter().any(|it| {
        let ps = type_params(it);
        if ps.is_empty() {
            return false;
        }
        let (mut generic, mut asserted) = (HashSet::new(), Vec::new());
        walk(it, &mut |_, n| {
            let Node::Stmt(st) = n else { return };
            match &st.kind {
                StmtKind::Let {
                    pat: Pat::Bind(name),
                    rhs: Rhs::Call(c),
                    ..
                } if is_comparison(c) && c.targs.iter().any(|t| mentions(t, &ps)) => {
                    generic.insert(name.as_str());
                }
                StmtKind::Assert(Expr::Atom(Atom::Name(name, _))) => asserted.push(name.as_str()),
                _ => {}
            }
        });
        asserted.iter().any(|n| generic.contains(n))
    })
}

/// Whether a generic function or method of `m` indexes a dict or sorted dict at a key type that
/// mentions one of its type parameters (`std.dict.index[K, V]`, `m[key k: K]`): a missing key shows as its
/// static type says (R884, R1495), which only the instance tells, so the interpreter's erased
/// body would name `K` where native code shows the instance's key.
pub fn has_generic_key_index(m: &Module) -> bool {
    m.items.iter().any(|it| {
        let ps = type_params(it);
        if ps.is_empty() {
            return false;
        }
        let mut found = false;
        walk(it, &mut |_, n| {
            let keyed = |p: &Place| p.types().any(|t| mentions_ty(t, &ps));
            found |= match n {
                Node::Call(c) => {
                    matches!(
                        c.path.join(".").as_str(),
                        "std.dict.index" | "std.collections.sorted_dict.index"
                    ) && c.targs.first().is_some_and(|t| mentions(t, &ps))
                }
                Node::Arg(Arg::Place(p, _)) => keyed(p),
                Node::Stmt(s) => match &s.kind {
                    StmtKind::Assign { place, rhs, .. } => {
                        keyed(place) || rhs.place().is_some_and(keyed)
                    }
                    StmtKind::Let { rhs, .. } | StmtKind::Rhs(rhs) => {
                        rhs.place().is_some_and(keyed)
                    }
                    _ => false,
                },
                _ => false,
            };
        });
        found
    })
}

/// Whether `c` is a comparison whose result an `assert` message reads both sides of, as the
/// interpreter and native code find one: `eq`, `ne`, `lt`, `le`, `gt` or `ge`, bare or with a
/// type suffix (`eq_i64`).
fn is_comparison(c: &Call) -> bool {
    c.path.last().is_some_and(|f| {
        ["eq", "ne", "lt", "le", "gt", "ge"]
            .iter()
            .any(|p| f == p || f.strip_prefix(p).is_some_and(|r| r.starts_with('_')))
    })
}

/// The type parameters an item's bodies can name: a function's own, an impl's and its methods',
/// a trait's and its methods', and a trait default body's `Self`.
fn type_params(it: &Item) -> Vec<&str> {
    let (outer, fns): (&[TParam], &[FnDef]) = match &it.kind {
        ItemKind::Fn(d) | ItemKind::Gen(d) => (&[], std::slice::from_ref(d)),
        ItemKind::Impl(i) => (&i.tparams, &i.fns),
        ItemKind::Trait(t) => (&t.tparams, &t.sigs),
        _ => return Vec::new(),
    };
    let mut ps: Vec<&str> = outer
        .iter()
        .chain(fns.iter().flat_map(|d| &d.tparams))
        .map(|p| p.name.as_str())
        .collect();
    if matches!(it.kind, ItemKind::Trait(_)) {
        ps.push("Self");
    }
    ps
}

fn mentions(t: &TArg, ps: &[&str]) -> bool {
    matches!(t, TArg::Type(x) if mentions_ty(x, ps))
}

fn mentions_ty(t: &Type, ps: &[&str]) -> bool {
    match t {
        Type::Named(n) | Type::Dyn(n) => {
            (n.path.len() == 1 && ps.contains(&n.path[0].as_str()))
                || n.args.iter().any(|a| mentions(a, ps))
        }
        Type::Tuple(xs) | Type::Union(xs) => xs.iter().any(|x| mentions_ty(x, ps)),
        Type::Fn(f) => {
            f.params.iter().any(|(_, x)| mentions_ty(x, ps))
                || mentions_ty(&f.ret, ps)
                || f.fail.as_deref().is_some_and(|x| mentions_ty(x, ps))
        }
        Type::Refined { ty, .. } => mentions_ty(ty, ps),
    }
}

fn names_param(t: &TArg, ps: &[TParam]) -> bool {
    matches!(t, TArg::Type(Type::Named(n))
        if n.args.is_empty() && n.path.len() == 1 && ps.iter().any(|p| p.name == n.path[0]))
}

/// The intrinsics that sum their type argument's values.
const SUMS: &[&str] = &["std.iter.ops.sum", "std.itertools.accumulate"];

/// Whether a sum at `t` differs from an `int` sum on the interpreter: a float, or a fixed-width
/// integer other than `i64` (`i8` to `i128`, `u8` to `u128`, and the wide `iN` and `uN`), or a
/// `bigint`, whose empty sum is a `bigint` zero (#3566).
fn sums_apart(t: &TArg) -> bool {
    let TArg::Type(Type::Named(n)) = t else {
        return false;
    };
    let Some(name) = n
        .path
        .last()
        .filter(|_| n.args.is_empty() && n.path.len() == 1)
    else {
        return false;
    };
    match name.as_str() {
        "f64" | "f32" | "bigint" => true,
        "i64" => false,
        s => s.split_at_checked(1).is_some_and(|(sign, bits)| {
            matches!(sign, "i" | "u")
                && !bits.is_empty()
                && !bits.starts_with('0')
                && bits.bytes().all(|b| b.is_ascii_digit())
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SUM: &str = "fn sum[T: Type is Num](let xs: List[T]) -> T {\n\
         let t: Iter[T] = std.list.iter[T](let xs)\n let s: T = std.iter.ops.sum[T](let t)\n ret s\n}\n\
         fn total[T: Type is Num](let xs: List[T]) -> T {\n let s: T = sum[T](let xs)\n ret s\n}\n";

    fn sums(main: &str) -> bool {
        let src = format!(
            "module t\n{SUM}fn main(let xs: List[f64], let ns: List[i64]) -> Unit {{\n{main} ret ()\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        has_typed_generic_sums(&m.expect("parses"))
    }

    #[test]
    fn a_float_instance_of_a_generic_sum_needs_its_type() {
        assert!(sums(" let a: f64 = total[f64](let xs)\n"));
        assert!(sums(" let a: f64 = sum[f64](let xs)\n"));
        assert!(!sums(" let a: i64 = total[i64](let ns)\n"));
        assert!(!sums(""));
    }

    #[test]
    fn a_sized_integer_instance_of_a_generic_sum_needs_its_type() {
        // #2939: the sum of a `u64` or `i8` list is checked against its own range.
        let typed = |t: &str| {
            let src = format!(
                "module t\n{SUM}fn main(let xs: List[{t}]) -> Unit {{\n let a: {t} = total[{t}](let xs)\n ret ()\n}}\n"
            );
            let (m, d) = yan_core::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            has_typed_generic_sums(&m.expect("parses"))
        };
        for t in ["u64", "i8", "i128", "u128", "u7", "bigint"] {
            assert!(typed(t), "{t}");
        }
        assert!(!typed("i64"));
    }

    #[test]
    fn a_generic_assert_of_a_comparison_needs_its_type() {
        let asserts = |cmp: &str, assert: &str| {
            let src = format!(
                "module t\nfn check[T: Type is Eq](let a: T, let b: T) -> Unit {{\n\
                 let c: bool = {cmp}(let a, let b)\n{assert} ret ()\n}}\n"
            );
            let (m, d) = yan_core::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            has_generic_asserts(&m.expect("parses"))
        };
        assert!(asserts("std.cmp.eq[T]", " assert c\n"));
        assert!(!asserts("std.cmp.eq[T]", ""));
        assert!(!asserts("std.cmp.eq[i64]", " assert c\n"));
    }

    #[test]
    fn a_generic_dict_index_needs_its_key_type() {
        let indexes = |k: &str| {
            let src = format!(
                "module t\nfn at[K: Type is Hash](let d: Map[K, i64], let k: K) -> i64 {{\n\
                 let v: i64 = std.dict.index[{k}, i64](let d, let k)\n ret v\n}}\n"
            );
            let (m, d) = yan_core::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            has_generic_key_index(&m.expect("parses"))
        };
        assert!(indexes("K"));
        assert!(!indexes("Str"));
    }

    fn groups(items: &str) -> bool {
        let src = format!("module t\nrecord R {{ k: i64 }}\ntrait T {{\n{items}}}\n");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        has_generic_groups(&m.expect("parses"))
    }

    #[test]
    fn a_method_opening_a_group_at_its_own_parameter_needs_its_type() {
        // #3590: a generic method of a nongeneric impl, and a trait's default body.
        let open = |a: &str| {
            format!(
                "    fn open[A: Type](cap cluster: Cluster, let self: Self, let name: Str) -> Unit {{\n\
                 let g: Group[{a}] = std.cluster.group[{a}](cap cluster, let name)\n ret ()\n }}\n"
            )
        };
        let src = |a: &str| {
            let (m, d) = yan_core::parse(
                "t.yir",
                &format!(
                    "module t\nrecord R {{ k: i64 }}\ntrait T {{\n fn open[A: Type](cap cluster: Cluster, let self: Self, let name: Str) -> Unit\n}}\nimpl T for R {{\n{}}}\n",
                    open(a).replace("let self: Self", "let self: R")
                ),
            );
            assert!(d.is_empty(), "{d:?}");
            has_generic_groups(&m.expect("parses"))
        };
        assert!(src("A"));
        assert!(src("List[A]"));
        assert!(!src("R"));
        assert!(groups(&open("A")));
        assert!(groups(&open("Self")));
        assert!(!groups(&open("R")));
    }
}
