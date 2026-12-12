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

/// Whether a generic function of `m` opens a cluster group at a type that mentions one of its own
/// type parameters: the group's element type identity (R1450) is that parameter's instance, which
/// the interpreter's erased body cannot spell.
pub fn has_generic_groups(m: &Module) -> bool {
    m.items.iter().any(|it| {
        let (ItemKind::Fn(d) | ItemKind::Gen(d)) = &it.kind else {
            return false;
        };
        if d.tparams.is_empty() {
            return false;
        }
        let mut found = false;
        walk(it, &mut |_, n| {
            if let Node::Call(c) = n
                && c.path.join(".") == "std.cluster.group"
                && c.targs.iter().any(|t| mentions(t, &d.tparams))
            {
                found = true;
            }
        });
        found
    })
}

fn mentions(t: &TArg, ps: &[TParam]) -> bool {
    fn ty(t: &Type, ps: &[TParam]) -> bool {
        match t {
            Type::Named(n) | Type::Dyn(n) => {
                (n.path.len() == 1 && ps.iter().any(|p| p.name == n.path[0]))
                    || n.args.iter().any(|a| mentions(a, ps))
            }
            Type::Tuple(xs) | Type::Union(xs) => xs.iter().any(|x| ty(x, ps)),
            Type::Fn(f) => {
                f.params.iter().any(|(_, x)| ty(x, ps))
                    || ty(&f.ret, ps)
                    || f.fail.as_deref().is_some_and(|x| ty(x, ps))
            }
            Type::Refined { ty: x, .. } => ty(x, ps),
        }
    }
    matches!(t, TArg::Type(x) if ty(x, ps))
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
}
