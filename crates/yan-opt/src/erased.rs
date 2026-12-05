//! Where the interpreter's erased types change a result, so that a module must run
//! monomorphized there too (#2925).

use std::collections::HashSet;

use yan_core::ast::*;
use yan_core::path::{Node, walk};

/// Whether `m` sums a type parameter's values in a generic function that some call instantiates
/// at `f64` or `f32`. The interpreter erases types, so inside the generic function an empty sum
/// cannot tell a float input from an integer one; the float's empty sum is `+0.0` (R1406). In
/// the monomorphized module that sum's type argument is concrete.
pub fn has_float_generic_sums(m: &Module) -> bool {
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
    // A generic function sums when it calls `std.iter.ops.sum` at one of its own parameters, or
    // a summing function with a type argument that names one.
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
                (callee == "std.iter.ops.sum" || summing.contains(&callee))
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
                && c.targs.iter().any(is_float)
            {
                found = true;
            }
        });
    }
    found
}

fn names_param(t: &TArg, ps: &[TParam]) -> bool {
    matches!(t, TArg::Type(Type::Named(n))
        if n.args.is_empty() && n.path.len() == 1 && ps.iter().any(|p| p.name == n.path[0]))
}

fn is_float(t: &TArg) -> bool {
    matches!(t, TArg::Type(Type::Named(n))
        if n.args.is_empty() && matches!(n.path.last().map(String::as_str), Some("f64" | "f32")))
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
        has_float_generic_sums(&m.expect("parses"))
    }

    #[test]
    fn a_float_instance_of_a_generic_sum_needs_its_type() {
        assert!(sums(" let a: f64 = total[f64](let xs)\n"));
        assert!(sums(" let a: f64 = sum[f64](let xs)\n"));
        assert!(!sums(" let a: i64 = total[i64](let ns)\n"));
        assert!(!sums(""));
    }
}
