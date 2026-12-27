//! `@derive` of a std trait (10.4). A derive of `Eq`, `Ord`, `Hash`, `Show` or `Cli` leaves no
//! impl in Yan Core, so a `Derived(t)` mark prints it back. An item without marks (hand-written
//! `.yir`, `--bare`) prints each std derive its type needs for the raised module to elaborate to
//! the same Yan Core, read from what Yan Core obliges the type to implement: each supertrait of
//! a trait it has an impl of, each bound of a type parameter a call instantiates at it, and, for a
//! derive whose fields must implement the trait, the same trait of each module type a field
//! names. A std trait such as `Cli`, which Yan Core declares only because a name refers to it, is
//! derived only while the module declares it (R1351, R1367).

use super::*;
use yan_core::derive::{DERIVABLE, FIELD_TRAITS, std_supers};

/// The std calls raise prints as `==`, `!=` or an f-string piece, which elaboration lowers
/// without checking their bound: a type needs no derive for them.
const UNCHECKED: [&str; 3] = ["std.cmp.eq", "std.cmp.ne", "std.fmt.show"];

thread_local! {
    /// The std derives each type of the module being raised needs, in `DERIVABLE` order.
    static NEEDED: RefCell<HashMap<String, Vec<&'static str>>> = RefCell::default();
}

/// Records the std derives the types of `m` need, before its items are raised.
pub(super) fn declare(m: &y::Module, std: &dyn Std) {
    let needed = needed(m, std);
    NEEDED.with(|n| *n.borrow_mut() = needed);
}

/// The traits item `it` derives: its `Derived` marks, or with none to go by, the std derives
/// its type needs.
pub(super) fn traits(it: &y::Item, marks: &Marks) -> Vec<String> {
    let marked = marks.root(|m| match m {
        Mark::Derived(t) => Some(t.clone()),
        _ => None,
    });
    if marks.sourced {
        return marked;
    }
    let ty = match &it.kind {
        y::ItemKind::Record(r) => last(&r.path),
        y::ItemKind::Sum(s) => last(&s.path),
        _ => return Vec::new(),
    };
    NEEDED.with(|n| {
        let n = n.borrow();
        let got = n.get(&ty).map(Vec::as_slice).unwrap_or_default();
        got.iter().map(|t| (*t).to_owned()).collect()
    })
}

/// `@derive(..)` of `traits`, none when there are none.
pub(super) fn decorator(traits: &[String]) -> Option<Decorator> {
    (!traits.is_empty()).then(|| Decorator {
        span: AT,
        path: vec!["derive".into()],
        args: Some(
            traits
                .iter()
                .map(|t| Arg {
                    name: None,
                    kind: ArgKind::Expr(name(t)),
                    span: AT,
                })
                .collect(),
        ),
    })
}

/// Stops raise when `m` declares a derivable std trait that nothing raised refers to: the
/// raised module would not declare it, so its item hashes would differ (DL7).
pub(super) fn check(m: &y::Module, items: &[Item]) -> R<()> {
    for it in &m.items {
        let y::ItemKind::Trait(t) = &it.kind else {
            continue;
        };
        let tr = t.path.join(".");
        if !yan_core::trait_call::is_std_declaration(it)
            || !DERIVABLE.contains(&tr.as_str())
            || derived_by(items, &tr)
            || named(m, &tr)
        {
            continue;
        }
        return no(format!(
            "a `@derive({tr})` that no call names a type of, without marks"
        ));
    }
    Ok(())
}

/// Whether a raised item derives `tr`.
fn derived_by(items: &[Item], tr: &str) -> bool {
    items.iter().flat_map(|i| &i.decorators).any(|d| {
        d.path == ["derive"]
            && d.args.iter().flatten().any(
                |a| matches!(&a.kind, ArgKind::Expr(Expr { kind: ExprKind::Name(n), .. }) if n == tr),
            )
    })
}

/// Whether a bound, a supertrait or an impl of `m` other than the std declaration names `tr`.
fn named(m: &y::Module, tr: &str) -> bool {
    let is = |n: &y::Named| n.path.join(".") == tr;
    let bounded = |ps: &[y::TParam]| ps.iter().flat_map(|p| &p.bounds).any(is);
    m.items.iter().any(|it| match &it.kind {
        y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => bounded(&f.tparams),
        y::ItemKind::Record(r) => bounded(&r.tparams),
        y::ItemKind::Sum(s) => bounded(&s.tparams),
        y::ItemKind::Trait(t) => {
            !yan_core::trait_call::is_std_declaration(it)
                && (bounded(&t.tparams) || t.supers.iter().any(is))
        }
        y::ItemKind::Impl(i) => bounded(&i.tparams) || is(&i.trait_),
        _ => false,
    })
}

/// The module's records and sums by name, each with the types of its fields.
fn types(m: &y::Module) -> HashMap<String, Vec<&y::Type>> {
    m.items
        .iter()
        .filter_map(|it| match &it.kind {
            y::ItemKind::Record(r) => {
                Some((last(&r.path), r.fields.iter().map(|f| &f.ty).collect()))
            }
            y::ItemKind::Sum(s) => Some((
                last(&s.path),
                s.variants
                    .iter()
                    .flat_map(|v| v.fields.iter().flatten())
                    .map(|f| &f.ty)
                    .collect(),
            )),
            _ => None,
        })
        .collect()
}

/// The module type `t` names, with no type arguments.
fn module_type<'a>(t: &'a y::Type, types: &HashMap<String, Vec<&y::Type>>) -> Option<&'a str> {
    match t {
        y::Type::Named(y::Named { path, args }) if args.is_empty() => match path.as_slice() {
            [n] if types.contains_key(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// The module types inside field type `t` that a derive of a field trait checks too: the type
/// itself, and the elements of a list, set, option, map or tuple (E282).
fn field_types<'a>(t: &'a y::Type, types: &HashMap<String, Vec<&y::Type>>, out: &mut Vec<&'a str>) {
    if let Some(n) = module_type(t, types) {
        out.push(n);
        return;
    }
    match t {
        y::Type::Named(n @ y::Named { path, args }) => {
            if matches!(path.as_slice(), [p] if matches!(p.as_str(), "List" | "Set" | "Option" | "Map"))
                || yan_core::array::literal(n).is_some()
            {
                for a in args {
                    if let y::TArg::Type(t) = a {
                        field_types(t, types, out);
                    }
                }
            }
        }
        y::Type::Tuple(ts) => ts.iter().for_each(|t| field_types(t, types, out)),
        _ => {}
    }
}

/// The std derives each module type of `m` needs, in `DERIVABLE` order.
fn needed(m: &y::Module, std: &dyn Std) -> HashMap<String, Vec<&'static str>> {
    let types = types(m);
    let mut traits = HashMap::new();
    let mut fns = HashMap::new();
    let mut impls = HashSet::new();
    let mut declared = HashSet::new();
    for it in &m.items {
        match &it.kind {
            y::ItemKind::Trait(t) if yan_core::trait_call::is_std_declaration(it) => {
                declared.insert(t.path.join("."));
            }
            y::ItemKind::Trait(t) => {
                traits.insert(t.path.join("."), t);
            }
            y::ItemKind::Fn(f) => {
                fns.insert(f.path.join("."), f.tparams.as_slice());
            }
            y::ItemKind::Impl(i) => {
                if let Some(n) = module_type(&i.for_ty, &types) {
                    impls.insert((n.to_owned(), i.trait_.path.join(".")));
                }
            }
            _ => {}
        }
    }
    // What Yan Core obliges each module type to implement, as (type, trait).
    let mut want: Vec<(String, String)> = Vec::new();
    for (ty, tr) in &impls {
        want.push((ty.clone(), tr.clone()));
    }
    for it in &m.items {
        yan_core::path::walk(it, &mut |_, n| {
            let yan_core::path::Node::Call(c) = n else {
                return;
            };
            let path = c.path.join(".");
            let bounds: Vec<Vec<String>> = match fns.get(&path) {
                Some(ps) => bound_names(ps),
                None if path.starts_with("std.") && !UNCHECKED.contains(&path.as_str()) => {
                    std.bounds(&path)
                }
                None => return,
            };
            for (a, bs) in c.targs.iter().zip(bounds) {
                if let y::TArg::Type(t) = a
                    && let Some(n) = module_type(t, &types)
                {
                    want.extend(bs.into_iter().map(|b| (n.to_owned(), b)));
                }
            }
        });
    }
    // A module type instantiated at a module type, wherever a type is written: every value of
    // Yan Core is a parameter or a `let` with its type.
    let generic: HashMap<String, Vec<Vec<String>>> = m
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            y::ItemKind::Record(y::Record { path, tparams, .. })
            | y::ItemKind::Sum(y::Sum { path, tparams, .. }) => {
                Some((last(path), bound_names(tparams)))
            }
            _ => None,
        })
        .filter(|(_, bs)| bs.iter().any(|b| !b.is_empty()))
        .collect();
    if !generic.is_empty() {
        let mut at = |t: &y::Type| instances(t, &generic, &types, &mut want);
        for it in &m.items {
            match &it.kind {
                y::ItemKind::Fn(f) => at(&f.ret),
                y::ItemKind::Record(r) => r.fields.iter().for_each(|f| at(&f.ty)),
                y::ItemKind::Sum(s) => s
                    .variants
                    .iter()
                    .flat_map(|v| v.fields.iter().flatten())
                    .for_each(|f| at(&f.ty)),
                _ => {}
            }
            yan_core::path::walk(it, &mut |_, n| match n {
                yan_core::path::Node::Param(y::Param::Value { ty, .. }) => at(ty),
                yan_core::path::Node::Stmt(y::Stmt {
                    kind: y::StmtKind::Let { ty, .. },
                    ..
                }) => at(ty),
                _ => {}
            });
        }
    }
    let mut seen = HashSet::new();
    let mut out: HashMap<String, Vec<&'static str>> = HashMap::new();
    while let Some((ty, tr)) = want.pop() {
        if !seen.insert((ty.clone(), tr.clone())) {
            continue;
        }
        match traits.get(&tr) {
            Some(t) => want.extend(t.supers.iter().map(|s| (ty.clone(), s.path.join(".")))),
            None => want.extend(
                std_supers(&tr)
                    .iter()
                    .map(|s| (ty.clone(), (*s).to_owned())),
            ),
        }
        let Some(&d) = DERIVABLE.iter().find(|d| **d == tr) else {
            continue;
        };
        // A module trait of that name, a written impl, or a std trait the module does not
        // declare (`Cli` with no name referring to it) needs no derive.
        if traits.contains_key(&tr)
            || impls.contains(&(ty.clone(), tr.clone()))
            || (yan_core::trait_call::std_trait(&tr) && !declared.contains(&tr))
        {
            continue;
        }
        if FIELD_TRAITS.contains(&d) {
            let mut fields = Vec::new();
            for f in types.get(&ty).into_iter().flatten() {
                field_types(f, &types, &mut fields);
            }
            want.extend(fields.into_iter().map(|n| (n.to_owned(), tr.clone())));
        }
        out.entry(ty).or_default().push(d);
    }
    for ds in out.values_mut() {
        ds.sort_by_key(|d| DERIVABLE.iter().position(|x| x == d));
        // `Ord` gives `TotalOrd` by the same order (RFC 0169 D3), so it is not derived twice.
        if ds.contains(&"Ord") {
            ds.retain(|d| *d != "TotalOrd");
        }
    }
    out
}

/// The traits that bound each type parameter of `ps`, in order.
fn bound_names(ps: &[y::TParam]) -> Vec<Vec<String>> {
    ps.iter()
        .map(|p| p.bounds.iter().map(|b| b.path.join(".")).collect())
        .collect()
}

/// Each (type, trait) that an instance inside `t` of a module type with bounded parameters
/// obliges a module type argument to implement.
fn instances(
    t: &y::Type,
    generic: &HashMap<String, Vec<Vec<String>>>,
    types: &HashMap<String, Vec<&y::Type>>,
    want: &mut Vec<(String, String)>,
) {
    match t {
        y::Type::Named(y::Named { path, args }) | y::Type::Dyn(y::Named { path, args }) => {
            if let ([_], Some(bounds)) = (path.as_slice(), generic.get(&last(path))) {
                for (a, bs) in args.iter().zip(bounds) {
                    if let y::TArg::Type(a) = a
                        && let Some(m) = module_type(a, types)
                    {
                        want.extend(bs.iter().map(|b| (m.to_owned(), b.clone())));
                    }
                }
            }
            for a in args {
                if let y::TArg::Type(a) = a {
                    instances(a, generic, types, want);
                }
            }
        }
        y::Type::Tuple(ts) | y::Type::Union(ts) => {
            ts.iter().for_each(|t| instances(t, generic, types, want))
        }
        y::Type::Fn(f) => {
            f.params
                .iter()
                .for_each(|(_, t)| instances(t, generic, types, want));
            instances(&f.ret, generic, types, want);
        }
        y::Type::Refined { ty, .. } => instances(ty, generic, types, want),
    }
}
