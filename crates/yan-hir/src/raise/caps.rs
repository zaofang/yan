//! Capabilities of a function as Yan Core has them: a `cap` parameter per binding of its `uses`,
//! with the binding's trait. A binding named after its trait's value class prints alone, `uses
//! kv`; any other prints with its trait, `uses Kv as cache` (7.1). An operation of a capability
//! trait the module declares takes the binding as `self` in Yan Core, `get(let cache, let k)`,
//! and prints as a method call on it, `cache.get(k)`, the only form that reaches it.

use super::*;

thread_local! {
    /// The `cap` parameters of the function being raised: its binding and its trait.
    static BOUND: RefCell<HashMap<String, String>> = RefCell::default();
}

/// Records `f`'s `cap` parameters, before its contracts and body are raised.
pub(super) fn enter(f: &y::FnDef) {
    let bound = f
        .params
        .iter()
        .filter_map(|p| match p {
            y::Param::Cap { name, ty } if let [t] = ty.path.as_slice() => {
                Some((name.clone(), t.clone()))
            }
            _ => None,
        })
        .collect();
    BOUND.with(|b| *b.borrow_mut() = bound);
}

/// The `uses` entry of a `cap` parameter `name` of trait `ty`.
pub(super) fn cap_ref(name: &str, ty: &y::Named) -> CapRef {
    match ty.path.as_slice() {
        [t] if ty.args.is_empty() && yan_core::facts::capability_type(name) != *t => CapRef {
            path: vec![t.clone()],
            alias: Some(name.to_owned()),
        },
        _ => CapRef {
            path: vec![name.to_owned()],
            alias: None,
        },
    }
}

/// Whether `c` is an operation of a capability trait the module declares, called on a binding
/// of the function being raised: its first argument names the binding, and the trait declares
/// the operation with `self` first.
pub(super) fn operation(c: &y::Call, fns: &HashMap<String, Vec<String>>) -> bool {
    let ([op], Some(y::Arg::Value(_, y::Atom::Name(b, _), _))) =
        (c.path.as_slice(), c.args.first())
    else {
        return false;
    };
    BOUND.with(|bound| {
        bound.borrow().get(b).is_some_and(|t| {
            fns.get(&format!("{t}.{op}"))
                .is_some_and(|ps| ps.first().is_some_and(|p| p == "self"))
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(t: &str) -> y::Named {
        y::Named {
            path: vec![t.into()],
            args: Vec::new(),
        }
    }

    #[test]
    fn a_binding_prints_with_its_trait_only_when_renamed() {
        let plain = cap_ref("http_client", &named("HttpClient"));
        assert_eq!(
            (plain.path, plain.alias),
            (vec!["http_client".into()], None)
        );
        let renamed = cap_ref("cache", &named("Kv"));
        assert_eq!(
            (renamed.path, renamed.alias),
            (vec!["Kv".into()], Some("cache".into()))
        );
    }
}
