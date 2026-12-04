//! A call through a bound names the trait in Yan Core, `Same.same(let x, let y)` (#2679); the
//! surfaces write it as a method call on its first argument, `x.same(y)`, the one form that
//! resolves to the bound ahead of a function of the module of the same name (17.2, R1028).

use super::*;

/// The parameter names of each function a trait of `m` declares, by its call path `Same.same`,
/// receiver first.
pub(super) fn signatures(m: &y::Module) -> HashMap<String, Vec<String>> {
    let mut out = HashMap::new();
    for it in &m.items {
        let y::ItemKind::Trait(t) = &it.kind else {
            continue;
        };
        for f in &t.sigs {
            let names = f
                .params
                .iter()
                .filter_map(|p| match p {
                    y::Param::Value { name, .. } => Some(name.clone()),
                    y::Param::Cap { .. } => None,
                })
                .collect();
            out.insert(format!("{}.{}", t.path.join("."), f.path.join(".")), names);
        }
    }
    out
}

/// Whether `c` calls a trait's function through a bound: a trait of the module, whose functions
/// take `self` first, or one of the std sources.
pub(super) fn through_trait(c: &y::Call, fns: &HashMap<String, Vec<String>>) -> bool {
    let Some((_, tr)) = c.path.split_last() else {
        return false;
    };
    match fns.get(&c.path.join(".")) {
        Some(ps) => !tr.is_empty() && ps.first().is_some_and(|p| p == "self"),
        None => tr.len() == 1 && yan_core::trait_call::std_trait(&tr[0]),
    }
}

/// Whether `c` calls a trait's function on a type with no path of its own (`int`, a `list`):
/// Yan Core names the function alone, `into(let x)`, which no function of the module and no
/// local `locals` binds, so it can only be a method written `x.into()`.
pub(super) fn unqualified(
    c: &y::Call,
    fns: &HashMap<String, Vec<String>>,
    locals: &HashMap<String, y::Type>,
) -> bool {
    let [m] = c.path.as_slice() else {
        return false;
    };
    !fns.contains_key(m)
        && !locals.contains_key(m)
        && fns.iter().any(|(k, ps)| {
            k.rsplit_once('.').is_some_and(|(_, f)| f == m)
                && ps.first().is_some_and(|p| p == "self")
        })
}

/// `x.m(rest)` for the raised arguments of a call through a trait; the path form when there is
/// no receiver to put first.
pub(super) fn method_form(c: &y::Call, mut args: Vec<Arg>) -> Expr {
    let Some(m) = c.path.last().filter(|_| !args.is_empty()) else {
        return call(path_expr(&c.path), args);
    };
    let recv = match args.remove(0).kind {
        ArgKind::Expr(x) | ArgKind::Ref(x) | ArgKind::Become(x) => x,
    };
    call(attr(recv, m), args)
}

#[cfg(test)]
mod tests {
    use super::*;

    struct NoStd;
    impl Std for NoStd {
        fn inserted(&self, _: &str) -> bool {
            false
        }
        fn type_module(&self, _: &str) -> Option<String> {
            None
        }
        fn params(&self, _: &str) -> Option<Vec<StdParam>> {
            None
        }
        fn returns_value(&self, _: &str) -> bool {
            false
        }
        fn bounds(&self, _: &str) -> Vec<Vec<String>> {
            Vec::new()
        }
    }

    /// The callee and arguments of the call `f` returns, as `x.m(a)` or `p.m(a)`.
    fn returned_call(h: &Module, f: &str) -> String {
        let body = h
            .items
            .iter()
            .find_map(|i| match &i.kind {
                ItemKind::Func(d) if d.name == f => d.body.clone(),
                _ => None,
            })
            .expect("the function");
        let text = format!("{body:?}");
        let attr = text.find("Attr(").expect("a method call");
        text[attr..].chars().take(120).collect()
    }

    #[test]
    fn a_call_through_a_trait_raises_as_a_method_call() {
        let src = "module m\n\ntrait Same {\n    fn same(let self: Self, let other: Self) -> bool\n}\n\n\
                   fn same(let a: i64, let b: i64) -> bool {\n    ret false\n}\n\n\
                   fn eq2[T: Type is Same](let x: T, let y: T) -> bool {\n    \
                   let r: bool = Same.same(let x, let y)\n    ret r\n}\n\n\
                   fn wide[T: Type is Sched](let x: T) -> i64 {\n    \
                   let r: i64 = Sched.width(let x)\n    ret r\n}\n";
        let (m, d) = yan_core::parse("m.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let h = super::super::raise(&m.expect("parses"), &TriviaTable::default(), &NoStd)
            .expect("raises")
            .module;
        let eq2 = returned_call(&h, "eq2");
        assert!(
            eq2.contains("Name(\"x\")") && eq2.contains("\"same\""),
            "{eq2}"
        );
        let wide = returned_call(&h, "wide");
        assert!(
            wide.contains("Name(\"x\")") && wide.contains("\"width\""),
            "{wide}"
        );
    }
}
