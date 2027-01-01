//! The `pre` clauses of a subscript (4.4, 8.5). A use of a subscript is its body in place, so its
//! clauses are those of a function with its parameters, which every use calls first.

use super::*;

/// The function that checks the clauses of the subscript `name`, in the impl of `Index` for `on`
/// or free.
pub(crate) fn check_name(on: Option<&str>, name: &str) -> String {
    on.map_or_else(|| format!("{name}__pre"), |on| format!("{on}__{name}__pre"))
}

/// The names of the parameters that the check of `f` has: a parameter that no clause reads starts
/// with `_`, which is no reason for a warning at the subscript.
pub(crate) fn param_names(f: &j::FuncDef) -> Vec<String> {
    let mut read = Vec::new();
    for c in f.body.iter().flat_map(|b| &b.contracts) {
        if let j::Contract::Pre(e) = c {
            crate::lower::subscript::names_in(e, &mut read);
        }
    }
    let name = |p: &j::Param| match p {
        j::Param::Value { name, .. } if read.contains(name) => Some(name.clone()),
        j::Param::Value { name, .. } => Some(format!("_{name}")),
        _ => None,
    };
    f.params.iter().filter_map(name).collect()
}

/// Adds the check of each subscript of `m` that has a `pre`. Another clause is refused: a use has
/// no return where a `post` could hold.
pub(crate) fn expand(m: &mut j::Module, cx: &mut Cx) -> R<()> {
    let mut items = Vec::with_capacity(m.items.len());
    for it in std::mem::take(&mut m.items) {
        let check = match &it.kind {
            j::ItemKind::Sub(f) => check(f, None, &check_name(None, &f.name))?,
            j::ItemKind::Impl(i) => match i.subs.as_slice() {
                [(_, f)] => match &i.for_ty {
                    j::Type::Named { path, .. } => {
                        let name = check_name(Some(&path.join(".")), &f.name);
                        check(f, Some(&i.for_ty), &name)?
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        if let Some(f) = check {
            // An impl of `Index` is where its type is (10.2).
            let home = match &it.kind {
                j::ItemKind::Impl(j::Impl {
                    for_ty: j::Type::Named { path, .. },
                    ..
                }) => cx.links.homes.get(&path.join(".")),
                k => cx.links.homes.get(k.name()),
            };
            if let Some(home) = home.cloned() {
                cx.links.homes.insert(f.name.clone(), home);
            }
            items.push(j::Item {
                decorators: Vec::new(),
                vis: it.vis,
                span: it.span,
                name_span: it.name_span,
                kind: j::ItemKind::Func(f),
            });
        }
        items.push(it);
    }
    m.items = items;
    Ok(())
}

/// The function `name` that gives `True` when the clauses of `f` hold, `self` of type `on`.
fn check(f: &j::FuncDef, on: Option<&j::Type>, name: &str) -> R<Option<j::FuncDef>> {
    let Some(body) = f.body.as_ref().filter(|b| !b.contracts.is_empty()) else {
        return Ok(None);
    };
    if (body.contracts.iter()).any(|c| !matches!(c, j::Contract::Pre(_))) {
        return unsupported(yan_diag::message("E017.subscript_clause", &[]));
    }
    let mut out = f.clone();
    out.name = name.to_owned();
    let mut names = param_names(f).into_iter();
    for (i, p) in out.params.iter_mut().enumerate() {
        if let j::Param::Value { conv, ty, name, .. } = p {
            *conv = None;
            *name = names.next().expect("one for each value parameter");
            if let (0, Some(on)) = (i, on) {
                *ty = on.clone();
            }
        }
    }
    out.ret = Some(j::RetType {
        ty: Some(j::Type::Named {
            path: vec!["bool".to_owned()],
            args: Vec::new(),
        }),
        fail: Vec::new(),
        from: Vec::new(),
    });
    let yes = j::Expr {
        kind: j::ExprKind::Lit(j::Lit::Bool(true)),
        span: f.name_span,
        paren: false,
    };
    out.body = Some(j::Body {
        doc: None,
        contracts: body.contracts.clone(),
        stmts: vec![j::Stmt {
            kind: j::StmtKind::Return(Some(yes)),
            span: f.name_span,
        }],
    });
    Ok(Some(out))
}
