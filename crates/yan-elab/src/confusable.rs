//! W801: two names in one scope that read alike (13.1). Identifiers are ASCII, so the confusables
//! of UTS #39 that remain are `l`, `I` and `1`; `O` and `0`; `rn` and `m`; `vv` and `w`.

use std::collections::HashMap;

use yan_diag::Span;
use yan_hir as j;

use crate::Cx;
use crate::blocks;

fn skeleton(name: &str) -> String {
    name.replace("rn", "m")
        .replace("vv", "w")
        .replace(['I', '1'], "l")
        .replace('O', "0")
}

type Scope = HashMap<String, String>;

fn declare(scope: &mut Scope, name: &str, at: Span, item: &str, cx: &mut Cx) {
    let key = skeleton(name);
    match scope.get(&key) {
        Some(first) if first != name => cx.warn(
            "W801",
            at,
            item,
            yan_diag::message("W801", &[("name", name), ("first", first)]),
        ),
        Some(_) => {}
        None => {
            scope.insert(key, name.to_string());
        }
    }
}

fn binds(stmts: &[j::Stmt], scope: &mut Scope, item: &str, cx: &mut Cx) {
    for s in stmts {
        if let j::StmtKind::Bind {
            target,
            target_span,
            ..
        } = &s.kind
        {
            declare(scope, target, *target_span, item, cx);
        }
        for b in blocks::children(s) {
            binds(b, scope, item, cx);
        }
    }
}

pub(crate) fn check(items: &[j::Item], cx: &mut Cx) {
    let mut module = Scope::new();
    for it in items {
        if matches!(it.kind, j::ItemKind::Impl(_) | j::ItemKind::Verbatim(_)) {
            continue;
        }
        declare(&mut module, it.kind.name(), it.name_span, "", cx);
    }
    for f in blocks::funcs(items) {
        let mut scope = module.clone();
        for p in &f.params {
            if let j::Param::Value { name, span, .. } = p {
                declare(&mut scope, name, *span, &f.name, cx);
            }
        }
        if let Some(b) = &f.body {
            binds(&b.stmts, &mut scope, &f.name, cx);
        }
    }
}
