//! Statement nesting shared by the module-level lints.

use yan_hir as j;

/// The statement lists directly inside `s`.
pub(crate) fn children(s: &j::Stmt) -> Vec<&[j::Stmt]> {
    use j::StmtKind as K;
    match &s.kind {
        K::If { arms, els } => arms
            .iter()
            .map(|(_, b)| b.stmts.as_slice())
            .chain(els.iter().map(|b| b.stmts.as_slice()))
            .collect(),
        K::While { body, .. } | K::For { body, .. } | K::StageFor { body, .. } => vec![body],
        K::With { body, .. } => vec![&body.stmts],
        K::Unsafe(b) => vec![b],
        K::Par {
            body: j::ParBody::Block(b),
            ..
        } => vec![b],
        K::Par {
            body: j::ParBody::For { body, .. },
            ..
        } => vec![body],
        K::Match { cases, .. } => cases.iter().map(|c| c.body.stmts.as_slice()).collect(),
        K::StageIf { then, els, .. } => std::iter::once(then.as_slice())
            .chain(els.iter().map(Vec::as_slice))
            .collect(),
        _ => Vec::new(),
    }
}

/// Every function of a module, including impl methods.
pub(crate) fn funcs(items: &[j::Item]) -> impl Iterator<Item = &j::FuncDef> {
    items.iter().flat_map(|it| match &it.kind {
        j::ItemKind::Func(f) => vec![f],
        j::ItemKind::Impl(i) => i.fns.iter().map(|(_, f)| f).collect(),
        _ => Vec::new(),
    })
}
