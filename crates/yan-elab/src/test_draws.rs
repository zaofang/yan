//! Property tests whose parameters name their generators (18.4, R301; RFC 0131 D3). The default
//! `e` of parameter `p` of `test_f` becomes the function `test_f._yan_p`, which draws the
//! argument: `gen.drawn(e)` when `e` is a `Gen`, else `e`. In Yan Core the test names it,
//! `@draws(p = test_f._yan_p)`, so the test's hash covers its generators (R300).

use yan_core::arbitrary::draw_name;
use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;

use crate::package::{Homes, own_name};

/// A parameter of a test that has a default.
struct Drawn<'a> {
    name: &'a str,
    span: Span,
    ty: &'a j::Type,
    default: &'a j::Expr,
}

/// Each parameter of the test `f` with a default, or none when `f` is no test.
fn drawn(f: &j::FuncDef) -> impl Iterator<Item = Drawn<'_>> {
    let test = own_name(&f.name).starts_with("test_");
    (f.params.iter())
        .filter(move |_| test)
        .filter_map(|p| match p {
            j::Param::Value {
                name,
                span,
                ty,
                default: Some(default),
                ..
            } => Some(Drawn {
                name,
                span: *span,
                ty,
                default,
            }),
            _ => None,
        })
}

/// Adds the functions that draw the arguments of the tests of `m`; their homes go in `homes`.
pub(crate) fn add(m: &mut j::Module, homes: &mut Homes) {
    let mut more = Vec::new();
    for it in &m.items {
        let j::ItemKind::Func(f) = &it.kind else {
            continue;
        };
        for d in drawn(f) {
            let name = draw_name(&f.name, d.name);
            if let Some(h) = homes.get(&f.name).cloned() {
                homes.insert(name.clone(), h);
            }
            let body = j::Stmt {
                kind: j::StmtKind::Return(Some(d.default.clone())),
                span: d.default.span,
            };
            more.push(j::Item {
                decorators: Vec::new(),
                vis: it.vis,
                kind: j::ItemKind::Func(j::FuncDef {
                    unsafe_at: None,
                    name,
                    name_span: d.span,
                    tparams: Vec::new(),
                    params: Vec::new(),
                    ret: Some(j::RetType {
                        ty: Some(d.ty.clone()),
                        fail: Vec::new(),
                        from: Vec::new(),
                    }),
                    uses: None,
                    body: Some(j::Body {
                        doc: None,
                        contracts: Vec::new(),
                        stmts: vec![body],
                    }),
                    infer_fail: false,
                }),
                span: it.span,
                name_span: d.span,
            });
        }
    }
    m.items.append(&mut more);
}

/// The attribute of a test that names the functions that draw its arguments.
pub(crate) fn attr(it: &j::Item) -> Option<y::Attr> {
    let j::ItemKind::Func(f) = &it.kind else {
        return None;
    };
    let args: Vec<y::AttrArg> = drawn(f)
        .map(|d| y::AttrArg {
            name: Some(d.name.into()),
            value: y::ConstVal::Path {
                path: draw_name(&f.name, d.name)
                    .split('.')
                    .map(Into::into)
                    .collect(),
                fields: None,
            },
        })
        .collect();
    (!args.is_empty()).then(|| y::Attr {
        name: yan_core::arbitrary::DRAWS.into(),
        args: Some(args),
    })
}
