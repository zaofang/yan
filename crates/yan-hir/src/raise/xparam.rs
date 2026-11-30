//! Extern parameters raised from Yan Core (12.1, 12.5): a bound count comes back as its default,
//! `count: u32 = len(params)`.

use yan_core::ast as y;

use super::{AT, R, ty};
use crate::*;

pub(super) fn raise(p: &y::XParam) -> R<XParam> {
    let name_expr = |n: &Name| Expr {
        kind: ExprKind::Name(n.clone()),
        span: AT,
        paren: false,
    };
    Ok(match p {
        y::XParam::Value { name, ty: t } => XParam {
            name: name.clone(),
            callback: None,
            ty: ty(t)?,
            ty_span: AT,
            default: None,
        },
        y::XParam::Callback {
            name,
            escaping,
            ty: f,
        } => XParam {
            name: name.clone(),
            callback: Some(if *escaping {
                Callback::Escaping
            } else {
                Callback::Scoped
            }),
            ty: ty(&y::Type::Fn(f.clone()))?,
            ty_span: AT,
            default: None,
        },
        y::XParam::Count { name, ty: t, views } => XParam {
            name: name.clone(),
            callback: None,
            ty: ty(t)?,
            ty_span: AT,
            default: Some(Expr {
                kind: ExprKind::Call(
                    Box::new(name_expr(&"len".to_owned())),
                    views
                        .iter()
                        .map(|v| Arg {
                            name: None,
                            kind: ArgKind::Expr(name_expr(v)),
                            span: AT,
                        })
                        .collect(),
                ),
                span: AT,
                paren: false,
            }),
        },
    })
}
