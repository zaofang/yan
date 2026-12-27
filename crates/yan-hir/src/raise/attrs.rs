//! Attributes raised from Yan Core with their arguments: `@layout(ordered, packed(2))`.

use super::*;

pub(super) fn decorator(a: &y::Attr) -> R<Decorator> {
    let args = match &a.args {
        Some(xs) => Some(xs.iter().map(arg).collect::<R<_>>()?),
        None => None,
    };
    Ok(Decorator {
        path: vec![a.name.clone()],
        args,
        span: AT,
    })
}

fn arg(a: &y::AttrArg) -> R<Arg> {
    Ok(Arg {
        name: a.name.clone(),
        kind: ArgKind::Expr(value(&a.value)?),
        span: AT,
    })
}

fn value(v: &y::ConstVal) -> R<Expr> {
    Ok(match v {
        y::ConstVal::Path { path, fields: None } if let [n] = path.as_slice() => name(n),
        y::ConstVal::Call(f, xs) if let [n] = f.as_slice() => e(ExprKind::Call(
            Box::new(name(n)),
            xs.iter().map(arg).collect::<R<_>>()?,
        )),
        y::ConstVal::Lit(y::Literal::Int(n)) => e(ExprKind::Lit(Lit::Int(n.clone()))),
        y::ConstVal::Lit(y::Literal::Str(t)) => e(ExprKind::Lit(Lit::Str {
            prefix: String::new(),
            value: t.clone(),
        })),
        _ => return no("this attribute argument"),
    })
}
