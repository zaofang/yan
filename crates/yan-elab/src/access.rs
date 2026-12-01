//! `@access` claims on extern and `@kernel` functions (11.2, R627, R952, R955): the binding rules
//! of RFC 0052 D1 and the halos of RFC 0055 D3.

use std::collections::HashSet;

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;

use crate::ty::Ty;
use crate::{Cx, R, unsupported};

fn literal(e: &j::Expr) -> Option<u64> {
    match &e.kind {
        j::ExprKind::Lit(j::Lit::Int(s)) => s.parse().ok(),
        _ => None,
    }
}

/// `@errno(-1)` or `@errno(null)` in Core; `None` for the bare form.
fn slot_condition(d: &j::Decorator) -> Option<Vec<y::AttrArg>> {
    let e = arg_expr(d.args.as_deref()?.first()?)?;
    let value = match &e.kind {
        j::ExprKind::Lit(j::Lit::Int(v)) => y::ConstVal::Lit(y::Literal::Int(v.clone())),
        j::ExprKind::Unary("-", x) => match &x.kind {
            j::ExprKind::Lit(j::Lit::Int(v)) => y::ConstVal::Lit(y::Literal::Int(format!("-{v}"))),
            _ => return None,
        },
        _ => y::ConstVal::Path {
            path: vec!["null".into()],
            fields: None,
        },
    };
    Some(vec![y::AttrArg { name: None, value }])
}

fn arg_expr(a: &j::Arg) -> Option<&j::Expr> {
    match &a.kind {
        j::ArgKind::Expr(e) => Some(e),
        _ => None,
    }
}

/// The region in Core, or why it is malformed for an operand of `rank` axes. `rows`, `cols` and
/// `tile` take an optional `halo: h`, except on `out` (R955).
fn region(e: &j::Expr, rank: usize, out: bool) -> Result<y::ConstVal, String> {
    let path = |n: &str| vec![n.to_owned()];
    let lit = |n: u64| y::ConstVal::Lit(y::Literal::Int(n.to_string()));
    let pos = |v| y::AttrArg {
        name: None,
        value: v,
    };
    match &e.kind {
        j::ExprKind::Name(n) if n == "elementwise" || n == "whole" => Ok(y::ConstVal::Path {
            path: path(n),
            fields: None,
        }),
        j::ExprKind::Call(f, args) => {
            let f = match &f.kind {
                j::ExprKind::Name(n) => n.clone(),
                _ => String::new(),
            };
            let (halo, rest): (Vec<_>, Vec<_>) =
                args.iter().partition(|a| a.name.as_deref() == Some("halo"));
            if !matches!(f.as_str(), "rows" | "cols" | "tile") {
                return Err(match (f.as_str(), halo.is_empty()) {
                    ("elementwise" | "whole", false) => {
                        yan_diag::message("access.takes_halo", &[("f", &f.to_string())])
                    }
                    _ => yan_diag::message("access.region", &[("f", &f.to_string())]),
                });
            }
            if rest.iter().any(|a| a.name.is_some()) {
                return Err(yan_diag::message("access.halo_one_named", &[]));
            }
            let halo = match halo.as_slice() {
                [] => None,
                [_] if out => return Err(yan_diag::message("access.out_takes_halo", &[])),
                [h] => match arg_expr(h).and_then(literal) {
                    Some(n) => Some(n),
                    None => return Err(yan_diag::message("access.halo_non_negative", &[])),
                },
                _ => return Err(yan_diag::message("access.halo_given_twice", &[])),
            };
            let ints: Vec<Option<u64>> =
                rest.iter().map(|a| arg_expr(a).and_then(literal)).collect();
            let mut bound: Vec<y::AttrArg> = match (f.as_str(), ints.as_slice()) {
                ("rows" | "cols", [Some(axis)]) if (*axis as usize) < rank => vec![pos(lit(*axis))],
                ("rows" | "cols", [Some(axis)]) => {
                    return Err(yan_diag::message(
                        "access.axis_below_operand",
                        &[("axis", &axis.to_string()), ("rank", &rank.to_string())],
                    ));
                }
                ("tile", [Some(m), Some(n)]) if *m > 0 && *n > 0 => {
                    vec![pos(lit(*m)), pos(lit(*n))]
                }
                ("tile", [Some(_), Some(_)]) => {
                    return Err(yan_diag::message("access.tile_sizes_positive", &[]));
                }
                _ => {
                    return Err(yan_diag::message(
                        "access.takes_integer_literals",
                        &[("f", &f.to_string())],
                    ));
                }
            };
            bound.extend(halo.map(|h| y::AttrArg {
                name: Some("halo".into()),
                value: lit(h),
            }));
            Ok(y::ConstVal::Call(path(&f), bound))
        }
        _ => Err(yan_diag::message("access.expected_elementwise_rows", &[])),
    }
}

/// Checks the claims on one extern function and returns them as Core attributes.
pub(crate) fn lower(
    func: &str,
    attrs: &[j::Decorator],
    params: &[(&str, &Ty)],
    ret: &Ty,
    at: Span,
    cx: &mut Cx,
) -> R<Vec<y::Attr>> {
    let mut out = Vec::new();
    for d in attrs {
        // `@stack` is read by the profile check (E321), not lowered; `@thread_affine` on an item
        // is E921 at collection.
        if d.path == ["stack"] || d.path == ["thread_affine"] {
            continue;
        }
        // The check (E923) accepted the marker; Core keeps its condition (RFC 0135 D1).
        if let [m] = d.path.as_slice()
            && crate::ffi::SLOTS.contains(&m.as_str())
        {
            out.push(y::Attr {
                name: m.clone(),
                args: slot_condition(d),
            });
            continue;
        }
        if d.path != ["access"] {
            return unsupported(yan_diag::message("E017.attributes_other_than", &[]));
        }
        let mut seen = HashSet::new();
        let mut bound = Vec::new();
        let fail = |cx: &mut Cx, msg: String| cx.err("E284", at, func, msg);
        for a in d.args.iter().flatten() {
            let Some(label) = &a.name else {
                fail(cx, yan_diag::message("E284.access_binds_operands", &[]));
                continue;
            };
            let operand = if label == "out" {
                Some(ret)
            } else {
                params.iter().find(|(n, _)| n == label).map(|(_, t)| *t)
            };
            let Some(t) = operand else {
                fail(
                    cx,
                    yan_diag::message("E284.access_names_which", &[("label", &label.to_string())]),
                );
                continue;
            };
            if !seen.insert(label.clone()) {
                fail(
                    cx,
                    yan_diag::message("E284.access_names_twice", &[("label", &label.to_string())]),
                );
                continue;
            }
            let rank = match t {
                Ty::Array(axes, _) => axes.len(),
                _ if label == "out" && *t != Ty::Unit => 0,
                _ => {
                    fail(
                        cx,
                        yan_diag::message("E284.array_operand", &[("label", &label.to_string())]),
                    );
                    continue;
                }
            };
            match arg_expr(a).map(|e| region(e, rank, label == "out")) {
                Some(Ok(v)) => bound.push(y::AttrArg {
                    name: Some(label.clone()),
                    value: v,
                }),
                Some(Err(m)) => fail(cx, format!("`{label}`: {m}")),
                None => fail(
                    cx,
                    yan_diag::message("E284.expected_region", &[("label", &label.to_string())]),
                ),
            }
        }
        let needed = params
            .iter()
            .filter(|(_, t)| matches!(t, Ty::Array(..)))
            .map(|(n, _)| *n)
            .chain((*ret != Ty::Unit).then_some("out"));
        for n in needed {
            if !seen.contains(n) {
                fail(cx, yan_diag::message("E284.access_does_bind", &[("n", n)]));
            }
        }
        out.push(y::Attr {
            name: "access".into(),
            args: Some(bound),
        });
    }
    Ok(out)
}
