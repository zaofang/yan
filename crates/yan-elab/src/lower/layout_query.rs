//! `core.mem` (5.2, RFC 0083 D3): `size_of`, `align_of` and `offset_of` of a written type fold to
//! their value here, so every backend gives the target's layout. A `Type` value goes to the
//! stage-0 intrinsic instead.

use super::*;
use yan_core::target::Target;
use yan_mir::layout::{NoLayout, fixed};

impl Lower<'_, '_, '_> {
    /// The folded call, or `None` when the type argument is not written in place.
    pub(super) fn mem_call(
        &mut self,
        f: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<Option<(Rhs, Ty, Option<Ty>)>> {
        if !matches!(f, "size_of" | "align_of" | "offset_of") {
            return Ok(None);
        }
        let Some((jt, span)) = args.first().and_then(|a| match &a.kind {
            j::ArgKind::Expr(e) if a.name.is_none() => Some((self.type_expr(e)?, e.span)),
            _ => None,
        }) else {
            return Ok(None);
        };
        let field = match (f, args.get(1).map(|a| &a.kind)) {
            (
                "offset_of",
                Some(j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                    span,
                    ..
                })),
            ) => Some((value.clone(), *span)),
            ("offset_of", _) => return Ok(None),
            _ => None,
        };
        let t = self.g.ty(&jt, self.cx, span)?.core();
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        let text = yan_core::type_text(&t);
        let l = match fixed(&|n| self.g.decl(n), Target::current(), &t) {
            Ok(l) => l,
            Err(NoLayout::Default) if self.cx.ffi || self.cx.std => {
                match yan_mir::default_layout(&|n| self.g.decl(n), &t) {
                    Ok(l) => l,
                    Err(why) => {
                        return unsupported(yan_diag::message(
                            "E017.layout_type_default",
                            &[("text", &text.to_string()), ("why", &why)],
                        ));
                    }
                }
            }
            Err(NoLayout::Default) => {
                let msg = yan_diag::message("E914", &[("text", &text.to_string())]);
                self.err("E914", span, msg);
                return Ok(Some(err));
            }
            Err(NoLayout::Resource) => {
                return unsupported("fixed layout exceeds the compiler's resource limits");
            }
            Err(NoLayout::None) => {
                self.err(
                    "E915",
                    span,
                    yan_diag::message("E915", &[("text", &text.to_string())]),
                );
                return Ok(Some(err));
            }
        };
        let n = match field {
            None if f == "size_of" => l.size,
            None => l.align,
            Some((name, fspan)) => {
                let names = match self.g.decl(&path_of(&t)).map(|d| d.body) {
                    Some(yan_core::facts::Body::Record(fs)) if !l.offsets.is_empty() => {
                        fs.into_iter().map(|(n, _)| n).collect()
                    }
                    _ => Vec::new(),
                };
                let Some(k) = names.iter().position(|n| *n == name) else {
                    let msg = yan_diag::message(
                        "layout_query.field",
                        &[("text", &text.to_string()), ("name", &name.to_string())],
                    );
                    self.err_near("E203", fspan, msg, &name, names.iter().map(String::as_str));
                    return Ok(Some(err));
                };
                l.offsets[k]
            }
        };
        let lit = Literal::Int(n.to_string());
        Ok(Some((Rhs::Atom(Atom::Lit(lit, at)), Ty::Int, None)))
    }
}

impl Lower<'_, '_, '_> {
    /// E917: an inout borrow of a place that a `packed(n)` record on its path places below the
    /// place's own alignment, at any depth: `&x.f`, `&x.h.f`, `&xs[i].f`, and the receiver of a
    /// `var self` method (RFC 0083 D5, RFC 0209 D1). An inout reference assumes its type's
    /// alignment. The tightest packing on the path is the one reported.
    pub(super) fn packed_borrow(&mut self, e: &j::Expr, at: Span) {
        let Some(t) = self.ty_of_local(e) else {
            return;
        };
        let Ok(need) = fixed(&|n| self.g.decl(n), Target::current(), &t.core()).map(|l| l.align)
        else {
            return;
        };
        let mut fields: Vec<&str> = Vec::new();
        let mut worst: Option<(String, String, u64)> = None;
        let mut cur = e;
        loop {
            match &cur.kind {
                j::ExprKind::Attr(b, f, _) => {
                    fields.push(f);
                    if let Some(Ty::Data(r) | Ty::Inst(r, _)) = self.ty_of_local(b)
                        && let Some(n) = self.g.layouts.get(&r).and_then(|x| x.packed)
                        && n < need
                        && worst.as_ref().is_none_or(|w| n < w.2)
                    {
                        let path: Vec<&str> = fields.iter().rev().copied().collect();
                        worst = Some((r, path.join("."), n));
                    }
                    cur = b;
                }
                // An element sits at its own alignment in a list; no list is a fixed field.
                j::ExprKind::Index(b, _) => cur = b,
                _ => break,
            }
        }
        if let Some((r, f, packed)) = worst {
            let msg = yan_diag::message(
                "E917",
                &[
                    ("r", &r.to_string()),
                    ("f", &f),
                    ("align", &need.to_string()),
                    ("packed", &packed.to_string()),
                ],
            );
            self.err("E917", at, msg);
        }
    }
}

/// The declared path a named type instantiates.
fn path_of(t: &yan_core::ast::Type) -> String {
    match t {
        yan_core::ast::Type::Named(n) => n.path.join("."),
        _ => String::new(),
    }
}
