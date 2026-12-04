//! `Self` written as the type of a parameter of an impl's method (#2808). Yan Core has the
//! impl's for-type there (R1216), so the spelling is a `SelfType` mark on the parameter, which
//! `raise` prints back as `Self` when the parameter's type is still the for-type.

use yan_hir as j;
use yan_surface::Mark;

use crate::{Cx, Sig, marks};

/// Marks each parameter of impl method `f`, whose signature is `s`, written `Self`.
pub(crate) fn mark(f: &j::FuncDef, s: &Sig, cx: &mut Cx) {
    for p in &f.params {
        let j::Param::Value {
            name,
            ty: j::Type::Named { path, args },
            ..
        } = p
        else {
            continue;
        };
        if path != &["Self"] || !args.is_empty() {
            continue;
        }
        // Yan Core puts the `cap` parameters of `uses` first (7.2).
        let Some(k) = s.params.iter().position(|q| q.name == *name) else {
            continue;
        };
        cx.marks.push(marks::Pending {
            span: f.name_span,
            kind: marks::Kind::Param(s.caps.len() + k),
            call: None,
            mark: Mark::SelfType,
        });
    }
}
