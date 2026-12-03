//! `ex E panics kind ["text"]` (RFC 0128 D1): the kind is a name from the closed list of panic
//! kinds of 8.3 (D5), or the line is E620 at the name. The example runs under `yan test`, never
//! here.

use yan_hir as j;

use crate::Cx;

pub(crate) fn check(cx: &mut Cx, f: &j::FuncDef) {
    let Some(b) = &f.body else { return };
    for c in &b.contracts {
        if let j::Contract::Ex {
            panics: Some(p), ..
        } = c
            && !yan_rt::panic_kind::is_kind(&p.kind)
        {
            let kinds = yan_rt::panic_kind::KINDS.join("`, `");
            cx.err(
                "E620",
                p.span,
                &f.name,
                yan_diag::message("E620", &[("kind", &p.kind), ("kinds", &kinds)]),
            );
        }
    }
}
