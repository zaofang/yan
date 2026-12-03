//! `example E panics kind ["text"]` in Yan Core (3.5, RFC 0128 D1): the kind is a name from the
//! closed list of panic kinds of 8.3 (D5), or the contract is E620 at the name, as for an `ex`
//! line in Yan Agent and Yan (R1338).

use yan_core::ast::{Contract, FnDef};
use yan_diag::Diagnostic;

pub(crate) fn check(file: &str, src: &str, item: &str, f: &FnDef, diags: &mut Vec<Diagnostic>) {
    for c in &f.contracts {
        if let Contract::Example(_, Some(p)) = c
            && !yan_rt::panic_kind::is_kind(&p.kind)
        {
            let kinds = yan_rt::panic_kind::KINDS.join("`, `");
            diags.push(crate::error(
                file,
                src,
                item,
                "E620",
                p.span,
                yan_diag::message("E620", &[("kind", &p.kind), ("kinds", &kinds)]),
            ));
        }
    }
}
