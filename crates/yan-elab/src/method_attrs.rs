//! Attributes on a method of an impl or of a `derived` block (10.2, RFC 0111).

use yan_diag::Span;
use yan_hir as j;

use crate::{Cx, Globals, Ty};

const CODE: &str = "E295";

/// The attributes a method may carry, each with the meaning it has on a function.
const ALLOWED: [&str; 2] = ["deprecated", "inline"];

/// Reports every attribute on a method of `fns` that a method may not carry, at the attribute.
pub(crate) fn check(fns: &[(Vec<j::Decorator>, j::FuncDef)], item: &str, cx: &mut Cx) {
    for (decs, f) in fns {
        for (k, d) in decs.iter().enumerate() {
            let attr = d.path.join(".");
            if ALLOWED.contains(&attr.as_str()) {
                continue;
            }
            // Attributes sit on the lines just above their method, one per line.
            let line = f.name_span.line - (decs.len() - k) as u32;
            let text = cx.src.lines().nth(line as usize - 1).unwrap_or_default();
            let at = Span {
                line,
                col: (text.chars().count() - text.trim_start().chars().count()) as u32 + 1,
                end_line: line,
                end_col: text.trim_end().chars().count() as u32 + 1,
            };
            let msg = yan_diag::message(CODE, &[("attr", &attr), ("method", &f.name)]);
            cx.err(CODE, at, item, msg);
        }
    }
}

/// Records the `@deprecated` methods of an impl whose for-type prints as `for_ty`.
pub(crate) fn declare(g: &mut Globals, for_ty: &str, fns: &[(Vec<j::Decorator>, j::FuncDef)]) {
    for (decs, f) in fns {
        if decs.iter().any(|d| d.path == ["deprecated"]) {
            g.deprecated.insert(format!("{for_ty}.{}", f.name));
        }
    }
}

impl Globals {
    /// The name W815 gives the method `m` of `t`, when its definition is `@deprecated`.
    pub(crate) fn deprecated_method(&self, t: &Ty, m: &str) -> Option<String> {
        let own = self.methods.contains_key(&(t.to_string(), m.to_owned()));
        let head = match self.generic_impl(t, |i| i.methods.contains_key(m)) {
            Some((i, _)) if !own => i.for_ty.to_string(),
            _ => t.to_string(),
        };
        let name = format!("{head}.{m}");
        self.deprecated.contains(&name).then_some(name)
    }
}
