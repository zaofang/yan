//! Attributes on a method of an impl or of a `derived` block (10.2, RFC 0111).

use yan_hir as j;

use crate::{Cx, Globals, Ty};

const CODE: &str = "E295";

/// The attributes a method may carry, each with the meaning it has on a function.
const ALLOWED: [&str; 2] = ["deprecated", "inline"];

/// The attributes a method of a written impl may also carry, each ranging over that method
/// (RFC 0125); `decorators::check` applies them.
const SCOPED: [&str; 5] = ["constant_time", "deny", "expect", "forbid", "prove"];

/// The attributes a `sub` of an impl may also carry: those that check its body where it is
/// written (RFC 0137). `@expect` and `@deny` need the body's diagnostics, which arise where the
/// subscript is inlined, so they stay E295 on a `sub`.
const CHECKING: [&str; 2] = ["constant_time", "forbid"];

/// Reports every attribute on a method of `fns` that a method may not carry, at the attribute.
/// `scoped`: the methods are those of a written impl whose bodies are lowered as methods.
pub(crate) fn check(
    fns: &[(Vec<j::Decorator>, j::FuncDef)],
    item: &str,
    scoped: bool,
    cx: &mut Cx,
) {
    check_with(fns, item, if scoped { &SCOPED } else { &[] }, cx);
}

/// As `check`, for the `sub`s of an impl.
pub(crate) fn check_subs(fns: &[(Vec<j::Decorator>, j::FuncDef)], item: &str, cx: &mut Cx) {
    check_with(fns, item, &CHECKING, cx);
}

fn check_with(fns: &[(Vec<j::Decorator>, j::FuncDef)], item: &str, extra: &[&str], cx: &mut Cx) {
    for (decs, f) in fns {
        for d in decs {
            let attr = d.path.join(".");
            if ALLOWED.contains(&attr.as_str()) || extra.contains(&attr.as_str()) {
                continue;
            }
            let msg = yan_diag::message(CODE, &[("attr", &attr), ("method", &f.name)]);
            cx.err(CODE, d.span, item, msg);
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

/// Records `convert` of `impl From[from] for for_ty` when it is `@deprecated`: `?` calls it.
pub(crate) fn declare_from(g: &mut Globals, from: &Ty, for_ty: &Ty, decs: &[j::Decorator]) {
    if decs.iter().any(|d| d.path == ["deprecated"]) {
        g.deprecated.insert(from_key(from, for_ty));
    }
}

fn from_key(from: &Ty, for_ty: &Ty) -> String {
    format!("{for_ty}.convert[{from}]")
}

impl Globals {
    /// The name W815 gives `convert` of `impl From[from] for for_ty`, when it is `@deprecated`.
    pub(crate) fn deprecated_from(&self, from: &Ty, for_ty: &Ty) -> Option<String> {
        self.deprecated
            .contains(&from_key(from, for_ty))
            .then(|| format!("{for_ty}.convert"))
    }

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
