//! Each pattern of a `match` is of its scrutinee's type (RFC 0230 D2): a constructor pattern
//! names a constructor of that type, a record by its name and a sum's variant by its own,
//! `Option` and `Result` among them; a literal or range pattern's literals fit it by the
//! comparison a binding's value meets (`Cx::fits`), and a range is of a number or a `char`; a tuple pattern has as many parts as the
//! tuple type and a slice pattern matches a `List`, `View`, `MutView` or `Array`; each part is
//! of its field's, element's or alternative's type in turn. A union matches a pattern one of
//! its members does. A type whose values the module cannot name, such as a type parameter or a
//! std type it does not declare, matches any pattern, as it is not checked for coverage either
//! (R1545). E201 at the `match` otherwise, naming the part that does not fit. A `let` or `var`
//! pattern is of its declared type the same way, E201 at the pattern (RFC 0231 D1).

use yan_core::ast::{Name, Named, Pat, Type};
use yan_core::lent::elem_ty;
use yan_core::{pat_text, type_text};
use yan_diag::Span;

use crate::Cx;

impl Cx<'_, '_> {
    /// E201 at `at` for each of `pats` that is not of the scrutinee's type `ty`, when known.
    pub(crate) fn pats_fit<'p>(
        &mut self,
        pats: impl Iterator<Item = &'p Pat>,
        ty: Option<&Type>,
        at: Span,
    ) {
        let Some(ty) = ty else { return };
        for p in pats {
            if let Some((part, t)) = self.misfit(p, ty) {
                let (n, t) = (pat_text(part).to_string(), type_text(&t).to_string());
                let message = yan_diag::message("E201.pattern_match", &[("n", &n), ("ty", &t)]);
                self.err("E201", at, message);
            }
        }
    }

    /// The first part of `p` that is not of the type it meets, with that type; `None` where
    /// `p` is of type `ty`.
    pub(crate) fn misfit<'p>(&self, p: &'p Pat, ty: &Type) -> Option<(&'p Pat, Type)> {
        let mut ty = ty;
        while let Type::Refined { ty: base, .. } = ty {
            ty = base;
        }
        if let Type::Union(ts) = ty {
            return match ts.iter().any(|t| self.misfit(p, t).is_none()) {
                true => None,
                false => Some((p, ty.clone())),
            };
        }
        if let Pat::Or(ps) = p {
            return ps.iter().find_map(|q| self.misfit(q, ty));
        }
        if matches!(p, Pat::Wild) || self.binder(p) || !self.named_values(ty) {
            return None;
        }
        let bad = Some((p, ty.clone()));
        match p {
            Pat::Lit(l) => (!self.fits(ty, &self.lit_text(l))).then_some((p, ty.clone())),
            Pat::Range(a, b) => {
                let fit = self.fits(ty, &self.lit_text(a)) && self.fits(ty, &self.lit_text(b));
                (!fit || !ordered(ty)).then_some((p, ty.clone()))
            }
            Pat::Tuple(ps) => match ty {
                Type::Tuple(ts) if ts.len() == ps.len() => {
                    ps.iter().zip(ts).find_map(|(q, t)| self.misfit(q, t))
                }
                _ => bad,
            },
            Pat::Slice { elems, .. } => match ty {
                // Its parts are `char`s (15.3), which no backend reads yet.
                Type::Named(n) if matches!(n.path.as_slice(), [c] if c == "StrView") => None,
                Type::Named(n) if is_seq(n) => {
                    let e = elem_ty(n)?;
                    elems.iter().find_map(|q| self.misfit(q, &e))
                }
                _ => bad,
            },
            Pat::Bind(n) => match ty {
                Type::Named(t) if self.ctor_of(std::slice::from_ref(n), t) => None,
                _ => bad,
            },
            Pat::Ctor { path, fields } => {
                let Type::Named(t) = ty else { return bad };
                if !self.ctor_of(path, t) {
                    return bad;
                }
                let decl = self.ctor_field_tys(path, Some(t))?;
                let subs = fields.iter().flat_map(|(fs, _)| fs);
                subs.filter_map(|(f, q)| Some((q, &decl.iter().find(|d| d.name == *f)?.ty)))
                    .find_map(|(q, t)| self.misfit(q, t))
            }
            Pat::Wild | Pat::Or(_) => None,
        }
    }

    /// Whether `p` binds a name, rather than naming a variant, as `pat_names` reads it.
    fn binder(&self, p: &Pat) -> bool {
        matches!(p, Pat::Bind(n) if !self.g.ctors.variants().contains(n))
    }

    /// Whether `path` names a constructor of `t`: the record `t` itself, or a variant of the
    /// sum `t`, written bare or after its sum's name (a variant two sums share).
    fn ctor_of(&self, path: &[Name], t: &Named) -> bool {
        let key = t.path.join(".");
        let last = |s: &str| s.rsplit('.').next().map(str::to_owned);
        if self.g.records.contains_key(&key) {
            return path.join(".") == key || path.last().cloned() == last(&key);
        }
        let Some(d) = self.g.sum_defs.get(&key) else {
            return false;
        };
        let Some((v, sum)) = path.split_last() else {
            return false;
        };
        d.variants.iter().any(|x| x.name == *v)
            && (sum.is_empty() || sum.join(".") == key || sum.last().cloned() == last(&key))
    }

    /// Whether the module can name the values of `t`, so a pattern of another type is known
    /// not to match one: a record or sum it holds, `Option`, `Result`, a tuple, a scalar,
    /// `Str`, `BigInt` and the std containers.
    pub(crate) fn named_values(&self, t: &Type) -> bool {
        match t {
            Type::Refined { ty, .. } => self.named_values(ty),
            Type::Tuple(_) => true,
            Type::Named(n) => {
                let key = n.path.join(".");
                if self.g.records.contains_key(&key) || self.g.sum_defs.contains_key(&key) {
                    return true;
                }
                let [name] = n.path.as_slice() else {
                    return false;
                };
                // `std.text.Str` beside a module's own `Str` is the built-in (RFC 0234 D1).
                let name = yan_core::std_copy::built_in(name).unwrap_or(name);
                matches!(
                    name,
                    "Str"
                        | "StrView"
                        | "BigInt"
                        | "List"
                        | "View"
                        | "MutView"
                        | "Deque"
                        | "Array"
                        | "Map"
                        | "Set"
                ) || yan_core::facts::scalar(name).is_some()
            }
            _ => false,
        }
    }
}

/// A type whose range patterns have a meaning: the integers, the floats and `char` (R1650).
fn ordered(t: &Type) -> bool {
    let Type::Named(n) = t else { return false };
    let [name] = n.path.as_slice() else {
        return false;
    };
    yan_core::facts::scalar(name).is_some() && !matches!(name.as_str(), "bool" | "Unit")
}

/// A type a slice pattern matches: a `List`, `View`, `MutView` or `Array` (R1545, R1501).
fn is_seq(n: &Named) -> bool {
    matches!(n.path.as_slice(), [c] if ["List", "View", "MutView", "Array"].contains(&c.as_str()))
}
