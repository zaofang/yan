//! Which types hold a `@linear` value (RFC 0218). A value holds one when its type is `@linear`
//! (R443), or is a record, sum, newtype or tuple a field, payload or part of which holds one at
//! the instance's type arguments: such a type is linear itself (RFC 0218 D1). A copy duplicates every
//! value it reaches, so a type also holds one for a copy when a type argument of a built-in or std
//! container does (`List[Handle]`, RFC 0218 D2). A type parameter holds one only while its body is
//! read with it `@linear`, which is how a call learns what the body does with it (RFC 0218 D3).

use std::collections::HashSet;

use yan_core::ast::{Name, Named, TArg, Type};
use yan_core::subst;

use crate::{Cx, Globals};

/// How far [`Globals::holds_linear_ty`] looks into a type.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Reach {
    /// The fields, payloads and parts that a value owns and must give up to be consumed (RFC 0218 D1):
    /// a value of a built-in container is not looked into, as how many elements it holds is a
    /// run-time fact.
    Parts,
    /// Everything a copy duplicates (RFC 0218 D2): also the elements of a built-in or std container.
    /// A view or an arena reference duplicates nothing when it is itself copied.
    Copy,
}

impl Globals<'_> {
    /// `t` holds a `@linear` value as far as `reach` looks; `assumed` is a type parameter read
    /// as `@linear` (RFC 0218 D3).
    pub(crate) fn holds_linear_ty(&self, t: &Type, reach: Reach, assumed: Option<&str>) -> bool {
        self.holds_in(t, reach, assumed, &mut HashSet::new())
    }

    fn holds_in(
        &self,
        t: &Type,
        reach: Reach,
        assumed: Option<&str>,
        seen: &mut HashSet<String>,
    ) -> bool {
        match t {
            Type::Named(n) => self.named_holds(n, reach, assumed, seen),
            Type::Tuple(ts) | Type::Union(ts) => {
                ts.iter().any(|t| self.holds_in(t, reach, assumed, seen))
            }
            Type::Refined { ty, .. } => self.holds_in(ty, reach, assumed, seen),
            // A closure that owns a `@linear` value is a fact of its binding (R816, R1530).
            Type::Fn(_) | Type::Dyn(_) => false,
        }
    }

    /// Whether an instance holds one depends only on its declaration and on which of its
    /// arguments do, so `seen` holds that pair, not the instance's text: a type whose field
    /// grows its argument (`G[T]` holding `G[List[T]]`) meets the same pair again and the walk
    /// ends (#4267). A type met again holds nothing more than it did the first time, so the walk
    /// of its arguments shares `seen` too: a record holding a list of itself ends.
    fn named_holds(
        &self,
        n: &Named,
        reach: Reach,
        assumed: Option<&str>,
        seen: &mut HashSet<String>,
    ) -> bool {
        if let (Some(a), [p]) = (assumed, n.path.as_slice())
            && p == a
            && n.args.is_empty()
        {
            return true;
        }
        let Some(last) = n.path.last() else {
            return false;
        };
        if self.linear.contains(last.as_str()) {
            return true;
        }
        let bits: String = (n.args.iter())
            .map(|a| match a {
                TArg::Type(t) if self.holds_in(t, reach, assumed, seen) => '1',
                _ => '0',
            })
            .collect();
        let path = n.path.join(".");
        let Some(fields) = self.parts(n) else {
            let container = reach == Reach::Copy
                && !self.ctors.is_view(&Type::Named(n.clone()))
                && !self.declares_type(&path);
            return container && bits.contains('1');
        };
        if !seen.insert(format!("{path}[{bits}]")) {
            return false;
        }
        fields
            .iter()
            .any(|t| self.holds_in(t, reach, assumed, seen))
    }

    /// The types of the fields, payloads or base of record, sum or newtype `n` at its
    /// arguments, or `None` when the module does not declare it (a built-in or std type).
    fn parts(&self, n: &Named) -> Option<Vec<Type>> {
        let path = n.path.join(".");
        if let Some(r) = self.records.get(&path) {
            return Some(
                (r.fields.iter())
                    .map(|f| subst::apply(&f.ty, &r.tparams, &n.args))
                    .collect(),
            );
        }
        if let Some(s) = self.sum_defs.get(&path) {
            return Some(
                (s.variants.iter())
                    .flat_map(|v| v.fields.iter().flatten())
                    .map(|f| subst::apply(&f.ty, &s.tparams, &n.args))
                    .collect(),
            );
        }
        self.newtype_base(n).map(|t| vec![t])
    }

    /// The fields of record type `t` that hold a `@linear` value (RFC 0218 D1): taking each out is how
    /// the record is consumed (5.4).
    pub(crate) fn linear_fields_of(&self, t: Option<&Type>, assumed: Option<&str>) -> Vec<Name> {
        let Some(Type::Named(n)) = t else {
            return Vec::new();
        };
        let Some(r) = self.records.get(&n.path.join(".")) else {
            return Vec::new();
        };
        (r.fields.iter())
            .filter(|f| {
                let ty = subst::apply(&f.ty, &r.tparams, &n.args);
                self.holds_linear_ty(&ty, Reach::Parts, assumed)
            })
            .map(|f| f.name.clone())
            .collect()
    }
}

impl Cx<'_, '_> {
    /// `t` is `@linear`, by attribute or by what it holds (R443, RFC 0218 D1).
    pub(crate) fn is_linear(&self, t: &Type) -> bool {
        (self.g).holds_linear_ty(t, Reach::Parts, self.assumed_t.as_deref())
    }

    /// A copy of a value of type `t` would copy a `@linear` value (R1483, RFC 0218 D2).
    pub(crate) fn copy_holds_linear(&self, t: &Type) -> bool {
        (self.g).holds_linear_ty(t, Reach::Copy, self.assumed_t.as_deref())
    }

    /// An explicit `copy` of a value of type `t` would copy a `@linear` value: a view's copy is
    /// the owned value it shows (4.2), which holds its elements.
    pub(crate) fn copy_op_holds_linear(&self, t: &Type) -> bool {
        match t {
            Type::Named(n) if self.g.ctors.is_view(t) => {
                (n.args.iter()).any(|a| matches!(a, TArg::Type(t) if self.copy_holds_linear(t)))
            }
            _ => self.copy_holds_linear(t),
        }
    }

    /// The fields of a record type that hold a `@linear` value.
    pub(crate) fn linear_fields(&self, t: Option<&Type>) -> Vec<Name> {
        (self.g).linear_fields_of(t, self.assumed_t.as_deref())
    }
}
