//! Which types hold a `@linear` value (RFC 0218). A value holds one when its type is `@linear`
//! (R443), or is a record, sum, newtype or tuple a field, payload or part of which holds one at
//! the instance's type arguments: such a type is linear itself (R1533). A copy duplicates every
//! value it reaches, so a type also holds one for a copy when a type argument of a built-in or std
//! container does (`List[Handle]`, R1534). A type parameter holds one only while its body is
//! read with it `@linear`, which is how a call learns what the body does with it (R1535).

use std::collections::HashSet;

use yan_core::ast::{Name, Named, Pat, TArg, Type};
use yan_core::subst;

use crate::own::View;
use crate::{Cx, Globals};

/// How far [`Globals::holds_linear_ty`] looks into a type.
#[derive(Clone, Copy, PartialEq, Debug)]
pub(crate) enum Reach {
    /// The fields, payloads and parts that a value owns and must give up to be consumed (R1533):
    /// a value of a built-in container is not looked into, as how many elements it holds is a
    /// run-time fact.
    Parts,
    /// Everything a copy duplicates (R1534): also the elements of a built-in or std container, and
    /// a value of a type with a custom `Drop`, which has one owner as a `@linear` one has (R1583).
    /// A view, an arena reference or a `Ptr` duplicates nothing when it is itself copied.
    Copy,
}

impl Globals<'_> {
    /// `t` holds a `@linear` value as far as `reach` looks; `assumed` is a type parameter read
    /// as `@linear` (R1535).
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
        // A copy would run the destructor once more, on the same resource.
        if reach == Reach::Copy && self.obs.is_custom_drop(&Type::Named(n.clone())) {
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
                && !self.shows(&Type::Named(n.clone()))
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

    /// Whether a value of type `t` names values that others own: a view, an arena reference or a
    /// `Ptr`.
    fn shows(&self, t: &Type) -> bool {
        self.ctors.is_view(t)
            || matches!(t, Type::Named(n) if n.path == ["Ptr"] && !self.declares_type("Ptr"))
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

    /// The fields of record type `t`, or the parts `_0`, `_1`, ... of tuple type `t`, that hold
    /// a `@linear` value (R1533): taking each out is how the value is consumed (5.4).
    pub(crate) fn linear_fields_of(&self, t: Option<&Type>, assumed: Option<&str>) -> Vec<Name> {
        if let Some(Type::Tuple(ts)) = t {
            return (ts.iter().enumerate())
                .filter(|(_, t)| self.holds_linear_ty(t, Reach::Parts, assumed))
                .map(|(k, _)| format!("_{k}"))
                .collect();
        }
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
    /// `t` is `@linear`, by attribute or by what it holds (R443, R1533).
    pub(crate) fn is_linear(&self, t: &Type) -> bool {
        (self.g).holds_linear_ty(t, Reach::Parts, self.assumed_t.as_deref())
    }

    /// A copy of a value of type `t` would copy a `@linear` value (R1483, R1534).
    pub(crate) fn copy_holds_linear(&self, t: &Type) -> bool {
        (self.g).holds_linear_ty(t, Reach::Copy, self.assumed_t.as_deref())
    }

    /// An explicit `copy` of a value of type `t` would copy a `@linear` value: the value it makes
    /// holds one ([`crate::own::Ctors::copy_ty`]). A view's copy is the owned value it shows
    /// (4.2), which holds its elements; an arena reference or a `MutView` copies as itself and
    /// duplicates nothing (R1534, #4507).
    pub(crate) fn copy_op_holds_linear(&self, t: &Type) -> bool {
        self.copy_holds_linear(&self.g.ctors.copy_ty(t))
    }

    /// A `let` parameter of type `t` lets the callee copy a `@linear` value: one a copy of the
    /// value reaches, or one it shows through a view, an arena reference or a `Ptr`, which the
    /// callee can read and copy (R1535).
    pub(crate) fn lends_linear(&self, t: &Type) -> bool {
        match t {
            Type::Named(n) if self.g.shows(t) => {
                (n.args.iter()).any(|a| matches!(a, TArg::Type(t) if self.copy_holds_linear(t)))
            }
            _ => self.copy_holds_linear(t),
        }
    }

    /// An arm of a `match` on an owned `@linear` local takes it apart when its pattern binds
    /// every part that holds a `@linear` value: those go to the names it binds, each of which must
    /// then be consumed, so the local itself is consumed on that arm (R1533). An arm that leaves
    /// such a part to `_` or `..` consumes nothing, and the local is still owed.
    pub(crate) fn arm_consumes(&mut self, p: &Pat, scrutinee: Option<&Type>, view: Option<&View>) {
        let Some(v) = view.filter(|v| v.path.is_empty()) else {
            return;
        };
        let Some(t) = scrutinee else { return };
        if !self.pat_takes_linear(p, t) {
            return;
        }
        if self.owns(&v.root)
            && let Some(b) = self.env.get(&v.root)
            && self.linear(b.ty.as_ref()).is_some()
        {
            self.flow.release(b.id);
        }
    }

    /// Pattern `p` over a value of type `t` binds every part of it that holds a `@linear` value.
    fn pat_takes_linear(&self, p: &Pat, t: &Type) -> bool {
        if !self.is_linear(t) {
            return true;
        }
        match (p, t) {
            // A variant's bare name tests for it, whatever its fields, and binds none (R1558).
            (Pat::Bind(n), _) => match self.g.ctors.variants().contains(n) {
                true => self.ctor_fields(n, t).is_some_and(|fs| fs.is_empty()),
                false => true,
            },
            (Pat::Ctor { path, fields }, _) => {
                let Some(name) = path.last() else {
                    return false;
                };
                let Some(fs) = self.ctor_fields(name, t) else {
                    return false;
                };
                let given = fields
                    .as_ref()
                    .map(|(ps, _)| ps.as_slice())
                    .unwrap_or_default();
                fs.iter()
                    .all(|(f, ft)| match given.iter().find(|(g, _)| g == f) {
                        Some((_, sub)) => self.pat_takes_linear(sub, ft),
                        None => !self.is_linear(ft),
                    })
            }
            (Pat::Tuple(ps), Type::Tuple(ts)) if ps.len() == ts.len() => {
                (ps.iter().zip(ts)).all(|(p, t)| self.pat_takes_linear(p, t))
            }
            (Pat::Or(ps), _) => ps.iter().all(|p| self.pat_takes_linear(p, t)),
            _ => false,
        }
    }

    /// The fields of constructor `name` (a variant of the sum `t` names, or the record `t`) at
    /// `t`'s type arguments.
    fn ctor_fields(&self, name: &str, t: &Type) -> Option<Vec<(Name, Type)>> {
        let Type::Named(n) = t else { return None };
        let path = n.path.join(".");
        if let Some(s) = self.g.sum_defs.get(&path) {
            let v = s.variants.iter().find(|v| v.name == name)?;
            return Some(
                (v.fields.iter().flatten())
                    .map(|f| (f.name.clone(), subst::apply(&f.ty, &s.tparams, &n.args)))
                    .collect(),
            );
        }
        let r = self.g.records.get(&path)?;
        Some(
            (r.fields.iter())
                .map(|f| (f.name.clone(), subst::apply(&f.ty, &r.tparams, &n.args)))
                .collect(),
        )
    }

    /// The fields of a record type that hold a `@linear` value.
    pub(crate) fn linear_fields(&self, t: Option<&Type>) -> Vec<Name> {
        (self.g).linear_fields_of(t, self.assumed_t.as_deref())
    }
}
