//! A raise with nowhere to go (8.1, R1543, RFC 0222 D1). A `?` or a `fail` in a body that cannot
//! fail is E310 at the raise. The failure a body raises into is `Cx::fail`: the function's
//! `fail`, or a closure's as [`yan_core::failing::body_fail`] reads it (R1544), so a
//! fail-transparent closure in a function without `fail` is E310 where it raises, as in Yan
//! Agent (4.6), and never reaches E426. Where there is a failure to raise into, a `fail`
//! statement's operand is of that failure or a member of it, as a `?` without `via` injects
//! (R1548); anything else is E201 at the operand.

use super::Cx;
use yan_core::ast::{Atom, Type};
use yan_diag::Span;

impl Cx<'_, '_> {
    /// A `?` at `at` passes `raised` (its type text, when known) up, or a `fail` statement
    /// raises it when `stmt`: E310 when the body cannot fail. True when it was reported.
    pub(crate) fn raise_up(&mut self, raised: Option<&str>, at: Span, stmt: bool) -> bool {
        if self.fail.is_some() {
            return false;
        }
        let item = self.def.path.join(".");
        let msg = match (stmt, raised) {
            (false, Some(e)) => yan_diag::message("E310", &[("e", e), ("item", &item)]),
            (false, None) => yan_diag::message("E310.cannot_fail", &[("item", &item)]),
            (true, Some(e)) => yan_diag::message("E310.fail_up", &[("e", e), ("item", &item)]),
            (true, None) => yan_diag::message("E310.fail_cannot_fail", &[("item", &item)]),
        };
        self.err("E310", at, msg);
        true
    }

    /// Whether a failure of type `raised` passes with no conversion into the failure this
    /// body raises into, `Cx::fail` ([`yan_core::failing::injects`]), read as written or with an
    /// impl's `Self` and associated types as the impl gives them (`fail Self.Err` is `fail Bad`
    /// under `type Err = Bad`). A `?` without `via` and a `fail` operand both ask this (R1548).
    pub(crate) fn admits(&self, raised: &Type) -> bool {
        let Some(own) = &self.fail else {
            return false;
        };
        let mut read = own.clone();
        yan_core::subst::ty(&mut read, &self.g.methods.self_env(&self.key), &mut |_| {});
        yan_core::failing::injects(own, raised) || yan_core::failing::injects(&read, raised)
    }

    /// The operand `a` of a `fail` statement, of type text `got`, in a body that can fail: the
    /// failure the body raises into ([`yan_core::failing::body_fail`] for a closure, R1544), a
    /// member of it or a union of its members, the injection of a `?` without `via` (8.1,
    /// [`yan_core::failing::injects`]); a `fail` names no `From`, so anything else is E201 at
    /// the operand, as Yan Agent and Yan report it (R1548).
    pub(crate) fn fail_operand(&mut self, a: &Atom, got: Option<&str>) {
        let (Some(own), Some(got)) = (self.fail.clone(), got) else {
            return;
        };
        let mut raised = match a {
            Atom::Name(n, _) => self.env.get(n).and_then(|b| b.ty.clone()),
            Atom::Lit(..) => None,
        };
        while let Some(Type::Refined { ty, .. }) = raised {
            raised = Some(*ty);
        }
        let members = match &own {
            Type::Union(ms) => ms.as_slice(),
            t => std::slice::from_ref(t),
        };
        let fits = raised.as_ref().is_some_and(|t| self.admits(t))
            || members.iter().any(|m| self.fits(m, got));
        if !fits {
            self.incompatible(&own, got, a.span());
        }
    }
}

#[cfg(test)]
mod tests {
    /// The E201 diagnostics of `body`, by line and column.
    fn e201(body: &str) -> Vec<(u32, u32)> {
        coded(body, "E201")
    }

    /// The `code` diagnostics of `body`, by line and column.
    fn coded(body: &str, code: &str) -> Vec<(u32, u32)> {
        let src =
            format!("module t\nrecord Bad {{ code: i64 }}\nrecord Other {{ code: i64 }}\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        crate::check("t.yir", &src, &m.unwrap())
            .into_iter()
            .filter(|d| d.code == code)
            .map(|d| (d.span.line, d.span.col))
            .collect()
    }

    #[test]
    fn a_fail_outside_the_declared_type_is_e201_at_the_operand() {
        let body = "fn f(let v: i64) -> i64 fail Bad {
    let o: Other = Other { code: v }
    fail o
}";
        assert_eq!(e201(body), [(6, 10)]);
    }

    #[test]
    fn a_fail_of_the_type_or_a_member_is_accepted() {
        let body = "fn f(let v: i64) -> i64 fail Bad {
    let b: Bad = Bad { code: v }
    fail b
}
fn g(let v: i64) -> i64 fail Bad | Other {
    let o: Other = Other { code: v }
    fail o
}
fn h(let r: Result[i64, Bad | Other]) -> i64 fail Other | Bad {
    jp k(let x: i64) { ret x }
    match r {
        Ok { value: x } => { jump k(x) }
        Err { error: e } => { fail e }
    }
}";
        assert_eq!(e201(body), []);
    }

    #[test]
    fn a_union_operand_outside_the_failure_is_e201() {
        let body = "fn h(let r: Result[i64, Bad | Other]) -> i64 fail Bad {
    jp k(let x: i64) { ret x }
    match r {
        Ok { value: x } => { jump k(x) }
        Err { error: e } => { fail e }
    }
}";
        assert_eq!(e201(body), [(8, 36)]);
    }

    #[test]
    fn a_closure_fails_with_what_it_raises_into() {
        let body = "fn own(let w: i64) -> i64 fail Bad {
    let g: Fn(let i64) -> i64 fail Bad = fn [](let v: i64) -> i64 fail Bad {
        let o: Other = Other { code: v }
        fail o
    }
    let r: i64 = g(let w)?
    ret r
}
fn bound(let w: i64) -> i64 fail Bad {
    let g: Fn(let i64) -> i64 fail Other = fn [](let v: i64) -> i64 {
        let b: Bad = Bad { code: v }
        fail b
    }
    let r: Result[i64, Other] = try g(let w)
    ret w
}
fn transparent(let w: i64) -> i64 fail Bad {
    let g: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 {
        let o: Other = Other { code: v }
        fail o
    }
    let r: i64 = g(let w)?
    ret r
}
fn legal(let w: i64) -> i64 fail Bad {
    let g: Fn(let i64) -> i64 fail Other = fn [](let v: i64) -> i64 {
        let o: Other = Other { code: v }
        fail o
    }
    let r: Result[i64, Other] = try g(let w)
    ret w
}";
        assert_eq!(e201(body), [(7, 14), (15, 14), (23, 14)]);
    }

    #[test]
    fn an_impl_reads_its_associated_failure() {
        let body = "record W { n: i64 }
fn check(let v: i64) -> i64 fail Bad {
    ret v
}
trait Parse {
    type Err
    fn parse(let self: Self, let v: i64) -> i64 fail Self.Err
}
impl Parse for W {
    type Err = Bad
    fn parse(let self: Self, let v: i64) -> i64 fail Self.Err {
        let t: i64 = check(let v)?
        let b: Bad = Bad { code: t }
        fail b
    }
}
impl Parse for Bad {
    type Err = Bad
    fn parse(let self: Self, let v: i64) -> i64 fail Self.Err {
        let o: Other = Other { code: v }
        fail o
    }
}";
        assert_eq!(e201(body), [(24, 14)]);
        assert_eq!(coded(body, "E310"), []);
    }
}
