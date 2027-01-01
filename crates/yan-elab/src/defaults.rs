//! A trait's default bodies in Yan Core (RFC 0115 D1, #2808): a default body is lowered once, at
//! the trait, generically over `Self` bounded by the trait and over the trait's own parameters,
//! and kept in the trait's signature of the method, as hand-written Yan Core writes it. Each impl
//! that leaves the method out still has the default specialized to its for-type (`impls`), and
//! a `DefaultBody` mark at the impl names those methods, so `raise` prints the body once, in the
//! trait.

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;

use crate::{Cx, Globals, R, Sig, Ty, lower, tybounds};

/// Method `n` of trait `t`, whose signature is `s`, as the trait declares it in Yan Core: with
/// its default body when it has one.
pub(crate) fn method(
    g: &Globals,
    t: &j::Trait,
    n: &str,
    s: &Sig,
    at: Span,
    cx: &mut Cx,
) -> R<y::FnDef> {
    let bare = lower::signature::signature(n, s, false, at);
    let Some((_, f)) = (t.sigs.iter()).find(|(_, f)| f.name == n) else {
        return Ok(bare);
    };
    let default = kept(f);
    if !default && !contracted(f) {
        return Ok(bare);
    }
    let params = &g.trait_params[&t.name];
    let this = (
        "Self".to_owned(),
        vec![tybounds::Bound {
            tr: t.name.clone(),
            args: params.iter().map(|p| Ty::Param(p.clone())).collect(),
        }],
    );
    let mut sig = s.clone();
    sig.tparams = std::iter::once(this)
        .chain(params.iter().map(|p| (p.clone(), Vec::new())))
        .chain(s.tparams.iter().cloned())
        .collect();
    let at = cx.diags.len();
    let prove = cx.prove;
    if !default {
        // It has no body to prove a `post` of.
        cx.prove = None;
    }
    cx.stated = !default;
    let def = lower::function(g, f, &sig, false, cx);
    cx.stated = false;
    cx.prove = prove;
    let mut def = def?;
    once(cx, at);
    if !default {
        def.body = None;
        (def.contracts).retain(|c| matches!(c, y::Contract::Requires(_) | y::Contract::Ensures(_)));
    }
    Ok(y::FnDef {
        contracts: def.contracts,
        body: def.body,
        ..bare
    })
}

/// Whether the trait states a `pre` or a `post` of `f`, which every impl keeps (8.5 rule 5).
fn contracted(f: &j::FuncDef) -> bool {
    let clause = |c: &j::Contract| matches!(c, j::Contract::Pre(_) | j::Contract::Post(_));
    f.body
        .as_ref()
        .is_some_and(|b| b.contracts.iter().any(clause))
}

/// Whether the trait keeps `f`'s body as its default in Yan Core: it has one, and it is not a
/// whole-body hole, which states the signature (21.2) and stays in each impl that leaves the
/// method out, as before.
pub(crate) fn kept(f: &j::FuncDef) -> bool {
    f.body
        .as_ref()
        .is_some_and(|b| !matches!(b.stmts.as_slice(), [s] if lower::is_hole(s)))
}

/// Drops from the diagnostics after `at` each one already reported with the same code, span and
/// message: a default body is lowered at the trait and again in each impl it completes, and what
/// its text gets wrong is reported once.
pub(crate) fn once(cx: &mut Cx, at: usize) {
    let mut k = at;
    while k < cx.diags.len() {
        let d = &cx.diags[k];
        let dup = cx.diags[..k]
            .iter()
            .any(|e| e.code == d.code && e.span == d.span && e.message == d.message);
        if dup {
            cx.diags.remove(k);
        } else {
            k += 1;
        }
    }
}

/// How many spelling marks, literal spellings and origins elaboration had recorded before a
/// method of an impl was lowered.
pub(crate) struct Spelled(usize, usize, usize);

impl Spelled {
    pub(crate) fn of(cx: &Cx) -> Spelled {
        Spelled(cx.marks.len(), cx.lits.len(), cx.origins.len())
    }

    /// Drops what lowering method `name` of the impl at `at` recorded since, when the method is a
    /// trait's default specialized there: `raise` prints the body in the trait, whose own
    /// lowering recorded its spelling, and a second copy at the same spans would reach other
    /// nodes of the trait.
    pub(crate) fn specialized(self, cx: &mut Cx, at: Span, name: &str) {
        let named = |p: &crate::marks::Pending| {
            p.span == at && matches!(&p.mark, yan_surface::Mark::DefaultBody(m) if m == name)
        };
        if cx.marks[..self.0].iter().any(named) {
            cx.marks.truncate(self.0);
            cx.lits.truncate(self.1);
            cx.origins.truncate(self.2);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Options, elaborate};

    fn diags(src: &str) -> Vec<(String, u32)> {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(d.is_empty(), "{d:?}");
        let (_, d) =
            elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("elaborates");
        d.into_iter().map(|d| (d.code, d.span.line)).collect()
    }

    const TRAIT: &str = "class Cup:\n    n: int\n\nclass Jug:\n    n: int\n\ntrait Sized:\n    def size(self: Self) -> int: ...\n    def twice(self: Self) -> int:\n";

    #[test]
    fn a_default_body_no_impl_takes_is_checked() {
        let src = format!("{TRAIT}        return nope(self.size())\n");
        assert_eq!(diags(&src), [("E200".to_owned(), 10)]);
    }

    #[test]
    fn a_default_body_taken_twice_is_reported_once() {
        let src = format!(
            "{TRAIT}        x = 3\n        return self.size()\nimpl Sized for Cup:\n    def size(self: Self) -> int:\n        return self.n\nimpl Sized for Jug:\n    def size(self: Self) -> int:\n        return self.n\n"
        );
        assert_eq!(diags(&src), [("W812".to_owned(), 10)]);
    }

    #[test]
    fn a_whole_body_hole_is_lowered_only_where_an_impl_takes_it() {
        let hole = format!("{TRAIT}        ...\n");
        let written = format!(
            "{hole}impl Sized for Cup:\n    def size(self: Self) -> int:\n        return self.n\n    def twice(self: Self) -> int:\n        return 2\n"
        );
        assert!(diags(&written).is_empty(), "{:?}", diags(&written));
        let taken = format!(
            "{hole}impl Sized for Cup:\n    def size(self: Self) -> int:\n        return self.n\n"
        );
        assert_eq!(diags(&taken), [("H701".to_owned(), 10)]);
    }
}
