//! The `where` clause of a newtype at a call of its constructor (8.6, R211). The check of R340 stays
//! whatever is decided here: a clause no value satisfies is E501, and one that is not proven is
//! W820.

use super::prove::Spec;
use super::*;

/// What the solver knows of a `where` clause for one value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Proven,
    Refuted,
    Unknown,
}

/// Whether the clause names nothing but its value and what it calls: another name would be read
/// where the constructor is called.
fn own(e: &j::Expr) -> bool {
    let mut called = HashSet::new();
    let mut read = Vec::new();
    crate::lower::walk(e, &mut |x| match &x.kind {
        K::Call(f, _) => {
            called.insert(f.span);
        }
        K::Name(n) => read.push((x.span, n.clone())),
        _ => {}
    });
    read.iter()
        .all(|(at, n)| n == "value" || called.contains(at))
}

impl Solver<'_> {
    fn verdict(&mut self, pred: &j::Expr, args: &[j::Arg], f: &Facts) -> Verdict {
        if !own(pred) {
            return Verdict::Unknown;
        }
        let spec = Spec::of("value", pred);
        let at = |s: &mut Self, pos: bool| {
            let mut facts = Facts::default();
            s.assume(pred, pos, &mut facts);
            s.at_call(facts, &spec, args, None)
        };
        let (yes, no) = (at(self, true), at(self, false));
        if self.holds(f, no) {
            Verdict::Proven
        } else if self.holds(f, yes) {
            Verdict::Refuted
        } else {
            Verdict::Unknown
        }
    }

    pub(super) fn refined(&mut self, at: Span, pred: &j::Expr, args: &[j::Arg], f: &Facts) {
        match self.verdict(pred, args, f) {
            Verdict::Proven => {}
            Verdict::Refuted => self.out.push(Finding {
                code: "E501",
                span: at,
                message: yan_diag::message("E501.where_never_holds", &[]),
            }),
            Verdict::Unknown => self.where_kept(at),
        }
    }
}
