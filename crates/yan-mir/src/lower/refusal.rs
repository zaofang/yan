//! Where native lowering refused a construct (R649): the span of the innermost statement, or
//! failing that the function, that a refusal passed through, and the item it belongs to, so the
//! toolchain reports E017 at the construct rather than a message without a record (#2587).
//!
//! Lowering reports a refusal as `Err(String)` through every pass; the place is noted on the way
//! out, innermost first, instead of threading a span through each of them. Nothing in lowering
//! recovers from a statement's or a function's error, so the first note is the refusal's.

use std::cell::Cell;
use std::cell::RefCell;

use yan_core::ast as y;
use yan_diag::Span;

use super::R;
use crate::{Func, Inline, Made, Program};

thread_local! {
    static AT: Cell<Option<Span>> = const { Cell::new(None) };
    static ITEM: RefCell<Option<String>> = const { RefCell::new(None) };
    static CODE: RefCell<Option<(&'static str, String)>> = const { RefCell::new(None) };
}

/// A construct native code cannot run yet.
#[derive(Clone, Debug, PartialEq)]
pub struct Refusal {
    /// What was refused, as `lower` reports it.
    pub what: String,
    /// The construct's span: the statement, or the function when no statement holds it.
    pub at: Option<Span>,
    /// The item it is in, by path; `None` inside a closure lowered after its function.
    pub item: Option<String>,
    /// The code of a refusal that is an error of the program on every native build, not a
    /// construct the toolchain lacks: E275 for a type whose instances nest past R772's bound.
    /// `None` is E017.
    pub code: Option<&'static str>,
}

/// [`super::lower_in`], with a refusal located.
pub fn lower_located(
    m: &y::Module,
    written: &y::Module,
    mode: yan_core::build_mode::BuildMode,
    made: Made,
) -> Result<(Program, Vec<Inline>), Refusal> {
    AT.with(|a| a.set(None));
    ITEM.with(|i| i.borrow_mut().take());
    CODE.with(|c| c.borrow_mut().take());
    let r = super::lower_in(m, written, mode, made);
    let at = AT.with(|a| a.take());
    let item = ITEM.with(|i| i.borrow_mut().take());
    let coded = CODE.with(|c| c.borrow_mut().take());
    r.map_err(|what| {
        // The code holds only if the refusal that came out is the one that carried it.
        let code = coded.filter(|(_, w)| *w == what).map(|(c, _)| c);
        Refusal {
            what,
            at,
            item,
            code,
        }
    })
}

/// A refusal with its own code, `what` its message: an error of the program on every native
/// build, which no toolchain support would lift.
pub(super) fn coded<T>(code: &'static str, what: String) -> R<T> {
    CODE.with(|c| *c.borrow_mut() = Some((code, what.clone())));
    Err(what)
}

/// [`lower_located`] for a test that is the entry of `m` on the checked machine: `note` writes
/// its value to the test's output, as `print` does, as the interpreter's `note` does in a test
/// (#4099). Outside a test a note says nothing, so [`lower_located`] drops it.
pub fn lower_test(
    m: &y::Module,
    written: &y::Module,
    mode: yan_core::build_mode::BuildMode,
) -> Result<(Program, Vec<Inline>), Refusal> {
    super::prop::in_test(|| lower_located(m, written, mode, Made::Program))
}

/// [`lower_test`] for one property test case on the checked machine (#4092): `prop_choice`,
/// `target` and `assume` lower to the runtime calls the machine binds to the case
/// (`RtFn::PropChoice`, `RtFn::PropTarget`, `RtFn::PropAssume`), which native code does not have
/// yet.
pub fn lower_property_case(
    m: &y::Module,
    written: &y::Module,
    mode: yan_core::build_mode::BuildMode,
) -> Result<(Program, Vec<Inline>), Refusal> {
    super::prop::in_case(|| lower_test(m, written, mode))
}

/// [`lower_property_case`] with the scheduling points of `yan test --explore` (18.4).
pub fn lower_explored(
    m: &y::Module,
    written: &y::Module,
    mode: yan_core::build_mode::BuildMode,
) -> Result<(Program, Vec<Inline>), Refusal> {
    super::explore::in_explored(|| lower_property_case(m, written, mode))
}

/// `r`, noting `at` as the refused construct's span when `r` is the first refusal out.
pub(super) fn at<T>(r: R<T>, at: Span) -> R<T> {
    if r.is_err() {
        AT.with(|a| {
            if a.get().is_none() {
                a.set(Some(at));
            }
        });
    }
    r
}

impl<'m> super::Fn<'_, 'm> {
    /// [`Self::func`]; a refusal in it is noted at `f`'s name when no statement was, and in `f`.
    pub(super) fn func_located(
        self,
        f: &'m y::FnDef,
        item: Option<String>,
        served: &[super::Served],
    ) -> R<Func> {
        let r = self.func(f, item, served);
        if r.is_err() {
            ITEM.with(|i| {
                i.borrow_mut().get_or_insert_with(|| f.path.join("."));
            });
        }
        at(r, f.name_span)
    }
}

/// The span a refused statement is reported at: a binding's or assignment's right-hand side,
/// where the refused call or value is, and otherwise the whole statement.
pub(super) fn stmt_span(s: &y::Stmt) -> Span {
    match &s.kind {
        y::StmtKind::Let { rhs_span, .. } | y::StmtKind::Assign { rhs_span, .. } => *rhs_span,
        _ => s.span,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn refusal(src: &str) -> Refusal {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.unwrap();
        lower_located(&m, &m, Default::default(), Made::Program).expect_err("refused")
    }

    #[test]
    fn a_refused_call_is_located_at_its_statement_in_its_function() {
        let r = refusal(
            "module t\n\nfn helper() -> i64 {\n    let n: i64 = 1\n    \
             let xs: List[i64] = std.list.repeat(let n, let 3)\n    ret n\n}\n\n\
             fn main() -> Unit {\n    let k: i64 = helper()\n    ret ()\n}\n",
        );
        assert_eq!(r.what, "call of `std.list.repeat` in native code");
        assert_eq!(r.item.as_deref(), Some("helper"));
        assert_eq!(r.at.map(|s| (s.line, s.col)), Some((5, 25)));
        // A later lowering starts with nothing noted.
        let ok = "module t\nfn main() -> Unit {\n    ret ()\n}\n";
        let m = yan_core::parse("t.yir", ok).0.unwrap();
        assert!(lower_located(&m, &m, Default::default(), Made::Program).is_ok());
        assert_eq!(AT.with(|a| a.get()), None);
        assert_eq!(r.code, None);
    }

    /// A sum whose field grows its own argument needs a new instance at every level: native
    /// code refuses it with E275 past R772's bound, once, and ends (#4267).
    #[test]
    fn a_sum_that_grows_its_argument_is_e275() {
        // Lowering recurses once per nested instance up to R772's bound of 64; an unoptimised
        // build needs more than the 2 MiB a test thread gets, so run it on a larger stack.
        let (code, what, item) = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(|| {
                let r = refusal(
                    "module t\n\nsum G[T: Type] { Leaf { v: T }, Node { g: G[List[T]] } }\n\n\
                     fn main() -> Unit {\n    let g: G[i64] = Leaf { v: 1 }\n    ret ()\n}\n",
                );
                (r.code, r.what, r.item)
            })
            .expect("a thread starts")
            .join()
            .expect("lowering does not panic");
        assert_eq!(code, Some("E275"));
        assert_eq!(
            what,
            "instantiation depth exceeded: `G` nests past 64 instances"
        );
        assert_eq!(item.as_deref(), Some("main"));
        // A regular recursive sum keeps one instance and lowers.
        let ok = "module t\n\nsum T[A: Type] { Leaf { v: A }, Node { l: T[A] } }\n\n\
                  fn main() -> Unit {\n    let t: T[i64] = Leaf { v: 1 }\n    ret ()\n}\n";
        let m = yan_core::parse("t.yir", ok).0.unwrap();
        assert!(lower_located(&m, &m, Default::default(), Made::Program).is_ok());
    }
}
