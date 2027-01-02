//! The drops with which `main` ends, and so the program (RFC 0274). The system takes its memory as a
//! whole, so a drop that only frees memory runs there for who looks at the heap afterwards, which
//! `rt.frees_at_exit` knows.

use super::*;

/// Whether `ss` is drops and then a return.
fn leaves(ss: &[y::Stmt]) -> bool {
    let mut rest = (ss.iter()).skip_while(|s| matches!(s.kind, y::StmtKind::Drop(_)));
    matches!(ss.first().map(|s| &s.kind), Some(y::StmtKind::Drop(_)))
        && matches!(rest.next().map(|s| &s.kind), Some(y::StmtKind::Ret(_)))
}

impl Fn<'_, '_> {
    /// Whether the program ends with `ss`, in a release build: one that runs every check frees
    /// every block too.
    pub(super) fn ends_with(&self, ss: &[y::Stmt]) -> bool {
        self.is_main && !self.checks_ensures && leaves(ss)
    }

    /// Puts the drop of an `s` that comes next under `rt.frees_at_exit`, if it is one with which the
    /// program ends and it only frees memory. Gives the block that follows it.
    pub(super) fn at_end(&mut self, s: &Shape) -> Option<BlockId> {
        if !self.ends || !self.has_heap(s) || !self.only_memory(s) {
            return None;
        }
        let frees = self.rt(RtFn::FreesAtExit, I64, Vec::new());
        let asked = self.scalar_op(ScalarOp::Ne, I64, vec![frees, Operand::Int(0)]);
        let (yes, no) = self.branch(asked);
        self.cur = yes;
        Some(no)
    }

    /// Whether a drop of an `s` only frees memory: nothing in it has its own `Drop` or is known outside the program.
    fn only_memory(&self, s: &Shape) -> bool {
        fn all<'s>(f: &Fn, s: &'s Shape, seen: &mut Vec<&'s str>) -> bool {
            if f.custom_drop(s).is_some() {
                return false;
            }
            match s {
                Shape::Scalar(_)
                | Shape::Char
                | Shape::Str
                | Shape::StrView
                | Shape::View(_)
                | Shape::Bytes
                | Shape::ByteArray
                | Shape::BigInt
                | Shape::Path
                | Shape::WinPath => true,
                Shape::List(e) | Shape::Deque(e) | Shape::Heap(e) | Shape::Set(e) => {
                    all(f, e, seen)
                }
                Shape::Map(k, v) => all(f, k, seen) && all(f, v, seen),
                Shape::Rec(_, fs) => fs.iter().all(|(_, s)| all(f, s, seen)),
                Shape::Tuple(ss) => ss.iter().all(|s| all(f, s, seen)),
                Shape::Sum(_, vs) => {
                    (vs.iter().flat_map(|(_, fs)| fs)).all(|(_, s)| all(f, s, seen))
                }
                Shape::Named(k) | Shape::Boxed(k) => {
                    let met = seen.contains(&k.0.as_str());
                    seen.push(&k.0);
                    met || all(f, k.get(), seen)
                }
                _ => false,
            }
        }
        all(self, s, &mut Vec::new())
    }
}

#[cfg(test)]
mod tests {
    use yan_core::build_mode::BuildMode;

    fn lowered(items: &str, body: &str) -> String {
        lowered_in(BuildMode::UncheckedProven, items, body)
    }

    fn lowered_in(mode: BuildMode, items: &str, body: &str) -> String {
        let src = format!(
            "module t\n{items}\npub fn main(cap io: Io) -> Unit {{\n{body}    ret ()\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("a module");
        let (p, _) = crate::lower_in(&m, &m, mode, crate::Made::Program).expect("lowers");
        p.to_string()
    }

    const LIST: &str = "    let n: i64 = 3\n    let s: Str = std.fmt.show[i64](let n)\n    std.io.print(cap io, let s)\n    drop s\n";

    #[test]
    fn a_drop_that_only_frees_memory_waits_for_who_asks() {
        let text = lowered("", LIST);
        assert!(text.contains("rt.frees_at_exit()"), "{text}");
    }

    #[test]
    fn a_build_that_checks_everything_frees_everything() {
        let text = lowered_in(BuildMode::CheckedAll, "", LIST);
        assert!(!text.contains("rt.frees_at_exit()"), "{text}");
    }

    #[test]
    fn a_function_that_returns_to_the_program_frees() {
        let f = format!("fn f(cap io: Io) -> Unit {{\n{LIST}    ret ()\n}}\n");
        let text = lowered(&f, "    f(cap io)\n");
        assert!(text.contains("rt.str_free("), "{text}");
        assert!(!text.contains("rt.frees_at_exit()"), "{text}");
    }

    #[test]
    fn a_type_with_its_own_drop_always_drops() {
        let items = "record R { s: Str }\nimpl Drop for R {\n    fn drop(inout self: R) -> Unit {\n        ret ()\n    }\n}\n";
        let text = lowered(items, "    let r: R = R { s: \"a\" }\n    drop r\n");
        assert!(!text.contains("rt.frees_at_exit()"), "{text}");
    }
}
