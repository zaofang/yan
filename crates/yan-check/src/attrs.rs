//! E146: an item attribute Yan Core does not define where it is written (3.5, decision for
//! #2782 item 2). The set and its rules are `yan_core::attrs`; this reports each problem there,
//! at the attribute.

use yan_core::ast::{ItemKind, Module};
use yan_diag::{Diagnostic, Span};

use super::{error, qualified};

/// E146 for each attribute of each item of `m` that `yan_core::attrs` refuses.
pub(crate) fn check(file: &str, src: &str, m: &Module, diags: &mut Vec<Diagnostic>) {
    let module = m.path.join(".");
    for it in &m.items {
        let problems = yan_core::attrs::problems(it);
        if problems.is_empty() {
            continue;
        }
        let item = qualified(&module, &name(&it.kind));
        let at = attr_spans(src, it.span, it.attrs.len());
        for (k, key, args) in problems {
            let args: Vec<(&str, &str)> = args.iter().map(|(n, v)| (*n, v.as_str())).collect();
            let span = at.get(k).copied().unwrap_or(Span {
                end_line: it.span.line,
                end_col: it.span.col,
                ..it.span
            });
            diags.push(error(
                file,
                src,
                &item,
                yan_core::attrs::CODE,
                span,
                yan_diag::message(key, &args),
            ));
        }
    }
}

/// The span of each of the `n` attributes an item starting at `start` writes in `src`, `@` and
/// name and any arguments, in order; empty when `src` does not hold them there (an elaborated
/// item, whose span is its surface item's).
fn attr_spans(src: &str, start: Span, n: usize) -> Vec<Span> {
    let lines: Vec<&[u8]> = src.lines().map(str::as_bytes).collect();
    let (mut l, mut c) = (
        start.line.saturating_sub(1) as usize,
        start.col.saturating_sub(1) as usize,
    );
    let at = |l: usize, c: usize| lines.get(l).and_then(|s| s.get(c)).copied();
    let mut out = Vec::new();
    while out.len() < n {
        // Blanks and `--` comments between attributes.
        loop {
            match at(l, c) {
                None if l + 1 < lines.len() => (l, c) = (l + 1, 0),
                Some(b' ' | b'\t') => c += 1,
                Some(b'-') if at(l, c + 1) == Some(b'-') => (l, c) = (l + 1, 0),
                _ => break,
            }
        }
        if at(l, c) != Some(b'@') {
            return Vec::new();
        }
        let from = (l, c);
        c += 1;
        while at(l, c).is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_') {
            c += 1;
        }
        if at(l, c) == Some(b'(') {
            let (mut depth, mut quoted) = (0, false);
            while let Some(b) = at(l, c) {
                c += 1;
                match b {
                    b'\\' if quoted => c += 1,
                    b'"' => quoted = !quoted,
                    b'(' if !quoted => depth += 1,
                    b')' if !quoted => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
        }
        out.push(Span {
            line: from.0 as u32 + 1,
            col: from.1 as u32 + 1,
            end_line: l as u32 + 1,
            end_col: c as u32 + 1,
        });
    }
    out
}

/// The name of an item, as a diagnostic names it.
pub(crate) fn name(k: &ItemKind) -> String {
    match k {
        ItemKind::Fn(f) | ItemKind::Gen(f) | ItemKind::Inst(yan_core::ast::Inst { def: f, .. }) => {
            f.path.join(".")
        }
        ItemKind::Record(r) => r.path.join("."),
        ItemKind::Sum(s) => s.path.join("."),
        ItemKind::Newtype(n) => n.path.join("."),
        ItemKind::Trait(t) => t.path.join("."),
        ItemKind::Impl(i) => yan_core::type_text(&i.for_ty),
        ItemKind::Const(c) => c.path.join("."),
        ItemKind::Lazy(l) => l.path.join("."),
        ItemKind::Test(t) => t.path.join("."),
        ItemKind::Extern(x) => x.lib.clone(),
    }
}

#[cfg(test)]
mod tests {
    fn at(src: &str, code: &str) -> Vec<(u32, u32, String)> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let mut out: Vec<_> = super::super::check("t.yir", src, &m.expect("parses"))
            .into_iter()
            .filter(|d| d.code == code)
            .map(|d| (d.span.line, d.span.col, d.message))
            .collect();
        out.sort();
        out
    }

    #[test]
    fn an_attribute_yan_core_does_not_define_is_e146_at_the_attribute() {
        // #2782 item 2: nothing is dropped silently (practice 13).
        let src = "module t

@linear @bogus(\"(\", 1)
-- a comment between attributes
@linear
record A { x: i64 }

@std
pub trait Mine {
    fn f(let self: Self) -> i64
}
";
        let e = at(src, "E146");
        let place: Vec<(u32, u32)> = e.iter().map(|(l, c, _)| (*l, *c)).collect();
        assert_eq!(place, [(3, 9), (5, 1), (8, 1)], "{e:?}");
        assert!(e[0].2.contains("`@bogus`"), "{e:?}");
        assert!(e[1].2.contains("twice"), "{e:?}");
        assert!(e[2].2.contains("`Mine`"), "{e:?}");
    }

    #[test]
    fn a_call_through_a_bound_on_an_undeclared_std_trait_is_e200() {
        // #2782 item 4: the module declares each std trait it calls through (R1351); one it does
        // not declare has no signature to check the call against.
        let src = "module t

fn wide[T: Type is Sched](let x: T) -> Str {
    let n: Str = Sched.width(let x, let 1)
    ret n
}

fn bare[T: Type is Sched](let x: T) -> i64 {
    let n: i64 = width(let x)
    ret n
}

fn boxed(let x: dyn Sched) -> i64 {
    let n: i64 = Sched.width(let x)
    ret n
}

trait Mine {
    fn mine(let self: Self) -> i64
}

fn both[T: Type is Sched + Mine](let x: T) -> i64 {
    let n: i64 = mine(let x)
    ret n
}
";
        let e = at(src, "E200");
        let place: Vec<(u32, u32)> = e.iter().map(|(l, c, _)| (*l, *c)).collect();
        assert_eq!(place, [(4, 18), (9, 18), (14, 18)], "{e:?}");
        assert!(e.iter().all(|(.., m)| m.contains("`Sched`")), "{e:?}");
    }
}
