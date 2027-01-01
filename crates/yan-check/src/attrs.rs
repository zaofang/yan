//! E146: an item attribute Yan Core does not define where it is written (3.5, decision for
//! #2782 item 2). The set and its rules are `yan_core::attrs`; this reports each problem there,
//! at the attribute. E909 too: a C name that two functions have (12.8).

use yan_core::arbitrary::DRAWS;
use yan_core::ast::{ConstVal, Item, ItemKind, Module, Param, XItem};
use yan_core::type_text;
use yan_diag::{Diagnostic, Span};

use super::{error, qualified};

/// E146 for each attribute of each item of `m` that `yan_core::attrs` refuses.
pub(crate) fn check(file: &str, src: &str, m: &Module, diags: &mut Vec<Diagnostic>) {
    let module = m.path.join(".");
    for it in &m.items {
        let mut problems = yan_core::attrs::problems(it);
        if problems.is_empty() {
            problems.extend(undrawn(m, it));
        }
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

/// E909 for each function of `m` whose C name an earlier one has, or an extern block, or what frees
/// the result of another; and for one whose own such name an extern block has.
pub(crate) fn exports(file: &str, src: &str, m: &Module, diags: &mut Vec<Diagnostic>) {
    let module = m.path.join(".");
    let mut imported = std::collections::HashMap::new();
    for it in &m.items {
        let ItemKind::Extern(x) = &it.kind else {
            continue;
        };
        for i in &x.items {
            if let XItem::Fn { name, .. } | XItem::Static { name, .. } = i {
                imported.insert(name.as_str(), x.lib.as_str());
            }
        }
    }
    let all: std::collections::HashSet<&str> = m
        .items
        .iter()
        .filter_map(yan_core::attrs::exported)
        .collect();
    let mut seen = std::collections::HashSet::new();
    for it in &m.items {
        let (Some(symbol), ItemKind::Fn(f)) = (yan_core::attrs::exported(it), &it.kind) else {
            continue;
        };
        let message = if let Some(lib) = imported.get(symbol) {
            yan_diag::message(
                "E909.export_name_imported",
                &[("sym", symbol), ("lib", lib)],
            )
        } else if !seen.insert(symbol) {
            yan_diag::message("E909.export_name_already", &[("sym", symbol)])
        } else if let Some(of) = yan_core::attrs::frees(symbol).filter(|of| all.contains(of)) {
            yan_diag::message("E909.export_name_frees", &[("sym", symbol), ("of", of)])
        } else if let Some((sym, lib)) = (imported.iter())
            .filter(|(sym, _)| yan_core::attrs::frees(sym) == Some(symbol))
            .min()
        {
            yan_diag::message(
                "E909.frees_name_imported",
                &[("sym", sym), ("of", symbol), ("lib", lib)],
            )
        } else {
            continue;
        };
        let item = qualified(&module, &name(&it.kind));
        diags.push(error(file, src, &item, "E909", f.name_span, message));
    }
}

/// `@draws(p = f)` on the test `it` of `m` where `p` is no value parameter of it, or `f` no
/// function of `m` that takes nothing, cannot fail and returns `p`'s type.
fn undrawn(m: &Module, it: &Item) -> Option<yan_core::attrs::Problem> {
    let ItemKind::Fn(test) = &it.kind else {
        return None;
    };
    let k = it.attrs.iter().position(|a| a.name == DRAWS)?;
    it.attrs[k].args.iter().flatten().find_map(|a| {
        let (Some(p), ConstVal::Path { path, .. }) = (&a.name, &a.value) else {
            return None;
        };
        let want = test.params.iter().find_map(|q| match q {
            Param::Value { name, ty, .. } if name == p => Some(ty),
            _ => None,
        });
        let draws = want.is_some_and(|want| {
            m.items.iter().any(|it| {
                matches!(&it.kind, ItemKind::Fn(f) if f.path.join(".") == path.join(".")
                    && f.params.is_empty()
                    && f.tparams.is_empty()
                    && f.fail.is_none()
                    && type_text(&f.ret) == type_text(want))
            })
        });
        let args = vec![("p", p.to_string()), ("f", path.join("."))];
        (!draws).then_some((k, "E146.draws", args))
    })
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

    /// RFC 0131: `@draws` names a value parameter of its test and a function that gives it.
    #[test]
    fn a_draw_that_gives_no_argument_of_its_test_is_e146() {
        let fns = "module t

fn k() -> i64 {
    ret 3
}

fn s() -> Str {
    ret \"a\"
}

fn one(let x: i64) -> i64 {
    ret x
}

";
        let test = |draws: &str| {
            let src = format!(
                "{fns}@draws({draws})
fn test_a(let n: i64) -> Unit {{
    let _b: bool = eq_i64(let n, let 3)
    assert _b
    ret ()
}}
"
            );
            at(&src, "E146").len()
        };
        assert_eq!(test("n = k"), 0);
        for bad in [
            "m = k",
            "n = s",
            "n = one",
            "n = nope",
            "n = k, n = k",
            "k",
            "",
        ] {
            assert_eq!(test(bad), 1, "{bad}");
        }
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
