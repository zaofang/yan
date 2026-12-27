//! E012 (20.3): every `pub` item of std carries a current `@since`. Std's own tests run
//! [`errors`] over every std source written in Yan Agent (`yan_std::SOURCES`), and the same rule
//! over every one written in Yan (`yan_std::YN_SOURCES`).

use yan_diag::Diagnostic;
use yan_yag::ast;

/// The std version items are stamped with until std is versioned through the registry (R1321):
/// a current `@since` names a version at or before it.
pub const STD_VERSION: &str = "1.0";

/// The E012 findings of the std module `module`, whose source is `src`, parsed strictly as std is
/// read. A source that does not parse has none here: its parse errors are reported where std is
/// read.
pub fn errors(module: &str, src: &str) -> Vec<Diagnostic> {
    let file = format!("{module}.yag");
    let Some(m) = yan_yag::parse(&file, src, true).0 else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for it in m
        .items
        .iter()
        .filter(|it| it.vis == yan_core::ast::Vis::Pub)
    {
        let name = it.kind.name();
        let since = it
            .decorators
            .iter()
            .find(|d| d.path.len() == 1 && d.path[0] == "since");
        let msg = match since.map(version) {
            None => yan_diag::message("E012.missing", &[("name", name)]),
            Some(Some(v)) if current(&v) => continue,
            Some(v) => yan_diag::message(
                "E012.not_current",
                &[
                    ("name", name),
                    ("since", v.as_deref().unwrap_or("?")),
                    ("current", STD_VERSION),
                ],
            ),
        };
        out.push(Diagnostic::error("E012", &file, it.name_span, "", msg).with_item(name));
    }
    out
}

/// The one string argument of `@since`, if that is what it has.
fn version(d: &ast::Decorator) -> Option<String> {
    match d.args.as_deref() {
        Some(
            [
                ast::Arg {
                    name: None,
                    kind: ast::ArgKind::Expr(e),
                    ..
                },
            ],
        ) => match &e.kind {
            ast::ExprKind::Lit(ast::Lit::Str { prefix, value }) if prefix.is_empty() => {
                Some(value.clone())
            }
            _ => None,
        },
        _ => None,
    }
}

/// `MAJOR.MINOR` at or before [`STD_VERSION`].
fn current(v: &str) -> bool {
    let digits = |t: &str| !t.is_empty() && t.bytes().all(|c| c.is_ascii_digit());
    let parse = |s: &str| -> Option<(u32, u32)> {
        let (a, b) = s.split_once('.')?;
        if !digits(a) || !digits(b) {
            return None;
        }
        Some((a.parse().ok()?, b.parse().ok()?))
    };
    matches!((parse(v), parse(STD_VERSION)), (Some(x), Some(top)) if x <= top)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The E012 findings of the std items written in Yan in `file`, whose source is `src`: its
    /// top-level `pub` items, by the rule of [`errors`]. A source that does not parse has none
    /// here. Test-only: `yan-elab` depends on no surface crate (R558), and `yan-yn` is a
    /// dev-dependency.
    fn yn_errors(file: &str, src: &str) -> Vec<Diagnostic> {
        use yan_yn::ast::{ArgKind, ExprKind, ItemKind, StrKind, StrPart};
        let (m, diags) = yan_yn::parse(file, src);
        if !diags.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for it in m
            .items
            .iter()
            .filter(|it| it.vis == yan_core::ast::Vis::Pub)
        {
            let (name, span) = match &it.kind {
                ItemKind::Fn(f) => (&f.sig.name, f.sig.name_span),
                ItemKind::Type(t) => (&t.name, t.name_span),
                ItemKind::Trait(t) => (&t.name, it.span),
                ItemKind::Const(c) => (&c.name, it.span),
                ItemKind::Impl(_) | ItemKind::Extern(_) | ItemKind::Use(_) => continue,
            };
            let version = |a: &yan_yn::ast::Attr| match a.args.as_slice() {
                [arg] if arg.label.is_none() => match &arg.kind {
                    ArgKind::Value(e) => match &e.kind {
                        ExprKind::Str(s) if s.kind == StrKind::Plain => match s.parts.as_slice() {
                            [StrPart::Text(t)] => Some(t.clone()),
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            };
            let since = it.attrs.iter().find(|a| a.name == "since");
            let msg = match since.map(version) {
                None => yan_diag::message("E012.missing", &[("name", name)]),
                Some(Some(v)) if current(&v) => continue,
                Some(v) => yan_diag::message(
                    "E012.not_current",
                    &[
                        ("name", name),
                        ("since", v.as_deref().unwrap_or("?")),
                        ("current", STD_VERSION),
                    ],
                ),
            };
            out.push(Diagnostic::error("E012", file, span, "", msg).with_item(name));
        }
        out
    }

    #[test]
    fn every_std_pub_item_has_a_current_since() {
        let found: Vec<String> = yan_std::SOURCES
            .iter()
            .flat_map(|(module, src)| errors(module, src))
            .map(|d| d.render_line(None))
            .collect();
        assert!(found.is_empty(), "{found:#?}");
        let found: Vec<String> = yan_std::YN_SOURCES
            .iter()
            .flat_map(|&(_, file, src)| yn_errors(file, src))
            .map(|d| d.render_line(None))
            .collect();
        assert!(found.is_empty(), "{found:#?}");
    }

    /// Std is read strictly, so a `pub` class named only in a sum alias stays a class and needs
    /// its own `@since`; the lenient parse would fold it into the sum's variants.
    #[test]
    fn a_pub_class_named_in_a_sum_alias_is_checked() {
        let src = "@since(\"1.0\")\npub type Shape = Alpha | Beta\n\n\
                   pub class Alpha:\n    x: int\n\n\
                   pub class Beta:\n    y: int\n";
        let found: Vec<(String, u32)> = errors("t", src)
            .into_iter()
            .map(|d| (d.item, d.span.line))
            .collect();
        assert_eq!(found, [("Alpha".into(), 4), ("Beta".into(), 7)]);
    }

    #[test]
    fn a_pub_yn_item_without_a_current_since_is_e012() {
        let src = "@since(\"1.0\")\npub a() -> int =\n  1\n\n\
                   pub b() -> int =\n  2\n\n\
                   @since(\"1.1\")\npub type C = C(n: int)\n\n\
                   d() -> int =\n  4\n";
        let found: Vec<(String, u32)> = yn_errors("t.yn", src)
            .into_iter()
            .map(|d| (d.item, d.span.line))
            .collect();
        assert_eq!(found, [("b".into(), 5), ("C".into(), 9)]);
    }

    #[test]
    fn a_pub_item_without_a_current_since_is_e012() {
        let src = "@since(\"1.0\")\npub def a() -> int:\n    return 1\n\n\
                   pub def b() -> int:\n    return 2\n\n\
                   @since(\"1.1\")\npub def c() -> int:\n    return 3\n\n\
                   @since(\"one\")\npub def d() -> int:\n    return 4\n\n\
                   def e() -> int:\n    return 5\n";
        let found: Vec<(String, u32)> = errors("t", src)
            .into_iter()
            .map(|d| (d.item, d.span.line))
            .collect();
        assert_eq!(found, [("b".into(), 5), ("c".into(), 9), ("d".into(), 13)]);
    }
}
