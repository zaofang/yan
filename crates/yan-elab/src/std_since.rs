//! E012 (20.3): every `pub` item of std carries a current `@since`. Std's own tests run
//! [`errors`] over every std source written in Yan Agent (`yan_std::SOURCES`).

use yan_diag::Diagnostic;
use yan_yag::ast;

/// The std version items are stamped with until std is versioned through the registry (R1321):
/// a current `@since` names a version at or before it.
pub const STD_VERSION: &str = "1.0";

/// The E012 findings of the std module `module`, whose source is `src`. A source that does not
/// parse has none here: its parse errors are reported where std is read.
pub fn errors(module: &str, src: &str) -> Vec<Diagnostic> {
    let file = format!("{module}.yag");
    let Some(m) = yan_yag::parse(&file, src, false).0 else {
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

    #[test]
    fn every_std_pub_item_has_a_current_since() {
        let found: Vec<String> = yan_std::SOURCES
            .iter()
            .flat_map(|(module, src)| errors(module, src))
            .map(|d| d.render_line(None))
            .collect();
        assert!(found.is_empty(), "{found:#?}");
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
