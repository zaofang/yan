//! `Option` and `Result` as ordinary generic sums (design D10 of #1163). They are not written in
//! Yan Core text (R476); passes that need their variants or field types read them from here.

use std::sync::OnceLock;

use crate::ast::Item;

const SRC: &str = "module std.core

pub sum Option[T: Type] { Some { value: T }, None }

pub sum Result[T: Type, E: Type] { Ok { value: T }, Err { error: E } }
";

pub fn items() -> &'static [Item] {
    static ITEMS: OnceLock<Vec<Item>> = OnceLock::new();
    ITEMS.get_or_init(|| {
        let (m, d) = crate::parse("std/core.yir", SRC);
        assert!(d.is_empty(), "{d:?}");
        m.expect("the prelude parses").items
    })
}

#[cfg(test)]
mod tests {
    use crate::ast::ItemKind;

    #[test]
    fn declares_option_and_result() {
        let names: Vec<String> = super::items()
            .iter()
            .filter_map(|it| match &it.kind {
                ItemKind::Sum(s) => Some(s.path.join(".")),
                _ => None,
            })
            .collect();
        assert_eq!(names, ["Option", "Result"]);
    }
}
