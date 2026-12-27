//! A unit of package modules elaborated once (RFC 0187 D3): a root of no items of its own, named
//! [`package::UNIT`], into which every item of every module is copied at its own lines plus its
//! module's offset in one text, the modules' texts one after another. Each item is lowered in its
//! own module's context (its options, names and visibility) and its spans read that module's
//! text, so the driver gives each file the diagnostics on its own items.

use yan_hir as j;

use crate::package;

/// The text of a unit and, for each module, its dotted path, the offset of its lines in that
/// text and its line count.
pub struct UnitText {
    pub text: String,
    pub starts: Vec<(String, u32, u32)>,
}

/// The unit text of `modules`, (dotted path, text) in order: each text starts on a line of its
/// own.
pub fn unit_text(modules: &[(&str, &str)]) -> UnitText {
    let mut text = String::new();
    let mut starts = Vec::new();
    let mut offset = 0u32;
    for (module, src) in modules {
        let lines = src.lines().count() as u32;
        starts.push(((*module).to_owned(), offset, lines));
        for l in src.lines() {
            text.push_str(l);
            text.push('\n');
        }
        offset += lines;
    }
    UnitText { text, starts }
}

/// Why `m` is not elaborated in a unit, when it is not: what a module declares for all its items
/// (`@@` attributes, a built-in std type's name), or an item the unit does not copy (a verbatim
/// line, a second item of a name). Its unit falls back to each module's own closure
/// (RFC 0187 D4), with the same diagnostics.
pub fn unit_misfit(m: &j::Module) -> Option<&'static str> {
    if !m.attrs.is_empty() {
        return Some("module attributes");
    }
    if !crate::stdlib::built_in::of(m).is_empty() {
        return Some("a type named as a built-in std type");
    }
    let mut seen = std::collections::HashSet::new();
    for it in &m.items {
        match &it.kind {
            j::ItemKind::Verbatim(_) => return Some("a verbatim line"),
            j::ItemKind::Impl(_) => {}
            j::ItemKind::Extern(x) => {
                for xi in &x.items {
                    if !seen.insert(package::xitem_name(xi).to_owned()) {
                        return Some("two items of one name");
                    }
                }
            }
            k => {
                if !seen.insert(k.name().to_owned()) {
                    return Some("two items of one name");
                }
            }
        }
    }
    None
}
