//! Whose type a record or sum name is in Yan Core: std's or the module's own (17.2, R1498,
//! R1274, R1417; #4188).
//!
//! A module that declares a type by the name of a std class or sum holds that std type as its
//! copy `std.<module>.<name>` (`crate::std_copy`), whether or not it reaches it, and keeps the
//! bare name for its own type. So a bare std name in Yan Core is std's type only in a module that
//! declares no copy of it, and the copy's path always is. Every engine asks this module, never
//! the bare name alone, before it gives a value std's behaviour (its shown text, its use as an
//! `Error`, an `OsStr` or a `ReplayDiverged`), so a module's own `EncodingError` is an ordinary
//! record on every engine. The engine names the std module of the type it asks about, as std
//! itself may hold one bare name in two modules (`chan.Full` and `actor.Full`).

use std::collections::HashSet;

use crate::ast::{Item, ItemKind, Path};

/// The std types a module holds under their full paths, `std.<module>.<name>`: the copies of
/// those it declares a type of the name of, and any other std type it names by its full path.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Copies(HashSet<String>);

impl Copies {
    /// The copies `items` declare.
    pub fn of<'a>(items: impl IntoIterator<Item = &'a Item>) -> Self {
        Self::among(items.into_iter().filter_map(|it| match &it.kind {
            ItemKind::Record(r) => Some(&r.path),
            ItemKind::Sum(s) => Some(&s.path),
            _ => None,
        }))
    }

    /// The copies among the record and sum paths `paths`: each is one segment, as elaboration
    /// writes it and the Yan Core parser reads it (`crate::std_copy::read`, #4200).
    pub fn among<'a>(paths: impl IntoIterator<Item = &'a Path>) -> Self {
        let copies = (paths.into_iter())
            .filter(|p| copy(p).is_some())
            .map(|p| p.join("."));
        Copies(copies.collect())
    }

    /// The name std module `module`'s type `bare` has in the module: its copy's full path where
    /// the module declares one, else `bare`.
    pub fn name(&self, module: &str, bare: &str) -> String {
        let copy = crate::std_copy::path(module, bare);
        if self.0.contains(&copy) {
            copy
        } else {
            bare.to_owned()
        }
    }

    /// Whether `name`, a record or sum name the module uses, is std module `module`'s type
    /// `bare` ([`Self::name`]): never a module's own type of the name.
    pub fn is(&self, name: &str, module: &str, bare: &str) -> bool {
        match name.strip_prefix("std.").and_then(|r| r.rsplit_once('.')) {
            Some((m, n)) => m == module && n == bare,
            None => name == bare && !self.0.contains(&crate::std_copy::path(module, bare)),
        }
    }

    /// Whether the module holds no std type under its full path.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// The bare name of the std type that path `path` names by its full path, `std.<module>.<name>`,
/// the one segment elaboration writes and the Yan Core parser reads (`crate::std_copy::read`,
/// #4200). `None` for any other path.
pub fn copy(path: &Path) -> Option<&str> {
    match path.as_slice() {
        [one] => Some(crate::std_copy::bare(one)).filter(|b| b != one),
        _ => None,
    }
}

/// The name a value of the record at Core path `path` carries: a std type's full path, so that
/// it is never a module's own type's, else the last segment.
pub fn value_name(path: &Path) -> String {
    match copy(path) {
        Some(_) => path.join("."),
        None => path.last().cloned().unwrap_or_default(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn copies(src: &str) -> Copies {
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        Copies::of(&m.expect("parses").items)
    }

    #[test]
    fn a_bare_std_name_is_std_s_only_without_a_copy() {
        let alone = copies("module t\nrecord EncodingError { note: Str }\n");
        assert_eq!(alone.name("encoding", "EncodingError"), "EncodingError");
        assert!(alone.is("EncodingError", "encoding", "EncodingError"));
        let both = copies(
            "module t\nrecord EncodingError { note: Str }\n\
             record std.encoding.EncodingError { at: i64 }\n",
        );
        let copy_path = "std.encoding.EncodingError";
        assert_eq!(both.name("encoding", "EncodingError"), copy_path);
        assert!(!both.is("EncodingError", "encoding", "EncodingError"));
        assert!(both.is(copy_path, "encoding", "EncodingError"));
        assert!(!both.is(copy_path, "json", "EncodingError"));
        assert!(!both.is("Point", "encoding", "EncodingError"));
        // `actor.Full` held by its full path leaves `chan.Full` its bare name.
        let full = copies("module t\nrecord Full {}\nrecord std.actor.Full {}\n");
        assert!(full.is("Full", "chan", "Full"));
        assert!(full.is("std.actor.Full", "actor", "Full"));
        assert!(!full.is("Full", "actor", "Full"));
        let one = vec![copy_path.to_owned()];
        assert_eq!(copy(&one), Some("EncodingError"));
        // The parser reads a copy's path as that one segment (#4200).
        let (m, _) = crate::parse("t.yir", "module t\nrecord std.encoding.EncodingError {}\n");
        let ItemKind::Record(r) = &m.expect("parses").items[0].kind else {
            panic!("a record")
        };
        assert_eq!(r.path, one);
        assert_eq!(value_name(&one), copy_path);
        let own = vec!["EncodingError".to_owned()];
        assert_eq!(copy(&own), None);
        assert_eq!(value_name(&own), "EncodingError");
        let variant = vec!["Round".to_owned(), "Up".to_owned()];
        assert_eq!(value_name(&variant), "Up");
    }
}
