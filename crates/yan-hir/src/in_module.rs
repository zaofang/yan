//! What raise asks of std, asked in the module raised (17.2, R1500, #4200).
//!
//! A module that declares a type by the name of a std class or sum holds std's as its copy
//! `std.<module>.<name>`, so a bare std name in Yan Core is std's type only where no copy of it
//! is declared (R1500). Elaboration's own output says whose an item is through its name table;
//! hand-written Yan Core, and Yan Core read back from its text, has none, and raise judges an
//! item there by its name ([`Std::inserted`]). [`InModule`] answers that by the module's copies
//! (`yan_core::std_origin::Copies`, computed once for every engine), so the module's own
//! `record EncodingError` beside `record std.encoding.EncodingError` is raised as the module's
//! own, as it is from the elaborated module.

use yan_core::ast as y;
use yan_core::std_origin::Copies;
use yan_surface::TriviaTable;

use crate::raise::{self, Raised, Std, StdParam, Unraised};

/// `std` as module `m` sees it: a bare std type name the module declares a copy beside is the
/// module's own type, never an item elaboration copied in from std.
pub struct InModule<'a> {
    std: &'a dyn Std,
    copies: Copies,
}

impl<'a> InModule<'a> {
    pub fn new(m: &y::Module, std: &'a dyn Std) -> Self {
        Self {
            std,
            copies: Copies::of(&m.items),
        }
    }

    /// Whether bare name `name` is the module's own type: std declares a type of the name and
    /// the module holds that type as its copy.
    fn own(&self, name: &str) -> bool {
        !name.contains('.')
            && (self.std.type_module(name)).is_some_and(|m| !self.copies.is(name, &m, name))
    }
}

impl Std for InModule<'_> {
    fn inserted(&self, name: &str) -> bool {
        !self.own(name) && self.std.inserted(name)
    }

    fn type_module(&self, name: &str) -> Option<String> {
        if self.own(name) {
            return None;
        }
        self.std.type_module(name)
    }

    fn params(&self, path: &str) -> Option<Vec<StdParam>> {
        self.std.params(path)
    }

    fn returns_value(&self, path: &str) -> bool {
        self.std.returns_value(path)
    }

    fn bounds(&self, path: &str) -> Vec<Vec<String>> {
        self.std.bounds(path)
    }
}

/// [`raise::raise`] of `m`, asking `std` in the module ([`InModule`]).
pub fn raise(m: &y::Module, trivia: &TriviaTable, std: &dyn Std) -> Result<Raised, Unraised> {
    raise::raise(m, trivia, &InModule::new(m, std))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Std declares `EncodingError` in `encoding`, and copies it in by its bare name.
    struct Encoding;

    impl Std for Encoding {
        fn inserted(&self, name: &str) -> bool {
            name == "EncodingError"
        }
        fn type_module(&self, name: &str) -> Option<String> {
            (name == "EncodingError").then(|| "encoding".to_owned())
        }
        fn params(&self, _: &str) -> Option<Vec<StdParam>> {
            None
        }
        fn returns_value(&self, _: &str) -> bool {
            false
        }
        fn bounds(&self, _: &str) -> Vec<Vec<String>> {
            Vec::new()
        }
    }

    fn records(src: &str) -> Vec<String> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let h = raise(&m.expect("parses"), &TriviaTable::default(), &Encoding).expect("raises");
        (h.module.items.iter())
            .filter(|i| matches!(i.kind, crate::ItemKind::Record(_)))
            .map(|i| i.kind.name().to_owned())
            .collect()
    }

    #[test]
    fn a_bare_std_name_beside_its_copy_is_the_module_s_own() {
        let both = "module t\n\nrecord std.encoding.EncodingError { at: i64 }\n\n\
                    record EncodingError { note: Str }\n";
        assert_eq!(records(both), ["EncodingError"]);
        let alone = "module t\n\nrecord EncodingError { at: i64 }\n";
        assert!(records(alone).is_empty());
    }
}
