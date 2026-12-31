//! `Addr` is the target's address-width integer (3.2), and the elaborator spells it so in Yan
//! Core (`Target::addr_word`, `u64` on the 64-bit targets), while Core written by hand may spell
//! it `Addr` (#4585). A std declaration's `Addr` meets a value of either spelling: a std call's
//! argument meets its parameter (`Cx::std_args`), and its result the type it is bound at
//! (`Cx::std_result`), with every `Addr` on both sides read as that integer.

use yan_core::ast::*;
use yan_core::target::Target;
use yan_core::type_text;

use crate::Cx;

impl Cx<'_, '_> {
    /// `t` with every `Addr` read as the target's address-width integer; `t` itself in a module
    /// that declares a type `Addr` of its own, which a std declaration's is not.
    pub(crate) fn addr_as_word(&self, t: &Type) -> Type {
        let mut t = t.clone();
        if !self.g.declares_type("Addr") {
            Target::current().addr_as_word(&mut t);
        }
        t
    }

    /// `got`, a value's type as `Cx::compatible` reads it, which may hold a literal's text
    /// (`{int:1}`), read as [`Self::addr_as_word`] reads a type: each name `Addr` that is no part
    /// of a path is the integer.
    pub(crate) fn addr_text_as_word(&self, got: &str) -> String {
        if self.g.declares_type("Addr") {
            return got.to_owned();
        }
        let word = Target::current().addr_word();
        let ident = |c: char| c.is_alphanumeric() || c == '_';
        let mut out = String::with_capacity(got.len());
        let mut from = 0;
        for (at, c) in got.char_indices() {
            if at < from || !ident(c) || got[..at].ends_with(ident) {
                continue;
            }
            let end = got[at..].find(|c| !ident(c)).map_or(got.len(), |e| at + e);
            let path = got[..at].ends_with('.') || got[end..].starts_with('.');
            out.push_str(&got[from..at]);
            out.push_str(if &got[at..end] == "Addr" && !path {
                word
            } else {
                &got[at..end]
            });
            from = end;
        }
        out.push_str(&got[from..]);
        out
    }

    /// The type text of the result of `c`, a call whose result `Cx::call` reads as `got`, bound
    /// at `bound`: `bound`'s own text where `c` is a std call and the two differ only in how they
    /// spell `Addr`, so the binding's comparison passes; `got` otherwise.
    pub(crate) fn std_result(
        &self,
        c: &Call,
        got: Option<String>,
        bound: Option<&Type>,
    ) -> Option<String> {
        let (Some(text), Some(bound)) = (got.as_deref(), bound) else {
            return got;
        };
        let bound_text = type_text(bound);
        let std = c.path.first().is_some_and(|p| p == "std");
        if std
            && text != bound_text
            && self.addr_text_as_word(text) == type_text(&self.addr_as_word(bound))
        {
            return Some(bound_text);
        }
        got
    }
}
