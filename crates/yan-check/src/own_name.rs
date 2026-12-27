//! A literal against a module's own type named like the literal's built-in type (17.2, R1274,
//! decision #4440, #4438). A string literal has the built-in `Str`. A type name written in a
//! module resolves to a type the module declares before a built-in of that name (R1274), so a
//! module that declares its own `record Str` names its own type by `Str`, and no literal has
//! it. A std item's signature is written in std and names the built-in there (R1498), so a
//! literal still fits a std parameter `Str` beside the module's own `Str`.
//!
//! [`HIDDEN`] is the one list of the literals' built-in types that a module's own type of the
//! name hides in Yan Core. The other literals' types are not in it:
//! - `i64`, `f64`, `bool`, `char` and the other scalar words: whether a Yan Core record may take
//!   one as its name is the open question of #4205 (R460 makes them keywords in a type).
//! - `Unit` and `CStr`: the elaborator writes Yan's `None` result and `c"..."` type by those
//!   bare names beside a Yan Agent `class Unit` or `class CStr` of the module, so Yan Core
//!   cannot tell them apart from the module's own type yet.

use yan_core::ast::Type;

use crate::Cx;

/// Where a declared type was written, which says what a bare type name in it names.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Written {
    /// In the module: a type the module declares before a built-in of its name (R1274).
    Module,
    /// In std, as a std item's signature is (R1498): the built-in.
    Std,
}

/// The built-in types of literals, by Yan Core name, that a type the module declares of that
/// name hides from the module's own type names (R1274).
const HIDDEN: [&str; 1] = ["Str"];

impl Cx<'_, '_> {
    /// Whether `decl`, written where `w` says, is a type the module declares by the name of a
    /// literal's built-in type ([`HIDDEN`]): a value of the module's type, which no literal is.
    pub(crate) fn hides_built_in(&self, decl: &Type, w: Written) -> bool {
        let Type::Named(n) = decl else { return false };
        w == Written::Module
            && n.args.is_empty()
            && matches!(n.path.as_slice(), [p] if HIDDEN.contains(&&**p) && self.g.declares_type(p))
    }
}
