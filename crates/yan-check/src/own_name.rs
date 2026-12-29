//! A built-in type beside a module's own type of its name (17.2, R1274, decision #4440, RFC
//! 0234, #4438, #4447). A type name written in a module resolves to a type the module declares
//! before a built-in of that name (R1274), so a module that declares its own `record Str` names
//! its own type by `Str`. The built-in is then spelled by its full path, `std.text.Str`, as
//! every built-in std type is beside a module's own type of its name
//! (`yan_core::std_copy::spelled`, R1498): a std item's signature, which is written in std
//! (`yan_core::std_call::params_in`, `result_in`), and a literal. So the types of the string and
//! unit literals are `Str`, `CStr` and `Unit` where the module declares none of the name, and
//! their full paths where it does; a value of one never fits the other, by its text.
//!
//! The scalar words (`i64`, `bool`, `char` and the rest) are not built-in std types: whether a
//! Yan Core record may take one as its name is the open question of #4205 (R460 makes them
//! keywords in a type).

use std::borrow::Cow;

use yan_core::ast::{Literal, Type};

use crate::Cx;

/// The text of the integer literal whose type text (`Cx::lit_text`) is `got`, `300` in
/// `{int:300}`; `None` for any other type text.
pub(crate) fn int_lit(got: &str) -> Option<&str> {
    got.strip_prefix("{int:")?.strip_suffix('}')
}

/// `got` with each integer literal's type text (`Cx::lit_text`) spelled `int`, as a message
/// names it: `Tuple({int:1}, Str)` is `Tuple(int, Str)`.
pub(crate) fn int_lits_spelled(got: &str) -> String {
    let mut out = String::with_capacity(got.len());
    let mut rest = got;
    while let Some(at) = rest.find("{int:") {
        out.push_str(&rest[..at]);
        out.push_str("int");
        rest = &rest[at..];
        rest = rest.find('}').map_or("", |end| &rest[end + 1..]);
    }
    out.push_str(rest);
    out
}

impl Cx<'_, '_> {
    /// The Yan Core spelling of built-in std type `name` in this module: its full path where the
    /// module declares a type of its name (`yan_core::std_copy::spelled`).
    pub(crate) fn built_in(&self, name: &str) -> String {
        yan_core::std_copy::spelled(name, &|n| self.g.declares_type(n))
    }

    /// The type text of a literal: `{int:300}` (an integer literal with its text), `{float}`
    /// and `{str}` take their type from where they go (`Cx::compatible`), which the integer's
    /// value must fit (R656, [`int_lit`]), and the unit literal has the built-in `Unit`, spelled
    /// as this module spells it ([`Self::built_in`]).
    pub(crate) fn lit_text(&self, l: &Literal) -> Cow<'static, str> {
        match l {
            Literal::Int(s) => format!("{{int:{s}}}").into(),
            Literal::Float(_) => "{float}".into(),
            Literal::Str(_) => "{str}".into(),
            Literal::Char(_) => "char".into(),
            Literal::Bool(_) => "bool".into(),
            Literal::Unit => self.built_in("Unit").into(),
        }
    }

    /// Whether a string literal can have the declared type whose text is `d`: the built-in
    /// `Str`, or a `CStr` where one is declared, each as this module spells it. Yan Core has one
    /// string literal and the surfaces' `c"..."` lowers to it (12.1, #2823).
    pub(crate) fn str_lit_fits(&self, d: &str) -> bool {
        d == self.built_in("Str") || d == self.built_in("CStr")
    }

    /// The built-in std type that `decl`, a module's own type of its bare name, hides from the
    /// module's type names (R1274): `Str` for a declared `record Str`. `None` for any other type.
    pub(crate) fn hidden_built_in<'t>(&self, decl: &'t Type) -> Option<&'t str> {
        let Type::Named(n) = decl else { return None };
        match n.path.as_slice() {
            [p] if n.args.is_empty()
                && yan_core::std_copy::built_in_module(p).is_some()
                && self.g.declares_type(p) =>
            {
                Some(p)
            }
            _ => None,
        }
    }
}
