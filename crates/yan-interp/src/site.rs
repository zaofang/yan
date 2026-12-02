//! `std.array.site_line` and `std.array.site_col`: the position of the call in its module's
//! source. The compiler reads it from the call's span and emits a constant (`compile.rs`), so a
//! position never enters the hashed text of the calling item (16.5, law 4); the bound functions
//! are reached only by a call the compiler did not see, which is a toolchain bug.

use yan_std::registry::{Id, id};

use crate::bind::Bind;
use crate::{R, Value};

pub(crate) const BINDS: &[(Id, Bind)] = &[
    (id::STD_ARRAY_SITE_LINE, Bind::Plain(unspanned)),
    (id::STD_ARRAY_SITE_COL, Bind::Plain(unspanned)),
];

fn unspanned(_: &mut [Value]) -> R<Value> {
    crate::unsupported("a call of `std.array.site_line` or `site_col` reached without its span")
}

/// The value of a call of `path` written at `at`, when `path` is one of the two.
pub(crate) fn value(path: &[String], at: yan_diag::Span) -> Option<Value> {
    let at = at.unlinked();
    match path {
        [s, a, f] if s == "std" && a == "array" && f == "site_line" => {
            Some(Value::Int(at.line.into()))
        }
        [s, a, f] if s == "std" && a == "array" && f == "site_col" => {
            Some(Value::Int(at.col.into()))
        }
        _ => None,
    }
}
