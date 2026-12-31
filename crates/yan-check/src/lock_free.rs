//! What the CPU of the target does to an `Atomic[T]` without a lock (6.2, R325): E418 for an
//! operation on an atomic wider than it loads and stores whole, or of a type with no lock-free form
//! on any CPU, and for a read-modify-write that it has no instruction for.

use yan_core::ast::{Call, TArg, Type};
use yan_core::facts::Body;
use yan_core::target::Target;

use crate::Cx;
use crate::type_text;

/// The operations of `std.sync.atomic` that read and write the word in one step.
const UPDATES: [&str; 11] = [
    "compare_exchange",
    "compare_exchange_weak",
    "fetch_add",
    "fetch_and",
    "fetch_max",
    "fetch_min",
    "fetch_or",
    "fetch_sub",
    "fetch_update",
    "fetch_xor",
    "swap",
];

/// The size in bytes of a `T` that `Atomic[T]` takes: `bool`, an integer, `Ptr[U]` or a record of
/// those. `None` for another type.
fn word(g: &crate::Globals, t: &Type) -> Option<u32> {
    let Type::Named(n) = t else {
        return None;
    };
    let name = n.path.join(".");
    if let Some(d) = g.decl(&name) {
        return match d.at(&n.args) {
            Body::Record(fs) => fs.iter().map(|(_, t)| word(g, t)).sum(),
            Body::Newtype(t) => word(g, &t),
            _ => None,
        };
    }
    match name.as_str() {
        "bool" => Some(1),
        "Ptr" => Some(Target::current().pointer_size),
        _ => {
            let bits = name.strip_prefix(['i', 'u'])?.parse::<u32>().ok()?;
            Some(bits / 8)
        }
    }
}

impl Cx<'_, '_> {
    /// E418 for `c`, an operation of `std.sync.atomic`, where the target's CPU does not do it.
    pub(crate) fn lock_free(&mut self, c: &Call, name: &str) {
        let Some(op) = name.strip_prefix("std.sync.atomic.") else {
            return;
        };
        let target = Target::current();
        let at_most = |n: u32| n.to_string();
        let ty = match c.targs.first() {
            Some(TArg::Type(t)) if self.open(t).is_none() => Some(t),
            _ => None,
        };
        let msg = match ty.map(|t| (t, word(self.g, t))) {
            Some((t, None)) => yan_diag::message("E418.no_word", &[("ty_text", &type_text(t))]),
            Some((t, Some(n))) if n > target.atomic_access => yan_diag::message(
                "E418",
                &[
                    ("ty_text", &type_text(t)),
                    ("bytes", &at_most(target.atomic_access)),
                ],
            ),
            // Without compare-and-swap no width has one.
            sized
                if UPDATES.contains(&op)
                    && sized.map_or(1, |(_, n)| n.unwrap_or(1)) > target.atomic_update =>
            {
                yan_diag::message("E418.update", &[("op", op), ("target", &target.name)])
            }
            _ => return,
        };
        self.err("E418", c.span, msg);
    }
}
