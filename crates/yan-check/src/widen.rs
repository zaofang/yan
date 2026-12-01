//! `widen` (R1266, RFC 0134 D3): two types that differ only where a newtype stands for its base.

use yan_core::ast::{Named, TArg, Type};

/// Whether a value of `src` is a value of `dst` once each newtype at some position of `src` is
/// replaced by its base type, which `base` gives for a newtype at its arguments.
pub(crate) fn widens(src: &Type, dst: &Type, base: &dyn Fn(&Named) -> Option<Type>) -> bool {
    if src == dst {
        return true;
    }
    match (src, dst) {
        (Type::Refined { ty, .. }, _) => widens(ty, dst, base),
        (Type::Named(s), Type::Named(d)) if s.path == d.path && s.args.len() == d.args.len() => {
            s.args.iter().zip(&d.args).all(|(a, b)| match (a, b) {
                (TArg::Type(a), TArg::Type(b)) => widens(a, b, base),
                (a, b) => a == b,
            })
        }
        (Type::Tuple(s), Type::Tuple(d)) if s.len() == d.len() => {
            s.iter().zip(d).all(|(a, b)| widens(a, b, base))
        }
        (Type::Named(s), _) => base(s).is_some_and(|b| widens(&b, dst, base)),
        _ => false,
    }
}
