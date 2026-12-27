//! The `uses` of a callable type (7.2): `Callable[[..], T, uses(a, b)]` in Yan Agent (13.2) and
//! `(..) -> T uses (a, b)` in Yan (15.2, R1340) name the capabilities a call of a value of the
//! type passes from the caller's scope, and `uses none` names none. It becomes the Yan Core
//! function type's `uses`, which Yan Core compares covariantly where a value meets a function
//! type (R1555) and checks against what a closure given to a call of the value captures (R1025).
//! No `uses` written names none too, but is kept apart from `uses none`, which forbids every
//! capability to a closure bound at the type (R1556).

use yan_core::ast::CapSet;
use yan_core::facts::capability_binding;

/// A callable type's `uses`: `None` where none is written.
pub type Uses = Option<CapSet>;

/// The name the surfaces lower a written `uses none` on a callable type to, alone in its list:
/// `none` names no capability, as in a function's `uses` (13.2, 15.2).
pub const NONE: &str = "none";

/// The `uses` the names written on a callable type give: none written, `uses none` when one of
/// them is [`NONE`], else each capability's binding, as a function's `uses` binds it (a
/// capability trait named by its type, `Kv`, binds `kv`), each once.
pub fn written(names: &[String]) -> Uses {
    if names.is_empty() {
        return None;
    }
    if names.iter().any(|n| n == NONE) {
        return Some(CapSet::None);
    }
    let mut out: Vec<String> = Vec::new();
    for n in names {
        let b = if n.starts_with(char::is_uppercase) {
            capability_binding(n)
        } else {
            n.clone()
        };
        if !out.contains(&b) {
            out.push(b);
        }
    }
    Some(CapSet::Names(out))
}

/// A name written in a callable type's `uses` that names a type other than a capability trait
/// of the module (`is_trait`), such as a capability set (R431), which only a function's own
/// `uses` expands.
pub fn not_a_capability(names: &[String], is_trait: impl Fn(&str) -> bool) -> Option<&str> {
    (names.iter())
        .find(|n| n.starts_with(char::is_uppercase) && !is_trait(n))
        .map(String::as_str)
}

/// The surface text of a callable type's `uses` in Yan Agent, after its result and failure:
/// `, uses(io, net)`, `, uses(none)`, or nothing.
pub fn yag_suffix(u: &Uses) -> String {
    match u {
        None => String::new(),
        Some(CapSet::None) => format!(", uses({NONE})"),
        Some(CapSet::Names(ns)) => format!(", uses({})", ns.join(", ")),
    }
}

/// The surface text of a callable type's `uses` in Yan, after its result and failure:
/// ` uses io`, ` uses (io, net)`, ` uses none`, or nothing (R1340).
pub fn yn_suffix(u: &Uses) -> String {
    match u {
        None => String::new(),
        Some(CapSet::None) => format!(" uses {NONE}"),
        Some(CapSet::Names(ns)) if ns.len() == 1 => format!(" uses {}", ns[0]),
        Some(CapSet::Names(ns)) => format!(" uses ({})", ns.join(", ")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn written_uses() {
        let names = |ns: &[&str]| ns.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>();
        assert_eq!(written(&[]), None);
        assert_eq!(written(&names(&["none"])), Some(CapSet::None));
        assert_eq!(
            written(&names(&["io", "net", "io"])),
            Some(CapSet::Names(names(&["io", "net"])))
        );
        assert_eq!(yag_suffix(&written(&names(&["io"]))), ", uses(io)");
        assert_eq!(
            yn_suffix(&written(&names(&["io", "net"]))),
            " uses (io, net)"
        );
        assert_eq!(yn_suffix(&Some(CapSet::None)), " uses none");
    }
}
