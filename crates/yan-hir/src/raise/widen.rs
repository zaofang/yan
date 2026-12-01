use super::*;

/// `widen copy p` and `widen move p` (R1266) as the Yan Agent call `widen(p)`, copying `p` first
/// when the Core form copies it.
pub(super) fn widen(copy: bool, place: Expr) -> Expr {
    let x = if copy {
        call(attr(place, "copy"), Vec::new())
    } else {
        place
    };
    call(name("widen"), vec![arg(x)])
}
