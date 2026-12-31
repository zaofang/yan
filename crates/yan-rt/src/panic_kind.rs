//! The closed list of panic kinds (8.3, RFC 0128 D5). A panic prints `panic(kind): message`
//! with one of these kinds; `ex E panics kind` names one (RFC 0128 D1), and the compiler checks
//! the name against this table.

#[allow(unused_imports)]
use crate::os::prelude::*;
/// Every panic kind, in the order 8.3 lists them.
pub const KINDS: &[&str] = &[
    "overflow",
    "div_zero",
    "contract",
    "exclusivity",
    "bounds",
    "shape",
    "unreachable",
    "assert",
    "deadlock",
    "diverged",
    "value",
    "conversion",
    "alloc",
    "crypto_rand",
    "shutdown",
    "supervisor",
    "wire",
    "stack",
];

/// Whether `kind` is a panic kind of 8.3.
pub fn is_kind(kind: &str) -> bool {
    KINDS.contains(&kind)
}
