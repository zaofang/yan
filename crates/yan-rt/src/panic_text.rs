//! The text of every panic message (8.3), one source for the interpreter, the checked machine and
//! native code: `panic(kind): message` reads the same on each backend, so an
//! `ex E panics kind "text"` gives one verdict (RFC 0128 D6, #2681 item 4).
//!
//! A raise site names a *site key*. A kind of [`crate::panic_kind::KINDS`] is a key whose message
//! is the kind's [`generic`] text, or the text its operand fields give (`bounds` with `index` and
//! `length`). `kind.site` is a site of [`SITES`] with a message of its own. The interpreter calls
//! the functions below with the values it holds; native code passes the key and the operand
//! fields of R796 to `yan_rt_panic*`, which call [`describe`]. A key outside both lists is a
//! compiler bug and stops the process (fail loud).

use std::fmt::Display;

use crate::abi::PanicOperand;

/// Kinds raised outside the closed list of 8.3, each for the reason RFC 0128 D5 gives:
/// `compile_error` and `toolchain` stop stage 0 at compile time and are reported as
/// diagnostics; so do `reify`, a `record_type` or `sum_type` of stage 0 that names a field or
/// variant twice (RFC 0051 D3), `reify_params`, a reifier call that breaks the parameter rule
/// (E292, RFC 0107 D4), `reify_type_name` and `reify_field_name`, a reifier call that declares a
/// name 13.1 does not allow (E112 and E110, RFC 0176 D4), and `layout_default`, `no_layout` and `no_field`, a layout
/// query of stage 0 with no answer, which the elaborator reports as E914, E915 and E203
/// (RFC 0083 D3). `stage0_extern` rejects a foreign call at stage 0 (E268).
/// `forged` is undefined behaviour (6.7 item 9), reported as such under `--ub`.
pub const OUTSIDE: &[&str] = &[
    "compile_error",
    "toolchain",
    "reify",
    "reify_params",
    "reify_type_name",
    "reify_field_name",
    "layout_default",
    "no_layout",
    "no_field",
    "stage0_extern",
    "forged",
];

/// A raise site with a message of its own: `key` is `kind.site`.
pub struct Site {
    pub key: &'static str,
    pub kind: &'static str,
    pub text: &'static str,
}

const fn site(key: &'static str, kind: &'static str, text: &'static str) -> Site {
    Site { key, kind, text }
}

/// Every raise site with a message of its own. The operand sites (`overflow.add` and the
/// rest) take their message from their fields; their text is the one printed without them.
pub const SITES: &[Site] = &[
    site("overflow.add", "overflow", "integer overflow"),
    site("overflow.sub", "overflow", "integer overflow"),
    site("overflow.mul", "overflow", "integer overflow"),
    site("overflow.floordiv", "overflow", "integer overflow"),
    site(
        "overflow.float_to_int",
        "overflow",
        "float to integer conversion of NaN or of a value outside the integer type",
    ),
    site("div_zero.floordiv", "div_zero", "division by zero"),
    site("div_zero.mod", "div_zero", "division by zero"),
    site("bounds.pop_list", "bounds", "pop from an empty list"),
    site("bounds.pop_deque", "bounds", "pop from an empty deque"),
    site(
        "bounds.popleft_deque",
        "bounds",
        "popleft from an empty deque",
    ),
    site("bounds.pop_heap", "bounds", "pop from an empty heap"),
    site(
        "bounds.pop_bytearray",
        "bounds",
        "pop from an empty bytearray",
    ),
    site("contract.ensures", "contract", "postcondition failed"),
    site("contract.invariant", "contract", "loop invariant failed"),
    site("contract.decreases", "contract", "decreases measure failed"),
    site(
        "contract.sender_closed",
        "contract",
        "a `Sender` was used after `close`",
    ),
    site(
        "contract.undeclared_failure",
        "contract",
        "a failure outside the declared fail type",
    ),
    site(
        "contract.pct_args",
        "contract",
        "precondition `depth >= 1 and steps >= 1` of `pct` failed",
    ),
    site(
        "contract.spawn_capacity",
        "contract",
        "precondition `capacity >= 1` of `spawn` failed",
    ),
    site(
        "contract.sim_nodes",
        "contract",
        "precondition `nodes >= 1` of `sim` failed",
    ),
    site(
        "contract.cluster_node",
        "contract",
        "`On(node)` names a node outside this cluster",
    ),
    site(
        "deadlock.mutex_relock",
        "deadlock",
        "a task locked a `Mutex` it already holds",
    ),
    site(
        "deadlock.lazy_reentry",
        "deadlock",
        "a `Lazy` forced inside its own initializer",
    ),
    site(
        "unreachable.ref_dropped",
        "unreachable",
        "a `Ref` was used after its arena was dropped",
    ),
];

/// The message of a panic of `kind` whose site gives no specific one. Every kind of 8.3 and of
/// [`OUTSIDE`] has one; any other name is a compiler bug.
pub fn generic(kind: &str) -> &'static str {
    match kind {
        "overflow" => "integer overflow",
        "div_zero" => "division by zero",
        "contract" => "precondition failed",
        "exclusivity" => "two mutable accesses to the same place",
        "bounds" => "index out of range",
        "shape" => "the shapes of the operands do not agree",
        "unreachable" => "reached code marked unreachable",
        "assert" => "assertion failed",
        "deadlock" => "every task is blocked",
        "diverged" => "a replayed operation differs from its trace",
        "value" => "invalid value",
        "conversion" => "the value does not fit the target type",
        "alloc" => "a count too large to allocate",
        "crypto_rand" => "the operating system's random generator failed",
        "shutdown" => "a task outlived the cancel grace of a drained scope",
        "supervisor" => "a supervisor exceeded its restart intensity",
        "wire" => "a value the Wire codec rejects",
        "compile_error" => "stage 0 reached `compile_error`",
        "toolchain" => "a toolchain query failed",
        "reify" => "a reified type names a field or variant twice",
        "reify_params" => "a reified type's parameters are not its own",
        "reify_type_name" => "a reified type or variant name is not a 13.1 type name",
        "reify_field_name" => "a reified field name is not a 13.1 value name",
        "layout_default" => "a default layout, which only an ffi module or std may observe",
        "no_layout" => "a type with no layout to ask for",
        "no_field" => "a type with no such field",
        "stage0_extern" => "a foreign call at stage 0",
        "forged" => "a capability made from bytes",
        _ => panic!("`{kind}` is no panic kind of 8.3 (yan_rt::panic_kind::KINDS)"),
    }
}

/// The kind a site key raises, or `None` for a key that is no kind of 8.3, of [`OUTSIDE`] or of
/// [`SITES`].
pub fn kind_of(key: &str) -> Option<&'static str> {
    if let Some(k) = crate::panic_kind::KINDS
        .iter()
        .chain(OUTSIDE)
        .find(|k| **k == key)
    {
        return Some(k);
    }
    SITES.iter().find(|s| s.key == key).map(|s| s.kind)
}

/// The kind a panic raised at site `key` reports.
///
/// # Panics
/// When `key` names no kind or site: a compiler bug.
pub fn raised_kind(key: &str) -> &'static str {
    match kind_of(key) {
        Some(kind) => kind,
        None => panic!("`{key}` is no panic kind of 8.3 and no site of yan_rt::panic_text::SITES"),
    }
}

/// The integer operation of an `overflow` or `div_zero` panic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arith {
    Add,
    Sub,
    Mul,
    FloorDiv,
    Mod,
}

impl Arith {
    /// The operation of an operand site key (`overflow.add`, `div_zero.mod`).
    fn of_key(key: &str) -> Option<Arith> {
        Some(match key.split_once('.')?.1 {
            "add" => Arith::Add,
            "sub" => Arith::Sub,
            "mul" => Arith::Mul,
            "floordiv" => Arith::FloorDiv,
            "mod" => Arith::Mod,
            _ => return None,
        })
    }

    /// The site key of an `overflow` (`div_zero` false) or `div_zero` panic of this operation.
    pub fn key(self, div_zero: bool) -> &'static str {
        match (self, div_zero) {
            (Arith::Add, false) => "overflow.add",
            (Arith::Sub, false) => "overflow.sub",
            (Arith::Mul, false) => "overflow.mul",
            (Arith::FloorDiv | Arith::Mod, false) => "overflow.floordiv",
            (Arith::Mod, true) => "div_zero.mod",
            (_, true) => "div_zero.floordiv",
        }
    }
}

/// `index i is out of range for length len`: a `bounds` panic of an index.
pub fn index(i: i128, len: i128) -> String {
    format!("index {i} is out of range for length {len}")
}

/// `slice i:j is out of range for length len`: a `bounds` panic of an exact slice.
pub fn slice(i: i128, j: i128, len: i128) -> String {
    format!("slice {i}:{j} is out of range for length {len}")
}

/// `a + b overflows ty` and the like: an `overflow` panic of `op` on operands of type `ty`.
pub fn overflow(op: Arith, a: impl Display, b: impl Display, ty: &str) -> String {
    let what = match op {
        Arith::Add => format!("{a} + {b}"),
        Arith::Sub => format!("{a} - {b}"),
        Arith::Mul => format!("{a} * {b}"),
        Arith::FloorDiv | Arith::Mod => format!("floor division of {a} by {b}"),
    };
    format!("{what} overflows {ty}")
}

/// A `supervisor` panic: a supervisor restarted more than `n` children in `period_ns` (R981).
pub fn supervisor_intensity(
    n: impl std::fmt::Display,
    period_ns: impl std::fmt::Display,
) -> String {
    format!("a supervisor exceeded its restart intensity of {n} per {period_ns} ns")
}

/// A `wire` panic: a start argument of `cluster.spawn` that the Wire codec rejects, for the
/// shown reason `why` (R989).
pub fn wire_start(why: impl std::fmt::Display) -> String {
    format!("a start argument: {why}")
}

/// A `conversion` panic of `int(s)` on text `s` that is no integer literal (R935).
pub fn int_literal(s: &str) -> String {
    format!("invalid literal for int(): {s:?}")
}

/// A `conversion` panic of `float(s)` on text `s` that is no float literal (R935).
pub fn float_literal(s: &str) -> String {
    format!("could not convert string to float: {s:?}")
}

/// A `bounds` panic of indexing a dict, or a sorted dict when `sorted`, with a key it does not
/// hold; `key` is the key as `repr` shows it (R884).
pub fn missing_key(key: &str, sorted: bool) -> String {
    let dict = if sorted { "sorted dict" } else { "dict" };
    format!("key {key} is not in the {dict}")
}

/// An `assert` panic at source line `line` (R885): `line N`, and when the asserted bool was bound
/// by a comparison, `: left is L, right is R` with each side as `repr` shows it inside a
/// container (`sides`).
pub fn assert(line: impl Display, sides: Option<(&str, &str)>) -> String {
    match sides {
        Some((l, r)) => format!("line {line}: left is {l}, right is {r}"),
        None => format!("line {line}"),
    }
}

/// The `assert` panic of `std.test.assume(False)` outside a property test (R301).
pub const ASSUME_OUTSIDE: &str = "assume(False) outside a property test";

/// A `bounds` panic of `named(name)` on a match whose pattern has no group `name` (R910).
pub fn no_group(name: &str) -> String {
    format!("the pattern has no group named `{name}`")
}

/// A `diverged` panic (R1202): operation `index` of task `task` replayed as `got` where the
/// trace holds `expected`.
pub fn diverged(index: impl std::fmt::Display, task: &str, expected: &str, got: &str) -> String {
    format!("operation {index} of task `{task}`: expected {expected}, got {got}")
}

/// `floor division of a by zero` or `a modulo zero`: a `div_zero` panic of `op`.
pub fn div_zero(op: Arith, a: impl Display) -> String {
    match op {
        Arith::Mod => format!("{a} modulo zero"),
        _ => format!("floor division of {a} by zero"),
    }
}

fn int(fields: &[(&str, PanicOperand)], name: &str) -> Option<i128> {
    fields.iter().find_map(|(n, v)| match v {
        PanicOperand::Int(i) if *n == name => Some(*i),
        _ => None,
    })
}

fn ty<'a>(fields: &'a [(&str, PanicOperand)]) -> Option<&'a str> {
    fields.iter().find_map(|(n, v)| match v {
        PanicOperand::Type(t) if *n == "type" => Some(t.as_str()),
        _ => None,
    })
}

/// The kind and message of a panic raised at site `key` with operand `fields` (R796).
///
/// # Panics
/// When `key` names no kind or site: a compiler bug.
pub fn describe(key: &str, fields: &[(&str, PanicOperand)]) -> (&'static str, String) {
    let kind = raised_kind(key);
    let built = match kind {
        // An index, or an exact slice's `start` and `stop` (R499).
        "bounds" if key == kind => match int(fields, "index") {
            Some(i) => int(fields, "length").map(|n| index(i, n)),
            None => (|| {
                Some(slice(
                    int(fields, "start")?,
                    int(fields, "stop")?,
                    int(fields, "length")?,
                ))
            })(),
        },
        "overflow" => Arith::of_key(key).and_then(|op| {
            let (a, b, t) = (int(fields, "left")?, int(fields, "right")?, ty(fields)?);
            Some(overflow(op, a, b, t))
        }),
        "div_zero" => {
            Arith::of_key(key).and_then(|op| Some(div_zero(op, int(fields, "dividend")?)))
        }
        _ => None,
    };
    let text = || match SITES.iter().find(|s| s.key == key) {
        Some(s) => s.text,
        None => generic(kind),
    };
    (kind, built.unwrap_or_else(|| text().to_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::panic_kind::{KINDS, is_kind};

    #[test]
    fn every_kind_has_a_generic_text() {
        for k in KINDS.iter().chain(OUTSIDE) {
            assert!(!generic(k).is_empty(), "{k}");
        }
    }

    #[test]
    fn every_site_is_a_kind_of_the_list() {
        for s in SITES {
            assert!(is_kind(s.kind), "{} raises `{}`", s.key, s.kind);
            assert_eq!(
                s.key.split_once('.').map(|p| p.0),
                Some(s.kind),
                "{}",
                s.key
            );
            assert_eq!(kind_of(s.key), Some(s.kind));
        }
        let mut keys: Vec<_> = SITES.iter().map(|s| s.key).collect();
        keys.sort_unstable();
        keys.dedup();
        assert_eq!(keys.len(), SITES.len(), "a site key twice");
    }

    #[test]
    fn assert_names_the_line_and_both_sides() {
        assert_eq!(assert(9, None), "line 9");
        assert_eq!(
            assert(8, Some(("'a'", "[1, 2]"))),
            "line 8: left is 'a', right is [1, 2]"
        );
    }

    #[test]
    fn outside_kinds_are_not_in_the_list() {
        for k in OUTSIDE {
            assert!(!is_kind(k), "{k}");
        }
    }

    #[test]
    fn operand_sites_render_their_fields() {
        let f = [
            ("index", PanicOperand::Int(9)),
            ("length", PanicOperand::Int(2)),
        ];
        assert_eq!(
            describe("bounds", &f),
            ("bounds", "index 9 is out of range for length 2".to_owned())
        );
        assert_eq!(
            describe("bounds", &[]),
            ("bounds", "index out of range".to_owned())
        );
        let f = [
            ("type", PanicOperand::Type("i64".into())),
            ("left", PanicOperand::Int(i128::from(i64::MAX))),
            ("right", PanicOperand::Int(1)),
        ];
        assert_eq!(
            describe(Arith::Add.key(false), &f).1,
            "9223372036854775807 + 1 overflows i64"
        );
        let f = [
            ("dividend", PanicOperand::Int(1)),
            ("divisor", PanicOperand::Int(0)),
        ];
        assert_eq!(
            describe(Arith::FloorDiv.key(true), &f).1,
            "floor division of 1 by zero"
        );
        assert_eq!(describe(Arith::Mod.key(true), &f).1, "1 modulo zero");
        assert_eq!(
            describe("bounds.pop_list", &[]),
            ("bounds", "pop from an empty list".to_owned())
        );
    }

    #[test]
    fn a_failed_float_to_int_conversion_is_overflow() {
        let (kind, text) = describe(crate::num::FLOAT_TO_INT, &[]);
        assert_eq!(kind, "overflow");
        assert!(text.contains("NaN"), "{text}");
        assert_eq!(crate::num::trunc_i64(f64::NAN), None);
        assert_eq!(crate::num::round_i64(2f64.powi(63)), None);
        assert_eq!(crate::num::trunc_i64(-(2f64.powi(63))), Some(i64::MIN));
    }

    #[test]
    fn value_texts_quote_what_they_name() {
        assert_eq!(int_literal("4x"), r#"invalid literal for int(): "4x""#);
        assert_eq!(
            float_literal("a\"b"),
            r#"could not convert string to float: "a\"b""#
        );
        assert_eq!(no_group("b"), "the pattern has no group named `b`");
        assert_eq!(
            diverged(0, "", "m.c(1)", "m.c(2)"),
            "operation 0 of task ``: expected m.c(1), got m.c(2)"
        );
    }

    #[test]
    #[should_panic(expected = "no panic kind")]
    fn an_unknown_key_fails_loud() {
        describe("match", &[]);
    }
}
