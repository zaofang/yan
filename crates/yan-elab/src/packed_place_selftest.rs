//! E917 at every depth and on `var self` receivers, reads of packed fields as values, and generic
//! fixed layouts (RFC 0209 D1 to D3).

use super::*;

fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (_, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("elaborates");
    d.into_iter()
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .map(|d| d.code)
        .collect()
}

/// 128 variants fit an `i8`, one more does not (R1646).
#[test]
fn the_integer_of_a_c_enum_holds_its_variants() {
    let of = |n: usize| {
        let vs: Vec<_> = (0..n).map(|k| format!("V{k}()")).collect();
        codes(&format!(
            "@layout(c(tag=int8))\ntype E = {}\n",
            vs.join(" | ")
        ))
    };
    assert!(of(128).is_empty());
    assert_eq!(of(129), ["E918"]);
}

const DECLS: &str = "@layout(ordered)
class Header:
    tag: uint8
    len: uint32

def grow(var self: Header) -> None:
    self.len += 1

def total(self: Header) -> uint32:
    return self.len

def bump(var n: uint32) -> None:
    n += 1

def bump8(var n: uint8) -> None:
    n += 1

@layout(ordered, packed(1))
class Wire:
    kind: uint8
    h: Header

class Box:
    w: Wire
";

fn with_main(body: &str) -> String {
    format!(
        "{DECLS}\ndef main() -> None:\n    b = Box(w=Wire(kind=1, h=Header(tag=2, len=3)))\n{body}"
    )
}

#[test]
fn an_inout_of_a_place_below_a_packed_field_is_e917() {
    assert_eq!(codes(&with_main("    bump(&b.w.h.len)\n")), ["E917"]);
}

#[test]
fn a_var_self_receiver_of_an_under_aligned_place_is_e917() {
    assert_eq!(codes(&with_main("    b.w.h.grow()\n")), ["E917"]);
}

#[test]
fn a_place_the_packing_does_not_under_align_may_be_lent() {
    assert!(codes(&with_main("    bump8(&b.w.h.tag)\n    bump8(&b.w.kind)\n")).is_empty());
}

#[test]
fn reads_of_an_under_aligned_place_are_values() {
    let body = "    n = b.w.h.total()
    c = b.w.h.len
    b.w.h.len += n + c
";
    assert!(codes(&with_main(body)).is_empty());
}

#[test]
fn a_type_parameter_field_takes_its_arguments_layout() {
    let src = "@layout(ordered, packed(1))
class Slot[T]:
    tag: uint8
    v: T

@layout(ordered)
class Bad[T]:
    v: list[T]

def bump(var n: uint32) -> None:
    n += 1

def main() -> int:
    c: Slot[uint32] = Slot(tag=1, v=2)
    bump(&c.v)
    return mem.offset_of(Slot[uint64], \"v\") + mem.size_of(Slot[str])
";
    assert_eq!(codes(src), ["E916", "E917", "E914"]);
}
