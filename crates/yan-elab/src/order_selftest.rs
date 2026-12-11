//! Elaboration does not depend on hash order (#2598): the same source gives the same module and
//! the same diagnostics on every elaboration, so item hashes are stable (3.6, law 4 of 16.5).
//! Each `HashMap` takes fresh random keys, so repeating the elaboration in one process walks a
//! map that decides an order in a different order each time.

use super::*;

const RUNS: usize = 25;

fn yn(src: &str) -> y::Module {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    let (m, d) = elaborate("t.yn", src, &h, opts).expect("supported");
    assert!(d.iter().all(|d| !d.code.starts_with('E')), "{d:?}");
    m
}

fn hashes(m: &y::Module) -> Vec<(String, String)> {
    yan_core::hash::hash_module(m)
        .unwrap()
        .into_iter()
        .map(|h| (h.key, format!("{:?} {:?}", h.salted, h.identity)))
        .collect()
}

/// Names read after the nested `with` blocks that bound them are declared before the blocks
/// (R832), in one order on every elaboration.
const HOISTED: &str = "\
main() uses io, rand =
  with rand = seeded(7)
    first = rand.split(1)
    child = rand.split(2)
    with rand = first
      fb = rand.below(100)
    with rand = child
      cb = rand.below(100)
    io.print(\"\\(fb) \\(cb)\")
";

#[test]
fn names_hoisted_out_of_with_blocks_hash_the_same_on_every_elaboration() {
    let m = yn(HOISTED);
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).unwrap(), "28 50\n");
    let want = hashes(&m);
    for _ in 0..RUNS {
        assert_eq!(hashes(&yn(HOISTED)), want);
    }
}

/// With two `@help` keys that name no field, E269 names the same one on every elaboration.
#[test]
fn an_unknown_help_key_is_reported_the_same_on_every_elaboration() {
    let src = "@derive(Cli)\n@help(zeta=\"z\", alpha=\"a\", beta=\"b\")\nclass Args:\n    path: str\n\n\
               pub def main() uses io:\n    io.print(\"x\")\n";
    let messages = || {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        let (_, d2) =
            elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
        d.into_iter()
            .chain(d2)
            .filter(|d| d.code == "E269")
            .map(|d| d.message)
            .collect::<Vec<_>>()
    };
    let want = messages();
    assert_eq!(want.len(), 1, "{want:?}");
    assert!(want[0].contains("`alpha`"), "{want:?}");
    for _ in 0..RUNS {
        assert_eq!(messages(), want);
    }
}
