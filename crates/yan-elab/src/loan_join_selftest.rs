//! A loan made on one path through an `if`, a `match` or a loop survives where the paths join
//! (#3361): a reassignment on another path does not clear it, and a mutation on a path that never
//! reaches the join does not see it.

use super::*;

/// The Yan Agent program `src`, lowered and checked: the error codes of both passes.
fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    let checked = yan_check::check("t.yag", src, &m);
    d.iter()
        .chain(&checked)
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.clone())
        .collect()
}

const HEAD: &str = "pub def main() uses io:\n    xs = [1, 2, 3]\n    c = len(xs) > 2\n    v: View[int] = xs\n    hs: list[View[int]] = []\n";
const TAIL: &str = "    for g in hs:\n        io.print(f\"{len(g)}\")\n";

#[test]
fn a_loan_made_in_one_branch_of_an_if_survives_the_join() {
    let body = "    if c:\n        hs.append(v)\n    else:\n        hs = []\n    xs.clear()\n";
    assert_eq!(codes(&format!("{HEAD}{body}{TAIL}")), ["E402"]);
}

#[test]
fn a_loan_made_in_one_arm_of_a_match_survives_the_join() {
    let body = "    match len(xs):\n        case 3:\n            hs.append(v)\n        case _:\n            hs = []\n    xs.clear()\n";
    assert_eq!(codes(&format!("{HEAD}{body}{TAIL}")), ["E402"]);
}

#[test]
fn a_loan_carried_out_by_a_break_survives_the_loop() {
    let body = "    k = 0\n    while k < 3:\n        hs.append(v)\n        if k > 0:\n            break\n        hs = []\n        k = k + 1\n    xs.clear()\n";
    assert_eq!(codes(&format!("{HEAD}{body}{TAIL}")), ["E402"]);
}

#[test]
fn a_mutation_in_the_other_branch_does_not_see_the_loan() {
    let body = "    if c:\n        hs.append(v)\n    else:\n        xs.clear()\n";
    assert!(codes(&format!("{HEAD}{body}{TAIL}")).is_empty());
}

const FNS: &str = "def full(m: MutView[int]) -> MutView[int] from m:\n    return m\n\n\
                   def both(a: MutView[int], b: MutView[int]) -> int:\n    return len(a) + len(b)\n\n\
                   def halves(m: MutView[int], k: int) -> tuple[MutView[int], MutView[int]] from m:\n    return (m[:k], m[k:])\n\n\
                   def stash[T](var hs: list[T], x: T) -> bool:\n    hs.append(x)\n    return True\n\n";

#[test]
fn a_part_mark_survives_a_join_only_where_every_path_holds_it() {
    // With `flag` set, `a` is all of `whole` and overlaps `b`.
    let src = format!(
        "{FNS}pub def main() uses io:\n    xs = [1, 2, 3, 4]\n    flag = len(xs) > 2\n    whole = full(&xs)\n    a, b = halves(&whole, 2)\n    if flag:\n        a = whole\n    n = both(&a, &b)\n    io.print(f\"{{n}}\")\n"
    );
    assert_eq!(codes(&src), ["E402"]);
}

#[test]
fn a_guarded_match_has_no_unmatched_path() {
    // Every case empties `hs`, so the loan made before the `match` ends with it.
    let body = "    hs.append(v)\n    match len(xs):\n        case 3 if c:\n            hs = []\n        case _:\n            hs = []\n    xs.clear()\n";
    assert!(codes(&format!("{HEAD}{body}{TAIL}")).is_empty());
}

#[test]
fn a_loan_made_by_a_guard_survives_the_match() {
    let body = "    match len(xs):\n        case 3 if stash(&hs, v):\n            pass\n        case _:\n            pass\n    xs.clear()\n";
    assert_eq!(codes(&format!("{FNS}{HEAD}{body}{TAIL}")), ["E402"]);
}

#[test]
fn a_branch_that_breaks_lends_only_to_the_loop_exit() {
    // The branch that stores the view leaves the loop, so the mutation after the `if` is safe.
    let src = "pub def main() uses io:\n    xs = [1, 2, 3]\n    hs: list[View[int]] = []\n    k = 0\n    while k < 3:\n        if k > 1:\n            w: View[int] = xs\n            hs.append(w)\n            break\n        else:\n            hs = []\n        xs.clear()\n        k = k + 1\n    for g in hs:\n        io.print(f\"{len(g)}\")\n";
    assert!(codes(src).is_empty());
}
