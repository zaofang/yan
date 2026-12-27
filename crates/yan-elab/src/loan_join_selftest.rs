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
    let checked = yan_check::check_after("t.yag", src, &m, false, &d);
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

#[test]
fn statements_after_a_return_do_not_reach_the_join() {
    let src = "def f(var xs: list[int]) -> int:\n    c = len(xs) > 2\n    v: View[int] = xs\n    hs: list[View[int]] = []\n    if c:\n        hs.append(v)\n        return 1\n        pass\n    else:\n        hs = []\n    xs.clear()\n    return len(hs)\n\n\
               pub def main() uses io:\n    ys = [1, 2, 3]\n    io.print(f\"{f(&ys)}\")\n";
    assert!(!codes(src).contains(&"E402".to_string()));
}

/// The view-check codes of a Yan module.
fn yn_codes(src: &str) -> Vec<String> {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (m, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    let checked = yan_check::check_after("t.yn", src, &m, false, &d);
    d.into_iter()
        .chain(checked)
        .map(|d| d.code)
        .filter(|c| c == "E402")
        .collect()
}

#[test]
fn a_labelled_break_out_of_a_nested_loop_reaches_the_join() {
    let src = "main() uses io =\n  var xs = [1, 2, 3]\n  let ys = [4]\n  let c = xs.len() > 2\n  let v: View[int] = xs\n  var hs: List[View[int]] = []\n  if c\n    hs.append(v)\n    outer: while True\n      for k in ys\n        break outer\n  else\n    hs = []\n  xs.clear()\n  for g in hs\n    io.print(\"\\(g.len())\")\n";
    assert_eq!(yn_codes(src), ["E402"]);
}

#[test]
fn a_loan_made_late_in_a_loop_body_reaches_the_top_of_the_next_iteration() {
    // The second iteration clears `xs` while `hs` holds a closure that reads it (#3407).
    let src = "def adder(s: View[int]) -> Callable[[int], int] from s:\n    return lambda i: s[i] + 1\n\n\
               def register(var hs: list[Callable[[int], int]], f: Callable[[int], int]) -> int:\n    hs.append(f)\n    return 0\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    hs: list[Callable[[int], int]] = []\n    k = 0\n    while k < 2:\n        xs.clear()\n        _ = register(&hs, adder(xs))\n        k = k + 1\n    io.print(f\"{hs[0](0)}\")\n";
    assert!(codes(src).contains(&"E402".to_string()));
}

#[test]
fn a_loan_carried_by_continue_reaches_the_top_of_the_next_iteration() {
    // Only the `continue` path carries the loan back: the end of the body drops it (#3407).
    let src = "def adder(s: View[int]) -> Callable[[int], int] from s:\n    return lambda i: s[i] + 1\n\n\
               def register(var hs: list[Callable[[int], int]], f: Callable[[int], int]) -> int:\n    hs.append(f)\n    return 0\n\n\
               pub def main() uses io:\n    xs = [1, 2, 3]\n    hs: list[Callable[[int], int]] = []\n    k = 0\n    while k < 2:\n        k = k + 1\n        xs.clear()\n        if k > 0:\n            _ = register(&hs, adder(xs))\n            continue\n        hs = []\n    io.print(f\"{hs[0](0)}\")\n";
    assert!(codes(src).contains(&"E402".to_string()));
}

#[test]
fn a_view_bound_in_the_body_is_bound_again_before_its_next_use() {
    let src = "pub def main() uses io:\n    xs = [1, 2, 3]\n    for i in range(2):\n        xs.append(i)\n        w: View[int] = xs\n        io.print(f\"{len(w)}\")\n";
    assert!(codes(src).is_empty());
}

#[test]
fn each_stage_expansion_of_a_loop_keeps_its_own_back_edge() {
    // Only the `k == 0` copy of the loop lends `ys` to `w` (#3407).
    let src = "main() uses io =\n  let xs = [1]\n  var ys = [2]\n  var w: View[int] = xs\n  #for k in [0, 1]\n    w = xs\n    for i in range(2)\n      #if k == 0\n        w = ys\n      else\n        w = xs\n    #if k == 1\n      ys.clear()\n    io.print(\"\\(w.len())\")\n";
    assert!(yn_codes(src).is_empty());
}

#[test]
fn a_staged_break_ends_the_loop_body() {
    // The selected `#if` branch always breaks, so no second iteration sees `v` view `ys`.
    let src = "main() uses io =\n  let xs = [1]\n  var ys = [2]\n  var v: View[int] = xs\n  var w: View[int] = xs\n  while True\n    w = v\n    #if True\n      v = ys\n      break\n  ys.clear()\n  io.print(\"\\(w.len())\")\n";
    assert!(yn_codes(src).is_empty());
}

#[test]
fn a_retry_starts_from_the_stage0_allowance_of_the_pass_it_replaces() {
    // One pass unrolls 12000 of the 20000 allowed; the loop's back edge forces a second (#3450).
    let src = "main() uses io =\n  let xs = [1]\n  var ys = [2]\n  var v: View[int] = xs\n  var w: View[int] = xs\n  #for k in range(0, 12000)\n    let y = k\n  for i in range(2)\n    w = v\n    v = ys\n  io.print(\"\\(w.len())\")\n";
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (_, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    assert!(!d.iter().any(|d| d.code == "E261"), "{d:?}");
}

/// Every code the elaborator gives the Yan program `src`.
fn yn_diags(src: &str) -> Vec<String> {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let (m, d) = elaborate("t.yn", src, &h, Options::default()).expect("supported");
    let checked = yan_check::check_after("t.yn", src, &m, false, &d);
    d.into_iter().chain(checked).map(|d| d.code).collect()
}

#[test]
fn each_copy_of_a_loop_under_a_repeated_staged_value_keeps_its_own_back_edge() {
    // Both copies run under `k == 0`; only the first starts with `v` viewing `ys`.
    let src = "pub main() uses io =\n  let xs = [1]\n  var ys = [2]\n  var v: View[int] = ys\n  var w: View[int] = xs\n  #for k in [0, 0]\n    w = xs\n    for i in range(2)\n      w = v\n    v = xs\n  ys.clear()\n  io.print(\"\\(w.len())\")\n";
    assert!(yn_codes(src).is_empty());
}

#[test]
fn a_retry_keeps_the_errors_of_a_template_instance() {
    // The loop's back edge makes the function lowered twice; the instance's E270 stays.
    let src = "bad[n: Nat]() -> int =\n  #compile_error(\"reject\")\n  0\n\n\
               pub main() uses io =\n  let xs = [1]\n  var ys = [2]\n  var v: View[int] = xs\n  var w: View[int] = xs\n  for i in range(2)\n    w = v\n    v = ys\n  io.print(\"\\(w.len()) \\(bad[1]())\")\n";
    assert!(
        yn_diags(src).iter().any(|c| c == "E270"),
        "{:?}",
        yn_diags(src)
    );
}

#[test]
fn a_retry_starts_from_the_subscript_count_of_the_pass_it_replaces() {
    // One pass inlines the subscript 2500 times of the 4096 allowed; the back edge forces a second.
    let src = "type A = { m: int }\n\nimpl Index[int] for A\n  sub at(self, k: int) -> int =\n    yield self.m\n\n\
               pub main() uses io =\n  let a = A(m: 1)\n  var t = 0\n  #for k in range(0, 2500)\n    t = t + a[k]\n  let xs = [1]\n  var ys = [2]\n  var v: View[int] = xs\n  var w: View[int] = xs\n  for i in range(2)\n    w = v\n    v = ys\n  io.print(\"\\(w.len()) \\(t)\")\n";
    assert!(yn_diags(src).is_empty(), "{:?}", yn_diags(src));
}

#[test]
fn a_staged_copy_that_leaves_the_runtime_loop_ends_its_body() {
    // The only copy breaks `outer`, so `v = ys` never reaches the top of the loop body again.
    let src = "pub main() uses io =\n  let xs = [1]\n  var ys = [2]\n  var v: View[int] = xs\n  var w: View[int] = xs\n  outer: while True\n    w = v\n    #for k in [0]\n      v = ys\n      break outer\n  ys.clear()\n  io.print(\"\\(w.len())\")\n";
    assert!(yn_diags(src).is_empty(), "{:?}", yn_diags(src));
}

#[test]
fn a_staged_copy_that_breaks_its_own_loop_still_reaches_the_back_edge() {
    // The copy's `break` leaves only the `#for`, so the loan of `ys` reaches `w` next time round.
    let src = "pub main() uses io =\n  let xs = [1]\n  var ys = [2]\n  var v: View[int] = xs\n  var w: View[int] = xs\n  for i in range(2)\n    w = v\n    #for k in [0]\n      v = ys\n      break\n  ys.clear()\n  io.print(\"\\(w.len())\")\n";
    assert!(
        yn_diags(src).iter().any(|c| c == "E402"),
        "{:?}",
        yn_diags(src)
    );
}

#[test]
fn a_runtime_loop_in_a_staged_copy_keeps_its_own_break() {
    // The inner loop's `break` is its own; the copy still leaves `outer` on every path.
    let src = "pub main() uses io =\n  let xs = [1]\n  var ys = [2]\n  var v: View[int] = xs\n  var w: View[int] = xs\n  outer: while True\n    w = v\n    #for k in [0]\n      for i in range(1)\n        break\n      v = ys\n      break outer\n  ys.clear()\n  io.print(\"\\(w.len())\")\n";
    assert!(yn_diags(src).is_empty(), "{:?}", yn_diags(src));
}

#[test]
fn a_nested_loop_with_the_same_label_keeps_its_break() {
    // The inner `break outer` leaves the inner loop, so the outer one never ends (#3424).
    let src = "f(n: int) -> int =\n  outer: while True\n    outer: while n > 0\n      break outer\n\nmain() uses io =\n  io.print(\"\\(f(1))\")\n";
    assert!(!yn_diags(src).contains(&"E201".to_string()));
}

#[test]
fn a_break_after_a_return_does_not_leave_the_loop() {
    // `break outer` is dead after `return 1`, so the outer loop never ends (#3424).
    let src = "f(ys: List[int]) -> int =\n  outer: while True\n    for k in ys\n      return 1\n      break outer\n\nmain() uses io =\n  io.print(\"\\(f([1]))\")\n";
    assert!(!yn_diags(src).contains(&"E201".to_string()));
}

#[test]
fn a_guarded_bool_case_does_not_cover_its_value() {
    // `True if g` may fail, so the `match` is not exhaustive and `break outer` is reachable.
    let src = "f(b: bool, g: bool) -> int =\n  outer: while True\n    match b\n      True if g ->\n        return 1\n      False ->\n        return 2\n    break outer\n\nmain() uses io =\n  io.print(\"\\(f(True, False))\")\n";
    assert!(yn_diags(src).contains(&"E503".to_string()));
}
