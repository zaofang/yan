//! Yan Core checks the marker capabilities where the code that needs them is (`nondet`): a call
//! that depends on other tasks needs `nondet` in scope (6.5, E709, #4385), a closure whose body
//! runs one captures it whether or not it is marked `uses nondet` (7.2, R1025), and a `shield`
//! block needs `shield` (9.4, R812).

use crate::check;

fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line))
        .collect()
}

fn at(code: &str, lines: &[u32]) -> Vec<(String, u32)> {
    lines.iter().map(|l| (code.to_owned(), *l)).collect()
}

/// A function `f` with the parameters `caps` and the body `body`, beside the records a spawn
/// names.
fn func(caps: &str, params: &str, ret: &str, body: &str) -> String {
    let caps = if params.is_empty() {
        caps.trim_end_matches(", ")
    } else {
        caps
    };
    format!(
        "pub record Block {{}}
pub record Reject {{}}
pub record Cancelled {{}}
pub record Timeout {{}}
record C {{ n: i64 }}
fn f({caps}{params}) -> {ret} {{
{body}
}}
"
    )
}

const ND: &str = "cap nondet: Nondet, ";

#[test]
fn a_task_dependent_call_needs_nondet() {
    let count = "    let n: i64 = std.sync.arc.strong_count[i64](let a)\n    ret n";
    assert_eq!(
        codes(&func("", "let a: Arc[i64]", "i64", count)),
        at("E709", &[8])
    );
    assert_eq!(codes(&func(ND, "let a: Arc[i64]", "i64", count)), []);
    let recv = "    let v: Option[i64] = std.chan.receiver.try_recv[i64](inout r)\n    ret ()";
    assert_eq!(
        codes(&func("", "inout r: Receiver[i64]", "Unit", recv)),
        at("E709", &[8])
    );
    let drain = "    let u: Unit = std.scope.drain(let s, let g)\n    ret u";
    let params = "let s: Scope, let g: Duration";
    assert_eq!(codes(&func("", params, "Unit", drain)), at("E709", &[8]));
    assert_eq!(codes(&func(ND, params, "Unit", drain)), []);
}

#[test]
fn select_and_a_lossy_spawn_need_nondet() {
    let select = "    var k: List[i64] = std.list.new[i64]()
    var t: List[MonoInstant] = std.list.new[MonoInstant]()
    let i: i64 = std.prelude.select_wait(let k, let t)?
    ret i";
    let ret = "i64 fail Cancelled | Timeout";
    assert_eq!(codes(&func("", "", ret, select)), at("E709", &[10]));
    assert_eq!(codes(&func(ND, "", ret, select)), []);
    let spawn = |p: &str, code: u8| {
        format!(
            "    let s: C = C {{ n: 0 }}
    let a: Actor[C, {p}] = std.actor.spawn_as[C, {p}](sink s, let 8, let {code})
    ret ()"
        )
    };
    assert_eq!(codes(&func("", "", "Unit", &spawn("Block", 0))), []);
    let reject = spawn("Reject", 3);
    assert_eq!(codes(&func("", "", "Unit", &reject)), at("E709", &[9]));
    assert_eq!(codes(&func(ND, "", "Unit", &reject)), []);
    // The runtime code decides how the actor behaves, whatever `P` says (R974).
    let coded = spawn("Block", 3);
    assert_eq!(codes(&func("", "", "Unit", &coded)), at("E709", &[9]));
}

/// A closure `g` whose body runs `call`, marked `uses nondet` when `marked`, then `rest`.
fn closure(marked: bool, call: &str, rest: &str) -> String {
    let uses = if marked { " uses nondet" } else { "" };
    format!(
        "    let g: Fn(let i64) -> i64 = fn [let a](let k: i64) -> i64{uses} {{
{call}
        ret k
    }}
{rest}"
    )
}

const COUNT: &str = "        let n: i64 = std.sync.arc.strong_count[i64](let a)";

#[test]
fn a_closure_that_runs_one_is_checked_where_it_is_made() {
    let fnty = "Fn(let i64) -> i64";
    // Without `nondet` in scope the call is E709 once, at the call, and the closure carries
    // nothing out: returning it is no second report (#4385).
    for marked in [true, false] {
        let body = closure(marked, COUNT, "    ret g");
        assert_eq!(
            codes(&func("", "let a: Arc[i64]", fnty, &body)),
            at("E709", &[9])
        );
    }
    // With it, the closure captures `nondet`, marked or not: returned it escapes (E306 at the
    // closure, R467), called where it is made it stays (R1025).
    for marked in [true, false] {
        let body = closure(marked, COUNT, "    ret g");
        assert_eq!(
            codes(&func(ND, "let a: Arc[i64]", fnty, &body)),
            at("E306", &[8])
        );
        let body = closure(marked, COUNT, "    let m: i64 = g(let 1)\n    ret m");
        assert_eq!(codes(&func(ND, "let a: Arc[i64]", "i64", &body)), []);
    }
}

#[test]
fn a_closure_that_spawns_a_lossy_actor_or_selects_captures_nondet() {
    let fnty = "Fn(let i64) -> i64";
    let spawn = "        let s: C = C { n: 0 }
        let r: Actor[C, Reject] = std.actor.spawn_as[C, Reject](sink s, let 8, let 3)";
    let body = closure(false, spawn, "    ret g");
    assert_eq!(
        codes(&func(ND, "let a: Arc[i64]", fnty, &body)),
        at("E306", &[8])
    );
    let block = spawn.replace("Reject", "Block").replace("let 3", "let 0");
    let body = closure(false, &block, "    ret g");
    assert_eq!(codes(&func(ND, "let a: Arc[i64]", fnty, &body)), []);
    let select = "        var ks: List[i64] = std.list.new[i64]()
        var ts: List[MonoInstant] = std.list.new[MonoInstant]()
        let i: Result[i64, Cancelled | Timeout] = try std.prelude.select_wait(let ks, let ts)";
    let body = closure(false, select, "    ret g");
    assert_eq!(
        codes(&func(ND, "let a: Arc[i64]", fnty, &body)),
        at("E306", &[8])
    );
}

/// `nd` makes an unmarked closure that runs `strong_count` and gives it to `to`; `loud` declares
/// `nondet` and `quiet` does not.
fn given_to(to: &str) -> String {
    format!(
        "fn nd(cap nondet: Nondet, let a: Arc[i64]) -> i64 {{
    let g: Fn(let i64) -> i64 = fn [let a](let k: i64) -> i64 {{
        let n: i64 = std.sync.arc.strong_count[i64](let a)
        ret n
    }}
    let n: i64 = {to}
    ret n
}}
fn loud(cap nondet: Nondet, let f: Fn(let i64) -> i64) -> i64 {{
    let n: i64 = f(let 1)
    ret n
}}
fn quiet(let f: Fn(let i64) -> i64) -> i64 {{
    let n: i64 = f(let 1)
    ret n
}}
"
    )
}

#[test]
fn an_unmarked_closure_that_runs_one_needs_a_callee_that_declares_nondet() {
    assert_eq!(codes(&given_to("loud(cap nondet, let g)")), []);
    assert_eq!(codes(&given_to("quiet(let g)")), at("E301", &[7]));
}

#[test]
fn a_shield_block_needs_shield() {
    let body = "    let t: MonoInstant = std.time.monotonic(cap time)
    shield t {
        ret 1
    }";
    let caps = "cap time: Time";
    let src = |caps: &str| func(caps, "", "i64 fail ShieldTimeout", body);
    let with = |s: String| format!("pub record ShieldTimeout {{}}\n{s}");
    assert_eq!(codes(&with(src(caps))), at("E301", &[10]));
    assert_eq!(
        codes(&with(src(&format!("cap shield: Shield, {caps}")))),
        []
    );
}

#[test]
fn sharing_a_handle_needs_nondet_but_cluster_spawns_remote_does_not() {
    let share = |h: &str, f: &str| {
        format!(
            "    let s: C = C {{ n: 0 }}
    let {h}: Actor[C, Block] = std.actor.spawn_as[C, Block](sink s, let 8, let 0)
    let r: Remote[Actor[C, Block]] = {f}[C, Block](let {h})
    ret r"
        )
    };
    let ret = "Remote[Actor[C, Block]]";
    for h in ["h", "_t1"] {
        let src = func("", "", ret, &share(h, "std.actor.share"));
        assert_eq!(codes(&src), at("E709", &[10]));
        assert_eq!(codes(&func(ND, "", ret, &share(h, "std.actor.share"))), []);
    }
    // `cluster.spawn` elaborates to `std.cluster.remote` of its start's handle (R989).
    assert_eq!(
        codes(&func("", "", ret, &share("_t1", "std.cluster.remote"))),
        []
    );
}

/// `mk` makes a closure `g` that opens a `shield` block, then `rest`; `mk` declares `shield`
/// when `held`.
fn shielding(held: bool, rest: &str) -> String {
    let cap = if held { "cap shield: Shield, " } else { "" };
    format!(
        "pub record ShieldTimeout {{}}
fn mk({cap}cap time: Time) -> Fn(let MonoInstant) -> i64 fail ShieldTimeout {{
    let g: Fn(let MonoInstant) -> i64 fail ShieldTimeout = fn [](let t: MonoInstant) -> i64 fail ShieldTimeout {{
        shield t {{
            ret 1
        }}
    }}
{rest}
}}
fn quiet(let f: Fn(let MonoInstant) -> i64 fail ShieldTimeout) -> Fn(let MonoInstant) -> i64 fail ShieldTimeout {{
    ret f
}}
"
    )
}

#[test]
fn a_closure_that_opens_a_shield_captures_shield() {
    // It escapes with `shield` as a `nondet` capture does (E306 at the closure, R467).
    assert_eq!(codes(&shielding(true, "    ret g")), at("E306", &[4]));
    // Given to a callee that does not declare `shield`, it is E301 there (R1025), and returned
    // through the callee that passes it on, E306 at the closure (R1525).
    let to_quiet =
        "    let h: Fn(let MonoInstant) -> i64 fail ShieldTimeout = quiet(let g)\n    ret h";
    let mut got = codes(&shielding(true, to_quiet));
    got.sort();
    assert_eq!(got, [("E301".to_owned(), 9), ("E306".to_owned(), 4)]);
    // Without `shield` in scope the block is E301 once, and the closure carries nothing out.
    assert_eq!(codes(&shielding(false, "    ret g")), at("E301", &[5]));
}
