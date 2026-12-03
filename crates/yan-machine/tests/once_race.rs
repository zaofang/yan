//! `--ub` over a `Once` or `Lazy` shared by two `par` arms (#2752): the first initialization
//! happens before every observation (6.5), so the arm that reads the value after another arm set it
//! does not race with the write. The edge is the cell's state word, taken with acquire and set with
//! release by the lowering (`yan-mir` `lower/once.rs`), and read by the race detector's
//! release/acquire model; no `Once`-specific edge exists in the detector.

use yan_machine::{Stop, run_seeded};
use yan_mir::{Inst, MemOrder, Program};

/// Both arms call `get_or_init` on one `Once`, the second arm also `get`s it, and both arms
/// `force` one `Lazy`; the values are checked after the join.
const SRC: &str = "module t

fn init(let o: Once[i64]) -> i64 {
    let f: Fn() -> i64 = fn []() -> i64 {
        ret 7
    }
    let v: i64 = std.sync.once.get_or_init[i64](let o, let f)
    ret v
}

fn peek(let o: Once[i64]) -> i64 {
    let got: Option[i64] = std.sync.once.get[i64](let o)
    match got {
        None => {
            ret 0
        }
        Some { value: v } => {
            ret v
        }
    }
}

fn force(let l: Lazy[i64]) -> i64 {
    let v: i64 = std.sync.lazy.force[i64](let l)
    ret v
}

fn main() -> Unit {
    let o: Once[i64] = std.sync.once.Once[i64]()
    let f: Fn() -> i64 = fn []() -> i64 {
        ret 42
    }
    let l: Lazy[i64] = std.sync.lazy.Lazy[i64](sink f)
    par {
        {
            let a: i64 = init(let o)
            let x: i64 = force(let l)
        }
        {
            let b: i64 = init(let o)
            let c: i64 = peek(let o)
            let y: i64 = force(let l)
        }
    }
    assert eq_i64(let a, let 7)
    assert eq_i64(let b, let 7)
    assert eq_i64(let c, let 7)
    assert eq_i64(let x, let 42)
    assert eq_i64(let y, let 42)
    ret ()
}
";

fn program() -> Program {
    let (m, d) = yan_core::parse("t.yir", SRC);
    assert!(d.is_empty(), "{d:?}");
    yan_mir::lower(&m.expect("parses")).expect("lowers")
}

fn outcome(p: &Program, seed: u64) -> Result<(), Stop> {
    run_seeded(p, true, seed).map(|_| ())
}

#[test]
fn the_first_initialization_happens_before_every_observation() {
    let p = program();
    // Seed 0 reads the newest store; the others let an acquire load read an older one, so the
    // second arm may also run its initializer, and the claim keeps the first value.
    for seed in 0..32 {
        if let Err(e) = outcome(&p, seed) {
            panic!("seed {seed}: {e:?}");
        }
    }
}

#[test]
fn without_the_acquire_and_release_the_value_races() {
    let mut p = program();
    let mut weakened = 0;
    for f in &mut p.funcs {
        for b in &mut f.blocks {
            for i in &mut b.insts {
                if let Inst::Atomic { order, failure, .. } = i {
                    *order = MemOrder::Relaxed;
                    *failure = MemOrder::Relaxed;
                    weakened += 1;
                }
            }
        }
    }
    assert!(weakened > 0, "the state word is taken with atomic accesses");
    match outcome(&p, 0) {
        Err(Stop::Ub(1, msg)) => assert!(msg.contains("races"), "{msg}"),
        other => panic!("expected a race, got {other:?}"),
    }
}
