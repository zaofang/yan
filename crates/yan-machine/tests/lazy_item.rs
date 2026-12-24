//! Top-level `Lazy` items (RFC 0139 D2, D3) on the machine: two `par` arms and `main` read one
//! item, whose initializer runs once at the first read; the state word orders that write before
//! every read, so `--ub` finds no race, and what the item holds lives until `main` returns, so
//! it is no leak. An initializer that reads its own item is a deadlock.

use yan_machine::{Stop, run_seeded};
use yan_mir::Program;

const SRC: &str = "module t

fn table() -> List[i64] {
    var xs: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 2)
    std.list.append[i64](inout xs, sink 3)
    ret xs
}

lazy t.TABLE: List[i64] = t.table

fn count() -> i64 {
    let v: View[List[i64]] = t.TABLE()
    let n: i64 = std.list.len[i64](let v)
    ret n
}

fn main() -> Unit {
    par {
        {
            let a: i64 = count()
        }
        {
            let v: View[List[i64]] = TABLE()
            let b: i64 = std.list.len[i64](let v)
        }
    }
    let c: i64 = count()
    assert eq_i64(let a, let 2)
    assert eq_i64(let b, let 2)
    assert eq_i64(let c, let 2)
    ret ()
}
";

fn program(src: &str) -> Program {
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(d.is_empty(), "{d:?}");
    yan_mir::lower(&m.expect("parses")).expect("lowers")
}

#[test]
fn every_task_reads_the_one_value_and_it_is_no_leak() {
    let p = program(SRC);
    for seed in 0..16 {
        match run_seeded(&p, true, seed) {
            Ok(leaks) => assert!(
                leaks.is_empty(),
                "seed {seed}: {:?}",
                leaks.iter().map(|l| (l.size, &l.site)).collect::<Vec<_>>()
            ),
            Err(e) => panic!("seed {seed}: {e:?}"),
        }
    }
}

#[test]
fn an_initializer_that_reads_its_own_item_is_a_deadlock() {
    let src = "module t

fn table() -> i64 {
    let v: View[i64] = t.T()
    let n: i64 = copy v
    ret n
}

lazy t.T: i64 = t.table

fn main() -> Unit {
    let v: View[i64] = t.T()
    ret ()
}
";
    match run_seeded(&program(src), true, 0) {
        Err(Stop::Panic { kind, .. }) => assert_eq!(kind, "deadlock"),
        other => panic!("expected a deadlock, got {:?}", other.map(|l| l.len())),
    }
}
