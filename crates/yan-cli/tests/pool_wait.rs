//! An arm of a plain `par` waits on the pool for one that can leave only where it changes what a
//! name outside the block owns (R1620, #5074).

mod common;

use std::process::Command;

/// How many arms of `both` wait, whose second arm is `arm`.
fn waits(name: &str, arm: &str) -> usize {
    let dir = std::env::temp_dir().join(format!("yan-pool-wait-{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("pool_wait.yag");
    let source = format!(
        "def check(n: int) -> int fail str:
    if n > 9:
        fail \"no\"
    return n

def total(xs: list[int]) -> int:
    n = 0
    for x in xs:
        n = n + x
    return n

def grow(var xs: list[int]) -> int:
    xs.append(1)
    return len(xs)

def both(var xs: list[int], v: View[int], n: int) -> int fail str:
    b = 0
    par:
        a = check(n)?
        {arm}
    return a + b

pub def main() uses io:
    xs = [1, 2]
    ys = [3]
    r = both(&xs, ys.view(), 3) else e -> 0
    io.print(f\"{{r}} {{xs}}\")
"
    );
    std::fs::write(&file, source).unwrap();
    let out = Command::new(common::yan())
        .args(["view", "--as", "mir"])
        .arg(&file)
        .output()
        .unwrap();
    let mir = String::from_utf8_lossy(&out.stdout);
    let errors = String::from_utf8_lossy(&out.stderr);
    assert!(mir.contains("rt.pool_run("), "{name}: {errors}");
    mir.matches("rt.pool_wait(").count()
}

#[test]
fn an_arm_that_only_reads_waits_for_none() {
    assert_eq!(waits("reads", "b = total(xs)"), 0);
    assert_eq!(waits("reads-a-view", "b = v[0] + len(xs)"), 0);
    assert_eq!(waits("may-leave-too", "b = check(xs[0])?"), 0);
    assert_eq!(waits("its-own-list", "b = total([n, n + 1])"), 0);
}

#[test]
fn an_arm_that_changes_a_list_of_the_caller_waits() {
    assert_eq!(waits("appends", "xs.append(n)"), 1);
    assert_eq!(waits("writes-an-element", "xs[0] = n"), 1);
    assert_eq!(waits("lends", "b = grow(&xs)"), 1);
    assert_eq!(waits("replaces", "xs = [n]"), 1);
}
