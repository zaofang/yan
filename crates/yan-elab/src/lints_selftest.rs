use crate::{Options, elaborate};

fn codes(src: &str, library: bool) -> Vec<String> {
    let (m, _) = yan_yag::parse("t.yag", src, true);
    let opts = Options {
        library,
        ..Options::default()
    };
    let (_, d) = elaborate("t.yag", src, &m.expect("parses"), opts).expect("supported");
    d.into_iter().map(|d| d.code).collect()
}

fn has(src: &str, library: bool, code: &str) -> bool {
    codes(src, library).iter().any(|c| c == code)
}

const EXPORTS: &str = "\
@export
pub def add(a: int, b: int) -> int:
    return a + b

@export(name=\"add\")
pub def plus(a: int, b: int) -> int:
    return a + b
";

#[test]
fn duplicate_export_names_are_e909() {
    assert!(has(EXPORTS, false, "E909"));
    let distinct = EXPORTS.replace("name=\"add\"", "name=\"plus\"");
    assert!(!has(&distinct, false, "E909"));
}

const FAILS: &str = "\
pub def load(p: str) -> int fail Error:
    return 1
";

#[test]
fn library_items_failing_with_error_are_w834() {
    assert!(has(FAILS, true, "W834"));
    assert!(!has(FAILS, false, "W834"));
    assert!(!has(&FAILS.replace("pub def", "def"), true, "W834"));
}

/// #4125: W818, the blocking check behind W855 and W834 name std's `Cancelled` and `Error` as
/// the module has them: the copy beside a module's own type of that name, never the module's.
#[test]
fn std_failure_lints_see_std_types_beside_a_modules_own() {
    let own = "class Cancelled:\n    why: str\n\n";
    let discard = "def nap() -> None uses time:\n    time.sleep(10 * ms) else return\n";
    assert!(has(discard, false, "W818"));
    assert!(has(&format!("{own}{discard}"), false, "W818"));
    let shield = "def hold() -> int fail error.Cancelled | Timeout | ShieldTimeout uses time, shield:\n\
                  \x20   with shield(1 * s):\n        time.sleep(1 * ms)?\n        return 1\n";
    assert!(!has(shield, false, "W855"));
    assert!(!has(&format!("{own}{shield}"), false, "W855"));
    let error = "pub class Error:\n    \"\"\"Mine.\"\"\"\n    why: str\n\n";
    assert!(!has(&format!("{error}{FAILS}"), true, "W834"));
    assert!(has(
        &FAILS.replace("fail Error", "fail error.Error"),
        true,
        "W834"
    ));
}

/// #4125: W834 follows the module's aliases. `type Error = error.Error` names std `Error`, so
/// `fail Error` through it is W834; an alias to the module's own type is not.
#[test]
fn w834_follows_a_modules_alias_to_std_error() {
    let std = "type Error = error.Error\n\n";
    assert!(has(&format!("{std}{FAILS}"), true, "W834"));
    let through =
        "type Failure = error.Error | Gone\n\nclass Gone:\n    \"\"\"Gone.\"\"\"\n    pass\n\n";
    assert!(has(
        &format!("{through}{}", FAILS.replace("fail Error", "fail Failure")),
        true,
        "W834"
    ));
    let mine = "class Mine:\n    \"\"\"Mine.\"\"\"\n    why: str\n\ntype Error = Mine\n\n";
    assert!(!has(&format!("{mine}{FAILS}"), true, "W834"));
}

#[test]
fn easily_mistaken_names_are_w801() {
    let src = "def f(l1: int, ll: int) -> int:\n    return l1 + ll\n";
    assert!(has(src, false, "W801"));
    let src = "def f(rate: int, lr: int) -> int:\n    return rate + lr\n";
    assert!(!has(src, false, "W801"));
}

#[test]
fn a_name_is_w801_against_its_module_but_not_another_function() {
    let src = "def lO() -> int:\n    return 0\n\ndef f(l0: int) -> int:\n    return l0\n";
    assert!(has(src, false, "W801"));
    let src = "def f(l1: int) -> int:\n    return l1\n\ndef g(ll: int) -> int:\n    return ll\n";
    assert!(!has(src, false, "W801"));
}

const SPIN: &str = "\
def waiter(flag: Atomic[int]) -> None uses nondet:
    while flag.load(LoadOrdering.Acquire()) == 0:
        pass

def setter(flag: Atomic[int]) -> None uses nondet:
    flag.store(1, StoreOrdering.Release())

def main() uses nondet:
    flag = Atomic[int](0)
    par:
        waiter(flag)
        setter(flag)
";

#[test]
fn spinning_on_an_atomic_another_branch_writes_is_w814() {
    assert!(has(SPIN, false, "W814"));
    let concurrent = SPIN.replace("    par:", "    par concurrent:");
    assert!(!has(&concurrent, false, "W814"));
}
