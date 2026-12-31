//! `x.size()` runs the method that an impl gives the type of `x`, whatever kind of expression `x`
//! is, and not this module's function `size` (R1342, #4803). A receiver that is no place, such as a
//! literal, has no type until it is lowered. The interpreter alone runs the methods of lists, maps,
//! sets and tuples (#4807).

mod common;

#[test]
fn every_kind_of_receiver_runs_its_types_method() {
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/method_receivers.yn");
    let out = std::process::Command::new(common::yan())
        .args(["run", "--backend", "interp", file])
        .output()
        .unwrap();
    let want = "literals 1 2 3 4 5 6 7 8
built 1 6
operators 6 8 8 6 7 5 1
calls 1 9 1 1 9 4
places 1 9 6 4 1 6 6 1
function 0 0
";
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{err}");
}
