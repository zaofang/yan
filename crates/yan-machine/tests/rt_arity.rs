//! A runtime call with other than its function's arity (`RtFn::arity`) stops the machine with a
//! fault naming the call, rather than reading operands that are not there (#3292 item 21).

use yan_machine::{Stop, run};
use yan_mir::Program;

fn program(call: &str) -> Program {
    format!("mir 1\nmain fn0\n\nfn 0 \"main\"() -> (unit) {{\nbb0:\n  {call}\n  ret ()\n}}\n")
        .parse()
        .expect("parses")
}

#[test]
fn a_runtime_call_with_the_wrong_arity_is_a_fault() {
    for (call, got) in [("rt.print()", 0), ("rt.eprint(1, 2)", 2)] {
        let p = program(call);
        assert!(
            p.validate(yan_mir::Form::Backend)
                .iter()
                .any(|v| v.rule.code() == "I104"),
            "{call}"
        );
        match run(&p, false) {
            Err(Stop::Fault(m)) => {
                assert!(m.contains(&format!("takes 1 arguments, got {got}")), "{m}")
            }
            Err(other) => panic!("{call}: {other:?}"),
            Ok(_) => panic!("{call}: ran"),
        }
    }
}
