//! Reads each file of MIR text named on the command line and prints it again with what the
//! validator finds, in the format of `selfhost/llvm/src/main.yn`, so that the reader written in
//! Yan can be compared with this one byte for byte (#4712).

use yan_mir::{Form, Program};

fn main() {
    for p in std::env::args().skip(1) {
        let text = std::fs::read_to_string(&p).expect("readable file");
        println!("file {p}");
        match Program::parse(&text) {
            Err(e) => println!("line {} is no MIR", e.line),
            Ok(m) => {
                println!("{m}");
                for v in m.validate(Form::Backend) {
                    println!("{v}");
                }
            }
        }
    }
}
