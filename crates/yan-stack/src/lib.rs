//! The greatest stack depth of a program that has no operating system (17.1, R321), read from the
//! machine code of the finished executable. What its code leaves open, a call through a pointer,
//! comes from the program's MIR and from what is known of the runtime.

mod code;
mod program;
mod runtime;
mod solve;

pub use code::Unknown;

/// The bytes of stack that the executable in `bytes`, built from `program`, needs at most, or why
/// no figure holds. Its symbols are still there.
pub fn bound(bytes: &[u8], program: &yan_mir::Program) -> Result<u64, Unknown> {
    let pointers = program::Pointers::of(program);
    let code = code::Code::read(bytes, &pointers)?;
    solve::Solver::new(&code, &pointers).bound()
}
