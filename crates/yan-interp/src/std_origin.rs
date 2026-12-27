//! The names the running program's std values carry (17.2, R1498, #4188).
//!
//! The interpreter erases types, so a value's record name is its type: a module's own
//! `EncodingError` and std's must not carry the same one. Where the module declares a type of a
//! std type's name, Yan Core holds std's as its copy `std.<module>.<name>`
//! (`yan_core::std_origin`), and a value of the copy carries that full path, whether a Yan Core
//! constructor or the interpreter's std code makes it; elsewhere std's values carry the bare
//! name. Every std constructor names its value through [`name`], and every place that gives a
//! value std's behaviour asks [`is`], never the bare name alone. Compiling a module sets the
//! table for the runs on its thread.

use std::cell::RefCell;

use yan_core::ast::Module;
use yan_core::std_origin::Copies;

use crate::Sym;

thread_local! {
    static COPIES: RefCell<Copies> = RefCell::new(Copies::default());
}

/// Hold `m`'s copies for the runs that follow on this thread.
pub(crate) fn set(m: &Module) {
    let copies = Copies::of(&m.items);
    COPIES.with(|c| *c.borrow_mut() = copies);
}

/// The name a value of std module `module`'s type `bare` carries in the running program: its
/// copy's full path where the program declares one, else `bare`.
pub(crate) fn name(module: &str, bare: &str) -> Sym {
    COPIES.with(|c| {
        let c = c.borrow();
        if c.is_empty() {
            Sym::from(bare)
        } else {
            Sym::from(c.name(module, bare))
        }
    })
}

/// Whether a value carrying record name `n` is of std module `module`'s type `bare`, never of a
/// module's own type of the name.
pub(crate) fn is(n: &str, module: &str, bare: &str) -> bool {
    COPIES.with(|c| c.borrow().is(n, module, bare))
}

/// The record name `n` as it is shown: a std type's bare name.
pub(crate) fn shown(n: &str) -> &str {
    yan_core::std_copy::bare(n)
}
