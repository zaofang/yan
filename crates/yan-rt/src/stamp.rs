//! Which sources this runtime was built from, as the name of a symbol. `yan build` looks for the
//! symbol that `yan` was built with, so a `libyan_rt.a` or a bitcode runtime of other sources is an
//! error and not a program that runs old code (#4720).

#[allow(unused_imports)]
use crate::os::prelude::*;
/// The symbol, made by `build.rs` from the sources and `Cargo.lock`.
pub const STAMP: &str = env!("YAN_RT_STAMP");

#[unsafe(export_name = env!("YAN_RT_STAMP"))]
static THIS: u8 = 0;
