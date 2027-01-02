//! std support code (22.2, 22.4). Each intrinsic's implementation lives here once; the
//! interpreter calls it directly and native code will call it through a C-ABI symbol (R561).
//! Functions take and return plain Rust data, never interpreter values.

#![cfg_attr(not(feature = "hosted"), no_std)]

extern crate alloc;

#[allow(unsafe_code)]
pub mod abi;
#[allow(unsafe_code)]
pub mod abort;
#[allow(unsafe_code)]
pub mod actor;
#[allow(unsafe_code)]
pub mod arena;
#[cfg(all(not(feature = "hosted"), not(test)))]
#[allow(unsafe_code)]
mod bare;
#[cfg(feature = "hosted")]
pub mod beneath;
#[allow(unsafe_code)]
pub mod bigint;
#[cfg(all(not(feature = "hosted"), target_arch = "x86_64"))]
#[allow(unsafe_code)]
#[path = "bare/linux.rs"]
mod board;
#[allow(unsafe_code)]
pub mod bound;
#[allow(unsafe_code)]
pub mod bytes;
#[cfg(all(not(feature = "hosted"), target_arch = "x86_64"))]
#[allow(unsafe_code)]
#[path = "bare/c.rs"]
mod c;
#[allow(unsafe_code)]
pub mod chan;
#[allow(unsafe_code)]
pub mod chars;
#[allow(unsafe_code)]
pub mod civil;
pub mod cli;
#[allow(unsafe_code)]
pub mod cluster;
pub mod collections;
pub mod cov;
#[cfg(feature = "hosted")]
pub mod cputime;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
pub mod crypto_rand;
pub mod csv;
#[allow(unsafe_code)]
pub mod csvslots;
#[allow(unsafe_code)]
pub mod deadline;
#[allow(unsafe_code)]
pub mod dq;
#[allow(unsafe_code)]
pub mod dynslots;
pub mod elem;
#[allow(unsafe_code)]
pub mod envhandler;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
pub mod explore;
#[allow(unsafe_code)]
pub mod fault;
#[allow(unsafe_code)]
pub mod ffi;
pub mod fmt;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
pub mod fshandler;
#[allow(unsafe_code)]
pub mod futex;
#[allow(unsafe_code)]
pub mod heap;
#[allow(unsafe_code)]
pub mod held;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
mod hostabi;
pub mod json;
#[allow(unsafe_code)]
mod jsonplan;
#[allow(unsafe_code)]
pub mod jsonslots;
pub mod keyhash;
#[cfg(all(feature = "hosted", unix))]
#[allow(unsafe_code)]
mod last_words;
#[allow(unsafe_code)]
pub mod lazy;
#[cfg(feature = "hosted")]
pub mod limits;
pub mod list;
#[allow(unsafe_code)]
pub mod listblock;
#[allow(unsafe_code)]
pub mod loghandler;
#[allow(unsafe_code)]
pub mod map;
pub mod math;
#[allow(unsafe_code)]
pub mod metricshandler;
pub mod nan;
pub mod num;
mod os;
pub mod panic_kind;
pub mod panic_text;
pub mod path;
#[allow(unsafe_code)]
pub mod pathabi;
pub mod pct;
#[cfg_attr(not(feature = "hosted"), path = "bare/pool.rs")]
#[allow(unsafe_code)]
pub mod pool;
#[allow(unsafe_code)]
pub mod pq;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
pub mod proc_io;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
pub mod processor;
#[allow(unsafe_code)]
pub mod profile;
pub mod rand;
pub mod record_text;
pub mod regex;
#[allow(unsafe_code)]
pub mod regexabi;
#[allow(unsafe_code)]
pub mod replay;
#[allow(unsafe_code)]
pub mod sched;
#[allow(unsafe_code)]
pub mod scope;
#[allow(unsafe_code)]
pub mod select;
#[cfg_attr(not(feature = "hosted"), path = "bare/signal.rs")]
#[allow(unsafe_code)]
pub mod signal;
#[allow(unsafe_code)]
pub mod slice;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
mod small;
pub mod sort;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
pub mod stack_guard;
#[allow(unsafe_code)]
pub mod stamp;
#[allow(unsafe_code)]
pub mod strindex;
#[allow(unsafe_code)]
pub mod strview;
mod table;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
pub mod testhost;
pub mod text;
pub mod time;
#[allow(unsafe_code)]
pub mod timeabi;
pub mod tracewire;
pub mod waits;
#[allow(unsafe_code)]
pub mod wide;
pub mod wire;
#[allow(unsafe_code)]
pub mod wireslots;
#[cfg(feature = "hosted")]
#[allow(unsafe_code)]
pub mod world;
