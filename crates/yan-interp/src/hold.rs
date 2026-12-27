//! Output a plain `par` holds until it joins (`yan_rt::held`, R1088, R1515).
//!
//! The interpreter runs a plain `par`'s arms in source order in the frame that opened it. A
//! context per running task, in a [`yan_rt::held::Chain`], keeps what its open blocks wrote;
//! a frame that ends, however it does, ends the blocks it opened, and what they held is written
//! unless the frame ended in a `stack` panic. Each `par concurrent` task has its own context,
//! since its writes interleave with other tasks' and go out at once (9.2). A write goes to the
//! innermost context that holds, and what a context stops holding goes to the next one down
//! that holds, or out.

use std::io::Write;

use yan_rt::held::{Held, Hold, Stream};

use crate::{Interp, R, Stop, unsupported};

/// Write `bytes` to `to`, or hold them while a plain `par` is open.
fn write(it: &mut Interp, to: Stream, bytes: &[u8]) -> R<()> {
    if it.holds.hold(to, bytes) {
        return Ok(());
    }
    out(it, to, bytes)
}

fn out(it: &mut Interp, to: Stream, bytes: &[u8]) -> R<()> {
    match to {
        Stream::Out => it
            .out
            .write_all(bytes)
            .or_else(|e| unsupported(format!("stdout: {e}"))),
        Stream::Err => std::io::stderr()
            .write_all(bytes)
            .or_else(|e| unsupported(format!("stderr: {e}"))),
    }
}

/// Write a line of text and a newline to stdout or stderr, or hold it.
pub(crate) fn line(it: &mut Interp, to: Stream, s: &str) -> R<()> {
    write(it, to, format!("{s}\n").as_bytes())
}

/// A plain `par` in the frame at `base` begins.
pub(crate) fn begin(it: &mut Interp, base: usize) {
    it.holds.begin(base);
}

/// The innermost plain `par` joined.
pub(crate) fn end(it: &mut Interp) -> R<()> {
    let held = it.holds.end();
    write_out(it, held)
}

/// The frame at `base` ended with `r`: the blocks it opened end with it.
pub(crate) fn end_frame<T>(it: &mut Interp, base: usize, r: &R<T>) -> R<()> {
    let held = it.holds.end_frame(base, overflowed(r));
    write_out(it, held)
}

/// Whether `r` is a `stack` panic, after which nothing held is written (R1515).
pub(crate) fn overflowed<T>(r: &R<T>) -> bool {
    matches!(r, Err(Stop::Panic(p)) if p.kind == yan_rt::stack_guard::KIND)
}

/// Run a `par concurrent` task in its own context `h`.
pub(crate) fn enter_task(it: &mut Interp, h: Hold) {
    it.holds.enter(h);
}

/// The running task stopped or parked: its context, for the task to keep.
pub(crate) fn leave_task(it: &mut Interp) -> Hold {
    it.holds.leave()
}

/// A task ended with its context `h`, which may still hold for blocks its own frame opened
/// and did not join (a `fail` or `return` out of one): written unless it ended in an overflow.
pub(crate) fn finish_task(it: &mut Interp, h: Hold, overflowed: bool) -> R<()> {
    let held = it.holds.finish(h, overflowed);
    write_out(it, held)
}

/// What no context holds any more, written.
fn write_out(it: &mut Interp, held: Held) -> R<()> {
    for (to, b) in held {
        out(it, to, &b)?;
    }
    Ok(())
}
