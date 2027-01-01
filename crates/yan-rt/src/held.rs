//! Output a plain `par` holds until it joins (9.2, 6.7 R1088 and R1305, 8.3 R1515), in one
//! representation for every engine.
//!
//! Native code's pool holds what each arm writes and writes it at the join in arm order
//! (`pool`). Every engine that runs the arms in source order on one thread (the interpreter, the
//! machine, and native code running a `par` inline) keeps a [`Hold`] per context, which holds
//! what the open blocks wrote in write order, which is arm order. A [`Chain`] keeps a thread's
//! contexts: its own, then one per running `par concurrent` task. A block left by `?`, `fail` or
//! `return` writes what it holds when it is left (the interpreter: when the frame that opened it
//! ends, the same bytes); one left by a panic writes it when the frame that opened it or the
//! run ends, up to and including the panicking arm, since no later arm ran (R1088).
//! After a `stack` panic nothing runs and nothing held is written (RFC 0210 D4, R1515), as
//! native code ends the process in the fault handler.
//!
//! Native code reaches its thread's chain through [`yan_rt_hold_begin`] and
//! [`yan_rt_hold_end`], which the MIR pool pass puts at each plain `par`'s fork, join and exits,
//! and writes through [`write`].

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cell::RefCell;
use core::mem::ManuallyDrop;

/// The stream a write went to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stream {
    Out,
    Err,
}

/// Writes in order, consecutive writes to one stream merged.
pub type Held = Vec<(Stream, Vec<u8>)>;

/// Add `bytes` written to `to` at the end of `held`.
pub fn push(held: &mut Held, to: Stream, bytes: &[u8]) {
    match held.last_mut() {
        Some((s, b)) if *s == to => b.extend_from_slice(bytes),
        _ => held.push((to, bytes.to_vec())),
    }
}

/// The plain `par` blocks open on one thread of an engine that runs the arms in source order,
/// and what they hold.
#[derive(Default, Debug)]
pub struct Hold {
    /// The frame that opened each open block, outermost first: a depth or a stack base, which
    /// grows with each call.
    frames: Vec<usize>,
    held: Held,
}

impl Hold {
    /// Whether a block is open, so a write is held.
    #[inline]
    pub fn holding(&self) -> bool {
        !self.frames.is_empty()
    }

    /// Hold `bytes` written to `to`.
    pub fn hold(&mut self, to: Stream, bytes: &[u8]) {
        push(&mut self.held, to, bytes);
    }

    /// A block opened by `frame` begins.
    #[inline]
    pub fn begin(&mut self, frame: usize) {
        self.frames.push(frame);
    }

    /// The innermost block joined: what is now to be written, once no block is open.
    #[inline]
    pub fn end(&mut self) -> Option<Held> {
        self.frames.pop();
        self.release(false)
    }

    /// The frame `frame` ended, however it did: the blocks it and its callees opened end with
    /// it. What is now to be written, once no block is open, and nothing after an overflow.
    pub fn end_frame(&mut self, frame: usize, overflowed: bool) -> Option<Held> {
        let open = self.frames.len();
        self.frames.retain(|f| *f < frame);
        if self.frames.len() == open {
            return None;
        }
        self.release(overflowed)
    }

    /// What is held, for a context that ended without an overflow; empty after one.
    pub fn finish(self, overflowed: bool) -> Held {
        if overflowed { Held::new() } else { self.held }
    }

    #[inline]
    fn release(&mut self, overflowed: bool) -> Option<Held> {
        if self.holding() || self.held.is_empty() {
            return None;
        }
        let held = core::mem::take(&mut self.held);
        (!overflowed).then_some(held)
    }
}

/// The hold contexts of one thread, outermost first: the thread's own, then one per running
/// `par concurrent` task inside it. Each task has its own context, since its writes interleave
/// with other tasks' and go out at once (9.2). A write goes to the innermost context that
/// holds, and what a context stops holding goes to the next one down that holds, or out.
#[derive(Default, Debug)]
pub struct Chain(Vec<Hold>);

impl Chain {
    pub const fn new() -> Self {
        Self(Vec::new())
    }

    /// Hold `bytes` written to `to` in the innermost context that holds; false when none does,
    /// so they are to be written.
    pub fn hold(&mut self, to: Stream, bytes: &[u8]) -> bool {
        match self.0.iter_mut().rev().find(|h| h.holding()) {
            Some(h) => {
                h.hold(to, bytes);
                true
            }
            None => false,
        }
    }

    /// A block opened by `frame` begins in the running context.
    #[inline]
    pub fn begin(&mut self, frame: usize) {
        self.top().begin(frame);
    }

    /// The innermost block of the running context joined or was left: what is now to be
    /// written.
    #[inline]
    pub fn end(&mut self) -> Held {
        match self.top().end() {
            Some(held) => self.pass_on(held),
            None => Held::new(),
        }
    }

    /// The frame `frame` of the running context ended by a panic: the blocks it and its callees
    /// opened end with it. What is now to be written, and nothing after an overflow.
    pub fn end_frame(&mut self, frame: usize, overflowed: bool) -> Held {
        match self.top().end_frame(frame, overflowed) {
            Some(held) => self.pass_on(held),
            None => Held::new(),
        }
    }

    /// A task starts or resumes with its context `task`.
    pub fn enter(&mut self, task: Hold) {
        self.0.push(task);
    }

    /// The running task stopped or parked: its context, for the task to keep.
    pub fn leave(&mut self) -> Hold {
        self.0.pop().unwrap_or_default()
    }

    /// A task's context `task` ends, however the task did: what it still holds goes to the
    /// context below, unless it overflowed. What is now to be written.
    pub fn finish(&mut self, task: Hold, overflowed: bool) -> Held {
        let held = task.finish(overflowed);
        self.pass_on(held)
    }

    /// The run stops: every context ends, innermost first. What is to be written, and nothing
    /// after an overflow.
    pub fn finish_all(&mut self, overflowed: bool) -> Held {
        let mut out = Held::new();
        while let Some(h) = self.0.pop() {
            for (to, b) in self.finish(h, overflowed) {
                push(&mut out, to, &b);
            }
        }
        out
    }

    fn pass_on(&mut self, held: Held) -> Held {
        let mut out = Held::new();
        for (to, b) in held {
            if !self.hold(to, &b) {
                push(&mut out, to, &b);
            }
        }
        out
    }

    #[inline]
    fn top(&mut self) -> &mut Hold {
        if self.0.is_empty() {
            self.0.push(Hold::default());
        }
        self.0.last_mut().expect("a context")
    }
}

crate::os::per_thread! {
    /// The hold contexts of native code on this thread. Never dropped, so reaching it costs no
    /// destructor check on each plain `par`; a thread ends with every block joined, so its
    /// chain holds no bytes then.
    static CHAIN: RefCell<ManuallyDrop<Chain>> =
        const { RefCell::new(ManuallyDrop::new(Chain::new())) };
}

/// Native code: run `f` on this thread's hold contexts.
#[inline]
pub(crate) fn with_chain<T>(f: impl FnOnce(&mut Chain) -> T) -> T {
    CHAIN.with_borrow_mut(|c| f(c))
}

/// Native code writes `bytes` to `to`: held for the join when this thread runs a pool arm, or
/// by the innermost context that holds, else written.
pub(crate) fn write(to: Stream, bytes: &[u8]) {
    if crate::pool::capture(to, bytes) || with_chain(|c| c.hold(to, bytes)) {
        return;
    }
    out(to, bytes);
}

/// [`write`] of `s` and a newline, as one.
pub(crate) fn write_line(to: Stream, s: &str) {
    let mut line = Vec::with_capacity(s.len() + 1);
    line.extend_from_slice(s.as_bytes());
    line.push(b'\n');
    write(to, &line);
}

/// Write `held` out, in order.
pub(crate) fn write_out(held: Held) {
    for (to, b) in held {
        out(to, &b);
    }
}

fn out(to: Stream, bytes: &[u8]) {
    match to {
        Stream::Out => crate::os::out(bytes),
        Stream::Err => crate::os::err(bytes),
    }
}

/// A plain `par` that runs inline begins: what its arms write is held to its join. A pool arm
/// already holds everything it writes, so a `par` nested in one holds nothing more.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hold_begin() {
    if !crate::pool::on_worker() {
        with_chain(|c| c.begin(0));
    }
}

/// The innermost plain `par` joined or was left by `?`, `fail` or `return`: what it held is
/// written, or held by the block around it.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_hold_end() {
    if crate::pool::on_worker() {
        return;
    }
    let held = with_chain(Chain::end);
    if !held.is_empty() {
        write_out(held);
    }
}

/// A panic other than `stack` ends the run of native code: what every context and every parked
/// task holds is written first, as the arms up to the panicking one wrote it (R1088). A `stack`
/// panic never gets here: the fault handler ends the process (R1515).
pub(crate) fn release_all() {
    let Ok(out) = CHAIN.try_with(|c| {
        c.try_borrow_mut().map_or_else(
            |_| Held::new(),
            |mut c| {
                let c: &mut Chain = &mut c;
                let mut out = crate::sched::stop_all(c);
                for (to, b) in c.finish_all(false) {
                    push(&mut out, to, &b);
                }
                out
            },
        )
    }) else {
        return;
    };
    write_out(out);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_join_writes_what_the_outermost_block_held() {
        let mut h = Hold::default();
        h.begin(1);
        h.hold(Stream::Out, b"a\n");
        h.begin(2);
        h.hold(Stream::Out, b"b\n");
        h.hold(Stream::Err, b"e\n");
        assert_eq!(h.end(), None, "the outer block still holds");
        assert_eq!(
            h.end(),
            Some(vec![
                (Stream::Out, b"a\nb\n".to_vec()),
                (Stream::Err, b"e\n".to_vec())
            ])
        );
        assert!(!h.holding());
    }

    #[test]
    fn a_frame_end_writes_what_it_held_unless_it_overflowed() {
        let mut h = Hold::default();
        h.begin(4);
        h.hold(Stream::Out, b"a\n");
        assert_eq!(h.end_frame(5, false), None, "a callee opened no block");
        assert_eq!(
            h.end_frame(4, false),
            Some(vec![(Stream::Out, b"a\n".to_vec())])
        );
        h.begin(4);
        h.begin(6);
        h.hold(Stream::Out, b"a\n");
        assert_eq!(
            h.end_frame(6, true),
            None,
            "the block of frame 4 is not joined"
        );
        assert_eq!(
            h.end_frame(4, true),
            None,
            "an overflow writes nothing held"
        );
        assert!(!h.holding());
        assert_eq!(h.end_frame(1, false), None, "and nothing stays held");
    }

    #[test]
    fn a_task_writes_through_its_own_context_or_the_innermost_that_holds() {
        let mut c = Chain::new();
        assert!(!c.hold(Stream::Out, b"x"), "nothing holds");
        c.begin(0);
        c.enter(Hold::default());
        assert!(
            c.hold(Stream::Out, b"t\n"),
            "the block around the task holds"
        );
        c.begin(0);
        assert!(c.hold(Stream::Out, b"u\n"));
        let parked = c.leave();
        c.enter(Hold::default());
        assert!(
            c.hold(Stream::Out, b"v\n"),
            "another task writes past the parked one"
        );
        let done = c.leave();
        assert!(c.finish(done, false).is_empty());
        c.enter(parked);
        assert!(
            c.end().is_empty(),
            "the task's block passes on to the outer one"
        );
        let done = c.leave();
        assert!(c.finish(done, false).is_empty());
        assert_eq!(c.end(), vec![(Stream::Out, b"t\nv\nu\n".to_vec())]);
        assert!(!c.hold(Stream::Err, b"e"));
    }

    #[test]
    fn a_stopped_run_writes_every_context_innermost_first_unless_it_overflowed() {
        let mut c = Chain::new();
        c.begin(1);
        c.hold(Stream::Out, b"a\n");
        c.enter(Hold::default());
        c.begin(2);
        c.hold(Stream::Err, b"b\n");
        assert_eq!(
            c.finish_all(false),
            vec![
                (Stream::Out, b"a\n".to_vec()),
                (Stream::Err, b"b\n".to_vec())
            ]
        );
        c.begin(1);
        c.hold(Stream::Out, b"a\n");
        assert!(
            c.finish_all(true).is_empty(),
            "an overflow writes nothing held"
        );
        assert!(!c.hold(Stream::Out, b"x"), "and nothing stays open");
    }
}
