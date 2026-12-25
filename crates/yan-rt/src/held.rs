//! Output a plain `par` holds until it joins (9.2, 6.7 R1088 and R1305, 8.3 R1515), in one
//! representation for every engine.
//!
//! Native code's pool holds what each arm writes and writes it at the join in arm order
//! (`pool`). The interpreter and the machine run the arms in source order on one thread, so a
//! [`Hold`] keeps what the open blocks wrote in write order, which is arm order. A block left
//! another way writes what it holds when the frame that opened it ends: all of it after a
//! `return`, `fail` or `?`, and up to and including the panicking arm after a panic, since no
//! later arm ran (R1088). After a `stack` panic nothing runs and nothing held is written (RFC
//! 0210 D4, R1515), as native code ends the process in the fault handler.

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
    pub fn holding(&self) -> bool {
        !self.frames.is_empty()
    }

    /// Hold `bytes` written to `to`.
    pub fn hold(&mut self, to: Stream, bytes: &[u8]) {
        push(&mut self.held, to, bytes);
    }

    /// A block opened by `frame` begins.
    pub fn begin(&mut self, frame: usize) {
        self.frames.push(frame);
    }

    /// The innermost block joined: what is now to be written, once no block is open.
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

    fn release(&mut self, overflowed: bool) -> Option<Held> {
        if self.holding() {
            return None;
        }
        let held = std::mem::take(&mut self.held);
        (!overflowed && !held.is_empty()).then_some(held)
    }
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
}
