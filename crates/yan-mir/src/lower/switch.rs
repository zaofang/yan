//! Switches: every `Switch` names the block an out-of-range index goes to (R1048), here one
//! `unreachable` panic per function.

use super::*;

impl Fn<'_, '_> {
    /// End the current block with a jump to `targets[on]`.
    pub(super) fn switch(&mut self, on: Local, targets: Vec<BlockId>) {
        let otherwise = match self.unreachable {
            Some(b) => b,
            None => {
                let b = self.block_new();
                self.done[b as usize] = true;
                self.unreachable = Some(b);
                b
            }
        };
        self.finish(Term::Switch {
            on,
            targets,
            otherwise,
        });
    }
}
