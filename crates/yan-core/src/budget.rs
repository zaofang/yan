//! Checked accounting for compiler passes that can amplify source input.

/// Work remaining in one analysis. A failed charge leaves the allowance unchanged.
#[derive(Clone, Debug)]
pub struct Work {
    remaining: usize,
}

impl Work {
    pub const fn new(limit: usize) -> Self {
        Self { remaining: limit }
    }

    pub fn charge(&mut self, units: usize) -> bool {
        let Some(remaining) = self.remaining.checked_sub(units) else {
            return false;
        };
        self.remaining = remaining;
        true
    }

    pub fn product(&mut self, count: usize, units: usize) -> bool {
        count.checked_mul(units).is_some_and(|n| self.charge(n))
    }
}
