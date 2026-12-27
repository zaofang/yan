//! The build mode of 8.5, which changes whether a check runs and never the program: the item
//! hashes and clause positions of a module are the same in every mode (8.5 rule 2, R882).

/// The build mode a backend runs a module in.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum BuildMode {
    /// `checked-all`, of the `check` level: every contract runs.
    #[default]
    CheckedAll,
    /// `unchecked-proven`, of the `release` level: `requires` runs, while `ensures`, `invariant`
    /// and `decreases` do not. Under `@prove` an unproven one is E603, so none survives to run.
    UncheckedProven,
}

impl BuildMode {
    /// Whether `ensures`, loop `invariant` and `decreases` clauses run (the 8.5 table).
    pub fn checks_ensures(self) -> bool {
        self == Self::CheckedAll
    }
}
