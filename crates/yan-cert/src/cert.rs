//! The certificate a prover hands the checker (RFC 0203 D2): block-entry invariants and one
//! derivation per goal. It is untrusted data; [`crate::check`] believes none of it.

use std::collections::BTreeMap;

use yan_mir::{BlockId, FuncId};

use crate::linear::{Constraint, LinExpr};

/// A certificate for some functions of one program.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Certificate {
    /// Per function, by id.
    pub funcs: BTreeMap<FuncId, FuncCert>,
}

/// The certificate of one function.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuncCert {
    /// The facts at the entry of each block that needs one, over `%n` and `len(%n)`; a block
    /// with no entry holds `true`.
    pub invariants: BTreeMap<BlockId, Vec<Constraint>>,
    /// One derivation per goal of each edge whose target has an invariant, in goal order.
    pub edges: BTreeMap<EdgeKey, Vec<Derivation>>,
    /// The sites the certificate discharges, each with one derivation per goal.
    pub sites: BTreeMap<SiteKey, Vec<Derivation>>,
}

/// An edge of the control-flow graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EdgeKey {
    /// From the function's entry into block 0.
    Entry,
    /// Successor `slot` of `block`'s terminator: `jump` has slot 0; `br` has 0 for `then` and 1
    /// for `else`; `switch` has `k` for `targets[k]` and `targets.len()` for `otherwise`.
    Out(BlockId, u32),
}

/// The kind of a check site (D5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SiteKind {
    /// The `0 <= i < len` compare of `rt.list_at` with elements of at least one slot. Goals:
    /// `i >= 0`, then `len - i - 1 >= 0`.
    Bounds,
    /// The overflow guard of `add_checked`, `sub_checked` or `mul_checked` (by a constant).
    /// Goals: the exact result is at least the type's minimum, then at most its maximum.
    Overflow,
    /// The `y != 0` guard of `floor_div` or `mod`. Goal: `y = 0` is refuted.
    DivZero,
    /// The `x == MIN and y == -1` guard of a signed `floor_div` (a `mod` has none: its result
    /// there is 0). Goal: `x = MIN` and `y = -1` together are refuted.
    DivOverflow,
}

impl SiteKind {
    /// The name in the text form.
    pub fn name(self) -> &'static str {
        match self {
            SiteKind::Bounds => "bounds",
            SiteKind::Overflow => "overflow",
            SiteKind::DivZero => "div_zero",
            SiteKind::DivOverflow => "div_overflow",
        }
    }

    /// The kind with this name.
    pub fn from_name(s: &str) -> Option<SiteKind> {
        [
            SiteKind::Bounds,
            SiteKind::Overflow,
            SiteKind::DivZero,
            SiteKind::DivOverflow,
        ]
        .into_iter()
        .find(|k| k.name() == s)
    }
}

/// A check site within one function: instruction `inst` of `block`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SiteKey {
    /// The block.
    pub block: BlockId,
    /// The index of the instruction in the block.
    pub inst: u32,
    /// Which guard of the instruction.
    pub kind: SiteKind,
}

/// A refutation (D3): steps that each add one derived fact, then a close or a split.
///
/// The hypotheses of a goal are numbered from 0 (see [`crate::Obligation`]); each step's result
/// takes the next number, and a split's branch fact takes the next number in its branch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation {
    /// The steps, in order.
    pub steps: Vec<Step>,
    /// How the derivation ends.
    pub end: End,
}

/// A step that derives one fact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// Rule 1: `sum(k * h)` over distinct facts, each `k` nonzero and positive on an
    /// inequality. The result is an equality when every fact is one.
    Combine(Vec<(i128, usize)>),
    /// Rule 2: a fact with terms, read as `e >= 0`, divided by the gcd of its coefficients with
    /// the constant rounded down. The result is an inequality.
    Round(usize),
}

/// The end of a derivation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum End {
    /// Rule 4: the fact has no terms and is false.
    Close(usize),
    /// Rule 3: `t <= c` in one branch and `t >= c + 1` in the other. `t` has terms and no
    /// constant.
    Split {
        /// The expression split on.
        t: LinExpr,
        /// The bound.
        c: i128,
        /// The branch under `c - t >= 0`.
        le: Box<Derivation>,
        /// The branch under `t - c - 1 >= 0`.
        gt: Box<Derivation>,
    },
}
