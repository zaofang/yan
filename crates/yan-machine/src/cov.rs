//! Edge coverage of a property test case on the machine, for `yan test --fuzz NAME --ub` (R303,
//! #4093): the machine's equivalent of the interpreter's edge sink, recorded into the same
//! [`Trace`] the fuzzer reads.
//!
//! Only the test's own run counts, from its entry to its return: the derived generators run in
//! the same program before it, and, as on the interpreter, they are no part of what the test
//! covers or compares (R301). Within it the machine records
//!
//! - each `Branch` and `Switch` taken, keyed by function, block and arm;
//! - the operands of each two-operand integer compare (comparison logging);
//! - the classes of the operands and result of each other integer scalar op, unary ones
//!   included, and of the arguments and outcome of each runtime call (`yan_rt::cov::class`), a
//!   `Str` by its text as the interpreter classes a `str`: the branches of the operations the
//!   machine runs as Rust are not in the MIR, so these stand for them, as the interpreter's
//!   `opcov` does for its Rust operations (#2597).

use yan_mir::{BlockId, FuncId, ScalarOp};
use yan_rt::cov::class::{self, tagged};
use yan_rt::cov::{ARITH, CALL, FAILED, OUTCOME, Trace};

use crate::{Machine, Stop, Val};

/// Where a case's coverage goes: `trace`, for the run of function `test` and what it calls.
pub struct Cover<'t> {
    pub trace: &'t mut Trace,
    pub test: FuncId,
}

/// Instruction `inst` of block `block`, as one feature site.
fn site(func: FuncId, (block, inst): (BlockId, usize)) -> u64 {
    u64::from(func) << 32 | (u64::from(block) << 12 ^ inst as u64) & 0xffff_ffff
}

impl Machine<'_> {
    /// Function `func` starts running: from its entry on, the test's own run is covered.
    pub(crate) fn enter(&mut self, func: FuncId) {
        if self.cover.as_ref().is_some_and(|c| c.test == func) {
            self.covering = true;
        }
    }

    fn trace(&mut self) -> Option<&mut Trace> {
        match &mut self.cover {
            Some(c) if self.covering => Some(c.trace),
            _ => None,
        }
    }

    /// `Branch` of block `block` of `func` went `taken`.
    pub(crate) fn cover_branch(&mut self, func: FuncId, block: BlockId, taken: bool) {
        if let Some(t) = self.trace() {
            t.edge(func, block as usize, taken);
        }
    }

    /// `Switch` of block `block` of `func` took arm `arm`, `targets.len()` for `otherwise`.
    pub(crate) fn cover_switch(&mut self, func: FuncId, block: BlockId, arm: usize) {
        if let Some(t) = self.trace() {
            t.arm(func, block, u32::try_from(arm).unwrap_or(u32::MAX));
        }
    }

    /// Scalar `op` at `at` of `func` ran on `args` to `out`.
    pub(crate) fn cover_scalar(
        &mut self,
        func: FuncId,
        at: (BlockId, usize),
        op: ScalarOp,
        args: &[Val],
        out: Result<&Val, &Stop>,
    ) {
        use ScalarOp::*;
        // An integer op: every operand an integer, whatever their number.
        if args.is_empty() || !args.iter().all(|v| matches!(v, Val::I(_))) {
            return;
        }
        let Some(t) = self.trace() else { return };
        match (op, args) {
            (Eq | Ne | Lt | Le | Gt | Ge, &[Val::I(a), Val::I(b)]) => t.cmp(a, b),
            _ => {
                let at = ARITH | site(func, at);
                for (k, v) in args.iter().enumerate() {
                    t.feature(at, u32::try_from(k).unwrap_or(u32::MAX), scalar(*v));
                }
                match out {
                    Ok(v) => t.feature(at, OUTCOME, scalar(*v)),
                    Err(_) => t.feature(at, FAILED, tagged(class::UNIT, 0)),
                }
            }
        }
    }

    /// The classes of a runtime call's arguments, taken before the call, which may consume
    /// them; `None` outside the test's run.
    pub(crate) fn classes(&self, args: &[Val]) -> Option<Vec<u32>> {
        self.covering
            .then(|| args.iter().map(|v| self.class(*v)).collect())
    }

    /// The runtime call at `at` of `func`, its arguments of `classes`, came to `out`.
    pub(crate) fn cover_call(
        &mut self,
        func: FuncId,
        at: (BlockId, usize),
        classes: &[u32],
        out: Result<&Val, &Stop>,
    ) {
        let outcome = match out {
            Ok(v) => (OUTCOME, self.class(*v)),
            Err(_) => (FAILED, tagged(class::UNIT, 0)),
        };
        let Some(t) = self.trace() else { return };
        let at = CALL | site(func, at);
        for (k, c) in classes.iter().enumerate() {
            t.feature(at, u32::try_from(k).unwrap_or(u32::MAX), *c);
        }
        t.feature(at, outcome.0, outcome.1);
    }

    /// The class of `v`: a list, map or bytes handle by its bucketed length and a `Str` block by
    /// its text's, as the interpreter classes those values, any other word as the integer it is.
    fn class(&self, v: Val) -> u32 {
        if let Val::I(x) = v
            && let Ok(a) = u64::try_from(x)
        {
            // A `Str` block that is not UTF-8 is a fault of the call that reads it.
            if self.mem.is_text(a)
                && let Ok(s) = self.str_of(a)
            {
                return tagged(class::STR, class::text(&s));
            }
            if let Some(l) = self.lists.get(&a) {
                return tagged(class::LIST, class::size(l.len()));
            }
            if let Some(m) = self.maps.get(&a) {
                return tagged(class::DICT, class::size(m.len()));
            }
            if let Some(b) = self.bytes.get(&a) {
                return tagged(class::BYTES, class::size(b.len()));
            }
        }
        scalar(v)
    }
}

/// The class of a scalar word.
fn scalar(v: Val) -> u32 {
    match v {
        Val::I(x) => tagged(class::INT, class::int(x)),
        Val::F(x) => tagged(class::FLOAT, class::float(x)),
        Val::B(b) => tagged(class::BOOL, u32::from(b)),
        Val::U => tagged(class::UNIT, 0),
    }
}
