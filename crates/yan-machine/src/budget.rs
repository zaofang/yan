//! The budgets of a test's run on the machine (R309): the interpreter's [`Limits`], with its
//! semantics. Steps are calls and loop iterations: each call, tail call included, and each jump
//! that ends a turn of a loop ([`Func::back_edges`]), which every cycle of the control flow graph
//! takes at least once. The depth is the calls open below the entry, the heap the bytes allocated
//! past what was live when the run started, and the deadline is read at the first step and every
//! 4096th. A run past one stops with [`Stop::Limit`] naming it, as the interpreter's does.
//!
//! The machine counts from the runs the interpreter enters, its entries (#4109): `main`, which
//! is the test, what the wrapper of a `main` that can fail calls, and in a property case each call
//! `main` makes, the draw of each argument and then the test. An entry charges no step, starts at
//! depth 0 and has the heap and then the deadline checked when it returns, after its last step, as
//! the interpreter's `entry_in` checks them.
//!
//! A walk over a value that holds others of its type ([`Func::is_walk`]) is a function here and a
//! part of what asks for it there, so it charges neither a step nor a depth, and a `Drop` of the
//! program's that it calls charges both (#4122). A loop over the elements of a list that MIR
//! writes into the function itself, such as one that drops them, still charges its turns.
//!
//! The heap is checked after each runtime call too, where the machine allocates, as the interpreter
//! checks a bulk allocation before making it. A draw has a depth budget of its own,
//! [`Limits::default`]'s, and its calls and loops charge no step: the drawing charges one step for
//! the case and one for each `prop_choice` of [`yan_core::arbitrary::kind::STEP`], each checking
//! the deadline, the heap and then the steps (`yan_interp`'s `Gen::charge` and `Meter::step`).

use std::rc::Rc;

use yan_mir::{BlockId, Func, FuncId};
use yan_rt::limits::Limits;

use crate::{Machine, Stop};

/// The budget of one run: what is left of `limits`, which the run spends.
pub(crate) struct Budget<'l> {
    pub(crate) limits: &'l mut Limits,
    /// The calls open, entries included.
    open: usize,
    /// The calls open below the innermost entry.
    depth: usize,
    /// Steps taken in this run, drawing included: the deadline's cadence.
    steps: u64,
    /// Heap bytes live when the run started.
    base: usize,
    /// The walk that runs, if one does.
    walk: bool,
}

impl<'l> Budget<'l> {
    pub(crate) fn new(limits: &'l mut Limits) -> Self {
        Budget {
            limits,
            open: 0,
            depth: 0,
            steps: 0,
            base: yan_rt::heap::live(),
            walk: false,
        }
    }

    fn check_heap(&self) -> Result<(), Stop> {
        match yan_rt::heap::live().saturating_sub(self.base) > self.limits.heap {
            true => Err(Stop::Limit("heap")),
            false => Ok(()),
        }
    }

    fn check_time(&self) -> Result<(), Stop> {
        match self.limits.out_of_time() {
            true => Err(Stop::Limit("time")),
            false => Ok(()),
        }
    }
}

/// The jumps of a function that end a turn of a loop, from a block to another.
pub(crate) type Edges = Rc<[(BlockId, BlockId)]>;

/// A call [`Machine::open`] opened.
pub(crate) struct Opened {
    /// The depth to go on with when it returns.
    depth: usize,
    /// Whether what it was called from is a walk.
    walk: bool,
    entry: bool,
}

impl Opened {
    /// Whether the call is an entry, which charges no step.
    pub(crate) fn entry(&self) -> bool {
        self.entry
    }
}

impl Machine<'_> {
    /// Whether a property case's argument is being drawn: the case runs, and not its test.
    fn drawing(&self) -> bool {
        self.case.is_some() && !self.in_test
    }

    /// The jumps of `f` that are steps: none when the run has no budget.
    pub(crate) fn back_edges(&mut self, f: FuncId) -> Edges {
        if self.budget.is_none() {
            return Rc::new([]);
        }
        let prog = self.prog;
        let known = self.backs[f as usize]
            .get_or_insert_with(|| prog.funcs[f as usize].back_edges().into());
        known.clone()
    }

    /// `f` runs in the call that is open, which opened for it or for what calls it last.
    pub(crate) fn goes_on_in(&mut self, f: FuncId) {
        if let Some(b) = self.budget.as_mut() {
            b.walk = self.prog.funcs[f as usize].is_walk();
        }
    }

    /// One step, under the budget if the run has one; a step of a draw or a walk charges none.
    pub(crate) fn step(&mut self) -> Result<(), Stop> {
        let drawing = self.drawing();
        let Some(b) = self.budget.as_mut() else {
            return Ok(());
        };
        if !drawing && !b.walk {
            b.limits.steps = b.limits.steps.checked_sub(1).ok_or(Stop::Limit("steps"))?;
        }
        b.steps += 1;
        b.check_heap()?;
        if b.steps == 1 || b.steps % 4096 == 0 {
            b.check_time()?;
        }
        Ok(())
    }

    /// A step the drawing of a case charges: one for the case and one for each `STEP` choice.
    pub(crate) fn charge(&mut self) -> Result<(), Stop> {
        let Some(b) = self.budget.as_mut() else {
            return Ok(());
        };
        b.check_time()?;
        b.check_heap()?;
        b.limits.steps = b.limits.steps.checked_sub(1).ok_or(Stop::Limit("steps"))?;
        Ok(())
    }

    /// A runtime call, where the machine allocates, returned: what it holds counts at once, as
    /// the interpreter checks a bulk allocation before it makes it, so an allocation after the
    /// last step is past the budget too.
    pub(crate) fn allocated(&self) -> Result<(), Stop> {
        self.budget.as_ref().map_or(Ok(()), Budget::check_heap)
    }

    /// A call of `f` opens; `Err` past the depth budget. The run's first call is an entry, and so
    /// is each call of a property case's `main` and of the wrapper of a `main` that can fail.
    pub(crate) fn open(&mut self, f: &Func) -> Result<Opened, Stop> {
        let (drawing, wrapped) = (self.drawing(), self.case.is_some() || self.wrapped);
        let Some(b) = self.budget.as_mut() else {
            return Ok(Opened {
                depth: 0,
                walk: false,
                entry: false,
            });
        };
        let was = Opened {
            depth: b.depth,
            walk: b.walk,
            entry: b.open == 0 || wrapped && b.open == 1,
        };
        if was.entry {
            b.depth = 0;
        } else if !f.is_walk() {
            let limit = match drawing {
                true => Limits::default().depth,
                false => b.limits.depth,
            };
            if b.depth >= limit {
                return Err(Stop::Limit("depth"));
            }
            b.depth += 1;
        }
        b.open += 1;
        Ok(was)
    }

    /// The call `open` opened has ended with `r`. An entry that returned, or failed as `main`
    /// fails, has the heap and then the deadline checked, as the interpreter checks them after
    /// its run.
    pub(crate) fn close<T>(&mut self, o: Opened, r: Result<T, Stop>) -> Result<T, Stop> {
        let Some(b) = self.budget.as_mut() else {
            return r;
        };
        b.open -= 1;
        (b.depth, b.walk) = (o.depth, o.walk);
        if o.entry && matches!(r, Ok(_) | Err(Stop::Fail(..))) {
            b.check_heap()?;
            b.check_time()?;
        }
        r
    }
}
