//! Handlers of `alloc` that the program binds (RFC 0249). A block of the simulated memory that an
//! operation on values makes is paired with a block that the handler gives for it, which goes back
//! when the first is freed. So the handler answers the requests that compiled code sends it, and its
//! own code runs under the checks of the machine.

use std::collections::HashMap;

use yan_mir::{FuncId, RtFn};
use yan_rt::actor::Disposal;
use yan_rt::bound::Machine as Bound;

use super::{FUNC_TAG, Machine, Stop, Val};

/// The operations of a handler, as `yan_rt::bound` numbers them.
const ALLOC: i128 = 0;
const REMAP: i128 = 1;
const FREE: i128 = 2;

/// The alignment of a block of the machine's memory.
const ALIGN: u64 = 8;

/// What `RtFn::HeapBind` got.
struct Handler {
    ask: FuncId,
    context: Val,
    release: FuncId,
}

/// A block that a handler gave.
struct Given {
    by: Bound,
    block: Val,
    size: u64,
    align: u64,
}

#[derive(Default)]
pub(crate) struct Handlers {
    bound: Vec<Handler>,
    /// By the address of the machine's block that each is for.
    given: HashMap<u64, Given>,
}

impl Handlers {
    /// Whether the program has bound one.
    pub(crate) fn any(&self) -> bool {
        !self.bound.is_empty()
    }

    /// The values that hold provenances.
    pub(crate) fn vals(&self) -> impl Iterator<Item = &Val> {
        let blocks = self.given.values().map(|g| &g.block);
        blocks.chain(self.bound.iter().map(|h| &h.context))
    }
}

pub(crate) fn func(v: Val) -> FuncId {
    FuncId::try_from(v.int() - FUNC_TAG).expect("a C entry of the program")
}

impl Machine<'_> {
    pub(crate) fn heap_bind(&mut self, a: &[Val]) {
        Bound::bind(self.heap.bound.len());
        self.heap.bound.push(Handler {
            ask: func(a[0]),
            context: a[1],
            release: func(a[2]),
        });
    }

    /// `f`, once the program has bound a handler: the blocks that it makes and frees are the
    /// handler's too.
    pub(crate) fn heap_call(&mut self, f: RtFn, a: &[Val]) -> Result<Val, Stop> {
        // A request that reports exhaustion asks first, so a refused one leaves all as it was.
        let mut asked = None;
        if let Some((old, size, align)) = self.heap_request(f, a)? {
            match self.heap_give(old, size, align)? {
                Some(None) if f == RtFn::ListReserve => return Ok(Val::B(false)),
                Some(None) => return Ok(Val::I(0)),
                Some(given) => asked = given,
                None => {}
            }
        }
        let outer = self.mem.log.replace(Vec::new());
        let r = self.rt_call(f, a);
        let log = std::mem::replace(&mut self.mem.log, outer).unwrap_or_default();
        let r = r?;
        let mut log = log.into_iter().peekable();
        while let Some((made, at)) = log.next() {
            if !made {
                self.heap_take_back(at)?;
                continue;
            }
            // A block made just before another is freed is that one moved.
            let old = match log.peek() {
                Some(&(false, old)) if old != at && self.mem.block_size(old) > 0 => {
                    log.next();
                    Some(old)
                }
                _ => None,
            };
            if let Some(g) = asked.take() {
                self.heap.given.insert(at, g);
                continue;
            }
            let size = self.mem.block_size(at) as u64;
            let live = self.mem.find(at).is_some_and(|i| self.mem.is_live(i));
            if size == 0 || !live || !f.serves() {
                continue;
            }
            match self.heap_give(old, size, ALIGN)? {
                Some(Some(g)) => {
                    self.heap.given.insert(at, g);
                }
                Some(None) => return Err(Stop::panic("alloc.exhausted")),
                None => {}
            }
        }
        self.heap_released()?;
        Ok(r)
    }

    /// [`Machine::dispose_all`], once the program has bound a handler.
    pub(crate) fn heap_dispose(&mut self, queued: Vec<Disposal>) -> Result<(), Stop> {
        let outer = self.mem.log.replace(Vec::new());
        let r = self.dispose_all(queued);
        let log = std::mem::replace(&mut self.mem.log, outer).unwrap_or_default();
        r?;
        for (_, at) in log.into_iter().filter(|(made, _)| !made) {
            self.heap_take_back(at)?;
        }
        self.heap_released()
    }

    /// Drops each handler that nothing holds any more.
    pub(crate) fn heap_released(&mut self) -> Result<(), Stop> {
        for i in Bound::released() {
            let Handler {
                context, release, ..
            } = self.heap.bound[i];
            self.call(release, vec![context])?;
        }
        Ok(())
    }

    /// The block that `f` asks for and reports when there is none: the one it replaces, its size
    /// and its alignment.
    fn heap_request(&self, f: RtFn, a: &[Val]) -> Result<Option<(Option<u64>, u64, u64)>, Stop> {
        let n = |i: usize| a[i].int() as u64;
        Ok(match f {
            RtFn::HeapAlloc => Some((None, n(0), n(1))),
            RtFn::HeapRemap => Some((Some(a[0].addr()), n(3), n(2))),
            RtFn::ListReserve => {
                let l = self.lists.get(&a[0].addr());
                let asks = l.and_then(|l| l.asks(a[1].int().max(0) as usize));
                asks.filter(|(_, size)| *size > 0)
                    .map(|(old, size)| (old, size, ALIGN))
            }
            _ => None,
        })
    }

    /// The block of a handler for a new block of the machine's, or for `old` moved, which its own
    /// handler moves. `None` when the process serves it, `Some(None)` when the handler has no room.
    fn heap_give(
        &mut self,
        old: Option<u64>,
        size: u64,
        align: u64,
    ) -> Result<Option<Option<Given>>, Stop> {
        // No allocator is asked for more than an `int` counts (R1284).
        if size > i64::MAX as u64 {
            return Ok(Some(None));
        }
        let (op, was) = match old {
            Some(old) => match self.heap.given.remove(&old) {
                Some(g) => (REMAP, g),
                None => return Ok(None),
            },
            None => match Bound::current() {
                Some(by) => (
                    ALLOC,
                    Given {
                        by,
                        block: Val::I(0),
                        size,
                        align,
                    },
                ),
                None => return Ok(None),
            },
        };
        let block = self.heap_ask(op, &was, size)?;
        if block.int() == 0 {
            if let Some(old) = old {
                self.heap.given.insert(old, was);
            }
            return Ok(Some(None));
        }
        Ok(Some(Some(Given { block, size, ..was })))
    }

    fn heap_take_back(&mut self, at: u64) -> Result<(), Stop> {
        if let Some(g) = self.heap.given.remove(&at) {
            self.heap_ask(FREE, &g, 0)?;
        }
        Ok(())
    }

    /// The answer of the handler of `g` to `op`, with the one bound outside it bound.
    fn heap_ask(&mut self, op: i128, g: &Given, new_size: u64) -> Result<Val, Stop> {
        let Handler { ask, context, .. } = self.heap.bound[g.by.index()];
        let args = vec![
            Val::I(op),
            g.block,
            Val::I(g.size.into()),
            Val::I(g.align.into()),
            Val::I(new_size.into()),
            context,
        ];
        let log = self.mem.log.take();
        let out = g.by.outside(|| self.call(ask, args));
        self.mem.log = log;
        Ok(out?[0])
    }
}
