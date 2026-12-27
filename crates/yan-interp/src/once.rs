//! `std.sync.once` and `std.sync.lazy` (6.3): a cell holds its value once set. A cooperative task
//! never runs two initializers at once, so the first to run wins and a re-entrant one is a
//! deadlock (R396).

use yan_std::registry::{Id, id::*};

use super::bind::bad_args;
use super::vm::Vm;
use super::{R, Value, data, panic};

pub(crate) const IDS: &[Id] = &[
    STD_SYNC_ONCE_ONCE,
    STD_SYNC_ONCE_GET_OR_INIT,
    STD_SYNC_ONCE_GET,
    STD_SYNC_LAZY_LAZY,
    STD_SYNC_LAZY_FORCE,
];

fn cell(v: &Value) -> usize {
    match v {
        Value::Int(i) => *i as usize,
        _ => unreachable!("a Once or Lazy"),
    }
}

impl Vm<'_> {
    /// `Err` is the failure of the initializer `get_or_init` called, which the call returns as
    /// its own and which leaves the cell unset (4.6, R1173).
    pub(crate) fn once_call(&mut self, id: Id, args: &mut [Value]) -> R<Result<Value, Value>> {
        Ok(Ok(match (id, args) {
            (STD_SYNC_ONCE_ONCE, []) => {
                self.it.onces.push((None, None));
                Value::Int(self.it.onces.len() as i128 - 1)
            }
            (STD_SYNC_LAZY_LAZY, [f]) => {
                self.it.onces.push((None, Some(f.clone())));
                Value::Int(self.it.onces.len() as i128 - 1)
            }
            (STD_SYNC_ONCE_GET, [c]) => match &self.it.onces[cell(c)].0 {
                Some(v) => data("Some", "value", v.clone()),
                None => Value::Data {
                    name: "None".into(),
                    fields: Vec::new(),
                },
            },
            (STD_SYNC_ONCE_GET_OR_INIT, [c, f]) => passed!(self.init(cell(c), Some(f.clone()))),
            (STD_SYNC_LAZY_FORCE, [c]) => passed!(self.init(cell(c), None)),
            _ => return bad_args(id),
        }))
    }

    /// The cell's value, set by `f` (`get_or_init`) or the stored initializer (`force`) if
    /// unset. Only `get_or_init`'s closure is an argument of the call, so only it may fail.
    fn init(&mut self, c: usize, f: Option<Value>) -> R<Result<Value, Value>> {
        if let Some(v) = &self.it.onces[c].0 {
            return Ok(Ok(v.clone()));
        }
        let stored = f.is_none();
        let f = match f {
            Some(f) => f,
            None => match self.it.onces[c].1.take() {
                Some(f) => f,
                None => {
                    return panic("deadlock.lazy_reentry");
                }
            },
        };
        let Value::Closure(clo) = f else {
            return bad_args(STD_SYNC_ONCE_GET_OR_INIT);
        };
        let v = if stored {
            self.apply_stored(&clo, Vec::new(), "a `Lazy` initializer")?
        } else {
            passed!(self.apply(&clo, Vec::new()))
        };
        // A re-entrant `get_or_init` may have set the cell first; the first value stays.
        let slot = &mut self.it.onces[c].0;
        Ok(Ok(slot.get_or_insert(v).clone()))
    }
}

/// A top-level `Lazy` (RFC 0139 D2): pending, running its initializer, or set for the rest of
/// the run.
#[derive(Clone, Default)]
pub(crate) enum LazyItem {
    #[default]
    Pending,
    Running,
    Set(Value),
}

/// Gives the `lazy` item `l` of `m` the next slot, by its full path and its path in the module.
pub(crate) fn declare(
    lazies: &mut crate::Map<String, (usize, String)>,
    m: &yan_core::ast::Module,
    l: &yan_core::ast::Lazy,
) {
    let slot = lazies.values().map(|(s, _)| s + 1).max().unwrap_or(0);
    let module = m.path.join(".");
    let strip = |p: &[String]| {
        let p = p.join(".");
        p.strip_prefix(&format!("{module}."))
            .map(str::to_owned)
            .unwrap_or(p)
    };
    let (path, init) = (strip(&l.path), strip(&l.init));
    lazies.insert(format!("{module}.{path}"), (slot, init.clone()));
    lazies.insert(path, (slot, init));
}

impl Vm<'_> {
    /// The value of the top-level `Lazy` in `slot`: the first read runs `init`, every later one
    /// reads what it returned. A cooperative task never runs two initializers at once and an
    /// initializer uses no capability but `alloc`, so it never suspends; one found running is
    /// forced inside its own initializer, a deadlock (R396).
    pub(crate) fn lazy_item(&mut self, slot: usize, init: usize) -> R<Value> {
        if self.it.lazy_items.len() <= slot {
            self.it.lazy_items.resize(slot + 1, LazyItem::Pending);
        }
        match &self.it.lazy_items[slot] {
            LazyItem::Set(v) => return Ok(v.clone()),
            LazyItem::Running => return panic("deadlock.lazy_reentry"),
            LazyItem::Pending => {}
        }
        self.it.lazy_items[slot] = LazyItem::Running;
        let v = self.run_code(init, Vec::new(), "a top-level `Lazy` initializer")?;
        self.it.lazy_items[slot] = LazyItem::Set(v.clone());
        Ok(v)
    }
}
