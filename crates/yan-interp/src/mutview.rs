//! `MutView[T]` (4.5): a view that reads and writes a run of a list's elements where the list
//! is (`Value::MutView`). Making one (`&xs` where a `MutView[T]` is expected) and reading or
//! writing an element are in the VM (`vm.rs`); its other std functions are here.

use std::borrow::Cow;

use yan_std::registry::{Id, id::*};

use super::bind::Bind;
use super::vm::Vm;
use super::{R, Value};

/// What a `MutView` borrows: `len` elements from `start` of the list or `bytearray` at a place.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct Lent {
    pub root: Root,
    /// The way from the root to the list, its indexes as they were when the view was made.
    pub path: Vec<Step>,
    pub start: usize,
    pub len: usize,
}

/// Where a borrowed place starts.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Root {
    /// A slot of the stack.
    Slot(usize),
    /// The value a mutex protects, which a guard names (6.3).
    Mutex(usize),
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Step {
    Field(std::rc::Rc<str>),
    Index(usize),
    /// The value of the entry of a dict at this position.
    Entry(usize),
}

/// The values a [`Root`] is in.
pub(crate) struct Lists<'v> {
    pub stack: &'v mut [Value],
    pub mutexes: &'v mut [(Value, bool)],
}

impl Lists<'_> {
    pub fn again(&mut self) -> Lists<'_> {
        Lists {
            stack: self.stack,
            mutexes: self.mutexes,
        }
    }
}

impl Lent {
    /// The list, among the values of `stack` and `mutexes`.
    pub fn list<'v>(&self, stack: &'v [Value], mutexes: &'v [(Value, bool)]) -> Option<&'v Value> {
        let mut v = match self.root {
            Root::Slot(at) => stack.get(at)?,
            Root::Mutex(m) => &mutexes.get(m)?.0,
        };
        for step in &self.path {
            v = match (step, v) {
                (Step::Index(i), Value::List(xs)) => xs.get(*i)?,
                (Step::Index(i), Value::Deque(xs, _)) => xs.get(*i)?,
                (Step::Index(_), _) => return None,
                (Step::Entry(i), m) => crate::entry::nth(m, *i)?,
                (Step::Field(f), v) => crate::vm::field(v, f)?,
            };
        }
        Some(v)
    }

    fn list_mut<'v>(&self, lists: Lists<'v>) -> Option<&'v mut Value> {
        let mut v = match self.root {
            Root::Slot(at) => lists.stack.get_mut(at)?,
            Root::Mutex(m) => &mut lists.mutexes.get_mut(m)?.0,
        };
        for step in &self.path {
            v = match (step, v) {
                (Step::Index(i), Value::List(xs)) => xs.get_mut(*i)?,
                (Step::Index(i), Value::Deque(xs, _)) => xs.get_mut(*i)?,
                (Step::Index(_), _) => return None,
                (Step::Entry(i), m) => crate::entry::nth_mut(m, *i)?,
                (Step::Field(f), v) => crate::vm::field_mut(v, f)?,
            };
        }
        Some(v)
    }

    /// The borrowed elements, among the values of `stack` and `mutexes`.
    pub fn run<'v>(&self, stack: &'v [Value], mutexes: &'v [(Value, bool)]) -> R<Cow<'v, [Value]>> {
        let run = self.start..self.start + self.len;
        match self.list(stack, mutexes) {
            Some(Value::List(xs)) => Ok(Cow::Borrowed(&xs[run])),
            Some(Value::ByteArray(b)) => Ok(Cow::Owned(b[run].iter().map(byte).collect())),
            v => gone(v),
        }
    }

    pub fn run_mut<'v>(&self, lists: Lists<'v>) -> R<Elems<'v>> {
        let run = self.start..self.start + self.len;
        match self.list_mut(lists) {
            Some(Value::List(xs)) => Ok(Elems::Values(&mut xs[run])),
            Some(Value::ByteArray(b)) => Ok(Elems::Bytes(&mut b[run])),
            v => gone(v.as_deref()),
        }
    }

    /// The run `from..from + len` of this one.
    fn part(&self, from: usize, len: usize) -> Value {
        Value::MutView(std::rc::Rc::new(Lent {
            start: self.start + from,
            len,
            ..self.clone()
        }))
    }
}

/// Borrowed elements, where they are.
pub(crate) enum Elems<'v> {
    Values(&'v mut [Value]),
    Bytes(&'v mut [u8]),
}

impl Elems<'_> {
    /// Element `k`, moved out: `set` puts one back.
    pub fn take(&mut self, k: usize) -> Value {
        match self {
            Elems::Values(xs) => std::mem::take(&mut xs[k]),
            Elems::Bytes(b) => byte(&b[k]),
        }
    }

    pub fn set(&mut self, k: usize, v: Value) {
        match self {
            Elems::Values(xs) => xs[k] = v,
            Elems::Bytes(b) => {
                let Value::Int(v) = v else {
                    unreachable!("a byte is an `Int`");
                };
                b[k] = v as u8;
            }
        }
    }

    fn reverse(&mut self) {
        match self {
            Elems::Values(xs) => xs.reverse(),
            Elems::Bytes(b) => b.reverse(),
        }
    }
}

fn byte(b: &u8) -> Value {
    Value::Int((*b).into())
}

fn gone<T>(v: Option<&Value>) -> R<T> {
    crate::unsupported(format!("a `MutView` whose list is gone: {v:?}"))
}

pub(crate) const BINDS: &[(Id, Bind)] = &[
    // The VM makes the view at the call, where it knows the slot the list goes back to
    // (`Vm::call_site`); this arm is never reached.
    (
        STD_LIST_MUT_VIEW,
        Bind::Plain(|_| crate::unsupported("`std.list.mut_view` outside its call site")),
    ),
    (
        STD_ENCODING_BYTEARRAY_MUT_VIEW,
        Bind::Plain(|_| crate::unsupported("`bytearray.mut_view` outside its call site")),
    ),
    (
        STD_MUT_SLICES_LEN,
        Bind::Plain(|a| match &a[0] {
            Value::MutView(m) => Ok(Value::Int(m.len as i128)),
            v => crate::unsupported(format!("`len` of {v:?}")),
        }),
    ),
    (
        STD_MUT_SLICES_SLICE_CLAMPED,
        Bind::Plain(|a| {
            let int = |v: &Value| match v {
                Value::Data { fields, .. } => match fields.first() {
                    Some((_, Value::Int(i))) => Some(*i),
                    _ => None,
                },
                _ => None,
            };
            match &a[0] {
                Value::MutView(m) => {
                    let (from, n) = yan_rt::list::slice_run(m.len, int(&a[1]), int(&a[2]));
                    Ok(m.part(from, n))
                }
                v => crate::unsupported(format!("a slice of {v:?}")),
            }
        }),
    ),
    (
        STD_MUT_SLICES_REVERSE,
        Bind::Vm(|vm: &mut Vm, _, a| {
            let Value::MutView(m) = &a[0] else {
                return crate::unsupported(format!("`reverse` of {:?}", a[0]));
            };
            vm.borrowed(m)?.reverse();
            Ok(Value::Unit)
        }),
    ),
    // The `View` of the same run. The interpreter's `View` holds its own run (#2990), so this
    // copies the borrowed elements once.
    (
        STD_MUT_SLICES_VIEW,
        Bind::Vm(|vm: &mut Vm, _, a| {
            let Value::MutView(m) = &a[0] else {
                return crate::unsupported(format!("a view of {:?}", a[0]));
            };
            Ok(Value::View(vm.view_of(m)?))
        }),
    ),
];
