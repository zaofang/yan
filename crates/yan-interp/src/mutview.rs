//! `MutView[T]` (4.5): a view that reads and writes a run of a list's elements where the list
//! is, the stack slot of the place it borrows (`Value::MutView`). Making one (`&xs` where a
//! `MutView[T]` is expected) and reading or writing an element are in the VM (`vm.rs`); its
//! other std functions are here.

use yan_std::registry::{Id, id::*};

use super::bind::Bind;
use super::vm::Vm;
use super::{Run, Value};

pub(crate) const BINDS: &[(Id, Bind)] = &[
    // The VM makes the view at the call, where it knows the slot the list goes back to
    // (`Vm::call_site`); this arm is never reached.
    (
        STD_LIST_MUT_VIEW,
        Bind::Plain(|_| crate::unsupported("`std.list.mut_view` outside its call site")),
    ),
    (
        STD_MUT_SLICES_LEN,
        Bind::Plain(|a| match &a[0] {
            Value::MutView { len, .. } => Ok(Value::Int(*len as i128)),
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
                Value::MutView { at, start, len } => {
                    let (from, n) = yan_rt::list::slice_run(*len, int(&a[1]), int(&a[2]));
                    Ok(Value::MutView {
                        at: *at,
                        start: start + from,
                        len: n,
                    })
                }
                v => crate::unsupported(format!("a slice of {v:?}")),
            }
        }),
    ),
    // The `View` of the same run. The interpreter's `View` holds its own run (#2990), so this
    // copies the borrowed elements once.
    (
        STD_MUT_SLICES_VIEW,
        Bind::Vm(|vm: &mut Vm, _, a| {
            let Value::MutView { at, start, len } = a[0] else {
                return crate::unsupported(format!("a view of {:?}", a[0]));
            };
            let items = vm.mut_view_run(at, start, len)?.to_vec();
            Ok(Value::View(Run {
                items: std::rc::Rc::new(items),
                start: 0,
                len,
            }))
        }),
    ),
];
