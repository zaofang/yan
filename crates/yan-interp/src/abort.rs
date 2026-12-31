//! The `abort` handler of a program for platform `freestanding` (17.1, RFC 0251): a panic calls it
//! in place of the report, and the program halts when it returns.

use yan_std::registry::{Id, id::STD_PANIC_HANDLED_BY};

use super::bind::Bind;
use super::vm::Vm;
use super::{Panic, Value, unsupported};

pub(crate) const BINDS: &[(Id, Bind)] = &[(
    STD_PANIC_HANDLED_BY,
    Bind::Vm(|vm, _, a| match a {
        [h @ Value::Closure(_)] => {
            vm.it.abort = Some(h.clone());
            Ok(Value::Unit)
        }
        _ => unsupported("an `abort` handler that is no function"),
    }),
)];

/// Calls the handler that `vm`'s program named, if it named one, with panic `p`; the exit status.
pub(crate) fn handled(vm: &mut Vm, p: &Panic) -> Option<i32> {
    let Value::Closure(h) = vm.it.abort.take()? else {
        return None;
    };
    if p.kind == yan_rt::abort::NO_STACK {
        return Some(yan_rt::abi::panic_exit(&p.kind));
    }
    let text = |s: &str| Value::Str(s.into());
    let r = vm.apply(&h, vec![text(&p.kind), text(&p.message)]);
    Some(match r {
        Ok(_) => yan_rt::abi::panic_exit(&p.kind),
        Err(_) => yan_rt::abort::IN_HANDLER,
    })
}
