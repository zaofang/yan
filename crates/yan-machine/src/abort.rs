//! The `abort` handler of a program for platform `freestanding` (17.1, RFC 0251).

use yan_rt::abort::{IN_HANDLER, NO_STACK};

use super::{Machine, Stop, Val};

impl Machine<'_> {
    /// How the run that ended in `r` stops: a panic calls the handler, if the program has one. A
    /// test, which runs in a budget, has none even where it called `main`: its panic fails it.
    pub(crate) fn aborted<T>(&mut self, r: Result<T, Stop>) -> Result<T, Stop> {
        let (kind, message) = match &r {
            Err(Stop::Panic { kind, message, .. })
                if self.abort.is_some() && self.budget.is_none() =>
            {
                (*kind, message)
            }
            _ => return r,
        };
        let (call, context) = self.abort.take().expect("matched above");
        let status = yan_rt::abi::panic_exit(kind);
        if kind == NO_STACK {
            return Err(Stop::Halted(status));
        }
        let text = [kind, message.as_str()].map(|s| Val::I(self.new_str(s).into()));
        let args = vec![text[0], text[1], context];
        self.frames = 0;
        Err(match yan_rt::bound::host(|| self.call(call, args)) {
            Ok(_) => Stop::Halted(status),
            Err(Stop::Panic { .. }) => Stop::Halted(IN_HANDLER),
            Err(e) => e,
        })
    }
}
