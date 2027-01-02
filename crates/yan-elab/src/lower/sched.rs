use super::*;

/// The `sched` handler in effect while lowering a body (R1003).
#[derive(Clone, Copy)]
pub(super) struct Ctx {
    /// The handler does not implement `Concurrent` (E708).
    pub not_concurrent: bool,
    /// The handler is `pool`, which has no quiescence point for `virtual` time (E710).
    pub pool: bool,
}

impl Ctx {
    /// The hosted default handler is `pool`, which is not `Concurrent`; only `main` has no caller to inherit from.
    pub fn of_fn(name: &str) -> Self {
        Ctx {
            not_concurrent: crate::package::own_name(name) == "main",
            pool: false,
        }
    }
}

impl Lower<'_, '_, '_> {
    /// The context a `with sched = h` body runs under, `h` of type `ht`: `Concurrent` is a std
    /// handler constructor marked `@concurrent`, or a type with `impl Concurrent`. The opaque
    /// `Sched` type of any other expression does not.
    pub(super) fn sched_of(&self, h: &j::Expr, ht: &Ty) -> Ctx {
        let named = |m: &str, n: &str| crate::stdlib::decl(&format!("std.{m}.{n}"));
        let of_std = match &h.kind {
            j::ExprKind::Call(f, _) => match &f.kind {
                j::ExprKind::Name(n) => ["sched", "sim"].iter().find_map(|m| named(m, n)),
                j::ExprKind::Attr(m, n, _) => match &m.kind {
                    j::ExprKind::Name(m) => named(m, n),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        let concurrent = match of_std {
            Some(d) => d.concurrent,
            None => self.implements(ht, "Concurrent"),
        };
        Ctx {
            not_concurrent: !concurrent,
            pool: is_call(h, "pool"),
        }
    }
}

/// Whether `e` calls the `name` of `std.sched` or `std.time`.
pub(super) fn is_call(e: &j::Expr, name: &str) -> bool {
    let of_std =
        |m: &j::Expr| matches!(&m.kind, j::ExprKind::Name(m) if m == "sched" || m == "time");
    matches!(&e.kind, j::ExprKind::Call(f, _) if match &f.kind {
        j::ExprKind::Name(n) => n == name,
        j::ExprKind::Attr(m, n, _) => n == name && of_std(m),
        _ => false,
    })
}
