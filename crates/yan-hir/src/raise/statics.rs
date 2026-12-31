//! A read of an extern static (12.1) is a call without arguments in Yan Core and the static's name
//! in the surfaces.

use super::*;

thread_local! {
    /// The extern statics of the module being raised.
    static STATICS: RefCell<HashSet<String>> = RefCell::default();
}

/// Records the extern statics of `m`, before its items are raised.
pub(super) fn declare(m: &y::Module) {
    let items = m.items.iter().flat_map(|it| match &it.kind {
        y::ItemKind::Extern(x) => &x.items[..],
        _ => &[],
    });
    let names = items.filter_map(|xi| match xi {
        y::XItem::Static { name, .. } => Some(name.clone()),
        _ => None,
    });
    STATICS.with(|s| *s.borrow_mut() = names.collect());
}

/// The name that reads as the call `c`, when `c` reads an extern static.
pub(super) fn read(c: &y::Call) -> Option<Expr> {
    let is = STATICS.with(|s| s.borrow().contains(&c.path.join(".")));
    is.then(|| path_expr(&c.path))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_read_of_a_static_is_its_name() {
        let src = "module t\nunsafe extern \"C\" lib c link \"c\" {\n    safe static n: i32\n    \
                   safe fn abs(x: i32) -> i32\n}\nfn f(cap c: C) -> Unit {\n    \
                   let a: i32 = n(cap c)\n    let b: i32 = abs(cap c, let a)\n    ret ()\n}\n";
        let m = yan_core::parse("t.yir", src).0.expect("parses");
        declare(&m);
        let y::ItemKind::Fn(f) = &m.items[1].kind else {
            panic!("a function");
        };
        let body = f.body.as_ref().expect("a body");
        let read: Vec<_> = (body.stmts.iter())
            .filter_map(|s| match s.kind {
                y::StmtKind::Let {
                    rhs: y::Rhs::Call(ref c),
                    ..
                } => Some(read(c)),
                _ => None,
            })
            .collect();
        assert!(
            matches!(&read[..], [Some(x), None] if matches!(&x.kind, ExprKind::Name(n) if n == "n"))
        );
    }
}
