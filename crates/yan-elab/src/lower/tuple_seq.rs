//! A tuple whose elements share one type read as the list of its elements: the iterable of a
//! `for` (R810), the right operand of `in`, the operand of `len` and a tuple indexed by a value
//! that is not a literal (R1437).

use super::*;

/// The one element type of a tuple type whose elements all have it.
pub(super) fn one_type(t: &Ty) -> Option<&Ty> {
    match t {
        Ty::Tuple(ts) if !ts.is_empty() && ts.iter().all(|x| *x == ts[0]) => Some(&ts[0]),
        _ => None,
    }
}

impl Lower<'_, '_, '_> {
    /// The list of the elements of `xs`, a tuple of `n` elements of type `et`, in order.
    pub(super) fn tuple_list(&mut self, xs: Atom, n: usize, et: &Ty, at: Span) -> Atom {
        let Atom::Name(root, sp) = xs else {
            unreachable!("tuples are bound")
        };
        let lt = Ty::List(Box::new(et.clone()));
        let l = self.fresh("t");
        let new = call("std.list.new", vec![et.targ()], vec![], at);
        self.bind(&l, true, &lt, Rhs::Call(new), at, at);
        for k in 0..n {
            let place = Place {
                root: root.clone(),
                root_span: sp,
                projs: vec![Proj::Field(format!("_{k}"), sp)],
            };
            // A handle that is shared, not copied (E416), takes a second handle with `share`.
            let a = match et {
                Ty::Coll("Rc" | "Arc" | "Sender" | "Receiver", targs) => {
                    let h = self.tmp(et, Rhs::Proj(place), at);
                    let path = format!("std.{}.share", et.module().expect("a handle module"));
                    let share = call(
                        &path,
                        targs.iter().map(Ty::targ).collect(),
                        vec![let_arg(h)],
                        at,
                    );
                    self.tmp(et, Rhs::Call(share), at)
                }
                // A view's `copy` is the owned value it shows (4.2); the element is the view.
                Ty::View(_) | Ty::MutView(_) | Ty::StrView => self.tmp(et, Rhs::Proj(place), at),
                _ => self.tmp(et, Rhs::Copy(place), at),
            };
            let push = call(
                "std.list.append",
                vec![et.targ()],
                vec![
                    Arg::Value(Conv::Inout, Atom::Name(l.clone(), at), at),
                    Arg::Value(Conv::Sink, a, at),
                ],
                at,
            );
            self.emit(StmtKind::Rhs(Rhs::Call(push)), at);
        }
        Atom::Name(l, at)
    }

    /// `c` of type `ct` as the list of its elements when it is a tuple of one type, else as it is.
    pub(super) fn tuple_as_list(&mut self, c: Atom, ct: Ty, at: Span) -> (Atom, Ty) {
        match (&ct, one_type(&ct)) {
            (Ty::Tuple(ts), Some(et)) => {
                let et = et.clone();
                let l = self.tuple_list(c, ts.len(), &et, at);
                (l, Ty::List(Box::new(et)))
            }
            _ => (c, ct),
        }
    }
}
