//! An extern call is checked against its item's signature as a module function's call is
//! against its declaration (#4577): its arity (E202), each value argument against its
//! parameter's type through the one comparison a binding's value meets (`Cx::compatible`, E201,
//! an integer literal fitting where its value is in range, R656), a function value at a callback
//! parameter as at a function parameter (`Cx::fn_value_fits`), and the call has the item's
//! declared result (12.1), so a binding of another type is E201 and a discarded one E312 (8.1),
//! as the surfaces report them. A bound count is never written at a call (12.1, R1280), and a C
//! variadic takes further arguments, whose promotions the surfaces check (12.3, E905).

use yan_core::ast::{Arg, Atom, Call, Conv, Named, TArg, Type, XItem, XParam};

use crate::{Cx, default_policy};

/// An extern function item, as a call meets it: the capability of its library, `None` for an
/// item marked `uses none` (12.2, R673), whether it is `safe` (a call of one that is not is an
/// unsafe operation, 12.1, `unsafe_ops`), and its signature.
#[derive(Clone)]
pub(crate) struct Foreign<'m> {
    pub(crate) cap: Option<Named>,
    pub(crate) safe: bool,
    pub(crate) params: &'m [XParam],
    pub(crate) variadic: bool,
    pub(crate) ret: &'m Type,
}

impl<'m> Foreign<'m> {
    /// The item `xi` declares, a function's, with its library's capability `cap`.
    pub(crate) fn of(xi: &'m XItem, cap: Option<Named>) -> Option<Self> {
        match xi {
            XItem::Fn {
                safe,
                params,
                variadic,
                ret,
                ..
            } => Some(Foreign {
                cap,
                safe: *safe,
                params,
                variadic: *variadic,
                ret,
            }),
            _ => None,
        }
    }
}

impl Cx<'_, '_> {
    /// E202 where the call of extern item `x` passes too few or too many values, E201 at each
    /// value argument whose known type cannot be its parameter's. The leading `cap` argument is
    /// the library's (`Cx::cap_arg`); a call that leaves it out is E301 only.
    pub(crate) fn foreign_args(&mut self, c: &Call, x: &Foreign<'_>) {
        let skip = usize::from(x.cap.is_some() && matches!(c.args.first(), Some(Arg::Cap(..))));
        let args = &c.args[skip..];
        let params: Vec<&XParam> = (x.params.iter())
            .filter(|p| !matches!(p, XParam::Count { .. }))
            .collect();
        if args.len() < params.len() || !x.variadic && args.len() > params.len() {
            self.arity_given(c, skip + params.len());
            return;
        }
        // C keeps an escaping callback, so the call takes it (12.5).
        let mut convs: Vec<_> = c.args[..skip].iter().map(|_| None).collect();
        convs.extend(params.iter().map(|p| match p {
            XParam::Callback { name, escaping, .. } => {
                let conv = if *escaping { Conv::Sink } else { Conv::Let };
                Some((format!("parameter `{name}`"), conv))
            }
            _ => None,
        }));
        self.conventions(c, convs);
        for (arg, param) in args.iter().zip(params) {
            let Arg::Value(_, atom, _) = arg else {
                continue;
            };
            let got = self.atom_text(atom);
            let mut want = match param {
                XParam::Value { ty, .. } => as_list(ty, got.as_deref()),
                XParam::Callback { ty, .. } => Type::Fn(ty.clone()),
                XParam::Count { .. } => continue,
            };
            default_policy(&mut want);
            // A callback takes a function value as a function parameter does; a scoped one
            // accepts any closure, its captured capabilities included (12.5).
            if let (Type::Fn(w), Atom::Name(n, sp)) = (&mut want, atom)
                && let Some(got) = self.root_ty(n)
            {
                if let Type::Fn(g) = &got {
                    w.uses = g.uses.clone();
                }
                self.fn_value_fits(&want, &got, n, *sp, (&[], false));
            }
            self.compatible(&want, got, atom.span());
        }
    }
}

/// A `View[T]` or `MutView[T]` parameter as a list argument meets it: a list passes as a view
/// of its elements (12.5), so the argument is a `List[T]`; a `MutView` is written through, so
/// its element type is the parameter's exactly. Any other parameter, or argument, as it is.
fn as_list(ty: &Type, got: Option<&str>) -> Type {
    if let Type::Named(n) = ty
        && let [v] = n.path.as_slice()
        && matches!(v.as_str(), "View" | "MutView")
        && let [TArg::Type(_)] = n.args.as_slice()
        && got.is_some_and(|g| g.starts_with("List["))
    {
        return Type::Named(Named {
            path: vec!["List".into()],
            args: n.args.clone(),
        });
    }
    ty.clone()
}
