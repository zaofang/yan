//! Which instance of an impl with type parameters a method call needs (10.2, RFC 0114). A trait
//! method dispatches on the type of its first argument, so the pass follows the declared types
//! of locals and of what patterns bind.

use std::collections::HashMap;

use yan_core::ast::*;
use yan_core::subst;

use crate::Error;
use crate::mono::Found;

pub(crate) struct Table<'a> {
    m: &'a Module,
    /// Each generic impl, by item index.
    impls: Vec<(usize, &'a Impl)>,
}

impl<'a> Table<'a> {
    pub(crate) fn new(m: &'a Module) -> Self {
        let impls = m
            .items
            .iter()
            .enumerate()
            .filter_map(|(k, it)| match &it.kind {
                ItemKind::Impl(i) if !i.tparams.is_empty() => Some((k, i)),
                _ => None,
            })
            .collect();
        Table { m, impls }
    }

    /// The impl instance the call `c` dispatches to, if a generic impl gives its receiver the
    /// method.
    pub(crate) fn instance(
        &self,
        c: &Call,
        locals: &HashMap<Name, Type>,
    ) -> Result<Option<Found>, Error> {
        let ([m], Some(Arg::Value(_, Atom::Name(recv, _), _))) =
            (c.path.as_slice(), c.args.first())
        else {
            return Ok(None);
        };
        let mut with = self
            .impls
            .iter()
            .filter(|(_, i)| i.fns.iter().any(|f| f.path == [m.as_str()]))
            .peekable();
        if with.peek().is_none() {
            return Ok(None);
        }
        let Some(t) = locals.get(recv) else {
            return Err(Error::Unsupported(format!(
                "a call of `{m}` on `{recv}`, whose type is not declared where generic impls are instantiated"
            )));
        };
        Ok(with.find_map(|&(def, i)| {
            let mut env = subst::Env::new();
            subst::matches(&i.for_ty, t, &i.tparams, &mut env).then(|| Found {
                def,
                args: i.tparams.iter().map(|p| env[&p.name].clone()).collect(),
                at: c.span,
                specs: Vec::new(),
            })
        }))
    }

    /// Gives each name `p` binds its type when the matched value has type `t`.
    pub(crate) fn bind(&self, p: &Pat, t: &Type, locals: &mut HashMap<Name, Type>) {
        yan_core::bindings::bind(self.m, p, t, &mut |n, t| {
            locals.insert(n.clone(), t.clone());
        });
    }
}
