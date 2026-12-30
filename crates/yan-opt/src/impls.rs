//! Which instance of an impl with type parameters a method call needs (10.2, RFC 0114). A trait
//! method dispatches on the type of its receiver, its first value argument (R1343), so the pass
//! follows the declared types of locals and of what patterns bind.
//!
//! A method with type parameters of its own is instantiated apart from its impl, at the impl's
//! receiver's type arguments followed by the call's: `inst fn Pair.join[Tag, Other]`.

use std::collections::{HashMap, HashSet};

use yan_core::ast::*;
use yan_core::{facts, subst};

use crate::Error;
use crate::mono::Found;

pub(crate) struct Table<'a> {
    m: &'a Module,
    /// Each generic impl, by item index.
    impls: Vec<(usize, &'a Impl)>,
    /// Each impl with a generic method, by item index.
    generic_methods: Vec<(usize, &'a Impl)>,
    /// The traits a call through a bound names (`Same.same`, #2679).
    traits: yan_core::trait_call::Traits,
    /// The module's records, sums and newtypes, when a generic type has its own `Drop`.
    decls: HashMap<String, facts::Decl>,
}

fn is_drop(i: &Impl) -> bool {
    i.trait_.path.last().is_some_and(|t| t == "Drop")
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
            .collect::<Vec<_>>();
        let generic_methods = m
            .items
            .iter()
            .enumerate()
            .filter_map(|(k, it)| match &it.kind {
                ItemKind::Impl(i) if i.fns.iter().any(|f| !f.tparams.is_empty()) => Some((k, i)),
                _ => None,
            })
            .collect();
        let drops = impls.iter().any(|(_, i)| is_drop(i));
        Table {
            m,
            decls: if drops {
                facts::decls(&m.items)
            } else {
                HashMap::new()
            },
            impls,
            generic_methods,
            traits: yan_core::trait_call::Traits::of(m),
        }
    }

    /// The impl instance the call `c` dispatches to, if a generic impl gives its receiver the
    /// method.
    pub(crate) fn instance(
        &self,
        c: &Call,
        locals: &HashMap<Name, Type>,
    ) -> Result<Option<Found>, Error> {
        let (Some(m), Some(Arg::Value(_, Atom::Name(recv, _), _))) = (
            self.traits.dispatched(&c.path),
            yan_core::trait_call::receiver(&c.args),
        ) else {
            return Ok(None);
        };
        let mut with = self
            .impls
            .iter()
            .filter(|(_, i)| self.traits.admits(&c.path, &i.trait_.path))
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
                method: None,
                at: c.span,
                specs: Vec::new(),
            })
        }))
    }

    /// The impl instances whose `drop` runs when a value of type `t` drops (5.4): of `t` itself,
    /// of its type arguments and of what its declaration holds at them. No call names them. The
    /// types in `seen` are done.
    pub(crate) fn drops(&self, t: &Type, seen: &mut HashSet<String>, found: &mut Vec<Found>) {
        self.drops_at(t, 0, seen, found);
    }

    /// [`Self::drops`] of a type `depth` types inside another. A type that grows as it recurs ends
    /// where instances do (E275).
    fn drops_at(&self, t: &Type, depth: usize, seen: &mut HashSet<String>, found: &mut Vec<Found>) {
        if self.decls.is_empty() || depth > crate::DEPTH {
            return;
        }
        let n = match t {
            Type::Named(n) => n,
            Type::Tuple(ts) | Type::Union(ts) => {
                return ts
                    .iter()
                    .for_each(|t| self.drops_at(t, depth + 1, seen, found));
            }
            Type::Refined { ty, .. } => return self.drops_at(ty, depth + 1, seen, found),
            Type::Fn(_) | Type::Dyn(_) => return,
        };
        if n.args.is_empty() && !self.decls.contains_key(&n.path.join("."))
            || !seen.insert(yan_core::type_text(t))
        {
            return;
        }
        for (def, i) in self.impls.iter().filter(|(_, i)| is_drop(i)) {
            let mut env = subst::Env::new();
            if subst::matches(&i.for_ty, t, &i.tparams, &mut env) {
                found.push(Found {
                    def: *def,
                    args: i.tparams.iter().map(|p| env[&p.name].clone()).collect(),
                    method: None,
                    at: self.m.items[*def].span,
                    specs: Vec::new(),
                });
            }
        }
        for a in &n.args {
            if let TArg::Type(t) = a {
                self.drops_at(t, depth + 1, seen, found);
            }
        }
        let held = match self.decls.get(&n.path.join(".")).map(|d| d.at(&n.args)) {
            Some(facts::Body::Record(fs)) => fs.into_iter().map(|(_, t)| t).collect(),
            Some(facts::Body::Sum(vs)) => vs
                .into_iter()
                .flat_map(|(_, fs)| fs)
                .map(|(_, t)| t)
                .collect(),
            Some(facts::Body::Newtype(t)) => vec![t],
            Some(facts::Body::Capability { .. }) | None => Vec::new(),
        };
        held.iter()
            .for_each(|t| self.drops_at(t, depth + 1, seen, found));
    }

    /// The instance of a generic method the call `c` dispatches to. The call is renamed to the
    /// instance: `join[U](p, x)` on a `Pair[Tag]` is `Pair.join[Tag, U](p, x)`.
    pub(crate) fn method_instance(
        &self,
        c: &mut Call,
        locals: &HashMap<Name, Type>,
    ) -> Result<Option<Found>, Error> {
        // A call through a bound names the trait (`Shown.join`); it dispatches as a bare one.
        let (qualifier, m) = match (self.traits.method(&c.path), c.path.as_slice()) {
            (Some(m), _) | (None, [m]) => (None, m),
            (None, [q @ .., m]) => (Some(q), m),
            (None, []) => return Ok(None),
        };
        let method = |i: &Impl| {
            i.fns
                .iter()
                .position(|f| f.path == [m.as_str()] && !f.tparams.is_empty())
        };
        let mut with = self
            .generic_methods
            .iter()
            .filter(|(_, i)| self.traits.admits(&c.path, &i.trait_.path))
            .filter_map(|&(def, i)| Some((def, i, method(i)?)))
            .peekable();
        if c.targs.is_empty() || with.peek().is_none() {
            return Ok(None);
        }
        let t = match yan_core::trait_call::receiver(&c.args) {
            Some(Arg::Value(_, Atom::Name(recv, _), _)) => locals.get(recv),
            _ => None,
        };
        let Some(t) = t else {
            return match qualifier {
                // A qualified name whose first argument has no declared type is a function of
                // another module.
                Some(_) => Ok(None),
                None => Err(Error::Unsupported(format!(
                    "a call of the generic method `{m}` on a receiver whose type is not declared where it is instantiated"
                ))),
            };
        };
        let Some((path, of_type)) = instance_name(t, m) else {
            return match qualifier {
                Some(_) => Ok(None),
                None => Err(Error::Unsupported(format!(
                    "a generic method of an impl for `{}`",
                    yan_core::type_text(t)
                ))),
            };
        };
        // A qualified call already carries its receiver type's arguments.
        let own = match qualifier {
            Some(_) if path != c.path || c.targs.len() < of_type.len() => return Ok(None),
            Some(_) => c.targs[of_type.len()..].to_vec(),
            None => c.targs.clone(),
        };
        let found = with.find_map(|(def, i, k)| {
            let mut env = subst::Env::new();
            subst::matches(&i.for_ty, t, &i.tparams, &mut env).then(|| Found {
                def,
                args: i
                    .tparams
                    .iter()
                    .map(|p| env[&p.name].clone())
                    .chain(own.iter().cloned())
                    .collect(),
                method: Some(k),
                at: c.span,
                specs: Vec::new(),
            })
        });
        if let Some(selected) = &found {
            let ItemKind::Impl(im) = &self.m.items[selected.def].kind else {
                unreachable!()
            };
            c.path = self.generated_path(path, im, m);
            c.targs = of_type.into_iter().chain(own).collect();
        }
        Ok(found)
    }

    /// Preserve the existing canonical instance name when it identifies a single trait.
    pub(crate) fn generated_path(&self, mut path: Path, im: &Impl, method: &str) -> Path {
        if self.generic_methods.iter().any(|(_, other)| !yan_core::trait_call::same_trait(&other.trait_.path, &im.trait_.path)
            && matches!((&other.for_ty, &im.for_ty), (Type::Named(a), Type::Named(b)) if a.path == b.path)
            && other.fns.iter().any(|f| f.path == [method])) {
            let at = path.len()-1;
            path.splice(at..at, im.trait_.path.iter().cloned());
        }
        path
    }

    /// Gives each name `p` binds its type when the matched value has type `t` and `p` stands at
    /// `site`.
    pub(crate) fn bind(
        &self,
        p: &Pat,
        t: &Type,
        site: yan_core::bindings::Site,
        locals: &mut HashMap<Name, Type>,
    ) {
        yan_core::bindings::bind(self.m, p, t, site, &mut |n, t| {
            locals.insert(n.clone(), t.clone());
        });
    }
}

/// The path of the instances of method `m` of the type `t`, and the arguments `t` gives them
/// ahead of the method's own. `None` for a type with no name.
pub(crate) fn instance_name(t: &Type, m: &str) -> Option<(Path, Vec<TArg>)> {
    let Type::Named(n) = t else { return None };
    let path = n.path.iter().cloned().chain([m.to_owned()]).collect();
    Some((path, n.args.clone()))
}
