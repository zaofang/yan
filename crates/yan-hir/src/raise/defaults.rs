//! A trait's default bodies and `Self` in an impl's signatures (#2808). Yan Core keeps a default
//! body in its trait (RFC 0115 D1), so the trait's method prints with it; each impl that leaves
//! the method out has the body specialized to its for-type, which a `DefaultBody` mark at the
//! impl names, and which prints once, in the trait. A parameter of an impl's method written
//! `Self` has the for-type in Yan Core (R1216), and a `SelfType` mark on it prints `Self`.

use super::*;

/// The default bodies of the traits of `m`, as `Trait.m`.
pub(super) fn bodies(m: &y::Module) -> HashSet<String> {
    let mut out = HashSet::new();
    for it in &m.items {
        if let y::ItemKind::Trait(t) = &it.kind {
            for f in t.sigs.iter().filter(|f| f.body.is_some()) {
                out.insert(format!("{}.{}", t.path.join("."), f.path.join(".")));
            }
        }
    }
    out
}

/// The path of each parameter of the functions of `it`.
pub(super) fn params(it: &y::Item) -> HashMap<*const y::Param, Vec<u32>> {
    let mut out = HashMap::new();
    yan_core::path::walk(it, &mut |p, n| {
        if let yan_core::path::Node::Param(q) = n {
            out.insert(q as *const y::Param, p.to_vec());
        }
    });
    out
}

/// The for-type of `it`, when it is an impl.
pub(super) fn for_ty(it: &y::Item) -> Option<y::Type> {
    match &it.kind {
        y::ItemKind::Impl(i) => Some(i.for_ty.clone()),
        _ => None,
    }
}

impl Marks<'_> {
    /// The methods of impl `i` that elaboration completed from a default body the module's
    /// trait keeps (`DefaultBody`), which print in the trait; a mark naming a method with no
    /// such body is not used, and the method prints (R840).
    /// The marks inside a method left out are its specialization's, and are used with it.
    pub(super) fn completed(&self, i: &y::Impl) -> HashSet<String> {
        let tr = i.trait_.path.join(".");
        let out: HashSet<String> = self
            .root(|m| match m {
                Mark::DefaultBody(n) if self.defaults.contains(&format!("{tr}.{n}")) => {
                    Some(n.clone())
                }
                _ => None,
            })
            .into_iter()
            .collect();
        for (k, f) in i.fns.iter().enumerate() {
            if out.contains(&f.path.join(".")) {
                let under = (self.trivia.entries())
                    .filter(|(it, p, _)| *it == self.key && p.starts_with(&[3, k as u32]))
                    .map(|(_, p, _)| p.to_vec());
                self.seen.borrow_mut().extend(under);
            }
        }
        out
    }

    /// Parameter `p` of a function of the item as written: its type `t` printed as `printed`,
    /// or `Self` when the parameter is marked `SelfType` and `t` is the impl's for-type; a mark
    /// on another type is refused (R840).
    pub(super) fn param_type(&self, p: &y::Param, t: &y::Type, printed: Type) -> Type {
        let Some(path) = self.params.get(&(p as *const y::Param)) else {
            return printed;
        };
        let printed = self.view(path, t, printed);
        if !self.sourced
            || !(self.trivia.at(&self.key, path).iter())
                .any(|x| matches!(x, Trivia::Mark(Mark::SelfType)))
        {
            return printed;
        }
        if self.for_ty.as_ref() == Some(t) {
            self.seen.borrow_mut().insert(path.clone());
            Type::Named {
                path: vec!["Self".into()],
                args: Vec::new(),
            }
        } else {
            self.rejected.borrow_mut().insert(path.clone());
            printed
        }
    }
}
