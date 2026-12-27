//! Top-level values (RFC 0139, 6.3). A `const` never holds a value with interior mutability
//! (E344, D1). A `lazy Path: T = init` item is the one top-level value that is not a stage-0
//! constant (D2, D3): `init` names a function of the module with no parameters that returns
//! `T` and cannot fail, it uses no capability except `alloc` because every task may force it
//! (R393, E714), and `T` is Sync (E344). A call `Path()` of the item is a `let` view of the
//! whole value, valid for the whole run: it is read as a `T` where a `let` argument takes one
//! and `copy` of it is an owned `T` (decision D4 of the RFC's implementation note).

use super::*;
use yan_core::auto_traits::{Global, global_misfit};

impl<'m> Globals<'m> {
    /// The `lazy` item `path` names, by its full path or its path in the module.
    pub(crate) fn lazy(&self, path: &str) -> Option<&'m Lazy> {
        let key = path
            .strip_prefix(&format!("{}.", self.module))
            .unwrap_or(path);
        self.lazies.get(key).copied()
    }
}

fn view_of(t: &Type) -> Type {
    Type::Named(Named {
        path: vec!["View".into()],
        args: vec![TArg::Type(t.clone())],
    })
}

impl Cx<'_, '_> {
    /// The type of a call of a `lazy` item, a view of its value; the call reaches the item's
    /// initializer, which runs at the first one.
    pub(crate) fn lazy_call(&mut self, c: &Call, name: &str) -> Option<String> {
        if c.path.len() == 1 && self.env.contains_key(name) {
            return None;
        }
        let l = self.g.lazy(name)?;
        self.arity(c, 0);
        if let Some((key, _)) = self.g.function(&l.init.join(".")) {
            self.callees.insert((key.to_owned(), self.edge));
            if self.task_depth > 0 {
                self.task_calls.insert(key.to_owned());
            }
        }
        Some(value_text(&view_of(&l.ty)))
    }

    /// The value type a binding of `rhs` views whole: a call of a `lazy` item, or another such
    /// binding.
    pub(crate) fn lazy_view_of(&self, rhs: &Rhs) -> Option<Type> {
        match rhs {
            Rhs::Call(c) if !(c.path.len() == 1 && self.env.contains_key(&c.path[0])) => {
                self.g.lazy(&c.path.join(".")).map(|l| l.ty.clone())
            }
            Rhs::Atom(Atom::Name(n, _)) => self.env.get(n)?.lazy.clone(),
            _ => None,
        }
    }

    /// The value type `n` views whole, when it is bound to a `lazy` item's view.
    pub(crate) fn lazy_view(&self, n: &str) -> Option<&Type> {
        self.env.get(n)?.lazy.as_ref()
    }
}

/// E344 for a `const` of a type that reaches a `RawCell`; the checks of a `lazy` item.
pub(crate) fn item(
    g: &Globals,
    file: &str,
    src: &str,
    module: &str,
    it: &Item,
    diags: &mut Vec<Diagnostic>,
) {
    let (path, ty, lazy) = match &it.kind {
        ItemKind::Const(c) => (&c.path, &c.ty, None),
        ItemKind::Lazy(l) => (&l.path, &l.ty, Some(l)),
        _ => return,
    };
    let item = qualified(module, &path.join("."));
    let mut err = |code: &str, message: String| {
        diags.push(error(file, src, &item, code, it.span, message));
    };
    match global_misfit(&|n| g.decl(n), ty, lazy.is_some()) {
        Some(Global::Interior) => err(
            "E344",
            yan_diag::message("E344.interior", &[("ty", &type_text(ty))]),
        ),
        Some(Global::NotSync) => err(
            "E344",
            yan_diag::message("E344.not_sync", &[("ty", &type_text(ty))]),
        ),
        None => {}
    }
    let Some(l) = lazy else { return };
    let init = l.init.join(".");
    let Some((_, f)) = g.function(&init) else {
        err(
            "E200",
            yan_diag::message("E200.find_function_3", &[("name", &init)]),
        );
        return;
    };
    let values = f.params.iter().any(|p| matches!(p, Param::Value { .. }));
    if values || !f.tparams.is_empty() || f.fail.is_some() || type_text(&f.ret) != type_text(ty) {
        let want = format!(
            "a function with no parameters that returns `{}` and cannot fail",
            type_text(ty)
        );
        let got = format!("`{init}` {}", signature(f));
        err(
            "E201",
            yan_diag::message("E201.expected_found_2", &[("d", &want), ("got", &got)]),
        );
    }
    // Every task may force the item, and no capability reaches it from the task that does.
    let cap = f.params.iter().find_map(|p| match p {
        Param::Cap { name, ty } if ty.path != ["Alloc"] => Some(name.to_string()),
        _ => None,
    });
    if let Some(cap) = cap {
        err(
            "E714",
            yan_diag::message("E714.top_level_lazy", &[("cap", &cap)]),
        );
    }
}
