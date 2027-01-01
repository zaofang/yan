//! Keep a capability's declared trait until its handle is passed to the native ABI (7.2, 12.2).
use super::*;

pub(super) type Bindings = HashMap<String, y::Named>;

pub(super) fn bindings(ps: &[y::Param]) -> Bindings {
    ps.iter()
        .filter_map(|p| match p {
            y::Param::Cap { name, ty } => Some((name.clone(), ty.clone())),
            _ => None,
        })
        .collect()
}

pub(super) fn register_method(
    names: &mut HashMap<String, usize>,
    ty: &str,
    im: &y::Impl,
    f: &y::FnDef,
    index: usize,
) {
    let method = f.path.join(".");
    for tr in [None, Some(im.trait_.path.as_slice())] {
        let suffix = yan_core::trait_call::method_suffix(tr, &method);
        names.insert(format!("{ty}{suffix}"), index);
    }
}

impl Fn<'_, '_> {
    /// A trait method call dispatches on the type of its receiver (R1343), known statically here.
    pub(super) fn method_def(&self, c: &y::Call) -> Option<usize> {
        let m = self.mono.borrow().traits.dispatched(&c.path)?;
        let names: Vec<String> = match yan_core::trait_call::receiver(&c.args)? {
            y::Arg::Value(_, y::Atom::Name(n, _), _) => {
                let mut names = match &self.names.get(n)?.shape {
                    Shape::Rec(ty, _) | Shape::Sum(ty, _) => vec![ty.clone()],
                    other => builtin_names(other),
                };
                // The shape of a collection does not tell the type that its impl names.
                names.extend(self.tys.get(n).map(|t| yan_core::type_text(t)));
                names
            }
            y::Arg::Value(_, y::Atom::Lit(l, _), _) => literal_names(l),
            _ => return None,
        };
        let mono = self.mono.borrow();
        let suffix = yan_core::trait_call::method_suffix(mono.traits.qualifier(&c.path), m);
        names
            .iter()
            .find_map(|ty| mono.by_name.get(&format!("{ty}{suffix}")).copied())
    }

    pub(super) fn require_caps(
        &self,
        c: &y::Call,
        expected: impl IntoIterator<Item = y::Named>,
    ) -> R<()> {
        let mut args = c.args.iter();
        for ty in expected {
            if !matches!(args.next(), Some(y::Arg::Cap(n, _)) if self.caps.get(n) == Some(&ty)) {
                return unsupported(format!(
                    "call of `{}` without its declared `{}` capability",
                    c.path.join("."),
                    ty.path.join(".")
                ));
            }
        }
        if args.any(|a| matches!(a, y::Arg::Cap(..))) {
            return unsupported(format!(
                "extra capability argument to `{}`",
                c.path.join(".")
            ));
        }
        Ok(())
    }

    /// The handlers a call passes for the `Rand` capability parameters of `func`: the call's
    /// capability arguments at the positions of those parameters.
    pub(super) fn rand_args(&mut self, func: FuncId, c: &y::Call) -> R<Vec<Operand>> {
        let def: Option<&y::FnDef> = match self.mono.borrow().todo.get(func as usize) {
            Some(Todo::Def(d, _)) => Some(self.mono.borrow().defs[*d]),
            _ => None,
        };
        let Some(def) = def else {
            return Ok(Vec::new());
        };
        let given: Vec<&String> = c
            .args
            .iter()
            .filter_map(|a| match a {
                y::Arg::Cap(n, _) => Some(n),
                y::Arg::Value(..) | y::Arg::Place(..) => None,
            })
            .collect();
        self.require_caps(
            c,
            def.params.iter().filter_map(|p| match p {
                y::Param::Cap { ty, .. } => Some(ty.clone()),
                _ => None,
            }),
        )?;
        let mut out = Vec::new();
        let caps = def
            .params
            .iter()
            .filter(|p| matches!(p, y::Param::Cap { .. }));
        for (i, p) in caps.enumerate() {
            if matches!(handler_cap(self.types, p), Some((_, "Fs"))) {
                let given = given.get(i).map(|n| n.as_str());
                out.extend(self.fs_handler_arg(given, def.path == ["main"])?);
                continue;
            }
            let Some(n) = given.get(i) else { continue };
            match handler_cap(self.types, p) {
                // These capabilities keep their existing ambient handlers.
                Some((
                    _,
                    "Log" | "Metrics" | "Env" | "Time" | "Proc" | "Io" | "CryptoRand" | "Fault",
                )) if !self.names.contains_key(*n) => out.push(Operand::Int(0)),
                Some(_) if def.path != ["main"] => out.extend(Self::ops(self.name(n)?)),
                _ => {}
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mismatched_handles_are_rejected_before_native_abi_erasure() {
        let src = "module t
fn probe(cap h: Env) -> i64 {
    ret 1
}
fn main(cap a: Fs) -> i64 {
    let n: i64 = probe(cap a)
    ret n
}
";
        let m = yan_core::parse("t.yir", src).0.unwrap();
        assert!(lower(&m).unwrap_err().contains("Env"));
    }
}
