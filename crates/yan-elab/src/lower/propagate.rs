//! `?` (14.1): the failure conversion of a propagated `E`, and `?` on a reified `Result` value.

use super::*;
use yan_std::registry;

impl Lower<'_, '_, '_> {
    /// The `From` function or `Error` wrapper a propagated `e` goes through to become this
    /// function's failure, with E310 and E313 reported on the way.
    pub(super) fn fail_conversion(&mut self, e: &Ty, at: Span) -> Option<Vec<String>> {
        let own_fail = self.fail_target().cloned();
        if own_fail.is_none() {
            self.raise(e, at);
        }
        // `?` injects any failure into `Error` with no `From` (R432).
        let into_error = !self.g.is_std(e, "Error")
            && own_fail.as_ref().is_some_and(|f| self.g.is_std(f, "Error"))
            && self.g.std_records.contains(self.g.std_name("Error"));
        let from = own_fail
            .as_ref()
            .and_then(|own| self.g.froms.get(&Globals::from_key(e, own)));
        let injects = matches!(&own_fail, Some(Ty::Union(ms)) if ms.contains(e));
        if from.is_some() && injects {
            self.err(
                "E313",
                at,
                yan_diag::message("E313", &[("e", &e.to_string())]),
            );
        }
        if from.is_some()
            && let Some(own) = &own_fail
            && let Some(name) = self.g.deprecated_from(e, own)
        {
            let item = self.item.clone();
            self.cx.warn(
                "W815",
                at,
                &item,
                yan_diag::message("W815", &[("name", &name)]),
            );
        }
        match from {
            Some(f) => Some(vec![f.clone()]),
            None => into_error.then(|| vec!["std".into(), "error".into(), "wrap".into()]),
        }
    }

    /// The failure a `?` here passes up into: the `fail` of the callable type the lambda being
    /// lowered is bound at (R1339), else this function's.
    pub(super) fn fail_target(&self) -> Option<&Ty> {
        self.lambda_fail.as_ref().or(self.sig.fail.as_ref())
    }

    /// A capability operation in a function that declares `ReplayDiverged`, as its failure type
    /// or a member of a union one (RFC 0113 D2), can fail that way under `replay` (R305), so it
    /// is lowered as a `?` and ownership gives it a drop list.
    pub(super) fn replay_hook(&self, c: &y::Call) -> bool {
        let declares =
            (self.sig.fail.as_ref()).is_some_and(|f| self.g.fails_std(f, "ReplayDiverged"));
        declares
            && registry::id(&c.path.join("."))
                .is_some_and(|id| registry::entry(id).effect == registry::Effect::Cap)
    }

    /// W863: a std call's declared failure `e` is not all in this function's fail type. The Yan
    /// Core checker reports E310 for user calls but does not see std signatures, so a blocking
    /// operation declaring `Cancelled | Timeout` would otherwise pass a function declaring
    /// `Cancelled` and fail `Timeout` at run time (R1111).
    pub(super) fn std_failure_injects(&mut self, e: &Ty, at: Span) {
        let Some(own) = self.fail_target().cloned() else {
            return;
        };
        let member = |m: &Ty| match &own {
            Ty::Union(ms) => ms.contains(m),
            t => t == m,
        };
        let covered = match e {
            Ty::Union(ms) => ms.iter().all(member),
            Ty::Err => true,
            m => member(m),
        };
        if !covered {
            let item = self.item.clone();
            self.cx.warn(
                "W863",
                at,
                &item,
                yan_diag::message("W863", &[("e", &e.to_string()), ("own", &own.to_string())]),
            );
        }
    }

    /// E310: `e`, propagated with no conversion, is neither this function's failure nor all
    /// members of it. The Yan Core checker reports this for a `Propagate`; a `?` lowered to a
    /// match on a `Result` (a value, or a call that lends) is checked here.
    pub(super) fn fail_injects(&mut self, e: &Ty, at: Span) {
        let Some(own) = self.fail_target().cloned() else {
            return;
        };
        let member = |m: &Ty| match &own {
            Ty::Union(ms) => ms.contains(m),
            t => t == m,
        };
        let covered = *e == own
            || match e {
                Ty::Union(ms) => ms.iter().all(member),
                Ty::Err => true,
                m => member(m),
            };
        if !covered {
            self.err(
                "E310",
                at,
                yan_diag::message(
                    "E310.from_conversion_from",
                    &[("cf", &e.to_string()), ("own", &own.to_string())],
                ),
            );
        }
    }

    /// `v?` for a `Result[T, E]` value `v`: `match v { Ok(x) => x, Err(e) => fail e }`, with the
    /// same conversion of `e` as a call's `?`.
    pub(super) fn propagate_value(&mut self, x: &j::Expr, at: Span) -> R<(Rhs, Ty)> {
        let (v, t) = self.atom(x, None)?;
        let (ok_ty, err_ty) = match t {
            Ty::Result(o, e) => (*o, *e),
            Ty::Err => return Ok((Rhs::Atom(v), Ty::Err)),
            Ty::Option(_) => return unsupported(yan_diag::message("E017.optional", &[])),
            t => {
                self.err(
                    "E201",
                    x.span,
                    yan_diag::message(
                        "E201.call_fail_result",
                        &[("t", &self.ty_text(&t).to_string())],
                    ),
                );
                return Ok((Rhs::Atom(v), Ty::Err));
            }
        };
        let via = self.infer_skipping(true, |l| l.fail_conversion(&err_ty, at));
        if via.is_none() {
            self.fail_injects(&err_ty, at);
        }
        self.propagate_result(v, ok_ty, err_ty, via, at)
    }

    /// `v?` for the `Result` `v`: its `Ok` value, or its `Err` failed through `via`.
    pub(super) fn propagate_result(
        &mut self,
        v: Atom,
        ok_ty: Ty,
        err_ty: Ty,
        via: Option<Vec<String>>,
        at: Span,
    ) -> R<(Rhs, Ty)> {
        let (out, ty) = self.join(at, |l, k| {
            let ok = l.fresh("o");
            let ok_block = l.block_with(|l| {
                l.declare(&ok, ok_ty.clone());
                l.jump(k, Atom::Name(ok.clone(), at), at);
                Ok(())
            })?;
            let e = l.fresh("e");
            let err_block = l.block_with(|l| {
                l.declare(&e, err_ty.clone());
                let mut f = Atom::Name(e.clone(), at);
                if let (Some(path), Some(own)) = (&via, l.fail_target().cloned()) {
                    let targs = if path.len() == 3 {
                        vec![err_ty.targ()]
                    } else {
                        vec![]
                    };
                    // A `From` that borrows its argument leaves `e` to drop at the end of this arm.
                    let borrows = path.len() == 1
                        && l.g
                            .fns
                            .get(&path[0])
                            .is_some_and(|s| s.params.first().is_some_and(|p| p.conv == Conv::Let));
                    let c = y::Call {
                        path: path.clone(),
                        span: at,
                        targs,
                        args: vec![if borrows { let_arg(f) } else { sink_arg(f) }],
                    };
                    f = l.tmp(&own, Rhs::Call(c), at);
                }
                l.emit(StmtKind::Fail(f), at);
                Ok(())
            })?;
            let pat = |c: &str, f: &str, n: &str| y::Pat::Ctor {
                path: vec![c.into()],
                fields: Some((vec![(f.into(), y::Pat::Bind(n.into()))], false)),
            };
            let m = y::Stmt {
                kind: StmtKind::Match {
                    scrutinee: v,
                    arms: vec![
                        (pat("Ok", "value", &ok), ok_block),
                        (pat("Err", "error", &e), err_block),
                    ],
                },
                span: at,
            };
            Ok((m, ok_ty.clone()))
        })?;
        Ok((Rhs::Atom(out), ty))
    }
}
