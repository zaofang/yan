//! `record(caps)`, `trace()` and `replay()` (7.6, R305) in native code, over `yan_rt::replay`. The
//! runtime builds the `Trace` blocks, so no list-of-record builder is needed here.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Lowers the record and replay calls of `std.test`; false for any other call.
    pub(super) fn replay_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<Var>,
    ) -> R<bool> {
        let args = Self::value_args(c)?;
        let result = match (id, args.as_slice()) {
            // `record(caps)`: the texts of the capabilities it records (RFC 0176 D3).
            (id::STD_TEST_RECORD, [(_, caps)]) => {
                let Some(caps) = self.atom_any(caps)?.0.first().cloned() else {
                    return unsupported("`record` of a value that is not a list of capabilities");
                };
                vec![self.rt(RtFn::RecStart, I64, vec![caps])]
            }
            // A handle of a handler written in Yan has no host identity, so it adds nothing
            // (RFC 0176 D3, #3678).
            (id::STD_TEST_RECORD_THROUGH, [(_, r), (_, cap), (_, h)]) => {
                let rec = self.atom_any(r)?.0.first().cloned();
                let cap = self.atom_any(cap)?.0.first().cloned();
                // The handler's first word, the identity a hooked operation passes (`hook`).
                let h = self.atom_any(h)?.0.first().cloned();
                let (Some(rec), Some(cap), Some(h)) = (rec, cap, h) else {
                    return unsupported("`record` of a handle with no handler word");
                };
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::RecThrough,
                    args: vec![rec, cap, h],
                });
                Vec::new()
            }
            (id::STD_TEST_TRACE, [(_, r)]) => {
                // The `Recorder`'s one field, its `id`.
                let Some(rec) = self.atom_any(r)?.0.first().cloned() else {
                    return unsupported("`trace` of a value that is not a `Recorder`");
                };
                // `TraceHeader`'s toolchain, roots, edition, bindings and seeds, then the entries.
                (0..6)
                    .map(|part| {
                        self.rt(
                            RtFn::RecPart,
                            Ty::Ptr,
                            vec![rec.clone(), Operand::Int(part)],
                        )
                    })
                    .collect()
            }
            (id::STD_TEST_REPLAY, [(_, t), rest @ ..]) => {
                let trace = self.atom_any(t)?.0;
                let [.., entries] = trace.as_slice() else {
                    return unsupported("`replay` of a trace that is not a `Trace`");
                };
                let live = match rest {
                    [(_, l)] => self
                        .atom_any(l)?
                        .0
                        .first()
                        .cloned()
                        .unwrap_or(Operand::Int(0)),
                    _ => Operand::Int(0),
                };
                vec![self.rt(RtFn::ReplayNew, I64, vec![entries.clone(), live])]
            }
            (
                id::STD_TEST_RECORD
                | id::STD_TEST_RECORD_THROUGH
                | id::STD_TEST_TRACE
                | id::STD_TEST_REPLAY,
                _,
            ) => {
                return unsupported(format!(
                    "call of `{}` with these arguments",
                    c.path.join(".")
                ));
            }
            _ => return Ok(false),
        };
        if let Some(d) = &dst {
            self.copy_to(&d.locals.clone(), result);
        }
        Ok(true)
    }

    /// Whether a function returning `ret` declares `ReplayDiverged` (R1201, RFC 0113 D2).
    pub(super) fn replay_failure(&self, ret: &Shape) -> bool {
        self.replay_diverged(ret).is_some()
    }

    /// The `ReplayDiverged` record a function returning `ret` declares: its failure type, or a
    /// member of its union failure type (RFC 0113 D2).
    /// std's `ReplayDiverged`, never a module's own record of the name (#4188).
    fn replay_diverged<'s>(&self, ret: &'s Shape) -> Option<&'s Shape> {
        let is = |s: &Shape| self.types.is_std_rec(s, "test", "ReplayDiverged");
        match &ret.variant("Err")?.2.first()?.1 {
            e if is(e) => Some(e),
            Shape::Sum(u, ms) if u == "Union" => {
                ms.iter().find_map(|(_, fs)| match fs.as_slice() {
                    [(_, m)] if is(m) => Some(m),
                    _ => None,
                })
            }
            _ => None,
        }
    }

    pub(super) fn is_cap_op(c: &y::Call) -> bool {
        registry::id(&c.path.join("."))
            .is_some_and(|id| registry::entry(id).effect == registry::Effect::Cap)
    }

    /// After a hooked operation: when `status` says that the replay diverged, fail
    /// `ReplayDiverged` from a function that declares it, injected into its union failure type
    /// as `?` injects a member (8.1), else panic.
    pub(super) fn replay_check(&mut self, status: Operand) -> R<()> {
        let ok = self.scalar_op(ScalarOp::Eq, I64, vec![status, Operand::Int(0)]);
        let (good, bad) = self.branch(ok);
        self.cur = bad;
        let mine = self.sig(self.me as FuncId).ret.clone();
        match (self.replay_diverged(&mine).cloned(), mine.variant("Err")) {
            (Some(rd), Some((_, _, efs))) => {
                let e = efs[0].1.clone();
                let ev: Vec<Operand> = (0..4)
                    .map(|part| {
                        let ty = if part == 1 { I64 } else { Ty::Ptr };
                        self.rt(RtFn::ReplayDiv, ty, vec![Operand::Int(part)])
                    })
                    .collect();
                let ev = self.widen_err(ev, &rd, &e)?;
                let drops = self.replay_drops.clone();
                self.unwind(&drops, Some((&e, &ev)));
                self.ret(Self::variant_value(&mine, "Err", ev));
            }
            _ => self.finish(Term::Panic("diverged")),
        }
        self.cur = good;
        Ok(())
    }
}
