//! Leaving the function from a `par concurrent` branch. Every task that leaves runs its own
//! drops, but the names bound outside its branch belong to the frame the block returns from
//! once: the task drops them behind an `Unwind` target, which runs only for the result the
//! block keeps (R394).

use super::*;

impl Fn<'_, '_> {
    /// Start the frame of a `par` branch; `plain` for a branch without a scheduler.
    pub(super) fn enter_frame(&mut self, plain: bool) {
        self.task_starts.push(self.locals.len() as Local);
        self.frame_plain.push(plain);
    }

    pub(super) fn leave_frame(&mut self) {
        self.task_starts.pop();
        self.frame_plain.pop();
    }

    /// Whether the code is in a branch of a `par concurrent`.
    pub(super) fn in_task(&self) -> bool {
        self.frame_plain.iter().any(|p| !p)
    }

    /// How many enclosing branches bind `n`: 0 for a name of the function itself.
    fn depth(&self, n: &str) -> usize {
        self.names
            .get(n)
            .and_then(|v| v.locals.first())
            .map_or(0, |l| {
                self.task_starts.iter().take_while(|s| l >= *s).count()
            })
    }

    /// `drop n` in a branch: a name of an enclosing frame waits for the `return` or `fail` that
    /// follows, so that it is dropped once.
    /// `variant` is what `n` holds there, where it is known.
    pub(super) fn drop_stmt(&mut self, d: &y::Dropped, variant: Option<&y::Name>) -> R<()> {
        self.check_parts(d)?;
        if self.depth(&d.name) < self.task_starts.len() {
            self.deferred.push(d.clone());
        } else {
            self.forget_sides(&d.name);
            self.drop_owned(d, variant);
        }
        Ok(())
    }

    /// Drop `n`, under its flag if it has one: a drop list or a deferred drop names a flagged
    /// local that may have been moved (R871).
    fn drop_owned(&mut self, d: &y::Dropped, variant: Option<&y::Name>) {
        let n = &d.name;
        let Some(flag) = self.flags.get(n).and_then(|f| self.names.get(f)) else {
            self.drop_name(d, variant);
            return self.mark_dropped(d);
        };
        let (set, unset) = self.branch(Operand::Local(flag.locals[0]));
        self.cur = set;
        self.drop_name(d, variant);
        self.mark_dropped(d);
        self.goto(unset);
    }

    /// Drops deferred by [`Self::drop_stmt`] that no exit followed.
    pub(super) fn flush_deferred(&mut self) {
        for d in std::mem::take(&mut self.deferred) {
            self.drop_owned(&d, None);
        }
    }

    /// Drop `drops` and the deferred drops, reporting the failure `ev` of shape `e`, if any,
    /// to each enclosing `par concurrent`. The caller then returns.
    pub(super) fn unwind(&mut self, drops: &[y::Dropped], failure: Option<(&Shape, &[Operand])>) {
        let mut drops = drops.to_vec();
        drops.append(&mut self.deferred);
        for d in (0..=self.task_starts.len()).rev() {
            for n in &drops {
                if self.depth(&n.name) == d {
                    self.drop_owned(n, None);
                }
            }
            if d == 0 {
                self.drop_olds();
                break;
            }
            let drops = self.block_new();
            if self.frame_plain[d - 1] {
                self.emit(Inst::Arm(ArmEvent::Leave));
                self.finish(Term::Jump(drops));
            } else {
                if let Some((e, ev)) = failure {
                    self.exit_kind(e, ev);
                }
                self.finish(Term::Unwind { drops });
            }
            self.cur = drops;
        }
    }

    /// In a task, tell the scheduler that the exit that follows fails with `ev` of shape `e`,
    /// and whether that is std's `Cancelled` or `SessionClosed` (R394), each by
    /// [`Self::std_name`], its copy beside a module's own of that name (#4125).
    fn exit_kind(&mut self, e: &Shape, ev: &[Operand]) {
        if !self.in_task() {
            return;
        }
        let cancel_like: Vec<String> = (CANCEL_LIKE.iter())
            .map(|(module, name)| self.std_name(module, name))
            .collect();
        let kind = match e {
            Shape::Rec(n, fs) if cancel_like.contains(n) && fs.is_empty() => Operand::Int(2),
            Shape::Sum(_, _) if cancel_like.iter().any(|n| e.variant(n).is_some()) => {
                let k = self.local(I64);
                self.emit(Inst::Copy {
                    dst: k,
                    src: Operand::Int(1),
                });
                for n in &cancel_like {
                    let Some((tag, _, _)) = e.variant(n) else {
                        continue;
                    };
                    let is =
                        self.scalar_op(ScalarOp::Eq, I64, vec![ev[0].clone(), Operand::Int(tag)]);
                    let (c, o) = self.branch(is);
                    let join = self.block_new();
                    self.cur = c;
                    self.emit(Inst::Copy {
                        dst: k,
                        src: Operand::Int(2),
                    });
                    self.goto(join);
                    self.cur = o;
                    self.goto(join);
                    self.cur = join;
                }
                Operand::Local(k)
            }
            _ => Operand::Int(1),
        };
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::ParExitKind,
            args: vec![kind],
        });
    }
}
