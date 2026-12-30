//! Record and replay hooks of capability operations (7.6, R305): before the operation a replay
//! branch, after it the record call, both keyed on the registry's `Effect::Cap`. Operations with
//! no hook fail loudly when a recorder or `replay` is on. `rand.choice` and `rand.shuffle`
//! record their list, and `choice` its element, by the element's shape (`dyn_schema`).

pub(super) mod dyn_schema;

use super::*;

#[derive(Clone, Copy)]
enum Arg {
    Int,
    Str,
    Duration,
    Mono,
    Level,
    StrPairs,
    StrList,
    /// A value of one slot recorded by its shape: its schemas, then the slot, as kinds 14 and 15.
    Shaped,
    /// A `bytearray`: the codec records any non-scalar argument as the opaque `value`.
    Opaque,
    /// A `Command`: the program, then the argument list, as kinds 10 and 11.
    Command,
}

#[derive(Clone, Copy, PartialEq)]
enum Res {
    Unit,
    Int,
    Bool,
    Float,
    Str,
    Bytes,
    OptStr,
    Instant,
    Mono,
    StrList,
    StrDict,
    /// `fs.read` and `fs.list_dir`: `Ok` as the text or the list of paths, `Err` as the `FsError`.
    FsRead,
    FsList,
    /// A `Result[(), Cancelled | Timeout]`: only the `Ok` is recorded.
    Sleep,
    /// `rand.split` and `log.span`: a handler, recorded by its kind only. Replay hands back the
    /// handler the operation ran under, so the child's own operations replay from the trace.
    Handler,
    /// `crypto_rand.fill_bytes`: unit, with the filled buffer recorded as the result and
    /// restored on replay.
    Fill,
    /// `env.secret`: whether the secret is present; its content is never recorded, and replay
    /// gives the empty text.
    OptSecret,
    /// `env.local_zone`: recorded as the zone's ID.
    Zone,
    /// `proc.run`: `Ok` as the `Output`, `Err` as the `ProcError`.
    Proc,
    /// `cluster.self_node`: a `Node` is its id block.
    Node,
    /// `cluster.nodes`: the id blocks, in view order.
    NodeList,
    /// A value recorded by its shape: its slots in a block, with its schemas.
    Shaped,
    /// `rand.shuffle`: unit, with the permutation recorded as the result (from the swap
    /// indices the shuffle stages) and applied to the list on replay.
    Permute,
}

/// What a value recorded by its shape needs: its schemas' JSON and its shape.
struct Shaped {
    list: Operand,
    item: Operand,
    shape: Shape,
}

/// Operations that carry their own hook (`metrics.*`, `rand.next_u64`).
const OWN: &[registry::Id] = &[
    id::STD_METRICS_COUNTER,
    id::STD_METRICS_GAUGE,
    id::STD_METRICS_HISTOGRAM,
    id::STD_RAND_NEXT_U64,
];

fn table(id: registry::Id) -> Option<(&'static [Arg], Res)> {
    use Arg::*;
    Some(match id {
        id::STD_RAND_NEXT_F64 => (&[], Res::Float),
        id::STD_RAND_BOOL => (&[], Res::Bool),
        id::STD_RAND_BELOW => (&[Int], Res::Int),
        id::STD_FAULT_MAYBE => (&[Str], Res::Bool),
        id::STD_RAND_RANGE => (&[Int, Int], Res::Int),
        id::STD_IO_PRINT | id::STD_IO_EPRINT => (&[Str], Res::Unit),
        id::STD_IO_READ_ALL => (&[], Res::Str),
        id::STD_IO_READ_LINE => (&[], Res::OptStr),
        id::STD_ENV_VAR => (&[Str], Res::OptStr),
        id::STD_ENV_SECRET => (&[Str], Res::OptSecret),
        id::STD_ENV_LOCAL_ZONE => (&[], Res::Zone),
        id::STD_ENV_ONLY => (&[StrList], Res::Handler),
        id::STD_FS_ONLY => (&[StrList, StrList], Res::Handler),
        id::STD_FS_SUB => (&[Str], Res::Handler),
        id::STD_FS_READ => (&[Str], Res::FsRead),
        id::STD_FS_LIST_DIR => (&[Str], Res::FsList),
        id::STD_LOG_EVENT => (&[Level, Str, StrPairs], Res::Unit),
        id::STD_CRYPTO_RAND_FILL_BYTES => (&[Opaque], Res::Fill),
        id::STD_RAND_SPLIT => (&[Int], Res::Handler),
        id::STD_LOG_SPAN => (&[Str, StrPairs], Res::Handler),
        id::STD_CRYPTO_RAND_RANDOM_BYTES => (&[Int], Res::Bytes),
        id::STD_PROC_RUN => (&[Command], Res::Proc),
        id::STD_CLUSTER_SELF_NODE => (&[], Res::Node),
        id::STD_CLUSTER_NODES => (&[], Res::NodeList),
        id::STD_ENV_ARGS => (&[], Res::StrList),
        id::STD_ENV_VARS => (&[], Res::StrDict),
        id::STD_TIME_NOW => (&[], Res::Instant),
        id::STD_TIME_MONOTONIC => (&[], Res::Mono),
        id::STD_TIME_SLEEP => (&[Duration], Res::Sleep),
        id::STD_TIME_SLEEP_UNTIL => (&[Mono], Res::Sleep),
        _ => return None,
    })
}

impl<'a, 'm> Fn<'a, 'm> {
    /// Wraps a capability operation in its replay branch and record call; false when the call
    /// is not one (or has its own hook) and the caller lowers it as usual.
    pub(super) fn hooked_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<Var>,
    ) -> R<bool> {
        if self.hooking || OWN.contains(&id) || registry::entry(id).effect != registry::Effect::Cap
        {
            return Ok(false);
        }
        let path = registry::entry(id).path;
        let mut parts = path.splitn(3, '.').skip(1);
        let (cap, op) = (parts.next().unwrap_or(""), parts.next().unwrap_or(""));
        let (cap, op) = (self.lit(cap), self.lit(op));
        // An unbound handler is the ambient one (0).
        let h = if registry::entry(id).capability == Some("Fs") {
            self.fs_handler(c)?
        } else {
            match c.args.iter().find_map(|a| match a {
                y::Arg::Cap(n, _) => self.names.get(n),
                y::Arg::Value(..) | y::Arg::Place(..) => None,
            }) {
                Some(v) => Self::ops(v)[0].clone(),
                None => Operand::Int(0),
            }
        };
        let args = Self::value_args(c)?;
        // `rand.choice` and `rand.shuffle` record their list, and `choice` its element, by shape.
        let shaped = match (id, args.as_slice()) {
            (id::STD_RAND_CHOICE | id::STD_RAND_SHUFFLE, [(_, xs)]) => {
                let (_, list) = self.atom_any(xs)?;
                let Shape::List(e) = &list else {
                    return Ok(false);
                };
                Some(
                    match (
                        dyn_schema::schemas(self.types, e),
                        dyn_schema::schemas(self.types, &list),
                    ) {
                        (Ok(item), Ok(whole)) => Ok(Shaped {
                            list: self.lit(&whole),
                            item: self.lit(&item),
                            shape: (**e).clone(),
                        }),
                        (Err(why), _) | (_, Err(why)) => Err(format!(
                            "a list whose element holds {why}, which native code does not \
                             record yet (#1985)"
                        )),
                    },
                )
            }
            _ => None,
        };
        let (hook, why) = match &shaped {
            Some(Ok(_)) => {
                let res = if id == id::STD_RAND_CHOICE {
                    Res::Shaped
                } else {
                    Res::Permute
                };
                (Some((&[Arg::Shaped][..], res)), String::new())
            }
            Some(Err(why)) => (None, why.clone()),
            None => (table(id), String::new()),
        };
        let shaped = shaped.and_then(Result::ok);
        let hook = hook.filter(|(k, res)| {
            k.len() == args.len()
                && (dst.is_some()
                    || matches!(
                        res,
                        Res::Unit
                            | Res::Int
                            | Res::Bool
                            | Res::Float
                            | Res::Handler
                            | Res::Fill
                            | Res::Shaped
                            | Res::Permute
                    ))
        });
        let Some((kinds, res)) = hook else {
            let why = self.lit(&why);
            self.emit(Inst::Rt {
                dst: None,
                f: RtFn::HookRefuse,
                args: vec![h, cap, op, why],
            });
            return Ok(false);
        };
        // The path of an `fs` operation, the buffer `fill_bytes` fills or the list `shuffle`
        // reorders.
        let subject = match (res, args.first()) {
            (Res::FsRead | Res::FsList, Some((_, a))) => Some(self.scalar1(a)?),
            (Res::Fill | Res::Permute, Some((_, a))) => Some(self.atom_any(a)?.0[0].clone()),
            _ => None,
        };
        for ((_, a), k) in args.iter().zip(kinds) {
            if let Arg::Command = k {
                let w = self.atom_any(a)?.0;
                for (kind, w) in [(10, w[0].clone()), (11, w[1].clone())] {
                    self.hook_stage(kind, w);
                }
                continue;
            }
            if let Arg::Shaped = k {
                let list = shaped.as_ref().expect("a shaped argument has its schemas");
                let w = self.scalar1(a)?;
                self.hook_stage(14, list.list.clone());
                self.hook_stage(15, w);
                continue;
            }
            let (kind, words) = match k {
                Arg::Level => (5, vec![self.level(a)?]),
                Arg::StrPairs => (6, vec![self.scalar1(a)?]),
                Arg::StrList => (9, vec![self.scalar1(a)?]),
                Arg::Opaque => (8, vec![Operand::Int(0)]),
                Arg::Int => (0, vec![self.scalar1(a)?]),
                Arg::Str => (1, vec![self.scalar1(a)?]),
                Arg::Duration => (2, self.time_words(a)?),
                Arg::Mono => (3, self.time_words(a)?),
                Arg::Command | Arg::Shaped => unreachable!("staged above"),
            };
            // A time argument is its low word, then the high word as kind 4.
            let mut pushes = vec![(kind, words[words.len() - 1].clone())];
            if words.len() == 2 {
                pushes.push((4, words[0].clone()));
            }
            for (kind, w) in pushes {
                self.hook_stage(kind, w);
            }
        }
        // A discarded element is dropped once recorded or replayed.
        let mut discarded = None;
        let dst = match (dst, res) {
            (Some(d), _) => Some(d),
            (None, Res::Int) => Some(self.var(Shape::Scalar(I64))),
            (None, Res::Bool) => Some(self.var(Shape::Scalar(Ty::Bool))),
            (None, Res::Float) => Some(self.var(Shape::Scalar(Ty::F64))),
            (None, Res::Shaped) => {
                let shape = shaped.as_ref().expect("a shaped result").shape.clone();
                let v = self.var(shape);
                discarded = Some(v.clone());
                Some(v)
            }
            (None, _) => None,
        };
        let mode = self.rt(
            RtFn::HookBegin,
            I64,
            vec![h.clone(), cap.clone(), op.clone()],
        );
        let live = self.scalar_op(ScalarOp::Eq, I64, vec![mode, Operand::Int(0)]);
        let (live, other) = self.branch(live);
        let join = self.block_new();

        self.cur = other;
        let status = self.rt(RtFn::ReplayDiv, I64, vec![Operand::Int(4)]);
        self.replay_check(status)?;
        self.hook_replayed(res, dst.as_ref(), subject.clone(), &h, shaped.as_ref())?;
        self.goto(join);

        self.cur = live;
        self.hooking = true;
        let done = self.call(c, dst.clone());
        self.hooking = false;
        done?;
        self.hook_recorded(res, dst.as_ref(), subject, [h, cap, op], shaped.as_ref())?;
        self.goto(join);
        self.cur = join;
        if let Some(v) = discarded {
            self.glue(&v.shape, &Self::ops(&v));
        }
        Ok(true)
    }

    /// Stages one word for the next hook call: an argument before `HookBegin`, or a part of a
    /// result before `HookEnd`.
    pub(super) fn hook_stage(&mut self, kind: i128, w: Operand) {
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::HookArg,
            args: vec![Operand::Int(kind), w],
        });
    }

    /// Whether the option words at `at` of `v` are `Some`, as 0 or 1.
    fn is_some_word(&mut self, shape: &Shape, v: Operand) -> R<Operand> {
        let Some((tag, _, _)) = shape.variant("Some") else {
            return unsupported("an option that has no `Some`");
        };
        let some = self.scalar_op(ScalarOp::Eq, I64, vec![v, Operand::Int(tag)]);
        Ok(self.scalar_op(
            ScalarOp::CtSelect,
            I64,
            vec![some, Operand::Int(1), Operand::Int(0)],
        ))
    }

    /// The replayed result into `dst`; `subject` is the `fs` path or the `fill_bytes` buffer, `h`
    /// the handler the operation ran under.
    fn hook_replayed(
        &mut self,
        res: Res,
        dst: Option<&Var>,
        subject: Option<Operand>,
        h: &Operand,
        shaped: Option<&Shaped>,
    ) -> R<()> {
        let word =
            |me: &mut Self, ty: Ty, kind: i128| me.rt(RtFn::HookOut, ty, vec![Operand::Int(kind)]);
        let out = match res {
            Res::Unit => {
                word(self, I64, 0);
                return Ok(());
            }
            Res::Int => word(self, I64, 1),
            Res::Bool => {
                let w = word(self, I64, 2);
                self.scalar_op(ScalarOp::Ne, I64, vec![w, Operand::Int(0)])
            }
            Res::Float => self.rt(RtFn::HookOutF, Ty::F64, vec![]),
            Res::Shaped => {
                let (Some(d), Some(s)) = (dst, shaped) else {
                    return unsupported("a replayed element without its result");
                };
                let n = Operand::Int(d.shape.width() as i128);
                let buf = self.rt(RtFn::Alloc, Ty::Ptr, vec![n.clone()]);
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookOutDyn,
                    args: vec![buf.clone(), s.item.clone(), n],
                });
                let v = self.read(&At::Words(buf.clone(), 0), &d.shape);
                self.free(RtFn::EnvFree, buf);
                self.copy_to(&d.locals.clone(), v);
                return Ok(());
            }
            Res::Str => word(self, Ty::Ptr, 3),
            Res::Bytes => word(self, Ty::Ptr, 11),
            Res::Handler => {
                word(self, I64, 0);
                if let Some(d) = dst {
                    self.copy_to(&d.locals.clone(), vec![h.clone()]);
                }
                return Ok(());
            }
            Res::Fill => {
                let buf = subject.expect("`fill_bytes` has its buffer");
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookFill,
                    args: vec![buf],
                });
                return Ok(());
            }
            Res::Permute => {
                let list = subject.expect("`shuffle` has its list");
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookPermute,
                    args: vec![list],
                });
                return Ok(());
            }
            Res::Zone => {
                let Some(dst) = dst else {
                    return unsupported("a replayed zone without a result");
                };
                let id = word(self, Ty::Ptr, 3);
                let z = self.rt(RtFn::ZoneLookup, I64, vec![id.clone()]);
                self.free(RtFn::StrFree, id);
                self.copy_to(&dst.locals.clone(), vec![z]);
                return Ok(());
            }
            Res::Instant | Res::Mono => {
                let Some(dst) = dst else {
                    return unsupported("a replayed time without a result");
                };
                let kind = if res == Res::Instant { 5 } else { 6 };
                let lo = word(self, I64, kind);
                let hi = self.scalar_op(ScalarOp::Shr, I64, vec![lo.clone(), Operand::Int(63)]);
                self.copy_to(&dst.locals.clone(), vec![hi, lo]);
                return Ok(());
            }
            Res::StrList | Res::StrDict => {
                word(self, Ty::Ptr, if res == Res::StrList { 7 } else { 8 })
            }
            Res::Node => word(self, Ty::Ptr, 15),
            Res::NodeList => word(self, Ty::Ptr, 16),
            Res::Sleep => {
                let Some(dst) = dst else {
                    return unsupported("a replayed sleep without a result");
                };
                word(self, I64, 0);
                let ok = Self::variant_value(&dst.shape, "Ok", vec![Operand::Unit]);
                self.copy_to(&dst.locals.clone(), ok);
                return Ok(());
            }
            Res::FsRead | Res::FsList => {
                let Some(dst) = dst else {
                    return unsupported("a replayed `fs` operation without a result");
                };
                let failed = word(self, I64, 9);
                let failed = self.scalar_op(ScalarOp::Ne, I64, vec![failed, Operand::Int(0)]);
                let (e, o) = self.branch(failed);
                let join = self.block_new();
                self.cur = e;
                let reason = word(self, Ty::Ptr, 10);
                let at = subject.expect("an `fs` operation has its path");
                let empty = self.lit("");
                let at = self.rt(RtFn::Concat, Ty::Ptr, vec![at, empty]);
                let err = Self::variant_value(&dst.shape, "Err", vec![at, reason]);
                self.copy_to(&dst.locals.clone(), err);
                self.goto(join);
                self.cur = o;
                let p = word(self, Ty::Ptr, if res == Res::FsRead { 3 } else { 7 });
                let ok = Self::variant_value(&dst.shape, "Ok", vec![p]);
                self.copy_to(&dst.locals.clone(), ok);
                self.goto(join);
                self.cur = join;
                return Ok(());
            }
            Res::Proc => {
                let Some(dst) = dst else {
                    return unsupported("a replayed `proc.run` without a result");
                };
                let Some((_, _, ok)) = dst.shape.variant("Ok") else {
                    return unsupported("`proc.run` that is not a `Result`");
                };
                let Some(fs) = ok[0].1.fields() else {
                    return unsupported("`proc.run` whose output is not an `Output`");
                };
                let (code, signal) = (fs[0].2.clone(), fs[1].2.clone());
                let failed = word(self, I64, 9);
                let failed = self.scalar_op(ScalarOp::Ne, I64, vec![failed, Operand::Int(0)]);
                let (e, o) = self.branch(failed);
                let join = self.block_new();
                self.cur = e;
                let program = word(self, Ty::Ptr, 26);
                let reason = word(self, I64, 27);
                let message = word(self, Ty::Ptr, 28);
                word(self, I64, 0);
                let err = Self::variant_value(&dst.shape, "Err", vec![program, reason, message]);
                self.copy_to(&dst.locals.clone(), err);
                self.goto(join);
                self.cur = o;
                let mut words = Vec::new();
                for (shape, present, value) in [(&code, 20, 21), (&signal, 22, 23)] {
                    let p = word(self, I64, present);
                    let Some((some, _, _)) = shape.variant("Some") else {
                        return unsupported("an option that has no `Some`");
                    };
                    let Some((none, _, _)) = shape.variant("None") else {
                        return unsupported("an option that has no `None`");
                    };
                    let p = self.scalar_op(ScalarOp::Ne, I64, vec![p, Operand::Int(0)]);
                    let p = self.scalar_op(
                        ScalarOp::CtSelect,
                        I64,
                        vec![p, Operand::Int(some), Operand::Int(none)],
                    );
                    words.push(p);
                    words.push(word(self, I64, value));
                }
                words.push(word(self, Ty::Ptr, 24));
                words.push(word(self, Ty::Ptr, 25));
                word(self, I64, 0);
                let ok = Self::variant_value(&dst.shape, "Ok", words);
                self.copy_to(&dst.locals.clone(), ok);
                self.goto(join);
                self.cur = join;
                return Ok(());
            }
            Res::OptStr | Res::OptSecret => {
                let Some(dst) = dst else {
                    return unsupported("a replayed `str | None` without a result");
                };
                let p = word(self, Ty::Ptr, if res == Res::OptStr { 4 } else { 12 });
                let none = self.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
                let (e, o) = self.branch(none);
                let join = self.block_new();
                self.cur = e;
                let v = Self::variant_value(&dst.shape, "None", Vec::new());
                self.copy_to(&dst.locals, v);
                self.goto(join);
                self.cur = o;
                let v = Self::variant_value(&dst.shape, "Some", vec![p]);
                self.copy_to(&dst.locals, v);
                self.goto(join);
                self.cur = join;
                return Ok(());
            }
        };
        if let Some(d) = dst {
            self.copy_to(&d.locals.clone(), vec![out]);
        }
        Ok(())
    }

    /// The live result to the recorder.
    fn hook_recorded(
        &mut self,
        res: Res,
        dst: Option<&Var>,
        subject: Option<Operand>,
        [h, cap, op]: [Operand; 3],
        shaped: Option<&Shaped>,
    ) -> R<()> {
        let zero = Operand::Int(0);
        let (kind, a, b) = match (res, dst) {
            (Res::Unit, _) => (0, zero.clone(), zero),
            (Res::Int, Some(d)) => (1, Operand::Local(d.locals[0]), zero),
            (Res::Bool, Some(d)) => {
                let one = Operand::Int(1);
                let w = self.scalar_op(
                    ScalarOp::CtSelect,
                    I64,
                    vec![Operand::Local(d.locals[0]), one, zero.clone()],
                );
                (2, w, zero)
            }
            (Res::Float, Some(d)) => {
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookEndF,
                    args: vec![h, cap, op, Operand::Local(d.locals[0])],
                });
                return Ok(());
            }
            (Res::Str, Some(d)) => (3, Operand::Local(d.locals[0]), zero),
            (Res::Shaped, Some(d)) => {
                let s = shaped.expect("a shaped result has its schemas");
                let v = Self::ops(d);
                let buf = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(v.len() as i128)]);
                // The element stays the program's: only the block is freed.
                self.write(&At::Words(buf.clone(), 0), v);
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookEnd,
                    args: vec![h, cap, op, Operand::Int(17), buf.clone(), s.item.clone()],
                });
                self.free(RtFn::EnvFree, buf);
                return Ok(());
            }
            (Res::Bytes, Some(d)) => (11, Operand::Local(d.locals[0]), zero),
            (Res::Fill, _) => (11, subject.expect("`fill_bytes` has its buffer"), zero),
            (Res::Permute, _) => (18, subject.expect("`shuffle` has its list"), zero),
            (Res::Handler, _) => (12, zero.clone(), zero),
            (Res::Zone, Some(d)) => (3, Operand::Local(d.locals[0]), zero),
            (Res::Instant | Res::Mono, Some(d)) => (
                if res == Res::Instant { 5 } else { 6 },
                Operand::Local(d.locals[1]),
                Operand::Local(d.locals[0]),
            ),
            (Res::StrList | Res::StrDict, Some(d)) => (
                if res == Res::StrList { 7 } else { 8 },
                Operand::Local(d.locals[0]),
                zero,
            ),
            (Res::Node, Some(d)) => (15, Operand::Local(d.locals[0]), zero),
            (Res::NodeList, Some(d)) => (16, Operand::Local(d.locals[0]), zero),
            (Res::Sleep, Some(d)) => {
                // A sleep cut short by a deadline has no recorded form: it refuses.
                let (tag, _, _) = d.shape.variant("Ok").expect("a variant of the sum");
                let ok = self.scalar_op(
                    ScalarOp::Eq,
                    I64,
                    vec![Operand::Local(d.locals[0]), Operand::Int(tag)],
                );
                let (y, n) = self.branch(ok);
                let join = self.block_new();
                self.cur = n;
                let why = self.lit("a sleep cut short by a deadline has no recorded form (#1985)");
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookRefuse,
                    args: vec![h.clone(), cap.clone(), op.clone(), why],
                });
                self.goto(join);
                self.cur = y;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookEnd,
                    args: vec![h, cap, op, Operand::Int(0), zero.clone(), zero],
                });
                self.goto(join);
                self.cur = join;
                return Ok(());
            }
            (Res::FsRead | Res::FsList, Some(d)) => {
                let (ok_tag, ok_at, _) = d.shape.variant("Ok").expect("a variant of the sum");
                let (_, err_at, _) = d.shape.variant("Err").expect("a variant of the sum");
                let is_ok = self.scalar_op(
                    ScalarOp::Eq,
                    I64,
                    vec![Operand::Local(d.locals[0]), Operand::Int(ok_tag)],
                );
                let (y, n) = self.branch(is_ok);
                let join = self.block_new();
                let ok_kind = if res == Res::FsRead { 3 } else { 7 };
                self.cur = y;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookEnd,
                    args: vec![
                        h.clone(),
                        cap.clone(),
                        op.clone(),
                        Operand::Int(ok_kind),
                        Operand::Local(d.locals[ok_at]),
                        zero.clone(),
                    ],
                });
                self.goto(join);
                self.cur = n;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookEnd,
                    args: vec![
                        h,
                        cap,
                        op,
                        Operand::Int(9),
                        Operand::Local(d.locals[err_at]),
                        Operand::Local(d.locals[err_at + 1]),
                    ],
                });
                self.goto(join);
                self.cur = join;
                return Ok(());
            }
            (Res::Proc, Some(d)) => {
                let (ok_tag, ok_at, ok) = d.shape.variant("Ok").expect("a variant of the sum");
                let (_, err_at, _) = d.shape.variant("Err").expect("a variant of the sum");
                let Some(fs) = ok[0].1.fields() else {
                    return unsupported("`proc.run` whose output is not an `Output`");
                };
                let (code, signal) = (fs[0].2.clone(), fs[1].2.clone());
                let is_ok = self.scalar_op(
                    ScalarOp::Eq,
                    I64,
                    vec![Operand::Local(d.locals[0]), Operand::Int(ok_tag)],
                );
                let (y, n) = self.branch(is_ok);
                let join = self.block_new();
                let at = |i: usize| Operand::Local(d.locals[ok_at + i]);
                self.cur = y;
                let c = self.is_some_word(&code, at(0))?;
                self.hook_stage(20, c);
                self.hook_stage(21, at(1));
                let g = self.is_some_word(&signal, at(2))?;
                self.hook_stage(22, g);
                self.hook_stage(23, at(3));
                self.hook_stage(24, at(4));
                self.hook_stage(25, at(5));
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookEnd,
                    args: vec![
                        h.clone(),
                        cap.clone(),
                        op.clone(),
                        Operand::Int(14),
                        Operand::Int(1),
                        zero.clone(),
                    ],
                });
                self.goto(join);
                self.cur = n;
                for (kind, i) in [(26, 0), (27, 1), (28, 2)] {
                    self.hook_stage(kind, Operand::Local(d.locals[err_at + i]));
                }
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HookEnd,
                    args: vec![h, cap, op, Operand::Int(14), zero.clone(), zero],
                });
                self.goto(join);
                self.cur = join;
                return Ok(());
            }
            (Res::OptStr | Res::OptSecret, Some(d)) => {
                let (tag, at, _) = d.shape.variant("Some").expect("a variant of the sum");
                let some = self.scalar_op(
                    ScalarOp::Eq,
                    I64,
                    vec![Operand::Local(d.locals[0]), Operand::Int(tag)],
                );
                let some =
                    self.scalar_op(ScalarOp::CtSelect, I64, vec![some, Operand::Int(1), zero]);
                // A secret passes its content, which the runtime's redaction hook hashes.
                (
                    if res == Res::OptSecret { 13 } else { 4 },
                    some,
                    Operand::Local(d.locals[at]),
                )
            }
            _ => return unsupported("a hooked operation without its result"),
        };
        self.emit(Inst::Rt {
            dst: None,
            f: RtFn::HookEnd,
            args: vec![h, cap, op, Operand::Int(kind), a, b],
        });
        Ok(())
    }
}
