use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Names bound in `b` go out of scope at its end.
    pub(super) fn block(&mut self, b: &'m y::Block) -> R<()> {
        let outer = self.names.clone();
        let r = self.block_in(b);
        self.names = outer;
        r
    }

    pub(super) fn block_in(&mut self, b: &'m y::Block) -> R<()> {
        let keys = self.keys.clone();
        self.scan_keys(b);
        let r = self.stmts(b);
        self.keys = keys;
        r
    }

    fn stmts(&mut self, b: &'m y::Block) -> R<()> {
        self.closures.scan(b);
        self.literals.scan(b);
        if !std::mem::take(&mut self.found_stays) {
            self.finds = Default::default();
        }
        let decls: Vec<_> = b
            .stmts
            .iter()
            .filter_map(|s| match &s.kind {
                y::StmtKind::Jp { name, params, body } => Some((name, params, body)),
                _ => None,
            })
            .collect();
        if decls.is_empty() {
            return b.stmts.iter().enumerate().try_for_each(|(i, s)| {
                self.check_return_at(b, i)?;
                self.ends = self.ends_with(&b.stmts[i..]);
                self.stmt(s)
            });
        }
        let cont = self.local(I64);
        let mut jps = Vec::new();
        let mut jp_vars = Vec::new();
        for (name, params, ..) in &decls {
            let mut ls = Vec::new();
            let mut shapes = Vec::new();
            let mut vs = Vec::new();
            for p in params.iter() {
                let y::Param::Value { name, ty, .. } = p else {
                    return unsupported("a capability join-point parameter");
                };
                let v = self.var(self.shape(ty)?);
                ls.extend(&v.locals);
                shapes.push(v.shape.clone());
                vs.push((name.clone(), v));
            }
            jps.push(((*name).clone(), self.block_new(), ls, shapes));
            jp_vars.push(vs);
        }
        self.scopes.push(Scope::Jps {
            jps: jps.clone(),
            cont,
            at: None,
            used: Vec::new(),
        });
        let mut resume = Vec::new();
        // A join point's body sees the names declared before it, and its parameters.
        let mut seen = Vec::new();
        for (i, s) in b.stmts.iter().enumerate() {
            if matches!(s.kind, y::StmtKind::Jp { .. }) {
                seen.push(self.names.clone());
                continue;
            }
            if let Some(Scope::Jps { at, .. }) = self.scopes.last_mut() {
                *at = Some(resume.len() as i128);
            }
            self.check_return_at(b, i)?;
            self.ends = self.ends_with(&b.stmts[i..]);
            self.stmt(s)?;
            // A jump may come in here from elsewhere.
            self.finds = Default::default();
            let next = self.block_new();
            self.goto(next);
            resume.push(next);
        }
        let after = self.cur;
        let after_names = self.names.clone();
        // Only a statement that jumps resumes through the switch; the others' targets would let the
        // validator see paths no jump takes. A jump records its statement, wherever its block was
        // made (a jump at the top of a `par` branch is in the branch's entry block, #3406).
        let used = match self.scopes.last_mut() {
            Some(Scope::Jps { at, used, .. }) => {
                *at = None;
                used.clone()
            }
            _ => Vec::new(),
        };
        let dead = self.block_new();
        let resume: Vec<BlockId> = resume
            .iter()
            .enumerate()
            .map(|(i, r)| {
                if used.contains(&(i as i128)) {
                    *r
                } else {
                    dead
                }
            })
            .collect();
        // What a join point's body binds stays named after the block: a `par` branch's bodies
        // (`bindings::branch_jps`) bind for the branch, so its results and the drops `yan-opt`
        // puts after the `par` read them. Nothing reads another body's names there (`yan-check`
        // scopes them to the body), and `unshadow` has made each name in scope distinct, so a
        // name the block's statements bind wins (#3406).
        let mut kept = Vec::new();
        let jps_in = decls.iter().zip(&jps).zip(jp_vars).zip(seen);
        for ((((_, _, body), (_, start, ..)), vs), names) in jps_in {
            self.cur = *start;
            let before = names.clone();
            self.names = names;
            self.names.extend(vs);
            self.block_in(body)?;
            kept.extend(
                (self.names.iter())
                    .filter(|(n, _)| !before.contains_key(*n))
                    .map(|(n, v)| (n.clone(), v.clone())),
            );
            self.switch(cont, resume.clone());
        }
        self.scopes.pop();
        self.cur = after;
        self.names = after_names;
        for (n, v) in kept {
            self.names.entry(n).or_insert(v);
        }
        Ok(())
    }

    /// `become f(..)` of a local function value: an indirect tail call, whose results must be
    /// this function's.
    fn become_closure(&mut self, c: &y::Call, name: &str) -> R<()> {
        let Some(call::ClosureCall {
            code,
            args,
            params,
            ret,
        }) = self.closure_call(c)?
        else {
            return unsupported(format!("`become` of `{name}`"));
        };
        if !self.inout.is_empty() {
            return unsupported("`become` with `inout` parameters");
        }
        if ret != self.sig(self.me as FuncId).ret {
            return unsupported("`become` across failure types");
        }
        let ret = ret.tys();
        if !self.cost_tokens.is_empty() {
            // The callee's work counts against this frame's bounds, so the frame stays.
            let dst: Vec<Local> = ret.iter().map(|t| self.local(*t)).collect();
            self.emit(Inst::CallIndirect {
                dst: dst.clone(),
                code,
                args,
                params,
                ret,
            });
            self.ret(dst.into_iter().map(Operand::Local).collect());
            return Ok(());
        }
        if self.costing {
            self.count(0);
        }
        self.end(Term::TailCallIndirect {
            code,
            args,
            params,
            ret,
        });
        Ok(())
    }

    pub(super) fn jump(&mut self, name: &str, args: &[y::Atom]) -> R<()> {
        let mut open = 0;
        let mut found = None;
        for (k, s) in self.scopes.iter().enumerate().rev() {
            match s {
                Scope::Jps { jps, cont, at, .. } => {
                    if let Some((_, b, ps, ss)) = jps.iter().find(|(n, ..)| n == name) {
                        found = Some((k, *b, ps.clone(), ss.clone(), *cont, *at));
                        break;
                    }
                }
                Scope::Deadline => open += 1,
                Scope::Loop { .. } | Scope::Held(..) | Scope::Handler(_) | Scope::Heap => {}
            }
        }
        let Some((k, target, params, shapes, cont, at)) = found else {
            return unsupported(format!("jump to `{name}`"));
        };
        let mut vals = Vec::new();
        for (a, s) in args.iter().zip(&shapes) {
            vals.extend(self.atom(a, s)?);
        }
        // Through temporaries, so `jump k(b, a)` reads before it writes.
        let temps: Vec<Local> = vals
            .into_iter()
            .zip(&params)
            .map(|(src, p)| {
                let t = self.local(self.locals[*p as usize]);
                self.emit(Inst::Copy { dst: t, src });
                t
            })
            .collect();
        for (p, t) in params.iter().zip(temps) {
            self.emit(Inst::Copy {
                dst: *p,
                src: Operand::Local(t),
            });
        }
        if let Some(at) = at {
            self.emit(Inst::Copy {
                dst: cont,
                src: Operand::Int(at),
            });
            if let Some(Scope::Jps { used, .. }) = self.scopes.get_mut(k) {
                used.push(at);
            }
        }
        self.drop_held(k + 1);
        for _ in 0..open {
            self.end_deadline();
        }
        self.end(Term::Jump(target));
        Ok(())
    }

    pub(super) fn leave(&mut self, label: &str, brk: bool) -> R<()> {
        let open = self
            .scopes
            .iter()
            .rev()
            .take_while(|s| !matches!(s, Scope::Loop { label: l, .. } if l == label))
            .filter(|s| matches!(s, Scope::Deadline))
            .count();
        let to = self
            .scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(k, s)| match s {
                Scope::Loop {
                    label: l,
                    head,
                    exit,
                } if l == label => Some((k, if brk { *exit } else { *head })),
                _ => None,
            });
        match to {
            Some((k, b)) => {
                self.drop_held(k + 1);
                for _ in 0..open {
                    self.end_deadline();
                }
                if !brk {
                    self.back_edge();
                }
                self.end(Term::Jump(b));
                Ok(())
            }
            None => unsupported(format!("loop label `{label}`")),
        }
    }

    pub(super) fn stmt(&mut self, s: &'m y::Stmt) -> R<()> {
        if let y::StmtKind::With { name, .. } = &s.kind
            && !self.caps.contains_key(name)
        {
            self.caps.insert(
                name.clone(),
                y::Named {
                    path: vec![yan_core::facts::capability_type(name)],
                    args: vec![],
                },
            );
            let result = self.stmt_inner(s);
            self.caps.remove(name);
            result
        } else {
            self.stmt_inner(s)
        }
    }

    fn stmt_inner(&mut self, s: &'m y::Stmt) -> R<()> {
        self.thaw(&s.kind);
        super::refusal::at(self.lower_stmt(s), super::refusal::stmt_span(s))?;
        self.keep_finds(s);
        // A terminator leaves the block; nothing after it reads what it moved. A drop marks
        // where its glue runs, which a branch may defer to the exit (`drop_owned`).
        if yan_check::flagged_drop(&s.kind, &self.flags).is_none()
            && !matches!(
                s.kind,
                y::StmtKind::Drop(_)
                    | y::StmtKind::Ret(_)
                    | y::StmtKind::Fail(_)
                    | y::StmtKind::Yield(_)
                    | y::StmtKind::Break { .. }
                    | y::StmtKind::Jump { .. }
                    | y::StmtKind::Become(_)
                    | y::StmtKind::Reuse { .. }
            )
        {
            self.mark_moves(&s.kind);
        }
        Ok(())
    }

    fn lower_stmt(&mut self, s: &'m y::Stmt) -> R<()> {
        use y::StmtKind as K;
        self.line = s.span.line;
        if let Some(d) = yan_check::flagged_drop(&s.kind, &self.flags) {
            return self.drop_stmt(d, None);
        }
        if !matches!(s.kind, K::Drop(_) | K::Ret(_) | K::Fail(_)) {
            self.flush_deferred();
        }
        match &s.kind {
            K::Let {
                mutable,
                pat,
                ty,
                rhs,
                ..
            } => {
                if let y::Pat::Bind(n) = pat {
                    self.closures.note(n, *mutable, rhs);
                }
                if let y::Pat::Bind(n) = pat
                    && (self.pipe_let(n, ty, rhs)? || self.lazy_let(n, ty, rhs)?)
                {
                    return Ok(());
                }
                self.literals.at(s);
                if self.part_let(s)? {
                    return Ok(());
                }
                let shape = self.shape(ty)?;
                let v = match (pat, rhs) {
                    (y::Pat::Bind(n), y::Rhs::Copy(p)) if self.lends(n, ty) => {
                        self.atom(&y::Atom::Name(p.root.clone(), p.root_span), &shape)?
                    }
                    _ => self.value(rhs, &shape)?,
                };
                match pat {
                    y::Pat::Bind(n) => {
                        self.bind_view(n, rhs, &shape);
                        self.tys.insert(n.clone(), ty);
                        self.owns(n, rhs);
                        match comparison(rhs) {
                            Some((sides, call)) => {
                                self.cmps.insert(n.clone(), (sides, Self::cmp_type(call)))
                            }
                            None => self.cmps.remove(n),
                        };
                        match rhs {
                            y::Rhs::Proj(p) if !p.projs.is_empty() => {
                                self.projected.insert(n.clone(), p.clone())
                            }
                            _ => self.projected.remove(n),
                        };
                        let var = self.var(shape);
                        self.copy_to(&var.locals.clone(), v);
                        self.share(n, &var);
                        match self.round_ctor(rhs).filter(|_| !*mutable) {
                            Some(tag) => self.rounds.insert(n.clone(), (var.locals[0], tag)),
                            None => self.rounds.remove(n),
                        };
                        self.names.insert(n.clone(), var);
                        self.bind_let(n, *mutable);
                    }
                    y::Pat::Wild => {}
                    p => {
                        let fail = self.block_new();
                        self.pat(p, &v, &shape, fail)?;
                        let ok = self.cur;
                        self.cur = fail;
                        self.finish(Term::Panic("unreachable"));
                        self.cur = ok;
                    }
                }
                Ok(())
            }
            K::Assign {
                place, moved, rhs, ..
            } => {
                if let Some((y::Proj::Index(i), init)) = place.projs.split_last() {
                    let outer = y::Place {
                        projs: init.to_vec(),
                        ..place.clone()
                    };
                    let (at, shape) = self.place(&outer)?;
                    if shape == Shape::ByteArray {
                        let b = self.read(&at, &shape).remove(0);
                        let i = self.scalar1(i)?;
                        let v = self.value(
                            rhs,
                            &Shape::Scalar(Ty::Int(IntTy {
                                bits: 8,
                                signed: false,
                            })),
                        )?;
                        self.emit(Inst::Rt {
                            dst: None,
                            f: RtFn::BytesSet,
                            args: vec![b, i, v[0].clone()],
                        });
                        return Ok(());
                    }
                }
                let (at, shape) = self.place_to_write(place)?;
                let v = self.value(rhs, &shape)?;
                // A field or element holds a value until it is overwritten, but for the parts
                // `moved` names, so the old value is dropped after the new one is built.
                let writes_back = matches!(rhs, y::Rhs::Proj(p)
                    if p.projs.is_empty() && self.projected.get(&p.root) == Some(place));
                if !place.projs.is_empty() && !writes_back {
                    let path = place.projs.iter().filter_map(|p| match p {
                        y::Proj::Field(f, _) => Some(f),
                        y::Proj::Index(_) | y::Proj::Entry(..) => None,
                    });
                    let moved = path.fold(moved.clone(), |ps, f| values::under(&ps, f));
                    self.drop_at(&at, &shape, moved);
                }
                self.write(&at, v);
                Ok(())
            }
            K::If { cond, then, els } => {
                let cond = self.scalar1(cond)?;
                let (t, e) = self.branch(cond);
                let join = self.block_new();
                self.cur = t;
                let before = self.finds.clone();
                self.found_stays = true;
                self.block(then)?;
                let then = std::mem::replace(&mut self.finds, before);
                self.goto(join);
                self.cur = e;
                if let Some(els) = els {
                    self.found_stays = true;
                    self.block(els)?;
                }
                self.finds = then.or(&self.finds);
                self.goto(join);
                Ok(())
            }
            K::Match { scrutinee, arms } => {
                let (v, shape) = self.atom_any(scrutinee)?;
                let rows = arms
                    .iter()
                    .enumerate()
                    .map(|(arm, (p, _))| Row {
                        pats: vec![p],
                        arm,
                        binds: Vec::new(),
                    })
                    .collect();
                let mut leaves = vec![Vec::new(); arms.len()];
                self.tree(&v, vec![Occ { at: 0, shape }], rows, &mut leaves)?;
                let join = self.block_new();
                for ((p, body), l) in arms.iter().zip(leaves) {
                    let bound = self.bind_arm_views(scrutinee, p);
                    self.arm(l, body, join)?;
                    for n in bound {
                        self.views.remove(&n);
                    }
                }
                self.cur = join;
                Ok(())
            }
            K::Loop {
                label,
                invariants,
                decreases,
                body,
            } => {
                let (head, exit) = (self.block_new(), self.block_new());
                self.goto(head);
                let measure = self.loop_head(s, invariants, decreases)?;
                // With a `decreases`, `continue` and the end of the body reach the measure check
                // before the edge back.
                let latch = match measure {
                    Some(_) => self.block_new(),
                    None => head,
                };
                self.scopes.push(Scope::Loop {
                    label: label.clone(),
                    head: latch,
                    exit,
                });
                self.block(body)?;
                self.scopes.pop();
                self.back_edge();
                self.goto(latch);
                if let Some(m) = measure {
                    self.loop_latch(decreases, m)?;
                    self.goto(head);
                }
                self.cur = exit;
                Ok(())
            }
            K::Break { value: Some(_), .. } => unsupported("`break` with a value"),
            K::Break { label, value: None } => self.leave(label, true),
            K::Continue { label } => self.leave(label, false),
            K::Jp { .. } => unreachable!("handled by `block`"),
            K::Jump { name, args } => self.jump(name, args),
            K::Ret(a) => {
                let sig = &self.sig(self.me as FuncId);
                let (ok, ret, fails) = (sig.ok.clone(), sig.ret.clone(), sig.fails);
                let v = self.atom(a, &ok)?;
                self.bind_out(&v, &ok);
                let v = if fails {
                    Self::variant_value(&ret, "Ok", v)
                } else {
                    v
                };
                self.unwind(&[], None);
                self.ret(v);
                Ok(())
            }
            K::Fail(a) => {
                let ret = self.sig(self.me as FuncId).ret.clone();
                let Some((_, _, fs)) = ret.variant("Err") else {
                    return unsupported("`fail` outside a failing function");
                };
                let e = fs[0].1.clone();
                let mut v = match a {
                    y::Atom::Name(n, _) if !self.names.contains_key(n) => {
                        // Of a union, the one member that has the variant.
                        let member = match &e {
                            Shape::Sum(u, vs) if u == "Union" => {
                                let mut of = vs.iter().map(|(_, fs)| &fs[0].1);
                                let mut of = of.by_ref().filter(|s| s.variant(n).is_some());
                                of.next().filter(|_| of.next().is_none())
                            }
                            _ => None,
                        };
                        match member.cloned() {
                            Some(s) => {
                                let v = self.atom(a, &s)?;
                                self.widen_err(v, &s, &e)?
                            }
                            None => self.atom(a, &e)?,
                        }
                    }
                    _ => {
                        let (v, s) = self.atom_any(a)?;
                        self.widen_err(v, &s, &e)?
                    }
                };
                if self.shields > 0 {
                    v = self.shield_failure(&e, v);
                }
                self.unwind(&[], Some((&e, &v)));
                self.ret(Self::variant_value(&ret, "Err", v));
                Ok(())
            }
            K::Become(c) => {
                if !self.ensures.is_empty() {
                    return unsupported("`become` in a function with `ensures`");
                }
                if self.sup_depth.is_some() {
                    return unsupported("`become` in a function with `with supervisor`");
                }
                if self.deadline_depth.is_some() {
                    return unsupported("`become` in a function with `with deadline`");
                }
                let name = c.path.join(".");
                let Some(func) = self.callee(c)? else {
                    return self.become_closure(c, &name);
                };
                if !self.inout.is_empty() || !self.sig(func).inout().is_empty() {
                    return unsupported("`become` with `inout` parameters");
                }
                if self.sig(func).ret != self.sig(self.me as FuncId).ret {
                    return unsupported("`become` across failure types");
                }
                self.call_measure(func, c)?;
                let (args, _) = self.user_args(func, c)?;
                if !self.cost_tokens.is_empty() {
                    // The callee's work counts against this frame's bounds, so the frame stays.
                    let dst: Vec<Local> = self
                        .sig(func)
                        .ret
                        .tys()
                        .into_iter()
                        .map(|t| self.local(t))
                        .collect();
                    self.emit(Inst::Call {
                        dst: dst.clone(),
                        func,
                        args,
                    });
                    self.ret(dst.into_iter().map(Operand::Local).collect());
                    return Ok(());
                }
                if self.costing {
                    self.count(0);
                }
                self.end(Term::TailCall { func, args });
                Ok(())
            }
            // Names bound in a `par` child are read after the block.
            // Branches as tasks that switch at blocking channel operations (RFC 0043).
            K::Par {
                concurrent: true,
                blocks,
            } if blocks.len() > 1 => {
                let tasks: Vec<BlockId> = blocks.iter().map(|_| self.block_new()).collect();
                let join = self.block_new();
                let taken = self.take_rands();
                self.finish(Term::Par {
                    tasks: tasks.clone(),
                    join,
                });
                for (k, (b, t)) in blocks.iter().zip(tasks).enumerate() {
                    self.cur = t;
                    self.enter_frame(false);
                    let saved = self.split_rands(&taken, k);
                    self.par_arm(b)?;
                    self.restore_rands(saved);
                    self.flush_deferred();
                    self.leave_frame();
                    self.finish(Term::TaskEnd);
                }
                self.cur = join;
                self.joined();
                Ok(())
            }
            // Each arm and the join start a block of their own, so `pool` finds the arms
            // (the shape `pool::arms` reads).
            K::Par { blocks, .. } => {
                let taken = self.take_rands();
                self.emit(Inst::Arm(ArmEvent::Fork));
                let entries: Vec<BlockId> = blocks.iter().map(|_| self.block_new()).collect();
                let join = self.block_new();
                self.finish(Term::Jump(entries.first().copied().unwrap_or(join)));
                for (k, b) in blocks.iter().enumerate() {
                    self.cur = entries[k];
                    self.emit(Inst::Arm(ArmEvent::Enter(k as u32)));
                    if k > 0 && self.alters(b) {
                        self.emit(Inst::Arm(ArmEvent::Alters));
                    }
                    self.enter_frame(true);
                    let saved = self.split_rands(&taken, k);
                    self.par_arm(b)?;
                    self.restore_rands(saved);
                    self.flush_deferred();
                    self.leave_frame();
                    self.emit(Inst::Arm(ArmEvent::Exit));
                    self.finish(Term::Jump(entries.get(k + 1).copied().unwrap_or(join)));
                }
                self.cur = join;
                self.emit(Inst::Arm(ArmEvent::Join));
                self.joined();
                Ok(())
            }
            K::Assert(e) => self.assert_stmt(e, s.span.unlinked().line),
            K::Unreachable => {
                self.end(Term::Panic("unreachable"));
                Ok(())
            }
            K::Unsafe(b) => self.block(b),
            K::Drop(d) if self.keys.parts.contains_key(&d.name) => Ok(()),
            K::Drop(d) => self.drop_stmt(d, self.types.known.get(&std::ptr::from_ref(s))),
            K::Rhs(y::Rhs::Call(c)) => self.call(c, None),
            K::Rhs(r @ y::Rhs::Propagate { .. }) => {
                self.value(r, &Shape::Scalar(Ty::Unit))?;
                Ok(())
            }
            K::Rhs(_) => Ok(()),
            K::Yield(_) => unsupported("generators"),
            K::With {
                name,
                handler,
                body,
                ..
            } if name == "supervisor" => self.with_supervisor(handler, body),
            K::With {
                name,
                handler,
                body,
                ..
            } if name == "cluster" => self.with_cluster(handler, body),
            K::With {
                name,
                handler,
                body,
                ..
            } if name == "rand"
                || name == "fs"
                || name == "log"
                || name == "metrics"
                || name == "env"
                || name == "io"
                || name == "time"
                || name == "crypto_rand"
                || name == "fault" =>
            {
                self.with_rand(name, handler, body)
            }
            // The handler is the `fake_proc` dict, which `with` consumes when the elaborator
            // made it for this statement; an exit through the body drops it too (`exits.rs`).
            K::With {
                name,
                handler,
                body,
                ..
            } if name == "proc" => {
                let temp = matches!(handler, y::Atom::Name(n, _) if n.starts_with('_'));
                if !temp {
                    return self.with_rand(name, handler, body);
                }
                let (v, s) = self.atom_any(handler)?;
                self.scopes.push(Scope::Held(v.clone(), s.clone()));
                let r = self.with_rand(name, handler, body);
                self.scopes.pop();
                r?;
                self.glue(&s, &v);
                Ok(())
            }
            K::With {
                name,
                handler,
                body,
                ..
            } if name == "alloc" => self.with_alloc(handler, body),
            // The scheduler `pct` built is already installed.
            K::With { name, body, .. } if name == "sched" => self.block(body),
            K::With {
                name,
                handler,
                body,
                ..
            } if self.user_cap(name) => self.with_rand(name, handler, body),
            K::With { .. } => unsupported("`with`"),
            K::Deadline { at, body, shield } => self.with_deadline(at, body, *shield),
            K::ComptimeFor { .. } | K::ComptimeIf { .. } => unsupported("a comptime statement"),
            K::Asm { .. } => unsupported("`asm`"),
            K::Reuse { name, ctor } => {
                let variant = self.types.known.get(&std::ptr::from_ref(s));
                let gone = yan_check::own::consumption(&s.kind, &self.views);
                self.reuse(name, ctor, variant, gone)
            }
        }
    }
}
