use super::*;

/// `Addr`, a `core.ptr` function's address and its callback's: the target's address-width
/// integer (3.2), as the elaborator spells every `Addr` (`ty::builtin`).
fn addr() -> Ty {
    Ty::Fixed(yan_core::target::Target::current().addr_word())
}

/// The functions that expose provenance (6.6), legal only in ffi modules.
pub(super) fn exposes(f: &str) -> bool {
    matches!(f, "expose_provenance" | "with_exposed_provenance")
}

impl Lower<'_, '_, '_> {
    /// `ptr.f(...)` or `ptr.f[T](...)` (6.6); `T` comes from the explicit argument, the pointer
    /// argument or the expected type.
    pub(super) fn ptr_call(
        &mut self,
        f: &str,
        explicit: Option<&j::Expr>,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        if !self.cx.ffi {
            self.err("E419", at, yan_diag::message("E419", &[("f", f)]));
            return Ok(err);
        }
        // The process's heap is `core.mem.Global`'s alone (R1286), so no other code has its name.
        let of = self.g.self_ty.borrow().as_ref().map(Ty::to_string);
        let global = of.is_some_and(|t| t == "Global" && self.cx.links.is_std(&t));
        // As the word that every section claims is `std.embedded.ProcessSection`'s.
        if f == "section_word"
            && (self.g.self_ty.borrow().as_ref().map(Ty::to_string))
                .is_some_and(|t| t == "ProcessSection" && self.cx.links.is_std(&t))
        {
            return self.heap_call(f, args, at);
        }
        let copies = f == "heap_copy" && self.item == "mem.copy_block";
        if f.starts_with("heap_") && global || copies && self.cx.links.is_std(&self.item) {
            return self.heap_call(f, args, at);
        }
        // As the room of a list is `core.mem.try_reserve`'s.
        if f == "heap_room" && self.item == "mem.try_reserve" && self.cx.links.is_std(&self.item) {
            let mut out = Vec::new();
            let mut elem = Vec::new();
            for a in args {
                match &a.kind {
                    j::ArgKind::Ref(e) => {
                        let (p, t) = self.place(e)?;
                        if let Ty::List(t) = t {
                            elem.push(t.targ());
                        }
                        let xs = Atom::Name(p.root, p.root_span);
                        out.push(Arg::Value(Conv::Inout, xs, e.span));
                    }
                    j::ArgKind::Expr(e) | j::ArgKind::Become(e) => {
                        out.push(let_arg(self.atom(e, Some(&Ty::Int))?.0));
                    }
                }
            }
            let c = call("std.ptr.heap_room", elem, out, at);
            return Ok((Rhs::Call(c), Ty::Bool, None));
        }
        let arity = match f {
            "dangling" => 0,
            "with_addr" | "map_addr" => 2,
            "addr" | "without_provenance" | "expose_provenance" | "with_exposed_provenance" => 1,
            _ => {
                self.err(
                    "E203",
                    at,
                    yan_diag::message("E203.ptr_function", &[("f", f)]),
                );
                return Ok(err);
            }
        };
        let Some(xs) = self.positional(args, arity, f, at)? else {
            return Ok(err);
        };
        let mut t = match explicit {
            Some(e) => Some(self.ptr_pointee(e)?),
            None => match want {
                Some(Ty::Foreign("Ptr", ts)) => ts.first().cloned(),
                _ => None,
            },
        };
        let mut out = Vec::new();
        for (i, x) in xs.iter().enumerate() {
            let pointer = i == 0 && !matches!(f, "without_provenance" | "with_exposed_provenance");
            let (a, at_) = if pointer {
                let (a, got) = self.atom(x, None)?;
                match &got {
                    Ty::Err => return Ok(err),
                    Ty::Foreign("Ptr", ts) => {
                        let found = ts.first().cloned();
                        if let Some(want) = &t
                            && t != found
                        {
                            self.err(
                                "E201",
                                x.span,
                                yan_diag::message(
                                    "E201.ptr_takes_ptr",
                                    &[("f", f), ("want", &want.to_string())],
                                ),
                            );
                            return Ok(err);
                        }
                        t = found;
                    }
                    _ => {
                        self.err(
                            "E201",
                            x.span,
                            yan_diag::message(
                                "E201.ptr_takes_ptr_2",
                                &[("f", f), ("got", &got.to_string())],
                            ),
                        );
                        return Ok(err);
                    }
                }
                (a, got)
            } else if f == "map_addr" {
                let want = Ty::Fn(
                    crate::ty::FnKind::default(),
                    vec![addr()],
                    Box::new(addr()),
                    None,
                    None,
                );
                let (a, got) = self.atom(x, Some(&want))?;
                self.expect(&got, &want, x.span);
                (a, got)
            } else {
                let (a, got) = self.atom(x, Some(&addr()))?;
                self.expect(&got, &addr(), x.span);
                (a, got)
            };
            let _ = at_;
            out.push(let_arg(a));
        }
        let Some(t) = t else {
            self.err("E205", at, yan_diag::message("E205", &[("f", f)]));
            return Ok(err);
        };
        let rt = match f {
            "addr" | "expose_provenance" => addr(),
            _ => Ty::Foreign("Ptr", vec![t.clone()]),
        };
        let c = call(&format!("std.ptr.{f}"), vec![t.targ()], out, at);
        Ok((Rhs::Call(c), rt, None))
    }

    /// `ptr.heap_alloc`, `ptr.heap_remap`, `ptr.heap_free`, `ptr.heap_copy` and `ptr.section_word`, which only std's
    /// own code calls.
    fn heap_call(&mut self, f: &str, args: &[j::Arg], at: Span) -> R<(Rhs, Ty, Option<Ty>)> {
        let block = Ty::Foreign("Ptr", vec![Ty::Fixed("u8")]);
        if f == "section_word" {
            let word = Ty::Foreign("Ptr", vec![Ty::Fixed("u32")]);
            let c = call("std.ptr.section_word", vec![], vec![], at);
            return Ok((Rhs::Call(c), word, None));
        }
        let (takes, ret) = match f {
            "heap_alloc" => (2, Ty::Option(Box::new(block.clone()))),
            "heap_remap" => (4, Ty::Option(Box::new(block.clone()))),
            _ => (3, Ty::Unit),
        };
        let xs = self
            .positional(args, takes, f, at)?
            .expect("std's own call");
        let mut out = Vec::new();
        for (i, x) in xs.iter().enumerate() {
            let want = if i == 0 && takes > 2 || f == "heap_copy" && i == 1 {
                &block
            } else {
                &Ty::Int
            };
            out.push(let_arg(self.atom(x, Some(want))?.0));
        }
        Ok((
            Rhs::Call(call(&format!("std.ptr.{f}"), vec![], out, at)),
            ret,
            None,
        ))
    }

    pub(super) fn ptr_pointee(&mut self, e: &j::Expr) -> R<Ty> {
        match self.type_expr(e) {
            Some(t) => self.g.ty(&t, self.cx, e.span),
            None => unsupported(yan_diag::message("E017.ptr_type_argument", &[])),
        }
    }

    /// Whether `n` is the constructor of `RawCell` or of `Uninit` here.
    pub(super) fn names_storage(&self, n: &str) -> bool {
        matches!(n, "RawCell" | "Uninit") && self.cx.ffi && !self.value_bound(n)
    }

    /// `RawCell(v)` (6.3) or `Uninit[T]()` (3.5), each with its type written or wanted.
    pub(super) fn storage(
        &mut self,
        n: &str,
        explicit: Option<&j::Expr>,
        args: &[j::Arg],
        at: Span,
        want: Option<&Ty>,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        let (n, module) = match n {
            "RawCell" => ("RawCell", "raw_cell"),
            _ => ("Uninit", "uninit"),
        };
        let arity = usize::from(n == "RawCell");
        let Some(xs) = self.positional(args, arity, n, at)? else {
            return Ok(err);
        };
        let mut t = match (explicit, want) {
            (Some(e), _) => Some(self.ptr_pointee(e)?),
            (None, Some(Ty::Foreign(m, ts))) if *m == n => ts.first().cloned(),
            _ => None,
        };
        let mut out = Vec::new();
        if let [x] = xs.as_slice() {
            let (v, got) = self.atom(x, t.as_ref())?;
            match &t {
                Some(t) => self.expect(&got, t, x.span),
                None => t = Some(got),
            }
            out.push(sink_arg(v));
        }
        let Some(t) = t else {
            self.err("E205", at, yan_diag::message("E205", &[("f", n)]));
            return Ok(err);
        };
        let c = call(&format!("std.{module}.{n}"), vec![t.targ()], out, at);
        Ok((Rhs::Call(c), Ty::Foreign(n, vec![t]), None))
    }

    /// `Ptr.of(&place)`: the address of a local, with its provenance (6.6).
    pub(super) fn ptr_of(&mut self, args: &[j::Arg], at: Span) -> R<(Rhs, Ty, Option<Ty>)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        if !self.cx.ffi {
            self.err("E419", at, yan_diag::message("E419.ptr_belongs_ffi", &[]));
            return Ok(err);
        }
        let [
            j::Arg {
                kind: j::ArgKind::Ref(e),
                ..
            },
        ] = args
        else {
            self.err("E202", at, yan_diag::message("E202.ptr_takes_one", &[]));
            return Ok(err);
        };
        let j::ExprKind::Name(n) = &e.kind else {
            return unsupported(yan_diag::message("E017.ptr_field_element", &[]));
        };
        let Some(t) = self.locals.get(n).map(|l| l.ty.clone()) else {
            self.err(
                "E200",
                e.span,
                yan_diag::message("E200.local_variable", &[("n", n)]),
            );
            return Ok(err);
        };
        let c = call(
            "std.ptr.of",
            vec![t.targ()],
            vec![Arg::Value(
                Conv::Inout,
                Atom::Name(n.clone(), e.span),
                e.span,
            )],
            at,
        );
        Ok((Rhs::Call(c), Ty::Foreign("Ptr", vec![t]), None))
    }

    /// The `abort` handler that the manifest names (17.1, R1617), a function of two `str`s.
    pub(super) fn abort_handler(&mut self, args: &[j::Arg], at: Span) -> R<(Rhs, Ty, Option<Ty>)> {
        let want = Ty::Fn(
            crate::ty::FnKind::default(),
            vec![Ty::Str, Ty::Str],
            Box::new(Ty::Unit),
            None,
            None,
        );
        let [
            j::Arg {
                kind: j::ArgKind::Expr(e),
                ..
            },
        ] = args
        else {
            unreachable!("`desugar::bind_abort` writes one argument")
        };
        let (a, got) = self.atom(e, Some(&want))?;
        self.expect(&got, &want, at);
        let c = call(crate::desugar::ABORT, vec![], vec![let_arg(a)], at);
        Ok((Rhs::Call(c), Ty::Unit, None))
    }

    /// `p.cast[U]()`: the same address and provenance, read as a `U`.
    pub(super) fn ptr_cast(
        &mut self,
        recv: &j::Expr,
        to: &j::Expr,
        args: &[j::Arg],
        at: Span,
    ) -> R<(Rhs, Ty, Option<Ty>)> {
        let err = (Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err, None);
        if !args.is_empty() {
            self.err(
                "E202",
                at,
                yan_diag::message("E202.cast_takes_arguments", &[]),
            );
            return Ok(err);
        }
        let (a, got) = self.atom(recv, None)?;
        let Ty::Foreign("Ptr", ts) = &got else {
            if got != Ty::Err {
                self.err(
                    "E201",
                    recv.span,
                    yan_diag::message("E201.cast_takes_ptr", &[("got", &got.to_string())]),
                );
            }
            return Ok(err);
        };
        let from = ts[0].clone();
        let u = self.ptr_pointee(to)?;
        let c = call(
            "std.ptr.cast",
            vec![from.targ(), u.targ()],
            vec![let_arg(a)],
            at,
        );
        Ok((Rhs::Call(c), Ty::Foreign("Ptr", vec![u]), None))
    }
}
