//! `s[a:b]` and `s[i]` of a `str` (3.3, R1412, RFC 0175 D3 and D4). `StrIndex` ends slice
//! exactly by byte offset and are checked at run time; `int` ends count chars and clamp (N50, E504
//! under `--strict`). `find`'s sentinel tests under the lenient reader (RFC 0175 D7, N62).

use super::*;

fn str_index() -> Ty {
    Ty::Coll("StrIndex", Vec::new())
}

impl Lower<'_, '_, '_> {
    /// `e` as a `str` index or slice end, typed against `want` unless it is a fallback whose value
    /// is a `StrIndex`, as `s.find(x) else s.end()`, which keeps its type. The fallback is typed
    /// by its subject as it lowers, so the subject lowers once and nested fallbacks stay linear.
    fn str_operand(&mut self, e: &j::Expr, want: &Ty) -> R<(Atom, Ty)> {
        let j::ExprKind::Fallback(x, fb) = &e.kind else {
            return self.atom(e, Some(want));
        };
        let mut exact = false;
        let (r, t) = self
            .fallback_by(x, fb, e.span, |ok| {
                exact = *ok == str_index();
                (!exact).then(|| want.clone())
            })
            .map_err(|u| u.at(e.span))?;
        self.atom_of(r, t, (!exact).then_some(want), e.span)
    }

    /// The index `e` of a `str`: a conditional arm by arm (`str_key_cond`); anything else as
    /// `str_operand` types it against `want`, `int` unless an earlier arm was a `StrIndex`, so a
    /// generic call takes its type from it.
    fn str_key(&mut self, e: &j::Expr, want: &Ty) -> R<(Atom, Ty)> {
        if let j::ExprKind::Cond { then, cond, els } = &e.kind {
            return self.str_key_cond(cond, then, els, want, e.span);
        }
        self.str_operand(e, want)
    }

    /// `a if c else b` as a `str` index: its first arm typed as `str_key` types it against `want`,
    /// so two `StrIndex` arms stay one (#3305) and any other first arm makes both `int`.
    fn str_key_cond(
        &mut self,
        cond: &j::Expr,
        then: &j::Expr,
        els: &j::Expr,
        want: &Ty,
        at: Span,
    ) -> R<(Atom, Ty)> {
        let c = self.cond(cond)?;
        let (yes, no) = (self.narrowings(cond, true), self.narrowings(cond, false));
        self.join(at, |l, k| {
            let (mut exact, mut bad) = (false, false);
            let tb = l.block_with(|l| {
                for (n, inner) in yes {
                    l.narrow_to(&n, inner, cond.span);
                }
                let (a, t) = l.str_key(then, want)?;
                (exact, bad) = l.first_arm(&t, &Ty::Int, then.span);
                l.jump(k, a, then.span);
                Ok(())
            })?;
            let want = if exact { str_index() } else { Ty::Int };
            let eb = l.block_with(|l| {
                for (n, inner) in no {
                    l.narrow_to(&n, inner, cond.span);
                }
                let (a, t) = l.str_key(els, &want)?;
                bad = l.second_arm(&t, &want, els.span, bad) || bad;
                l.jump(k, a, els.span);
                Ok(())
            })?;
            let stmt = y::Stmt {
                kind: StmtKind::If {
                    cond: c,
                    then: tb,
                    els: Some(eb),
                },
                span: at,
            };
            Ok((stmt, if bad { Ty::Err } else { want }))
        })
    }

    /// The first arm of a conditional index or end, of type `t`: whether it is a `StrIndex`
    /// (one that may be `None` being the E201 of `optional_arm`), which types the other arm, and
    /// whether it is in error. Any other type must fit `int`, `int | None` for an end.
    fn first_arm(&mut self, t: &Ty, int: &Ty, at: Span) -> (bool, bool) {
        let optional = self.optional_arm(t, at);
        let exact = optional || *t == str_index();
        // A nested conditional in error is `Ty::Err`, which fits any type.
        let bad = optional || *t == Ty::Err || (!exact && !t.fits(int));
        if !exact {
            self.expect(t, int, at);
        }
        (exact, bad)
    }

    /// The second arm, of type `t`, against the type `want` the first arm gave: whether it is in
    /// error. A first arm in error types nothing, so only an optional `StrIndex` is reported here.
    fn second_arm(&mut self, t: &Ty, want: &Ty, at: Span, first_bad: bool) -> bool {
        if self.optional_arm(t, at) || *t == Ty::Err {
            return true;
        }
        if first_bad {
            return false;
        }
        self.expect(t, want, at);
        !t.fits(want)
    }

    /// The slice end `e`, typed against `want` (`int | None` unless an earlier arm was a
    /// `StrIndex`): a `StrIndex` as it is, anything else as an `int | None`.
    fn str_end(&mut self, e: &j::Expr, want: &Ty) -> R<(Atom, Ty)> {
        let opt = Ty::Option(Box::new(Ty::Int));
        if let j::ExprKind::Cond { then, cond, els } = &e.kind {
            return self.str_end_cond(cond, then, els, want, e.span);
        }
        let (a, t) = self.str_operand(e, want)?;
        if t == str_index() {
            return Ok((a, t));
        }
        let (r, t) = self.inject(Rhs::Atom(a), t, Some(&opt), e.span);
        Ok(match r {
            Rhs::Atom(a) => (a, t),
            r => (self.tmp(&t, r, e.span), t),
        })
    }

    /// `a if c else b` as a slice end: its first arm typed against `want`, so two `StrIndex` arms
    /// stay one (#3305) and an `int` arm makes both `int | None`, whichever arm may be `None`.
    fn str_end_cond(
        &mut self,
        cond: &j::Expr,
        then: &j::Expr,
        els: &j::Expr,
        want: &Ty,
        at: Span,
    ) -> R<(Atom, Ty)> {
        let opt = Ty::Option(Box::new(Ty::Int));
        let c = self.cond(cond)?;
        let (yes, no) = (self.narrowings(cond, true), self.narrowings(cond, false));
        self.join(at, |l, k| {
            let (mut exact, mut bad) = (false, false);
            let tb = l.block_with(|l| {
                for (n, inner) in yes {
                    l.narrow_to(&n, inner, cond.span);
                }
                let (a, t) = l.str_end(then, want)?;
                (exact, bad) = l.first_arm(&t, &opt, then.span);
                l.jump(k, a, then.span);
                Ok(())
            })?;
            let want = if exact { str_index() } else { opt.clone() };
            let eb = l.block_with(|l| {
                for (n, inner) in no {
                    l.narrow_to(&n, inner, cond.span);
                }
                let (a, t) = l.str_end(els, &want)?;
                bad = l.second_arm(&t, &want, els.span, bad) || bad;
                l.jump(k, a, els.span);
                Ok(())
            })?;
            let stmt = y::Stmt {
                kind: StmtKind::If {
                    cond: c,
                    then: tb,
                    els: Some(eb),
                },
                span: at,
            };
            Ok((stmt, if bad { Ty::Err } else { want }))
        })
    }

    /// The ends and step of a slice of a `str` or `StrView`: each a `StrIndex` as it is, an end
    /// of another type made an `int | None`, as `slice_ends` makes it.
    fn str_ends(&mut self, bounds: &[Option<Box<j::Expr>>]) -> R<Vec<Option<(Atom, Ty, Span)>>> {
        let opt = Ty::Option(Box::new(Ty::Int));
        let mut ends = Vec::new();
        for x in bounds {
            ends.push(match x {
                Some(x) => {
                    let (a, t) = self.str_end(x, &opt)?;
                    Some((a, t, x.span))
                }
                None => None,
            });
        }
        Ok(ends)
    }

    /// An arm of a conditional index or end that is a `StrIndex | None` is that E201, before
    /// the arms are joined: true if it was reported, and the other arm is then a `StrIndex`.
    fn optional_arm(&mut self, t: &Ty, at: Span) -> bool {
        if found(t) {
            self.err("E201", at, yan_diag::message("E201.str_index_none", &[]));
        }
        found(t)
    }

    /// E201 at the first index or slice end that is a `StrIndex | None`, as `find` returns,
    /// before any reading of it as an `int`: it is tested for `None` or given a fallback first.
    /// True then, or when an end is already in error, so the index or slice stops there.
    fn optional_end(&mut self, ends: &[Option<(Atom, Ty, Span)>]) -> bool {
        let erred = ends.iter().flatten().any(|(_, t, _)| *t == Ty::Err);
        let optional = ends.iter().flatten().find(|(_, t, _)| found(t));
        erred || optional.is_some_and(|(_, t, at)| self.optional_arm(t, *at))
    }

    /// `s[a:b]` (or `s[a:b:c]`) of the `str` `s`, the atom of `b`.
    pub(super) fn str_slice(
        &mut self,
        s: Atom,
        b: &j::Expr,
        bounds: &[Option<Box<j::Expr>>; 3],
        want: Option<&Ty>,
        at: Span,
    ) -> R<(Rhs, Ty)> {
        let mut ends = self.str_ends(bounds)?;
        if self.optional_end(&ends) {
            return Ok((Rhs::Atom(s), Ty::Err));
        }
        let step = ends.pop().flatten();
        let mut want = want;
        while let Some(Ty::Option(inner)) = want {
            want = Some(inner);
        }
        let view = want == Some(&Ty::StrView);
        if ends.iter().flatten().any(|(_, t, _)| *t == str_index()) {
            return self.exact_slice(s, false, ends, step, view, at);
        }
        if self.cx.strict {
            let text = self.cx.text(crate::accuracy::extent(b, self.cx));
            self.err(
                "E504",
                at,
                yan_diag::message("E504.slice_str_use", &[("s", text)]),
            );
            return Ok((Rhs::Atom(s), Ty::Err));
        }
        // A view of the `str`, sliced, so it borrows `s` and copies nothing (#3000).
        if view && step.is_none() {
            self.lenient("N50", at, &yan_diag::message("N50.str_as_view", &[]));
            self.mark_call(at, yan_surface::Mark::Lenient("N50".into()));
            let c = call("std.text.view", vec![], vec![let_arg(s)], at);
            let v = self.tmp(&Ty::StrView, Rhs::Call(c), at);
            let args = self.int_end_args(v, ends, at);
            let c = call("std.str_slices.slice_clamped", vec![], args, at);
            return Ok((Rhs::Call(c), Ty::StrView));
        }
        self.lenient("N50", at, &yan_diag::message("N50", &[]));
        self.mark_call(at, yan_surface::Mark::Lenient("N50".into()));
        ends.push(step);
        let args = self.int_end_args(s, ends, at);
        Ok((
            Rhs::Call(call("std.text.slice_clamped", vec![], args, at)),
            Ty::Str,
        ))
    }

    /// `v[start:stop]` of the `StrView` `v`: by `StrIndex` ends, exact as `s[i:j]`'s (RFC 0175
    /// D3); by `int` ends, a view of the same `str` counted in chars and clamped as `s[a:b]`'s
    /// are (N50), E504 under `--strict`.
    pub(super) fn str_view_slice(
        &mut self,
        v: Atom,
        b: &j::Expr,
        bounds: &[Option<Box<j::Expr>>; 3],
        want: Option<&Ty>,
        at: Span,
    ) -> R<(Rhs, Ty)> {
        // A view has no step (R1412), whatever its ends: that is said first, and neither the
        // step nor an end is lowered. Whether it is N50 is whether the ends, lowered as an
        // integer slice's and undone, are its integer bounds, never a search position.
        if let Some(step) = &bounds[2] {
            let msg = yan_diag::message("E201.slice_view_step", &[]);
            self.err("E201", step.span, msg);
            let opt = Ty::Option(Box::new(Ty::Int));
            let int = self.passes(|l| {
                for (_, t, sp) in l.str_ends(&bounds[..2])?.into_iter().flatten() {
                    l.expect(&t, &opt, sp);
                }
                Ok(())
            });
            if !self.cx.strict && int {
                self.lenient("N50", at, &yan_diag::message("N50.str_view", &[]));
                self.mark_call(at, yan_surface::Mark::Lenient("N50".into()));
            }
            return Ok((Rhs::Atom(v), Ty::Err));
        }
        let ends = self.str_ends(&bounds[..2])?;
        if self.optional_end(&ends) {
            return Ok((Rhs::Atom(v), Ty::Err));
        }
        let exact = ends.iter().flatten().any(|(_, t, _)| *t == str_index());
        if exact {
            // A view, but an owned `str` where one is expected (RFC 0175 D3).
            let mut want = want;
            while let Some(Ty::Option(inner)) = want {
                want = Some(inner);
            }
            let view = want != Some(&Ty::Str);
            return self.exact_slice(v, true, ends, None, view, at);
        }
        if self.cx.strict {
            let s = self.cx.text(crate::accuracy::extent(b, self.cx));
            self.err(
                "E504",
                at,
                yan_diag::message("E504.slice_str_use", &[("s", s)]),
            );
            return Ok((Rhs::Atom(v), Ty::Err));
        }
        self.lenient("N50", at, &yan_diag::message("N50.str_view", &[]));
        self.mark_call(at, yan_surface::Mark::Lenient("N50".into()));
        let args = self.int_end_args(v, ends, at);
        let c = call("std.str_slices.slice_clamped", vec![], args, at);
        Ok((Rhs::Call(c), Ty::StrView))
    }

    /// `s[i:j]` by `StrIndex` ends, of a `str` or (`of_view`) a `StrView`: `slice_bytes` of their
    /// offsets, an omitted end being the start or the end of `s`: a view where a `StrView` is
    /// expected, or `s` is one and no `str` is, and a new `str` elsewhere. A step or an end of another type is
    /// E201.
    fn exact_slice(
        &mut self,
        s: Atom,
        of_view: bool,
        ends: Vec<Option<(Atom, Ty, Span)>>,
        step: Option<(Atom, Ty, Span)>,
        view: bool,
        at: Span,
    ) -> R<(Rhs, Ty)> {
        if let Some((_, _, sp)) = step {
            let msg = yan_diag::message("E201.str_index_step", &[]);
            self.err("E201", sp, msg);
            return Ok((Rhs::Atom(s), Ty::Err));
        }
        let m = if of_view { "str_slices" } else { "text" };
        let mut offsets = Vec::new();
        for (k, end) in ends.into_iter().enumerate() {
            let off = match end {
                Some((a, t, _)) if t == str_index() => {
                    let c = call("std.text.byte_offset", vec![], vec![let_arg(a)], at);
                    self.tmp(&Ty::Int, Rhs::Call(c), at)
                }
                Some((a, Ty::Err, _)) => return Ok((Rhs::Atom(a), Ty::Err)),
                Some((_, t, sp)) => {
                    // An `int` end was injected into the `int | None` a slice end takes.
                    let t = match t {
                        Ty::Option(inner) if *inner == Ty::Int => Ty::Int,
                        t => t,
                    };
                    let t = self.ty_text(&t).to_string();
                    let msg = yan_diag::message("E201.str_index_mix", &[("t", &t)]);
                    self.err("E201", sp, msg);
                    return Ok((Rhs::Atom(s), Ty::Err));
                }
                None if k == 0 => Atom::Lit(Literal::Int("0".into()), at),
                None => {
                    let c = call(
                        &format!("std.{m}.byte_len"),
                        vec![],
                        vec![let_arg(s.clone())],
                        at,
                    );
                    self.tmp(&Ty::Int, Rhs::Call(c), at)
                }
            };
            offsets.push(let_arg(off));
        }
        let mut args = vec![let_arg(s)];
        args.extend(offsets);
        let c = call(&format!("std.{m}.slice_bytes"), vec![], args, at);
        if view {
            return Ok((Rhs::Call(c), Ty::StrView));
        }
        let v = self.tmp(&Ty::StrView, Rhs::Call(c), at);
        let c = call("std.text.of_view", vec![], vec![let_arg(v)], at);
        Ok((Rhs::Call(c), Ty::Str))
    }

    /// `s[k]` of the `str` `s`: by a `StrIndex`, the char that starts there (RFC 0175 D4); by an
    /// `int`, the char at that position (N12), E504 under `--strict`.
    pub(super) fn str_char(&mut self, s: Atom, b: &j::Expr, k: &j::Expr, at: Span) -> R<(Rhs, Ty)> {
        let (ka, kt) = self.str_key(k, &Ty::Int)?;
        if self.optional_end(&[Some((ka.clone(), kt.clone(), k.span))]) {
            return Ok((Rhs::Atom(s), Ty::Err));
        }
        if kt == str_index() {
            let c = call(
                "std.text.char_at_index",
                vec![],
                vec![let_arg(s), let_arg(ka)],
                at,
            );
            return Ok((Rhs::Call(c), Ty::Char));
        }
        if self.cx.strict {
            let text = self.cx.text(crate::accuracy::extent(b, self.cx));
            self.err("E504", at, yan_diag::message("E504", &[("s", text)]));
            return Ok((Rhs::Atom(s), Ty::Err));
        }
        let item = self.item.clone();
        self.cx
            .note("N12", at, &item, yan_diag::message("N12", &[]));
        self.mark_call(at, yan_surface::Mark::Lenient("N12".into()));
        self.expect(&kt, &Ty::Int, k.span);
        let c = call(
            "std.text.char_at",
            vec![],
            vec![let_arg(s), let_arg(ka)],
            at,
        );
        Ok((Rhs::Call(c), Ty::Char))
    }
}

/// RFC 0175 D7: Python's sentinel test of a `find`. `x == -1` and `x < 0` read as `x is None`,
/// `x != -1` and `x >= 0` as `x is not None`; the answer is whether the test asks for a value.
pub(super) fn sentinel(op: &str, b: &j::Expr) -> Option<bool> {
    // By value, so `0x0` and `-0b1` count as `0` and `-1`.
    let value = |s: &str| {
        let (neg, m) = s.strip_prefix('-').map_or((false, s), |m| (true, m));
        // The parser folds `--x` into one literal too; that is not a sentinel.
        if m.starts_with(['-', '+']) {
            return None;
        }
        let v = int_text(m).ok()?.parse::<i128>().ok()?;
        if neg { v.checked_neg() } else { Some(v) }
    };
    let is = |e: &j::Expr, v: i128| matches!(&e.kind, j::ExprKind::Lit(j::Lit::Int(s)) if value(s) == Some(v));
    // The parser folds `-1` into one literal; a parenthesised `-(1)` stays a negation.
    let minus_one = is(b, -1) || matches!(&b.kind, j::ExprKind::Unary("-", x) if is(x, 1));
    match op {
        "==" if minus_one => Some(false),
        "!=" if minus_one => Some(true),
        "<" if is(b, 0) => Some(false),
        ">=" if is(b, 0) => Some(true),
        _ => None,
    }
}

/// `StrIndex | None`, what `find` and `rfind` return.
pub(super) fn found(t: &Ty) -> bool {
    matches!(t, Ty::Option(i) if matches!(**i, Ty::Coll("StrIndex", _)))
}

impl Lower<'_, '_, '_> {
    /// `x op b`, with `x` the lowered left operand of type `tx`, as a test of presence when it
    /// is a sentinel test of a `StrIndex | None` under the lenient reader (N62).
    pub(super) fn found_test(
        &mut self,
        op: &str,
        x: &Atom,
        tx: &Ty,
        b: &j::Expr,
        at: Span,
    ) -> R<Option<(Rhs, Ty)>> {
        // A name narrowed out of a `StrIndex | None`, as after `x >= 0 and`, is present.
        let narrowed = *tx == str_index()
            && matches!(x, Atom::Name(v, _) if self.narrow.iter().any(|n| n.1 == *v));
        if self.cx.strict || !(found(tx) || narrowed) {
            return Ok(None);
        }
        let Some(present) = sentinel(op, b) else {
            return Ok(None);
        };
        let lit = if matches!(op, "==" | "!=") { "-1" } else { "0" };
        if narrowed {
            // `is not None` does not apply to a `StrIndex`; the test has one answer.
            let value = if present { "True" } else { "False" };
            let msg = yan_diag::message(
                "N62.narrowed",
                &[("op", op), ("lit", lit), ("value", value)],
            );
            self.lenient("N62", at, &msg);
            return Ok(Some((
                Rhs::Atom(Atom::Lit(Literal::Bool(present), at)),
                Ty::Bool,
            )));
        }
        let how = if present { "is not None" } else { "is None" };
        let msg = yan_diag::message("N62", &[("op", op), ("lit", lit), ("how", how)]);
        self.lenient("N62", at, &msg);
        let (p, _) = self.is_some(x.clone(), at)?;
        if present {
            return Ok(Some((Rhs::Atom(p), Ty::Bool)));
        }
        let c = call("not_bool", vec![], vec![let_arg(p)], at);
        Ok(Some((Rhs::Call(c), Ty::Bool)))
    }

    /// `str_index_int_note` for `a op b`, where a `*` with a `str` or list counts by the other side
    /// and two indexes are both converted.
    pub(super) fn repeat_note(&mut self, op: &str, a: &Ty, b: &Ty) {
        let idx = |t: &Ty| *t == str_index() || found(t);
        match (a, b) {
            (Ty::Str | Ty::List(_), t) | (t, Ty::Str | Ty::List(_)) if op == "*" => {
                self.str_index_int_note(t, &Ty::Int)
            }
            // Both operands of a shift or a bit operator are integers.
            (t, u) if matches!(op, "<<" | ">>" | "&" | "|" | "^") => {
                let int =
                    |t: &Ty| idx(t) || is_integer(t) || matches!(t, Ty::Option(i) if is_integer(i));
                if (idx(t) || idx(u)) && int(t) && int(u) {
                    self.str_index_note();
                }
            }
            // Two indexes are each converted.
            (t, u) if idx(t) && idx(u) => self.str_index_note(),
            _ => self.str_index_int_note(a, b),
        }
    }

    /// RFC 0175 D7: an E201 just reported between a `StrIndex` (or `StrIndex | None`) and an
    /// integer (or an integer `| None`) names the two ways from one to the other.
    pub(super) fn str_index_int_note(&mut self, a: &Ty, b: &Ty) {
        let idx = |t: &Ty| matches!(t, Ty::Coll("StrIndex", _)) || found(t);
        let int = |t: &Ty| match t {
            Ty::Option(i) => is_integer(i),
            t => is_integer(t),
        };
        if (idx(a) && int(b)) || (int(a) && idx(b)) {
            self.str_index_note();
        }
    }

    /// The `StrIndex` note of RFC 0175 D7, on the E201 just reported.
    pub(super) fn str_index_note(&mut self) {
        if let Some(d) = self.cx.diags.pop() {
            self.cx
                .diags
                .push(d.with_note(yan_diag::message("E201.str_index_int", &[])));
        }
    }
}
