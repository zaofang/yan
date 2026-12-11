//! `s[a:b]` and `s[i]` of a `str` (3.3, R1412, RFC 0175 D3 and D4). `StrIndex` ends slice
//! exactly by byte offset and are checked at run time; `int` ends count chars and clamp (N50, E504
//! under `--strict`).

use super::*;

fn str_index() -> Ty {
    Ty::Coll("StrIndex", Vec::new())
}

impl Lower<'_, '_, '_> {
    /// `s[a:b]` (or `s[a:b:c]`) of the `str` `s`, the atom of `b`.
    pub(super) fn str_slice(
        &mut self,
        s: Atom,
        b: &j::Expr,
        bounds: &[Option<Box<j::Expr>>; 3],
        want: Option<&Ty>,
        at: Span,
    ) -> R<(Rhs, Ty)> {
        let mut ends = self.slice_ends(bounds)?;
        let step = ends.pop().flatten();
        let mut want = want;
        while let Some(Ty::Option(inner)) = want {
            want = Some(inner);
        }
        let view = want == Some(&Ty::StrView);
        if ends.iter().flatten().any(|(_, t, _)| *t == str_index()) {
            return self.exact_slice(s, ends, step, view, at);
        }
        if self.cx.strict {
            let text = self.cx.text(b.span);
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

    /// `s[i:j]` by `StrIndex` ends: `slice_bytes` of their offsets, an omitted end being the start
    /// or the end of `s`; a view where a `StrView` is expected and a new `str` elsewhere. A step
    /// or an end of another type is E201.
    fn exact_slice(
        &mut self,
        s: Atom,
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
                    let c = call("std.text.byte_len", vec![], vec![let_arg(s.clone())], at);
                    self.tmp(&Ty::Int, Rhs::Call(c), at)
                }
            };
            offsets.push(let_arg(off));
        }
        let mut args = vec![let_arg(s)];
        args.extend(offsets);
        let c = call("std.text.slice_bytes", vec![], args, at);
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
        let (ka, kt) = self.atom(k, Some(&Ty::Int))?;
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
            let text = self.cx.text(b.span);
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
