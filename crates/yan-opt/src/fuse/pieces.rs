//! The pieces of a text, one by one: `for line in text.splitlines()` needs one line at a time, not
//! the list of all (RFC 0275). The call is written as the comprehension that it is, which takes
//! each piece of the text where the one before it ended, and is then fused as any other. Where it
//! cannot be, the call stays as it was.

use super::*;

/// What parts the text, as `std.text.piece_from` has it: how, and the separator.
type How = (i64, String);

impl Fuse<'_> {
    /// Makes the list of pieces that the statement at `i` gives and the use of it one.
    pub(super) fn pieces(&mut self, b: &mut Block, i: usize, scope: &Scope) -> bool {
        let Some((c, text, how)) = split_of(b, i) else {
            return false;
        };
        // A list that nothing but one loop or reduction reads is a small part of those made.
        let said: Vec<usize> = (b.stmts[i + 1..].iter().map(|s| count(s, &c))).collect();
        if !matches!(said.iter().filter(|n| **n > 0).count(), 1 | 2) {
            return false;
        }
        let was = b.stmts[i].clone();
        let end = self.fresh();
        let made = self.comprehension(&c, text, how, &end, was.span);
        let mut scope = scope.clone();
        scope.bind(&end, &named("i64"), Vec::new());
        let n = made.len();
        b.stmts.splice(i..=i, made);
        if self.fuse(b, i + 1, &c, &named("Str"), &scope) {
            return true;
        }
        b.stmts.splice(i..i + n, [was]);
        false
    }

    /// `[text.piece(..) for ..]` into `c`, where `end` holds where the last piece ended.
    fn comprehension(
        &mut self,
        c: &Name,
        text: Atom,
        (how, sep): How,
        end: &Name,
        at: Span,
    ) -> Vec<Stmt> {
        let stmt = |kind| Stmt { kind, span: at };
        let name = |n: &Name| Atom::Name(n.clone(), at);
        let int = |n: i64| Atom::Lit(Literal::Int(n.to_string()), at);
        let call = |path: &str, targs: Vec<TArg>, args: Vec<(Conv, Atom)>| {
            Rhs::Call(Call {
                path: path.split('.').map(str::to_owned).collect(),
                targs,
                args: (args.into_iter())
                    .map(|(conv, a)| Arg::Value(conv, a, at))
                    .collect(),
                span: at,
            })
        };
        let bind = |mutable, n: &Name, ty: Type, rhs| {
            stmt(StmtKind::Let {
                mutable,
                pat: Pat::Bind(n.clone()),
                pat_span: at,
                ty,
                rhs,
                rhs_span: at,
            })
        };
        let next = |f: &str, from: &Name| {
            let args = [
                text.clone(),
                Atom::Lit(Literal::Str(sep.clone()), at),
                int(how),
                name(from),
            ];
            call(f, Vec::new(), args.map(|a| (Conv::Let, a)).into())
        };
        let (label, start, to) = (self.fresh(), self.fresh(), self.fresh());
        let (none, piece) = (self.fresh(), self.fresh());
        let (i64_, str_) = (|| named("i64"), named("Str"));
        let leave = Block {
            stmts: vec![stmt(StmtKind::Break {
                label: label.clone(),
                value: None,
            })],
        };
        let body = vec![
            bind(false, &start, i64_(), next("std.text.piece_from", end)),
            bind(
                false,
                &none,
                named("bool"),
                call(
                    "lt_i64",
                    Vec::new(),
                    vec![(Conv::Let, name(&start)), (Conv::Let, int(0))],
                ),
            ),
            stmt(StmtKind::If {
                cond: name(&none),
                then: leave,
                els: None,
            }),
            bind(false, &to, i64_(), next("std.text.piece_to", &start)),
            stmt(StmtKind::Assign {
                place: whole(end, at),
                moved: Vec::new(),
                rhs: Rhs::Atom(name(&to)),
                rhs_span: at,
            }),
            bind(
                false,
                &piece,
                str_.clone(),
                call(
                    "std.text.piece",
                    Vec::new(),
                    [text.clone(), name(&start), name(&to)]
                        .map(|a| (Conv::Let, a))
                        .into(),
                ),
            ),
            stmt(StmtKind::Rhs(call(
                "std.list.append",
                vec![TArg::Type(str_.clone())],
                vec![(Conv::Inout, name(c)), (Conv::Sink, name(&piece))],
            ))),
        ];
        let list = Type::Named(Named {
            path: vec!["List".to_owned()],
            args: vec![TArg::Type(str_.clone())],
        });
        vec![
            bind(true, end, i64_(), Rhs::Atom(int(-1))),
            bind(
                true,
                c,
                list,
                call("std.list.new", vec![TArg::Type(str_)], Vec::new()),
            ),
            stmt(StmtKind::Loop {
                label,
                invariants: Vec::new(),
                decreases: Vec::new(),
                body: Block { stmts: body },
            }),
        ]
    }
}

/// The list that the statement at `i` binds to what `split` or `splitlines` gives, and the text.
fn split_of(b: &Block, i: usize) -> Option<(Name, Atom, How)> {
    let (c, Rhs::Call(call)) = let_of(&b.stmts[i])? else {
        return None;
    };
    let mut args = call.args.iter().map(|a| match a {
        Arg::Value(Conv::Let, a, _) => Some(a),
        _ => None,
    });
    let text = args.next()??.clone();
    let how = match (call.path.join(".").as_str(), args.next()) {
        ("std.text.splitlines", None) => (1, String::new()),
        ("std.text.split", Some(Some(sep))) => by(&b.stmts[..i], sep)?,
        _ => return None,
    };
    Some((c.clone(), text, how))
}

/// What the argument `sep` of `split` after the statements `before` parts a text by, where that
/// is known: no text, or one that is not empty.
fn by(before: &[Stmt], sep: &Atom) -> Option<How> {
    let Atom::Name(n, _) = sep else {
        return None;
    };
    if n == "None" {
        return Some((0, String::new()));
    }
    let made = before.iter().rev().find(|s| mentions(s, n))?;
    let (x, Rhs::Ctor(Ctor::Named { path, fields, .. })) = let_of(made)? else {
        return None;
    };
    match fields.as_slice() {
        [(_, Atom::Lit(Literal::Str(sep), _))]
            if x == n && path == &["Some"] && !sep.is_empty() =>
        {
            Some((2, sep.clone()))
        }
        _ => None,
    }
}

fn mentions(s: &Stmt, n: &Name) -> bool {
    let mut said = HashSet::new();
    mentioned(s, &mut said);
    said.contains(n)
}

#[cfg(test)]
mod tests {
    use super::super::module;

    /// The module after the pass, or `None` where it is as it was.
    fn fused(src: &str) -> Option<String> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}\n{src}");
        let m = m.expect("parses");
        let bad = yan_check::check("t.yir", src, &m);
        assert!(bad.is_empty(), "{bad:?}\n{src}");
        let out = module(&m)?;
        let text = yan_core::print(&out);
        let bad = yan_check::check("t.yir", &text, &out);
        assert!(bad.is_empty(), "{bad:?}\n{text}");
        Some(text)
    }

    /// A function that goes over `_t2`, which `call` of `s` gives, and does `body` with each `x`.
    fn over(call: &str, body: &str) -> String {
        format!(
            "module t\n\nfn f(inout s: Str, let by: Option[Str]) -> i64 {{
    var n: i64 = 0
    let _t1: Option[Str] = Some {{ value: \",\" }}
    let _e1: Option[Str] = Some {{ value: \"\" }}
    let _t2: List[Str] = {call}
    var _i3: i64 = 0
    let _t4: i64 = std.list.len[Str](let _t2)
    loop '_l5 {{
        let _t6: bool = ge_i64(let _i3, let _t4)
        if _t6 {{
            break '_l5
        }}
        let x: Str = _t2[_i3]
        _i3 = add_checked_i64(let _i3, let 1)
        let _t7: i64 = std.text.byte_len(let x)
        n = add_checked_i64(let n, let _t7)
        {body}
    }}
    ret n
}}
"
        )
    }

    #[test]
    fn a_loop_over_the_pieces_makes_no_list() {
        for call in [
            "std.text.splitlines(let s)",
            "std.text.split(let s, let None)",
            "std.text.split(let s, let _t1)",
        ] {
            let text = fused(&over(call, "")).expect(call);
            assert!(text.contains("std.text.piece_to"), "{text}");
            assert!(!text.contains("List["), "{text}");
            assert_eq!(text.matches("loop ").count(), 1, "{text}");
        }
    }

    #[test]
    fn a_list_that_has_to_be_there_stays() {
        let written = "s = \"b\"";
        for (call, body) in [
            ("std.text.splitlines(let s)", written),
            ("std.text.split(let s, let by)", ""),
            ("std.text.split(let s, let _e1)", ""),
        ] {
            let src = over(call, body);
            assert_eq!(fused(&src), None, "{src}");
        }
        let twice = over("std.text.splitlines(let s)", "").replace(
            "ret n",
            "let _u: i64 = std.list.len[Str](let _t2)\n    ret _u",
        );
        assert_eq!(fused(&twice), None, "{twice}");
    }

    #[test]
    fn a_count_of_pieces_makes_none() {
        let src = "module t\n\nfn f(let s: Str) -> i64 {
    let _t1: List[Str] = std.text.splitlines(let s)
    let n: i64 = std.list.len[Str](let _t1)
    ret n
}
";
        let text = fused(src).expect("fused");
        assert!(!text.contains("List["), "{text}");
    }
}
