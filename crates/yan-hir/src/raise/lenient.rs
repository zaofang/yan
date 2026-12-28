//! Lenient rewrites printed back (R853). A call a lenient reader's rewrite produced carries
//! `Lenient(code)`; raise prints the default spelling of the node and then undoes the rewrite on
//! it. The mark is used only when the default has the shape the rewrite produces, so reading the
//! result leniently gives that default again and so the same node (R840); otherwise it is refused
//! and the default prints. Where a rewrite reads several written names the same way, `Alias`
//! records the one the source used, and raise checks it against the rewrite's names.

use super::*;

/// The `re` functions N35 lifts to `regex.compile(p).find_all(s)`; the first is also the `Regex`
/// method N34 reads as `find_all`, and the printing without an `Alias`.
pub const FIND_ALL: [&str; 2] = ["finditer", "find_all"];

/// The `re` function N35 lifts to `regex.compile(p).find_all_text(s)` and the `Regex` method N34
/// reads as `find_all_text`: Python's `findall`, whose items are texts (RFC 0196 D1).
pub const FIND_ALL_TEXT: &str = "findall";

/// The `collections` names N54 reads as the prelude call; `std.f` is read the same way for every
/// prelude name, these included.
pub const COLLECTIONS: [&str; 4] = ["deque", "heap", "sorted_dict", "sorted_set"];

/// The methods N53 reads as `str(x)` on a value that is not a `char` (`to_str`) or on any value.
pub const STR_METHODS: [&str; 3] = ["to_str", "to_string", "__str__"];

/// The codes this module undoes on a call, besides N56, which spans a fallback.
const CALL_CODES: [&str; 7] = ["N12", "N34", "N50", "N51", "N53", "N54", "N57"];

impl Marks<'_> {
    /// The first `Lenient(code)` on call `c` with a code in `codes`, and its path.
    fn lenient_code(&self, c: &y::Call, codes: &[&str]) -> Option<(Vec<u32>, String)> {
        let p = self
            .paths
            .get(&(c as *const y::Call))
            .filter(|_| self.sourced)?;
        self.trivia.at(&self.key, p).iter().find_map(|t| match t {
            Trivia::Mark(Mark::Lenient(code)) if codes.contains(&code.as_str()) => {
                Some((p.clone(), code.clone()))
            }
            _ => None,
        })
    }

    /// The name an `Alias` mark on call `c` records, and its path.
    fn alias(&self, c: &y::Call) -> Option<(Vec<u32>, String)> {
        let p = self
            .paths
            .get(&(c as *const y::Call))
            .filter(|_| self.sourced)?;
        self.trivia.at(&self.key, p).iter().find_map(|t| match t {
            Trivia::Mark(Mark::Alias(n)) => Some((p.clone(), n.clone())),
            _ => None,
        })
    }
}

impl Fold<'_> {
    /// `x`, the default printing of call `c`, as the source wrote it when a lenient rewrite
    /// produced `c`.
    pub(super) fn relenient(&mut self, c: &y::Call, x: Expr) -> Expr {
        if let Some((p, _)) = self.marks.lenient_code(c, &["N56"]) {
            // `input()` is `io.read_line() else ""`: the fallback decides (`lenient_input`).
            if is_method(&x, "read_line", 0).is_some_and(|r| is_name(r, "io")) {
                if let Some(old) = self.input.replace(p) {
                    self.marks.refuse(old);
                }
            } else {
                self.marks.refuse(p);
            }
            return x;
        }
        let Some((p, code)) = self.marks.lenient_code(c, &CALL_CODES) else {
            return self.unmarked(c, x);
        };
        let alias = self.marks.alias(c).map(|(_, a)| a);
        match unlenient(&code, &c.path.join("."), alias.as_deref(), x) {
            Ok(x) => {
                self.marks.accept(p);
                x
            }
            Err(x) => {
                self.marks.refuse(p);
                x
            }
        }
    }

    /// An item without marks (R839) has no `Lenient` to go by, but elaboration binds a literal
    /// receiver of a method to a temporary, so `" 42 ".int_of()` would not give the node back:
    /// `int_of` or `float_of` of a literal is N51's `int(s)` or `float(s)`, the one spelling that
    /// does.
    fn unmarked(&self, c: &y::Call, x: Expr) -> Expr {
        let lit = matches!(self.values(c).as_slice(), [y::Atom::Lit(..)]);
        if self.marks.sourced || !lit {
            return x;
        }
        unlenient("N51", &c.path.join("."), None, x).unwrap_or_else(|x| x)
    }

    /// N56: `x else ""` is `input()` when `x` is the `io.read_line()` the mark is on.
    pub(super) fn lenient_input(&mut self, x: Expr, fb: Fallback) -> Expr {
        let Some(p) = self.input.take() else {
            return e(ExprKind::Fallback(Box::new(x), Box::new(fb)));
        };
        let empty = matches!(&fb, Fallback::Value(v)
            if matches!(&v.kind, ExprKind::Lit(Lit::Str { prefix, value }) if prefix.is_empty() && value.is_empty()));
        if empty && is_method(&x, "read_line", 0).is_some_and(|r| is_name(r, "io")) {
            self.marks.accept(p);
            return call(name("input"), Vec::new());
        }
        self.marks.refuse(p);
        e(ExprKind::Fallback(Box::new(x), Box::new(fb)))
    }

    /// The `re` function an N35 call to `std.regex.f` prints as: the `Alias` when N35 reads it as
    /// `f`, else the first of [`FIND_ALL`] for `find_all`, [`FIND_ALL_TEXT`] for `find_all_text`
    /// and `f` itself otherwise.
    pub(super) fn re_function(&self, c: &y::Call, f: &str) -> String {
        let default = match f {
            "find_all" => FIND_ALL[0],
            "find_all_text" => FIND_ALL_TEXT,
            f => f,
        };
        match self.marks.alias(c) {
            Some((_, a)) if a == f || (f == "find_all" && FIND_ALL.contains(&a.as_str())) => a,
            Some((p, _)) => {
                self.marks.refuse(p);
                default.to_owned()
            }
            None => default.to_owned(),
        }
    }
}

/// The receiver of `x` when it is a call of method `m` with `n` positional arguments.
fn is_method<'x>(x: &'x Expr, m: &str, n: usize) -> Option<&'x Expr> {
    match &x.kind {
        ExprKind::Call(f, args) if args.len() == n && args.iter().all(|a| a.name.is_none()) => {
            match &f.kind {
                ExprKind::Attr(r, g, _) if g == m => Some(r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_name(x: &Expr, n: &str) -> bool {
    matches!(&x.kind, ExprKind::Name(m) if m == n)
}

/// The positional arguments of call `x`.
fn args_of(x: Expr) -> (Expr, Vec<Arg>) {
    match x.kind {
        ExprKind::Call(f, args) => (*f, args),
        _ => unreachable!("checked to be a call"),
    }
}

fn arg_expr(a: Arg) -> Expr {
    match a.kind {
        ArgKind::Expr(x) | ArgKind::Ref(x) | ArgKind::Become(x) => x,
    }
}

/// `x` with the rewrite `code` undone: the spelling whose lenient reading is `x`. `Err(x)` when
/// `x` is not what the rewrite produces from `callee`.
fn unlenient(code: &str, callee: &str, alias: Option<&str>, x: Expr) -> Result<Expr, Expr> {
    match (code, callee) {
        // `s[i]` on a `str` is `s.char_at(i)`.
        ("N12", "std.text.char_at") if is_method(&x, "char_at", 1).is_some() => {
            let (f, args) = args_of(x);
            let ExprKind::Attr(s, _, _) = f.kind else {
                unreachable!("checked")
            };
            let i = arg_expr(args.into_iter().next().expect("one argument"));
            Ok(e(ExprKind::Index(s, Box::new(i))))
        }
        // `s[a:b:c]` on a `str` is `s.slice_clamped(a, b, c)`, an absent bound `None`.
        ("N50", "std.text.slice_clamped") if is_method(&x, "slice_clamped", 3).is_some() => {
            let (f, args) = args_of(x);
            let ExprKind::Attr(s, _, _) = f.kind else {
                unreachable!("checked")
            };
            let mut bounds = args.into_iter().map(|a| {
                let b = arg_expr(a);
                (!matches!(b.kind, ExprKind::Lit(Lit::None))).then(|| Box::new(b))
            });
            let parts = [
                bounds.next().expect("three"),
                bounds.next().expect("three"),
                bounds.next().expect("three"),
            ];
            let step = parts[2].is_some();
            Ok(e(ExprKind::Slice(s, parts, step)))
        }
        // `v[a:b]` by `int` ends on a `StrView` is `str_slices.slice_clamped(v, a, b)` (#2835).
        ("N50", "std.str_slices.slice_clamped") => str_view_slice(x),
        // `int(s)` and `float(s)` on a `str` are `s.int_of()` and `s.float_of()`.
        ("N51", "std.text.int_of" | "std.text.float_of") => {
            let f = if callee.ends_with("int_of") {
                "int"
            } else {
                "float"
            };
            match is_method(&x, &format!("{f}_of"), 0) {
                Some(s) => Ok(call(name(f), vec![arg(s.clone())])),
                None => Err(x),
            }
        }
        // `s.len()` on a `str` is `s.char_count()`.
        ("N53", "std.text.char_count") => match is_method(&x, "char_count", 0) {
            Some(s) => Ok(call(attr(s.clone(), "len"), Vec::new())),
            None => Err(x),
        },
        // `x.to_str()`, `x.to_string()` and `x.__str__()` are `str(x)`, printed `f"{x}"`.
        ("N53", "std.fmt.show")
            if alias.is_some_and(|a| STR_METHODS.contains(&a))
                && matches!(&x.kind, ExprKind::FStr { pieces, .. } if matches!(pieces.as_slice(), [FPiece::Expr(_, None)])) =>
        {
            let ExprKind::FStr { pieces, .. } = x.kind else {
                unreachable!("checked")
            };
            let Some(FPiece::Expr(v, None)) = pieces.into_iter().next() else {
                unreachable!("checked")
            };
            Ok(call(attr(v, alias.expect("checked")), Vec::new()))
        }
        // `fs.read_text(p)` is `fs.read(p)`.
        ("N57", "std.fs.read") => match &x.kind {
            ExprKind::Call(f, _) if matches!(&f.kind, ExprKind::Attr(r, g, _) if g == "read" && is_name(r, "fs")) =>
            {
                let (_, args) = args_of(x);
                Ok(call(attr(name("fs"), "read_text"), args))
            }
            _ => Err(x),
        },
        // `r.finditer(s)` on a `Regex` is `r.find_all(s)`, and `r.findall(s)` is
        // `r.find_all_text(s)`.
        ("N34", "std.regex.find_all" | "std.regex.find_all_text") => {
            let (canon, written) = match callee {
                "std.regex.find_all" => ("find_all", FIND_ALL[0]),
                _ => ("find_all_text", FIND_ALL_TEXT),
            };
            if !matches!(&x.kind, ExprKind::Call(f, _) if matches!(&f.kind, ExprKind::Attr(_, g, _) if g == canon))
            {
                return Err(x);
            }
            let (f, args) = args_of(x);
            let ExprKind::Attr(r, _, _) = f.kind else {
                unreachable!("checked")
            };
            Ok(call(attr(*r, written), args))
        }
        // `collections.f(..)` and `std.f(..)` are the prelude call `f(..)`.
        ("N54", _) if callee.starts_with("std.") => match (&x.kind, alias) {
            (ExprKind::Call(f, _), Some(m @ ("collections" | "std"))) if matches!(&f.kind, ExprKind::Name(n) if m == "std" || COLLECTIONS.contains(&n.as_str())) =>
            {
                let (f, args) = args_of(x);
                let ExprKind::Name(n) = f.kind else {
                    unreachable!("checked")
                };
                Ok(call(attr(name(m), &n), args))
            }
            _ => Err(x),
        },
        _ => Err(x),
    }
}

/// `v[a:b]` from `x`, the default printing of N50's `std.str_slices.slice_clamped(v, a, b)`: the
/// call through its module, or on `v`, with an absent end `None`. `Err(x)` for another shape.
fn str_view_slice(x: Expr) -> Result<Expr, Expr> {
    let through = matches!(&x.kind, ExprKind::Call(f, args)
        if args.len() == 3 && args.iter().all(|a| a.name.is_none())
            && matches!(&f.kind, ExprKind::Attr(m, g, _) if g == "slice_clamped" && is_name(m, "str_slices")));
    if !through && is_method(&x, "slice_clamped", 2).is_none() {
        return Err(x);
    }
    let (f, args) = args_of(x);
    let mut args = args.into_iter().map(arg_expr);
    let v = match f.kind {
        ExprKind::Attr(v, _, _) if !through => *v,
        _ => args.next().expect("three"),
    };
    let mut end = || {
        let b = args.next().expect("two ends");
        (!matches!(b.kind, ExprKind::Lit(Lit::None))).then(|| Box::new(b))
    };
    let (start, stop) = (end(), end());
    Ok(e(ExprKind::Slice(Box::new(v), [start, stop, None], false)))
}
