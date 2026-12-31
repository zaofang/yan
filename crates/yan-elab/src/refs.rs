//! The names a module refers to (#2846, #2831): the one input that decides which std items its
//! elaboration declares ([`crate::stdlib`], [`crate::std_traits`], [`crate::stdsrc`]).
//!
//! A name counts where the tree uses it as a reference: an expression name, an attribute or
//! method name, a type, bound or trait path, a pattern's constructor or constant path, a
//! decorator, a capability list. A name the tree only binds or labels never counts: an item,
//! parameter, field, variant, type parameter or local being declared, a keyword argument's or a
//! keyword pattern field's name, a loop label. Neither does the text of a literal (a string,
//! an f-string's literal pieces and format specs, a character, a number), an `asm` template,
//! an extern's ABI, library or link name, an erased lemma, a comment or a doc. Every spelling
//! of one tree (16.5) keeps its references, so every spelling sees the same std items: `Err(e)`
//! and `Err(error=e)` alike.
//!
//! The walk is by node kind only: a name in reference position counts whatever it resolves to,
//! a local included, since resolution needs the std items this set decides. Every match below
//! lists each variant, so a new HIR node does not compile until it is classified here.

use std::collections::HashSet;

use yan_hir as j;

/// The references of a module, and the two forms that name a std module with no word.
#[derive(Default)]
pub(crate) struct Refs {
    pub names: HashSet<String>,
    /// `**` or `**=`, which on floats is `std.math.pown` (R657).
    pub pow: bool,
    /// `%`, `//`, `%=` or `//=`, which on `float` the lenient reader reads as a `std.math` call
    /// (RFC 0171 D5).
    pub floored: bool,
    /// A byte string literal, which is a `bytes` (R1275).
    pub bytes: bool,
    /// The type paths of two segments, `encoding.EncodingError`, which reach a std type
    /// through its module even where the module declares one of that name (R1274).
    pub qualified: HashSet<(String, String)>,
}

/// The references of `m`.
pub(crate) fn of(m: &j::Module) -> Refs {
    let mut r = Refs::default();
    decorators(&m.attrs, &mut r);
    for it in &m.items {
        item(it, &mut r);
    }
    for x in &m.reexports {
        r.path(&x.path);
    }
    r
}

impl Refs {
    fn name(&mut self, n: &str) {
        if !self.names.contains(n) {
            self.names.insert(n.to_owned());
        }
    }

    fn path(&mut self, p: &[j::Name]) {
        for n in p {
            self.name(n);
        }
    }
}

fn item(it: &j::Item, r: &mut Refs) {
    decorators(&it.decorators, r);
    match &it.kind {
        j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f) => func(f, r),
        // Source lines of an erased lemma (R870): nothing elaborates them.
        j::ItemKind::Verbatim(_) => {}
        j::ItemKind::Record(c) => {
            tparams(&c.tparams, r);
            fields(&c.fields, r);
        }
        j::ItemKind::Type(t) => {
            tparams(&t.tparams, r);
            match &t.rhs {
                j::TypeRhs::Sum(vs) => {
                    for v in vs {
                        decorators(&v.decorators, r);
                        fields(&v.fields, r);
                    }
                }
                j::TypeRhs::Alias(ts) => ts.iter().for_each(|t| ty(t, r)),
                j::TypeRhs::Caps(cs) => cs.iter().for_each(|c| r.path(&c.path)),
                j::TypeRhs::Newtype(t) => ty(t, r),
            }
            if let Some(w) = &t.where_ {
                expr(w, r);
            }
        }
        j::ItemKind::Trait(t) => {
            tparams(&t.tparams, r);
            bounds(&t.supers, r);
            for (ds, f) in t.sigs.iter().chain(t.derived.iter().flatten()) {
                decorators(ds, r);
                func(f, r);
            }
        }
        j::ItemKind::Impl(i) => {
            tparams(&i.tparams, r);
            r.path(&i.trait_);
            i.args.iter().for_each(|t| ty(t, r));
            ty(&i.for_ty, r);
            i.assoc.iter().for_each(|(_, t)| ty(t, r));
            for (ds, f) in i.fns.iter().chain(&i.subs) {
                decorators(ds, r);
                func(f, r);
            }
        }
        j::ItemKind::Const {
            name: _,
            ty: t,
            value,
        } => {
            ty(t, r);
            expr(value, r);
        }
        j::ItemKind::Extern(x) => {
            for xi in &x.items {
                match xi {
                    j::XItem::Fn {
                        attrs, params, ret, ..
                    } => {
                        decorators(attrs, r);
                        for p in params {
                            ty(&p.ty, r);
                            if let Some(d) = &p.default {
                                expr(d, r);
                            }
                        }
                        if let Some((t, _)) = ret {
                            ty(t, r);
                        }
                    }
                    j::XItem::Static { ty: t, .. } => ty(t, r),
                    // The drop function is a reference; the type's name is declared.
                    j::XItem::Type { name: _, drop } => r.name(drop),
                }
            }
        }
    }
}

fn decorators(ds: &[j::Decorator], r: &mut Refs) {
    for d in ds {
        r.path(&d.path);
        if let Some(args) = &d.args {
            self::args(args, r);
        }
    }
}

fn fields(fs: &[j::Field], r: &mut Refs) {
    for f in fs {
        decorators(&f.decorators, r);
        ty(&f.ty, r);
        if let Some(d) = &f.default {
            expr(d, r);
        }
    }
}

fn tparams(ps: &[j::TParam], r: &mut Refs) {
    for p in ps {
        match p {
            j::TParam::Type {
                name: _,
                bounds: bs,
            } => bounds(bs, r),
            j::TParam::Value { name: _, ty: t } => ty(t, r),
        }
    }
}

fn bounds(bs: &[j::Bound], r: &mut Refs) {
    for b in bs {
        match b {
            j::Bound::Path { path, args } => {
                r.path(path);
                args.iter().for_each(|t| ty(t, r));
            }
            j::Bound::Nat => {}
        }
    }
}

fn func(f: &j::FuncDef, r: &mut Refs) {
    tparams(&f.tparams, r);
    for p in &f.params {
        match p {
            j::Param::Value { ty: t, default, .. } => {
                ty(t, r);
                if let Some(d) = default {
                    expr(d, r);
                }
            }
            j::Param::Slash => {}
            j::Param::Pack { name: _, ty: t } => ty(t, r),
        }
    }
    // `from` names parameters (a view's sources), never an item.
    if let Some(ret) = &f.ret {
        ret.ty.iter().for_each(|t| ty(t, r));
        ret.fail.iter().for_each(|t| ty(t, r));
    }
    if let Some(j::Uses::Caps(cs)) = &f.uses {
        cs.iter().for_each(|c| r.path(&c.path));
    }
    if let Some(b) = &f.body {
        contracts(&b.contracts, r);
        stmts(&b.stmts, r);
    }
}

/// Names mentioned by parsed function and loop clauses, excluding literals and binders.
pub fn contract_references(clauses: &[j::Contract], loops: &[j::LoopContract]) -> HashSet<String> {
    let mut r = Refs::default();
    contracts(clauses, &mut r);
    loop_contracts(loops, &mut r);
    r.names
}

fn contracts(cs: &[j::Contract], r: &mut Refs) {
    for c in cs {
        match c {
            j::Contract::Pre(e) | j::Contract::Post(e) | j::Contract::Decreases(e) => {
                expr(e, r);
            }
            j::Contract::Cost { steps, alloc } => {
                steps.iter().chain(alloc).for_each(|e| expr(e, r));
            }
            // `with` binds names for the example; a panic kind and text name no item.
            j::Contract::Ex { expr: e, with, .. } => {
                expr(e, r);
                with.iter().for_each(|(_, e)| expr(e, r));
            }
        }
    }
}

fn ty(t: &j::Type, r: &mut Refs) {
    match t {
        j::Type::Named { path, args } | j::Type::Dyn { path, args } => {
            r.path(path);
            if let [m, n] = path.as_slice() {
                r.qualified.insert((m.clone(), n.clone()));
            }
            targs(args, r);
        }
        j::Type::Callable {
            par: _,
            once: _,
            params,
            ret,
            fail,
            uses,
        } => {
            params.iter().for_each(|t| ty(t, r));
            ty(ret, r);
            fail.iter().for_each(|t| ty(t, r));
            uses.iter().for_each(|u| r.name(u));
        }
        j::Type::Call { path, args } => {
            r.path(path);
            self::args(args, r);
        }
        j::Type::None => {}
    }
}

fn targs(args: &[j::TArg], r: &mut Refs) {
    for a in args {
        match a {
            j::TArg::Type(t) => ty(t, r),
            j::TArg::Int(_) => {}
            // An error union `A | B` or a dimension `m / s`: each word is a type or unit name.
            j::TArg::Text(s) => s
                .split(|c: char| !c.is_alphanumeric() && c != '_')
                .filter(|w| !w.is_empty())
                .for_each(|w| r.name(w)),
        }
    }
}

fn args(args: &[j::Arg], r: &mut Refs) {
    // A keyword argument's name names a parameter or field, never an item.
    for a in args {
        match &a.kind {
            j::ArgKind::Expr(e) | j::ArgKind::Ref(e) | j::ArgKind::Become(e) => expr(e, r),
        }
    }
}

fn stmts(ss: &[j::Stmt], r: &mut Refs) {
    for s in ss {
        stmt(s, r);
    }
}

fn stmt(s: &j::Stmt, r: &mut Refs) {
    use j::StmtKind as K;
    match &s.kind {
        K::Expr(e)
        | K::Yield(e)
        | K::Become(e)
        | K::Fail(e)
        | K::Assert(e)
        | K::Return(Some(e)) => expr(e, r),
        K::Assign {
            target,
            ty: t,
            value,
        } => {
            self::target(target, r);
            t.iter().for_each(|t| ty(t, r));
            expr(value, r);
        }
        // `x op= e` reads `x` as `x = x op e` does (R1357), so its target is a reference.
        K::AugAssign { target, op, value } => {
            r.pow |= *op == "**=";
            r.floored |= matches!(*op, "%=" | "//=");
            expr(target, r);
            expr(value, r);
        }
        K::Ghost {
            name: _,
            ty: t,
            value,
        }
        | K::Bind { ty: t, value, .. } => {
            t.iter().for_each(|t| ty(t, r));
            expr(value, r);
        }
        K::Return(None)
        | K::Break
        | K::Continue
        | K::BreakTo(_)
        | K::ContinueTo(_)
        | K::Pass
        | K::Unreachable => {}
        K::Reveal(p) => r.path(p),
        K::Unsafe(b) => stmts(b, r),
        K::StageIf { cond, then, els } => {
            expr(cond, r);
            stmts(then, r);
            els.iter().for_each(|b| stmts(b, r));
        }
        K::StageFor {
            target: _,
            iter,
            body,
        } => {
            expr(iter, r);
            stmts(body, r);
        }
        // The template and the register classes, directions and options are `asm` text.
        K::Asm { template: _, args } => {
            for a in args {
                match a {
                    j::AsmArg::Operand { value, .. } => expr(value, r),
                    j::AsmArg::Typed { ty: t, .. } => ty(t, r),
                    j::AsmArg::ClobberAbi(_) | j::AsmArg::Option(_) => {}
                }
            }
        }
        K::If { arms, els } => {
            for (c, b) in arms {
                expr(c, r);
                stmts(&b.stmts, r);
            }
            els.iter().for_each(|b| stmts(&b.stmts, r));
        }
        K::While {
            label: _,
            cond,
            contracts,
            body,
        } => {
            expr(cond, r);
            loop_contracts(contracts, r);
            stmts(body, r);
        }
        K::For {
            label: _,
            target: _,
            iter,
            contracts,
            body,
        } => {
            expr(iter, r);
            loop_contracts(contracts, r);
            stmts(body, r);
        }
        K::Match { scrutinee, cases } => {
            expr(scrutinee, r);
            for c in cases {
                pat(&c.pat, r);
                c.guard.iter().for_each(|g| expr(g, r));
                stmts(&c.body.stmts, r);
            }
        }
        K::With { kind, body } => {
            match kind {
                // The elaborator writes `mem.serving(e)` for the handler (RFC 0249).
                j::WithKind::Bind(n, e) if n == "alloc" => {
                    r.name("mem");
                    r.name("serving");
                    expr(e, r);
                }
                j::WithKind::Bind(_, e)
                | j::WithKind::Deadline(e)
                | j::WithKind::Timeout(e)
                | j::WithKind::Shield(e)
                | j::WithKind::Supervisor(e) => expr(e, r),
            }
            stmts(&body.stmts, r);
        }
        K::Par {
            concurrent: _,
            limit,
            body,
        } => {
            limit.iter().for_each(|e| expr(e, r));
            match body {
                j::ParBody::Block(b) => stmts(b, r),
                j::ParBody::For {
                    target: _,
                    iter,
                    contracts,
                    body,
                } => {
                    expr(iter, r);
                    loop_contracts(contracts, r);
                    stmts(body, r);
                }
            }
        }
        K::Select(arms) => {
            for a in arms {
                expr(&a.op, r);
                a.pat.iter().for_each(|p| pat(p, r));
                stmts(&a.body.stmts, r);
            }
        }
    }
}

fn loop_contracts(cs: &[j::LoopContract], r: &mut Refs) {
    for c in cs {
        match c {
            j::LoopContract::Invariant(e) | j::LoopContract::Decreases(e) => expr(e, r),
        }
    }
}

/// An assignment target: a name or a tuple of names binds; any other place reads its parts.
fn target(e: &j::Expr, r: &mut Refs) {
    match &e.kind {
        j::ExprKind::Name(_) | j::ExprKind::Wild => {}
        j::ExprKind::Tuple(es) | j::ExprKind::List(es) => es.iter().for_each(|e| target(e, r)),
        _ => expr(e, r),
    }
}

fn pat(p: &j::Pat, r: &mut Refs) {
    match p {
        j::Pat::Wild => {}
        j::Pat::Lit(e) => expr(e, r),
        // The path is a constructor, a constant or a capture; a keyword field's name names a
        // field of it, never an item.
        j::Pat::Path { path, args } => {
            r.path(path);
            args.iter().flatten().for_each(|(_, p)| pat(p, r));
        }
        j::Pat::Tuple(ps) => ps.iter().for_each(|p| pat(p, r)),
        j::Pat::As(p, _) => pat(p, r),
    }
}

fn expr(e: &j::Expr, r: &mut Refs) {
    use j::ExprKind as K;
    match &e.kind {
        K::Name(n) => r.name(n),
        K::Lit(l) => {
            if let j::Lit::Str { prefix, .. } = l {
                r.bytes |= prefix == "b";
            }
        }
        K::FStr {
            template: _,
            pieces,
        } => {
            for p in pieces {
                match p {
                    j::FPiece::Lit(_) => {}
                    j::FPiece::Expr(e, _) => expr(e, r),
                }
            }
        }
        K::Hole | K::Wild => {}
        K::Tuple(es) | K::List(es) | K::Set(es) => es.iter().for_each(|e| expr(e, r)),
        K::Dict(kvs) => kvs.iter().for_each(|(k, v)| {
            expr(k, r);
            expr(v, r);
        }),
        K::Comp {
            kind: _,
            par: _,
            elem,
            value,
            target: _,
            iter,
            cond,
        } => {
            expr(elem, r);
            value.iter().for_each(|e| expr(e, r));
            expr(iter, r);
            cond.iter().for_each(|e| expr(e, r));
        }
        K::Attr(b, n, _) | K::Reflect(b, n) => {
            expr(b, r);
            r.name(n);
        }
        K::Call(f, a) => {
            expr(f, r);
            args(a, r);
        }
        K::Index(a, b) => {
            expr(a, r);
            expr(b, r);
        }
        K::Slice(b, parts, _) => {
            expr(b, r);
            parts.iter().flatten().for_each(|e| expr(e, r));
        }
        K::Try(e) | K::Not(e) | K::Reify(e) | K::Stage(e) => expr(e, r),
        K::Unary(_, e) => expr(e, r),
        K::Binary(op, a, b) => {
            r.pow |= *op == "**";
            r.floored |= matches!(*op, "%" | "//");
            expr(a, r);
            expr(b, r);
        }
        K::Compare(_, a, b) => {
            expr(a, r);
            expr(b, r);
        }
        K::Cond { then, cond, els } => {
            expr(then, r);
            expr(cond, r);
            expr(els, r);
        }
        K::Fallback(e, f) => {
            expr(e, r);
            match f.as_ref() {
                j::Fallback::Value(e) | j::Fallback::Bind(_, e) | j::Fallback::Fail(e) => {
                    expr(e, r);
                }
                j::Fallback::Return(e) => e.iter().for_each(|e| expr(e, r)),
                j::Fallback::Break | j::Fallback::Continue => {}
                j::Fallback::Block(_, b) => stmts(b, r),
            }
        }
        K::Lambda(_, b) => expr(b, r),
        K::Cast(e, t) => {
            expr(e, r);
            ty(t, r);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(src: &str) -> HashSet<String> {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(d.is_empty(), "{d:?}");
        of(&m.expect("parses")).names
    }

    /// Binders, keyword names and literal text are not references (#2846, #2831).
    #[test]
    fn only_references_count() {
        let src = "class Report:\n    error: str\n\n\
                   def check(r: Result[int, str]) -> int:\n    match r:\n        case Ok(v):\n\
                   \x20           return v\n        case Err(error=e):\n            return 0\n\n\
                   def label(fs: int) -> str:\n    time = 1\n    return f\"Duration {time}\"\n\n\
                   pub def main() uses io:\n    rep = Report(error=\"regex\")\n\
                   \x20   io.print(rep.error)\n";
        let n = names(src);
        for w in [
            "Result", "Ok", "Err", "v", "time", "io", "print", "rep", "Report",
        ] {
            assert!(n.contains(w), "{w} missing from {n:?}");
        }
        for w in ["fs", "Duration", "regex", "label", "check"] {
            assert!(!n.contains(w), "{w} in {n:?}");
        }
        // `rep.error` reads a field: an attribute name is a reference, as a method name is.
        assert!(n.contains("error"));
    }

    /// Two spellings of one tree refer to the same names: a keyword or positional pattern field,
    /// `x op= e` or `x = x op e`.
    #[test]
    fn spellings_agree() {
        let a = "def f(r: Result[int, str]) -> int:\n    match r:\n        case Ok(v):\n\
                 \x20           return v\n        case Err(error=e):\n            return 0\n\n\
                 def g(x: float) -> float:\n    x **= 2.0\n    return x\n";
        let b = "def f(r: Result[int, str]) -> int:\n    match r:\n        case Ok(v):\n\
                 \x20           return v\n        case Err(e):\n            return 0\n\n\
                 def g(x: float) -> float:\n    x = x ** 2.0\n    return x\n";
        let (ra, rb) = (
            of(&yan_yag::parse("a.yag", a, false).0.expect("parses")),
            of(&yan_yag::parse("b.yag", b, false).0.expect("parses")),
        );
        assert_eq!(ra.names, rb.names);
        assert!(ra.pow && rb.pow);
        assert!(!ra.names.contains("error"));
    }
}
