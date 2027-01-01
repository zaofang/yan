//! High-level IR (22.2): the surface-neutral tree every surface lowers to and yan-elab lowers.
//! Built-in types carry their Yan Core names (16.3); surfaces desugar their own forms before HIR
//! (R558). Spans are the first token of each node.

mod claim;
pub mod doc;
pub mod in_module;
pub mod raise;

use std::sync::Arc;

pub use yan_core::ast::Vis;
use yan_diag::Span;

pub type Name = String;
pub type Path = Vec<Name>;

#[derive(Clone, Debug, PartialEq)]
pub struct Module {
    /// Leading comment lines, kept by the printer (conformance headers).
    pub header: Vec<String>,
    pub attrs: Vec<Decorator>,
    pub doc: Option<doc::Doc>,
    pub items: Vec<Item>,
    /// `pub use path.item as name` (RFC 0084 D5): aliases in the module's name table.
    pub reexports: Vec<Reexport>,
}

/// An alias a module exports for a name it can reach; it is the target, not a new item.
#[derive(Clone, Debug, PartialEq)]
pub struct Reexport {
    pub name: Name,
    /// The target as written, rooted at the module's own package.
    pub path: Path,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Decorator {
    pub path: Path,
    pub args: Option<Vec<Arg>>,
    /// From the `@` to the end of the line; the default for a decorator no source wrote.
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Item {
    pub decorators: Vec<Decorator>,
    pub vis: Vis,
    pub kind: ItemKind,
    pub span: Span,
    pub name_span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ItemKind {
    Func(FuncDef),
    Lemma(FuncDef),
    /// A free subscript, used as `x.name(args)` in place position (4.4, R1006).
    Sub(FuncDef),
    /// Source lines raise prints as they are: an erased lemma (R870).
    Verbatim(String),
    Record(Record),
    Type(TypeDef),
    Trait(Trait),
    Impl(Impl),
    Const {
        name: Name,
        ty: Type,
        value: Expr,
    },
    /// Yan's `unsafe extern "C" lib name link "x"` (12.1).
    Extern(Extern),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Extern {
    pub abi: String,
    pub lib: Name,
    pub link: Option<String>,
    pub items: Vec<XItem>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum XItem {
    Fn {
        /// Only `@access` claims (RFC 0052); Core carries them as [`yan_core::ast::Attr`].
        attrs: Vec<Decorator>,
        safe: bool,
        name: Name,
        name_span: Span,
        params: Vec<XParam>,
        variadic: bool,
        ret: Option<(Type, Span)>,
        uses_none: bool,
        nonblocking: bool,
    },
    Static {
        safe: bool,
        name: Name,
        ty: Type,
        ty_span: Span,
    },
    Type {
        name: Name,
        drop: Name,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Callback {
    Scoped,
    Escaping,
}

#[derive(Clone, Debug, PartialEq)]
pub struct XParam {
    pub name: Name,
    pub callback: Option<Callback>,
    pub ty: Type,
    pub ty_span: Span,
    /// `= len(v, ...)`, binding a count to view parameters of the item (12.5); elaboration
    /// rejects any other default.
    pub default: Option<Expr>,
}

impl ItemKind {
    pub fn name(&self) -> &str {
        match self {
            ItemKind::Func(f) | ItemKind::Lemma(f) | ItemKind::Sub(f) => &f.name,
            ItemKind::Record(r) => &r.name,
            ItemKind::Type(t) => &t.name,
            ItemKind::Trait(t) => &t.name,
            ItemKind::Impl(_) => "impl",
            ItemKind::Verbatim(_) => "lemma",
            ItemKind::Const { name, .. } => name,
            ItemKind::Extern(x) => &x.lib,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct FuncDef {
    /// The `unsafe` keyword of an `unsafe fn`: callers discharge its `pre` contracts (RFC 0076).
    pub unsafe_at: Option<Span>,
    pub name: Name,
    pub name_span: Span,
    pub tparams: Vec<TParam>,
    pub params: Vec<Param>,
    pub ret: Option<RetType>,
    pub uses: Option<Uses>,
    /// `None` for a trait signature written `: ...`.
    pub body: Option<Body>,
    /// A non-`pub` Yan function that omits `fail`: the elaborator infers it (15.3).
    pub infer_fail: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RetType {
    pub ty: Option<Type>,
    pub fail: Vec<Type>,
    pub from: Vec<Name>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Uses {
    None,
    Caps(Vec<CapRef>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct CapRef {
    pub path: Path,
    pub alias: Option<Name>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TParam {
    Type { name: Name, bounds: Vec<Bound> },
    Value { name: Name, ty: Type },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Bound {
    Path { path: Path, args: Vec<Type> },
    Nat,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conv {
    Var,
    Take,
    Ghost,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Param {
    Value {
        conv: Option<Conv>,
        name: Name,
        span: Span,
        ty: Type,
        default: Option<Expr>,
    },
    Slash,
    Pack {
        name: Name,
        ty: Type,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Body {
    pub doc: Option<doc::Doc>,
    pub contracts: Vec<Contract>,
    pub stmts: Vec<Stmt>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Contract {
    Pre(Expr),
    Post(Expr),
    Decreases(Expr),
    /// `cost steps <= A, alloc <= B` (R610); either bound may be left out.
    Cost {
        steps: Option<Expr>,
        alloc: Option<Expr>,
    },
    Ex {
        expr: Expr,
        with: Vec<(Name, Expr)>,
        /// `ex E panics kind "text"`: the example passes when `E` panics (RFC 0128 D1).
        panics: Option<ExPanics>,
    },
}

/// The `panics kind ["text"]` end of an `ex` line (RFC 0128 D1): the kind of 8.3 the example's
/// expression must panic with, and a text its panic message must contain.
#[derive(Clone, Debug, PartialEq)]
pub struct ExPanics {
    pub kind: Name,
    /// The kind name as written.
    pub span: Span,
    pub message: Option<String>,
}

impl From<&yan_core::ast::ExamplePanics> for ExPanics {
    /// Yan Core's `example E panics kind ["text"]` (3.5) as the end of an `ex` line.
    fn from(p: &yan_core::ast::ExamplePanics) -> ExPanics {
        ExPanics {
            kind: p.kind.clone(),
            span: p.span,
            message: p.message.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Record {
    pub name: Name,
    pub tparams: Vec<TParam>,
    pub doc: Option<doc::Doc>,
    pub fields: Vec<Field>,
    /// The number of leading fields before a `/`: positional-only (R437).
    pub positional: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Field {
    pub decorators: Vec<Decorator>,
    pub vis: Vis,
    pub name: Name,
    pub ty: Type,
    /// The type annotation as written; the default span when the field has no source.
    pub ty_span: Span,
    pub default: Option<Expr>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeDef {
    pub name: Name,
    pub tparams: Vec<TParam>,
    pub rhs: TypeRhs,
    pub where_: Option<Expr>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeRhs {
    Sum(Vec<Variant>),
    Alias(Vec<Type>),
    Caps(Vec<CapRef>),
    Newtype(Type),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Variant {
    pub decorators: Vec<Decorator>,
    pub name: Name,
    /// The name as written; the default span when the variant has no source.
    pub name_span: Span,
    pub fields: Vec<Field>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Trait {
    /// `unsafe trait` (10.2, R1288): its impls are `unsafe impl`.
    pub unsafe_: bool,
    pub name: Name,
    pub tparams: Vec<TParam>,
    /// The supertraits (10.2, RFC 0112), in written order.
    pub supers: Vec<Bound>,
    pub doc: Option<doc::Doc>,
    pub assoc: Vec<Name>,
    pub sigs: Vec<(Vec<Decorator>, FuncDef)>,
    /// The `derived` block (10.4, RFC 0106): the methods of the impl each `@derive` produces,
    /// with `Self` still unbound.
    pub derived: Option<Vec<(Vec<Decorator>, FuncDef)>>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Impl {
    /// `unsafe impl` (10.2, R1288).
    pub unsafe_: bool,
    /// The type parameters the impl ranges over (10.2, RFC 0114).
    pub tparams: Vec<TParam>,
    pub trait_: Path,
    pub args: Vec<Type>,
    pub for_ty: Type,
    pub assoc: Vec<(Name, Type)>,
    pub fns: Vec<(Vec<Decorator>, FuncDef)>,
    /// `sub` items (4.4, R457): inlined at each use, never lowered on their own.
    pub subs: Vec<(Vec<Decorator>, FuncDef)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    /// Built-in and user types alike, built-ins by their Yan Core names: `List[i64]` is `List` with
    /// one argument, `Option[T]` is an optional.
    Named {
        path: Path,
        args: Vec<TArg>,
    },
    Callable {
        par: bool,
        /// `once Callable[..]`: a call consumes the value (R815).
        once: bool,
        params: Vec<Type>,
        ret: Box<Type>,
        fail: Vec<Type>,
        /// The capabilities written after `uses`, none when none is; `uses none` is the one
        /// name `none`.
        uses: Vec<Name>,
    },
    /// A type function applied in type position, `session.protocol("...")` (10.4): its
    /// arguments are stage-0 expressions.
    Call {
        path: Path,
        args: Vec<Arg>,
    },
    /// `dyn Path`: a trait object type (7.3, 10).
    Dyn {
        path: Path,
        args: Vec<TArg>,
    },
    None,
}

impl Type {
    /// A bare, unqualified type name with no arguments.
    pub fn bare(name: &str) -> Type {
        Type::Named {
            path: vec![name.to_owned()],
            args: Vec::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum TArg {
    Type(Type),
    Int(String),
    /// An error union in `Result[T, A | B]`, or a dimension in `Quantity[T, m / s]`.
    Text(String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StmtKind {
    Expr(Expr),
    /// `targets` is one expression or a tuple of them.
    Assign {
        target: Expr,
        ty: Option<Type>,
        value: Expr,
    },
    AugAssign {
        target: Expr,
        op: &'static str,
        value: Expr,
    },
    Ghost {
        name: Name,
        ty: Option<Type>,
        value: Expr,
    },
    /// Yan's `let` and `var` (15.3): declared mutability instead of R421's inference.
    Bind {
        mutable: bool,
        target: Name,
        target_span: Span,
        ty: Option<Type>,
        value: Expr,
    },
    Return(Option<Expr>),
    /// `yield p` in a subscript body (4.4, R457).
    Yield(Expr),
    Become(Expr),
    Fail(Expr),
    Break,
    Continue,
    BreakTo(Name),
    ContinueTo(Name),
    Pass,
    Assert(Expr),
    Unreachable,
    Reveal(Path),
    /// Yan's `unsafe` block (12).
    Unsafe(Vec<Stmt>),
    /// Yan's `#if` (10.4): only the taken branch is checked.
    StageIf {
        cond: Expr,
        then: Vec<Stmt>,
        els: Option<Vec<Stmt>>,
    },
    /// Yan's `#for`: unrolled over a stage-0 sequence.
    StageFor {
        target: Name,
        iter: Expr,
        body: Vec<Stmt>,
    },
    /// `asm(template, operands...)` inside `unsafe` (12.9).
    Asm {
        template: String,
        args: Vec<AsmArg>,
    },
    If {
        arms: Vec<(Expr, Block)>,
        els: Option<Block>,
    },
    While {
        label: Option<Name>,
        cond: Expr,
        contracts: Vec<LoopContract>,
        body: Vec<Stmt>,
    },
    For {
        label: Option<Name>,
        target: Vec<Name>,
        iter: Expr,
        contracts: Vec<LoopContract>,
        body: Vec<Stmt>,
    },
    Match {
        scrutinee: Expr,
        cases: Vec<Case>,
    },
    With {
        kind: WithKind,
        body: Block,
    },
    Par {
        concurrent: bool,
        limit: Option<Expr>,
        body: ParBody,
    },
    /// 15.3: the first ready arm in source order wins.
    Select(Vec<SelectArm>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct SelectArm {
    /// The channel operation, `after(d)` or `deadline(t)`.
    pub op: Expr,
    /// The pattern after `is`.
    pub pat: Option<Pat>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum AsmReg {
    Class(Name),
    /// An explicit register, with the span of its string literal.
    Explicit(String, Span),
}

#[derive(Clone, Debug, PartialEq)]
pub enum AsmArg {
    Operand {
        dir: Name,
        reg: AsmReg,
        value: Expr,
    },
    Typed {
        dir: Name,
        reg: AsmReg,
        name: Name,
        ty: Type,
    },
    ClobberAbi(String),
    Option(Name),
}

#[derive(Clone, Debug, PartialEq)]
pub enum LoopContract {
    Invariant(Expr),
    Decreases(Expr),
}

/// A block written on its header line (`if c: return x`) or indented below it.
#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub inline: bool,
    pub stmts: Vec<Stmt>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Case {
    pub pat: Pat,
    /// The pattern's first token.
    pub span: Span,
    pub guard: Option<Expr>,
    /// Alternatives may keep the same body until a pass edits it in its local scope.
    pub body: Arc<Block>,
}

impl Case {
    pub fn body_mut(&mut self) -> &mut Block {
        Arc::make_mut(&mut self.body)
    }
}

/// `m.lock()`: a `with` over it binds a guard for the block (R1036), not a handler.
pub fn is_lock_call(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call(f, args)
        if args.is_empty() && matches!(&f.kind, ExprKind::Attr(_, op, _) if op == "lock"))
}

pub fn is_try_lock_call(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call(f, args)
        if args.is_empty() && matches!(&f.kind, ExprKind::Attr(_, op, _) if op == "try_lock"))
}

#[derive(Clone, Debug, PartialEq)]
pub enum WithKind {
    Bind(Name, Expr),
    Deadline(Expr),
    Timeout(Expr),
    /// `with shield(d):` holds enclosing cancellation for the block, which runs under its own
    /// deadline `d` from entry (9.4, R811). Core form: `shield at { ... }`.
    Shield(Expr),
    /// `with supervisor(spec):` binds the supervisor of the actors started in the body (9.6).
    Supervisor(Expr),
}

#[derive(Clone, Debug, PartialEq)]
pub enum ParBody {
    Block(Vec<Stmt>),
    For {
        target: Vec<Name>,
        iter: Expr,
        contracts: Vec<LoopContract>,
        body: Vec<Stmt>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Pat {
    Wild,
    Lit(Expr),
    /// A name, a qualified constant, or a class pattern when `args` is present.
    Path {
        path: Path,
        args: Option<Vec<(Option<Name>, Pat)>>,
    },
    Tuple(Vec<Pat>),
    As(Box<Pat>, Name),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    /// Written inside parentheses; the printer recomputes parentheses, E101 reads this.
    pub paren: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
    Int(String),
    Float(String),
    /// For prefix `b` each char of `value` is one byte, U+0000 to U+00FF ([`byte_string`]).
    Str {
        prefix: String,
        value: String,
    },
    Char(char),
    Bool(bool),
    None,
}

#[derive(Clone, Debug, PartialEq)]
pub enum FPiece {
    Lit(String),
    Expr(Expr, Option<String>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompKind {
    List,
    Set,
    Dict,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Name(Name),
    Lit(Lit),
    FStr {
        template: bool,
        pieces: Vec<FPiece>,
    },
    /// `...`, an unfilled hole.
    Hole,
    Wild,
    Tuple(Vec<Expr>),
    List(Vec<Expr>),
    Set(Vec<Expr>),
    Dict(Vec<(Expr, Expr)>),
    Comp {
        kind: CompKind,
        par: Option<bool>,
        elem: Box<Expr>,
        value: Option<Box<Expr>>,
        target: Vec<Name>,
        iter: Box<Expr>,
        cond: Option<Box<Expr>>,
    },
    /// The span is the attribute name's.
    Attr(Box<Expr>, Name, Span),
    /// Yan's `x.(f)` (10.4): the field of `x` that the stage-0 `FieldInfo` `f` names. Elaboration
    /// rewrites it to `Attr` before anything is checked (RFC 0103 D6).
    Reflect(Box<Expr>, Name),
    Call(Box<Expr>, Vec<Arg>),
    Index(Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, [Option<Box<Expr>>; 3], bool),
    Try(Box<Expr>),
    Unary(&'static str, Box<Expr>),
    Not(Box<Expr>),
    Binary(&'static str, Box<Expr>, Box<Expr>),
    Compare(&'static str, Box<Expr>, Box<Expr>),
    Cond {
        then: Box<Expr>,
        cond: Box<Expr>,
        els: Box<Expr>,
    },
    Fallback(Box<Expr>, Box<Fallback>),
    Lambda(Vec<Name>, Box<Expr>),
    /// Yan's `try e`: the failure as a `Result` value.
    Reify(Box<Expr>),
    /// `e as T`.
    Cast(Box<Expr>, Type),
    /// Yan's `#e`: evaluated at stage 0 (10.4).
    Stage(Box<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Fallback {
    Value(Expr),
    Bind(Name, Expr),
    Return(Option<Expr>),
    Fail(Expr),
    Break,
    Continue,
    /// A block that ends by exiting, with the failure's name when it binds one.
    Block(Option<Name>, Vec<Stmt>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arg {
    pub name: Option<Name>,
    pub kind: ArgKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ArgKind {
    Expr(Expr),
    /// `&place`, an inout argument.
    Ref(Expr),
    Become(Expr),
}

/// Decodes the body of a `b"..."` literal (R1245): printable ASCII stands for itself, and the
/// escapes are `\xNN`, `\n`, `\t`, `\r`, `\\`, `\"` and `\'`. Each char of the result is one
/// byte, U+0000 to U+00FF. `Err` holds the first character or escape that is neither.
pub fn byte_string(body: &str) -> Result<String, String> {
    let mut out = String::with_capacity(body.len());
    let mut cs = body.chars();
    while let Some(c) = cs.next() {
        if c != '\\' {
            if !(' '..='~').contains(&c) {
                return Err(c.to_string());
            }
            out.push(c);
            continue;
        }
        let e = cs.next();
        out.push(match e {
            Some('n') => '\n',
            Some('t') => '\t',
            Some('r') => '\r',
            Some(c @ ('\\' | '"' | '\'')) => c,
            Some('x') => {
                let h: String = cs.clone().take(2).collect();
                match u8::from_str_radix(&h, 16) {
                    Ok(b) if h.len() == 2 && h.bytes().all(|b| b.is_ascii_hexdigit()) => {
                        cs.nth(1);
                        char::from(b)
                    }
                    _ => return Err(format!("\\x{h}")),
                }
            }
            Some(c) => return Err(format!("\\{c}")),
            None => return Err("\\".to_owned()),
        });
    }
    Ok(out)
}

/// The source form of one byte of a byte string quoted by `quote`, the inverse of
/// [`byte_string`]: printable ASCII as itself, `\n`, `\t`, `\r`, `\\` and the quote escaped,
/// anything else `\xNN`.
pub fn byte_escape(c: char, quote: char) -> String {
    match c {
        '\n' => "\\n".to_owned(),
        '\t' => "\\t".to_owned(),
        '\r' => "\\r".to_owned(),
        '\\' => "\\\\".to_owned(),
        c if c == quote => format!("\\{c}"),
        ' '..='~' => c.to_string(),
        c => format!("\\x{:02x}", u32::from(c)),
    }
}

/// Calls `f` on each expression directly under `e`, inside closures and comprehensions too; a
/// `Fallback::Block` is statements, and is left out.
pub fn children_mut(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    children_scoped_mut(e, &mut |c, _| f(c));
}

/// `children_mut` with the names `e` binds around each child: a comprehension's targets in its
/// element, value and condition (not its iterable), a closure's parameters in its body, and a
/// fallback's bound name in its handler.
pub fn children_scoped_mut(e: &mut Expr, f: &mut dyn FnMut(&mut Expr, &[Name])) {
    match &mut e.kind {
        ExprKind::Tuple(xs) | ExprKind::List(xs) | ExprKind::Set(xs) => {
            xs.iter_mut().for_each(|x| f(x, &[]))
        }
        ExprKind::FStr { pieces, .. } => {
            for p in pieces {
                if let FPiece::Expr(x, _) = p {
                    f(x, &[]);
                }
            }
        }
        ExprKind::Dict(kvs) => kvs.iter_mut().for_each(|(k, v)| {
            f(k, &[]);
            f(v, &[]);
        }),
        ExprKind::Attr(b, ..)
        | ExprKind::Reflect(b, _)
        | ExprKind::Try(b)
        | ExprKind::Unary(_, b)
        | ExprKind::Not(b)
        | ExprKind::Reify(b)
        | ExprKind::Stage(b)
        | ExprKind::Cast(b, _) => f(b, &[]),
        ExprKind::Lambda(params, b) => f(b, params),
        ExprKind::Comp {
            elem,
            value,
            iter,
            cond,
            target,
            ..
        } => {
            f(elem, target);
            value.iter_mut().for_each(|v| f(v, target));
            f(iter, &[]);
            cond.iter_mut().for_each(|c| f(c, target));
        }
        ExprKind::Fallback(a, fb) => {
            f(a, &[]);
            match &mut **fb {
                Fallback::Value(x) | Fallback::Fail(x) => f(x, &[]),
                Fallback::Bind(n, x) => f(x, std::slice::from_ref(n)),
                Fallback::Return(x) => x.iter_mut().for_each(|x| f(x, &[])),
                Fallback::Break | Fallback::Continue | Fallback::Block(..) => {}
            }
        }
        ExprKind::Call(c, args) => {
            f(c, &[]);
            for a in args {
                match &mut a.kind {
                    ArgKind::Expr(x) | ArgKind::Ref(x) | ArgKind::Become(x) => f(x, &[]),
                }
            }
        }
        ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) | ExprKind::Compare(_, a, b) => {
            f(a, &[]);
            f(b, &[]);
        }
        ExprKind::Cond { then, cond, els } => {
            f(then, &[]);
            f(cond, &[]);
            f(els, &[]);
        }
        ExprKind::Slice(b, parts, _) => {
            f(b, &[]);
            parts.iter_mut().flatten().for_each(|p| f(p, &[]));
        }
        ExprKind::Name(_) | ExprKind::Lit(_) | ExprKind::Hole | ExprKind::Wild => {}
    }
}

#[cfg(test)]
mod byte_string_tests {
    use super::byte_string;

    #[test]
    fn escapes_and_errors() {
        assert_eq!(
            byte_string(r#"a\x00\xff\n\t\r\\\"\'"#).unwrap(),
            "a\0\u{ff}\n\t\r\\\"'"
        );
        assert_eq!(byte_string("é").unwrap_err(), "é");
        assert_eq!(byte_string(r"\q").unwrap_err(), r"\q");
        assert_eq!(byte_string(r"\x4").unwrap_err(), r"\x4");
        assert_eq!(byte_string(r"\x+1").unwrap_err(), r"\x+1");
        assert_eq!(byte_string(r"\0").unwrap_err(), r"\0");
        assert_eq!(byte_string("\t").unwrap_err(), "\t");
    }

    #[test]
    fn escape_inverts_decode() {
        let all: String = (0u8..=255).map(char::from).collect();
        for q in ['"', '\''] {
            let src: String = all.chars().map(|c| super::byte_escape(c, q)).collect();
            assert_eq!(byte_string(&src).unwrap(), all);
        }
    }
}
