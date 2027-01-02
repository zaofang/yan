//! Yan IR as written in `.yir` text (spec 3.5).
//!
//! Built-in type constructors (`List`, `Map`, `Array`, scalars, ...) are ordinary named types
//! here; the validator gives them meaning.

use yan_diag::Span;

pub type Name = String;
pub type Path = Vec<Name>;

/// Who may name an item: its module, its package, or dependents too (RFC 0084 D3).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Vis {
    #[default]
    Private,
    Pkg,
    Pub,
}

impl Vis {
    /// Part of the exported API.
    pub fn is_pub(self) -> bool {
        self == Vis::Pub
    }

    /// The source prefix, with its trailing space.
    pub fn prefix(self) -> &'static str {
        match self {
            Vis::Private => "",
            Vis::Pkg => "pkg ",
            Vis::Pub => "pub ",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Module {
    pub header: Vec<String>,
    pub path: Path,
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Item {
    pub attrs: Vec<Attr>,
    pub kind: ItemKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Attr {
    pub name: Name,
    pub args: Option<Vec<AttrArg>>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AttrArg {
    pub name: Option<Name>,
    pub value: ConstVal,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ItemKind {
    Fn(FnDef),
    Gen(FnDef),
    /// Optimized Yan Core only (R772).
    Inst(Inst),
    Record(Record),
    Sum(Sum),
    Newtype(Newtype),
    Trait(Trait),
    Impl(Impl),
    Const(Const),
    Lazy(Lazy),
    Test(Test),
    Extern(Extern),
}

/// A function, generator or trait signature. Signatures have a one-name path and may lack a body.
#[derive(Clone, Debug, PartialEq)]
pub struct FnDef {
    pub vis: Vis,
    pub is_unsafe: bool,
    pub path: Path,
    /// The first token of `path`.
    pub name_span: Span,
    pub tparams: Vec<TParam>,
    pub params: Vec<Param>,
    pub ret: Type,
    pub from: Vec<Name>,
    pub fail: Option<Type>,
    pub contracts: Vec<Contract>,
    pub body: Option<Block>,
}

/// `inst fn id[i64](...)`: a generic `fn` specialized to concrete arguments. `def` has no type
/// parameters.
#[derive(Clone, Debug, PartialEq)]
pub struct Inst {
    pub args: Vec<TArg>,
    pub def: FnDef,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Conv {
    Let,
    Inout,
    Sink,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Param {
    Value {
        comptime: bool,
        conv: Conv,
        name: Name,
        ty: Type,
    },
    Cap {
        name: Name,
        ty: Named,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum Contract {
    Requires(Expr),
    Ensures(Expr),
    Decreases(Vec<Expr>),
    /// `example E [panics kind ["text"]]`: with `panics`, `E` must panic with that kind and a
    /// message containing the text (RFC 0128 D1).
    Example(Expr, Option<ExamplePanics>),
    /// `cost steps <= a, alloc <= b` (R610); either bound may be left out.
    Cost {
        steps: Option<Expr>,
        alloc: Option<Expr>,
    },
}

/// The `panics kind ["text"]` end of an `example` (RFC 0128 D1): a kind of 8.3 and a text the
/// panic message must contain.
#[derive(Clone, Debug, PartialEq)]
pub struct ExamplePanics {
    pub kind: Name,
    /// The kind name as written.
    pub span: Span,
    pub message: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Record {
    pub vis: Vis,
    pub path: Path,
    pub tparams: Vec<TParam>,
    pub fields: Vec<Field>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Field {
    pub attrs: Vec<Attr>,
    pub vis: Vis,
    pub name: Name,
    pub ty: Type,
    pub default: Option<ConstVal>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Sum {
    pub vis: Vis,
    pub path: Path,
    pub tparams: Vec<TParam>,
    pub variants: Vec<Variant>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Variant {
    pub name: Name,
    pub fields: Option<Vec<Field>>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Newtype {
    pub vis: Vis,
    pub path: Path,
    pub tparams: Vec<TParam>,
    pub ty: Type,
    pub pred: Option<Expr>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Trait {
    /// `unsafe trait` (10.2, R1288).
    pub is_unsafe: bool,
    pub vis: Vis,
    pub path: Path,
    pub tparams: Vec<TParam>,
    /// The supertraits (10.2, RFC 0112), in written order.
    pub supers: Vec<Named>,
    pub assoc: Vec<Name>,
    pub sigs: Vec<FnDef>,
    /// The `derived` block (10.4, RFC 0106): method definitions in impl form.
    pub derived: Option<Vec<FnDef>>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Impl {
    pub is_unsafe: bool,
    /// The type parameters the impl ranges over (10.2, RFC 0114).
    pub tparams: Vec<TParam>,
    pub trait_: Named,
    pub for_ty: Type,
    pub assoc: Vec<(Name, Type)>,
    pub fns: Vec<FnDef>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Const {
    pub vis: Vis,
    pub path: Path,
    pub ty: Type,
    pub value: ConstVal,
}

/// `lazy Path: Type = Path`: a top-level `Lazy` whose initializer is the function `init`, read by
/// calling the item (R1325).
#[derive(Clone, Debug, PartialEq)]
pub struct Lazy {
    pub vis: Vis,
    pub path: Path,
    pub ty: Type,
    pub init: Path,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Test {
    pub path: Path,
    pub body: Block,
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
        attrs: Vec<Attr>,
        safe: bool,
        name: Name,
        params: Vec<XParam>,
        variadic: bool,
        ret: Type,
        from: Vec<Name>,
        uses_none: bool,
        nonblocking: bool,
    },
    Type {
        name: Name,
        drop: Path,
    },
    Static {
        safe: bool,
        name: Name,
        ty: Type,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum XParam {
    Value {
        name: Name,
        ty: Type,
    },
    Callback {
        name: Name,
        escaping: bool,
        ty: FnType,
    },
    /// A C integer parameter bound to the common length of view parameters of the same item,
    /// `count: u32 = len(params)` (12.5, #2191 D1): a call never passes it; the backends fill it.
    Count {
        name: Name,
        ty: Type,
        views: Vec<Name>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct TParam {
    pub comptime: bool,
    pub name: Name,
    pub kind: Kind,
    /// Each bound is a trait at its type arguments (10.1).
    pub bounds: Vec<Named>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Type,
    Nat,
    Dim,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TArg {
    Type(Type),
    Nat(String),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Named {
    pub path: Path,
    pub args: Vec<TArg>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Named(Named),
    Tuple(Vec<Type>),
    Dyn(Named),
    Fn(FnType),
    Refined {
        name: Name,
        ty: Box<Type>,
        pred: Expr,
    },
    /// Anonymous error union; only after `fail`.
    Union(Vec<Type>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FnType {
    /// `par Fn(..)`: a closure of this type may run in several tasks at once (R436).
    pub par: bool,
    /// `once Fn(..)`: a call consumes the value, as if it were passed `sink` (R815).
    pub once: bool,
    pub params: Vec<(Conv, Type)>,
    pub ret: Box<Type>,
    pub uses: Option<CapSet>,
    pub fail: Option<Box<Type>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CapSet {
    None,
    Names(Vec<Name>),
}

#[derive(Debug, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
}

impl Block {
    pub fn into_stmts(mut self) -> Vec<Stmt> {
        std::mem::take(&mut self.stmts)
    }

    /// Whether this is a binding of `alloc` and nothing else: the body of an `unsafe` block that is
    /// there for the binding alone (R1612).
    pub fn binds_alloc(&self) -> bool {
        matches!(&self.stmts[..], [Stmt { kind: StmtKind::With { name, .. }, .. }] if name == "alloc")
    }
}

impl Clone for Block {
    fn clone(&self) -> Self {
        let mut pending = Vec::new();
        let mut block = self;
        while let Some((
            Stmt {
                kind:
                    StmtKind::If {
                        cond,
                        then,
                        els: Some(next),
                    },
                span,
            },
            prefix,
        )) = block.stmts.split_last()
        {
            pending.push((prefix.to_vec(), cond.clone(), then.clone(), *span));
            block = next;
        }
        let mut result = Self {
            stmts: block.stmts.clone(),
        };
        while let Some((mut stmts, cond, then, span)) = pending.pop() {
            stmts.push(Stmt {
                kind: StmtKind::If {
                    cond,
                    then,
                    els: Some(result),
                },
                span,
            });
            result = Self { stmts };
        }
        result
    }
}

impl Drop for Block {
    fn drop(&mut self) {
        // Lowering represents flat elif chains as tail if statements in successive else blocks.
        // Dismantle that spine iteratively, including when dropping a canonicalized copy.
        let mut stmts = std::mem::take(&mut self.stmts);
        while let Some(Stmt {
            kind: StmtKind::If {
                els: Some(next), ..
            },
            ..
        }) = stmts.last_mut()
        {
            let rest = std::mem::take(&mut next.stmts);
            stmts = rest;
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StmtKind {
    Let {
        mutable: bool,
        pat: Pat,
        pat_span: Span,
        ty: Type,
        rhs: Rhs,
        rhs_span: Span,
    },
    Assign {
        place: Place,
        /// The parts at or below `place` that its old value lacks, as in [`Dropped`]: the write
        /// drops what else it held. Only optimized Yan Core names parts.
        moved: Vec<Part>,
        rhs: Rhs,
        rhs_span: Span,
    },
    If {
        cond: Atom,
        then: Block,
        els: Option<Block>,
    },
    Match {
        scrutinee: Atom,
        arms: Vec<(Pat, Block)>,
    },
    Loop {
        label: Name,
        invariants: Vec<Expr>,
        decreases: Vec<Expr>,
        body: Block,
    },
    Break {
        label: Name,
        value: Option<Atom>,
    },
    Continue {
        label: Name,
    },
    Jp {
        name: Name,
        params: Vec<Param>,
        body: Block,
    },
    Jump {
        name: Name,
        args: Vec<Atom>,
    },
    Ret(Atom),
    Fail(Atom),
    Yield(Atom),
    Become(Call),
    With {
        name: Name,
        dyn_: bool,
        handler: Atom,
        body: Block,
    },
    /// A cancel scope: `at` is a `MonoInstant`; blocking operations in `body` fail with `Timeout`
    /// once it passes, and the earliest enclosing deadline wins (9.4).
    Deadline {
        at: Atom,
        body: Block,
        /// `shield at { ... }`: the body runs to `at` instead of the earliest enclosing deadline
        /// and holds the cancellation of enclosing scopes (9.4, R811).
        shield: bool,
    },
    Par {
        concurrent: bool,
        blocks: Vec<Block>,
    },
    ComptimeFor {
        name: Name,
        ty: Type,
        iter: Atom,
        body: Block,
    },
    ComptimeIf {
        cond: Atom,
        then: Block,
        els: Option<Block>,
    },
    Assert(Expr),
    Unreachable,
    Unsafe(Block),
    Asm {
        template: String,
        operands: Vec<AsmOperand>,
    },
    Drop(Dropped),
    Reuse {
        name: Name,
        ctor: Ctor,
    },
    Rhs(Rhs),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Rhs {
    Atom(Atom),
    Call(Call),
    /// `Call?`, optionally `via` a `From` conversion. `drops` are dropped on the failing edge
    /// before the function returns; only optimized Yan Core has any.
    Propagate {
        call: Call,
        via: Option<Path>,
        drops: Vec<Dropped>,
    },
    Try(Call),
    Ctor(Ctor),
    Proj(Place),
    Copy(Place),
    Move(Place),
    /// `dyn copy p` or `dyn move p`: the value boxed as the `dyn Trait` the `let` declares
    /// (R1004, RFC 0127 D1).
    Dyn {
        copy: bool,
        place: Place,
    },
    /// `widen copy p` or `widen move p`: the value at the type the `let` declares, which differs
    /// from the place's only where a newtype stands for its base (R1266, RFC 0134 D3).
    Widen {
        copy: bool,
        place: Place,
    },
    Closure(Box<Closure>),
}

/// What a drop drops: a local, except its parts that were moved out of it,
/// `drop r except (a.b, c if _q1)`. Only optimized Yan Core names parts.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Dropped {
    pub name: Name,
    pub except: Vec<Part>,
}

/// A part of a local that was moved out on every path, or, with a flag, where the flag is false.
/// A path through a sum starts with the variant.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Part {
    pub path: Vec<Name>,
    pub flag: Option<Name>,
}

impl From<Name> for Dropped {
    fn from(name: Name) -> Self {
        let except = Vec::new();
        Dropped { name, except }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Call {
    pub path: Path,
    pub span: Span,
    pub targs: Vec<TArg>,
    pub args: Vec<Arg>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
/// The span is the argument's first token.
pub enum Arg {
    Value(Conv, Atom, Span),
    /// `inout` of a field or element of a binding (RFC 0191 D1); `inout x` of a whole binding is
    /// a `Value`, so each argument has one form.
    Place(Place, Span),
    Cap(Name, Span),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ctor {
    Named {
        path: Path,
        targs: Vec<TArg>,
        fields: Vec<(Name, Atom)>,
    },
    Tuple(Vec<Atom>),
}

impl Ctor {
    /// The atom of field `k` of a named constructor, or of element `k` of a tuple.
    pub fn atom(&self, k: usize) -> &Atom {
        match self {
            Ctor::Named { fields, .. } => &fields[k].1,
            Ctor::Tuple(xs) => &xs[k],
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub root: Name,
    pub root_span: Span,
    pub projs: Vec<Proj>,
}

impl Rhs {
    /// The place that is read, copied or moved.
    pub fn place(&self) -> Option<&Place> {
        match self {
            Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) => Some(p),
            Rhs::Dyn { place, .. } | Rhs::Widen { place, .. } => Some(place),
            _ => None,
        }
    }

    pub fn place_mut(&mut self) -> Option<&mut Place> {
        match self {
            Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) => Some(p),
            Rhs::Dyn { place, .. } | Rhs::Widen { place, .. } => Some(place),
            _ => None,
        }
    }
}

impl Place {
    /// The types that the place names: those of the keys it looks for.
    pub fn types(&self) -> impl Iterator<Item = &Type> {
        self.projs.iter().filter_map(|p| match p {
            Proj::Entry(_, t) => Some(t),
            Proj::Field(..) | Proj::Index(_) => None,
        })
    }

    pub fn types_mut(&mut self) -> impl Iterator<Item = &mut Type> {
        self.projs.iter_mut().filter_map(|p| match p {
            Proj::Entry(_, t) => Some(t),
            Proj::Field(..) | Proj::Index(_) => None,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Proj {
    Field(Name, Span),
    Index(Atom),
    /// `m[key k: K]`: the value that a map with keys of type `K` holds under `k`, where the map
    /// keeps it (RFC 0280).
    Entry(Atom, Type),
}

impl Proj {
    /// The operand that the projection reads: an index or a key.
    pub fn operand(&self) -> Option<&Atom> {
        match self {
            Proj::Field(..) => None,
            Proj::Index(a) | Proj::Entry(a, _) => Some(a),
        }
    }

    pub fn operand_mut(&mut self) -> Option<&mut Atom> {
        match self {
            Proj::Field(..) => None,
            Proj::Index(a) | Proj::Entry(a, _) => Some(a),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Closure {
    /// Marked `once`: a call consumes it, and its body may consume what it captures (R816).
    pub once: bool,
    pub captures: Vec<(Conv, Name, Span)>,
    pub params: Vec<Param>,
    pub ret: Type,
    pub uses: Option<CapSet>,
    pub fail: Option<Type>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Pat {
    Wild,
    Lit(Literal),
    Bind(Name),
    /// `rest` is the trailing `..` of a record pattern.
    Ctor {
        path: Path,
        fields: Option<(Vec<(Name, Pat)>, bool)>,
    },
    Tuple(Vec<Pat>),
    Or(Vec<Pat>),
    Range(Literal, Literal),
    /// `rest` is `Some(binding)` when the pattern ends in `..` or `.. name`.
    Slice {
        elems: Vec<Pat>,
        rest: Option<Option<Name>>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Atom {
    Name(Name, Span),
    Lit(Literal, Span),
}

impl Atom {
    pub fn span(&self) -> Span {
        match self {
            Atom::Name(_, s) | Atom::Lit(_, s) => *s,
        }
    }
}

/// Pure expressions, used only in contracts and predicates.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Atom(Atom),
    Call(Call),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Literal {
    Int(String),
    Float(String),
    Str(String),
    Char(char),
    Bool(bool),
    Unit,
}

impl Literal {
    /// The type a literal has where nothing else gives it one, as `type_text` prints it: an
    /// integer is `i64` and a float `f64`.
    pub fn type_text(&self) -> &'static str {
        match self {
            Literal::Int(_) => "i64",
            Literal::Float(_) => "f64",
            Literal::Str(_) => "Str",
            Literal::Char(_) => "char",
            Literal::Bool(_) => "bool",
            Literal::Unit => "Unit",
        }
    }
}

/// An integer literal's text as its sign and magnitude: an optional `-`, then decimal, `0x`,
/// `0o` or `0b` digits with underscores; `None` when the magnitude does not fit 128 bits.
pub fn int_parts(s: &str) -> Option<(bool, u128)> {
    let t = s.replace('_', "");
    let (neg, t) = match t.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, t.as_str()),
    };
    let (radix, digits) = match t.get(..2) {
        Some("0x" | "0X") => (16, &t[2..]),
        Some("0o" | "0O") => (8, &t[2..]),
        Some("0b" | "0B") => (2, &t[2..]),
        _ => (10, t),
    };
    Some((neg, u128::from_str_radix(digits, radix).ok()?))
}

/// The value of an integer literal's text, or `None` outside `i128`. The magnitude is read
/// unsigned and negated with a check, so `-2**127` (`int128`'s minimum) is in range (#2921).
/// Every backend reads literals through this one function, or [`uint128_value`] at `uint128`.
pub fn int_value(s: &str) -> Option<i128> {
    match int_parts(s)? {
        (true, v) => 0i128.checked_sub_unsigned(v),
        (false, v) => i128::try_from(v).ok(),
    }
}

/// The value of a `uint128` literal's text, `0` to `2**128 - 1`; `None` for a negative literal
/// other than `-0` or a larger one (#2923).
pub fn uint128_value(s: &str) -> Option<u128> {
    match int_parts(s)? {
        (false, v) | (true, v @ 0) => Some(v),
        (true, _) => None,
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ConstVal {
    Lit(Literal),
    Path {
        path: Path,
        fields: Option<Vec<(Name, ConstVal)>>,
    },
    List(Vec<ConstVal>),
    Tuple(Vec<ConstVal>),
    /// `rows(0, halo = 1)`: a constructor applied to constants (`@access` regions, RFC 0052,
    /// R982).
    Call(Path, Vec<AttrArg>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AsmDir {
    In,
    Out,
    Inout,
    Lateout,
}

#[derive(Clone, Debug, PartialEq)]
pub enum AsmReg {
    Class(Name),
    Explicit(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum AsmOperand {
    Reg {
        dir: AsmDir,
        reg: AsmReg,
        value: Atom,
    },
    ClobberAbi(String),
    Options(Vec<Name>),
}

#[cfg(test)]
mod int_value_tests {
    use super::int_value;

    #[test]
    fn reads_int128_extremes() {
        assert_eq!(
            int_value("-170141183460469231731687303715884105728"),
            Some(i128::MIN)
        );
        assert_eq!(
            int_value("170141183460469231731687303715884105727"),
            Some(i128::MAX)
        );
        assert_eq!(int_value("170141183460469231731687303715884105728"), None);
        assert_eq!(int_value("-170141183460469231731687303715884105729"), None);
        assert_eq!(
            int_value("-0x8000_0000_0000_0000_0000_0000_0000_0000"),
            Some(i128::MIN)
        );
        assert_eq!(int_value("0b101"), Some(5));
        assert_eq!(int_value("-0o17"), Some(-15));
        assert_eq!(int_value("1_000"), Some(1000));
        assert_eq!(int_value("-"), None);
        assert_eq!(int_value("--1"), None);
    }

    #[test]
    fn reads_uint128_range() {
        use super::uint128_value;
        let max = "340282366920938463463374607431768211455";
        assert_eq!(uint128_value(max), Some(u128::MAX));
        assert_eq!(
            uint128_value("340282366920938463463374607431768211456"),
            None
        );
        assert_eq!(
            uint128_value("0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffff"),
            Some(u128::MAX)
        );
        assert_eq!(uint128_value("-1"), None);
        assert_eq!(uint128_value("-0"), Some(0));
        assert_eq!(super::int_value(max), None);
    }
}
