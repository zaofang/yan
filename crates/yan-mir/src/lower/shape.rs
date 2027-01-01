//! Yan Core types as native slot shapes.

use super::*;
use yan_core::facts::{Body, Decls};

/// A Yan Core type as scalar slots.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Shape {
    Scalar(Ty),
    Str,
    /// A `bytes` value: a block holding a `Vec<u8>` (`yan_rt::bytes`).
    Bytes,
    /// A `bytearray`: the same block, changed in place.
    ByteArray,
    /// A `bigint`: a block holding its two's-complement bytes, little endian (`yan_rt::bigint`).
    BigInt,
    /// A `Path`: a `Str` block of normalized text, ordered by its parts.
    Path,
    /// A `WindowsPath`: a `Str` block of normalized text, equal, ordered and hashed case-folded.
    WinPath,
    /// A `char`: its code point in one word.
    Char,
    List(Box<Shape>),
    /// A `View[T]` (4.5): the list block it borrows, the index of its first element and its
    /// length. It owns nothing: copying it copies its words, and it has no drop glue. A
    /// `View[u8]` has a fourth word, 1 when the block is a `bytes` block (one byte an element)
    /// and 0 for a list block (one word an element): see [`Shape::byte_elems`].
    View(Box<Shape>),
    /// A `StrView` (4.5): the `Str` block it borrows, the byte offset of its first byte and its
    /// length in bytes, both on char boundaries. Like a `View`, it owns nothing.
    StrView,
    /// A `dict`: a block of entries in insertion order (`yan_rt::map`).
    Map(Box<Shape>, Box<Shape>),
    /// A `heap`: a list block kept as a min-heap (`yan_rt::pq`).
    Heap(Box<Shape>),
    /// A `deque`: a list block that also holds its `maxlen` (`yan_rt::dq`).
    Deque(Box<Shape>),
    Rec(String, Vec<(String, Shape)>),
    Tuple(Vec<Shape>),
    /// A tag slot, then each variant's fields in order.
    Sum(String, Vec<(String, Vec<(String, Shape)>)>),
    /// A closure: its code and its captures' block. `ret` is a `Result` for `fail E`.
    Fn(Vec<Shape>, Box<Shape>),
    /// A `Sender[T]` (true) or `Receiver[T]`, with the canonical element type.
    Chan(Box<Shape>, bool, String),
    /// An `Actor[S]`: the actor's index in `yan_rt::actor`, which the handle does not own.
    Actor(Box<Shape>),
    /// A `Ptr[T]` (6.6): its address, then its provenance (0 for none).
    Ptr,
    /// An `Arena`: a `yan_rt::arena` block that owns every slot `alloc` handed out.
    Arena,
    /// A `Ref[T]`: the address of its slot in an arena; the arena owns it.
    Ref(Box<Shape>),
    /// An `Atomic[T]` of an integer or `bool`: a block of one word, `T` wide at its start.
    Atomic(Ty),
    /// A `Mutex[T]`: a block whose word 0 is the lock flag and whose words from 1 hold `T`.
    Mutex(Box<Shape>),
    /// A `Once[T]`: a block whose word 0 is the state and whose words from 1 hold `T`.
    Once(Box<Shape>),
    /// A `Lazy[T]`: a block of the state, the initializer's code and environment, then `T`.
    Lazy(Box<Shape>),
    /// A `MutexGuard[T]`: the address of its mutex's block; dropping it clears the flag.
    Guard(Box<Shape>),
    /// A `set`: a `yan_rt::map` block whose entries are keys with no value slots.
    Set(Box<Shape>),
    /// A `RawCell[T]` (6.3): the address of an `Alloc` block that holds a `T` as memory does.
    Cell(Box<Shape>),
    /// An `Uninit[T]` (3.5): the address of an `Alloc` block for a `T`.
    Uninit(Box<Shape>),
    /// A recursive type where it recurs: always behind a block, so its slots are its type's.
    Named(Knot),
    /// A field whose type holds its record or sum again in its own slots, boxed (5.1): the
    /// address of an `Alloc` block of the slots of the knot's type.
    Boxed(Knot),
}

/// A back-reference to a recursive record or sum, tied once its type is built. Equal, hashed
/// and printed by name, so a cycle never recurses.
#[derive(Clone)]
pub struct Knot(pub String, Rc<OnceCell<Shape>>);

impl Knot {
    pub fn get(&self) -> &Shape {
        self.1.get().expect("a knot is tied before use")
    }
}

impl PartialEq for Knot {
    fn eq(&self, o: &Self) -> bool {
        self.0 == o.0
    }
}

impl Eq for Knot {}

impl std::hash::Hash for Knot {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.0.hash(h)
    }
}

impl std::fmt::Debug for Knot {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Named({})", self.0)
    }
}

impl Shape {
    /// Whether a `View` of this element borrows a `bytes` block as well as a list block (4.5):
    /// `u8`, as a `bytes` is a `View[u8]`. Such a view carries its block's kind in a fourth slot.
    pub fn byte_elems(&self) -> bool {
        matches!(
            self,
            Shape::Scalar(Ty::Int(IntTy {
                bits: 8,
                signed: false
            }))
        )
    }

    pub(super) fn slots(&self, out: &mut Vec<Ty>) {
        match self {
            Shape::Scalar(t) => out.push(*t),
            Shape::Char | Shape::Chan(..) => out.push(I64),
            Shape::Str
            | Shape::Bytes
            | Shape::ByteArray
            | Shape::BigInt
            | Shape::Path
            | Shape::WinPath
            | Shape::List(_)
            | Shape::Map(..)
            | Shape::Heap(_)
            | Shape::Deque(_)
            | Shape::Actor(_)
            | Shape::Arena
            | Shape::Ref(_)
            | Shape::Atomic(_)
            | Shape::Mutex(_)
            | Shape::Once(_)
            | Shape::Lazy(_)
            | Shape::Guard(_)
            | Shape::Cell(_)
            | Shape::Uninit(_)
            | Shape::Set(_)
            | Shape::Boxed(_) => out.push(Ty::Ptr),
            Shape::Fn(..) => out.extend([Ty::Ptr, Ty::Ptr]),
            Shape::View(e) => {
                out.extend([Ty::Ptr, I64, I64]);
                if e.byte_elems() {
                    out.push(I64);
                }
            }
            Shape::StrView => out.extend([Ty::Ptr, I64, I64]),
            Shape::Ptr => out.push(I64),
            Shape::Rec(_, fs) => fs.iter().for_each(|(_, s)| s.slots(out)),
            Shape::Tuple(ss) => ss.iter().for_each(|s| s.slots(out)),
            Shape::Sum(_, vs) => {
                out.push(I64);
                vs.iter()
                    .flat_map(|(_, fs)| fs)
                    .for_each(|(_, s)| s.slots(out));
            }
            Shape::Named(k) => k.get().slots(out),
        }
    }

    /// Whether `name` recurs in these slots rather than behind a block.
    fn recurs_inline(&self, name: &str) -> bool {
        match self {
            Shape::Named(k) => k.0 == name,
            Shape::Rec(_, fs) => fs.iter().any(|(_, s)| s.recurs_inline(name)),
            Shape::Tuple(ss) => ss.iter().any(|s| s.recurs_inline(name)),
            Shape::Sum(_, vs) => vs
                .iter()
                .flat_map(|(_, fs)| fs)
                .any(|(_, s)| s.recurs_inline(name)),
            _ => false,
        }
    }

    pub(super) fn tys(&self) -> Vec<Ty> {
        let mut v = Vec::new();
        self.slots(&mut v);
        v
    }

    pub(super) fn width(&self) -> usize {
        self.tys().len()
    }

    /// The slots that hold a list in every value: none of a sum's, whose other cases leave it empty.
    pub(super) fn lists(&self) -> Vec<usize> {
        if let Shape::List(_) = self {
            return vec![0];
        }
        let fields = self.fields().unwrap_or_default().into_iter();
        fields
            .flat_map(|(_, at, s)| s.lists().into_iter().map(move |i| at + i))
            .collect()
    }

    /// The fields of a record or tuple, by name, with their first slot.
    pub(super) fn fields(&self) -> Option<Vec<(String, usize, &Shape)>> {
        let named: Vec<(String, &Shape)> = match self {
            Shape::Rec(_, fs) => fs.iter().map(|(n, s)| (n.clone(), s)).collect(),
            Shape::Tuple(ss) => ss
                .iter()
                .enumerate()
                .map(|(i, s)| (format!("_{i}"), s))
                .collect(),
            _ => return None,
        };
        let mut at = 0;
        Some(
            named
                .into_iter()
                .map(|(n, s)| {
                    let r = (n, at, s);
                    at += s.width();
                    r
                })
                .collect(),
        )
    }

    /// Whether `path` names a field of this shape: through a sum, a variant and its field.
    pub(super) fn resolves(&self, path: &[String]) -> bool {
        let Some((first, rest)) = path.split_first() else {
            return true;
        };
        match self {
            Shape::Rec(..) | Shape::Tuple(_) => self
                .fields()
                .is_some_and(|fs| fs.iter().any(|(f, _, s)| f == first && s.resolves(rest))),
            Shape::Sum(_, vs) => vs.iter().any(|(v, fs)| {
                v == first
                    && rest
                        .split_first()
                        .is_some_and(|(f, rest)| fs.iter().any(|(n, s)| n == f && s.resolves(rest)))
            }),
            Shape::Boxed(k) | Shape::Named(k) => k.get().resolves(path),
            _ => false,
        }
    }

    /// A sum's variant `name`: its tag, first slot and fields.
    pub(super) fn variant(&self, name: &str) -> Option<(i128, usize, &Fields)> {
        let Shape::Sum(_, vs) = self else {
            return None;
        };
        let mut at = 1;
        for (tag, (n, fs)) in vs.iter().enumerate() {
            if n == name {
                return Some((tag as i128, at, fs));
            }
            at += fs.iter().map(|(_, s)| s.width()).sum::<usize>();
        }
        None
    }
}

pub(super) struct Types<'m> {
    pub(super) recs: HashMap<&'m str, &'m y::Record>,
    pub(super) sums: HashMap<&'m str, &'m y::Sum>,
    pub(super) externs: HashMap<String, R<crate::ffi::ExternFn>>,
    /// What constructors say about which pattern binders view their scrutinee.
    pub(super) ctors: yan_check::own::Ctors,
    /// The types of the module's closure captures, for what a `once` body owns on entry.
    pub(super) captures: yan_core::bindings::CaptureTypes,
    /// The variant each `drop` and `reuse` finds in its local, where it is known.
    pub(super) known: yan_check::known::Variants,
    /// The layouts of the module's `@layout` types.
    pub(super) layouts: layout::Declared,
    /// The traits the module declares, whose capabilities have only handlers written in Yan (7.1).
    pub(super) traits: HashSet<String>,
}

/// The layout that `ty` has in native memory, its type of default layout declared by `d`, or what it
/// uses that native code does not lay out.
pub fn default_layout(d: Decls, ty: &y::Type) -> R<Layout> {
    let items = declarations(d, ty);
    let mut types = Types {
        recs: HashMap::new(),
        sums: HashMap::new(),
        externs: HashMap::new(),
        ctors: Default::default(),
        captures: HashMap::new(),
        known: HashMap::new(),
        layouts: layout::Declared::new(d, items.iter().map(|(n, _)| n.as_str())),
        traits: HashSet::new(),
    };
    for (n, it) in &items {
        match it {
            y::ItemKind::Record(r) => drop(types.recs.insert(n, r)),
            y::ItemKind::Sum(s) => drop(types.sums.insert(n, s)),
            _ => {}
        }
    }
    let mut stack = Stack {
        memo: Some(HashMap::new()),
        ..Stack::new()
    };
    let shape = types.shape_in(ty, &mut stack)?;
    match layout::layout_checked(&shape, &types.layouts, &mut stack.work) {
        Ok((l, true)) => Ok(l),
        Ok(_) => unsupported(
            "the layout of a type that holds an `Atomic`, a `RawCell` or an `Uninit`, or an `@layout` not laid out yet",
        ),
        Err(_) => unsupported("native layout query exceeding its analysis budget or size"),
    }
}

/// The records, sums and newtypes that `ty` reaches, by name; a newtype is a record of one field.
fn declarations(d: Decls, ty: &y::Type) -> Vec<(String, y::ItemKind)> {
    let (mut out, mut todo) = (Vec::new(), vec![ty.clone()]);
    let mut seen = std::collections::HashSet::new();
    while let Some(t) = todo.pop() {
        let n = match t {
            y::Type::Named(n) | y::Type::Dyn(n) => n,
            y::Type::Tuple(ts) | y::Type::Union(ts) => {
                todo.extend(ts);
                continue;
            }
            y::Type::Refined { ty, .. } => {
                todo.push(*ty);
                continue;
            }
            y::Type::Fn(f) => {
                todo.extend(f.params.into_iter().map(|(_, t)| t));
                todo.push(*f.ret);
                todo.extend(f.fail.map(|t| *t));
                continue;
            }
        };
        todo.extend(n.args.iter().filter_map(|a| match a {
            y::TArg::Type(t) => Some(t.clone()),
            _ => None,
        }));
        let name = n.path.join(".");
        if !seen.insert(name.clone()) {
            continue;
        }
        let Some(decl) = d(&name) else { continue };
        let mut fields = |fs: Vec<(String, y::Type)>| -> Vec<y::Field> {
            todo.extend(fs.iter().map(|(_, t)| t.clone()));
            let field = |(name, ty)| y::Field {
                attrs: Vec::new(),
                vis: y::Vis::Private,
                name,
                ty,
                default: None,
            };
            fs.into_iter().map(field).collect()
        };
        let record = |tparams, fields| {
            y::ItemKind::Record(y::Record {
                vis: y::Vis::Private,
                path: vec![name.clone()],
                tparams,
                fields,
            })
        };
        let item = match decl.body {
            Body::Record(fs) => record(decl.params, fields(fs)),
            Body::Newtype(t) => record(decl.params, fields(vec![("value".into(), t)])),
            Body::Sum(vs) => y::ItemKind::Sum(y::Sum {
                vis: y::Vis::Private,
                path: vec![name.clone()],
                tparams: decl.params,
                variants: vs
                    .into_iter()
                    .map(|(name, fs)| y::Variant {
                        name,
                        fields: Some(fields(fs)),
                    })
                    .collect(),
            }),
            Body::Capability { .. } => continue,
        };
        out.push((name, item));
    }
    out
}

/// The records and sums being built, outermost first, each with the knot its recurrences share.
pub(super) struct Stack {
    active: Vec<(String, Rc<OnceCell<Shape>>)>,
    work: yan_core::budget::Work,
    depth: usize,
    memo: Option<HashMap<String, Knot>>,
    recurrences: usize,
}

impl Stack {
    fn new() -> Self {
        Self {
            active: Vec::new(),
            work: yan_core::budget::Work::new(65_536),
            depth: 0,
            memo: None,
            recurrences: 0,
        }
    }
}

/// The back-reference to `name` if it is being built.
fn knot(stack: &mut Stack, name: &str) -> Option<Shape> {
    let (n, cell) = stack.active.iter().find(|(n, _)| n == name)?;
    stack.recurrences += 1;
    Some(Shape::Named(Knot(n.clone(), cell.clone())))
}

/// Ties the knot of the type `built` on top of `stack`. Its fields that recur in its own slots
/// were boxed, so a recurrence left there is one boxing missed.
fn tie(stack: &mut Stack, built: R<Shape>) -> R<Shape> {
    let (name, cell) = stack.active.pop().expect("a type being built");
    let s = built?;
    if Rc::strong_count(&cell) > 1 {
        if s.recurs_inline(&name) {
            return unsupported(format!(
                "recursive type `{name}` with an unboxed recurrence"
            ));
        }
        cell.set(s.clone()).expect("tied once");
    }
    Ok(s)
}

impl Types<'_> {
    /// The module declares a record or sum by the bare name `name`, which hides the built-in
    /// type of that name (17.2); a qualified `record other.Ref` does not.
    /// Whether a bare `name` with no arguments is laid out as the program's own record or sum of
    /// that name, which [`Types::shape_node`] builds before any std type of the name (R1417,
    /// 17.2): a std shape matched by its name is the std type only when this is false.
    pub(super) fn lays_out_own(&self, name: &str) -> bool {
        self.recs.get(name).is_some_and(|r| r.tparams.is_empty())
            || self.sums.get(name).is_some_and(|s| s.tparams.is_empty())
    }

    /// The built-in std type that record shape `s` is: its name when it is one of
    /// [`BUILT_IN_RECS`] and the program does not lay that name out as its own type
    /// ([`Types::lays_out_own`]). `None` for a module's own record of a std name, which is an
    /// ordinary record (R1274, R1417, 17.2), and for any other shape. Every pass that treats
    /// a record as a std type by its name asks this, so all of them agree with the layout.
    /// A built-in spelled by its full path beside a module's own type of its name,
    /// `std.time.TimeZone` (`yan_core::std_copy::built_in`, R1498, #4189), is the built-in.
    pub(super) fn built_in<'s>(&self, s: &'s Shape) -> Option<&'s str> {
        match s {
            Shape::Rec(n, _) if yan_core::std_copy::built_in(n).is_some() => {
                yan_core::std_copy::built_in(n)
            }
            Shape::Rec(n, _) if BUILT_IN_RECS.contains(&n.as_str()) && !self.lays_out_own(n) => {
                Some(n)
            }
            _ => None,
        }
    }

    /// The layout of the built-in std type `name` ([`yan_core::std_copy::BUILT_IN`]) at `args`,
    /// whatever the module declares: the record [`Self::shape_node`] builds for it.
    fn built_in_layout(&self, name: &str, args: &[y::TArg], stack: &mut Stack) -> Option<R<Shape>> {
        yan_core::std_copy::built_in_module(name)?;
        Some(Ok(match (name, args) {
            ("Secret", [y::TArg::Type(e)]) => {
                let value = match self.shape_in(e, stack) {
                    Ok(v) => v,
                    Err(e) => return Some(Err(e)),
                };
                Shape::Rec("Secret".into(), vec![("value".into(), value)])
            }
            ("Duration", []) => actor::duration(),
            ("Instant", []) => time::shape(true),
            (n, []) => proc::std_type(n).or_else(|| civil::std_type(n))?,
            _ => return None,
        }))
    }

    pub(super) fn declares(&self, name: &str) -> bool {
        self.recs.get(name).is_some_and(|r| r.path.len() == 1)
            || self.sums.get(name).is_some_and(|s| s.path.len() == 1)
    }

    /// The std types the program holds under their full paths (`yan_core::std_origin`).
    pub(super) fn copies(&self) -> yan_core::std_origin::Copies {
        let recs = self.recs.values().map(|r| &r.path);
        yan_core::std_origin::Copies::among(recs.chain(self.sums.values().map(|s| &s.path)))
    }

    /// Whether record shape `s` is std module `module`'s record `bare`: its copy, or the bare
    /// name where the program declares no copy of it (`yan_core::std_origin`), never a module's
    /// own record of the name, which is an ordinary record (R1274, R1417, #4188). Every pass
    /// that gives a std-declared record std's behaviour by its name asks this.
    pub(super) fn is_std_rec(&self, s: &Shape, module: &str, bare: &str) -> bool {
        matches!(s, Shape::Rec(n, _) if self.copies().is(n, module, bare))
    }

    /// A built-in capability handler, which a program cannot make from bytes (6.7 item 9).
    pub(super) fn is_capability(&self, t: &y::Type) -> bool {
        matches!(t, y::Type::Named(n) if n.args.is_empty()
            && matches!(n.path.as_slice(), [p] if yan_std::registry::is_capability(p) && !self.declares(p)))
    }

    pub(super) fn shape(&self, t: &y::Type) -> R<Shape> {
        self.shape_in(t, &mut Stack::new())
    }

    /// The shape of the field type `t` (`decl` as written) of the record or sum `owner`: boxed
    /// when `decl` holds `owner` again in its own slots, so that every type has one shape.
    fn field_shape(&self, owner: &str, decl: &y::Type, t: &y::Type, stack: &mut Stack) -> R<Shape> {
        let s = self.shape_in(t, stack)?;
        if !self.reaches(decl, owner) {
            return Ok(s);
        }
        Ok(Shape::Boxed(match s {
            Shape::Named(k) => k,
            s => Knot(yan_core::type_text(t), Rc::new(OnceCell::from(s))),
        }))
    }

    /// Whether a value of type `t` holds the record or sum `owner` in its own slots, directly or
    /// through the fields of other records and sums. A type argument counts as held, since an
    /// instance may hold it.
    fn reaches(&self, t: &y::Type, owner: &str) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut todo = Vec::new();
        self.inline_heads(t, &mut todo);
        while let Some(n) = todo.pop() {
            if n == owner {
                return true;
            }
            if !seen.insert(n) {
                continue;
            }
            if let Some(r) = self.recs.get(n) {
                r.fields
                    .iter()
                    .for_each(|f| self.inline_heads(&f.ty, &mut todo));
            } else if let Some(s) = self.sums.get(n) {
                s.variants
                    .iter()
                    .flat_map(|v| v.fields.iter().flatten())
                    .for_each(|f| self.inline_heads(&f.ty, &mut todo));
            }
        }
        false
    }

    /// The shape of a nominal record or sum at type arguments: its fields with the arguments
    /// substituted, named by the canonical instance text (D3, D7).
    fn generic_shape(&self, n: &y::Named, stack: &mut Stack) -> Option<R<Shape>> {
        let name = n.path[0].as_str();
        let (tparams, fields): (&[y::TParam], Vec<(&str, &[y::Field])>) =
            if let Some(r) = self.recs.get(name).filter(|r| !r.tparams.is_empty()) {
                (&r.tparams, vec![("", &r.fields[..])])
            } else {
                let s = self.sums.get(name).filter(|s| !s.tparams.is_empty())?;
                let vs = s
                    .variants
                    .iter()
                    .map(|v| (v.name.as_str(), v.fields.as_deref().unwrap_or(&[])))
                    .collect();
                (&s.tparams, vs)
            };
        let is_sum = self.sums.contains_key(name) && !self.recs.contains_key(name);
        let inst = yan_core::subst::instance(&n.path, &n.args);
        if let Some(k) = knot(stack, &inst) {
            return Some(Ok(k));
        }
        // A field that grows the type's own arguments (`G[T]` holding `G[List[T]]`) needs a new
        // instance at every level, which native code, one shape per instance, cannot finish:
        // E275 past R772's bound, as Rust refuses the drop glue of such a type (#4267).
        let head = yan_core::subst::instance(&n.path, &[]);
        let nested = (stack.active.iter())
            .filter(|(a, _)| a.strip_prefix(&head).is_some_and(|r| r.starts_with('[')))
            .count();
        if nested >= yan_core::budget::INSTANCE_DEPTH {
            let depth = yan_core::budget::INSTANCE_DEPTH.to_string();
            let msg = yan_diag::message("E275", &[("name", &head), ("depth", &depth)]);
            return Some(super::refusal::coded("E275", msg));
        }
        stack.active.push((inst.clone(), Rc::default()));
        let built = (|| {
            let mut out = Vec::new();
            for (vname, fs) in &fields {
                let fs = fs
                    .iter()
                    .map(|f| {
                        let t = yan_core::subst::apply(&f.ty, tparams, &n.args);
                        Ok((f.name.clone(), self.field_shape(name, &f.ty, &t, stack)?))
                    })
                    .collect::<R<Vec<_>>>()?;
                out.push(((*vname).to_owned(), fs));
            }
            self.layouts.note(&inst, n);
            Ok(if is_sum {
                Shape::Sum(inst, out)
            } else {
                Shape::Rec(inst, out.pop().map(|(_, f)| f).unwrap_or_default())
            })
        })();
        Some(tie(stack, built))
    }

    fn shape_in(&self, t: &y::Type, stack: &mut Stack) -> R<Shape> {
        if stack.depth >= 256 || !stack.work.charge(1) {
            return unsupported("native type shape exceeding its expansion budget");
        }
        stack.depth += 1;
        let shape = self.shape_cached(t, stack);
        stack.depth -= 1;
        shape
    }

    fn shape_cached(&self, t: &y::Type, stack: &mut Stack) -> R<Shape> {
        let y::Type::Named(n) = t else {
            return self.shape_node(t, stack);
        };
        if stack.memo.is_none() || n.path.len() != 1 || !self.declares(&n.path[0]) {
            return self.shape_node(t, stack);
        }
        let key = yan_core::subst::instance(&n.path, &n.args);
        if let Some(k) = stack.memo.as_ref().and_then(|memo| memo.get(&key)) {
            return Ok(Shape::Named(k.clone()));
        }
        let recurrences = stack.recurrences;
        let shape = self.shape_node(t, stack)?;
        // A shape which used a knot from the active stack can depend on its context.
        if stack.recurrences != recurrences || !matches!(shape, Shape::Rec(..) | Shape::Sum(..)) {
            return Ok(shape);
        }
        let shared = Knot(key.clone(), Rc::new(OnceCell::from(shape)));
        stack
            .memo
            .as_mut()
            .expect("layout query memo")
            .insert(key, shared.clone());
        Ok(Shape::Named(shared))
    }

    fn shape_node(&self, t: &y::Type, stack: &mut Stack) -> R<Shape> {
        match t {
            y::Type::Tuple(ts) => Ok(Shape::Tuple(
                ts.iter()
                    .map(|t| self.shape_in(t, stack))
                    .collect::<R<_>>()?,
            )),
            // A built-in std type a std item names beside a module's own type of its name,
            // spelled by its full path (R1498, #4189): the built-in's layout under that path,
            // which [`Types::built_in`] reads as the built-in.
            y::Type::Named(n)
                if n.path.len() == 1 && yan_core::std_copy::built_in(&n.path[0]).is_some() =>
            {
                let name = n.path[0].as_str();
                let bare = yan_core::std_copy::built_in(name).expect("checked");
                // A type word, `std.text.Str`, is laid out as the bare built-in (RFC 0234 D4).
                if let (Some(s), []) = (word(bare), n.args.as_slice()) {
                    return Ok(s);
                }
                match self.built_in_layout(bare, &n.args, stack) {
                    Some(Ok(Shape::Rec(_, fs))) => Ok(Shape::Rec(name.to_owned(), fs)),
                    Some(Ok(_)) => unreachable!("a built-in std type laid out as a record"),
                    Some(Err(e)) => Err(e),
                    None => unsupported(format!("type `{name}` with these arguments")),
                }
            }
            y::Type::Named(n) if n.path.len() == 1 => {
                let name = n.path[0].as_str();
                match (name, n.args.as_slice()) {
                    // The prelude's sums keep their names: prelude names are unique (#1260).
                    (_, [_, ..]) if is_prelude_sum(name, n.args.len()) => {
                        let args = n.args.iter().map(|a| match a {
                            y::TArg::Type(t) => self.shape_in(t, stack),
                            _ => unsupported(format!("type `{name}[..]` with a value argument")),
                        });
                        return Ok(prelude_sum(name, &args.collect::<R<Vec<_>>>()?));
                    }
                    // A record or sum the module declares by this bare name hides the built-in
                    // type of that name (R1417, 17.2): it is laid out as the module wrote it.
                    (_, []) if self.declares(name) => {}
                    (_, [_, ..]) if self.declares(name) => {
                        return self
                            .generic_shape(n, stack)
                            .unwrap_or_else(|| unsupported(format!("type `{name}[..]`")));
                    }
                    // A literal-sized `Array` is laid out as its storage, the row-major list
                    // (11.2, RFC 0206 D3).
                    ("Array", _) if let Some(list) = yan_core::array::storage(t) => {
                        return self.shape_in(&list, stack);
                    }
                    (w, []) if let Some(s) = word(w) => return Ok(s),
                    ("Bytes", []) => return Ok(Shape::Bytes),
                    ("ByteArray", []) => return Ok(Shape::ByteArray),
                    ("bigint", []) => return Ok(Shape::BigInt),
                    ("Path", []) => return Ok(Shape::Path),
                    ("WindowsPath", []) => return Ok(Shape::WinPath),
                    // A capability handler is its index in `yan_rt` (`rand`, `fshandler`,
                    // `loghandler`), unless the program declares a type of that name.
                    (
                        "Rand" | "Fs" | "Log" | "Metrics" | "Env" | "Time" | "Io" | "CryptoRand"
                        | "Fault",
                        [],
                    ) => return Ok(Shape::Scalar(I64)),
                    // The handler of `std.proc` is the dict `fake_proc` was given; 0 is the host.
                    ("Proc", []) => {
                        let out = y::Type::Named(y::Named {
                            path: vec!["Output".into()],
                            args: Vec::new(),
                        });
                        return Ok(Shape::Map(
                            Box::new(Shape::Str),
                            Box::new(self.shape_in(&out, stack)?),
                        ));
                    }
                    // The scheduler `pct` builds is `yan_rt::sched`'s, not a value.
                    ("Sched", []) => return Ok(Shape::Scalar(I64)),
                    ("Ptr", [y::TArg::Type(_)]) => return Ok(Shape::Ptr),
                    // The pointer; its drop calls the free function its type names.
                    ("Owned", [_, _]) => {
                        let ptr = ("ptr".into(), Shape::Ptr);
                        return Ok(Shape::Rec(yan_core::type_text(t), vec![ptr]));
                    }
                    ("Arena", []) => return Ok(Shape::Arena),
                    ("Ref", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Ref(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("Atomic", [y::TArg::Type(e)]) => {
                        return match self.shape_in(e, stack)? {
                            Shape::Scalar(t @ (Ty::Int(_) | Ty::Bool)) => Ok(Shape::Atomic(t)),
                            _ => unsupported(
                                "an `Atomic` of a type that is not an integer or `bool`",
                            ),
                        };
                    }
                    ("RawCell", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Cell(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("Uninit", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Uninit(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("Mutex", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Mutex(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("Once", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Once(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("Lazy", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Lazy(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("MutexGuard", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Guard(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("char", []) => return Ok(Shape::Char),
                    // RFC 0175: a byte offset.
                    ("StrIndex", []) => return Ok(Shape::Scalar(I64)),
                    ("StrView", []) => return Ok(Shape::StrView),
                    ("Secret", [_]) => {
                        return self
                            .built_in_layout(name, &n.args, stack)
                            .expect("a built-in std type");
                    }
                    // No lazy adapters natively: an `iter` from `std.itertools` is its list.
                    ("List" | "Iter", [y::TArg::Type(e)]) => {
                        return Ok(Shape::List(Box::new(self.shape_in(e, stack)?)));
                    }
                    // A `MutView` is laid out as a `View`; only the checks differ (4.5).
                    ("View" | "MutView", [y::TArg::Type(e)]) => {
                        return Ok(Shape::View(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("Map", [y::TArg::Type(k), y::TArg::Type(v)]) => {
                        return Ok(Shape::Map(
                            Box::new(self.shape_in(k, stack)?),
                            Box::new(self.shape_in(v, stack)?),
                        ));
                    }
                    ("Heap", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Heap(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("Deque", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Deque(Box::new(self.shape_in(e, stack)?)));
                    }
                    ("SortedMap", [y::TArg::Type(k), y::TArg::Type(v)]) => {
                        return Ok(super::sorted::sorted_dict(
                            self.shape_in(k, stack)?,
                            self.shape_in(v, stack)?,
                        ));
                    }
                    ("SortedSet", [y::TArg::Type(t)]) => {
                        return Ok(super::sorted::sorted_set(self.shape_in(t, stack)?));
                    }
                    ("Sender" | "Receiver", [y::TArg::Type(e)]) => {
                        let sender = name == "Sender";
                        return Ok(Shape::Chan(
                            Box::new(self.shape_in(e, stack)?),
                            sender,
                            yan_core::type_text(e),
                        ));
                    }
                    // The overflow policy is the actor's, at run time.
                    ("Actor" | "SendOnly", [y::TArg::Type(s), ..]) => {
                        return Ok(Shape::Actor(Box::new(self.shape_in(s, stack)?)));
                    }
                    ("Set", [y::TArg::Type(e)]) => {
                        return Ok(Shape::Set(Box::new(self.shape_in(e, stack)?)));
                    }
                    // A `Remote` is its handle: every node runs in this process (R417).
                    ("Remote", [y::TArg::Type(h)]) => return self.shape_in(h, stack),
                    // A `Group` is its index in `yan_rt`; its members are one-word handles.
                    ("Group", [y::TArg::Type(a)]) => {
                        if !matches!(self.shape_in(a, stack)?, Shape::Actor(_) | Shape::Scalar(_)) {
                            return unsupported(format!(
                                "type `{name}[..]` of members that are not handles"
                            ));
                        }
                        return Ok(Shape::Scalar(I64));
                    }
                    ("Undelivered", [y::TArg::Type(a), y::TArg::Type(r)]) => {
                        let (a, r) = (self.shape_in(a, stack)?, self.shape_in(r, stack)?);
                        return Ok(actor::undelivered(a, r));
                    }
                    (_, []) => {}
                    _ => {
                        if let Some(s) = self.generic_shape(n, stack) {
                            return s;
                        }
                        return unsupported(format!("type `{name}[..]`"));
                    }
                }
                // A module's own `record Unit` is a record, not the unit (R1274, #4447).
                if let Some(t) = scalar_ty(name).filter(|_| word(name).is_none()) {
                    return Ok(Shape::Scalar(t));
                }
                if let Some(k) = knot(stack, name) {
                    return Ok(k);
                }
                self.layouts.note(name, n);
                stack.active.push((name.to_owned(), Rc::default()));
                let fields = |fs: &[y::Field], stack: &mut Stack| {
                    fs.iter()
                        .map(|f| Ok((f.name.clone(), self.field_shape(name, &f.ty, &f.ty, stack)?)))
                        .collect::<R<Vec<_>>>()
                };
                let built = (|| {
                    Ok(
                        if let Some(r) = self.recs.get(name).filter(|r| r.tparams.is_empty()) {
                            Shape::Rec(name.to_owned(), fields(&r.fields, stack)?)
                        } else if let Some(s) = self.sums.get(name).filter(|s| s.tparams.is_empty())
                        {
                            let vs = s
                                .variants
                                .iter()
                                .map(|v| {
                                    let fs = v.fields.as_deref().unwrap_or(&[]);
                                    Ok((v.name.clone(), fields(fs, stack)?))
                                })
                                .collect::<R<_>>()?;
                            Shape::Sum(name.to_owned(), vs)
                        } else if STD_FAILURES.contains(&name) {
                            Shape::Rec(name.to_owned(), Vec::new())
                        } else if matches!(name, "i128" | "u128") {
                            time::wide(name)
                        } else if let Some(s) = self.built_in_layout(name, &[], stack) {
                            s?
                        } else if let Some(s) = civil::std_type(name) {
                            s
                        } else if name == "Stopped" {
                            actor::stopped()
                        } else if let Some(s) = cluster::std_type(name) {
                            s
                        } else {
                            return unsupported(format!("type `{name}`"));
                        },
                    )
                })();
                tie(stack, built)
            }
            y::Type::Fn(ft) => {
                if ft.params.iter().any(|(c, _)| *c == y::Conv::Inout) {
                    return unsupported("a closure type with `inout` parameters");
                }
                let ps = ft
                    .params
                    .iter()
                    .map(|(_, t)| self.shape_in(t, stack))
                    .collect::<R<_>>()?;
                let ok = self.shape_in(&ft.ret, stack)?;
                let ret = match &ft.fail {
                    Some(e) => result(ok, self.shape_in(e, stack)?),
                    None => ok,
                };
                Ok(Shape::Fn(ps, Box::new(ret)))
            }
            // A union is a sum over its members, in the order written.
            y::Type::Union(ts) => Ok(Shape::Sum(
                "Union".into(),
                ts.iter()
                    .map(|t| {
                        let s = self.shape_in(t, stack)?;
                        Ok((yan_core::type_text(t), vec![("value".into(), s)]))
                    })
                    .collect::<R<_>>()?,
            )),
            y::Type::Dyn(_) => unsupported("`dyn` values on the native backends (#1244)"),
            _ => unsupported("a compound type"),
        }
    }
}

impl Types<'_> {
    /// The names of the types `t` holds in its own slots: not those behind a block.
    fn inline_heads<'t>(&self, t: &'t y::Type, out: &mut Vec<&'t str>) {
        match t {
            y::Type::Named(n) => {
                let head = n.path.last().expect("named").as_str();
                // A literal-sized `Array` is its list, whose elements are behind a block.
                if n.path.len() == 1
                    && (self.behind_block(head) || yan_core::array::literal(n).is_some())
                {
                    return;
                }
                out.push(head);
                for a in &n.args {
                    if let y::TArg::Type(t) = a {
                        self.inline_heads(t, out);
                    }
                }
            }
            y::Type::Tuple(ts) | y::Type::Union(ts) => {
                ts.iter().for_each(|t| self.inline_heads(t, out));
            }
            y::Type::Refined { ty, .. } => self.inline_heads(ty, out),
            y::Type::Dyn(_) | y::Type::Fn(_) => {}
        }
    }

    /// The built-in type spelled `head` keeps its value behind a block, as [`Self::shape_node`]
    /// lays it out: a container or handle, or the arena `Ref` and `Ptr`. A type the module
    /// declares by that bare name hides the built-in (R1417, 17.2) and keeps its own slots.
    fn behind_block(&self, head: &str) -> bool {
        matches!(
            head,
            "List"
                | "Iter"
                | "Map"
                | "Heap"
                | "Deque"
                | "Set"
                | "SortedMap"
                | "SortedSet"
                | "Sender"
                | "Receiver"
                | "Actor"
                | "SendOnly"
                | "Group"
                | "Ref"
                | "Ptr"
        ) && !self.declares(head)
    }
}

/// The layout of Yan Core's type word `name` among the built-in std types
/// ([`yan_core::std_copy::BUILT_IN`]), by its bare name or under its full path beside a module's
/// own type of its name (RFC 0234 D4). `None` for any other name.
fn word(name: &str) -> Option<Shape> {
    Some(match name {
        "Str" => Shape::Str,
        // A `CStr` local holds the text of its `c"..."` literal; an extern call passes a
        // NUL-terminated copy of it (12.1, 12.3, #2823).
        "CStr" => Shape::Str,
        "Unit" => Shape::Scalar(Ty::Unit),
        _ => return None,
    })
}

/// The std types laid out as records that [`Types::shape_node`] builds itself, with no record
/// of the program: a `Shape::Rec` of one of these names is the std type exactly when the
/// program declares no type of that name ([`Types::built_in`]). The std types std declares as
/// classes (`ZonedDateTime`, `TimeError`, `EncodingError` and the like) are records of the
/// program, so their name in a shape does not say whose they are (#4181).
pub(super) const BUILT_IN_RECS: &[&str] = &[
    "Duration",
    "Instant",
    "MonoInstant",
    "PlainDate",
    "PlainTime",
    "PlainDateTime",
    "Period",
    "TimeZone",
    "i128",
    "u128",
    "Command",
    "Secret",
    "SortedMap",
    "SortedSet",
];

/// The fieldless failure types of section 9, which std declares.
/// Failures a `par` ranks below every other: a cancelled wait, and the `SessionClosed` a session
/// operation turns it into (R394, R634), each with the std module that declares it.
pub(super) const CANCEL_LIKE: &[(&str, &str)] =
    &[("error", "Cancelled"), ("session", "SessionClosed")];
pub(super) const STD_FAILURES: &[&str] = &[
    "Cancelled",
    "Timeout",
    "Draining",
    "Deadlock",
    "Full",
    "Unreachable",
    "Rejected",
    "SchemaMismatch",
];

/// The union of the fieldless failures `names`, in order.
pub(super) fn failure_union(names: &[&str]) -> Shape {
    Shape::Sum(
        "Union".into(),
        names
            .iter()
            .map(|n| {
                let m = Shape::Rec((*n).into(), Vec::new());
                ((*n).into(), vec![("value".into(), m)])
            })
            .collect(),
    )
}

pub(super) fn option(t: Shape) -> Shape {
    prelude_sum("Option", &[t])
}

pub(super) fn result(ok: Shape, err: Shape) -> Shape {
    prelude_sum("Result", &[ok, err])
}

pub(super) fn prelude_decl(name: &str) -> Option<&'static y::Sum> {
    yan_core::prelude::items()
        .iter()
        .find_map(|it| match &it.kind {
            y::ItemKind::Sum(s) if s.path == [name] => Some(s),
            _ => None,
        })
}

/// Whether `name` with `arity` type arguments is a sum the `yan-core` prelude declares.
fn is_prelude_sum(name: &str, arity: usize) -> bool {
    prelude_decl(name).is_some_and(|s| s.tparams.len() == arity)
}

/// The instance of the `yan-core` prelude sum `name` at the shapes `args`. Its shape keeps the
/// sum's own name: prelude names are unique, and lowering builds these instances from shapes,
/// which have no type text to name an instance by (decided 2026-11-30 on #1260).
fn prelude_sum(name: &str, args: &[Shape]) -> Shape {
    let s = prelude_decl(name).expect("a prelude sum");
    let arg = |t: &y::Type| match t {
        y::Type::Named(n) if n.path.len() == 1 && n.args.is_empty() => s
            .tparams
            .iter()
            .position(|p| p.name == n.path[0])
            .map(|i| args[i].clone()),
        _ => None,
    };
    let variants = s.variants.iter().map(|v| {
        let fs = v.fields.iter().flatten().map(|f| {
            let t = arg(&f.ty).expect("a prelude field is a type parameter");
            (f.name.clone(), t)
        });
        (v.name.clone(), fs.collect())
    });
    Shape::Sum(name.into(), variants.collect())
}

#[cfg(test)]
fn laid_out(m: &y::Module, ty: &y::Type) -> R<Layout> {
    let decls = yan_core::facts::decls(&m.items);
    default_layout(&|n| decls.get(n).cloned(), ty)
}

#[cfg(test)]
#[test]
fn default_layout_query_shares_completed_nominal_shapes() {
    let src = "module t\nrecord Part { f: u8 }\nrecord Pair { a: Part, b: Part }\n";
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(d.is_empty(), "{d:?}");
    let m = m.unwrap();
    let mut types = Types {
        recs: HashMap::new(),
        sums: HashMap::new(),
        externs: HashMap::new(),
        ctors: Default::default(),
        captures: HashMap::new(),
        known: HashMap::new(),
        layouts: Default::default(),
        traits: HashSet::new(),
    };
    for i in &m.items {
        if let y::ItemKind::Record(r) = &i.kind {
            types.recs.insert(r.path[0].as_str(), r);
        }
    }
    let ty = y::Type::Named(y::Named {
        path: vec!["Pair".into()],
        args: Vec::new(),
    });
    let mut stack = Stack {
        memo: Some(HashMap::new()),
        ..Stack::new()
    };
    let Shape::Named(pair) = types.shape_in(&ty, &mut stack).expect("shape") else {
        panic!("expected a shared shape");
    };
    let Shape::Rec(_, fs) = pair.get() else {
        panic!("expected a record")
    };
    let (Shape::Named(a), Shape::Named(b)) = (&fs[0].1, &fs[1].1) else {
        panic!("expected shared fields");
    };
    assert!(std::ptr::eq(a.get(), b.get()));
    let l = laid_out(&m, &ty).expect("layout");
    assert_eq!(l.offsets, [0, 1]);
}

#[cfg(test)]
#[test]
fn a_declared_recursive_ref_sum_boxes_its_recurrence() {
    // RFC 0173 D3 review: a module's own `sum Ref` is an ordinary sum, so its `tail: Ref[T]`
    // recurs in its own slots and is boxed; a qualified `other.Ref` leaves the bare arena `Ref`.
    let ref_i64 = y::Type::Named(y::Named {
        path: vec!["Ref".into()],
        args: vec![y::TArg::Type(y::Type::Named(y::Named {
            path: vec!["i64".into()],
            args: Vec::new(),
        }))],
    });
    let parse = |src: &str| {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        m.expect("parses")
    };
    let m = parse("module t\nsum Ref[T: Type] { End, Next { value: T, tail: Ref[T] } }\n");
    laid_out(&m, &ref_i64).expect("a boxed recurrence");
    let q = parse("module t\nrecord other.Ref[T: Type] { value: T, tail: other.Ref[T] }\n");
    let types = Types {
        recs: q
            .items
            .iter()
            .filter_map(|i| match &i.kind {
                y::ItemKind::Record(r) => Some((r.path.last().expect("named").as_str(), r)),
                _ => None,
            })
            .collect(),
        sums: HashMap::new(),
        externs: HashMap::new(),
        ctors: Default::default(),
        captures: HashMap::new(),
        known: HashMap::new(),
        layouts: Default::default(),
        traits: HashSet::new(),
    };
    assert!(matches!(types.shape(&ref_i64), Ok(Shape::Ref(_))));
}

#[cfg(test)]
mod declared_builtin_names {
    use super::*;

    fn named(name: &str, args: Vec<y::Type>) -> y::Type {
        y::Type::Named(y::Named {
            path: vec![name.into()],
            args: args.into_iter().map(y::TArg::Type).collect(),
        })
    }

    fn module(src: &str) -> y::Module {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        m.expect("parses")
    }

    /// The records and sums of `m` by their last name, as `lower` collects them.
    fn types(m: &y::Module) -> Types<'_> {
        let mut types = Types {
            recs: HashMap::new(),
            sums: HashMap::new(),
            externs: HashMap::new(),
            ctors: Default::default(),
            captures: HashMap::new(),
            known: HashMap::new(),
            layouts: Default::default(),
            traits: HashSet::new(),
        };
        for i in &m.items {
            match &i.kind {
                y::ItemKind::Record(r) => {
                    types.recs.insert(r.path.last().expect("named"), r);
                }
                y::ItemKind::Sum(s) => {
                    types.sums.insert(s.path.last().expect("named"), s);
                }
                _ => {}
            }
        }
        types
    }

    /// Each built-in name MIR lays out specially, with its type arguments.
    const BUILTINS: [(&str, usize); 29] = [
        ("Arena", 0),
        ("Ptr", 1),
        ("Atomic", 1),
        ("RawCell", 1),
        ("Uninit", 1),
        ("Mutex", 1),
        ("Once", 1),
        ("Lazy", 1),
        ("MutexGuard", 1),
        ("Secret", 1),
        ("Proc", 0),
        ("Sched", 0),
        ("Path", 0),
        ("WindowsPath", 0),
        ("Bytes", 0),
        ("List", 1),
        ("Iter", 1),
        ("Map", 2),
        ("Heap", 1),
        ("Deque", 1),
        ("Set", 1),
        ("SortedMap", 2),
        ("SortedSet", 1),
        ("Sender", 1),
        ("Receiver", 1),
        ("Actor", 1),
        ("SendOnly", 1),
        ("Remote", 1),
        ("Undelivered", 2),
    ];

    fn decl(prefix: &str, name: &str, arity: usize) -> String {
        if arity == 0 {
            return format!("record {prefix}{name} {{ n: i64 }}\n");
        }
        let ps: Vec<String> = (0..arity).map(|i| format!("T{i}: Type")).collect();
        let fs: Vec<String> = (0..arity).map(|i| format!("f{i}: T{i}")).collect();
        format!(
            "record {prefix}{name}[{}] {{ {} }}\n",
            ps.join(", "),
            fs.join(", ")
        )
    }

    /// The shape of a record [`decl`] wrote: its fields are `n` or `f0`, `f1`, ...
    fn declared_record(s: &Shape) -> bool {
        matches!(s, Shape::Rec(_, fs) if fs.first().is_some_and(|(f, _)| f == "n" || f == "f0"))
    }

    fn use_of(name: &str, arity: usize) -> y::Type {
        named(name, vec![named("i64", Vec::new()); arity])
    }

    /// R1417, 17.2: a record a module declares by a built-in's bare name hides the built-in, so
    /// its values are laid out as the record, whatever the name.
    #[test]
    fn a_bare_declaration_hides_every_builtin_name() {
        for (name, arity) in BUILTINS {
            let m = module(&format!("module t\n{}", decl("", name, arity)));
            let got = types(&m).shape(&use_of(name, arity));
            assert!(
                matches!(&got, Ok(s) if declared_record(s)),
                "{name}: {got:?}"
            );
        }
    }

    /// Only a bare declaration hides a built-in name: `record other.Mutex` leaves `Mutex` the
    /// built-in, as for `Ref` (RFC 0173 D3).
    #[test]
    fn a_qualified_declaration_leaves_the_builtin() {
        for (name, arity) in BUILTINS {
            let m = module(&format!("module t\n{}", decl("other.", name, arity)));
            let got = types(&m).shape(&use_of(name, arity));
            assert!(
                !matches!(&got, Ok(s) if declared_record(s)),
                "{name}: {got:?}"
            );
        }
        let m = module(&format!("module t\n{}", decl("other.", "Mutex", 1)));
        let got = types(&m).shape(&use_of("Mutex", 1));
        assert!(matches!(got, Ok(Shape::Mutex(_))), "{got:?}");
    }

    /// A declared `List` recurs in its own slots, so its recurrence is boxed, where the
    /// built-in list keeps its elements behind a block.
    #[test]
    fn a_declared_recursive_list_boxes_its_recurrence() {
        let m = module("module t\nsum List[T: Type] { Nil, Cons { head: T, tail: List[T] } }\n");
        let list = use_of("List", 1);
        laid_out(&m, &list).expect("a boxed recurrence");
        assert!(matches!(types(&m).shape(&list), Ok(Shape::Sum(..))));
    }
}
