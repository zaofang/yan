//! Layouts (spec 5.2): size, alignment and field offsets per type. [`fixed`] gives the layout a
//! portable or target type fixes (RFC 0083 D3, D5), which `core.mem` reports. The default
//! layout reorders fields by descending alignment to minimize padding. [`Declared::mem`] gives a
//! value's slots their places in memory, which lowering and, through its text, `yan-rt` use.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use yan_core::ast::{Item, ItemKind, Named, Type};
use yan_core::budget::Work;
use yan_core::facts::{self, Base, BitField, Body, Class, Decl, Decls, Repr, Traversal};
use yan_core::target::Target;

use yan_rt::elem::{Elem, SlotAt};

use crate::lower::Shape;
use crate::{Cell, Ty};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    /// Byte offset of each field, in declaration order (records and tuples); empty otherwise.
    pub offsets: Vec<u64>,
    pub sum: Option<SumLayout>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SumLayout {
    /// A tag of `tag_size` bytes at offset 0, then each variant's fields at these offsets: overlaid
    /// in a fixed layout, side by side in the default one until #1523.
    Tagged {
        tag_size: u64,
        variants: Vec<Vec<u64>>,
    },
    /// The `Option` of a pointer in a fixed layout: `None` is null (12.4).
    Niche,
}

fn scalar(t: Ty) -> (u64, u64) {
    match t {
        Ty::Int(t) => (t.storage_bytes(), t.storage_bytes()),
        Ty::F64 | Ty::Ptr => (8, 8),
        Ty::Bool => (1, 1),
        Ty::Unit => (0, 1),
    }
}

/// The cell of an atomic word of type `t` (6.2): the bytes of a `t`, aligned to its size.
pub fn atomic_cell(t: Ty) -> Cell {
    Cell::new(0, scalar(t).0 as u8)
}

/// Places `fields` after `start` bytes, largest alignment first; returns offsets in declaration
/// order and the end of the last field.
fn place(start: u64, fields: &[Rc<Layout>]) -> Result<(Vec<u64>, u64), NoLayout> {
    let mut order: Vec<usize> = (0..fields.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(fields[i].align));
    let mut offsets = vec![0; fields.len()];
    let mut at = start;
    for i in order {
        at = checked_round_up(at, fields[i].align)?;
        offsets[i] = at;
        at = at.checked_add(fields[i].size).ok_or(NoLayout::Resource)?;
    }
    Ok((offsets, at))
}

fn aggregate(fields: &[Rc<Layout>]) -> Result<Layout, NoLayout> {
    let align = fields.iter().map(|f| f.align).max().unwrap_or(1);
    let (offsets, end) = place(0, fields)?;
    Ok(Layout {
        size: checked_round_up(end, align)?,
        align,
        offsets,
        sum: None,
    })
}

fn plain(size: u64, align: u64) -> Layout {
    Layout {
        size,
        align,
        offsets: Vec::new(),
        sum: None,
    }
}

/// Why a type has no layout a program may ask for (RFC 0083 D3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoLayout {
    /// Default layout, observable only in an ffi module or std.
    Default,
    /// A capability or `dyn` type.
    None,
    /// Excessive, cancelled or cyclic layout computation, or an unrepresentable size.
    Resource,
}

/// The layout `t` fixes on `target`, for a type of portable or target class.
pub fn fixed(d: Decls, target: &Target, t: &Type) -> Result<Layout, NoLayout> {
    fixed_with(d, target, t, &|| false)
}

/// Compute a fixed layout, consulting the caller's cancellation signal during traversal.
pub fn fixed_with(
    d: Decls,
    target: &Target,
    t: &Type,
    cancelled: &dyn Fn() -> bool,
) -> Result<Layout, NoLayout> {
    let mut traversal = Traversal::bounded(cancelled);
    match facts::facts_with(d, t, &mut traversal)
        .map_err(|_| NoLayout::Resource)?
        .class
    {
        Class::Default => Err(NoLayout::Default),
        Class::None => Err(NoLayout::None),
        Class::Portable | Class::Target => {
            let mut walk = Fixed {
                d,
                target,
                traversal: &mut traversal,
                cache: HashMap::new(),
                open: HashSet::new(),
            };
            let result = walk.of(t, 0)?;
            drop(walk);
            Ok(Rc::unwrap_or_clone(result))
        }
    }
}

fn unsigned(bits: u32) -> Layout {
    let (size, align) = facts::scalar(&format!("u{bits}")).expect("an unsigned width");
    plain(size, align)
}

struct Fixed<'a, 'b, 'c> {
    d: Decls<'a>,
    target: &'a Target,
    traversal: &'b mut Traversal<'c>,
    cache: HashMap<Type, Rc<Layout>>,
    open: HashSet<Type>,
}

impl Fixed<'_, '_, '_> {
    fn of(&mut self, t: &Type, depth: usize) -> Result<Rc<Layout>, NoLayout> {
        self.traversal
            .key(t, depth)
            .map_err(|_| NoLayout::Resource)?;
        if let Some(result) = self.cache.get(t) {
            return Ok(result.clone());
        }
        if !self.open.insert(t.clone()) {
            return Err(NoLayout::Resource);
        }
        let layout = self.uncached(t, depth);
        self.open.remove(t);
        let layout = Rc::new(layout?);
        self.cache.insert(t.clone(), layout.clone());
        Ok(layout)
    }

    fn uncached(&mut self, t: &Type, depth: usize) -> Result<Layout, NoLayout> {
        let n = match t {
            Type::Named(n) => n,
            Type::Refined { ty, .. } => return Ok(Rc::unwrap_or_clone(self.of(ty, depth + 1)?)),
            _ => unreachable!("a fixed class is a named type"),
        };
        let name = n.path.join(".");
        if let Some(decl) = (self.d)(&name) {
            let env = yan_core::subst::env(&decl.params, &n.args);
            return self.declared(decl.repr, &decl.body, &env, depth);
        }
        let last = n.path.last().map(String::as_str).unwrap_or_default();
        if let Some((size, align)) = facts::scalar(last) {
            return Ok(plain(size, align));
        }
        // `Addr`, `Ptr`, `Owned`, and the `Option` of a pointer, which uses null (12.4).
        let p = plain(
            self.target.pointer_size.into(),
            self.target.pointer_align.into(),
        );
        Ok(match last {
            "Option" => Layout {
                sum: Some(SumLayout::Niche),
                ..p
            },
            _ => p,
        })
    }

    fn fields(
        &mut self,
        fields: &[(String, Type)],
        env: &yan_core::subst::Env,
        depth: usize,
    ) -> Result<Vec<Rc<Layout>>, NoLayout> {
        fields
            .iter()
            .map(|(_, ty)| {
                let ty = self
                    .traversal
                    .instantiate(ty, env, depth)
                    .map_err(|_| NoLayout::Resource)?;
                self.of(&ty, depth)
            })
            .collect()
    }

    fn newtype(
        &mut self,
        ty: &Type,
        env: &yan_core::subst::Env,
        depth: usize,
    ) -> Result<Layout, NoLayout> {
        let ty = self
            .traversal
            .instantiate(ty, env, depth)
            .map_err(|_| NoLayout::Resource)?;
        Ok(Rc::unwrap_or_clone(self.of(&ty, depth)?))
    }

    fn declared(
        &mut self,
        repr: Option<Repr>,
        body: &Body,
        env: &yan_core::subst::Env,
        depth: usize,
    ) -> Result<Layout, NoLayout> {
        let Some(r) = repr else {
            let Body::Newtype(t) = body else {
                unreachable!("a type with no `@layout` has default layout")
            };
            return self.newtype(t, env, depth + 1);
        };
        match (r.base, body) {
            (Base::Bits(n), _) => Ok(unsigned(n)),
            (Base::Transparent, Body::Record(fs)) => {
                let ls = self.fields(fs, env, depth + 1)?;
                let one = ls
                    .iter()
                    .find(|l| l.size > 0)
                    .map(|l| (**l).clone())
                    .unwrap_or(plain(0, 1));
                Ok(Layout {
                    offsets: vec![0; ls.len()],
                    ..one
                })
            }
            (_, Body::Record(fs)) => {
                let (offsets, end, a) = in_order(0, &self.fields(fs, env, depth + 1)?, r.packed)?;
                let align = a.max(r.align.unwrap_or(1));
                Ok(Layout {
                    size: checked_round_up(end, align)?,
                    align,
                    offsets,
                    sum: None,
                })
            }
            (base, Body::Sum(vs)) => {
                let tag = match base {
                    Base::C => unsigned(32),
                    Base::Ordered { tag: Some(bits) } => unsigned(bits),
                    _ => unsigned(match vs.len() {
                        0..=256 => 8,
                        257..=65536 => 16,
                        _ => 32,
                    }),
                };
                let tag_align = r.packed.map_or(tag.align, |p| tag.align.min(p));
                let placed: Vec<_> = vs
                    .iter()
                    .map(|(_, fs)| {
                        self.traversal
                            .visit(depth + 1)
                            .map_err(|_| NoLayout::Resource)?;
                        in_order(0, &self.fields(fs, env, depth + 1)?, r.packed)
                    })
                    .collect::<Result<_, _>>()?;
                let union_align = placed.iter().map(|p| p.2).max().unwrap_or(1);
                let union_size = placed.iter().map(|p| p.1).max().unwrap_or(0);
                let start = checked_round_up(tag.size, union_align)?;
                let align = tag_align.max(union_align).max(r.align.unwrap_or(1));
                let end = start.checked_add(union_size).ok_or(NoLayout::Resource)?;
                Ok(Layout {
                    size: checked_round_up(end, align)?,
                    align,
                    offsets: Vec::new(),
                    sum: Some(SumLayout::Tagged {
                        tag_size: tag.size,
                        variants: placed
                            .into_iter()
                            .map(|(o, _, _)| o.into_iter().map(|o| o + start).collect())
                            .collect(),
                    }),
                })
            }
            (_, Body::Newtype(t)) => self.newtype(t, env, depth + 1),
            (_, Body::Capability { .. }) => unreachable!("a capability has no layout"),
        }
    }
}

fn checked_round_up(n: u64, align: u64) -> Result<u64, NoLayout> {
    n.div_ceil(align)
        .checked_mul(align)
        .ok_or(NoLayout::Resource)
}

/// Places fixed fields in declaration order, rejecting a size that does not fit in u64.
fn in_order(
    start: u64,
    fields: &[Rc<Layout>],
    packed: Option<u64>,
) -> Result<(Vec<u64>, u64, u64), NoLayout> {
    let (mut at, mut align, mut offsets) = (start, 1, Vec::new());
    for f in fields {
        let a = packed.map_or(f.align, |p| f.align.min(p));
        at = checked_round_up(at, a)?;
        offsets.push(at);
        at = at.checked_add(f.size).ok_or(NoLayout::Resource)?;
        align = align.max(a);
    }
    Ok((offsets, at, align))
}

/// The layout of an `s`, and whether every part of it lies as `core.mem` says.
pub(crate) fn layout_checked(
    s: &Shape,
    declared: &Declared,
    work: &mut Work,
) -> Result<(Layout, bool), NoLayout> {
    let mut l = DefaultLayout::new(work, declared);
    let whole = Rc::unwrap_or_clone(l.ty(pointee(s).as_ref().unwrap_or(s))?);
    Ok((whole, l.exact))
}

/// The layouts that a module's `@layout` records fix, by instance: one whose fields all lie at
/// their own size takes its slots' places from it. Any other `@layout` type is noted as such and
/// lies in memory as if it had none, so no pointer reaches it: a sum's variants overlay (#1523),
/// `bits` packs its fields into one integer, and an `Atomic` is a handle in memory.
#[derive(Default)]
pub(crate) struct Declared {
    decls: HashMap<String, Decl>,
    laid: RefCell<HashMap<String, Option<Rc<Layout>>>>,
    /// The fields of each `bits` record.
    pub(crate) bits: HashMap<String, Vec<BitField>>,
}

impl Declared {
    /// Those of the declarations `d` gives for `names`.
    pub(crate) fn new<'a>(d: Decls, names: impl Iterator<Item = &'a str>) -> Self {
        let decls = names.filter_map(|n| Some((n.to_owned(), d(n)?)));
        Declared {
            decls: decls.collect(),
            ..Declared::default()
        }
    }

    pub(crate) fn of(items: &[Item]) -> Self {
        let bits = items.iter().filter_map(|i| match &i.kind {
            ItemKind::Record(r) => Some((r.path.last()?.clone(), BitField::read(&i.attrs)?)),
            _ => None,
        });
        Declared {
            decls: facts::decls(items),
            bits: bits.collect(),
            ..Declared::default()
        }
    }

    /// Notes the layout of `t`, whose shape is named `instance`.
    pub(crate) fn note(&self, instance: &str, t: &Named) {
        let Some(d) = self.decls.get(&t.path.join(".")) else {
            return;
        };
        let Some(r) = &d.repr else { return };
        if self.laid.borrow().contains_key(instance) {
            return;
        }
        let laid = match (&d.body, r.base) {
            (_, Base::Bits(_)) => None,
            (Body::Record(_), _) => {
                let t = Type::Named(t.clone());
                fixed(&|n| self.decls.get(n).cloned(), Target::host(), &t).ok()
            }
            _ => None,
        };
        (self.laid.borrow_mut()).insert(instance.to_owned(), laid.map(Rc::new));
    }

    /// How the target of a pointer to an `s` lies in memory: an atomic is its word, which a value
    /// of its type names by address.
    pub(crate) fn target(&self, s: &Shape) -> Mem {
        self.mem(pointee(s).as_ref().unwrap_or(s))
    }

    /// How an `s` lies in memory.
    pub(crate) fn mem(&self, s: &Shape) -> Mem {
        let mut work = Work::new(usize::MAX);
        let mut l = DefaultLayout::new(&mut work, self);
        let whole = l.ty(s).expect("a representable native layout");
        let mut slots = Vec::new();
        l.slots(s, 0, &mut slots);
        let cells = slots.iter().map(|s| Cell {
            offset: s.offset,
            size: s.size,
            align: (whole.align.min(1 << s.offset.trailing_zeros().min(3)))
                .min(s.size.max(1).into()) as u8,
        });
        Mem {
            cells: cells.collect(),
            align: whole.align,
            exact: l.exact,
            elem: Elem {
                size: u32::try_from(whole.size).expect("a value of slots is small"),
                slots: slots.into(),
            },
        }
    }
}

/// The type of the word that an atomic of shape `s` is.
fn pointee(s: &Shape) -> Option<Shape> {
    match s {
        Shape::Atomic(t) => Some(Shape::Scalar(*t)),
        _ => None,
    }
}

/// How a value lies in memory.
pub(crate) struct Mem {
    /// Its size and its slots' places, as `yan-rt` reads them.
    pub(crate) elem: Elem,
    /// Its slots' places, in the order of `Shape::slots`.
    pub(crate) cells: Vec<Cell>,
    pub(crate) align: u64,
    /// Whether every part of it lies as `core.mem` says.
    pub(crate) exact: bool,
}

struct DefaultLayout<'a> {
    work: &'a mut Work,
    memo: HashMap<String, Rc<Layout>>,
    declared: &'a Declared,
    exact: bool,
}

impl<'a> DefaultLayout<'a> {
    fn new(work: &'a mut Work, declared: &'a Declared) -> Self {
        DefaultLayout {
            work,
            memo: HashMap::new(),
            declared,
            exact: true,
        }
    }

    /// The layout `@layout` fixes for the record or sum `name` with fields `fs`, noting a type
    /// that does not lie in memory as its `@layout` says.
    fn fixed(&mut self, name: &str, fs: Option<&[(String, Shape)]>) -> Option<Rc<Layout>> {
        let laid = self.declared.laid.borrow().get(name).cloned()?;
        let laid = laid.filter(|_| fs.is_some_and(|fs| fs.iter().all(|(_, s)| self.keeps(s))));
        self.exact &= laid.is_some();
        laid
    }

    /// Whether a field `s` takes in memory the bytes its fixed layout gives it.
    fn keeps(&self, s: &Shape) -> bool {
        match s {
            Shape::Scalar(_) | Shape::Char | Shape::Ptr => true,
            Shape::Named(k) => self.keeps(k.get()),
            Shape::Rec(n, fs) => {
                matches!(self.declared.laid.borrow().get(n), Some(Some(_)))
                    && fs.iter().all(|(_, s)| self.keeps(s))
            }
            _ => false,
        }
    }

    /// Appends the places of the slots of an `s` at byte `at`.
    fn slots(&mut self, s: &Shape, at: u64, out: &mut Vec<SlotAt>) {
        let slot = |at: u64, size: u64, signed| SlotAt {
            offset: at as u32,
            size: size as u8,
            signed,
        };
        let l = self
            .ty(s)
            .expect("the layout of a part of a type that has one");
        match s {
            Shape::Scalar(t) => {
                let signed = matches!(t, Ty::Int(t) if t.signed);
                out.push(slot(at, l.size, signed));
            }
            Shape::Char => out.push(slot(at, l.size, false)),
            Shape::Named(k) => self.slots(k.get(), at, out),
            Shape::Tuple(ss) => {
                for (s, o) in ss.iter().zip(&l.offsets) {
                    self.slots(s, at + o, out);
                }
            }
            Shape::Rec(_, fs) => {
                for ((_, s), o) in fs.iter().zip(&l.offsets) {
                    self.slots(s, at + o, out);
                }
            }
            Shape::Sum(_, vs) => {
                let Some(SumLayout::Tagged { tag_size, variants }) = &l.sum else {
                    unreachable!("a sum has a tag")
                };
                out.push(slot(at, *tag_size, false));
                for ((_, s), o) in vs
                    .iter()
                    .flat_map(|(_, fs)| fs)
                    .zip(variants.iter().flatten())
                {
                    self.slots(s, at + o, out);
                }
            }
            _ => out.extend((0..l.size / 8).map(|i| slot(at + 8 * i, 8, false))),
        }
    }

    fn ty(&mut self, s: &Shape) -> Result<Rc<Layout>, NoLayout> {
        if !self.work.charge(1) {
            return Err(NoLayout::Resource);
        }
        Ok(Rc::new(match s {
            Shape::Scalar(t) => {
                let (size, align) = scalar(*t);
                plain(size, align)
            }
            Shape::Char => plain(4, 4),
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
            | Shape::Chan(..)
            | Shape::Actor(_)
            | Shape::Arena
            | Shape::Ref(_)
            | Shape::Mutex(_)
            | Shape::Once(_)
            | Shape::Lazy(_)
            | Shape::Guard(_)
            | Shape::Set(_)
            | Shape::Boxed(_) => plain(8, 8),
            Shape::Ptr => plain(8, 8),
            // A handle, where `core.mem` says the word is inline.
            Shape::Atomic(_) => {
                self.exact = false;
                plain(8, 8)
            }
            Shape::Fn(..) => plain(16, 8),
            Shape::View(e) if e.byte_elems() => plain(32, 8),
            Shape::View(_) | Shape::StrView => plain(24, 8),
            Shape::Named(k) => {
                if let Some(l) = self.memo.get(&k.0) {
                    return Ok(Rc::clone(l));
                }
                let l = self.ty(k.get())?;
                self.memo.insert(k.0.clone(), Rc::clone(&l));
                return Ok(l);
            }
            Shape::Tuple(ss) => aggregate(
                &ss.iter()
                    .map(|s| self.ty(s))
                    .collect::<Result<Vec<_>, _>>()?,
            )?,
            Shape::Rec(n, fs) if let Some(l) = self.fixed(n, Some(fs)) => return Ok(l),
            Shape::Rec(_, fs) => aggregate(
                &fs.iter()
                    .map(|(_, s)| self.ty(s))
                    .collect::<Result<Vec<_>, _>>()?,
            )?,
            // A tag as wide as the fields' alignment, at most 8 bytes, so that a sum of 8-byte
            // fields is its image and the runtime need not unpack it.
            Shape::Sum(n, vs) => {
                self.fixed(n, None);
                let tag_size = match vs.len() {
                    0..=256 => 1,
                    257..=65536 => 2,
                    _ => 4,
                };
                if !self.work.charge(vs.len()) {
                    return Err(NoLayout::Resource);
                }
                let fields = (vs.iter().flat_map(|(_, fs)| fs))
                    .map(|(_, s)| self.ty(s))
                    .collect::<Result<Vec<_>, _>>()?;
                let align = fields.iter().map(|f| f.align).fold(tag_size, u64::max);
                let tag_size = align.min(8);
                let (offsets, end) = place(tag_size, &fields)?;
                let mut offsets = offsets.into_iter();
                let variants = vs
                    .iter()
                    .map(|(_, fs)| offsets.by_ref().take(fs.len()).collect())
                    .collect();
                Layout {
                    size: checked_round_up(end, align)?,
                    align,
                    offsets: Vec::new(),
                    sum: Some(SumLayout::Tagged { tag_size, variants }),
                }
            }
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::IntTy;

    const fn int(bits: u8) -> Shape {
        Shape::Scalar(Ty::Int(IntTy { bits, signed: true }))
    }
    const BOOL: Shape = Shape::Scalar(Ty::Bool);
    const F64: Shape = Shape::Scalar(Ty::F64);

    fn rec(fs: Vec<Shape>) -> Shape {
        Shape::Rec(
            "R".into(),
            fs.into_iter()
                .enumerate()
                .map(|(i, s)| (format!("f{i}"), s))
                .collect(),
        )
    }

    fn sum(name: &str, vs: Vec<Vec<Shape>>) -> Shape {
        Shape::Sum(
            name.into(),
            vs.into_iter()
                .enumerate()
                .map(|(i, fs)| {
                    let fs = fs.into_iter().map(|s| ("x".to_owned(), s)).collect();
                    (format!("V{i}"), fs)
                })
                .collect(),
        )
    }

    fn layout(s: &Shape) -> Layout {
        layout_checked(s, &Declared::default(), &mut Work::new(usize::MAX))
            .unwrap()
            .0
    }

    fn elem(s: &Shape) -> Elem {
        Declared::default().mem(s).elem
    }

    fn sa(s: &Shape) -> (u64, u64) {
        let l = layout(s);
        (l.size, l.align)
    }

    #[test]
    fn scalars() {
        assert_eq!(sa(&int(8)), (1, 1));
        assert_eq!(sa(&int(32)), (4, 4));
        assert_eq!(sa(&int(64)), (8, 8));
        assert_eq!(sa(&F64), (8, 8));
        assert_eq!(sa(&BOOL), (1, 1));
        assert_eq!(sa(&Shape::Scalar(Ty::Unit)), (0, 1));
    }

    #[test]
    fn heap_values_are_one_pointer() {
        assert_eq!(sa(&Shape::Str), (8, 8));
        assert_eq!(sa(&Shape::List(Box::new(int(64)))), (8, 8));
        assert_eq!(sa(&Shape::Fn(vec![], Box::new(int(64)))), (16, 8));
    }

    #[test]
    fn record_reorders_fields_to_remove_padding() {
        let r = rec(vec![BOOL, int(64), BOOL, int(32)]);
        let l = layout(&r);
        assert_eq!((l.size, l.align), (16, 8));
        assert_eq!(l.offsets, [12, 0, 13, 8]);
    }

    #[test]
    fn tuple_pads_the_tail_to_its_alignment() {
        let l = layout(&Shape::Tuple(vec![int(32), BOOL]));
        assert_eq!((l.size, l.align), (8, 4));
        assert_eq!(l.offsets, [0, 4]);
    }

    #[test]
    fn empty_record_and_unit_fields_take_no_space() {
        assert_eq!(sa(&rec(vec![])), (0, 1));
        assert_eq!(sa(&rec(vec![Shape::Scalar(Ty::Unit), int(16)])), (2, 2));
    }

    #[test]
    fn nested_record_uses_the_inner_alignment() {
        let inner = rec(vec![int(64), BOOL]);
        assert_eq!(sa(&inner), (16, 8));
        assert_eq!(sa(&rec(vec![BOOL, inner])), (24, 8));
    }

    #[test]
    fn enum_without_fields_is_one_byte() {
        assert_eq!(sa(&sum("E", vec![vec![], vec![], vec![]])), (1, 1));
    }

    #[test]
    fn a_sum_is_a_tag_then_every_field_side_by_side() {
        let s = sum("S", vec![vec![int(64)], vec![BOOL, BOOL], vec![]]);
        let l = layout(&s);
        assert_eq!((l.size, l.align), (24, 8));
        assert_eq!(
            l.sum,
            Some(SumLayout::Tagged {
                tag_size: 8,
                variants: vec![vec![8], vec![16, 17], vec![]]
            })
        );
    }

    #[test]
    fn a_tag_is_as_wide_as_the_payload_is_aligned() {
        assert_eq!(sa(&sum("S", vec![vec![int(16)], vec![]])), (4, 2));
        assert_eq!(sa(&sum("S", vec![vec![BOOL], vec![]])), (2, 1));
        assert_eq!(sa(&sum("S", vec![vec![int(32)], vec![]])), (8, 4));
        let o = sum("Option", vec![vec![Shape::Str], vec![]]);
        assert_eq!(sa(&o), (16, 8));
        assert!(elem(&o).is_image());
    }

    #[test]
    fn slots_keep_their_order_and_take_their_places() {
        let inner = rec(vec![BOOL, int(16)]);
        let s = rec(vec![
            BOOL,
            Shape::Scalar(Ty::Unit),
            Shape::Char,
            inner,
            Shape::Ptr,
            int(64),
        ]);
        assert_eq!(elem(&s).to_string(), "32 24u1 25u0 16u4 22u1 20i2 0u8 8i8");
    }

    /// Default layouts are part of what a salted item hash stands for (RFC 0083 D2). When this text
    /// changes, raise the version.
    #[test]
    fn default_layouts_are_those_of_version_1() {
        let s = sum("S", vec![vec![int(16), BOOL], vec![Shape::Char], vec![]]);
        let r = rec(vec![BOOL, int(16), s.clone(), Shape::Str, Shape::Char, F64]);
        let texts = [&s, &r].map(|s| elem(s).to_string());
        assert_eq!(
            texts,
            [
                "12 0u4 8i2 10u1 4u4",
                "40 34u1 32i2 16u4 24i2 26u1 20u4 0u8 28u4 8u8"
            ]
        );
        assert_eq!(yan_core::hash::LAYOUT_VERSION, 1);
    }

    #[test]
    fn a_fixed_record_lies_as_it_says_inside_a_default_one() {
        let src = "module t\n@layout(packed(2))\nrecord P { a: u8, b: u32, c: u64 }\n@layout(ordered)\nsum S { V { x: u8 }, W { y: u32 } }\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let laid = Declared::of(&m.expect("parses").items);
        let named = |n: &str| Named {
            path: vec![n.into()],
            args: Vec::new(),
        };
        laid.note("P", &named("P"));
        laid.note("S", &named("S"));
        let fields = |ts: &[u8]| ts.iter().map(|b| ("f".to_owned(), int(*b))).collect();
        let p = Shape::Rec("P".into(), fields(&[8, 32, 64]));
        let m = laid.mem(&rec(vec![BOOL, p, int(64)]));
        assert!(m.exact);
        let cells: Vec<_> = m.cells.iter().map(Cell::to_string).collect();
        assert_eq!(
            (m.elem.size, cells.join(" ")),
            (24, "[+22:1] [+8:1] [+10:4/2] [+14:8/2] [0]".into())
        );
        let s = Shape::Sum(
            "S".into(),
            vec![("V".into(), fields(&[8])), ("W".into(), fields(&[32]))],
        );
        assert!(!laid.mem(&s).exact);
    }

    #[test]
    fn the_runtime_builds_json_values_with_the_layout_of_their_type() {
        let fields = |t: Shape| vec![t];
        let dict = Shape::Map(Box::new(Shape::Str), Box::new(int(64)));
        let value = sum(
            "Value",
            vec![
                vec![],
                fields(BOOL),
                fields(int(64)),
                fields(F64),
                fields(Shape::Str),
                fields(Shape::List(Box::new(int(64)))),
                fields(dict),
            ],
        );
        assert_eq!(elem(&value).to_string(), yan_rt::jsonslots::VALUE_ELEM);
    }
}

#[cfg(test)]
mod fixed_tests {
    use super::*;
    use yan_core::ast::{Named, TArg};
    use yan_core::facts::Decl;

    fn named(n: &str) -> Type {
        Type::Named(Named {
            path: vec![n.into()],
            args: Vec::<TArg>::new(),
        })
    }

    fn repr(base: Base, packed: Option<u64>, align: Option<u64>) -> Option<Repr> {
        Some(Repr {
            base,
            packed,
            align,
        })
    }

    fn fields(ts: &[&str]) -> Vec<(String, Type)> {
        ts.iter().map(|t| ("f".to_owned(), named(t))).collect()
    }

    fn decls(n: &str) -> Option<Decl> {
        let ordered = Base::Ordered { tag: None };
        let (body, repr) = match n {
            "O" => (
                Body::Record(fields(&["u8", "u32", "u16"])),
                repr(ordered, None, None),
            ),
            "P" => (
                Body::Record(fields(&["u8", "u32"])),
                repr(ordered, Some(1), None),
            ),
            "A" => (Body::Record(fields(&["u8"])), repr(ordered, None, Some(16))),
            "T" => (
                Body::Record(fields(&["Unit", "f64"])),
                repr(Base::Transparent, None, None),
            ),
            "S" => (
                Body::Sum(vec![
                    ("X".into(), fields(&["u64"])),
                    ("Y".into(), fields(&["u8", "u8"])),
                    ("Z".into(), Vec::new()),
                ]),
                repr(ordered, None, None),
            ),
            "C" => (
                Body::Sum(vec![("X".into(), fields(&["u8"]))]),
                repr(Base::C, None, None),
            ),
            "D" => (Body::Record(fields(&["u8"])), None),
            _ => return None,
        };
        Some(Decl {
            params: Vec::new(),
            body,
            repr,
        })
    }

    fn of(n: &str) -> Result<Layout, NoLayout> {
        fixed(&decls, Target::host(), &named(n))
    }

    #[test]
    fn ordered_keeps_declaration_order() {
        let l = of("O").unwrap();
        assert_eq!((l.size, l.align, l.offsets), (12, 4, vec![0, 4, 8]));
    }

    #[test]
    fn packed_and_align_modify_ordered() {
        let p = of("P").unwrap();
        assert_eq!((p.size, p.align, p.offsets), (5, 1, vec![0, 1]));
        let a = of("A").unwrap();
        assert_eq!((a.size, a.align), (16, 16));
    }

    #[test]
    fn transparent_is_its_one_field() {
        let t = of("T").unwrap();
        assert_eq!((t.size, t.align, t.offsets), (8, 8, vec![0, 0]));
    }

    #[test]
    fn nullary_variants_use_the_layout_budget() {
        let layout = |count| {
            let d = |n: &str| {
                (n == "Enum").then(|| Decl {
                    params: vec![],
                    repr: repr(Base::Ordered { tag: None }, None, None),
                    body: Body::Sum((0..count).map(|i| (format!("V{i}"), vec![])).collect()),
                })
            };
            fixed(&d, Target::host(), &named("Enum"))
        };
        assert_eq!(
            layout(2).unwrap().sum,
            Some(SumLayout::Tagged {
                tag_size: 1,
                variants: vec![vec![], vec![]],
            })
        );
        assert_eq!(layout(40_000), Err(NoLayout::Resource));
    }

    #[test]
    fn an_ordered_sum_is_a_tag_then_its_variants_overlaid() {
        let s = of("S").unwrap();
        assert_eq!((s.size, s.align), (16, 8));
        assert_eq!(
            s.sum,
            Some(SumLayout::Tagged {
                tag_size: 1,
                variants: vec![vec![8], vec![8, 9], vec![]]
            })
        );
        let c = of("C").unwrap();
        assert_eq!((c.size, c.align), (8, 4));
    }

    #[test]
    fn default_and_capability_types_have_no_fixed_layout() {
        assert_eq!(of("D"), Err(NoLayout::Default));
        assert_eq!(of("Io"), Err(NoLayout::None));
        assert_eq!(of("Str"), Err(NoLayout::Default));
        assert_eq!(of("u16").map(|l| l.size), Ok(2));
    }
}

#[cfg(test)]
mod layout_budget_tests {
    use super::*;
    use std::cell::Cell;
    use yan_core::ast::{Kind, Named, TArg, TParam};
    use yan_core::facts::Decl;

    fn named(name: String) -> Type {
        Type::Named(Named {
            path: vec![name],
            args: Vec::new(),
        })
    }

    #[test]
    fn shared_declaration_graph_is_walked_once_per_pass() {
        let visits = Cell::new(0);
        let decl = |name: &str| {
            let n: u32 = name.strip_prefix('R')?.parse().ok()?;
            visits.set(visits.get() + 1);
            let field = if n == 0 {
                "u8".into()
            } else {
                format!("R{}", n - 1)
            };
            Some(Decl {
                params: Vec::new(),
                repr: Some(Repr {
                    base: Base::Ordered { tag: None },
                    packed: None,
                    align: None,
                }),
                body: Body::Record(vec![
                    ("a".into(), named(field.clone())),
                    ("b".into(), named(field)),
                ]),
            })
        };
        let ty = named("R16".into());
        let layout = fixed(&decl, Target::host(), &ty).unwrap();
        assert_eq!(layout.size, 1 << 17);
        assert_eq!(layout.offsets, [0, 1 << 16]);
        assert_eq!(visits.get(), 34);
        assert_eq!(
            fixed_with(&decl, Target::host(), &ty, &|| true),
            Err(NoLayout::Resource)
        );
        assert_eq!(
            fixed(&decl, Target::host(), &named("R128".into())),
            Err(NoLayout::Resource)
        );
    }
    #[test]
    fn repeated_generic_name_is_not_an_instantiation_cycle() {
        let decl = |name: &str| {
            (name == "Wrap").then(|| Decl {
                params: vec![TParam {
                    comptime: false,
                    name: "T".into(),
                    kind: Kind::Type,
                    bounds: Vec::new(),
                }],
                repr: None,
                body: Body::Newtype(named("T".into())),
            })
        };
        let wrap = |arg| {
            Type::Named(Named {
                path: vec!["Wrap".into()],
                args: vec![TArg::Type(arg)],
            })
        };
        let ty = wrap(wrap(named("u32".into())));
        assert_eq!(fixed(&decl, Target::host(), &ty), Ok(plain(4, 4)));
    }

    fn named_args(name: &str, args: Vec<TArg>) -> Type {
        Type::Named(Named {
            path: vec![name.into()],
            args,
        })
    }

    fn rec(fields: Vec<Type>) -> Decl {
        Decl {
            params: Vec::new(),
            body: Body::Record(
                fields
                    .into_iter()
                    .enumerate()
                    .map(|(i, t)| (format!("f{i}"), t))
                    .collect(),
            ),
            repr: Some(Repr {
                base: Base::Ordered { tag: None },
                packed: None,
                align: None,
            }),
        }
    }

    #[test]
    fn inline_cycle_is_rejected_but_pointer_cycle_terminates() {
        let d = |name: &str| match name {
            "Inline" => Some(rec(vec![named_args("Inline", vec![])])),
            "Indirect" => Some(rec(vec![named_args(
                "Ptr",
                vec![TArg::Type(named_args("Indirect", vec![]))],
            )])),
            _ => None,
        };
        assert_eq!(
            fixed(&d, Target::host(), &named_args("Inline", vec![])),
            Err(NoLayout::Resource)
        );
        assert_eq!(
            fixed(&d, Target::host(), &named_args("Indirect", vec![]))
                .unwrap()
                .size,
            u64::from(Target::host().pointer_size)
        );
    }
}
