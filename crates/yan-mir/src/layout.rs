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

use yan_rt::elem::{Elem, Niche, SlotAt, When};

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
    /// A tag of `tag_size` bytes at offset 0, then the variants overlaid, each with its fields at
    /// these offsets.
    Tagged {
        tag_size: u64,
        variants: Vec<Vec<u64>>,
    },
    /// The variant `niche.full` alone has fields, at these offsets, and the tag is in `size` of its
    /// bytes at `at`: `None` of the `Option` of a pointer is null (12.4).
    Niche {
        at: u64,
        size: u64,
        niche: Niche,
        offsets: Vec<u64>,
    },
}

/// Bytes of a value and `count` patterns from `start` on that they never have.
#[derive(Clone, Copy)]
struct Spare {
    at: u64,
    size: u64,
    start: u64,
    count: u64,
}

/// The size and alignment of a pointer in memory. A local holds one as a word on every target.
fn pointer() -> (u64, u64) {
    let t = Target::current();
    (t.pointer_size.into(), t.pointer_align.into())
}

fn scalar(t: Ty) -> (u64, u64) {
    match t {
        Ty::Int(t) => (t.storage_bytes(), t.storage_bytes()),
        Ty::F64 => (8, 8),
        Ty::Ptr => pointer(),
        Ty::Bool => (1, 1),
        Ty::Unit => (0, 1),
    }
}

/// The cell of an atomic word of type `t` (6.2): the bytes of a `t`, aligned to its size.
pub fn atomic_cell(t: Ty) -> Cell {
    Cell::new(0, scalar(t).0 as u8)
}

/// Places `fields` after `start` bytes: the largest alignment first, or last when a tag comes
/// before them, whose padding the small ones fill. Returns offsets in declaration order and the end
/// of the last field.
fn place(start: u64, fields: &[Rc<Layout>]) -> Result<(Vec<u64>, u64), NoLayout> {
    let mut order: Vec<usize> = (0..fields.len()).collect();
    match start {
        0 => order.sort_by_key(|&i| std::cmp::Reverse(fields[i].align)),
        _ => order.sort_by_key(|&i| fields[i].align),
    }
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
                sum: Some(SumLayout::Niche {
                    at: 0,
                    size: p.size,
                    niche: Niche {
                        start: 0,
                        count: 1,
                        full: 1,
                    },
                    offsets: vec![0],
                }),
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
            // A C enum: its integer, which counts the variants from 0 (12.3).
            (_, Body::Sum(vs)) if let Some(int) = r.c_enum(body) => {
                let size = u64::from(int.bits / 8);
                let align = r.packed.map_or(size, |p| size.min(p));
                let align = align.max(r.align.unwrap_or(1));
                let named = vs.iter().filter(|(n, _)| n != facts::UNNAMED).count();
                let sum = match named < vs.len() {
                    true => SumLayout::Niche {
                        at: 0,
                        size,
                        niche: Niche {
                            start: 0,
                            count: named as u32,
                            full: named as u32,
                        },
                        offsets: vec![0],
                    },
                    false => SumLayout::Tagged {
                        tag_size: size,
                        variants: vec![Vec::new(); named],
                    },
                };
                Ok(Layout {
                    size: checked_round_up(size, align)?,
                    align,
                    offsets: Vec::new(),
                    sum: Some(sum),
                })
            }
            (base, Body::Sum(vs)) => {
                let tag = match base {
                    Base::C { .. } => unsigned(32),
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

/// The layouts that a module's `@layout` types fix, by instance: one whose fields all lie at
/// their own size takes its slots' places from it. Any other `@layout` type is noted as such and
/// lies in memory as if it had none, so no pointer reaches it: `bits` packs its fields into one
/// integer, and an `Atomic` is a handle in memory.
#[derive(Default)]
pub(crate) struct Declared {
    decls: HashMap<String, Decl>,
    laid: RefCell<HashMap<String, Option<Rc<Layout>>>>,
    /// The instances that are C enums. One may hold any integer, so it has no spare pattern
    /// (R1647), also before `yan_opt` gives it the variant for the values without a name.
    c_enums: RefCell<HashSet<String>>,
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
        if d.c_enum().is_some() {
            self.c_enums.borrow_mut().insert(instance.to_owned());
        }
        let laid = match (&d.body, r.base) {
            (_, Base::Bits(_)) => None,
            (Body::Record(_) | Body::Sum(_), _) => {
                let t = Type::Named(t.clone());
                fixed(&|n| self.decls.get(n).cloned(), Target::current(), &t).ok()
            }
            _ => None,
        };
        (self.laid.borrow_mut()).insert(instance.to_owned(), laid.map(Rc::new));
    }

    /// How the target of a pointer to an `s` lies in memory: an atomic is its word and a cell its
    /// value, which a value of the type names by address.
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
        let cells = slots.iter().map(|s| Spot {
            cell: Cell {
                offset: s.offset,
                size: s.size,
                align: (whole.align.min(1 << s.offset.trailing_zeros().min(3)))
                    .min(s.size.max(1).into()) as u8,
            },
            when: s.when,
            niche: s.niche,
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

/// The type of what a handle of shape `s` names: the word of an atomic, the value of a cell.
fn pointee(s: &Shape) -> Option<Shape> {
    match s {
        Shape::Atomic(t) => Some(Shape::Scalar(*t)),
        Shape::Cell(t) | Shape::Uninit(t) => Some((**t).clone()),
        _ => None,
    }
}

/// Whether `vs` are the variants of a `Ptr[T]?`.
fn nullable_ptr(vs: &[(String, Vec<(String, Shape)>)]) -> bool {
    let fields: Vec<_> = vs.iter().flat_map(|(_, fs)| fs).collect();
    vs.len() == 2 && matches!(fields[..], [(_, Shape::Ptr)])
}

/// Where a slot of a value lies in memory, and for which variant it is there.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Spot {
    pub(crate) cell: Cell,
    pub(crate) when: Option<When>,
    pub(crate) niche: Option<Niche>,
}

impl Spot {
    /// Whether it has bytes of its own in every value.
    pub(crate) fn is_plain(&self) -> bool {
        self.when.is_none() && self.niche.is_none()
    }
}

/// How a value lies in memory.
pub(crate) struct Mem {
    /// Its size and its slots' places, as `yan-rt` reads them.
    pub(crate) elem: Elem,
    /// Its slots' places, in the order of `Shape::slots`.
    pub(crate) cells: Vec<Spot>,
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
    fn fixed<'s>(
        &mut self,
        name: &str,
        mut fields: impl Iterator<Item = &'s (String, Shape)>,
    ) -> Option<Rc<Layout>> {
        let laid = self.declared.laid.borrow().get(name).cloned()?;
        let laid = laid.filter(|_| fields.all(|(_, s)| self.keeps(s)));
        self.exact &= laid.is_some();
        laid
    }

    /// Whether a field `s` takes in memory the bytes its fixed layout gives it.
    fn keeps(&self, s: &Shape) -> bool {
        match s {
            Shape::Scalar(_) | Shape::Char | Shape::Ptr => true,
            Shape::Named(k) => self.keeps(k.get()),
            Shape::Rec(n, fs) => self.is_laid(n) && fs.iter().all(|(_, s)| self.keeps(s)),
            Shape::Sum(n, vs) => {
                let mut fields = vs.iter().flat_map(|(_, fs)| fs);
                // `Ptr[T]?` takes a pointer's bytes in every layout, with null for `None`
                // (RFC 0083 D4). No other sum without a `@layout` is in a type that has a fixed one.
                (self.is_laid(n) || nullable_ptr(vs)) && fields.all(|(_, s)| self.keeps(s))
            }
            _ => false,
        }
    }

    fn is_laid(&self, name: &str) -> bool {
        matches!(self.declared.laid.borrow().get(name), Some(Some(_)))
    }

    /// Appends the places of the slots of an `s` at byte `at`.
    fn slots(&mut self, s: &Shape, at: u64, out: &mut Vec<SlotAt>) {
        let slot = |at: u64, size: u64, signed| SlotAt {
            offset: at as u32,
            size: size as u8,
            signed,
            when: None,
            niche: None,
        };
        let l = self
            .ty(s)
            .expect("the layout of a part of a type that has one");
        match s {
            Shape::Scalar(t) => {
                let signed = matches!(t, Ty::Int(t) if t.signed);
                out.push(slot(at, l.size, signed));
            }
            Shape::Char | Shape::Ptr => out.push(slot(at, l.size, false)),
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
                let none = Vec::new();
                let (tag, offsets): (_, Vec<_>) = match l.sum.as_ref().expect("the layout of a sum")
                {
                    SumLayout::Tagged { tag_size, variants } => {
                        (slot(at, *tag_size, false), variants.iter().collect())
                    }
                    SumLayout::Niche {
                        at: host,
                        size,
                        niche,
                        offsets,
                    } => {
                        let tag = SlotAt {
                            niche: Some(*niche),
                            ..slot(at + host, *size, false)
                        };
                        let of = |v| match v == niche.full as usize {
                            true => offsets,
                            false => &none,
                        };
                        (tag, (0..vs.len()).map(of).collect())
                    }
                };
                let takes_space = |me: &mut Self, fs: &[(String, Shape)]| {
                    fs.iter().any(|(_, s)| me.ty(s).is_ok_and(|l| l.size > 0))
                };
                let shared = tag.niche.is_some()
                    || vs.iter().filter(|(_, fs)| takes_space(self, fs)).count() > 1;
                let tag_slot = out.len();
                out.push(tag);
                for (tag, ((_, fs), offsets)) in vs.iter().zip(offsets).enumerate() {
                    let first = out.len();
                    // A field with no offset takes no bytes.
                    for (i, (_, s)) in fs.iter().enumerate() {
                        self.slots(s, at + offsets.get(i).copied().unwrap_or(0), out);
                    }
                    if shared {
                        for (i, s) in out.iter_mut().enumerate().skip(first) {
                            s.when.get_or_insert(When {
                                back: (i - tag_slot) as u32,
                                tag: tag as u32,
                            });
                        }
                    }
                }
            }
            _ => out.extend((0..l.size / 8).map(|i| slot(at + 8 * i, 8, false))),
        }
    }

    /// The layout of the sum of `vs` with its tag in the bytes of the one variant that takes any,
    /// when that is smaller than a tag beside them.
    fn niche_sum(
        &mut self,
        vs: &[(String, Vec<(String, Shape)>)],
    ) -> Result<Option<Layout>, NoLayout> {
        let mut full = None;
        for (i, (_, fs)) in vs.iter().enumerate() {
            let fields = fs.iter().map(|(_, s)| self.ty(s));
            let fields = fields.collect::<Result<Vec<_>, _>>()?;
            if fields.iter().any(|f| f.size > 0) && full.replace((i, fs, fields)).is_some() {
                return Ok(None);
            }
        }
        let Some((full, fs, fields)) = full else {
            return Ok(None);
        };
        let l = aggregate(&fields)?;
        // Nothing is saved where the tag fits in the padding.
        if l.size > fields.iter().map(|f| f.size).sum() {
            return Ok(None);
        }
        let spare = self.widest(fs.iter().map(|(_, s)| s), &l.offsets, 0)?;
        let count = vs.len() as u64 - 1;
        let Some(s) = spare.filter(|s| s.count >= count) else {
            return Ok(None);
        };
        Ok(Some(Layout {
            sum: Some(SumLayout::Niche {
                at: s.at,
                size: s.size,
                niche: Niche {
                    start: s.start,
                    count: count as u32,
                    full: full as u32,
                },
                offsets: l.offsets,
            }),
            offsets: Vec::new(),
            ..l
        }))
    }

    /// The [`Self::spare`] bytes with the most patterns among those of `fields` at `offsets` from `at`.
    fn widest<'s>(
        &mut self,
        fields: impl Iterator<Item = &'s Shape>,
        offsets: &[u64],
        at: u64,
    ) -> Result<Option<Spare>, NoLayout> {
        let mut best: Option<Spare> = None;
        for (s, o) in fields.zip(offsets) {
            let new = self.spare(s, at + o)?;
            if new.map(|s| s.count) > best.map(|s| s.count) {
                best = new;
            }
        }
        Ok(best)
    }

    /// The bytes of an `s` at `at` with the most patterns it never has: the one table of valid
    /// values (RFC 0083 D4, D6).
    fn spare(&mut self, s: &Shape, at: u64) -> Result<Option<Spare>, NoLayout> {
        let l = self.ty(s)?;
        let of = |size: u64, start: u64, count: u64| {
            Some(Spare {
                at,
                size,
                start,
                count,
            })
        };
        Ok(match s {
            Shape::Scalar(Ty::Bool) => of(1, 2, 254),
            Shape::Char => of(4, 0x11_0000, 0xffef_0000),
            Shape::Ptr => of(pointer().0, 0, 1),
            // Blocks, at multiples of 8; null is not used, since an empty value may have no block.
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
            | Shape::Set(_)
            | Shape::Boxed(_) => of(8, 1, 7),
            Shape::Named(k) => self.spare(k.get(), at)?,
            Shape::Tuple(ss) => self.widest(ss.iter(), &l.offsets, at)?,
            Shape::Rec(_, fs) => self.widest(fs.iter().map(|(_, s)| s), &l.offsets, at)?,
            Shape::Sum(n, _) if self.declared.c_enums.borrow().contains(n) => None,
            Shape::Sum(_, vs) => match &l.sum {
                Some(SumLayout::Tagged { tag_size, .. }) => {
                    let all = 1u64.checked_shl(8 * *tag_size as u32).unwrap_or(u64::MAX);
                    of(*tag_size, vs.len() as u64, all - vs.len() as u64)
                }
                // The same bytes as its tag's, for the patterns the tag leaves.
                Some(SumLayout::Niche { niche, offsets, .. }) => {
                    let fields = vs[niche.full as usize].1.iter().map(|(_, s)| s);
                    let used = u64::from(niche.count);
                    self.widest(fields, offsets, at)?.map(|s| Spare {
                        start: s.start + used,
                        count: s.count - used,
                        ..s
                    })
                }
                None => None,
            },
            _ => None,
        })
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
            Shape::Ptr => {
                let (size, align) = pointer();
                plain(size, align)
            }
            // A handle, where `core.mem` says the word is inline.
            Shape::Atomic(_) | Shape::Cell(_) | Shape::Uninit(_) => {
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
            Shape::Rec(n, fs) if let Some(l) = self.fixed(n, fs.iter()) => return Ok(l),
            Shape::Rec(_, fs) => aggregate(
                &fs.iter()
                    .map(|(_, s)| self.ty(s))
                    .collect::<Result<Vec<_>, _>>()?,
            )?,
            Shape::Sum(n, vs) if let Some(l) = self.fixed(n, vs.iter().flat_map(|(_, fs)| fs)) => {
                return Ok(l);
            }
            // The tag takes the bytes before the first field, at most 8, so that an `Option` of an
            // 8-byte value is its image and the runtime need not unpack it.
            Shape::Sum(_, vs) => {
                let tag_size = match vs.len() {
                    0..=256 => 1,
                    257..=65536 => 2,
                    _ => 4,
                };
                if !self.work.charge(vs.len()) {
                    return Err(NoLayout::Resource);
                }
                if let Some(l) = self.niche_sum(vs)? {
                    return Ok(Rc::new(l));
                }
                let (mut variants, mut end, mut align, mut first) = (vec![], tag_size, tag_size, 8);
                for (_, fs) in vs {
                    let fields = fs.iter().map(|(_, s)| self.ty(s));
                    let fields = fields.collect::<Result<Vec<_>, _>>()?;
                    let (offsets, e) = place(tag_size, &fields)?;
                    for (f, o) in fields.iter().zip(&offsets).filter(|(f, _)| f.size > 0) {
                        (align, first) = (align.max(f.align), first.min(*o));
                    }
                    end = end.max(e);
                    variants.push(offsets);
                }
                let tag_size = (1 << first.ilog2()).min(align);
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
    fn a_sum_is_a_tag_then_its_variants_overlaid() {
        let s = sum("S", vec![vec![int(64)], vec![BOOL, BOOL], vec![]]);
        let l = layout(&s);
        assert_eq!((l.size, l.align), (16, 8));
        assert_eq!(
            l.sum,
            Some(SumLayout::Tagged {
                tag_size: 1,
                variants: vec![vec![8], vec![1, 2], vec![]]
            })
        );
    }

    #[test]
    fn a_tag_takes_the_bytes_before_the_first_field() {
        assert_eq!(sa(&sum("S", vec![vec![int(16)], vec![]])), (4, 2));
        assert_eq!(sa(&sum("S", vec![vec![int(32)], vec![]])), (8, 4));
        let o = sum("Option", vec![vec![int(64)], vec![]]);
        assert_eq!(sa(&o), (16, 8));
        assert!(elem(&o).is_image());
        // A small field goes in the tag's padding.
        let s = sum("S", vec![vec![int(64), BOOL], vec![]]);
        assert_eq!(elem(&s).to_string(), "16 0u1 8i8 1u1");
        // One variant with bytes of its own shares them with none.
        let r = sum("Result", vec![vec![Shape::Scalar(Ty::Unit)], vec![int(64)]]);
        assert_eq!(elem(&r).to_string(), "16 0u8 1u0 8i8");
    }

    #[test]
    fn a_tag_takes_the_patterns_its_payload_never_has() {
        let option = |s: &Shape| sum("Option", vec![vec![], vec![s.clone()]]);
        let text = |s: &Shape| elem(s).to_string();
        let flag = option(&BOOL);
        assert_eq!(text(&flag), "1 0u1!2+1:1 0u1?1=1");
        assert_eq!(text(&option(&flag)), "1 0u1!3+1:1 0u1!2+1:1?1=1 0u1?1=1");
        assert_eq!(text(&option(&Shape::Char)), "4 0u4!1114112+1:1 0u4?1=1");
        assert_eq!(text(&option(&Shape::Str)), "8 0u8!1+1:1 0u8?1=1");
        assert_eq!(text(&option(&Shape::Ptr)), "8 0u8!0+1:1 0u8?1=1");
        // A null pointer leaves no second pattern.
        assert_eq!(sa(&option(&option(&Shape::Ptr))), (16, 8));
        // Any variant without fields, and any place in the payload.
        let s = sum("S", vec![vec![], vec![int(64), Shape::Str], vec![], vec![]]);
        assert_eq!(text(&s), "16 8u8!1+3:1 0i8?1=1 8u8?2=1");
        // The tag of a sum has patterns to spare.
        let e = sum("E", vec![vec![], vec![], vec![]]);
        assert_eq!(text(&option(&e)), "1 0u1!3+1:1 0u1?1=1");
        let r = rec(vec![int(64), BOOL]);
        assert_eq!(text(&option(&r)), "16 8u1!2+1:1 0i8?1=1 8u1?2=1");
        // A number has none.
        assert_eq!(sa(&option(&F64)), (16, 8));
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
    fn default_layouts_are_those_of_version_2() {
        let s = sum("S", vec![vec![int(16), BOOL], vec![Shape::Char], vec![]]);
        let r = rec(vec![BOOL, int(16), s.clone(), Shape::Str, Shape::Char, F64]);
        let texts = [&s, &r].map(|s| elem(s).to_string());
        assert_eq!(
            texts,
            [
                "8 0u1 2i2?1=0 1u1?2=0 4u4?3=1",
                "32 30u1 28i2 16u1 18i2?1=0 17u1?2=0 20u4?3=1 0u8 24u4 8u8"
            ]
        );
        assert_eq!(yan_core::hash::LAYOUT_VERSION, 2);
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
        let cells: Vec<_> = m.cells.iter().map(|s| s.cell.to_string()).collect();
        assert_eq!(
            (m.elem.size, cells.join(" ")),
            (24, "[+22:1] [+8:1] [+10:4/2] [+14:8/2] [0]".into())
        );
        let s = Shape::Sum(
            "S".into(),
            vec![("V".into(), fields(&[8])), ("W".into(), fields(&[32]))],
        );
        let m = laid.mem(&s);
        assert!(m.exact);
        assert_eq!(m.elem.to_string(), "8 0u1 4i1?1=0 4i4?2=1");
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

    #[test]
    fn the_runtime_builds_regex_groups_with_the_layout_of_their_type() {
        let group = sum("Option", vec![vec![Shape::Str], vec![]]);
        assert_eq!(elem(&group).to_string(), yan_rt::regexabi::GROUP_ELEM);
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
                repr(Base::C { tag: None }, None, None),
            ),
            "D" => (Body::Record(fields(&["u8"])), None),
            _ => return None,
        };
        Some(Decl {
            params: Vec::new(),
            body,
            repr,
            claims: Vec::new(),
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
                    claims: Vec::new(),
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
                claims: Vec::new(),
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
                claims: Vec::new(),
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
            claims: Vec::new(),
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
