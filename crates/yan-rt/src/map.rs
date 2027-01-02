//! `dict` for native code: entries of key then value slots in insertion order, found by the
//! canonical encoding of the key's slots ([`Enc`]), so equal keys (`Str` by content, `-0.0` as
//! `0.0`) are one entry and the order matches the interpreter's (17.3, R475).

use crate::envhandler::zone_id;
use crate::keyhash::Enc;
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::timeabi::{join, join_u128};

use crate::os::HashMap;
use crate::table::{Hash, Spot, Table};
use alloc::borrow::Cow;

/// How a key's slots encode, from the schema text the lowering builds:
/// `i<bits>`, `u<bits>`, `c` (`char`), `f`, `b`, `n` (unit), `s` (`Str`), `y` (`bytes`), `g`
/// (`bigint`), `p` (`Path`), `w` (`WindowsPath`), `t` (nanoseconds: `Duration`, `Instant`,
/// `MonoInstant`), `D` (`PlainDate`), `T` (`PlainTime`), `X` (`PlainDateTime`), `P` (`Period`),
/// `Z` (`TimeZone`), `(..)` tuple, `{name|..}` record, `<name|..;..>` sum (a tag slot, then every
/// variant's fields). A type the interpreter holds as one value encodes as that value, whatever
/// slots native code splits it into, so its `key_hash` is the interpreter's (R884, #4174).
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Key {
    /// An integer of `bits` bits: one slot, or for `i128` and `u128` two, `hi` then `lo`,
    /// ordered and encoded as the one value they hold.
    Int(u32, bool),
    /// The fields of a `@layout(bits(uN))` record in one slot, the lowest first, each its width and
    /// whether it is signed: ordered field by field, encoded as the integer they are packed in.
    Bits(Vec<(u32, bool)>),
    /// A `char` slot, its code point: ordered as one, encoded as a `char` is, so its `key_hash`
    /// is the interpreter's (R884).
    Char,
    Float,
    Bool,
    Unit,
    Str,
    /// A `Path` block: a `Str` block ordered by its parts.
    Path,
    /// A `WindowsPath` block: a `Str` block ordered, equal and hashed by its folded parts.
    WinPath,
    /// A `bytes` block (`yan_rt::bytes`).
    Bytes,
    /// A `bigint` block (`yan_rt::bigint`): ordered by value, encoded by its decimal text as the
    /// interpreter encodes a `bigint` (RFC 0042, R884).
    BigInt,
    /// Nanoseconds in two slots, `hi` then `lo`: a `Duration`, `Instant` or `MonoInstant`.
    Nanos,
    /// A `PlainDate`: its day number from 1970-01-01.
    Date,
    /// A `PlainTime`: its nanosecond of the day.
    Time,
    /// A `PlainDateTime`: a day number then a nanosecond of the day.
    DateTime,
    /// A `Period`: its years, months, weeks and days.
    Period,
    /// A `TimeZone`: its interned ID (`crate::envhandler::intern`).
    Zone,
    Tuple(Vec<Key>),
    Rec(String, Vec<Key>),
    Sum(Vec<(String, Vec<Key>)>),
}

impl Key {
    fn width(&self) -> usize {
        match self {
            Key::Tuple(ks) | Key::Rec(_, ks) => ks.iter().map(Key::width).sum(),
            Key::Sum(vs) => {
                1 + vs
                    .iter()
                    .flat_map(|(_, ks)| ks)
                    .map(Key::width)
                    .sum::<usize>()
            }
            Key::Int(128, _) | Key::Nanos | Key::DateTime => 2,
            Key::Period => 4,
            _ => 1,
        }
    }

    /// Whether the elements `a` and `b` of equal layout are equal from slot `*at`, as `==` reads
    /// them: a NaN is not equal to anything.
    ///
    /// # Safety
    /// Every `Str` slot holds a live `Str` block.
    pub(crate) unsafe fn eq(&self, a: &[u64], b: &[u64], at: &mut usize) -> bool {
        match self.eq_in(a, b, at, &Raw) {
            Ok(eq) => eq,
            Err(e) => match e {},
        }
    }

    /// [`Key::eq`] with the blocks read through `blk`.
    pub fn eq_in<B: Blocks>(
        &self,
        a: &[u64],
        b: &[u64],
        at: &mut usize,
        blk: &B,
    ) -> Result<bool, B::Err> {
        Ok(match self {
            Key::Float => {
                let eq = f64::from_bits(a[*at]) == f64::from_bits(b[*at]);
                *at += 1;
                eq
            }
            Key::Tuple(ks) | Key::Rec(_, ks) => {
                let mut eq = true;
                for k in ks {
                    // Every field is read, so `at` ends past the element.
                    eq &= k.eq_in(a, b, at, blk)?;
                }
                eq
            }
            Key::Sum(vs) => {
                if a[*at] != b[*at] {
                    // A tuple reads on past an unequal field, so `at` ends past the element.
                    *at += self.width();
                    return Ok(false);
                }
                let tag = a[*at];
                *at += 1;
                let mut eq = true;
                for (i, (_, ks)) in vs.iter().enumerate() {
                    if i as u64 == tag {
                        for k in ks {
                            eq &= k.eq_in(a, b, at, blk)?;
                        }
                    } else {
                        *at += ks.iter().map(Key::width).sum::<usize>();
                    }
                }
                eq
            }
            _ => self.cmp_in(a, b, at, blk)?.is_eq(),
        })
    }

    /// Order the elements `a` and `b` of equal layout from slot `*at`, as `Ord` does.
    ///
    /// # Safety
    /// Every `Str` slot holds a live `Str` block.
    pub(crate) unsafe fn cmp(&self, a: &[u64], b: &[u64], at: &mut usize) -> core::cmp::Ordering {
        match self.cmp_in(a, b, at, &Raw) {
            Ok(o) => o,
            Err(e) => match e {},
        }
    }

    /// [`Key::cmp`] with the blocks read through `blk`.
    pub fn cmp_in<B: Blocks>(
        &self,
        a: &[u64],
        b: &[u64],
        at: &mut usize,
        blk: &B,
    ) -> Result<core::cmp::Ordering, B::Err> {
        use core::cmp::Ordering::Equal;
        // Read lazily: an empty tuple or record has no slot, so `*at` may be past the end.
        let words = || (a[*at], b[*at]);
        // A value of `n` slots: the two words of a 128-bit one, or its slots as `i64`s.
        let n = self.width();
        let pair = |w: &[u64]| (w[*at] as i64, w[*at + 1] as i64);
        let ord = match self {
            Key::Int(128, false) => {
                let ((xh, xl), (yh, yl)) = (pair(a), pair(b));
                join_u128(xh, xl).cmp(&join_u128(yh, yl))
            }
            Key::Int(128, true) | Key::Nanos => {
                let ((xh, xl), (yh, yl)) = (pair(a), pair(b));
                join(xh, xl).cmp(&join(yh, yl))
            }
            Key::Date | Key::Time | Key::DateTime | Key::Period => {
                let signed = |x: &u64| *x as i64;
                let (x, y) = (&a[*at..*at + n], &b[*at..*at + n]);
                x.iter().map(signed).cmp(y.iter().map(signed))
            }
            Key::Zone => {
                let (x, y) = words();
                zone_id(x as i64).cmp(&zone_id(y as i64))
            }
            Key::Int(bits, signed) => {
                let (x, y) = words();
                let sh = 64 - bits;
                let n = |v: u64| {
                    if *signed {
                        i128::from(((v << sh) as i64) >> sh)
                    } else {
                        i128::from((v << sh) >> sh)
                    }
                };
                n(x).cmp(&n(y))
            }
            Key::Bits(fields) => {
                let (x, y) = words();
                let mut low = 0;
                let orders = fields.iter().map(|&(width, signed)| {
                    let field = |w: u64| {
                        let top = w << (64 - width - low);
                        // The sign bit flipped, a signed field orders as an unsigned one.
                        (top ^ u64::from(signed) << 63) >> (64 - width)
                    };
                    let o = field(x).cmp(&field(y));
                    low += width;
                    o
                });
                orders.fold(Equal, core::cmp::Ordering::then)
            }
            Key::Char => {
                let (x, y) = words();
                (x as u32).cmp(&(y as u32))
            }
            Key::Float => {
                let (x, y) = words();
                crate::num::float_cmp(f64::from_bits(x), f64::from_bits(y))
            }
            Key::Bool => {
                let (x, y) = words();
                (x as u8 != 0).cmp(&(y as u8 != 0))
            }
            Key::Unit => Equal,
            Key::Str => {
                let (x, y) = words();
                blk.text(x)?.cmp(&blk.text(y)?)
            }
            Key::Path => {
                let (x, y) = words();
                let (x, y) = (blk.text(x)?, blk.text(y)?);
                let parts = |p: &str| crate::path::Parsed::posix(p).parts();
                parts(&x).cmp(&parts(&y))
            }
            Key::WinPath => {
                let (x, y) = words();
                let (x, y) = (blk.text(x)?, blk.text(y)?);
                let parts = |p: &str| crate::path::Parsed::windows(p).folded_parts();
                parts(&x).cmp(&parts(&y))
            }
            Key::Bytes => {
                let (x, y) = words();
                blk.bytes(x)?.cmp(&blk.bytes(y)?)
            }
            Key::BigInt => {
                let (x, y) = words();
                crate::bigint::order(&blk.bytes(x)?, &blk.bytes(y)?)
            }
            Key::Tuple(ks) | Key::Rec(_, ks) => {
                for k in ks {
                    let o = k.cmp_in(a, b, at, blk)?;
                    if o != Equal {
                        return Ok(o);
                    }
                }
                return Ok(Equal);
            }
            Key::Sum(vs) => {
                let (x, y) = words();
                if x != y {
                    return Ok(x.cmp(&y));
                }
                *at += 1;
                for (i, (_, ks)) in vs.iter().enumerate() {
                    if i as u64 == x {
                        for k in ks {
                            let o = k.cmp_in(a, b, at, blk)?;
                            if o != Equal {
                                return Ok(o);
                            }
                        }
                    } else {
                        *at += ks.iter().map(Key::width).sum::<usize>();
                    }
                }
                return Ok(Equal);
            }
        };
        *at += n;
        Ok(ord)
    }

    /// Encode the slots `w[*at..]`, advancing `at` past them.
    fn enc<B: Blocks>(
        &self,
        w: &[u64],
        at: &mut usize,
        out: &mut Enc,
        b: &B,
    ) -> Result<(), B::Err> {
        // Read lazily: an empty tuple or record has no slot, so `*at` may be past the end.
        let word = || w[*at];
        let n = self.width();
        // The slots of a value of more than one, as `i64`s.
        let x = |i: usize| w[*at + i] as i64;
        match self {
            Key::Int(128, false) => out.uint(join_u128(x(0), x(1))),
            Key::Int(128, true) => out.int(join(x(0), x(1))),
            Key::Nanos => out.nanos(join(x(0), x(1))),
            Key::Date => out.civil(0, &crate::civil::key_iso(0, &[x(0)])),
            Key::Time => out.civil(1, &crate::civil::key_iso(1, &[x(0)])),
            Key::DateTime => out.civil(2, &crate::civil::key_iso(2, &[x(0), x(1)])),
            Key::Period => out.period([x(0), x(1), x(2), x(3)]),
            Key::Zone => out.zone(&zone_id(word() as i64)),
            Key::Int(bits, signed) => {
                let x = word();
                let sh = 64 - bits;
                let n = if *signed {
                    i128::from(((x << sh) as i64) >> sh)
                } else {
                    i128::from((x << sh) >> sh)
                };
                out.int(n);
            }
            Key::Bits(fields) => {
                let width: u32 = fields.iter().map(|(w, _)| w).sum();
                let sh = 64 - width;
                out.int(((word() << sh) >> sh).into());
            }
            Key::Char => {
                out.char(char::from_u32(word() as u32).expect("a `char` slot holds a code point"))
            }
            Key::Float => out.float(f64::from_bits(word())),
            Key::Bool => out.bool(word() as u8 != 0),
            Key::Unit => out.unit(),
            Key::Str | Key::Path => out.text(&b.text(word())?),
            Key::WinPath => out.win_path(&b.text(word())?.to_lowercase()),
            Key::Bytes => out.bytes(&b.bytes(word())?),
            Key::BigInt => out.bigint(&big_text(&b.bytes(word())?)),
            Key::Tuple(ks) => {
                out.seq(ks.len());
                for k in ks {
                    k.enc(w, at, out, b)?;
                }
                return Ok(());
            }
            Key::Rec(name, ks) => {
                out.data(name);
                for k in ks {
                    k.enc(w, at, out, b)?;
                }
                return Ok(());
            }
            Key::Sum(vs) => {
                let x = word();
                *at += 1;
                for (i, (name, ks)) in vs.iter().enumerate() {
                    if i as u64 == x {
                        out.data(name);
                        for k in ks {
                            k.enc(w, at, out, b)?;
                        }
                    } else {
                        *at += ks.iter().map(Key::width).sum::<usize>();
                    }
                }
                return Ok(());
            }
        }
        *at += n;
        Ok(())
    }
}

/// Whether the element at `a` equals the one at `b`, both laid out as `schema` says.
///
/// # Safety
/// `schema` is a `Str` block; `a` and `b` point to elements of its layout with live `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_key_eq(schema: *const String, a: *const u64, b: *const u64) -> u8 {
    // SAFETY: the caller's contract.
    unsafe {
        let key = parse(&mut (*schema).as_str());
        let w = key.width();
        u8::from(key.eq(
            core::slice::from_raw_parts(a, w),
            core::slice::from_raw_parts(b, w),
            &mut 0,
        ))
    }
}

/// # Safety
/// As [`yan_rt_key_eq`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_key_cmp(
    schema: *const String,
    a: *const u64,
    b: *const u64,
) -> i64 {
    // SAFETY: the caller's contract.
    unsafe {
        let key = parse(&mut (*schema).as_str());
        let w = key.width();
        key.cmp(
            core::slice::from_raw_parts(a, w),
            core::slice::from_raw_parts(b, w),
            &mut 0,
        ) as i64
    }
}

/// The text of a `bigint` in a key. A stack bound goes by the name of this function, and leaves it
/// out where no key of the program holds one.
#[inline(never)]
fn big_text(bytes: &[u8]) -> String {
    crate::bigint::show(bytes)
}

pub(crate) fn parse(s: &mut &str) -> Key {
    let c = s.as_bytes()[0];
    *s = &s[1..];
    let digits = |s: &mut &str| {
        let n = s.bytes().take_while(u8::is_ascii_digit).count();
        let (d, rest) = s.split_at(n);
        *s = rest;
        d.parse().expect("bits")
    };
    let name = |s: &mut &str| {
        let (n, rest) = s.split_once('|').expect("a name");
        *s = rest;
        n.to_owned()
    };
    let until = |s: &mut &str, end: u8| {
        let mut ks = Vec::new();
        while s.as_bytes()[0] != end {
            ks.push(parse(s));
        }
        *s = &s[1..];
        ks
    };
    match c {
        b'i' => Key::Int(digits(s), true),
        b'u' => Key::Int(digits(s), false),
        b'#' => {
            let mut fields = Vec::new();
            while let Some(sign @ (b'i' | b'u')) = s.bytes().next() {
                *s = &s[1..];
                fields.push((digits(s), sign == b'i'));
            }
            *s = &s[1..];
            Key::Bits(fields)
        }
        b'c' => Key::Char,
        b'f' => Key::Float,
        b'b' => Key::Bool,
        b'n' => Key::Unit,
        b's' => Key::Str,
        b'y' => Key::Bytes,
        b'g' => Key::BigInt,
        b'p' => Key::Path,
        b'w' => Key::WinPath,
        b't' => Key::Nanos,
        b'D' => Key::Date,
        b'T' => Key::Time,
        b'X' => Key::DateTime,
        b'P' => Key::Period,
        b'Z' => Key::Zone,
        b'(' => Key::Tuple(until(s, b')')),
        b'{' => {
            let n = name(s);
            Key::Rec(n, until(s, b'}'))
        }
        b'<' => {
            let mut vs = Vec::new();
            while s.as_bytes()[0] != b'>' {
                let n = name(s);
                vs.push((n, until(s, b';')));
            }
            *s = &s[1..];
            Key::Sum(vs)
        }
        _ => panic!("map key schema"),
    }
}

/// Reads the blocks a key's slots point to, so native code (raw pointers) and the machine
/// (abstract memory) encode keys with one routine.
pub trait Blocks {
    type Err;
    fn text(&self, block: u64) -> Result<Cow<'_, str>, Self::Err>;
    fn bytes(&self, block: u64) -> Result<Cow<'_, [u8]>, Self::Err>;
}

/// Blocks as native code holds them: slots are live pointers.
struct Raw;

impl Blocks for Raw {
    type Err = core::convert::Infallible;

    fn text(&self, block: u64) -> Result<Cow<'_, str>, Self::Err> {
        // SAFETY: a `Str` slot holds a live `Str` block.
        Ok(Cow::Borrowed(unsafe { &*(block as *const String) }))
    }

    fn bytes(&self, block: u64) -> Result<Cow<'_, [u8]>, Self::Err> {
        // SAFETY: as above, for `bytes` blocks.
        Ok(Cow::Borrowed(unsafe { &*(block as *const Vec<u8>) }))
    }
}

/// A map's key layout: the schema parsed once.
#[derive(Debug, Clone)]
pub struct Layout(Key);

impl Layout {
    pub fn parse(schema: &str) -> Layout {
        Layout(parse(&mut &*schema))
    }

    pub fn width(&self) -> usize {
        self.0.width()
    }

    /// Order the elements in slots `a` and `b`, as `Ord` does on the keys they hold.
    pub fn cmp<B: Blocks>(
        &self,
        a: &[u64],
        b: &[u64],
        blocks: &B,
    ) -> Result<core::cmp::Ordering, B::Err> {
        self.0.cmp_in(a, b, &mut 0, blocks)
    }

    /// Whether the elements in slots `a` and `b` are equal, as `==` reads them.
    pub fn eq<B: Blocks>(&self, a: &[u64], b: &[u64], blocks: &B) -> Result<bool, B::Err> {
        self.0.eq_in(a, b, &mut 0, blocks)
    }

    /// The canonical encoding of the key in slots `w`; equal keys encode equal.
    pub fn encode<B: Blocks>(&self, w: &[u64], blocks: &B) -> Result<Vec<u8>, B::Err> {
        let mut e = Enc::new();
        self.0.enc(w, &mut 0, &mut e, blocks)?;
        Ok(e.into_bytes())
    }
}

/// Entry positions by encoded key, in insertion order: removal closes the gap.
#[derive(Debug, Clone, Default)]
pub struct KeyIndex(HashMap<Vec<u8>, usize>);

impl KeyIndex {
    pub fn find(&self, enc: &[u8]) -> Option<usize> {
        self.0.get(enc).copied()
    }

    /// Adds an absent key as the last entry, returning its position.
    pub fn push(&mut self, enc: Vec<u8>) -> Option<usize> {
        let i = self.0.len();
        match self.0.entry(enc) {
            crate::os::hash_map::Entry::Vacant(e) => {
                e.insert(i);
                Some(i)
            }
            crate::os::hash_map::Entry::Occupied(_) => None,
        }
    }

    /// Removes `enc`, returning its former position.
    pub fn remove(&mut self, enc: &[u8]) -> Option<usize> {
        let i = self.0.remove(enc)?;
        for j in self.0.values_mut() {
            if *j > i {
                *j -= 1;
            }
        }
        Some(i)
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// A part of a key that is read in place, and the slot it is in.
#[derive(Clone, Copy, Debug)]
enum Part {
    /// The low bits of a slot, all but `high` of them.
    Word {
        at: usize,
        high: u32,
    },
    Str {
        at: usize,
    },
    Bytes {
        at: usize,
    },
}

/// How the index reads the keys of a map.
#[derive(Clone, Debug)]
enum Read {
    /// The low bits of the first slot, all but this many of them, as most keys are.
    Word(u32),
    /// A text, or `bytes`, in the first slot.
    Str,
    Bytes,
    /// Keys that are equal when all of these parts are.
    Parts(Vec<Part>),
    /// By their canonical encoding, for keys whose equal values differ in their slots.
    Encoded,
}

impl Read {
    fn of(key: &Key) -> Read {
        let mut parts = Vec::new();
        if !Self::parts(key, &mut 0, &mut parts) {
            return Read::Encoded;
        }
        match parts[..] {
            [Part::Word { at: 0, high }] => Read::Word(high),
            [Part::Str { at: 0 }] => Read::Str,
            [Part::Bytes { at: 0 }] => Read::Bytes,
            _ => Read::Parts(parts),
        }
    }

    /// Adds the parts of `key` from slot `at` on, or is false where it has others.
    fn parts(key: &Key, at: &mut usize, out: &mut Vec<Part>) -> bool {
        let here = *at;
        let part = match key {
            Key::Int(bits @ ..=64, _) => Part::Word {
                at: here,
                high: 64 - bits,
            },
            Key::Char => Part::Word { at: here, high: 32 },
            Key::Bool => Part::Word { at: here, high: 56 },
            Key::Str => Part::Str { at: here },
            Key::Bytes => Part::Bytes { at: here },
            Key::Unit => {
                *at += 1;
                return true;
            }
            Key::Tuple(ks) | Key::Rec(_, ks) => return ks.iter().all(|k| Self::parts(k, at, out)),
            _ => return false,
        };
        *at += 1;
        out.push(part);
        true
    }
}

impl Part {
    #[inline]
    fn hash(self, w: &[u64], h: &mut Hash) {
        match self {
            Part::Word { at, high } => h.word(w[at] << high),
            // SAFETY: a `Str` slot holds a live `Str` block.
            Part::Str { at } => h.bytes(unsafe { &*(w[at] as *const String) }.as_bytes()),
            // SAFETY: as above, for `bytes` blocks.
            Part::Bytes { at } => h.bytes(unsafe { &*(w[at] as *const Vec<u8>) }),
        }
    }

    #[inline]
    fn same(self, a: &[u64], b: &[u64]) -> bool {
        match self {
            Part::Word { at, high } => (a[at] ^ b[at]) << high == 0,
            // SAFETY: as in `hash`.
            Part::Str { at } => unsafe { *(a[at] as *const String) == *(b[at] as *const String) },
            // SAFETY: as in `hash`.
            Part::Bytes { at } => unsafe {
                *(a[at] as *const Vec<u8>) == *(b[at] as *const Vec<u8>)
            },
        }
    }
}

pub struct Map {
    key: Key,
    read: Read,
    kw: usize,
    vw: usize,
    /// Entries of `kw + vw` slots, in insertion order.
    data: Vec<u64>,
    index: Table,
}

impl Map {
    /// The entries' slots, `kw + vw` each, in insertion order.
    pub(crate) fn slots(&self) -> &[u64] {
        &self.data
    }

    /// A new block: `kw`-slot keys laid out as `schema`, `vw`-slot values.
    pub(crate) fn new(schema: &str, kw: usize, vw: usize) -> *mut Map {
        let mut s = schema;
        let key = parse(&mut s);
        debug_assert_eq!(key.width(), kw);
        let m = Box::into_raw(Box::new(Map {
            read: Read::of(&key),
            key,
            kw,
            vw,
            data: Vec::new(),
            index: Table::default(),
        }));
        crate::heap::block_taken(m as usize, crate::heap::release_box::<Map>);
        // SAFETY: this is a fresh runtime map with a matching free path.
        unsafe { crate::pool::track_container(m as usize, crate::pool::Container::Map) };
        m
    }

    fn stride(&self) -> usize {
        self.kw + self.vw
    }

    fn len(&self) -> usize {
        self.index.len()
    }

    fn entry(&mut self, i: usize) -> *mut u64 {
        let s = self.stride();
        self.data[i * s..].as_mut_ptr()
    }

    /// The place of the entry with the key in slots `w`, or where one would go. The most frequent kinds of key have
    /// a search of their own, without the choice by kind in it.
    #[inline(always)]
    fn find(&self, w: &[u64]) -> Result<usize, Spot> {
        let (s, data) = (self.stride(), &self.data[..]);
        match self.read {
            Read::Word(high) => {
                let x = w[0] << high;
                (self.index).find(|h| h.word(x), |i| data[i * s] << high == x)
            }
            // SAFETY: a `Str` slot holds a live `Str` block.
            Read::Str => {
                let text = |at: u64| unsafe { &*(at as *const String) }.as_bytes();
                self.find_bytes(text(w[0]), text)
            }
            // SAFETY: as above, for `bytes` blocks.
            Read::Bytes => {
                let bytes = |at: u64| unsafe { &*(at as *const Vec<u8>) }.as_slice();
                self.find_bytes(bytes(w[0]), bytes)
            }
            _ => self.find_other(w),
        }
    }

    #[inline(never)]
    fn find_bytes<'a>(&self, x: &[u8], text: impl Fn(u64) -> &'a [u8]) -> Result<usize, Spot> {
        let (s, data) = (self.stride(), &self.data[..]);
        (self.index).find(|h| h.bytes(x), |i| text(data[i * s]) == x)
    }

    #[inline(never)]
    fn find_other(&self, w: &[u64]) -> Result<usize, Spot> {
        let s = self.stride();
        let key = |i: usize| &self.data[i * s..i * s + self.kw];
        if let Read::Parts(ps) = &self.read {
            return self.index.find(
                |h| ps.iter().for_each(|p| p.hash(w, h)),
                |i| ps.iter().all(|p| p.same(w, key(i))),
            );
        }
        let e = self.key_enc(w);
        (self.index).find(|h| h.bytes(&e), |i| self.key_enc(key(i)) == e)
    }

    /// The index, and how it hashes the key of an entry.
    fn hashed(&mut self) -> (&mut Table, impl Fn(usize, &mut Hash)) {
        let (key, read, data) = (&self.key, &self.read, &self.data);
        let (s, kw) = (self.kw + self.vw, self.kw);
        let hash = move |i: usize, h: &mut Hash| {
            let w = &data[i * s..i * s + kw];
            match read {
                Read::Word(high) => h.word(w[0] << high),
                // SAFETY: a `Str` slot holds a live `Str` block.
                Read::Str => h.bytes(unsafe { &*(w[0] as *const String) }.as_bytes()),
                // SAFETY: as above, for `bytes` blocks.
                Read::Bytes => h.bytes(unsafe { &*(w[0] as *const Vec<u8>) }),
                Read::Parts(ps) => ps.iter().for_each(|p| p.hash(w, h)),
                Read::Encoded => h.bytes(&encoded(key, w)),
            }
        };
        (&mut self.index, hash)
    }

    fn key_enc(&self, w: &[u64]) -> Vec<u8> {
        encoded(&self.key, w)
    }
}

/// The canonical encoding of the key in slots `w`.
fn encoded(key: &Key, w: &[u64]) -> Vec<u8> {
    let mut e = Enc::new();
    match key.enc(w, &mut 0, &mut e, &Raw) {
        Ok(()) => e.into_bytes(),
        Err(never) => match never {},
    }
}

/// The slots of the key at `key`.
///
/// # Safety
/// `key` points to `m.kw` slots of a live key.
unsafe fn words<'a>(m: &Map, key: *const u64) -> &'a [u64] {
    if m.kw == 0 {
        return &[];
    }
    // SAFETY: the caller's contract.
    unsafe { core::slice::from_raw_parts(key, m.kw) }
}

/// A dict of `kw`-slot keys encoded by `schema` and `vw`-slot values.
///
/// # Safety
/// `schema` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_new(kw: u64, vw: u64, schema: *const String) -> *mut Map {
    // SAFETY: the caller's contract.
    Map::new(unsafe { &*schema }, kw as usize, vw as usize)
}

/// The value slots of `key`'s entry, or null.
///
/// # Safety
/// `m` is a `Map` block; `key` points to its key slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_find(m: *mut Map, key: *const u64) -> *mut u64 {
    // SAFETY: the caller supplies a live map, whose slots may retain new blocks.
    unsafe { crate::pool::track_container(m as usize, crate::pool::Container::Map) };
    // SAFETY: the caller's contract.
    let m = unsafe { &mut *m };
    // SAFETY: as above.
    match m.find(unsafe { words(m, key) }) {
        Ok(i) => m.entry(i).wrapping_add(m.kw),
        Err(_) => core::ptr::null_mut(),
    }
}

/// [`yan_rt_map_find`] for the key that is bytes `i` to `j` of `b`.
///
/// # Safety
/// `m` is a `Map` block whose keys are `bytes`, and `b` a `bytes` block that has those bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_find_part(
    m: *mut Map,
    b: *const Vec<u8>,
    i: i64,
    j: i64,
) -> *mut u64 {
    // SAFETY: the caller supplies a live map, whose slots may retain new blocks.
    unsafe { crate::pool::track_container(m as usize, crate::pool::Container::Map) };
    // SAFETY: the caller's contract.
    let (m, part) = unsafe { (&mut *m, (&*b).get_unchecked(i as usize..j as usize)) };
    // SAFETY: a `bytes` slot holds a live `bytes` block.
    let key = |at: u64| unsafe { &*(at as *const Vec<u8>) }.as_slice();
    match m.find_bytes(part, key) {
        Ok(i) => m.entry(i).wrapping_add(m.kw),
        Err(_) => core::ptr::null_mut(),
    }
}

/// A `bounds` panic for indexing with `key` of static type `ty`, which is not in the dict: the
/// message shows the key as the side `code` names with the string `shown`
/// (`yan_rt::panic_text::Side::decode`: a number's `repr`, a type name, or text's content), and
/// the fields are [`crate::abi::key_fields`] (R884).
///
/// # Safety
/// As [`yan_rt_map_find`]; `ty` and `shown` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_map_missing(
    m: *mut Map,
    key: *const u64,
    ty: *const String,
    shown: *const String,
    code: i64,
) -> ! {
    // SAFETY: the caller's contract.
    let (fields, shown) = unsafe { (map_missing_fields(m, key, &*ty), &*shown) };
    crate::abi::set_panic_fields(fields);
    let key = crate::panic_text::Side::decode(code, shown);
    crate::abi::panic_with("bounds", &crate::panic_text::missing_key(key, false))
}

/// The fields of [`yan_rt_map_missing`].
///
/// # Safety
/// As [`yan_rt_map_find`].
unsafe fn map_missing_fields(
    m: *const Map,
    key: *const u64,
    ty: &str,
) -> Vec<(&'static str, crate::abi::PanicOperand)> {
    // SAFETY: the caller's contract.
    let enc = unsafe { (*m).key_enc(words(&*m, key)) };
    crate::abi::key_fields(crate::keyhash::hash(&enc), ty)
}

/// A `bounds` panic for indexing a sorted dict with `key`, whose slots `schema` encodes as a
/// dict key's (`yan_rt_map_new`) and whose static type is `ty`, which it does not hold: shown as
/// the side `code` names with the string `shown`, with the fields of [`yan_rt_map_missing`].
///
/// # Safety
/// `key` points to the slots of a live key; `schema`, `ty` and `shown` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_sorted_missing(
    key: *const u64,
    schema: *const String,
    ty: *const String,
    shown: *const String,
    code: i64,
) -> ! {
    // SAFETY: the caller's contract.
    let (fields, shown) = unsafe { (sorted_missing_fields(key, &*schema, &*ty), &*shown) };
    crate::abi::set_panic_fields(fields);
    let key = crate::panic_text::Side::decode(code, shown);
    crate::abi::panic_with("bounds", &crate::panic_text::missing_key(key, true))
}

/// The fields of [`yan_rt_sorted_missing`].
///
/// # Safety
/// As [`yan_rt_sorted_missing`].
unsafe fn sorted_missing_fields(
    key: *const u64,
    schema: &str,
    ty: &str,
) -> Vec<(&'static str, crate::abi::PanicOperand)> {
    let layout = Layout::parse(schema);
    let w = match layout.width() {
        0 => &[][..],
        // SAFETY: the caller's contract.
        n => unsafe { core::slice::from_raw_parts(key, n) },
    };
    let enc = match layout.encode(w, &Raw) {
        Ok(e) => e,
        Err(never) => match never {},
    };
    crate::abi::key_fields(crate::keyhash::hash(&enc), ty)
}

/// Add an entry for `key`, which is not in the dict: its slots are copied in, and the entry's
/// value slots, valid until the dict next changes, are returned for the caller to fill.
///
/// # Safety
/// `m` is a `Map` block that nothing else borrows; `key` points to its key slots, which the
/// dict owns from now on.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_push(m: *mut Map, key: *const u64) -> *mut u64 {
    // SAFETY: the caller supplies a live map, whose slots may retain new blocks.
    unsafe { crate::pool::track_container(m as usize, crate::pool::Container::Map) };
    // SAFETY: the caller's contract.
    let m = unsafe { &mut *m };
    // SAFETY: as above.
    let w = unsafe { words(m, key) };
    let Err(spot) = m.find(w) else {
        crate::abi::panic_with("value", "duplicate map key")
    };
    let i = m.len();
    m.data.extend_from_slice(w);
    m.data.resize(m.data.len() + m.vw, 0);
    let (index, key) = m.hashed();
    index.push(spot, key);
    m.entry(i).wrapping_add(m.kw)
}

/// Remove `key`'s entry, keeping the order of the rest: its key then value slots go to `out`
/// and the result is 1; 0 when there is none.
///
/// # Safety
/// As [`yan_rt_map_push`]; `out` points to `kw + vw` writable slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_remove(m: *mut Map, key: *const u64, out: *mut u64) -> u64 {
    // SAFETY: the caller's contract.
    let m = unsafe { &mut *m };
    // SAFETY: as above.
    let Ok(i) = m.find(unsafe { words(m, key) }) else {
        return 0;
    };
    let (index, key) = m.hashed();
    index.remove(i, key);
    let s = m.stride();
    // SAFETY: as above.
    let out = unsafe { core::slice::from_raw_parts_mut(out, s) };
    out.copy_from_slice(&m.data[i * s..(i + 1) * s]);
    m.data.drain(i * s..(i + 1) * s);
    1
}

/// Whether `m` is a `replay` handler id, which stands in for the dict of a `Proc` handler (the
/// handler of `std.proc` is that dict) and so reaches the drop of a map as an empty one.
fn is_replay(m: *const Map) -> bool {
    m as u64 >= crate::replay::REPLAY_BASE as u64
}

/// # Safety
/// `m` is a `Map` block, or a `replay` handler id.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_len(m: *const Map) -> i64 {
    if is_replay(m) {
        return 0;
    }
    // SAFETY: the caller's contract.
    unsafe { (*m).len() as i64 }
}

/// The key then value slots of the `i`th entry in order; `i` is below the length.
///
/// # Safety
/// `m` is a `Map` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_at(m: *mut Map, i: i64) -> *mut u64 {
    // SAFETY: the caller supplies a live map, whose slots may retain new blocks.
    unsafe { crate::pool::track_container(m as usize, crate::pool::Container::Map) };
    // SAFETY: the caller's contract.
    unsafe { (*m).entry(i as usize) }
}

/// A copy of the slots; the caller copies the blocks they hold.
///
/// # Safety
/// `m` is a `Map` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_copy(m: *const Map) -> *mut Map {
    // SAFETY: the caller's contract.
    let m = unsafe { &*m };
    let c = Box::into_raw(Box::new(Map {
        key: m.key.clone(),
        read: m.read.clone(),
        kw: m.kw,
        vw: m.vw,
        data: m.data.clone(),
        index: m.index.clone(),
    }));
    crate::heap::block_taken(c as usize, crate::heap::release_box::<Map>);
    // SAFETY: this is a fresh runtime map with a matching free path.
    unsafe { crate::pool::track_container(c as usize, crate::pool::Container::Map) };
    c
}

/// Free a `Map` block, not the blocks its slots hold.
///
/// # Safety
/// `m` is a `Map` block that nothing uses afterwards, or a `replay` handler id.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_map_free(m: *mut Map) {
    if is_replay(m) {
        return;
    }
    crate::heap::block_freed(m as usize);
    // SAFETY: the caller's contract; the block came from `Box::into_raw`.
    drop(unsafe { Box::from_raw(m) });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schema_parses_nested_keys() {
        let k = parse(&mut "({P|i64s}<Some|f;None|;>b)");
        assert_eq!(
            k,
            Key::Tuple(vec![
                Key::Rec("P".into(), vec![Key::Int(64, true), Key::Str]),
                Key::Sum(vec![
                    ("Some".into(), vec![Key::Float]),
                    ("None".into(), vec![])
                ]),
                Key::Bool,
            ])
        );
        assert_eq!(k.width(), 5);
    }

    #[test]
    fn insertion_order_survives_removal() {
        let schema = "i64".to_owned();
        // SAFETY: live blocks and slots throughout.
        unsafe {
            let m = yan_rt_map_new(1, 1, &schema);
            for k in [3u64, 1, 2] {
                *yan_rt_map_push(m, &k) = k * 10;
            }
            let mut out = [0u64; 2];
            assert_eq!(yan_rt_map_remove(m, &1, out.as_mut_ptr()), 1);
            assert_eq!(out, [1, 10]);
            assert_eq!(yan_rt_map_len(m), 2);
            assert_eq!(*yan_rt_map_at(m, 1), 2);
            assert_eq!(*yan_rt_map_find(m, &2), 20);
            assert!(yan_rt_map_find(m, &1).is_null());
            yan_rt_map_free(m);
        }
    }

    /// A dict and a sorted dict give one missing-key payload for the same key: its hash over the
    /// canonical encoding the interpreter builds too, and the static type it is given (R884).
    #[test]
    fn a_missing_key_payload_is_one_for_dict_and_sorted_dict() {
        use crate::abi::{PanicOperand, key_fields};
        let text = "k".to_owned();
        let key = [7u64, &text as *const String as u64];
        let schema = "(i64s)".to_owned();
        let mut want = Enc::new();
        want.seq(2);
        want.int(7);
        want.text("k");
        let want = key_fields(want.hash(), "Tuple(i64, Str)");
        // SAFETY: live blocks and slots throughout.
        unsafe {
            let m = yan_rt_map_new(2, 1, &schema);
            assert_eq!(map_missing_fields(m, key.as_ptr(), "Tuple(i64, Str)"), want);
            yan_rt_map_free(m);
            let sorted = sorted_missing_fields(key.as_ptr(), &schema, "Tuple(i64, Str)");
            assert_eq!(sorted, want);
            // A key of no slots reads none.
            let unit = sorted_missing_fields(core::ptr::null(), "()", "Tuple()");
            let mut e = Enc::new();
            e.seq(0);
            assert_eq!(unit[0].1, PanicOperand::Int(e.hash().into()));
        }
    }

    /// A `bigint` key (schema `g`, #4172) is one entry per value whatever block holds it, orders
    /// by value across signs and widths, and encodes by its decimal text as the interpreter's
    /// key encoding does, so its missing-key payload is the interpreter's (R884).
    #[test]
    fn bigint_keys_order_and_encode_by_value() {
        use crate::abi::key_fields;
        use num_bigint::BigInt;
        let big = |s: &str| s.parse::<BigInt>().unwrap().to_signed_bytes_le();
        let texts = [
            "-1267650600228229401496703205376",
            "-9223372036854775809",
            "-5",
            "-1",
            "0",
            "1",
            "255",
            "256",
            "9223372036854775808",
            "1267650600228229401496703205376",
        ];
        let blocks: Vec<Vec<u8>> = texts.iter().map(|t| big(t)).collect();
        let slot = |b: &Vec<u8>| b as *const Vec<u8> as u64;
        let schema = "g".to_owned();
        assert_eq!(
            parse(&mut "(gi64)"),
            Key::Tuple(vec![Key::BigInt, Key::Int(64, true)])
        );
        // SAFETY: live blocks and slots throughout.
        unsafe {
            for (i, a) in blocks.iter().enumerate() {
                for (j, b) in blocks.iter().enumerate() {
                    let o = yan_rt_key_cmp(&schema, &slot(a), &slot(b));
                    assert_eq!(o, i.cmp(&j) as i64, "{} vs {}", texts[i], texts[j]);
                    assert_eq!(yan_rt_key_eq(&schema, &slot(a), &slot(b)), u8::from(i == j));
                }
            }
            let m = yan_rt_map_new(1, 1, &schema);
            for (i, b) in blocks.iter().enumerate() {
                *yan_rt_map_push(m, &slot(b)) = i as u64;
            }
            // An equal value in another block finds the entry.
            let again = big("-9223372036854775809");
            assert_eq!(*yan_rt_map_find(m, &slot(&again)), 1);
            assert!(yan_rt_map_find(m, &slot(&big("7"))).is_null());
            assert_eq!(yan_rt_map_len(m), texts.len() as i64);
            let huge = big("-1267650600228229401496703205376");
            let mut want = Enc::new();
            want.bigint("-1267650600228229401496703205376");
            assert_eq!(
                Layout::parse("g").encode(&[slot(&huge)], &Raw).unwrap(),
                want.as_bytes()
            );
            let missing = big("-7");
            let mut e = Enc::new();
            e.bigint("-7");
            let want = key_fields(e.hash(), "BigInt");
            assert_eq!(map_missing_fields(m, &slot(&missing), "BigInt"), want);
            assert_eq!(sorted_missing_fields(&slot(&missing), "g", "BigInt"), want);
            yan_rt_map_free(m);
        }
    }

    /// A `uint128` key's schema, its unsigned `hi` word then `lo`, orders as the one value they
    /// hold, from 0 to 2**128 - 1 (#4172).
    #[test]
    fn uint128_keys_order_unsigned() {
        let schema = "u128".to_owned();
        let words = |v: u128| [(v >> 64) as u64, v as u64];
        let vs = [0, 1, u128::from(u64::MAX), 1 << 64, 1 << 127, u128::MAX];
        // SAFETY: the slots hold no blocks.
        unsafe {
            for (i, a) in vs.iter().enumerate() {
                for (j, b) in vs.iter().enumerate() {
                    let (a, b) = (words(*a), words(*b));
                    let o = yan_rt_key_cmp(&schema, a.as_ptr(), b.as_ptr());
                    assert_eq!(o, i.cmp(&j) as i64, "{i} vs {j}");
                }
            }
        }
    }

    /// An `int128`, `Duration` or `Instant` key, a signed `hi` word then `lo`, orders as the one
    /// value they hold (#4174).
    #[test]
    fn int128_and_nanos_keys_order_signed() {
        let words = |v: i128| [(v >> 64) as u64, v as u64];
        let vs = [i128::MIN, -(1 << 64), -1, 0, 1, 1 << 64, i128::MAX];
        for schema in ["i128", "t"] {
            let schema = schema.to_owned();
            for (i, a) in vs.iter().enumerate() {
                for (j, b) in vs.iter().enumerate() {
                    let (a, b) = (words(*a), words(*b));
                    // SAFETY: the slots hold no blocks.
                    let o = unsafe { yan_rt_key_cmp(&schema, a.as_ptr(), b.as_ptr()) };
                    assert_eq!(o, i.cmp(&j) as i64, "{schema}: {i} vs {j}");
                }
            }
        }
    }

    /// A key packed in one integer orders by its fields, the lowest first, a signed one by its
    /// sign, whatever the bits above its own hold, and encodes as the integer (#1189).
    #[test]
    fn packed_keys_order_by_their_fields() {
        let schema = "#u1i3u12.".to_owned();
        let word = |on: u64, kind: i64, len: u64| on | (kind as u64 & 7) << 1 | len << 4;
        let vs = [
            word(0, 3, 9),
            word(1, -4, 4095),
            word(1, -1, 0),
            word(1, 0, 4095),
            word(1, 3, 0),
            word(1, 3, 1),
        ];
        for (i, a) in vs.iter().enumerate() {
            for (j, b) in vs.iter().enumerate() {
                let b = *b | 0xabcd << 16;
                // SAFETY: the slots hold no blocks.
                let o = unsafe { yan_rt_key_cmp(&schema, a, &b) };
                assert_eq!(o, i.cmp(&j) as i64, "{i} vs {j}");
            }
        }
        let whole = "{F|#i32u32.}".to_owned();
        let (a, b) = (u64::from(-1i32 as u32) | 9 << 32, 1 << 32);
        // SAFETY: the slots hold no blocks.
        assert_eq!(unsafe { yan_rt_key_cmp(&whole, &a, &b) }, -1);
        let encode = |schema: &str| Layout::parse(schema).encode(&[a], &Raw).unwrap();
        assert_eq!(encode(&whole), encode("{F|u64}"));
    }

    /// The wide, time and civil keys (#4174) encode the value native code splits across its
    /// slots as the interpreter encodes the one value it holds, so a missing key's payload from
    /// the dict and the sorted-dict entry points native code calls is the interpreter's (R884):
    /// an `int128` as an `int`, a `uint128` as a `uint`, a `Duration` or `Instant` as its
    /// nanoseconds, a civil value as its ISO 8601 text, a period as its four counts and a zone
    /// as its ID.
    #[test]
    fn wide_time_and_civil_keys_encode_their_value() {
        use crate::abi::key_fields;
        let days = crate::time::days_from_civil(2024, 2, 29) as u64;
        let ns = (9 * 3600 + 5 * 60) * 1_000_000_000u64 + 500_000_000;
        let zone = crate::envhandler::intern("America/New_York").expect("a zone") as u64;
        let wide = |v: i128| vec![(v >> 64) as u64, v as u64];
        let enc = |f: &dyn Fn(&mut Enc)| {
            let mut e = Enc::new();
            f(&mut e);
            e
        };
        let neg = |n: i64| n as u64;
        let cases: Vec<(&str, &str, Vec<u64>, Enc)> = vec![
            (
                "i128",
                "i128",
                wide(-(1 << 100)),
                enc(&|e| e.int(-(1 << 100))),
            ),
            ("u128", "u128", wide(-1), enc(&|e| e.uint(u128::MAX))),
            ("u128", "u128", wide(1 << 64), enc(&|e| e.uint(1 << 64))),
            (
                "t",
                "Duration",
                wide(-90_001_000_000),
                enc(&|e| e.nanos(-90_001_000_000)),
            ),
            (
                "D",
                "PlainDate",
                vec![days],
                enc(&|e| e.civil(0, "2024-02-29")),
            ),
            (
                "T",
                "PlainTime",
                vec![ns],
                enc(&|e| e.civil(1, "09:05:00.5")),
            ),
            (
                "X",
                "PlainDateTime",
                vec![days, ns],
                enc(&|e| e.civil(2, "2024-02-29T09:05:00.5")),
            ),
            (
                "P",
                "Period",
                vec![neg(-1), neg(-2), neg(-3), neg(-4)],
                enc(&|e| e.period([-1, -2, -3, -4])),
            ),
            (
                "Z",
                "TimeZone",
                vec![zone],
                enc(&|e| e.zone("America/New_York")),
            ),
            (
                "(tD)",
                "Tuple(Duration, PlainDate)",
                vec![0, 7, days],
                enc(&|e| {
                    e.seq(2);
                    e.nanos(7);
                    e.civil(0, "2024-02-29");
                }),
            ),
        ];
        for (schema, ty, key, want) in cases {
            let layout = Layout::parse(schema);
            assert_eq!(layout.width(), key.len(), "{schema}");
            assert_eq!(
                layout.encode(&key, &Raw).unwrap(),
                want.as_bytes(),
                "{schema}"
            );
            let fields = key_fields(want.hash(), ty);
            let s = schema.to_owned();
            // SAFETY: the slots hold no blocks; the zone is interned.
            unsafe {
                assert_eq!(sorted_missing_fields(key.as_ptr(), schema, ty), fields);
                let m = yan_rt_map_new(key.len() as u64, 1, &s);
                assert_eq!(map_missing_fields(m, key.as_ptr(), ty), fields, "{schema}");
                *yan_rt_map_push(m, key.as_ptr()) = 1;
                assert_eq!(*yan_rt_map_find(m, key.as_ptr()), 1, "{schema}");
                yan_rt_map_free(m);
            }
        }
    }

    #[test]
    fn negative_zero_is_one_key() {
        let schema = "f".to_owned();
        // SAFETY: as above.
        unsafe {
            let m = yan_rt_map_new(1, 1, &schema);
            *yan_rt_map_push(m, &0f64.to_bits()) = 7;
            assert_eq!(*yan_rt_map_find(m, &(-0f64).to_bits()), 7);
            yan_rt_map_free(m);
        }
    }
}
