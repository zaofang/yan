//! How a list block holds one element (#1522): the element's size, and where each of its slots
//! lies. `yan-mir`'s layout query is the only code that decides this; the lowering hands it to the
//! runtime as text, and the runtime turns an element into its image, one word a slot, to walk it
//! by a schema, and back.

use crate::os::HashSet;
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::os::{Mutex, PoisonError};
use alloc::borrow::Cow;
use core::fmt;

/// Where a slot lies in an element: `size` bytes (0, 1, 2, 4 or 8), little endian, at `offset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SlotAt {
    pub offset: u32,
    pub size: u8,
    /// Whether the image extends the sign.
    pub signed: bool,
    /// Set for a slot of a sum's variant whose bytes another variant uses too.
    pub when: Option<When>,
    /// Set for the tag of a sum that takes no bytes of its own.
    pub niche: Option<Niche>,
}

/// The slot is there only while its sum holds one variant; else its bytes are another's, and its
/// image is 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct When {
    /// How many slots before it the sum's tag is.
    pub back: u32,
    pub tag: u32,
}

/// A tag kept in bytes of its variant `full`, whose `count` values from `start` on that variant
/// never has: they stand for the other tags, in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Niche {
    pub start: u64,
    pub count: u32,
    pub full: u32,
}

impl Niche {
    /// The value that stands for `tag`; none when the bytes are `full`'s own.
    pub fn value(self, tag: u64) -> Option<u64> {
        let full = u64::from(self.full);
        (tag != full).then(|| self.start + tag - u64::from(tag > full))
    }

    pub fn tag(self, value: u64) -> u64 {
        let full = u64::from(self.full);
        match value.wrapping_sub(self.start) {
            k if k >= self.count.into() => full,
            k => k + u64::from(k >= full),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Elem {
    pub size: u32,
    pub slots: Cow<'static, [SlotAt]>,
}

/// What a list block holds: elements of `slots` slots, laid out by `elem`, or as images when none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stored {
    pub slots: usize,
    pub elem: Option<&'static Elem>,
}

/// What a `list[u8]` holds.
pub const U8: Stored = unsigned::<1>();
/// What a `list[char]` holds.
pub const CHAR: Stored = unsigned::<4>();

const fn unsigned<const N: u32>() -> Stored {
    Stored {
        slots: 1,
        elem: Some(
            const {
                &Elem {
                    size: N,
                    slots: Cow::Borrowed(&[SlotAt {
                        offset: 0,
                        size: N as u8,
                        signed: false,
                        when: None,
                        niche: None,
                    }]),
                }
            },
        ),
    }
}

impl SlotAt {
    /// Whether it has bytes of its own in every element.
    pub fn is_plain(&self) -> bool {
        self.when.is_none() && self.niche.is_none()
    }
}

impl Stored {
    pub const fn images(slots: usize) -> Self {
        Stored { slots, elem: None }
    }

    /// Elements with the layout `text`, or images of `slots` slots when it is empty.
    pub fn new(slots: usize, text: &str) -> Self {
        match Elem::parse(text) {
            None => Self::images(slots),
            Some(e) => Stored {
                slots: e.slots.len(),
                elem: Some(e),
            },
        }
    }

    /// Slots between two images in a run of them: an element of no slots has an image of one, so
    /// that images count elements.
    pub fn stride(&self) -> usize {
        self.slots.max(1)
    }

    /// Bytes per element.
    pub fn size(&self) -> usize {
        self.elem.map_or(8 * self.slots, |e| e.size as usize)
    }
}

impl Elem {
    /// Whether an element is its image.
    pub fn is_image(&self) -> bool {
        self.size as usize == 8 * self.slots.len()
            && (self.slots.iter().zip(0..))
                .all(|(s, i)| (s.offset, s.size) == (8 * i, 8) && s.is_plain())
    }

    /// The element's layout, or none when an element is its image.
    pub fn parse(text: &str) -> Option<&'static Elem> {
        static KNOWN: Mutex<Option<HashSet<&'static Elem>>> = Mutex::new(None);
        if text.is_empty() {
            return None;
        }
        let read = || {
            let mut it = text.split(' ');
            let size = it.next()?.parse().ok()?;
            let slots = it.map(|p| {
                let (p, when) = p.split_once('?').map_or((p, None), |(p, w)| (p, Some(w)));
                let when = match when {
                    None => None,
                    Some(w) => {
                        let (back, tag) = w.split_once('=')?;
                        Some(When {
                            back: back.parse().ok()?,
                            tag: tag.parse().ok()?,
                        })
                    }
                };
                let (p, niche) = p.split_once('!').map_or((p, None), |(p, n)| (p, Some(n)));
                let niche = match niche {
                    None => None,
                    Some(n) => {
                        let (start, n) = n.split_once('+')?;
                        let (count, full) = n.split_once(':')?;
                        Some(Niche {
                            start: start.parse().ok()?,
                            count: count.parse().ok()?,
                            full: full.parse().ok()?,
                        })
                    }
                };
                let (offset, s) = p.split_at(p.find(['u', 'i'])?);
                Some(SlotAt {
                    offset: offset.parse().ok()?,
                    size: s[1..].parse().ok()?,
                    signed: s.starts_with('i'),
                    when,
                    niche,
                })
            });
            let slots = slots.collect::<Option<_>>()?;
            Some(Elem { size, slots })
        };
        let e = read().unwrap_or_else(|| panic!("malformed element layout `{text}`"));
        let mut known = KNOWN.lock().unwrap_or_else(PoisonError::into_inner);
        let known = known.get_or_insert_default();
        if let Some(e) = known.get(&e) {
            return Some(*e);
        }
        let e: &'static Elem = Box::leak(Box::new(e));
        known.insert(e);
        Some(e)
    }

    /// Whether slot `i` is there in an element whose image is `image` as far as `i`.
    fn there(&self, mut i: usize, image: &[u64]) -> bool {
        while let Some(w) = self.slots[i].when {
            i -= w.back as usize;
            if image[i] != u64::from(w.tag) {
                return false;
            }
        }
        true
    }

    /// Appends the image of the element in `bytes`.
    pub fn unpack(&self, bytes: &[u8], out: &mut Vec<u64>) {
        let start = out.len();
        for (i, s) in self.slots.iter().enumerate() {
            if !self.there(i, &out[start..]) {
                out.push(0);
                continue;
            }
            let (at, n) = (s.offset as usize, usize::from(s.size));
            let mut w = [0; 8];
            w[..n].copy_from_slice(&bytes[at..at + n]);
            let w = u64::from_le_bytes(w);
            let up = 64 - 8 * u32::from(s.size);
            out.push(match (n, s.signed) {
                (0, _) => 0,
                _ if let Some(n) = s.niche => n.tag(w),
                (_, true) => (((w << up) as i64) >> up) as u64,
                (_, false) => w,
            });
        }
    }

    /// Writes the element with image `image` to `bytes`.
    pub fn pack(&self, image: &[u64], bytes: &mut [u8]) {
        for (i, (s, w)) in self.slots.iter().zip(image).enumerate() {
            if !self.there(i, image) {
                continue;
            }
            let w = match s.niche.map(|n| n.value(*w)) {
                Some(None) => continue,
                Some(Some(w)) => w,
                None => *w,
            };
            let (at, n) = (s.offset as usize, usize::from(s.size));
            bytes[at..at + n].copy_from_slice(&w.to_le_bytes()[..n]);
        }
    }
}

/// The text [`Elem::parse`] reads: the size, then each slot as `<offset><u|i><size>`, and
/// `!<start>+<count>:<full>` for a tag with no bytes of its own and `?<back>=<tag>` for a slot that
/// is there only for one variant.
impl fmt::Display for Elem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_image() {
            return Ok(());
        }
        write!(f, "{}", self.size)?;
        for s in self.slots.iter() {
            write!(
                f,
                " {}{}{}",
                s.offset,
                if s.signed { 'i' } else { 'u' },
                s.size
            )?;
            if let Some(n) = s.niche {
                write!(f, "!{}+{}:{}", n.start, n.count, n.full)?;
            }
            if let Some(w) = s.when {
                write!(f, "?{}={}", w.back, w.tag)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const fn at(offset: u32, size: u8, signed: bool) -> SlotAt {
        SlotAt {
            offset,
            size,
            signed,
            when: None,
            niche: None,
        }
    }

    #[test]
    fn an_element_goes_to_its_image_and_back() {
        // `(bool, i64, i16, ())`, the widest first.
        let e = Elem {
            size: 16,
            slots: vec![
                at(10, 1, false),
                at(0, 8, true),
                at(8, 2, true),
                at(0, 0, false),
            ]
            .into(),
        };
        assert_eq!(e.to_string(), "16 10u1 0i8 8i2 0u0");
        assert_eq!(Elem::parse(&e.to_string()), Some(&e));
        let image = [1, 7, -2i64 as u64, 0];
        let mut bytes = [0xaa; 16];
        e.pack(&image, &mut bytes);
        assert_eq!(bytes[..12], [7, 0, 0, 0, 0, 0, 0, 0, 0xfe, 0xff, 1, 0xaa]);
        let mut back = Vec::new();
        e.unpack(&bytes, &mut back);
        assert_eq!(back, image);
    }

    #[test]
    fn variants_share_their_bytes() {
        // `A(i64) | B(C(u8) | D(i16))`: the inner sum's slots are there only in `B`.
        let when = |s: SlotAt, back, tag| SlotAt {
            when: Some(When { back, tag }),
            ..s
        };
        let e = Elem {
            size: 16,
            slots: vec![
                at(0, 1, false),
                when(at(8, 8, true), 1, 0),
                when(at(2, 1, false), 2, 1),
                when(at(4, 1, false), 1, 0),
                when(at(4, 2, true), 2, 1),
            ]
            .into(),
        };
        let text = e.to_string();
        assert_eq!(text, "16 0u1 8i8?1=0 2u1?2=1 4u1?1=0 4i2?2=1");
        assert_eq!(Elem::parse(&text), Some(&e));
        for image in [
            [0, -5i64 as u64, 0, 0, 0],
            [1, 0, 0, 9, 0],
            [1, 0, 1, 0, -2i64 as u64],
        ] {
            let mut bytes = [0xaa; 16];
            e.pack(&image, &mut bytes);
            let mut back = Vec::new();
            e.unpack(&bytes, &mut back);
            assert_eq!(back, image);
        }
    }

    #[test]
    fn a_tag_takes_the_values_its_payload_never_has() {
        // `A | B(bool) | C`, a `bool` being 0 or 1.
        let e = Elem {
            size: 1,
            slots: vec![
                SlotAt {
                    niche: Some(Niche {
                        start: 2,
                        count: 2,
                        full: 1,
                    }),
                    ..at(0, 1, false)
                },
                SlotAt {
                    when: Some(When { back: 1, tag: 1 }),
                    ..at(0, 1, false)
                },
            ]
            .into(),
        };
        assert_eq!(e.to_string(), "1 0u1!2+2:1 0u1?1=1");
        assert_eq!(Elem::parse(&e.to_string()), Some(&e));
        for (image, byte) in [([0, 0], 2), ([1, 0], 0), ([1, 1], 1), ([2, 0], 3)] {
            let mut bytes = [0xaa];
            e.pack(&image, &mut bytes);
            let mut back = Vec::new();
            e.unpack(&bytes, &mut back);
            assert_eq!((bytes[0], back), (byte, image.to_vec()));
        }
    }

    #[test]
    fn an_element_that_is_its_image_has_no_text() {
        let e = Elem {
            size: 16,
            slots: vec![at(0, 8, false), at(8, 8, true)].into(),
        };
        assert_eq!(e.to_string(), "");
        assert_eq!(Elem::parse(""), None);
    }

    #[test]
    fn a_layout_is_kept_once() {
        let (a, b) = (Elem::parse("4 0u4").unwrap(), Elem::parse("4 0u4").unwrap());
        assert!(core::ptr::eq(a, b));
    }
}
