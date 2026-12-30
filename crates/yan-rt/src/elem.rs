//! How a list block holds one element (#1522): the element's size, and where each of its slots
//! lies. `yan-mir`'s layout query is the only code that decides this; the lowering hands it to the
//! runtime as text, and the runtime turns an element into its image, one word a slot, to walk it
//! by a schema, and back.

use std::borrow::Cow;
use std::collections::HashSet;
use std::fmt;
use std::sync::{Mutex, PoisonError};

/// Where a slot lies in an element: `size` bytes (0, 1, 2, 4 or 8), little endian, at `offset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SlotAt {
    pub offset: u32,
    pub size: u8,
    /// Whether the image extends the sign.
    pub signed: bool,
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
                    }]),
                }
            },
        ),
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
            && (self.slots.iter().zip(0..)).all(|(s, i)| (s.offset, s.size) == (8 * i, 8))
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
                let (offset, s) = p.split_at(p.find(['u', 'i'])?);
                Some(SlotAt {
                    offset: offset.parse().ok()?,
                    size: s[1..].parse().ok()?,
                    signed: s.starts_with('i'),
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

    /// Appends the image of the element in `bytes`.
    pub fn unpack(&self, bytes: &[u8], out: &mut Vec<u64>) {
        for s in self.slots.iter() {
            let (at, n) = (s.offset as usize, usize::from(s.size));
            let mut w = [0; 8];
            w[..n].copy_from_slice(&bytes[at..at + n]);
            let w = u64::from_le_bytes(w);
            let up = 64 - 8 * u32::from(s.size);
            out.push(match (n, s.signed) {
                (0, _) => 0,
                (_, true) => (((w << up) as i64) >> up) as u64,
                (_, false) => w,
            });
        }
    }

    /// Writes the element with image `image` to `bytes`.
    pub fn pack(&self, image: &[u64], bytes: &mut [u8]) {
        for (s, w) in self.slots.iter().zip(image) {
            let (at, n) = (s.offset as usize, usize::from(s.size));
            bytes[at..at + n].copy_from_slice(&w.to_le_bytes()[..n]);
        }
    }
}

/// The text [`Elem::parse`] reads: the size, then each slot as `<offset><u|i><size>`.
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
        assert!(std::ptr::eq(a, b));
    }
}
