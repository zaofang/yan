//! `View[T]` and `MutView[T]` arguments of extern calls (12.5, #2191 D1 to D3).
//!
//! Interim copy, #1524 item 2: deleted at L4 once views have a byte layout and cross as their own
//! data pointer. Until then a view's elements live in Yan slots (one `u64` word per slot, a
//! `Ptr[T]` its address and then its provenance), so each call packs them into a contiguous C
//! array, passes its address, and for a `MutView` writes the elements back after the call. A
//! parameter bound with `= len(v, ...)` receives the views' common length.
//!
//! The plan of one extern is built once from its declaration (`yan_mir::ffi`) and shared: the
//! interpreter passes it as a [`Plan`], native code as its [`Plan::encode`] text. Both reach
//! [`call`], so a view crosses the same way on both backends.

use super::{FLOATS, INTS};

/// A C scalar of an element, at a byte offset of the C element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CScalar {
    /// A C integer of `bytes` bytes; the Yan word holds it sign- or zero-extended.
    Int {
        bytes: u8,
        signed: bool,
    },
    F64,
    /// A machine pointer: the Yan word is its address and the next word its provenance.
    Ptr,
}

/// One C scalar of an element: the Yan word it comes from, its C byte offset, and the record
/// fields that lead to it (empty for a scalar element).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field {
    pub word: usize,
    pub offset: usize,
    pub c: CScalar,
    pub path: Vec<String>,
}

/// The element type of a view: its Yan words, its C size (the array stride) and its scalars.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Elem {
    pub words: usize,
    pub size: usize,
    pub fields: Vec<Field>,
}

/// What an integer argument slot of the C call holds, besides a plain value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Slot {
    /// A view: the caller's element words go in, the address of the packed C array goes to C.
    View { elem: Elem, mutable: bool },
    /// The common length of the views in these integer slots, of the C integer type `kind`
    /// (`super::int_kind`).
    Count { kind: u8, views: Vec<usize> },
}

/// The view and count slots of one extern, by integer slot.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Plan {
    pub slots: Vec<(usize, Slot)>,
}

/// Why a call with views panics before C runs (#2191 D1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// Views bound to one count have different lengths: a `contract` panic.
    Unequal,
    /// The length does not fit the count's C type: a `conversion` panic.
    Range,
}

impl Refused {
    /// The panic kind (8.3) both backends raise.
    pub fn kind(self) -> &'static str {
        match self {
            Refused::Unequal => "contract",
            Refused::Range => "conversion",
        }
    }
}

impl Plan {
    /// The integer slots that hold views, in slot order: the order of [`call`]'s `data`.
    pub fn views(&self) -> impl Iterator<Item = (usize, &Elem, bool)> {
        self.slots.iter().filter_map(|(i, s)| match s {
            Slot::View { elem, mutable } => Some((*i, elem, *mutable)),
            Slot::Count { .. } => None,
        })
    }

    /// The text native code passes: `slot:v|m:words:size:fields` or `slot:c:kind:views`, joined
    /// by `;`; a field is `word@offset#scalar` with `/path` when it is a record's.
    pub fn encode(&self) -> String {
        let slots: Vec<String> = self
            .slots
            .iter()
            .map(|(i, s)| match s {
                Slot::View { elem, mutable } => {
                    let fields: Vec<String> = elem
                        .fields
                        .iter()
                        .map(|f| {
                            let c = match f.c {
                                CScalar::Int { bytes, signed } => {
                                    format!("{}{bytes}", if signed { 'i' } else { 'u' })
                                }
                                CScalar::F64 => "f".into(),
                                CScalar::Ptr => "p".into(),
                            };
                            let path = if f.path.is_empty() {
                                String::new()
                            } else {
                                format!("/{}", f.path.join("."))
                            };
                            format!("{}@{}#{c}{path}", f.word, f.offset)
                        })
                        .collect();
                    let m = if *mutable { 'm' } else { 'v' };
                    format!("{i}:{m}:{}:{}:{}", elem.words, elem.size, fields.join(","))
                }
                Slot::Count { kind, views } => {
                    let vs: Vec<String> = views.iter().map(usize::to_string).collect();
                    format!("{i}:c:{kind}:{}", vs.join(","))
                }
            })
            .collect();
        slots.join(";")
    }

    /// The plan [`Plan::encode`] wrote.
    pub fn decode(text: &str) -> Result<Plan, String> {
        let bad = || format!("malformed view plan `{text}`");
        let num = |s: &str| s.parse::<usize>().map_err(|_| bad());
        let mut slots = Vec::new();
        for part in text.split(';').filter(|p| !p.is_empty()) {
            let mut it = part.splitn(5, ':');
            let mut next = || it.next().ok_or_else(bad);
            let i = num(next()?)?;
            let slot = match next()? {
                m @ ("v" | "m") => {
                    let words = num(next()?)?;
                    let size = num(next()?)?;
                    let mut fields = Vec::new();
                    for f in next()?.split(',').filter(|f| !f.is_empty()) {
                        let (word, rest) = f.split_once('@').ok_or_else(bad)?;
                        let (offset, rest) = rest.split_once('#').ok_or_else(bad)?;
                        let (c, path) = rest.split_once('/').unwrap_or((rest, ""));
                        let c = match c.split_at_checked(1).ok_or_else(bad)? {
                            ("f", "") => CScalar::F64,
                            ("p", "") => CScalar::Ptr,
                            (s @ ("i" | "u"), n) => CScalar::Int {
                                bytes: n.parse().map_err(|_| bad())?,
                                signed: s == "i",
                            },
                            _ => return Err(bad()),
                        };
                        fields.push(Field {
                            word: num(word)?,
                            offset: num(offset)?,
                            c,
                            path: path
                                .split('.')
                                .filter(|p| !p.is_empty())
                                .map(str::to_owned)
                                .collect(),
                        });
                    }
                    Slot::View {
                        elem: Elem {
                            words,
                            size,
                            fields,
                        },
                        mutable: m == "m",
                    }
                }
                "c" => Slot::Count {
                    kind: next()?.parse().map_err(|_| bad())?,
                    views: next()?
                        .split(',')
                        .filter(|v| !v.is_empty())
                        .map(num)
                        .collect::<Result<_, _>>()?,
                },
                _ => return Err(bad()),
            };
            if i >= INTS {
                return Err(bad());
            }
            slots.push((i, slot));
        }
        Ok(Plan { slots })
    }
}

/// Whether `n` fits the C integer type of the result code `kind`.
fn fits(n: usize, kind: u8) -> bool {
    let bits = u32::from(kind & 0x7f);
    let signed = kind & 0x80 != 0;
    let max = match (bits, signed) {
        (0 | 64.., true) => i64::MAX as u128,
        (0 | 64.., false) => u64::MAX as u128,
        (b, true) => (1u128 << (b - 1)) - 1,
        (b, false) => (1u128 << b) - 1,
    };
    n as u128 <= max
}

/// The elements of `words`, each `elem.words` long, as a C array of `elem.size`-byte elements.
/// The array is 8-byte aligned and never empty, so its address is valid even for no elements.
fn pack(elem: &Elem, words: &[u64]) -> Vec<u64> {
    let n = words.len().checked_div(elem.words).unwrap_or(0);
    let mut buf = vec![0u64; (n * elem.size).div_ceil(8).max(1)];
    let bytes = bytes_mut(&mut buf);
    for (k, w) in words.chunks_exact(elem.words.max(1)).enumerate() {
        let at = k * elem.size;
        for f in &elem.fields {
            let v = w[f.word].to_le_bytes();
            let len = match f.c {
                CScalar::Int { bytes, .. } => usize::from(bytes),
                CScalar::F64 | CScalar::Ptr => 8,
            };
            bytes[at + f.offset..at + f.offset + len].copy_from_slice(&v[..len]);
        }
    }
    buf
}

/// Writes the C array `buf` back into `words`. A pointer that C changed loses its provenance (6.6).
fn unpack(elem: &Elem, buf: &mut [u64], words: &mut [u64]) {
    let bytes = bytes_mut(buf);
    for (k, w) in words.chunks_exact_mut(elem.words.max(1)).enumerate() {
        let at = k * elem.size;
        for f in &elem.fields {
            let mut v = [0u8; 8];
            let get = |v: &mut [u8], len: usize| {
                v[..len].copy_from_slice(&bytes[at + f.offset..at + f.offset + len]);
            };
            match f.c {
                CScalar::Int { bytes, signed } => {
                    let len = usize::from(bytes);
                    get(&mut v, len);
                    let shift = 64 - 8 * len as u32;
                    let raw = u64::from_le_bytes(v) << shift;
                    w[f.word] = if signed {
                        ((raw as i64) >> shift) as u64
                    } else {
                        raw >> shift
                    };
                }
                CScalar::F64 => {
                    get(&mut v, 8);
                    w[f.word] = u64::from_le_bytes(v);
                }
                CScalar::Ptr => {
                    get(&mut v, 8);
                    let addr = u64::from_le_bytes(v);
                    if addr != w[f.word] {
                        w[f.word] = addr;
                        w[f.word + 1] = 0;
                    }
                }
            }
        }
    }
}

fn bytes_mut(buf: &mut [u64]) -> &mut [u8] {
    // SAFETY: `u8` has no alignment or validity requirement and the length covers `buf` exactly.
    unsafe { std::slice::from_raw_parts_mut(buf.as_mut_ptr().cast::<u8>(), buf.len() * 8) }
}

/// Calls `sym` of `link` with the views of `plan`: `data` holds each view's element words, in
/// the order of [`Plan::views`]. Counts are filled and checked, each view is packed into a C
/// array whose address takes its slot, and a `MutView` is written back after the call. The
/// result is narrowed to `kind` as [`super::call`] does, and `check` holds its error-slot bits.
#[allow(clippy::too_many_arguments)]
pub fn call(
    link: &str,
    sym: &str,
    kind: u8,
    check: i64,
    plan: &Plan,
    mut ints: [i64; INTS],
    floats: [f64; FLOATS],
    data: &mut [&mut [u64]],
) -> Result<Result<i64, Refused>, String> {
    let views: Vec<(usize, &Elem, bool)> = plan.views().collect();
    if views.len() != data.len() {
        return Err(format!("`{sym}` takes {} views", views.len()));
    }
    let len = |slot: usize| -> Result<usize, String> {
        let k = views
            .iter()
            .position(|(i, ..)| *i == slot)
            .ok_or_else(|| format!("slot {slot} of `{sym}` is not a view"))?;
        Ok(data[k].len().checked_div(views[k].1.words).unwrap_or(0))
    };
    for (i, s) in &plan.slots {
        let Slot::Count { kind, views } = s else {
            continue;
        };
        let mut n = None;
        for v in views {
            let m = len(*v)?;
            if n.is_some_and(|n| n != m) {
                return Ok(Err(Refused::Unequal));
            }
            n = Some(m);
        }
        let n = n.unwrap_or(0);
        if !fits(n, *kind) {
            return Ok(Err(Refused::Range));
        }
        ints[*i] = n as i64;
    }
    let mut bufs: Vec<Vec<u64>> = Vec::with_capacity(views.len());
    for ((i, elem, _), d) in views.iter().zip(data.iter()) {
        if d.len() % elem.words.max(1) != 0 {
            return Err(format!("a view of `{sym}` is not whole elements"));
        }
        let buf = pack(elem, d);
        ints[*i] = buf.as_ptr() as i64;
        bufs.push(buf);
    }
    let r = super::call(link, sym, kind, check, ints, floats)?;
    for (((_, elem, mutable), d), buf) in views.iter().zip(data.iter_mut()).zip(&mut bufs) {
        if *mutable {
            unpack(elem, buf, d);
        }
    }
    Ok(Ok(r))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn i32_elem() -> Elem {
        Elem {
            words: 1,
            size: 4,
            fields: vec![Field {
                word: 0,
                offset: 0,
                c: CScalar::Int {
                    bytes: 4,
                    signed: true,
                },
                path: Vec::new(),
            }],
        }
    }

    fn record_elem() -> Elem {
        let f = |word, offset, c, name: &str| Field {
            word,
            offset,
            c,
            path: vec![name.to_owned()],
        };
        Elem {
            words: 4,
            size: 24,
            fields: vec![
                f(
                    0,
                    0,
                    CScalar::Int {
                        bytes: 1,
                        signed: false,
                    },
                    "tag",
                ),
                f(1, 8, CScalar::Ptr, "p"),
                f(3, 16, CScalar::F64, "x"),
            ],
        }
    }

    #[test]
    fn a_plan_round_trips_through_its_text() {
        let plan = Plan {
            slots: vec![
                (
                    1,
                    Slot::View {
                        elem: record_elem(),
                        mutable: true,
                    },
                ),
                (
                    2,
                    Slot::View {
                        elem: i32_elem(),
                        mutable: false,
                    },
                ),
                (
                    3,
                    Slot::Count {
                        kind: super::super::int_kind(32, false),
                        views: vec![1, 2],
                    },
                ),
            ],
        };
        assert_eq!(Plan::decode(&plan.encode()), Ok(plan));
        assert!(Plan::decode("9:c:32:1").is_err());
        assert!(Plan::decode("1:x:1").is_err());
    }

    /// Elements are packed at their C offsets and written back sign-extended; a pointer C did
    /// not change keeps its provenance word, one it changed loses it.
    #[test]
    fn elements_pack_at_c_offsets_and_unpack_back() {
        let e = record_elem();
        let mut words = vec![0x1ff, 0x1000, 7, 2.5f64.to_bits(), 3, 0x2000, 9, 0];
        let mut buf = pack(&e, &words);
        let bytes = bytes_mut(&mut buf);
        assert_eq!(bytes[0], 0xff);
        assert_eq!(&bytes[8..16], &0x1000u64.to_le_bytes());
        assert_eq!(&bytes[16..24], &2.5f64.to_bits().to_le_bytes());
        assert_eq!(&bytes[32..40], &0x2000u64.to_le_bytes());
        bytes[24] = 0x80;
        bytes[32..40].copy_from_slice(&0x3000u64.to_le_bytes());
        unpack(&e, &mut buf, &mut words);
        assert_eq!(
            words,
            vec![0xff, 0x1000, 7, 2.5f64.to_bits(), 0x80, 0x3000, 0, 0]
        );
        let i = i32_elem();
        let mut words = vec![(-2i64) as u64, 5];
        let mut buf = pack(&i, &words);
        unpack(&i, &mut buf, &mut words);
        assert_eq!(words, vec![(-2i64) as u64, 5]);
    }

    fn u8_elem() -> Elem {
        Elem {
            words: 1,
            size: 1,
            fields: vec![Field {
                word: 0,
                offset: 0,
                c: CScalar::Int {
                    bytes: 1,
                    signed: false,
                },
                path: Vec::new(),
            }],
        }
    }

    /// `memcpy(dst: MutView[u8], src: View[u8], n: c_size = len(dst, src))` and
    /// `strnlen(s: View[u8], n: c_size = len(s))` from libc.
    #[cfg(unix)]
    #[test]
    fn views_cross_to_libc_with_their_bound_count() {
        let kind = super::super::int_kind(64, false);
        let copy = Plan {
            slots: vec![
                (
                    0,
                    Slot::View {
                        elem: u8_elem(),
                        mutable: true,
                    },
                ),
                (
                    1,
                    Slot::View {
                        elem: u8_elem(),
                        mutable: false,
                    },
                ),
                (
                    2,
                    Slot::Count {
                        kind,
                        views: vec![0, 1],
                    },
                ),
            ],
        };
        let (mut dst, mut src) = (vec![0u64; 3], vec![7u64, 8, 0x1ff]);
        let r = call(
            "c",
            "memcpy",
            0,
            0,
            &copy,
            [0; INTS],
            [0.0; FLOATS],
            &mut [&mut dst, &mut src],
        );
        assert!(matches!(r, Ok(Ok(_))), "{r:?}");
        assert_eq!(dst, vec![7, 8, 0xff]);
        let mut short = vec![1u64];
        let r = call(
            "c",
            "memcpy",
            0,
            0,
            &copy,
            [0; INTS],
            [0.0; FLOATS],
            &mut [&mut dst, &mut short],
        );
        assert_eq!(r, Ok(Err(Refused::Unequal)));
        let len = Plan {
            slots: vec![
                (
                    0,
                    Slot::View {
                        elem: u8_elem(),
                        mutable: false,
                    },
                ),
                (
                    1,
                    Slot::Count {
                        kind,
                        views: vec![0],
                    },
                ),
            ],
        };
        let mut s: Vec<u64> = b"ab\0c".iter().map(|&b| u64::from(b)).collect();
        let r = call(
            "c",
            "strnlen",
            kind,
            0,
            &len,
            [0; INTS],
            [0.0; FLOATS],
            &mut [&mut s],
        );
        assert_eq!(r, Ok(Ok(2)));
        let tiny = Plan {
            slots: vec![
                len.slots[0].clone(),
                (
                    1,
                    Slot::Count {
                        kind: super::super::int_kind(8, false),
                        views: vec![0],
                    },
                ),
            ],
        };
        let mut long = vec![1u64; 256];
        let r = call(
            "c",
            "strnlen",
            kind,
            0,
            &tiny,
            [0; INTS],
            [0.0; FLOATS],
            &mut [&mut long],
        );
        assert_eq!(r, Ok(Err(Refused::Range)));
    }

    #[test]
    fn counts_fit_their_c_type() {
        let k = super::super::int_kind;
        assert!(fits(255, k(8, false)) && !fits(256, k(8, false)));
        assert!(fits(127, k(8, true)) && !fits(128, k(8, true)));
        assert!(fits(u32::MAX as usize, k(32, false)));
        assert!(!fits(u32::MAX as usize + 1, k(32, false)));
        assert!(fits(usize::MAX >> 1, k(64, true)));
    }
}
