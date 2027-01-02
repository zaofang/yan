//! The yan-rt entry points the machine models, over abstract memory. A `Str` block is one
//! allocation of its UTF-8 bytes. A `List` block is a handle allocation; its elements lie as its
//! `Stored` says in a data allocation that is replaced when the list grows.

use crate::mem::Byte;
use crate::{Kind, Machine, Stop, Val, unsupported};
use std::io::Write;
use yan_mir::{MemOrder, RtFn};
use yan_rt::abi::PanicOperand;
use yan_rt::elem::{self, Stored};
use yan_rt::held::{Held, Stream};
use yan_rt::jsonslots::Slot;
use yan_rt::sched;

#[derive(Clone, Copy)]
pub struct List {
    of: Stored,
    len: usize,
    cap: usize,
    data: u64,
    /// A deque's `maxlen`, or -1.
    limit: i64,
}

/// A `Map` block: its entries are `kw + vw` slots each in a data allocation that is replaced
/// when the map grows or shrinks. The key layout and order index are yan-rt's, as native uses.
pub struct Map {
    layout: yan_rt::map::Layout,
    kw: usize,
    vw: usize,
    index: yan_rt::map::KeyIndex,
    data: u64,
}

impl List {
    /// The capacity that room for `n` more elements takes, when it is more than there is.
    fn grown(&self, n: usize) -> Option<usize> {
        let need = self.len.saturating_add(n);
        (need > self.cap).then(|| need.max(2 * self.cap).max(4))
    }

    /// The block that [`RtFn::ListReserve`] asks for, when it asks for one: the one it replaces and
    /// its size.
    pub(crate) fn asks(&self, n: usize) -> Option<(Option<u64>, u64)> {
        let (cap, size) = (self.grown(n)?, self.of.size() as u64);
        let old = (size as usize * self.cap > 0).then_some(self.data);
        Some((old, size.saturating_mul(cap as u64)))
    }

    /// The allocation that holds its elements.
    pub(crate) fn data(&self) -> u64 {
        self.data
    }

    /// How many bytes its elements take.
    pub(crate) fn bytes(&self) -> usize {
        self.of.size() * self.len
    }

    /// Its elements, which its class for fuzzing coverage buckets (`crate::cov`).
    pub(crate) fn len(&self) -> usize {
        self.len
    }
}

impl Map {
    /// The allocation that holds its entries.
    pub(crate) fn data(&self) -> u64 {
        self.data
    }

    /// Its entries, which its class for fuzzing coverage buckets (`crate::cov`).
    pub(crate) fn len(&self) -> usize {
        self.index.len()
    }
}

/// Resolves `Str` and `bytes` slots against the machine's memory.
struct MemBlocks<'a, 'p>(&'a Machine<'p>);

fn word_bytes(words: &[u64]) -> Vec<Byte> {
    words
        .iter()
        .flat_map(|w| w.to_le_bytes().map(Byte::Init))
        .collect()
}

/// The bytes of the elements with these images, laid out as `of` says.
fn packed(of: Stored, images: &[u64]) -> Vec<Byte> {
    let Some(e) = of.elem else {
        return word_bytes(if of.slots == 0 { &[] } else { images });
    };
    images
        .chunks(of.stride())
        .flat_map(|image| {
            let [low, high] = [0, 0xff].map(|fill| {
                let mut b = vec![fill; of.size()];
                e.pack(image, &mut b);
                b
            });
            // `pack` leaves the padding, which differs.
            low.into_iter().zip(high).map(|(a, b)| match a == b {
                true => Byte::Init(a),
                false => Byte::Uninit,
            })
        })
        .collect()
}

fn words_of(bytes: &[Byte]) -> Vec<u64> {
    bytes
        .chunks(8)
        .map(|c| {
            let mut w = [0u8; 8];
            for (d, b) in w.iter_mut().zip(c) {
                *d = b.value().unwrap_or(0);
            }
            u64::from_le_bytes(w)
        })
        .collect()
}

fn time(hi: Val, lo: Val) -> i128 {
    yan_rt::timeabi::join(hi.int() as i64, lo.int() as i64)
}

impl Machine<'_> {
    /// The bytes of elements `lo..hi` of a list only, so a slice costs its own length rather than
    /// the whole list's (#2448).
    fn elem_range(&mut self, l: Val, lo: usize, hi: usize) -> Result<(Stored, Vec<Byte>), Stop> {
        let List { of, len, data, .. } = *self.list(l)?;
        debug_assert!(lo <= hi && hi <= len);
        let n = of.size();
        // An empty range still reads through the element block, so a freed list is reported (#2530).
        let bytes = self
            .mem
            .read(data + (n * lo) as u64, n * (hi - lo))
            .ok_or_else(|| self.freed_block("list read", data))?;
        Ok((of, bytes))
    }

    /// Replaces a list's elements with the `len` in `bytes`, in a fresh data block.
    fn set_elems(&mut self, l: Val, len: usize, bytes: &[Byte]) -> Result<(), Stop> {
        let list = *self.list(l)?;
        let data = self.mem.alloc(bytes.len());
        self.mem.write(data, bytes);
        self.mem.free(list.data);
        *self.list(l)? = List {
            len,
            cap: len,
            data,
            ..list
        };
        Ok(())
    }

    /// Replaces a list's elements with those of `images`.
    fn set_images(&mut self, l: Val, images: &[u64]) -> Result<(), Stop> {
        let of = self.list(l)?.of;
        self.set_elems(l, images.len() / of.stride(), &packed(of, images))
    }

    fn map(&mut self, v: Val) -> Result<&mut Map, Stop> {
        let addr = v.addr();
        if !self.maps.contains_key(&addr) {
            return Err(self.no_block("Map", addr));
        }
        Ok(self.maps.get_mut(&addr).expect("checked above"))
    }

    /// `n` slots at `addr`; uninitialised bytes read as zero.
    fn words(&self, addr: u64, n: usize) -> Result<Vec<u64>, Stop> {
        let bytes = self
            .mem
            .read(addr, 8 * n)
            .ok_or_else(|| self.freed_block("slot read", addr))?;
        Ok(words_of(&bytes))
    }

    /// The words of a map's entries, keys and values in order.
    fn map_words(&mut self, m: Val) -> Result<Vec<u64>, Stop> {
        Ok(words_of(&self.entries(m)?))
    }

    /// The texts of a list of `Str` blocks.
    fn strs(&mut self, l: Val) -> Result<Vec<String>, Stop> {
        self.list_words(l)?
            .into_iter()
            .map(|w| self.str_of(w))
            .collect()
    }

    fn encode_key(&mut self, m: Val, key: Val) -> Result<Vec<u8>, Stop> {
        let kw = self.map(m)?.kw;
        let w = self.words(key.addr(), kw)?;
        let layout = self.map(m)?.layout.clone();
        layout.encode(&w, &MemBlocks(self))
    }

    /// Replaces a map's data block with `slots`.
    fn set_entries(&mut self, m: Val, slots: Vec<Byte>) -> Result<u64, Stop> {
        let old = self.map(m)?.data;
        let data = self.mem.alloc(slots.len());
        self.mem.write(data, &slots);
        self.mem.free(old);
        self.map(m)?.data = data;
        Ok(data)
    }

    fn entries(&mut self, m: Val) -> Result<Vec<Byte>, Stop> {
        let Map {
            kw,
            vw,
            index,
            data,
            ..
        } = self.map(m)?;
        let n = 8 * (*kw + *vw) * index.len();
        let data = *data;
        Ok(self.mem.read(data, n).unwrap_or_default())
    }

    /// A new list of the `len` elements in `bytes`.
    fn list_of(&mut self, of: Stored, len: usize, bytes: &[Byte]) -> Val {
        let h = self.mem.alloc(8);
        let data = self.mem.alloc(bytes.len());
        self.mem.write(data, bytes);
        self.lists.insert(
            h,
            List {
                of,
                len,
                cap: len,
                data,
                limit: -1,
            },
        );
        Val::I(i128::from(h))
    }

    /// A new list of the elements with these images.
    fn new_list(&mut self, of: Stored, images: &[u64]) -> Val {
        self.list_of(of, images.len() / of.stride(), &packed(of, images))
    }

    /// Words handed back by pointer, as native does with a thread-local. The block is reused and
    /// is not a leak.
    fn scratch_words(&mut self, words: &[i64]) -> Val {
        let at = *self.scratch.get_or_insert_with(|| self.mem.alloc(8 * 3));
        let words: Vec<u64> = words.iter().map(|w| *w as u64).collect();
        self.mem
            .write(at, &word_bytes(&words))
            .expect("scratch block is live");
        Val::I(i128::from(at))
    }

    /// The images of a list's elements, flattened.
    fn list_words(&mut self, l: Val) -> Result<Vec<u64>, Stop> {
        let list = *self.list(l)?;
        self.images(&list)
    }

    fn images(&self, l: &List) -> Result<Vec<u64>, Stop> {
        let bytes = self
            .mem
            .read(l.data, l.of.size() * l.len)
            .ok_or_else(|| self.freed_block("slot read", l.data))?;
        Ok(match l.of.elem {
            _ if l.of.size() == 0 => vec![0; l.of.stride() * l.len],
            None => words_of(&bytes),
            Some(e) => {
                let bytes: Vec<u8> = (bytes.iter()).map(|b| b.value().unwrap_or(0)).collect();
                let mut out = Vec::new();
                bytes
                    .chunks(l.of.size())
                    .for_each(|b| e.unpack(b, &mut out));
                out
            }
        })
    }

    /// An actor's state slots at `state`.
    fn state_words(&self, actor: u64, state: u64) -> Result<Vec<u64>, Stop> {
        self.words(state, yan_rt::actor::words(actor))
    }

    fn write_words(&mut self, addr: u64, words: &[u64]) -> Result<(), Stop> {
        if words.is_empty() {
            return Ok(());
        }
        self.mem
            .write(addr, &word_bytes(words))
            .ok_or_else(|| self.bad_access("write", addr, 8))
    }

    /// The blocks of `slots`, a decoded value that owns none yet, and the words that hold them.
    fn materialize(&mut self, slots: Vec<Slot>) -> Result<Vec<u64>, Stop> {
        slots
            .into_iter()
            .map(|s| match s {
                Slot::Word(w) => Ok(w),
                Slot::Str(s) => Ok(self.new_str(&s)),
                Slot::List(of, xs) => {
                    let data = self.materialize(xs)?;
                    Ok(self.new_list(of, &data).addr())
                }
                Slot::Map {
                    schema,
                    kw,
                    vw,
                    entries,
                } => {
                    let layout = yan_rt::map::Layout::parse(&schema);
                    let mut index = yan_rt::map::KeyIndex::default();
                    let mut data = Vec::new();
                    for (k, v) in entries {
                        let (k, v) = (self.materialize(k)?, self.materialize(v)?);
                        index
                            .push(layout.encode(&k, &MemBlocks(self))?)
                            .ok_or_else(duplicate_map_key)?;
                        data.extend(k);
                        data.extend(v);
                    }
                    let at = self.mem.alloc(8 * data.len());
                    self.write_words(at, &data)?;
                    let h = self.mem.alloc(8);
                    self.maps.insert(
                        h,
                        Map {
                            layout,
                            kw,
                            vw,
                            index,
                            data: at,
                        },
                    );
                    Ok(h)
                }
            })
            .collect()
    }

    /// Runs what actors dropped: a message's drop thunk drops its arguments, then its two blocks
    /// and start closures' captures are freed.
    pub(crate) fn dispose(&mut self) -> Result<(), Stop> {
        loop {
            let queued = yan_rt::actor::take_disposals();
            if queued.is_empty() {
                return Ok(());
            }
            match self.heap.any() {
                true => self.heap_dispose(queued)?,
                false => self.dispose_all(queued)?,
            }
        }
    }

    pub(crate) fn dispose_all(&mut self, queued: Vec<yan_rt::actor::Disposal>) -> Result<(), Stop> {
        use yan_rt::actor::Disposal;
        for d in queued {
            match d {
                Disposal::Env(env) => self.free_env(env)?,
                Disposal::Heap(held) => drop(held),
                Disposal::Message([_, _, env, args, drop]) => {
                    if drop != 0 {
                        let id = yan_mir::FuncId::try_from(i128::from(drop) - crate::FUNC_TAG)
                            .map_err(|_| {
                                Stop::Fault(format!("drop thunk {drop:#x} is not a function"))
                            })?;
                        self.call(id, vec![Val::I(0), Val::I(0), Val::I(i128::from(args))])?;
                    }
                    self.free_env(env)?;
                    if args != 0 {
                        self.free_block(args)?;
                    }
                }
                // A stopped actor's state (#4219): its slots in a block the thunk drops.
                Disposal::State(drop, state) => {
                    let id = yan_mir::FuncId::try_from(i128::from(drop) - crate::FUNC_TAG)
                        .map_err(|_| {
                            Stop::Fault(format!("drop thunk {drop:#x} is not a function"))
                        })?;
                    let block = self.mem.alloc(8 * state.len().max(1));
                    self.write_words(block, &state)?;
                    self.call(id, vec![Val::I(0), Val::I(0), Val::I(i128::from(block))])?;
                    self.free_block(block)?;
                }
            }
        }
        Ok(())
    }

    fn free_env(&mut self, env: u64) -> Result<(), Stop> {
        if env == 0 {
            return Ok(());
        }
        if let Some((drop, _)) = self.closure_thunks.remove(&env)
            && drop != 0
        {
            let id = yan_mir::FuncId::try_from(drop - crate::FUNC_TAG)
                .map_err(|_| Stop::Fault(format!("drop thunk {drop:#x} is not a function")))?;
            self.call(id, vec![Val::I(0), Val::I(0), Val::I(i128::from(env))])?;
        }
        self.free_block(env)
    }

    /// A copy of the closure environment `env` (RFC 0173 D4): its bytes, its thunks, and then
    /// its copy thunk run on the new block. Null copies to null.
    fn copy_env(&mut self, env: u64) -> Result<u64, Stop> {
        if env == 0 {
            return Ok(0);
        }
        let bytes = self
            .mem
            .len(env)
            .and_then(|n| self.mem.read(env, n))
            .ok_or_else(|| self.freed_block("a closure environment copy", env))?;
        let new = self.mem.alloc(bytes.len());
        self.mem
            .write(new, &bytes)
            .ok_or_else(|| Stop::Fault(format!("{new:#x} is not a fresh allocation")))?;
        if let Some(&(drop, copy)) = self.closure_thunks.get(&env) {
            self.closure_thunks.insert(new, (drop, copy));
            if copy != 0 {
                let id = yan_mir::FuncId::try_from(copy - crate::FUNC_TAG)
                    .map_err(|_| Stop::Fault(format!("copy thunk {copy:#x} is not a function")))?;
                self.call(id, vec![Val::I(0), Val::I(0), Val::I(i128::from(new))])?;
            }
        }
        Ok(new)
    }

    /// Freeing a block twice is `ub(8)` under `--ub`.
    fn free_block(&mut self, addr: u64) -> Result<(), Stop> {
        if !self.mem.free(addr) && self.ub {
            return Err(Stop::Ub(8, format!("block {addr:#x} is dropped twice")));
        }
        Ok(())
    }

    /// A read the allocation cannot serve: through a freed block it is `ub(2)` under `--ub`.
    fn freed_block(&self, what: &str, addr: u64) -> Stop {
        match self.mem.find(addr) {
            Some(i) if self.ub && !self.mem.is_live(i) => {
                Stop::Ub(2, format!("{what} at {addr:#x} through a freed allocation"))
            }
            _ => Stop::Fault(format!("{what} at {addr:#x} is not inside an allocation")),
        }
    }

    /// A handle that names no live `kind` block. Through a freed block it is `ub(2)` under `--ub`,
    /// as a read through one is (#2548): a free takes the block out of its table, so the table
    /// cannot tell a freed handle from a wrong one, and `Memory` can. Anything else is a fault.
    fn no_block(&self, kind: &str, addr: u64) -> Stop {
        match self.freed_block(&format!("{kind} use"), addr) {
            ub @ Stop::Ub(..) => ub,
            _ => Stop::Fault(format!("{addr:#x} is not a {kind} block")),
        }
    }

    pub(crate) fn new_str(&mut self, s: &str) -> u64 {
        let a = self.mem.alloc(s.len());
        let bytes: Vec<Byte> = s.bytes().map(Byte::Init).collect();
        self.mem.write(a, &bytes).expect("fresh allocation");
        self.mem.mark_text(a);
        a
    }

    /// The bytes of the `StrView` `(Str, start, len)` in `a`; a fault when they are not a run
    /// of whole chars of the block, which no view made by the program is.
    fn str_view(&self, a: &[Val]) -> Result<String, Stop> {
        let s = self.str_of(a[0].addr())?;
        let (start, len) = (a[1].int(), a[2].int());
        usize::try_from(start)
            .ok()
            .zip(usize::try_from(len).ok())
            .and_then(|(i, n)| s.get(i..i.checked_add(n)?))
            .map(str::to_owned)
            .ok_or_else(|| Stop::Fault(format!("StrView {start}+{len} is outside its Str")))
    }

    pub(crate) fn str_of(&self, addr: u64) -> Result<String, Stop> {
        let n = self.str_len(addr)?;
        let raw = self.str_bytes(addr, 0, n)?;
        String::from_utf8(raw).map_err(|_| Stop::Fault(format!("Str block {addr:#x} is not UTF-8")))
    }

    fn str_len(&self, addr: u64) -> Result<usize, Stop> {
        self.mem
            .len(addr)
            .ok_or_else(|| Stop::Fault(format!("Str block {addr:#x} is not allocated")))
    }

    /// Bytes `at..at + n` of the Str block at `addr`, which the caller keeps inside it.
    fn str_bytes(&self, addr: u64, at: usize, n: usize) -> Result<Vec<u8>, Stop> {
        let bytes = self
            .mem
            .read(addr + at as u64, n)
            .ok_or_else(|| self.freed_block("Str read", addr))?;
        Ok(bytes.into_iter().map(|b| b.value().unwrap_or(0)).collect())
    }

    /// `index_at_byte(n)`: `n` when it is a char boundary of the Str at `addr`, else `None`. It
    /// reads the one byte at `n`, not the whole Str (#3302).
    fn str_index_at_byte(&self, addr: u64, n: i64) -> Result<Option<i64>, Stop> {
        let len = self.str_len(addr)?;
        let Some(i) = usize::try_from(n).ok().filter(|&i| i <= len) else {
            return Ok(None);
        };
        let boundary = i == len || !is_continuation(self.str_bytes(addr, i, 1)?[0]);
        Ok(boundary.then_some(n))
    }

    /// The length of the slice `a..b` of the `StrView` of `len` bytes at byte `start` of a Str,
    /// when both ends are char boundaries of the view and `a <= b`. It reads the one byte at
    /// each end, not the view (#3313); `None` when it refuses, read again whole for the message.
    fn str_view_bytes(&self, args: &[Val]) -> Result<Option<i64>, Stop> {
        let addr = args[0].addr();
        let (start, len) = (args[1].int(), args[2].int());
        let (a, b) = (args[3].int(), args[4].int());
        let total = self.str_len(addr)? as i128;
        if start < 0 || len < 0 || start + len > total || a > b {
            return Ok(None);
        }
        for n in [a, b] {
            if n < 0 || n > len {
                return Ok(None);
            }
            if n < len && is_continuation(self.str_bytes(addr, (start + n) as usize, 1)?[0]) {
                return Ok(None);
            }
        }
        Ok(Some((b - a) as i64))
    }

    /// `index_at_char(k)`: the byte offset of char `k` of the Str at `addr`, its length when `k`
    /// is its char count, else `None`. A char is at most four bytes, so char `k` starts within
    /// the first `4 * k + 1` bytes: it reads and checks as UTF-8 only those, not the whole Str
    /// (#3302). Valid UTF-8 that long holds `k + 1` chars, so a miss in a cut read is a fault.
    fn str_index_at_char(&self, addr: u64, k: i64) -> Result<Option<i64>, Stop> {
        let len = self.str_len(addr)?;
        let Ok(k) = usize::try_from(k) else {
            return Ok(None);
        };
        let head = self.str_bytes(addr, 0, len.min(k.saturating_mul(4).saturating_add(1)))?;
        let at = head
            .iter()
            .enumerate()
            .filter(|&(_, &b)| !is_continuation(b))
            .map(|(i, _)| i)
            .chain((head.len() == len).then_some(len))
            .nth(k);
        std::str::from_utf8(&head[..at.unwrap_or(head.len())])
            .map_err(|_| Stop::Fault(format!("Str block {addr:#x} is not UTF-8")))?;
        Ok(at.map(|b| b as i64))
    }

    pub(crate) fn list(&mut self, v: Val) -> Result<&mut List, Stop> {
        let addr = v.addr();
        if !self.lists.contains_key(&addr) {
            return Err(self.no_block("List", addr));
        }
        Ok(self.lists.get_mut(&addr).expect("checked above"))
    }

    fn new_bytes(&mut self, b: Vec<u8>) -> Val {
        let h = self.mem.alloc(8);
        self.bytes.insert(h, b);
        Val::I(i128::from(h))
    }

    fn bytes_ref(&self, v: Val) -> Result<&Vec<u8>, Stop> {
        let addr = v.addr();
        self.bytes
            .get(&addr)
            .ok_or_else(|| self.no_block("bytes", addr))
    }

    /// The address of the bytes of the block `v`, which no write reaches.
    fn bytes_data(&mut self, v: Val) -> Result<u64, Stop> {
        let bytes: Vec<_> = (self.bytes_ref(v)?.iter().copied())
            .map(crate::mem::Byte::Init)
            .collect();
        if let Some(&at) = self.bytes_data.get(&v.addr()) {
            return Ok(at);
        }
        let at = self.mem.alloc(bytes.len());
        self.mem.write(at, &bytes).expect("just made");
        self.mem.freeze(at);
        self.bytes_data.insert(v.addr(), at);
        Ok(at)
    }

    fn bytes_mut(&mut self, v: Val) -> Result<&mut Vec<u8>, Stop> {
        let addr = v.addr();
        if !self.bytes.contains_key(&addr) {
            return Err(self.no_block("bytes", addr));
        }
        Ok(self.bytes.get_mut(&addr).expect("checked above"))
    }

    /// The list block `l`, whose elements the program takes to have `size` bytes.
    fn sized(&mut self, l: Val, size: i128, what: &str) -> Result<List, Stop> {
        let list = *self.list(l)?;
        let have = list.of.size() as i128;
        if size == have {
            return Ok(list);
        }
        Err(Stop::Fault(format!(
            "{what} of {size} bytes on a list of {have}"
        )))
    }

    /// `rt.list_at`: element `i` of the list `l`, whose elements MIR says are `size` bytes. Native
    /// code indexes by that operand alone (#3345), so a size that is not the list's is a lowering
    /// fault here.
    fn element(&mut self, l: Val, i: i128, size: i128) -> Result<Val, Stop> {
        let list = self.sized(l, size, "list_at")?;
        if !(0..list.len as i128).contains(&i) {
            let n = list.len as i128;
            return Err(Stop::panic_with("bounds", yan_rt::panic_text::index(i, n)));
        }
        let at = i128::from(list.data) + i * size;
        Ok(match l {
            Val::P(_, prov) => Val::P(at as u64, prov),
            _ => Val::I(at),
        })
    }

    fn cli_parse(&mut self, args: Val, schema: Val, desc: Val) -> Result<Val, Stop> {
        let args = self
            .list_words(args)?
            .into_iter()
            .map(|w| self.str_of(w))
            .collect::<Result<Vec<_>, _>>()?;
        let (schema, desc) = (self.str_of(schema.addr())?, self.str_of(desc.addr())?);
        let mut heap = MachineBlocks { m: self };
        let done = yan_rt::civil::cli_parse(&args, &schema, &desc, &mut heap);
        let (status, out) = yan_rt::civil::outcome(done, |_| unreachable!("cli.parse has no Text"));
        self.civil_out = out;
        Ok(Val::I(i128::from(status)))
    }

    fn str_list<'a>(&mut self, parts: impl Iterator<Item = &'a str>) -> Result<Val, Stop> {
        let l = self.list_new(Stored::images(1));
        for p in parts {
            let at = self.list_push(Val::I(i128::from(l)), 8)?;
            let h = self.new_str(p);
            self.write_words(at, &[h])?;
        }
        Ok(Val::I(i128::from(l)))
    }

    /// Runs `f` on the heap in list `l`, ordered by `schema`, and stores the result back.
    fn heap<R>(
        &mut self,
        l: Val,
        schema: Val,
        f: impl FnOnce(&mut yan_rt::pq::Heap<'_, &dyn Fn(&[u64], &[u64]) -> std::cmp::Ordering>) -> R,
    ) -> Result<R, Stop> {
        let layout = yan_rt::map::Layout::parse(&self.str_of(schema.addr())?);
        let of = self.list(l)?.of;
        let mut data = self.list_words(l)?;
        let err = std::cell::Cell::new(None);
        let r = {
            let blocks = MemBlocks(self);
            let cmp = |x: &[u64], y: &[u64]| {
                layout.cmp(x, y, &blocks).unwrap_or_else(|e| {
                    err.set(Some(e));
                    std::cmp::Ordering::Equal
                })
            };
            f(&mut yan_rt::pq::Heap {
                data: &mut data,
                words: of.stride(),
                cmp: &cmp,
            })
        };
        if let Some(e) = err.into_inner() {
            return Err(e);
        }
        let list = self.list(l)?;
        list.len = data.len() / of.stride();
        let at = list.data;
        let bytes = packed(of, &data);
        self.mem
            .write(at, &bytes)
            .ok_or_else(|| self.freed_block("list write", at))?;
        Ok(r)
    }

    /// The pairs of a `list[tuple[str, str]]` block.
    fn log_fields(&mut self, l: Val) -> Result<Vec<(String, String)>, Stop> {
        self.list_words(l)?
            .chunks(2)
            .map(|e| Ok((self.str_of(e[0])?, self.str_of(e[1])?)))
            .collect()
    }

    /// How a list holds elements of `size` bytes with the layout text `layout`, null for images.
    fn stored(&self, size: Val, layout: Val) -> Result<Stored, Stop> {
        if layout.addr() == 0 {
            return Ok(Stored::images(size.int() as usize / 8));
        }
        Ok(Stored::new(0, &self.str_of(layout.addr())?))
    }

    fn list_new(&mut self, of: Stored) -> u64 {
        let h = self.mem.alloc(8);
        let data = self.mem.alloc(0);
        self.lists.insert(
            h,
            List {
                of,
                len: 0,
                cap: 0,
                data,
                limit: -1,
            },
        );
        h
    }

    /// Appends a zeroed element to the list `l` and returns its address.
    fn list_push(&mut self, l: Val, size: i128) -> Result<u64, Stop> {
        let h = l.addr();
        let list = self.sized(l, size, "list_push")?;
        if list.len == list.cap {
            self.list_reserve(h, 1);
        }
        let list = self.lists.get_mut(&h).expect("looked up above");
        let n = list.of.size();
        let at = list.data + (n * list.len) as u64;
        list.len += 1;
        self.mem.write(at, &vec![Byte::Uninit; n]);
        Ok(at)
    }

    /// Room for `n` more elements in the list of handle `h`; false when no block is that large.
    fn list_reserve(&mut self, h: u64, n: usize) -> bool {
        let Some(cap) = self.lists[&h].grown(n) else {
            return true;
        };
        let List { of, len, data, .. } = self.lists[&h];
        let (size, used) = (of.size() as u64, of.size() * len);
        let bytes = size.saturating_mul(cap as u64);
        let Some(grown) = self.mem.alloc_at(bytes, 8) else {
            return false;
        };
        if let Some(bytes) = self.mem.read(data, used) {
            self.mem.write(grown, &bytes);
        }
        self.mem.free(data);
        let list = self.lists.get_mut(&h).expect("looked up above");
        (list.cap, list.data) = (cap, grown);
        true
    }

    fn channel(&self, ch: u64) -> Result<u64, Stop> {
        if !self.channels.contains(&ch) {
            return Err(channel_fault(yan_rt::chan::Error::InvalidHandle));
        }
        yan_rt::chan::channel_key(ch).map_err(channel_fault)
    }

    fn channel_buffer(&self, addr: u64, words: usize) -> Result<(), Stop> {
        if words == 0 {
            return Ok(());
        }
        self.aligned("channel buffer access", addr, yan_mir::Cell::word(0))?;
        if words
            .checked_mul(8)
            .is_some_and(|n| self.mem.contains(addr, n))
        {
            Ok(())
        } else {
            Err(self.bad_access("channel buffer access", addr, 8))
        }
    }

    pub(crate) fn rt(&mut self, f: RtFn, a: &[Val]) -> Result<Val, Stop> {
        // The arity `yan-mir` gives each runtime function, which the validator checks (I104).
        if a.len() != f.arity() {
            return Err(Stop::Fault(format!(
                "rt.{} takes {} arguments, got {}",
                f.mnemonic(),
                f.arity(),
                a.len()
            )));
        }
        let r = match self.heap.any() {
            true => self.heap_call(f, a),
            false => self.rt_call(f, a),
        };
        self.deliver_stopped();
        r
    }

    /// Completes the `Stopped(Crashed)` messages yan-rt queued: their error text is a machine `Str`.
    pub(crate) fn deliver_stopped(&mut self) {
        for (ch, text) in yan_rt::actor::take_stopped() {
            let s = self.new_str(&text);
            yan_rt::actor::deliver_stopped(ch, s);
        }
    }

    /// Write `bytes` to `to`, or hold them while a plain `par` is open (R1515).
    fn emit(&mut self, to: Stream, bytes: &[u8]) -> Result<(), Stop> {
        if self.holds.hold(to, bytes) {
            return Ok(());
        }
        let done = match (to, self.out.as_mut()) {
            (Stream::Out, Some(buf)) => {
                buf.extend_from_slice(bytes);
                Ok(())
            }
            (Stream::Out, None) => {
                let mut out = std::io::stdout().lock();
                out.write_all(bytes).and_then(|()| out.flush())
            }
            (Stream::Err, _) => std::io::stderr().write_all(bytes),
        };
        done.map_err(|e| Stop::Fault(e.to_string()))
    }

    /// Write what a plain `par` stopped holding.
    pub(crate) fn write_held(&mut self, held: Held) -> Result<(), Stop> {
        for (to, b) in held {
            self.emit(to, &b)?;
        }
        Ok(())
    }

    /// A `metrics` record through handler `h`, written as `print` and `eprint` are.
    fn metric(&mut self, h: i64, kind: i64, name: &str, value: &str) -> Result<(), Stop> {
        match yan_rt::metricshandler::record_out(h, kind, name, value) {
            Some((to, line)) => self.emit(to, format!("{line}\n").as_bytes()),
            None => Ok(()),
        }
    }

    pub(crate) fn rt_call(&mut self, f: RtFn, a: &[Val]) -> Result<Val, Stop> {
        Ok(match f {
            RtFn::Print => {
                let s = self.str_of(a[0].addr())?;
                self.emit(Stream::Out, format!("{s}\n").as_bytes())?;
                Val::U
            }
            RtFn::Eprint => {
                let s = self.str_of(a[0].addr())?;
                self.emit(Stream::Err, format!("{s}\n").as_bytes())?;
                Val::U
            }
            RtFn::FailMain => return Err(Stop::Fail(self.str_of(a[0].addr())?, a[1].int() as i64)),
            RtFn::ShowI64 => Val::I(i128::from(self.new_str(&(a[0].int() as i64).to_string()))),
            RtFn::ShowU64 => Val::I(i128::from(self.new_str(&(a[0].int() as u64).to_string()))),
            RtFn::ShowPtr => Val::I(i128::from(
                self.new_str(&yan_rt::fmt::ptr_text(a[0].int() as u64)),
            )),
            RtFn::ShowF64 => Val::I(i128::from(
                self.new_str(&yan_rt::fmt::float_repr(a[0].float())),
            )),
            RtFn::ShowBool => Val::I(i128::from(self.new_str(if a[0].truth() {
                "True"
            } else {
                "False"
            }))),
            RtFn::Concat => {
                let s = self.str_of(a[0].addr())? + &self.str_of(a[1].addr())?;
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::Repr => {
                let s = yan_rt::fmt::repr(&self.str_of(a[0].addr())?);
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::BytesOfStr => {
                let b = self.str_of(a[0].addr())?.into_bytes();
                self.new_bytes(b)
            }
            RtFn::BytesFromStr => {
                let s = a[0].addr();
                let b = self.str_of(s)?.into_bytes();
                if !self.strs.contains(&Some(s)) {
                    self.free_block(s)?;
                }
                self.new_bytes(b)
            }
            RtFn::BytesFromList => {
                let b = self.list_words(a[0])?.iter().map(|&w| w as u8).collect();
                self.new_bytes(b)
            }
            RtFn::BytesFree => {
                let h = a[0].addr();
                self.bytes.remove(&h);
                if let Some(data) = self.bytes_data.remove(&h) {
                    self.mem.free(data);
                }
                self.free_block(h)?;
                Val::U
            }
            RtFn::BytesCopy => {
                let b = self.bytes_ref(a[0])?.clone();
                self.new_bytes(b)
            }
            RtFn::BytesSet => {
                let b = self.bytes_mut(a[0])?;
                let (i, n) = (a[1].int(), b.len() as i128);
                let at = yan_rt::bytes::index_of(i as i64, b.len())
                    .ok_or_else(|| Stop::panic_with("bounds", yan_rt::panic_text::index(i, n)))?;
                b[at] = a[2].int() as u8;
                Val::U
            }
            RtFn::BytesPush => {
                self.bytes_mut(a[0])?.push(a[1].int() as u8);
                Val::U
            }
            RtFn::BytesExtend => {
                let x = self.bytes_ref(a[1])?.clone();
                self.bytes_mut(a[0])?.extend_from_slice(&x);
                Val::U
            }
            RtFn::BytesPop => Val::I(self.bytes_mut(a[0])?.pop().map_or(-1, i128::from)),
            RtFn::BytesClear => {
                self.bytes_mut(a[0])?.clear();
                Val::U
            }
            RtFn::BytesLen => Val::I(self.bytes_ref(a[0])?.len() as i128),
            RtFn::BytesData => {
                let data = self.bytes_data(a[0])?;
                self.rooted(data)
            }
            RtFn::BytesConcat => {
                let b = [self.bytes_ref(a[0])?.as_slice(), self.bytes_ref(a[1])?].concat();
                self.new_bytes(b)
            }
            RtFn::BytesToList => {
                let ws: Vec<u64> = self.bytes_ref(a[0])?.iter().map(|&c| c.into()).collect();
                self.new_list(elem::U8, &ws)
            }
            RtFn::BytesStarts => Val::B(self.bytes_ref(a[0])?.starts_with(self.bytes_ref(a[1])?)),
            RtFn::BytesEnds => Val::B(self.bytes_ref(a[0])?.ends_with(self.bytes_ref(a[1])?)),
            RtFn::BytesHex => {
                let s = yan_rt::bytes::hex(self.bytes_ref(a[0])?);
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::BytesLossy => {
                let s = String::from_utf8_lossy(self.bytes_ref(a[0])?).into_owned();
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::BytesRepr => {
                let s = yan_rt::bytes::repr(self.bytes_ref(a[0])?);
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::BytesIndex => {
                let b = self.bytes_ref(a[0])?;
                let (i, n) = (a[1].int(), b.len() as i128);
                let at = yan_rt::bytes::index_of(i as i64, b.len())
                    .ok_or_else(|| Stop::panic_with("bounds", yan_rt::panic_text::index(i, n)))?;
                Val::I(i128::from(b[at]))
            }
            RtFn::BytesByte => {
                let b = self.bytes_ref(a[0])?;
                match usize::try_from(a[1].int()).ok().and_then(|i| b.get(i)) {
                    Some(b) => Val::I(i128::from(*b)),
                    None => return Err(self.bad_access("a read", a[0].addr(), 1)),
                }
            }
            RtFn::BytesAt => Val::I(i128::from(yan_rt::bytes::at(
                self.bytes_ref(a[0])?,
                a[1].int() as i64,
            ))),
            RtFn::BytesFind => Val::I(i128::from(yan_rt::bytes::find(
                self.bytes_ref(a[0])?,
                self.bytes_ref(a[1])?,
            ))),
            RtFn::BytesSlice => {
                let b = self.bytes_ref(a[0])?;
                let (i, j) = (a[1].int(), a[2].int());
                let s = yan_rt::bytes::slice(b, i as i64, j as i64)
                    .ok_or_else(|| {
                        let m = yan_rt::panic_text::slice(i, j, b.len() as i128);
                        Stop::panic_with("bounds", m)
                    })?
                    .to_vec();
                self.new_bytes(s)
            }
            RtFn::CharCount => Val::I(self.str_of(a[0].addr())?.chars().count() as i128),
            RtFn::ShowFixed => Val::I(i128::from(self.new_str(&yan_rt::fmt::float_fixed(
                a[0].float(),
                a[1].int().max(0) as usize,
            )))),
            RtFn::ShowFloat => Val::I(i128::from(self.new_str(&yan_rt::fmt::float_form(
                a[0].float(),
                a[1].int() as i64,
                a[2].int() as i64,
            )))),
            RtFn::StrRepeat => {
                let r = self.str_of(a[0].addr())?.repeat(a[1].int().max(0) as usize);
                Val::I(i128::from(self.new_str(&r)))
            }
            RtFn::StrJoin => {
                let sep = self.str_of(a[0].addr())?;
                let parts = self
                    .list_words(a[1])?
                    .into_iter()
                    .map(|w| self.str_of(w))
                    .collect::<Result<Vec<_>, _>>()?;
                Val::I(i128::from(self.new_str(&parts.join(&sep))))
            }
            RtFn::ParseInt => match yan_rt::text::parse_int(&self.str_of(a[0].addr())?) {
                Some(v) => {
                    self.write_words(a[1].addr(), &[v as u64])?;
                    Val::B(true)
                }
                None => Val::B(false),
            },
            RtFn::CharStr => {
                let c = char::from_u32(a[0].int() as u32).unwrap_or('\u{fffd}');
                Val::I(i128::from(self.new_str(&c.to_string())))
            }
            RtFn::StrChars => {
                let cs: Vec<u64> = yan_rt::chars::code_points(&self.str_of(a[0].addr())?).collect();
                self.new_list(elem::CHAR, &cs)
            }
            RtFn::KeyCmp => {
                let layout = yan_rt::map::Layout::parse(&self.str_of(a[0].addr())?);
                let w = layout.width();
                let (x, y) = (self.words(a[1].addr(), w)?, self.words(a[2].addr(), w)?);
                Val::I(layout.cmp(&x, &y, &MemBlocks(self))? as i128)
            }
            RtFn::KeyEq => {
                let layout = yan_rt::map::Layout::parse(&self.str_of(a[0].addr())?);
                let w = layout.width();
                let (x, y) = (self.words(a[1].addr(), w)?, self.words(a[2].addr(), w)?);
                Val::B(layout.eq(&x, &y, &MemBlocks(self))?)
            }
            RtFn::Utf8Check => Val::I(
                std::str::from_utf8(self.bytes_ref(a[0])?)
                    .map_or_else(|e| e.valid_up_to() as i128, |_| -1),
            ),
            RtFn::PathNew => {
                let p = yan_rt::path::Parsed::new(a[0].int() != 0, &self.str_of(a[1].addr())?);
                Val::I(i128::from(self.new_str(&p.text())))
            }
            RtFn::PathOp => {
                let s = yan_rt::path::op(
                    a[0].int() != 0,
                    a[1].int() as i64,
                    &self.str_of(a[2].addr())?,
                );
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::PathWith => {
                let (p, n) = (self.str_of(a[2].addr())?, self.str_of(a[3].addr())?);
                match yan_rt::path::with(a[0].int() != 0, a[1].int() != 0, &p, &n) {
                    Some(s) => Val::I(i128::from(self.new_str(&s))),
                    None => return Err(Stop::panic("value")),
                }
            }
            RtFn::PathJoin => {
                let (p, q) = (self.str_of(a[1].addr())?, self.str_of(a[2].addr())?);
                let s = yan_rt::path::join(a[0].int() != 0, &p, &q);
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::PathIsAbsolute => Val::B(yan_rt::path::is_absolute(
                a[0].int() != 0,
                &self.str_of(a[1].addr())?,
            )),
            RtFn::PathStartsWith => {
                let (p, b) = (self.str_of(a[1].addr())?, self.str_of(a[2].addr())?);
                Val::B(yan_rt::path::starts_with(a[0].int() != 0, &p, &b))
            }
            RtFn::PathRelativeTo => {
                let (p, b) = (self.str_of(a[1].addr())?, self.str_of(a[2].addr())?);
                match yan_rt::path::relative_to(a[0].int() != 0, &p, &b) {
                    Some(s) => Val::I(i128::from(self.new_str(&s))),
                    None => Val::I(0),
                }
            }
            RtFn::PathParts => {
                let parts = yan_rt::path::parts(a[0].int() != 0, &self.str_of(a[1].addr())?);
                let ws: Vec<u64> = parts.iter().map(|p| self.new_str(p)).collect();
                self.new_list(Stored::images(1), &ws)
            }
            RtFn::PathWinPart => {
                let s = yan_rt::path::win_part(a[0].int() as i64, &self.str_of(a[1].addr())?);
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::PathToPosix => match yan_rt::path::to_posix(&self.str_of(a[0].addr())?) {
                Some(s) => Val::I(i128::from(self.new_str(&s))),
                None => Val::I(0),
            },
            RtFn::WinPathEq => {
                let (x, y) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
                Val::B(yan_rt::path::win_eq(&x, &y))
            }
            RtFn::StrStarts => Val::B(
                self.str_of(a[0].addr())?
                    .starts_with(&self.str_of(a[1].addr())?),
            ),
            RtFn::StrEnds => Val::B(
                self.str_of(a[0].addr())?
                    .ends_with(&self.str_of(a[1].addr())?),
            ),
            RtFn::StrContains => Val::B(
                self.str_of(a[0].addr())?
                    .contains(&self.str_of(a[1].addr())?),
            ),
            RtFn::NextUp => Val::F(yan_rt::nan::next_up(a[0].float())),
            RtFn::NextDown => Val::F(yan_rt::nan::next_down(a[0].float())),
            RtFn::Ldexp => Val::F(yan_rt::math::ldexp(
                a[0].float(),
                i128::from(a[1].int() as i64),
            )),
            RtFn::FrexpM => Val::F(yan_rt::math::frexp(a[0].float()).0),
            RtFn::FrexpE => Val::I(i128::from(yan_rt::math::frexp(a[0].float()).1)),
            RtFn::RemquoQ => Val::I(i128::from(yan_rt::math::remquo_q(
                a[0].float(),
                a[1].float(),
            ))),
            RtFn::Fmod => Val::F(yan_rt::nan::fmod(a[0].float(), a[1].float())),
            RtFn::FaultSim => Val::I(i128::from(yan_rt::fault::handler(Some(
                a[0].int() as i64 as u64
            )))),
            RtFn::FaultNever => Val::I(i128::from(yan_rt::fault::handler(None))),
            RtFn::FaultMaybe => Val::B(yan_rt::fault::maybe(
                a[0].int() as i64,
                &self.str_of(a[1].addr())?,
            )),
            RtFn::RandSeeded => Val::I(i128::from(yan_rt::rand::seeded(
                a[0].int() as u64,
                a[1].int() == 1,
            ))),
            RtFn::RandSeededAt => Val::I(i128::from(
                yan_rt::rand::seeded_at(a[0].int() as u64, a[1].int() == 1, a[2].int() as i64)
                    .ok_or(Stop::panic("value"))?,
            )),
            RtFn::RandState => {
                match yan_rt::rand::state_of(a[0].int() as i64).map_err(invalid_rand)? {
                    Some(b) => self.new_bytes(b),
                    None => Val::I(0),
                }
            }
            RtFn::RandRestore => Val::I(i128::from(
                yan_rt::rand::restored(self.bytes_ref(a[0])?).ok_or(Stop::panic("value"))?,
            )),
            // The machine neither records nor replays, so the hooked `next_u64` runs live.
            RtFn::RandNext | RtFn::RandNextOp => Val::I(i128::from(
                yan_rt::rand::next(a[0].int() as i64).map_err(invalid_rand)? as i64,
            )),
            RtFn::CryptoFill => {
                if !yan_rt::crypto_rand::fill_bytes(self.bytes_mut(a[0])?) {
                    return Err(Stop::panic("crypto_rand"));
                }
                Val::U
            }
            RtFn::CryptoBytes => {
                let n = usize::try_from(a[0].int() as i64).map_err(|_| Stop::panic("value"))?;
                let mut buf = vec![0u8; n];
                if !yan_rt::crypto_rand::fill_bytes(&mut buf) {
                    return Err(Stop::panic("crypto_rand"));
                }
                self.new_bytes(buf)
            }
            RtFn::RandF64 => Val::F(yan_rt::rand::f64_from(
                yan_rt::rand::next(a[0].int() as i64).map_err(invalid_rand)?,
            )),
            RtFn::RandBelow => {
                let h = a[0].int() as i64;
                Val::I(i128::from(
                    yan_rt::rand::below_from(h, a[1].int() as u64).map_err(invalid_rand)? as i64,
                ))
            }
            RtFn::IntToF64 => Val::F(a[0].int() as i64 as f64),
            RtFn::Math1 => Val::F(yan_rt::math::MATH1[a[0].int() as usize](a[1].float())),
            RtFn::Math2 => Val::F(yan_rt::math::MATH2[a[0].int() as usize](
                a[1].float(),
                a[2].float(),
            )),
            RtFn::CsvParse => {
                let (src, delim) = (self.str_of(a[1].addr())?, self.str_of(a[2].addr())?);
                let schema = self.str_of(a[3].addr())?;
                let out = self.materialize(yan_rt::csvslots::parse(&src, &delim, &schema))?;
                self.write_words(a[0].addr(), &out)?;
                Val::U
            }
            RtFn::StrSlice => {
                let b = |k: usize| (a[k].int() as i64, a[k + 1].int() as i64);
                let s = self.str_of(a[0].addr())?;
                let out =
                    yan_rt::slice::str_slice(&s, b(1), b(3), b(5)).ok_or(Stop::panic("value"))?;
                Val::I(i128::from(self.new_str(&out)))
            }
            RtFn::StrViewCount => Val::I(i128::from(yan_rt::strview::count(&self.str_view(a)?))),
            RtFn::StrViewByte => {
                let v = self.str_view(a)?;
                Val::I(i128::from(yan_rt::strview::byte_of(&v, a[3].int() as i64)))
            }
            RtFn::StrViewCopy => {
                let v = self.str_view(a)?;
                Val::I(i128::from(self.new_str(&v)))
            }
            RtFn::StrIndexAtByte | RtFn::StrIndexAtChar => {
                let n = a[1].int() as i64;
                let r = if f == RtFn::StrIndexAtByte {
                    self.str_index_at_byte(a[0].addr(), n)?
                } else {
                    self.str_index_at_char(a[0].addr(), n)?
                };
                Val::I(i128::from(r.unwrap_or(-1)))
            }
            RtFn::StrCharAtIndex => {
                use yan_rt::strindex::{Op, char_at, refusal};
                let s = self.str_of(a[0].addr())?;
                let n = a[1].int() as i64;
                let c = char_at(&s, n)
                    .ok_or_else(|| Stop::panic_with("bounds", refusal(&s, n, Op::At)))?;
                Val::I(i128::from(u32::from(c)))
            }
            RtFn::StrFind | RtFn::StrRfind => {
                let (v, p) = (self.str_view(a)?, self.str_of(a[3].addr())?);
                let i = if f == RtFn::StrFind {
                    v.find(p.as_str())
                } else {
                    v.rfind(p.as_str())
                };
                Val::I(i.map_or(-1, |i| i as i128))
            }
            RtFn::StrViewBytes => match self.str_view_bytes(a)? {
                Some(n) => Val::I(i128::from(n)),
                None => {
                    use yan_rt::strindex::{bytes, refusal};
                    let v = self.str_view(a)?;
                    let (i, j) = (a[3].int() as i64, a[4].int() as i64);
                    let r = bytes(&v, i, j)
                        .map_err(|(i, op)| Stop::panic_with("bounds", refusal(&v, i, op)))?;
                    Val::I(i128::from(r))
                }
            },
            RtFn::StrAfter | RtFn::StrBefore | RtFn::StrBytes => {
                use yan_rt::strindex::{Op, after, before, bytes, refusal};
                let s = self.str_of(a[0].addr())?;
                let n = a[1].int() as i64;
                let r = match f {
                    RtFn::StrAfter => after(&s, n).ok_or((n, Op::After)),
                    RtFn::StrBefore => before(&s, n).ok_or((n, Op::Before)),
                    _ => bytes(&s, n, a[2].int() as i64),
                };
                let r = r.map_err(|(i, op)| Stop::panic_with("bounds", refusal(&s, i, op)))?;
                Val::I(i128::from(r))
            }
            RtFn::ReadLine => match yan_rt::abi::read_line() {
                Ok(Some(l)) => Val::I(i128::from(self.new_str(&l))),
                Ok(None) => Val::I(0),
                Err(e) => return unsupported(yan_rt::abi::stdin_reason(&e)),
            },
            RtFn::ReadAll => match yan_rt::abi::read_all() {
                Ok(s) => Val::I(i128::from(self.new_str(&s))),
                Err(e) => return unsupported(yan_rt::abi::stdin_reason(&e)),
            },
            RtFn::ParseHexFloat => {
                match yan_rt::text::parse_hex_float(&self.str_of(a[0].addr())?) {
                    Some(v) => {
                        self.write_words(a[1].addr(), &[v.to_bits()])?;
                        Val::B(true)
                    }
                    None => Val::B(false),
                }
            }
            RtFn::FloatHex => Val::I(i128::from(
                self.new_str(&yan_rt::fmt::float_hex(a[0].float())),
            )),
            RtFn::ParseFloat => match yan_rt::text::parse_float(&self.str_of(a[0].addr())?) {
                Some(v) => {
                    self.write_words(a[1].addr(), &[v.to_bits()])?;
                    Val::B(true)
                }
                None => Val::B(false),
            },
            RtFn::IntOf => {
                let s = self.str_of(a[0].addr())?;
                let i = yan_rt::text::parse_int(s.trim()).ok_or_else(|| {
                    Stop::panic_with("conversion", yan_rt::panic_text::int_literal(&s))
                })?;
                Val::I(i128::from(i as i64))
            }
            RtFn::FloatOf => {
                let s = self.str_of(a[0].addr())?;
                let f = yan_rt::text::parse_float(s.trim()).ok_or_else(|| {
                    Stop::panic_with("conversion", yan_rt::panic_text::float_literal(&s))
                })?;
                Val::F(f)
            }
            RtFn::Pow => Val::F(yan_rt::math::pow(a[0].float(), a[1].float())),
            RtFn::SumF64 => {
                let xs: Vec<f64> = self
                    .list_words(a[0])?
                    .into_iter()
                    .skip(a[1].int() as usize)
                    .map(f64::from_bits)
                    .collect();
                Val::F(yan_rt::num::sum_f64(&xs))
            }
            RtFn::DotExact => {
                let floats = |m: &mut Self, l: Val| -> Result<Vec<f64>, Stop> {
                    Ok(m.list_words(l)?.into_iter().map(f64::from_bits).collect())
                };
                let xs = floats(self, a[0])?;
                let ys = if a[1].addr() == 0 {
                    None
                } else {
                    Some(floats(self, a[1])?)
                };
                let r = yan_rt::math::dot_exact(&xs, ys.as_deref(), a[2].int() as i64)
                    .ok_or(Stop::panic("value"))?;
                Val::F(r)
            }
            RtFn::StrSplitLines => {
                let s = self.str_of(a[0].addr())?;
                self.str_list(yan_rt::text::splitlines(&s))?
            }
            RtFn::StrPieceFrom | RtFn::StrPieceTo => {
                let (s, sep) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
                let parts = yan_rt::text::Parts::of(a[2].int() as i64, &sep);
                let next = match f {
                    RtFn::StrPieceFrom => yan_rt::text::piece_from,
                    _ => yan_rt::text::piece_to,
                };
                Val::I(next(&s, parts, a[3].int() as i64).into())
            }
            RtFn::StrPiece => {
                let s = self.str_of(a[0].addr())?;
                let p = yan_rt::text::piece(&s, a[1].int() as i64, a[2].int() as i64);
                Val::I(i128::from(self.new_str(p)))
            }
            RtFn::StrSplit => {
                let s = self.str_of(a[0].addr())?;
                if a[1].int() == 0 {
                    let sep = self.str_of(a[2].addr())?;
                    self.str_list(s.split(sep.as_str()))?
                } else {
                    self.str_list(yan_rt::text::split_whitespace(&s))?
                }
            }
            RtFn::StrStrip => Val::I(i128::from(self.new_str(self.str_of(a[0].addr())?.trim()))),
            RtFn::StrPartition => {
                let (s, sep) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
                let (x, m, y) = yan_rt::text::partition(&s, &sep);
                Val::I(i128::from(self.new_str([x, m, y][a[2].int() as usize])))
            }
            RtFn::Pown => Val::F(yan_rt::math::pown(a[0].float(), a[1].int())),
            RtFn::AbsF64 => Val::F(a[0].float().abs()),
            RtFn::TruncF64 => Val::I(i128::from(
                yan_rt::num::trunc_i64(a[0].float())
                    .ok_or(Stop::panic(yan_rt::num::FLOAT_TO_INT))?,
            )),
            RtFn::RoundF64 => Val::I(i128::from(
                yan_rt::num::round_i64(a[0].float())
                    .ok_or(Stop::panic(yan_rt::num::FLOAT_TO_INT))?,
            )),
            RtFn::Base64 => {
                let s =
                    yan_rt::bytes::base64(self.bytes_ref(a[0])?, a[1].int() != 0, a[2].int() != 0);
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::BigFromInt => self.new_bytes(yan_rt::bigint::from_int(a[0].int() as i64)),
            RtFn::BigBin => {
                let r = yan_rt::bigint::bin(
                    a[0].int() as i64,
                    self.bytes_ref(a[1])?,
                    self.bytes_ref(a[2])?,
                )
                .map_err(Stop::panic)?;
                self.new_bytes(r)
            }
            RtFn::BigCmp => Val::B(yan_rt::bigint::cmp(
                a[0].int() as i64,
                self.bytes_ref(a[1])?,
                self.bytes_ref(a[2])?,
            )),
            RtFn::BigShift => {
                let r = yan_rt::bigint::shift(
                    a[0].int() as i64,
                    self.bytes_ref(a[1])?,
                    a[2].int() as i64,
                )
                .map_err(Stop::panic)?;
                self.new_bytes(r)
            }
            RtFn::BigPow => {
                let r = yan_rt::bigint::pow(self.bytes_ref(a[0])?, a[1].int() as i64)
                    .map_err(Stop::panic)?;
                self.new_bytes(r)
            }
            RtFn::BigNot => {
                let r = yan_rt::bigint::not(self.bytes_ref(a[0])?);
                self.new_bytes(r)
            }
            RtFn::BigBits => Val::I(i128::from(yan_rt::bigint::bits(
                a[0].int() as i64,
                self.bytes_ref(a[1])?,
            ))),
            RtFn::BigStr => {
                let s = yan_rt::bigint::show(self.bytes_ref(a[0])?);
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::BigToF64 => Val::F(yan_rt::bigint::to_f64(self.bytes_ref(a[0])?)),
            RtFn::BigToI64 => Val::I(
                yan_rt::bigint::to_i64(self.bytes_ref(a[0])?)
                    .map_err(Stop::panic)?
                    .into(),
            ),
            RtFn::BigTruncF64 => {
                let r = yan_rt::bigint::trunc_f64(a[0].float()).map_err(Stop::panic)?;
                self.new_bytes(r)
            }
            RtFn::Base64Check => Val::I(
                yan_rt::bytes::base64_decode(&self.str_of(a[0].addr())?, a[1].int() != 0)
                    .map_or_else(|at| at as i128, |_| -1),
            ),
            RtFn::Base64Decode => {
                let b = yan_rt::bytes::base64_decode(&self.str_of(a[0].addr())?, a[1].int() != 0)
                    .unwrap_or_default();
                self.new_bytes(b)
            }
            RtFn::EncodingErrorShow => {
                let s = yan_rt::bytes::encoding_error_show(a[0].int() as i64, a[1].int() as i64);
                Val::I(i128::from(self.new_str(&s)))
            }
            RtFn::FsFake => {
                let mut files = std::collections::HashMap::new();
                for e in self.map_words(a[0])?.chunks(2) {
                    files.insert(self.str_of(e[0])?.into_bytes(), self.str_of(e[1])?);
                }
                // An `OsStr` key is its `bytes` block; a name in both maps holds this content.
                for e in self.map_words(a[1])?.chunks(2) {
                    files.insert(
                        self.bytes_ref(Val::I(i128::from(e[0])))?.to_vec(),
                        self.str_of(e[1])?,
                    );
                }
                Val::I(i128::from(yan_rt::fshandler::fake(files)))
            }
            RtFn::FsOnly => {
                let read = self.strs(a[1])?;
                Val::I(i128::from(yan_rt::fshandler::only(a[0].int() as u64, read)))
            }
            RtFn::FsSub => {
                let dir = self.str_of(a[1].addr())?;
                Val::I(i128::from(yan_rt::fshandler::sub(a[0].int() as u64, dir)))
            }
            RtFn::FsRead => {
                let path = self.str_of(a[1].addr())?;
                match yan_rt::fshandler::read(a[0].int() as u64, &path) {
                    Ok(text) => Val::I(i128::from(self.new_str(&text))),
                    Err(reason) => {
                        self.fs_reason = reason;
                        Val::I(0)
                    }
                }
            }
            RtFn::FsListDir => {
                let path = self.str_of(a[1].addr())?;
                match yan_rt::fshandler::list(a[0].int() as u64, &path) {
                    Ok(names) => {
                        let ws: Vec<u64> = yan_rt::abi::list_entries(&path, names)
                            .iter()
                            .map(|s| self.new_str(s))
                            .collect();
                        self.new_list(Stored::images(1), &ws)
                    }
                    Err(reason) => {
                        self.fs_reason = reason;
                        Val::I(0)
                    }
                }
            }
            RtFn::FsReadOs => {
                let path = self.bytes_ref(a[1])?.to_vec();
                match yan_rt::fshandler::read_os(a[0].int() as u64, &path) {
                    Ok(text) => Val::I(i128::from(self.new_str(&text))),
                    Err(reason) => {
                        self.fs_reason = reason;
                        Val::I(0)
                    }
                }
            }
            RtFn::FsReadDir => {
                let path = self.str_of(a[1].addr())?;
                match yan_rt::fshandler::names(a[0].int() as u64, &path) {
                    Ok(names) => {
                        let mut ws = Vec::new();
                        for (n, p) in yan_rt::abi::dir_entries(path.as_bytes(), names) {
                            for b in [n, p] {
                                ws.push(self.new_bytes(b).addr());
                            }
                        }
                        self.new_list(Stored::images(2), &ws)
                    }
                    Err(reason) => {
                        self.fs_reason = reason;
                        Val::I(0)
                    }
                }
            }
            RtFn::FsFailedAt => {
                let at = yan_rt::fshandler::failed_at();
                Val::I(i128::from(self.new_str(&at)))
            }
            RtFn::FsReason => {
                let reason = self.fs_reason.clone();
                Val::I(i128::from(self.new_str(&reason)))
            }
            RtFn::ListSlice => {
                let n = self.list(a[0])?.len;
                let b = |k: usize| (a[k].int() as i64, a[k + 1].int() as i64);
                let picks =
                    yan_rt::slice::slice_picks(n, b(1), b(3), b(5)).ok_or(Stop::panic("value"))?;
                let lo = picks.iter().copied().min().unwrap_or(0);
                let hi = picks.iter().copied().max().map_or(0, |k| k + 1);
                let (of, bytes) = self.elem_range(a[0], lo, hi)?;
                let (w, len) = (of.size(), picks.len());
                let out: Vec<Byte> = picks
                    .into_iter()
                    .flat_map(|k| bytes[(k - lo) * w..(k - lo + 1) * w].iter().copied())
                    .collect();
                self.list_of(of, len, &out)
            }
            RtFn::HexCheck => Val::I(
                yan_rt::bytes::hex_decode(&self.str_of(a[0].addr())?)
                    .map_or_else(|at| at as i128, |_| -1),
            ),
            RtFn::HexDecode => {
                let b = yan_rt::bytes::hex_decode(&self.str_of(a[0].addr())?).unwrap_or_default();
                self.new_bytes(b)
            }
            RtFn::AbsI64 => Val::I(i128::from(
                (a[0].int() as i64)
                    .checked_abs()
                    .ok_or(Stop::panic("overflow"))?,
            )),
            RtFn::CsvDump => {
                let rows = self.list_words(a[0])?;
                let (delim, schema) = (self.str_of(a[1].addr())?, self.str_of(a[2].addr())?);
                let fault = std::cell::RefCell::new(None);
                let text = |w: u64| {
                    self.str_of(w).unwrap_or_else(|e| {
                        fault.borrow_mut().get_or_insert(e);
                        String::new()
                    })
                };
                let out = yan_rt::csvslots::dump(&rows, &delim, &schema, &text);
                if let Some(e) = fault.into_inner() {
                    return Err(e);
                }
                let out = out.ok_or(Stop::panic("value"))?;
                Val::I(i128::from(self.new_str(&out)))
            }
            RtFn::FloatCmp => Val::I(yan_rt::num::float_cmp(a[0].float(), a[1].float()) as i128),
            RtFn::IsNan => Val::B(a[0].float().is_nan()),
            RtFn::IsInf => Val::B(a[0].float().is_infinite()),
            RtFn::IsFinite => Val::B(a[0].float().is_finite()),
            RtFn::RoundEven => Val::F(yan_rt::math::roundeven(a[0].float())),
            RtFn::RoundAway => Val::F(yan_rt::math::round_away(a[0].float())),
            RtFn::Sqrt => Val::F(yan_rt::abi::yan_rt_sqrt(a[0].float())),
            RtFn::Logb => Val::F(yan_rt::math::logb(a[0].float())),
            RtFn::F64ToBits => Val::I(i128::from(yan_rt::abi::yan_rt_f64_to_bits(a[0].float()))),
            RtFn::F64FromBits => Val::F(yan_rt::abi::yan_rt_f64_from_bits(a[0].int() as u64)),
            RtFn::Floor => Val::F(yan_rt::nan::floor(a[0].float())),
            RtFn::Ceil => Val::F(yan_rt::nan::ceil(a[0].float())),
            RtFn::Copysign => Val::F(a[0].float().copysign(a[1].float())),
            RtFn::Rounded => Val::F(yan_rt::math::rounded(
                a[0].int() as i64,
                a[1].int() as i64,
                a[2].float(),
                a[3].float(),
                a[4].float(),
            )),
            RtFn::ByteLen => Val::I(self.str_of(a[0].addr())?.len() as i128),
            RtFn::StrUpper => Val::I(i128::from(
                self.new_str(&self.str_of(a[0].addr())?.to_uppercase()),
            )),
            RtFn::StrLower => Val::I(i128::from(
                self.new_str(&self.str_of(a[0].addr())?.to_lowercase()),
            )),
            RtFn::CharAt => {
                let s = self.str_of(a[0].addr())?;
                let i = a[1].int();
                let c = usize::try_from(i).ok().and_then(|i| s.chars().nth(i));
                let c = c.ok_or_else(|| {
                    Stop::panic_fields(
                        "bounds",
                        &[
                            ("index", PanicOperand::Int(i)),
                            ("length", PanicOperand::Int(s.chars().count() as i128)),
                        ],
                    )
                })?;
                Val::I(i128::from(u32::from(c)))
            }
            RtFn::StrCount => Val::I(
                self.str_of(a[0].addr())?
                    .matches(self.str_of(a[1].addr())?.as_str())
                    .count() as i128,
            ),
            RtFn::ChrCheck => Val::I(i128::from(yan_rt::chars::yan_rt_chr_check(
                a[0].int() as i64
            ))),
            RtFn::LogNew => Val::I(i128::from(yan_rt::loghandler::yan_rt_log_new(
                a[0].int() as i64,
                a[1].int() as i64,
            ))),
            RtFn::RandTake => Val::I(i128::from(
                yan_rt::rand::take_split(a[0].int() as i64).map_err(invalid_rand)? as i64,
            )),
            RtFn::RandSplit | RtFn::RandBranch => {
                let h = a[0].int() as i64;
                let b = match f {
                    RtFn::RandSplit => yan_rt::rand::split_op(h, a[1].int() as u64),
                    _ => yan_rt::rand::branch(h, a[1].int() as u64, a[2].int() as u64),
                };
                Val::I(i128::from(b.map_err(invalid_rand)?))
            }
            RtFn::Select => {
                let slots = yan_rt::select::selections(
                    a[0].int() as i64,
                    a[1].int() as i64,
                    a[2].int() as i64,
                );
                let l = self.list_new(Stored::images(1));
                for w in &slots {
                    let at = self.list_push(Val::I(i128::from(l)), 8)?;
                    self.write_words(at, &[*w])?;
                }
                Val::I(i128::from(l))
            }
            RtFn::HeapUp => {
                self.heap(a[0], a[1], |h| h.up_last())?;
                Val::U
            }
            RtFn::HeapFix => {
                self.heap(a[0], a[1], |h| h.fix())?;
                Val::U
            }
            RtFn::HeapSort => {
                self.heap(a[0], a[1], |h| h.sort())?;
                Val::U
            }
            RtFn::HeapPop => match self.heap(a[0], a[1], |h| h.pop())? {
                Some(x) => {
                    self.write_words(a[2].addr(), &x)?;
                    Val::I(1)
                }
                None => Val::I(0),
            },
            RtFn::HeapPushPop => {
                let w = self.list(a[0])?.of.stride();
                let x = self.words(a[2].addr(), w)?;
                let out = self.heap(a[0], a[1], |h| h.pushpop(&x))?;
                self.write_words(a[3].addr(), &out)?;
                Val::U
            }
            RtFn::ArenaNew => {
                let h = self.mem.alloc(8);
                self.arenas.insert(h, Vec::new());
                Val::I(i128::from(h))
            }
            RtFn::ArenaAlloc => {
                let slot = self.mem.alloc(8 * (a[1].int() as usize + 1));
                self.arenas
                    .get_mut(&a[0].addr())
                    .ok_or_else(|| Stop::Fault("not an arena block".into()))?
                    .push((slot, a[2].int()));
                Val::I(i128::from(slot))
            }
            RtFn::ArenaFree => {
                let slots = self
                    .arenas
                    .remove(&a[0].addr())
                    .ok_or_else(|| Stop::Fault("not an arena block".into()))?;
                for (s, drop) in slots {
                    if drop != 0 {
                        let id =
                            yan_mir::FuncId::try_from(drop - crate::FUNC_TAG).map_err(|_| {
                                Stop::Fault(format!("drop thunk {drop:#x} is not a function"))
                            })?;
                        self.call(id, vec![Val::I(0), Val::I(0), Val::I(i128::from(s))])?;
                    }
                    self.free_block(s)?;
                }
                self.free_block(a[0].addr())?;
                Val::U
            }
            RtFn::TruncF => Val::F(yan_rt::nan::trunc(a[0].float())),
            RtFn::CharPred => Val::B(yan_rt::chars::char_pred(
                a[0].int() as i64,
                a[1].int() as i64,
            )),
            RtFn::StrPred => Val::B(yan_rt::chars::str_pred(
                a[0].int() as i64,
                &self.str_of(a[1].addr())?,
            )),
            RtFn::GraphemeCount => {
                Val::I(yan_rt::text::grapheme_count(&self.str_of(a[0].addr())?) as i128)
            }
            RtFn::LogSpan => {
                let name = self.str_of(a[1].addr())?;
                let fields = self.log_fields(a[2])?;
                Val::I(i128::from(yan_rt::loghandler::span(
                    a[0].int() as u64,
                    name,
                    fields,
                )))
            }
            RtFn::LogEvent => {
                let msg = self.str_of(a[2].addr())?;
                let fields = self.log_fields(a[3])?;
                let (h, rank) = (a[0].int() as u64, a[1].int() as i64);
                // Written as `print` and `eprint` are: kept by a captured run, held in a plain
                // `par` (R1515).
                if let Some((to, line)) = yan_rt::loghandler::event_out(h, rank, &msg, &fields) {
                    self.emit(to, format!("{line}\n").as_bytes())?;
                }
                Val::U
            }
            // The machine neither records nor replays: every hooked operation runs live, and none
            // diverges, so each field of the last divergence reads 0.
            RtFn::HookBegin | RtFn::ReplayDiv => Val::I(0),
            // Nor does it hold a replayed secret, so `expose` has nothing to refuse.
            RtFn::HookArg
            | RtFn::HookEnd
            | RtFn::HookEndF
            | RtFn::HookRefuse
            | RtFn::HookFill
            | RtFn::SecretExpose => Val::U,
            RtFn::MetricsCounter => {
                let name = self.str_of(a[1].addr())?;
                let value = (a[2].int() as i64).to_string();
                self.metric(
                    a[0].int() as i64,
                    yan_rt::metricshandler::COUNTER,
                    &name,
                    &value,
                )?;
                Val::I(0)
            }
            RtFn::MetricsFloat => {
                let name = self.str_of(a[2].addr())?;
                let value = format!("{:?}", a[3].float());
                self.metric(a[0].int() as i64, a[1].int() as i64, &name, &value)?;
                Val::I(0)
            }
            RtFn::StrEq => Val::B(self.str_of(a[0].addr())? == self.str_of(a[1].addr())?),
            RtFn::StrCmp => {
                let order = self.str_of(a[0].addr())?.cmp(&self.str_of(a[1].addr())?);
                Val::I(order as i128)
            }
            RtFn::StrFree => {
                // literals are static (R561)
                if !self.strs.contains(&Some(a[0].addr())) {
                    self.free_block(a[0].addr())?;
                }
                Val::U
            }
            RtFn::Alloc => {
                let words = a[0].int() as usize + 1;
                Val::I(i128::from(self.mem.alloc_zeroed(8 * words)))
            }
            RtFn::AllocUninit => {
                let bytes = 8 * a[0].int() as usize;
                Val::I(i128::from(self.mem.alloc(bytes)))
            }
            RtFn::HeapAlloc => {
                let p = self.mem.alloc_at(a[0].int() as u64, a[1].int() as u64);
                Val::I(p.unwrap_or(0).into())
            }
            RtFn::HeapRemap => {
                let (old, size) = (a[0].addr(), a[1].int() as usize);
                let Some(p) = self.mem.alloc_at(a[3].int() as u64, a[2].int() as u64) else {
                    return Ok(Val::I(0));
                };
                let kept = size.min(a[3].int() as usize);
                let bytes = self.mem.read(old, kept);
                let bytes = bytes.ok_or_else(|| self.freed_block("a `remap`", old))?;
                self.mem.write(p, &bytes).expect("a block of that size");
                self.free_block(old)?;
                Val::I(p.into())
            }
            RtFn::HeapFree => {
                self.free_block(a[0].addr())?;
                Val::U
            }
            RtFn::HeapCopy => {
                let (from, to, n) = (a[0].addr(), a[1].addr(), a[2].int() as usize);
                let bytes = self.mem.read(from, n);
                let bytes = bytes.ok_or_else(|| self.freed_block("a copy", from))?;
                if self.mem.write(to, &bytes).is_none() {
                    return Err(self.freed_block("a copy", to));
                }
                Val::U
            }
            RtFn::HeapBind => {
                self.heap_bind(a);
                Val::U
            }
            RtFn::HeapUnbind => {
                yan_rt::bound::yan_rt_heap_unbind();
                Val::U
            }
            RtFn::HeapHost => {
                yan_rt::bound::yan_rt_heap_host(a[0].int() as u64);
                Val::U
            }
            RtFn::AbortBind => {
                self.abort = Some((crate::heap::func(a[0]), a[1]));
                Val::U
            }
            RtFn::LazySlot => self.lazy_slot(a[0].int(), a[1].int())?,
            // The machine has one thread.
            RtFn::LazyWait => Val::U,
            // The machine finds what an item holds by reachability (`crate::lazy`).
            RtFn::LazyInit => {
                yan_rt::bound::lazy(a[0].int() as u64);
                Val::U
            }
            RtFn::ClosureAlloc => {
                let env = self.mem.alloc_zeroed(8 * (a[0].int() as usize + 1));
                self.closure_thunks.insert(env, (a[1].int(), a[2].int()));
                Val::I(i128::from(env))
            }
            RtFn::ClosureCopy => Val::I(i128::from(self.copy_env(a[0].addr())?)),
            RtFn::EnvFree => {
                self.free_env(a[0].addr())?;
                Val::U
            }
            // A `once` body took its captures (4.6): the block no longer drops or copies them.
            RtFn::EnvTake => {
                self.closure_thunks.remove(&a[0].addr());
                Val::U
            }
            RtFn::ListNew => {
                let of = self.stored(a[0], a[1])?;
                Val::I(i128::from(self.list_new(of)))
            }
            RtFn::ListFilled => {
                let of = self.stored(a[0], a[1])?;
                let l = Val::I(i128::from(self.list_new(of)));
                for _ in 0..a[2].int() {
                    self.list_push(l, a[0].int())?;
                }
                l
            }
            RtFn::ListStoreAs => {
                let images = self.list_words(a[0])?;
                self.list(a[0])?.of = self.stored(a[1], a[2])?;
                self.set_images(a[0], &images)?;
                Val::U
            }
            RtFn::ListReserve => {
                self.list(a[0])?;
                Val::B(self.list_reserve(a[0].addr(), a[1].int().max(0) as usize))
            }
            RtFn::ListPush => Val::I(i128::from(self.list_push(a[0], a[1].int())?)),
            RtFn::ListLen => Val::I(self.list(a[0])?.len as i128),
            RtFn::ListData => {
                let data = self.list(a[0])?.data;
                self.rooted(data)
            }
            RtFn::ListAt => self.element(a[0], a[1].int(), a[2].int())?,
            RtFn::ListFree => {
                let h = a[0].addr();
                if let Some(l) = self.lists.remove(&h) {
                    self.mem.free(l.data);
                }
                self.free_block(h)?;
                Val::U
            }
            RtFn::ListCopy => {
                let List { len, limit, .. } = *self.list(a[0])?;
                let (of, bytes) = self.elem_range(a[0], 0, len)?;
                let copy = self.list_of(of, len, &bytes);
                self.list(copy)?.limit = limit;
                copy
            }
            RtFn::ListRepeat => {
                let len = self.list(a[0])?.len;
                let (of, bytes) = self.elem_range(a[0], 0, len)?;
                let n = usize::try_from(a[1].int().max(0)).unwrap_or(usize::MAX);
                let fits = |x| yan_rt::heap::checked_size(x, n, isize::MAX as usize);
                let (Some(len), Some(_)) = (fits(len), fits(bytes.len())) else {
                    return Err(Stop::panic("alloc"));
                };
                self.list_of(of, len, &bytes.repeat(n))
            }
            RtFn::ListReverse => {
                let len = self.list(a[0])?.len;
                let (of, bytes) = self.elem_range(a[0], 0, len)?;
                let mut elems: Vec<&[Byte]> = bytes.chunks(of.size().max(1)).collect();
                elems.reverse();
                self.set_elems(a[0], len, &elems.concat())?;
                Val::U
            }
            RtFn::ListInsert => {
                let len = self.list(a[0])?.len;
                let (of, mut bytes) = self.elem_range(a[0], 0, len)?;
                let at = yan_rt::list::insert_at(a[1].int(), len) * of.size();
                bytes.splice(at..at, vec![Byte::Uninit; of.size()]);
                self.set_elems(a[0], len + 1, &bytes)?;
                Val::I(i128::from(self.list(a[0])?.data) + at as i128)
            }
            RtFn::ListRemove => {
                let len = self.list(a[0])?.len;
                let (of, mut bytes) = self.elem_range(a[0], 0, len)?;
                let at = a[1].int() as usize * of.size();
                bytes.drain(at..at + of.size());
                self.set_elems(a[0], len - 1, &bytes)?;
                Val::U
            }
            RtFn::ListSliceExact => {
                let n = self.list(a[0])?.len as i128;
                let (i, j) = (a[1].int(), a[2].int());
                if i < 0 || i > j || j > n {
                    let m = yan_rt::panic_text::slice(i, j, n);
                    return Err(Stop::panic_with("bounds", m));
                }
                let (of, bytes) = self.elem_range(a[0], i as usize, j as usize)?;
                self.list_of(of, (j - i) as usize, &bytes)
            }
            RtFn::DqLimit => {
                self.list(a[0])?.limit = a[1].int() as i64;
                Val::U
            }
            RtFn::DqMaxlen => Val::I(i128::from(self.list(a[0])?.limit)),
            RtFn::DqPush => {
                let (w, limit) = (self.list(a[0])?.of.stride(), self.list(a[0])?.limit);
                let mut data = self.list_words(a[0])?;
                let x = self.words(a[2].addr(), w)?;
                let evicted = yan_rt::dq::push(&mut data, w, limit, a[1].int() != 0, &x);
                self.set_images(a[0], &data)?;
                match evicted {
                    Some(e) => {
                        self.write_words(a[3].addr(), &e)?;
                        Val::I(1)
                    }
                    None => Val::I(0),
                }
            }
            RtFn::DqPop => {
                let w = self.list(a[0])?.of.stride();
                let mut data = self.list_words(a[0])?;
                match yan_rt::dq::pop(&mut data, w, a[1].int() != 0) {
                    Some(e) => {
                        self.set_images(a[0], &data)?;
                        self.write_words(a[2].addr(), &e)?;
                        Val::I(1)
                    }
                    None => Val::I(0),
                }
            }
            RtFn::DqExtend => {
                let (w, limit) = (self.list(a[0])?.of.stride(), self.list(a[0])?.limit);
                let mut data = self.list_words(a[0])?;
                let src = self.list_words(a[1])?;
                let out = yan_rt::dq::extend(&mut data, w, limit, &src);
                self.set_images(a[0], &data)?;
                let h = a[1].addr();
                if let Some(l) = self.lists.remove(&h) {
                    self.mem.free(l.data);
                }
                self.free_block(h)?;
                let of = self.list(a[0])?.of;
                self.new_list(of, &out)
            }
            RtFn::DqRotate => {
                let w = self.list(a[0])?.of.stride();
                let mut data = self.list_words(a[0])?;
                yan_rt::dq::rotate(&mut data, w, a[1].int() as i64);
                self.set_images(a[0], &data)?;
                Val::U
            }
            RtFn::DqTake => {
                let (of, data) = (self.list(a[0])?.of, self.list_words(a[0])?);
                self.set_images(a[0], &[])?;
                self.new_list(of, &data)
            }
            RtFn::DqContains => {
                let w = self.list(a[0])?.of.stride();
                let data = self.list_words(a[0])?;
                let x = self.words(a[2].addr(), w)?;
                let schema = self.str_of(a[1].addr())?;
                let layout = yan_rt::map::Layout::parse(&schema);
                let want = layout.encode(&x, &MemBlocks(self))?;
                let mut found = false;
                for e in data.chunks(w) {
                    found |= layout.encode(e, &MemBlocks(self))? == want;
                }
                Val::I(i128::from(found))
            }
            RtFn::DqSuffix => {
                let limit = self.list(a[0])?.limit;
                Val::I(i128::from(self.new_str(&yan_rt::dq::suffix(limit))))
            }
            RtFn::MapNew => {
                let schema = self.str_of(a[2].addr())?;
                let h = self.mem.alloc(8);
                let data = self.mem.alloc(0);
                let layout = yan_rt::map::Layout::parse(&schema);
                self.maps.insert(
                    h,
                    Map {
                        layout,
                        kw: a[0].int() as usize,
                        vw: a[1].int() as usize,
                        index: yan_rt::map::KeyIndex::default(),
                        data,
                    },
                );
                Val::I(i128::from(h))
            }
            RtFn::MapFind => {
                let enc = self.encode_key(a[0], a[1])?;
                let m = self.map(a[0])?;
                match m.index.find(&enc) {
                    Some(i) => {
                        Val::I(i128::from(m.data) + (8 * (m.kw + m.vw) * i + 8 * m.kw) as i128)
                    }
                    None => Val::I(0),
                }
            }
            RtFn::MapFindPart => {
                let b = self.bytes_ref(a[1])?;
                let part = yan_rt::bytes::slice(b, a[2].int() as i64, a[3].int() as i64);
                let key = self.new_bytes(part.expect("a part that is there").to_vec());
                let layout = self.map(a[0])?.layout.clone();
                let enc = layout.encode(&[key.addr()], &MemBlocks(self))?;
                self.bytes.remove(&key.addr());
                self.free_block(key.addr())?;
                let m = self.map(a[0])?;
                Val::I(m.index.find(&enc).map_or(0, |i| {
                    i128::from(m.data) + (8 * (m.kw + m.vw) * i + 8 * m.kw) as i128
                }))
            }
            RtFn::MapMissing | RtFn::SortedMissing => {
                let sorted = f == RtFn::SortedMissing;
                let enc = if sorted {
                    let layout = yan_rt::map::Layout::parse(&self.str_of(a[1].addr())?);
                    let w = self.words(a[0].addr(), layout.width())?;
                    layout.encode(&w, &MemBlocks(self))?
                } else {
                    self.encode_key(a[0], a[1])?
                };
                let ty = self.str_of(a[2].addr())?;
                let shown = self.str_of(a[3].addr())?;
                let key = yan_rt::panic_text::Side::decode(a[4].int() as i64, &shown);
                let m = yan_rt::panic_text::missing_key(key, sorted);
                let fields = yan_rt::abi::key_fields(yan_rt::keyhash::hash(&enc), &ty);
                return Err(Stop::panic_with("bounds", m).with_fields(&fields));
            }
            RtFn::AssertText => {
                use yan_rt::panic_text::Side;
                let sides = match (a[1].addr(), a[2].addr()) {
                    (0, _) | (_, 0) => None,
                    (l, r) => Some((self.str_of(l)?, self.str_of(r)?)),
                };
                let codes = a[3].int() as i64;
                let sides = sides
                    .as_ref()
                    .map(|(l, r)| [Side::decode(codes & 0xff, l), Side::decode(codes >> 8, r)]);
                let m = yan_rt::panic_text::assert(a[0].int(), sides);
                Val::I(i128::from(self.new_str(&m)))
            }
            RtFn::MapPush => {
                let enc = self.encode_key(a[0], a[1])?;
                let (kw, vw) = {
                    let m = self.map(a[0])?;
                    (m.kw, m.vw)
                };
                let key = self.mem.read(a[1].addr(), 8 * kw).unwrap_or_default();
                let mut slots = self.entries(a[0])?;
                slots.extend(key);
                slots.extend(vec![Byte::Init(0); 8 * vw]);
                let i = self
                    .map(a[0])?
                    .index
                    .push(enc)
                    .ok_or_else(duplicate_map_key)?;
                let data = self.set_entries(a[0], slots)?;
                Val::I(i128::from(data) + (8 * (kw + vw) * i + 8 * kw) as i128)
            }
            RtFn::MapRemove => {
                let enc = self.encode_key(a[0], a[1])?;
                let Some(i) = self.map(a[0])?.index.remove(&enc) else {
                    return Ok(Val::I(0));
                };
                let m = self.map(a[0])?;
                let stride = 8 * (m.kw + m.vw);
                // The index has already shrunk by one.
                let (data, n) = (m.data, m.index.len() + 1);
                let mut slots = self.mem.read(data, stride * n).unwrap_or_default();
                let gone: Vec<Byte> = slots.drain(i * stride..(i + 1) * stride).collect();
                self.mem.write(a[2].addr(), &gone);
                self.set_entries(a[0], slots)?;
                Val::I(1)
            }
            RtFn::MapLen => Val::I(self.map(a[0])?.index.len() as i128),
            RtFn::MapAt => {
                let m = self.map(a[0])?;
                if !(0..m.index.len() as i128).contains(&a[1].int()) {
                    return Err(Stop::Fault("map entry out of range".into()));
                }
                Val::I(i128::from(m.data) + 8 * (m.kw + m.vw) as i128 * a[1].int())
            }
            RtFn::MapCopy => {
                let slots = self.entries(a[0])?;
                let m = self.map(a[0])?;
                let (layout, kw, vw, index) = (m.layout.clone(), m.kw, m.vw, m.index.clone());
                let h = self.mem.alloc(8);
                let data = self.mem.alloc(slots.len());
                self.mem.write(data, &slots);
                self.maps.insert(
                    h,
                    Map {
                        layout,
                        kw,
                        vw,
                        index,
                        data,
                    },
                );
                Val::I(i128::from(h))
            }
            RtFn::MapFree => {
                let h = a[0].addr();
                if let Some(m) = self.maps.remove(&h) {
                    self.mem.free(m.data);
                }
                self.free_block(h)?;
                Val::U
            }
            RtFn::TimeOp => {
                let r =
                    yan_rt::timeabi::time_op(a[0].int() as i64, time(a[1], a[2]), time(a[3], a[4]))
                        .map_err(Stop::panic)?;
                self.scratch_words(&yan_rt::timeabi::time_words(r))
            }
            RtFn::WideOp => {
                let word = |v: Val| v.int() as i64;
                let r = yan_rt::wide::op(
                    a[0].int() as i64,
                    yan_rt::timeabi::join_u128(word(a[1]), word(a[2])),
                    yan_rt::timeabi::join_u128(word(a[3]), word(a[4])),
                )
                .map_err(|f| Stop::panic_with(f.kind, f.message))?;
                self.scratch_words(&yan_rt::wide::words(r))
            }
            RtFn::WideToF64 => Val::F(yan_rt::wide::to_f64(
                a[0].int() != 0,
                yan_rt::timeabi::join_u128(a[1].int() as i64, a[2].int() as i64),
            )),
            RtFn::WideTruncF64 => {
                let r = yan_rt::wide::trunc_f64(a[0].int() != 0, a[1].float())
                    .ok_or(Stop::panic(yan_rt::num::FLOAT_TO_INT))?;
                self.scratch_words(&yan_rt::wide::words(r))
            }
            RtFn::WideConv => {
                let r = yan_rt::wide::conv(
                    a[0].int() as i64,
                    yan_rt::timeabi::join_u128(a[1].int() as i64, a[2].int() as i64),
                )
                .map_err(|f| Stop::panic_with(f.kind, f.message))?;
                self.scratch_words(&yan_rt::wide::words(r))
            }
            RtFn::TimeF64 => Val::F(
                yan_rt::timeabi::time_f64(a[0].int() as i64, time(a[1], a[2]), time(a[3], a[4]))
                    .map_err(Stop::panic)?,
            ),
            RtFn::TimeShow => Val::I(i128::from(self.new_str(&yan_rt::timeabi::time_show(
                a[0].int() as i64,
                a[1].int() as i64,
                a[2].int() as i64,
            )))),
            RtFn::Civil => {
                let op = self.str_of(a[0].addr())?;
                if op == "cli.parse" {
                    return self.cli_parse(a[1], a[2], a[3]);
                }
                let words: Vec<i64> = a[1..].iter().map(|v| v.int() as i64).collect();
                let fault = std::cell::RefCell::new(None);
                let done = yan_rt::civil::run(&op, &words, &|w| {
                    self.str_of(w as u64).unwrap_or_else(|e| {
                        fault.borrow_mut().get_or_insert(e);
                        String::new()
                    })
                });
                if let Some(e) = fault.into_inner() {
                    return Err(e);
                }
                let (status, out) = yan_rt::civil::outcome(done, |s| self.new_str(s) as i64);
                self.civil_out = out;
                Val::I(i128::from(status))
            }
            RtFn::CivilOut => Val::I(i128::from(self.civil_out[a[0].int() as usize])),
            RtFn::CivilOutF => Val::F(f64::from_bits(self.civil_out[a[0].int() as usize] as u64)),
            RtFn::SimNew => {
                let plan = self.words(a[2].addr(), 8)?;
                let cuts = self.list_words(Val::I(i128::from(plan[7])))?;
                let cuts = cuts
                    .chunks(5)
                    .map(|c| {
                        let m = self.map(Val::I(i128::from(c[4])))?;
                        let (data, n) = (m.data, m.index.len());
                        Ok(([c[0], c[1], c[2], c[3]], self.words(data, n)?))
                    })
                    .collect::<Result<Vec<_>, Stop>>()?;
                let plan: [u64; 7] = plan[..7].try_into().expect("7 slots");
                let sim = yan_rt::cluster::sim_new(
                    a[0].int() as i64,
                    a[1].int() as i64,
                    &plan,
                    &cuts,
                    yan_rt::civil::mono_now(),
                )
                .map_err(|message| Stop::panic_with("contract", message))?;
                Val::I(i128::from(yan_rt::cluster::register(sim)))
            }
            RtFn::SimBegin => Val::I(i128::from(yan_rt::cluster::yan_rt_sim_begin(
                a[0].addr(),
                a[1].addr(),
            ))),
            RtFn::ClusterNodes => {
                let ids: Vec<u64> = yan_rt::cluster::node_names()
                    .iter()
                    .map(|n| self.new_str(n))
                    .collect();
                self.new_list(Stored::images(1), &ids)
            }
            RtFn::ClusterSelfNode => {
                let n = yan_rt::cluster::self_node_name().ok_or_else(|| {
                    Stop::Unsupported("`cluster.self_node()` outside `with cluster`".into())
                })?;
                Val::I(i128::from(self.new_str(&n)))
            }
            RtFn::ClusterPlace => {
                let node = self.str_of(a[0].addr())?;
                if !yan_rt::cluster::place(&node) {
                    return Err(Stop::panic("contract.cluster_node"));
                }
                Val::U
            }
            RtFn::ClusterLeave => {
                yan_rt::cluster::yan_rt_cluster_leave();
                Val::U
            }
            RtFn::ClusterReach => {
                yan_rt::cluster::yan_rt_cluster_reach(a[0].addr());
                Val::U
            }
            RtFn::ClusterFaultSend => {
                yan_rt::cluster::yan_rt_cluster_fault_send(a[0].addr());
                Val::U
            }
            RtFn::ClusterSendMismatch => {
                yan_rt::cluster::yan_rt_cluster_send_mismatch(a[0].int() as u64);
                Val::U
            }
            RtFn::ClusterAdmit => {
                yan_rt::cluster::yan_rt_cluster_admit(a[0].int() as u64);
                Val::U
            }
            RtFn::ClusterArrive => Val::I(i128::from(yan_rt::cluster::yan_rt_cluster_arrive(
                a[0].int() as u64,
            ))),
            RtFn::ClusterReplied => Val::B(yan_rt::cluster::yan_rt_cluster_replied() != 0),
            RtFn::ClusterMonitor => {
                let ch = a[1].addr();
                self.channel(ch)?;
                let id = a[2].addr();
                yan_rt::chan::check(ch, Some(true), Some(yan_rt::chan::Layout { id, words: 2 }))
                    .map_err(channel_fault)?;
                self.channels.remove(&ch);
                yan_rt::cluster::yan_rt_cluster_monitor(a[0].addr(), ch, id);
                Val::U
            }
            RtFn::ClusterGroup => {
                let (name, ty) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
                match yan_rt::cluster::group(&name, &ty) {
                    Ok(g) => Val::I(i128::from(g)),
                    Err(msg) => return Err(Stop::panic_with("contract", msg)),
                }
            }
            RtFn::GroupJoin => {
                yan_rt::cluster::yan_rt_group_join(a[0].addr(), a[1].addr());
                Val::U
            }
            RtFn::GroupLeave => {
                yan_rt::cluster::yan_rt_group_leave(a[0].addr(), a[1].addr());
                Val::U
            }
            RtFn::GroupMembers => {
                let ms = yan_rt::cluster::group_members(a[0].addr());
                self.new_list(Stored::images(1), &ms)
            }
            RtFn::SimCheck => {
                let (trace, machines) = (self.list_words(a[1])?, self.list_words(a[2])?);
                let mut texts = Vec::new();
                let mut text = |m: &Self, w: u64| -> Result<usize, Stop> {
                    texts.push(m.str_of(w)?);
                    Ok(texts.len() - 1)
                };
                let steps = trace
                    .chunks(2)
                    .map(|s| Ok([text(self, s[0])?, text(self, s[1])?]))
                    .collect::<Result<Vec<_>, Stop>>()?;
                let mut ms = Vec::new();
                for m in machines.chunks(3) {
                    let edges = self.list_words(Val::I(i128::from(m[2])))?;
                    let es = edges
                        .chunks(3)
                        .map(|e| Ok([text(self, e[0])?, text(self, e[1])?, text(self, e[2])?]))
                        .collect::<Result<Vec<_>, Stop>>()?;
                    ms.push((text(self, m[0])?, text(self, m[1])?, es));
                }
                let t = |k: usize| texts[k].as_str();
                let trace: Vec<[&str; 2]> = steps.iter().map(|s| [t(s[0]), t(s[1])]).collect();
                let machines: Vec<yan_rt::cluster::TraceMachine> = ms
                    .iter()
                    .map(|(a, s, es)| {
                        (
                            t(*a),
                            t(*s),
                            es.iter().map(|e| [t(e[0]), t(e[1]), t(e[2])]).collect(),
                        )
                    })
                    .collect();
                let (tag, at, parts) = yan_rt::cluster::check_trace(&trace, &machines);
                let parts = parts.map(str::to_owned);
                let verdict = if tag == 0 {
                    [0; 5]
                } else {
                    let [actor, event, state] = parts.map(|p| self.new_str(&p));
                    [1, at, actor, event, state]
                };
                self.write_words(a[0].addr(), &verdict)?;
                Val::U
            }
            RtFn::WireRoundtrip => {
                let sc = yan_rt::wireslots::schemas(&self.str_of(a[2].addr())?);
                let capacity = a[4].int() as usize;
                if capacity != yan_rt::wireslots::root_width(&sc) {
                    return Err(Stop::panic_with(
                        "wire",
                        "Wire schema does not match the value layout".into(),
                    ));
                }
                let w = self.words(a[1].addr(), capacity)?;
                let (slots, why) = yan_rt::wireslots::roundtrip_in(&MemBlocks(self), &sc, &w)?;
                if let Some(why) = why.as_ref().filter(|_| a[3].int() != 0) {
                    let m = yan_rt::panic_text::wire_start(format!("{why:?}"));
                    return Err(Stop::panic_with("wire", m));
                }
                let out = self.materialize(slots)?;
                self.write_words(a[0].addr(), &out)?;
                Val::I(i128::from(why.is_some()))
            }
            RtFn::JsonParse => {
                let (src, schema) = (self.str_of(a[1].addr())?, self.str_of(a[2].addr())?);
                let out = self.materialize(yan_rt::jsonslots::parse(&src, &schema))?;
                self.write_words(a[0].addr(), &out)?;
                Val::U
            }
            RtFn::JsonDump => {
                let schema = self.str_of(a[1].addr())?;
                let w = self.words(a[0].addr(), yan_rt::jsonslots::root_width(&schema))?;
                let Some(text) = yan_rt::jsonslots::dump_in(&MemBlocks(self), &w, &schema)? else {
                    return Err(Stop::panic("value"));
                };
                Val::I(i128::from(self.new_str(&text)))
            }
            RtFn::JsonParseValue => {
                let src = self.str_of(a[1].addr())?;
                let depth = usize::try_from(a[2].int()).unwrap_or(0);
                let slots = if a[3].int() == 0 {
                    yan_rt::jsonslots::parse_value(&src, depth)
                } else {
                    yan_rt::jsonslots::parse_float(&src, depth)
                };
                let out = self.materialize(slots)?;
                self.write_words(a[0].addr(), &out)?;
                Val::U
            }
            RtFn::JsonDumpValue => {
                let w = self.words(a[0].addr(), yan_rt::jsonslots::VALUE_WIDTH)?;
                let indent = (a[1].int() == 0).then(|| usize::try_from(a[2].int()).unwrap_or(0));
                let text = yan_rt::jsonslots::dump_value_in(&MemBlocks(self), &w, indent)?
                    .map_err(|e| match e {
                        yan_rt::json::DumpError::NonFinite => Stop::panic("value"),
                        yan_rt::json::DumpError::Limit => Stop::panic("alloc"),
                    })?;
                Val::I(i128::from(self.new_str(&text)))
            }
            RtFn::JsonPosition => {
                let (src, path) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
                let (line, col) = yan_rt::json::position(&src, &path);
                Val::I(if a[2].int() == 0 { line } else { col } as i128)
            }
            RtFn::JsonErrorShow => {
                let w = self.words(a[0].addr(), 14)?;
                let text = yan_rt::jsonslots::show_error_in(&MemBlocks(self), &w)?;
                Val::I(i128::from(self.new_str(&text)))
            }
            RtFn::RegexCheck => {
                let p = self.str_of(a[0].addr())?;
                Val::I(match yan_rt::regex::build(&p) {
                    Ok(_) => 0,
                    Err(reason) => i128::from(self.new_str(&reason)),
                })
            }
            RtFn::RegexNoGroup => {
                let name = self.str_of(a[0].addr())?;
                let m = yan_rt::panic_text::no_group(&name);
                return Err(Stop::panic_with("bounds", m));
            }
            RtFn::RegexEscape => {
                let s = self.str_of(a[0].addr())?;
                Val::I(i128::from(self.new_str(&yan_rt::regex::escape(&s))))
            }
            RtFn::RegexSub => {
                let (p, repl, s) = (
                    self.str_of(a[0].addr())?,
                    self.str_of(a[1].addr())?,
                    self.str_of(a[2].addr())?,
                );
                let r = yan_rt::regex::sub(
                    &yan_rt::regex::compiled(&p, yan_rt::regex::Anchor::None),
                    &repl,
                    &s,
                );
                Val::I(i128::from(self.new_str(&r)))
            }
            RtFn::RegexSplit => {
                let (p, s) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
                let l = yan_rt::regexabi::split_slots(&p, &s);
                Val::I(i128::from(self.materialize(vec![l])?[0]))
            }
            RtFn::RegexGroupCount => {
                let p = self.str_of(a[0].addr())?;
                let re = yan_rt::regex::compiled(&p, yan_rt::regex::Anchor::None);
                Val::I(yan_rt::regex::groups(&re) as i128)
            }
            RtFn::RegexFindAll => {
                let (p, s) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
                let l = yan_rt::regexabi::find_all_slots(&p, &s);
                Val::I(i128::from(self.materialize(vec![l])?[0]))
            }
            RtFn::RegexFind => {
                let (p, s) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
                match yan_rt::regexabi::find_slots(&p, &s, a[2].int() as i64) {
                    Some(slots) => {
                        let out = self.materialize(slots)?;
                        self.write_words(a[3].addr(), &out)?;
                        Val::I(1)
                    }
                    None => Val::I(0),
                }
            }
            RtFn::ZoneLookup => {
                let id = self.str_of(a[0].addr())?;
                Val::I(i128::from(yan_rt::envhandler::intern(&id).unwrap_or(0)))
            }
            RtFn::ZoneId => {
                let id = yan_rt::envhandler::zone_id(a[0].int() as i64);
                Val::I(i128::from(self.new_str(&id)))
            }
            RtFn::EnvFake => {
                let args = self.strs(a[0])?;
                let vars = self
                    .map_words(a[1])?
                    .chunks(2)
                    .map(|e| Ok((self.str_of(e[0])?, self.str_of(e[1])?)))
                    .collect::<Result<_, Stop>>()?;
                Val::I(i128::from(yan_rt::envhandler::fake(
                    args,
                    vars,
                    a[2].int() as i64,
                )))
            }
            RtFn::EnvOnly => {
                let vars = self.strs(a[1])?;
                Val::I(i128::from(yan_rt::envhandler::only(
                    a[0].int() as u64,
                    vars,
                )))
            }
            RtFn::EnvArgs => {
                let ws: Vec<u64> = yan_rt::envhandler::args(a[0].int() as u64)
                    .iter()
                    .map(|s| self.new_str(s))
                    .collect();
                self.new_list(Stored::images(1), &ws)
            }
            RtFn::EnvVar => {
                let name = self.str_of(a[1].addr())?;
                Val::I(match yan_rt::envhandler::var(a[0].int() as u64, &name) {
                    Some(v) => i128::from(self.new_str(&v)),
                    None => 0,
                })
            }
            RtFn::EnvVars => {
                let entries = yan_rt::envhandler::vars(a[0].int() as u64)
                    .into_iter()
                    .map(|(k, v)| (vec![Slot::Str(k)], vec![Slot::Str(v)]))
                    .collect();
                let m = Slot::Map {
                    schema: "s".into(),
                    kw: 1,
                    vw: 1,
                    entries,
                };
                Val::I(i128::from(self.materialize(vec![m])?[0]))
            }
            RtFn::EnvZone => Val::I(i128::from(yan_rt::envhandler::zone(a[0].int() as u64))),
            RtFn::ActorSpawn => {
                let state = self.words(a[0].addr(), a[1].int() as usize)?;
                let start = [a[5].addr(), a[6].addr(), a[7].addr()];
                let id = yan_rt::actor::spawn(
                    &state,
                    a[2].int() as i64,
                    a[3].addr(),
                    a[4].addr(),
                    start,
                    a[8].addr(),
                )
                .map_err(Stop::panic)?;
                self.race.borrow_mut().actor_spawn(id as u64);
                Val::I(i128::from(id))
            }
            RtFn::ActorTake => {
                let (status, state) = yan_rt::actor::take(a[0].addr(), a[2].truth());
                let status = actor_unblocked(status, false)?;
                self.write_words(a[1].addr(), &state)?;
                Val::I(i128::from(status))
            }
            RtFn::ActorRetake => {
                let (status, state) = yan_rt::actor::retake(a[0].addr(), a[1].addr(), a[3].truth());
                let status = actor_unblocked(status, false)?;
                self.write_words(a[2].addr(), &state)?;
                Val::I(i128::from(status))
            }
            RtFn::ActorPut => {
                let state = self.state_words(a[0].addr(), a[1].addr())?;
                yan_rt::actor::put(a[0].addr(), &state);
                Val::U
            }
            RtFn::ActorLend => {
                let state = self.state_words(a[0].addr(), a[1].addr())?;
                Val::I(i128::from(yan_rt::actor::lend(a[0].addr(), &state)))
            }
            RtFn::ActorGive => {
                let state = self.state_words(a[0].addr(), a[1].addr())?;
                Val::I(i128::from(yan_rt::actor::give(a[0].addr(), &state)))
            }
            RtFn::ActorRestarted => {
                let state = self.state_words(a[0].addr(), a[1].addr())?;
                yan_rt::actor::restarted(a[0].addr(), &state);
                Val::U
            }
            RtFn::ActorSend => {
                let m = [
                    a[1].addr(),
                    a[2].addr(),
                    a[3].addr(),
                    a[4].addr(),
                    a[5].addr(),
                ];
                let status = yan_rt::actor::send(a[0].addr(), m, a[6].truth());
                let status = actor_unblocked(status, true)?;
                if status == 0 {
                    self.race.borrow_mut().actor_send(a[0].addr(), a[4].addr());
                }
                Val::I(i128::from(status))
            }
            RtFn::ActorArg => {
                // Slot 0 opens a message: its actor's thread runs it until `ActorRan`. A restart has
                // no `ActorRan` and keeps the current thread.
                if a[0].addr() == 0
                    && let (actor, Some(key)) = yan_rt::actor::work_target()
                {
                    self.race.borrow_mut().actor_begin(actor, Some(key));
                }
                Val::I(i128::from(yan_rt::actor::yan_rt_actor_arg(a[0].addr())))
            }
            RtFn::ActorRan => {
                self.race.borrow_mut().actor_end();
                yan_rt::actor::yan_rt_actor_ran();
                Val::U
            }
            RtFn::ActorIdle => Val::B(yan_rt::actor::yan_rt_actor_idle() != 0),
            RtFn::ActorRestartNext => Val::B(yan_rt::actor::yan_rt_actor_restart_next() != 0),
            RtFn::ActorCrash => {
                let error = self.str_of(a[1].addr())?;
                yan_rt::actor::crashed(a[0].addr(), error)
                    .map_err(|msg| Stop::panic_with("supervisor", msg))?;
                Val::U
            }
            RtFn::ActorReason => {
                Val::I(i128::from(yan_rt::actor::yan_rt_actor_reason(a[0].addr())))
            }
            RtFn::ActorReasonText => Val::I(i128::from(
                self.new_str(&yan_rt::actor::reason_text(a[0].addr())),
            )),
            RtFn::SupBegin => Val::I(i128::from(yan_rt::actor::yan_rt_sup_begin(
                a[0].addr(),
                a[1].addr(),
                a[2].int() as i64,
                a[3].int() as i64,
            ))),
            RtFn::SupEnd => {
                yan_rt::actor::yan_rt_sup_end();
                Val::U
            }
            RtFn::SupEndTo => {
                yan_rt::actor::yan_rt_sup_end_to(a[0].addr());
                Val::U
            }
            RtFn::DeadlineBegin => Val::I(i128::from(yan_rt::deadline::yan_rt_deadline_begin(
                a[0].addr(),
                a[1].int() as i64,
                a[2].int() as i64,
            ))),
            RtFn::ShieldBegin => Val::I(i128::from(yan_rt::deadline::yan_rt_shield_begin(
                a[0].addr(),
                a[1].int() as i64,
                a[2].int() as i64,
            ))),
            RtFn::ShieldHit => Val::I(i128::from(yan_rt::deadline::yan_rt_shield_hit())),
            RtFn::DeadlineEnd => {
                yan_rt::deadline::yan_rt_deadline_end();
                Val::U
            }
            RtFn::DeadlineEndTo => {
                yan_rt::deadline::yan_rt_deadline_end_to(a[0].addr());
                Val::U
            }
            RtFn::ScopeCurrent => Val::I(i128::from(yan_rt::scope::yan_rt_scope_current())),
            RtFn::ScopeDrain => {
                yan_rt::scope::yan_rt_scope_drain(
                    a[0].addr(),
                    a[1].int() as i64,
                    a[2].int() as i64,
                );
                Val::U
            }
            RtFn::ScopeDraining => Val::I(i128::from(yan_rt::scope::yan_rt_scope_draining(
                a[0].addr(),
            ))),
            RtFn::ParBegin => {
                let n = a[0].addr();
                let h = sched::yan_rt_par_begin(n, a[1].addr());
                self.race.borrow_mut().block_begin(h, n as usize);
                self.blocks.push((h, self.calls));
                Val::I(i128::from(h))
            }
            RtFn::ParNext => {
                // Each task writes through a hold context of its own (9.2, R1515).
                let (i, held) = sched::next_with(a[0].addr(), &mut self.holds);
                self.write_held(held)?;
                self.race.borrow_mut().block_switch(a[0].addr(), i as usize);
                Val::I(i128::from(i))
            }
            RtFn::ParTaskEnd => {
                sched::yan_rt_par_task_end(a[0].addr());
                Val::U
            }
            RtFn::ParExitKind => {
                sched::yan_rt_par_exit_kind(a[0].addr());
                Val::U
            }
            RtFn::ParCancel => Val::I(i128::from(sched::yan_rt_par_cancel(a[0].addr()))),
            RtFn::ParEnd => {
                sched::yan_rt_par_end(a[0].addr());
                self.blocks.retain(|b| b.0 != a[0].addr());
                self.race.borrow_mut().block_end(a[0].addr());
                Val::U
            }
            // The machine keeps arms inline, in source order, and holds what they write.
            RtFn::PoolBegin => Val::I(0),
            RtFn::HoldBegin => {
                self.holds.begin(self.calls);
                Val::U
            }
            RtFn::HoldEnd => {
                let held = self.holds.end();
                self.write_held(held)?;
                Val::U
            }
            RtFn::FreesAtExit => Val::I(1),
            RtFn::PoolRun | RtFn::PoolWait | RtFn::PoolFlag | RtFn::PoolStop => {
                unreachable!("`PoolBegin` is 0 in the machine")
            }
            RtFn::SimPct => {
                sched::sim_pct(a[0].int() as i64, a[1].int() as i64, a[2].int() as i64)
                    .map_err(|message| Stop::panic_with("contract", message))?;
                Val::U
            }
            RtFn::ChanNew => {
                let layout = channel_layout(a[1], a[2])?;
                let ch = yan_rt::chan::yan_rt_chan_new(
                    a[0].int() as u64,
                    layout.words as u64,
                    layout.id,
                );
                self.channels.insert(ch);
                self.channels.insert(ch | yan_rt::chan::SENDER);
                self.race.borrow_mut().chan_new(ch, a[0].int() as u64);
                Val::I(i128::from(ch))
            }
            RtFn::ChanSend | RtFn::ChanTrySend => {
                let ch = a[0].addr();
                let buf = a[1].addr();
                let layout = channel_layout(a[2], a[3])?;
                let channel = self.channel(ch)?;
                yan_rt::chan::check(ch, Some(true), Some(layout)).map_err(channel_fault)?;
                self.channel_buffer(buf, layout.words)?;
                let v = if layout.words == 0 {
                    Vec::new()
                } else {
                    self.words(buf, layout.words)?
                };
                let status =
                    yan_rt::chan::send(ch, &v, layout, a[4].int() != 0, f == RtFn::ChanTrySend)
                        .map_err(channel_fault)?;
                let status = unblocked(status)?;
                if status == 0 {
                    self.race.borrow_mut().chan_send(channel);
                }
                Val::I(i128::from(status))
            }
            RtFn::ChanRecv | RtFn::ChanTryRecv => {
                let ch = a[0].addr();
                let layout = channel_layout(a[2], a[3])?;
                let channel = self.channel(ch)?;
                yan_rt::chan::check(ch, Some(false), Some(layout)).map_err(channel_fault)?;
                self.channel_buffer(a[1].addr(), layout.words)?;
                let (status, v) =
                    yan_rt::chan::recv(ch, layout, a[4].int() != 0, f == RtFn::ChanTryRecv)
                        .map_err(channel_fault)?;
                let status = unblocked(status)?;
                self.write_words(a[1].addr(), &v)?;
                if status == 0 || status == yan_rt::chan::CLOSED {
                    self.race.borrow_mut().chan_recv(channel, status != 0);
                } else if status == yan_rt::chan::BLOCKED {
                    self.race.borrow_mut().chan_recv_park(channel);
                }
                Val::I(i128::from(status))
            }
            RtFn::FutexWait => {
                let (p, in_task) = (a[0].addr(), a[3].int() != 0);
                let equal = self.wait_word(p, a[1].int() as u64)?;
                self.atomic_raced(
                    (p, 4),
                    (Kind::Read, MemOrder::from_code(a[2].int()), false),
                    0,
                    None,
                )?;
                let status = unblocked(yan_rt::futex::wait(p as usize, equal, in_task))?;
                Val::I(i128::from(status))
            }
            // The explorer runs native code, so a task of the machine never yields for it.
            RtFn::Explore => Val::I(0),
            RtFn::FutexNotify => {
                self.check_futex_word(a[0].addr(), "notify")?;
                yan_rt::futex::notify(a[0].addr() as usize, a[1].int() as u64 as usize);
                Val::U
            }
            RtFn::SelectWait => {
                let (keys, at) = (self.list_words(a[0])?, self.list_words(a[1])?);
                for &key in keys.iter().filter(|&&key| (key as i64) >= 0) {
                    self.channel(key & !3)?;
                }
                self.channel_buffer(a[2].addr(), 1)?;
                let (status, arm) = yan_rt::chan::select_wait(&keys, &at, a[3].int() != 0)
                    .map_err(channel_fault)?;
                let status = unblocked(status)?;
                // It waits on the first arm that receives, as the runtime parks it.
                let waits = keys
                    .iter()
                    .map(|&k| k as i64)
                    .find(|&k| k >= 0 && k & 3 != 1)
                    .map(|k| self.channel((k & !3) as u64))
                    .transpose()?;
                if let Some(ch) = waits {
                    let mut race = self.race.borrow_mut();
                    if status == yan_rt::chan::BLOCKED {
                        race.chan_recv_park(ch);
                    } else {
                        race.chan_unpark(ch);
                    }
                }
                if status == 0 {
                    self.write_words(a[2].addr(), &[arm])?;
                    // A close arm observes the close without a receive, so it acquires here.
                    let key = keys[arm as usize] as i64;
                    if key >= 0 && key & 3 == 3 {
                        let channel = self.channel((key & !3) as u64)?;
                        self.race.borrow_mut().chan_recv(channel, true);
                    }
                }
                Val::I(i128::from(status))
            }
            RtFn::ChanDrain => {
                let ch = a[0].addr();
                let sender = a[4].int() != 0;
                if ch == 0 && sender {
                    return Ok(Val::I(0));
                }
                let layout = channel_layout(a[2], a[3])?;
                self.channel(ch)?;
                yan_rt::chan::check(ch, Some(sender), Some(layout)).map_err(channel_fault)?;
                self.channel_buffer(a[1].addr(), layout.words)?;
                match yan_rt::chan::drain(ch, layout, sender).map_err(channel_fault)? {
                    Some(v) => {
                        self.write_words(a[1].addr(), &v)?;
                        Val::I(1)
                    }
                    None => Val::I(0),
                }
            }
            RtFn::ChanDrop | RtFn::ChanDropSender | RtFn::ChanClone | RtFn::ChanCloneSender => {
                let ch = a[0].addr();
                let sender = matches!(f, RtFn::ChanDropSender | RtFn::ChanCloneSender);
                let clone = matches!(f, RtFn::ChanClone | RtFn::ChanCloneSender);
                if ch == 0 && sender {
                    return Ok(if clone { Val::I(0) } else { Val::U });
                }
                let channel = self.channel(ch)?;
                let layout = a[1].addr();
                if clone {
                    let copy =
                        yan_rt::chan::clone_end(ch, sender, layout).map_err(channel_fault)?;
                    self.channels.insert(copy);
                    Val::I(i128::from(copy))
                } else {
                    yan_rt::chan::drop_end(ch, sender, Some(layout)).map_err(channel_fault)?;
                    self.channels.remove(&ch);
                    if sender {
                        self.race.borrow_mut().chan_sender_dropped(channel);
                    }
                    Val::U
                }
            }
            RtFn::FfiCall | RtFn::FfiCallF64 if self.host.is_some() => self.host_call(f, a)?,
            RtFn::FfiCallRecord if self.host.is_some() => self.host_call_record(a)?,
            RtFn::FfiCallRecord => {
                return unsupported(
                    "an extern call with a record by value, variable arguments or arguments on the stack in \
                     the machine",
                );
            }
            RtFn::FfiCode if self.host.is_some() => Val::I(yan_rt::ffi::last_code().into()),
            RtFn::FfiCall | RtFn::FfiCallF64 => {
                use yan_rt::ffi::{CLEAR, LAST_ERROR, SAVE};
                if a[2].int() as i64 & (SAVE | CLEAR | LAST_ERROR) != 0 {
                    return unsupported(
                        "an extern call that reads the error slot (RFC 0135) in the machine",
                    );
                }
                if a[2].int() as i64 & yan_rt::ffi::READ != 0 {
                    return unsupported("a read of an extern static in the machine");
                }
                let link = self.str_of(a[0].addr())?;
                let sym = self.str_of(a[1].addr())?;
                let mut ints = [0i64; yan_rt::ffi::INTS];
                for (d, v) in ints.iter_mut().zip(&a[3..]) {
                    *d = v.int() as i64;
                }
                let mut floats = [0f64; yan_rt::ffi::FLOATS];
                for (d, v) in floats.iter_mut().zip(&a[3 + yan_rt::ffi::INTS..]) {
                    *d = v.float();
                }
                let r = if f == RtFn::FfiCall {
                    crate::ffi::call(&link, &sym, a[2].int() as u8, &ints, &floats)
                        .map(|v| Val::I(i128::from(v)))
                } else {
                    crate::ffi::call_f64(&link, &sym, &ints, &floats).map(Val::F)
                };
                match r {
                    Ok(v) => v,
                    Err(m) => return unsupported(m),
                }
            }
            RtFn::PropChoice => {
                let (kind, bound) = (a[0].int() as u64, a[1].int() as u64);
                // A step of the drawing, which the interpreter charges at the choice (`budget`).
                if kind == yan_core::arbitrary::kind::STEP && self.case.is_some() {
                    self.charge()?;
                }
                match self.case.as_deref_mut() {
                    Some(c) => Val::I(i128::from(c.choice(kind, bound)?)),
                    None => return unsupported("`prop_choice` outside a property test case"),
                }
            }
            RtFn::PropTarget => match self.case.as_deref_mut() {
                Some(c) => {
                    c.target(a[0].float())?;
                    Val::U
                }
                None => return unsupported("`target` bound to no property test case"),
            },
            RtFn::PropAssume => match self.case.as_deref_mut() {
                Some(c) => {
                    c.assume(a[0].truth())?;
                    Val::U
                }
                None => return unsupported("`assume` bound to no property test case"),
            },
            other => return unsupported(format!("runtime function {other:?} in the machine")),
        })
    }
}

impl yan_rt::wireslots::Heap for MemBlocks<'_, '_> {
    type Err = Stop;

    fn text(&self, block: u64) -> Result<String, Stop> {
        self.0.str_of(block)
    }

    fn list(&self, block: u64) -> Result<Vec<u64>, Stop> {
        let l = self
            .0
            .lists
            .get(&block)
            .ok_or_else(|| self.0.no_block("List", block))?;
        self.0.images(l)
    }

    fn map(&self, block: u64) -> Result<Vec<u64>, Stop> {
        let m = self
            .0
            .maps
            .get(&block)
            .ok_or_else(|| self.0.no_block("Map", block))?;
        self.0.words(m.data, (m.kw + m.vw) * m.index.len())
    }
}

impl yan_rt::map::Blocks for MemBlocks<'_, '_> {
    type Err = Stop;

    fn text(&self, block: u64) -> Result<std::borrow::Cow<'_, str>, Stop> {
        self.0.str_of(block).map(Into::into)
    }

    fn bytes(&self, block: u64) -> Result<std::borrow::Cow<'_, [u8]>, Stop> {
        self.0
            .bytes_ref(Val::I(i128::from(block)))
            .map(|b| b.as_slice().into())
    }
}

/// `cli.parse`'s result blocks on the machine heap.
struct MachineBlocks<'a, 'b> {
    m: &'a mut Machine<'b>,
}

impl yan_rt::civil::Blocks for MachineBlocks<'_, '_> {
    fn str(&mut self, s: &str) -> i64 {
        self.m.new_str(s) as i64
    }
    fn path(&mut self, s: &str) -> i64 {
        self.m.new_str(&yan_rt::path::Parsed::new(false, s).text()) as i64
    }
    fn list(&mut self, of: Stored, elems: &[Vec<i64>]) -> i64 {
        let images: Vec<u64> = elems.iter().flatten().map(|&x| x as u64).collect();
        self.m.new_list(of, &images).addr() as i64
    }
}

fn channel_fault(err: yan_rt::chan::Error) -> Stop {
    Stop::Fault(format!("invalid channel operation: {err:?}"))
}

/// A wait's status, or the panic of a status that ends the run, as the interpreter raises it:
/// `deadlock` when nothing can end the wait, `shutdown` past a drain's cancel grace. The runtime
/// leaves the panic to this caller, so it is the test's verdict and the run goes on (#4225,
/// #4232).
fn unblocked(status: u64) -> Result<u64, Stop> {
    match yan_rt::chan::ending(status) {
        Some(key) => Err(Stop::panic(key)),
        None => Ok(status),
    }
}

/// [`unblocked`] for a handler call or, with `send`, a send: a wait on a busy actor that can
/// neither park nor time out is not supported, as in the interpreter (#4232).
fn actor_unblocked(status: u64, send: bool) -> Result<u64, Stop> {
    if status == yan_rt::actor::BUSY {
        return Err(Stop::Unsupported(yan_rt::actor::busy(send)));
    }
    unblocked(status)
}

fn channel_layout(words: Val, id: Val) -> Result<yan_rt::chan::Layout, Stop> {
    let words = usize::try_from(words.int())
        .ok()
        .filter(|&n| n <= isize::MAX as usize / 8)
        .ok_or_else(|| channel_fault(yan_rt::chan::Error::InvalidBuffer))?;
    Ok(yan_rt::chan::Layout {
        id: id.addr(),
        words,
    })
}

/// A byte inside a UTF-8 char, not at its start.
fn is_continuation(b: u8) -> bool {
    b & 0xC0 == 0x80
}

fn invalid_rand(e: yan_rt::rand::InvalidHandler) -> Stop {
    Stop::panic_with("value", e.to_string())
}

fn duplicate_map_key() -> Stop {
    Stop::panic_with("value", "duplicate map key".into())
}

#[cfg(test)]
mod channel_tests {
    use super::*;

    const ID: Val = Val::I(9);
    const ONE: Val = Val::I(1);
    const ZERO: Val = Val::I(0);
    const SENDER: u64 = yan_rt::chan::SENDER;

    fn program() -> yan_mir::Program {
        yan_mir::Program {
            funcs: Vec::new(),
            main: Some(0),
            exports: Vec::new(),
            strings: Vec::new(),
        }
    }

    #[test]
    fn receive_checks_machine_handle_and_buffer_before_consuming() {
        let p = program();
        let mut m = Machine::new(&p, false, 0, None);
        let rx = m.rt_call(RtFn::ChanNew, &[ONE, ONE, ID]).unwrap();
        let tx = Val::I(i128::from(rx.addr() | SENDER));
        let buf = m.mem.alloc(8);
        let at = Val::I(i128::from(buf));
        m.write_words(buf, &[42]).unwrap();
        m.rt_call(RtFn::ChanSend, &[tx, at, ONE, ID, ZERO]).unwrap();
        let outsider = yan_rt::chan::yan_rt_chan_new(1, 1, ID.addr());
        assert!(matches!(
            m.rt_call(
                RtFn::ChanTryRecv,
                &[Val::I(i128::from(outsider)), at, ONE, ID, ZERO]
            ),
            Err(Stop::Fault(_))
        ));
        assert!(matches!(
            m.rt_call(RtFn::ChanRecv, &[rx, ZERO, ONE, ID, ZERO]),
            Err(Stop::Fault(_))
        ));
        assert_eq!(
            m.rt_call(RtFn::ChanRecv, &[rx, at, ONE, ID, ZERO])
                .unwrap()
                .int(),
            0
        );
        assert_eq!(m.words(buf, 1).unwrap(), [42]);
        m.rt_call(RtFn::ChanDropSender, &[tx, ID]).unwrap();
        m.rt_call(RtFn::ChanDrop, &[rx, ID]).unwrap();
        yan_rt::chan::yan_rt_chan_drop_sender(outsider | SENDER, ID.addr());
        yan_rt::chan::yan_rt_chan_drop(outsider, ID.addr());
    }

    #[test]
    fn endpoint_operations_reject_wrong_kind_and_stale_generation() {
        let p = program();
        let mut m = Machine::new(&p, false, 0, None);
        let rx = m.rt_call(RtFn::ChanNew, &[ONE, ONE, ID]).unwrap();
        let tx = Val::I(i128::from(rx.addr() | SENDER));
        assert!(matches!(
            m.rt_call(RtFn::ChanDropSender, &[rx, ID]),
            Err(Stop::Fault(_))
        ));
        let copy = m.rt_call(RtFn::ChanCloneSender, &[tx, ID]).unwrap();
        m.rt_call(RtFn::ChanDropSender, &[tx, ID]).unwrap();
        assert!(matches!(
            m.rt_call(RtFn::ChanCloneSender, &[tx, ID]),
            Err(Stop::Fault(_))
        ));
        m.rt_call(RtFn::ChanDropSender, &[copy, ID]).unwrap();
        m.rt_call(RtFn::ChanDrop, &[rx, ID]).unwrap();
        let next = m.rt_call(RtFn::ChanNew, &[ONE, ONE, ID]).unwrap();
        assert!(matches!(
            m.rt_call(RtFn::ChanClone, &[rx, ID]),
            Err(Stop::Fault(_))
        ));
        m.rt_call(
            RtFn::ChanDropSender,
            &[Val::I(i128::from(next.addr() | SENDER)), ID],
        )
        .unwrap();
        m.rt_call(RtFn::ChanDrop, &[next, ID]).unwrap();
    }
}
