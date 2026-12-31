//! 6.1 memory: allocations of bytes that are `Uninit`, `Init` or part of a pointer, at distinct
//! addresses.

use yan_core::target::Target;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Byte {
    Uninit,
    Init(u8),
    /// The value moved out (RFC 0087); a store makes the byte `Init` again.
    Moved,
    /// A byte of a stored `Ptr`, with the pointer's provenance (6.6): its index in
    /// [`Memory::provs`], in 3 bytes. A byte copy keeps it.
    Ptr(u8, [u8; 3]),
}

impl Byte {
    /// The byte's value; `None` where no value was written, or it moved out.
    pub fn value(self) -> Option<u8> {
        match self {
            Byte::Init(x) | Byte::Ptr(x, _) => Some(x),
            Byte::Uninit | Byte::Moved => None,
        }
    }
}

/// What a pointer may access: an allocation, and its tag in the allocation's borrow tree
/// (`tb::pack`); 0 is no provenance.
pub type Prov = u64;

pub struct Alloc {
    pub base: u64,
    pub size: usize,
    pub bytes: Vec<Byte>,
    pub live: bool,
    pub immutable: bool,
    /// The block of a `Str` value, its bytes the text: what the machine's coverage classes as
    /// text, as the interpreter classes a `str` (R303).
    pub text: bool,
    /// The function that was running when the allocation was made.
    pub site: u32,
}

pub type AllocId = usize;

/// Allocation bases are 16-aligned and a gap apart, so an address one past an allocation's end
/// never falls inside another allocation.
pub struct Memory {
    allocs: Vec<Alloc>,
    /// The provenances of pointers in memory, each once.
    provs: Vec<Prov>,
    prov_ids: std::collections::HashMap<Prov, u32>,
    next: u64,
    target: &'static Target,
    /// Set by the machine before each instruction; recorded by `alloc`.
    pub site: u32,
    /// The blocks made (true) and freed since the machine last looked, by address, once the
    /// program has bound a handler of `alloc` (`heap`).
    pub log: Option<Vec<(bool, u64)>>,
}

const GAP: u64 = 16;

impl Memory {
    pub fn new() -> Memory {
        Memory {
            allocs: Vec::new(),
            provs: Vec::new(),
            prov_ids: Default::default(),
            next: 0x1_0000,
            target: Target::current(),
            site: 0,
            log: None,
        }
    }

    pub fn alloc(&mut self, size: usize) -> u64 {
        let base = self.next;
        self.next = (base + size as u64 + GAP).next_multiple_of(16);
        assert_eq!(
            self.address(self.next),
            self.next,
            "the program's memory outgrew the addresses of `{}`",
            self.target.name
        );
        self.allocs.push(Alloc {
            base,
            size,
            bytes: vec![Byte::Uninit; size],
            live: true,
            immutable: false,
            text: false,
            site: self.site,
        });
        if let Some(log) = &mut self.log {
            log.push((true, base));
        }
        base
    }

    /// A block at a multiple of `align`, or `None` when the machine cannot hold its bytes.
    pub fn alloc_at(&mut self, size: u64, align: u64) -> Option<u64> {
        const MOST: u64 = 1 << 32;
        if size > MOST
            || align > MOST
            || self.next + size + align > self.address(u64::MAX) - 2 * GAP
        {
            return None;
        }
        self.next = self.next.next_multiple_of(align.max(1));
        Some(self.alloc(size as usize))
    }

    /// `a` in the bits of the target's addresses, as arithmetic on one leaves it.
    pub fn address(&self, a: u64) -> u64 {
        a & (u64::MAX >> (64 - self.target.addr_bits))
    }

    /// A block of `size` bytes that are 0.
    pub fn alloc_zeroed(&mut self, size: usize) -> u64 {
        let base = self.alloc(size);
        let block = self.allocs.last_mut().expect("just made");
        block.bytes.fill(Byte::Init(0));
        base
    }

    pub fn find(&self, addr: u64) -> Option<AllocId> {
        let i = self
            .allocs
            .partition_point(|a| a.base <= addr)
            .checked_sub(1)?;
        let a = &self.allocs[i];
        (addr - a.base <= a.size as u64).then_some(i)
    }

    /// `false` when `addr` is in an allocation that is already freed.
    pub fn free(&mut self, addr: u64) -> bool {
        let Some(i) = self.find(addr) else {
            return true;
        };
        let a = &mut self.allocs[i];
        let was_live = a.live;
        if let Some(log) = &mut self.log {
            log.push((false, a.base));
        }
        a.live = false;
        a.bytes = Vec::new();
        was_live
    }

    /// The size of the block at `base`, freed or not.
    pub fn block_size(&self, base: u64) -> usize {
        self.find(base).map_or(0, |i| self.allocs[i].size)
    }

    /// Live allocations as `(base, size)`, excluding `except`.
    pub fn live(&self, except: impl Fn(u64) -> bool) -> Vec<(usize, u32)> {
        self.allocs
            .iter()
            .filter(|a| a.live && !except(a.base))
            .map(|a| (a.size, a.site))
            .collect()
    }

    /// Marks the allocation at `addr` immutable: later writes are `ub(7)` under `--ub`.
    pub fn freeze(&mut self, addr: u64) {
        if let Some(i) = self.find(addr) {
            self.allocs[i].immutable = true;
        }
    }

    /// Marks the allocation at `addr` as a `Str` block.
    pub fn mark_text(&mut self, addr: u64) {
        if let Some(i) = self.find(addr) {
            self.allocs[i].text = true;
        }
    }

    /// Whether `addr` is the start of a live `Str` block, the address a `Str` value is.
    pub fn is_text(&self, addr: u64) -> bool {
        self.find_live(addr)
            .is_some_and(|i| self.allocs[i].text && self.allocs[i].base == addr)
    }

    pub fn is_immutable(&self, addr: u64) -> bool {
        self.find(addr).is_some_and(|i| self.allocs[i].immutable)
    }

    pub fn base(&self, id: AllocId) -> u64 {
        self.allocs[id].base
    }

    pub fn size(&self, id: AllocId) -> usize {
        self.allocs[id].size
    }

    /// The provenance of every pointer that a live allocation holds a byte of.
    pub fn held(&self) -> std::collections::HashSet<Prov> {
        let bytes = self.allocs.iter().flat_map(|a| &a.bytes);
        bytes
            .filter_map(|b| match b {
                Byte::Ptr(_, id) => Some(self.provs[index(*id)]),
                _ => None,
            })
            .collect()
    }

    /// The bytes of the pointer `addr` with provenance `prov`.
    pub fn pointer(&mut self, addr: u64, prov: Prov) -> [Byte; 8] {
        let next = self.provs.len() as u32;
        let id = *self.prov_ids.entry(prov).or_insert(next);
        if id == next {
            assert!(next < 1 << 24, "too many distinct pointers in memory");
            self.provs.push(prov);
        }
        let [a, b, c, _] = id.to_le_bytes();
        addr.to_le_bytes().map(|x| Byte::Ptr(x, [a, b, c]))
    }

    /// The provenance of the pointer that `bytes` are, when each is a byte of one.
    pub fn prov_of(&self, bytes: &[Byte]) -> Option<Prov> {
        let Byte::Ptr(_, id) = *bytes.first()? else {
            return None;
        };
        let of = |b: &Byte| matches!(b, Byte::Ptr(_, i) if *i == id);
        (bytes.len() == self.target.pointer_size as usize && bytes.iter().all(of))
            .then(|| self.provs[index(id)])
    }

    pub fn is_live(&self, id: AllocId) -> bool {
        self.allocs[id].live
    }

    pub fn len(&self, addr: u64) -> Option<usize> {
        self.find(addr).map(|i| self.allocs[i].size)
    }

    /// The live allocation that holds `addr`. A freed allocation holds nothing, so every access
    /// through it fails, an empty one included (#2530).
    fn find_live(&self, addr: u64) -> Option<AllocId> {
        self.find(addr).filter(|&i| self.allocs[i].live)
    }

    /// Whether the whole range belongs to one live allocation.
    pub fn contains(&self, addr: u64, n: usize) -> bool {
        self.find_live(addr).is_some_and(|i| {
            let a = &self.allocs[i];
            n <= a.size - (addr - a.base) as usize
        })
    }

    /// `n` bytes at `addr`; `None` when they are not inside one live allocation, even for `n == 0`.
    pub fn read(&self, addr: u64, n: usize) -> Option<Vec<Byte>> {
        let a = &self.allocs[self.find_live(addr)?];
        let at = (addr - a.base) as usize;
        a.bytes.get(at..at + n).map(<[Byte]>::to_vec)
    }

    /// Marks `n` bytes at `addr` moved-from; `None` when they are not inside one live allocation.
    pub fn mark_moved(&mut self, addr: u64, n: usize) -> Option<()> {
        let i = self.find_live(addr)?;
        let a = &mut self.allocs[i];
        let at = (addr - a.base) as usize;
        a.bytes.get_mut(at..at + n)?.fill(Byte::Moved);
        Some(())
    }

    /// Writes `bytes` at `addr`; `None` when they are not inside one live allocation.
    pub fn write(&mut self, addr: u64, bytes: &[Byte]) -> Option<()> {
        let i = self.find_live(addr)?;
        let a = &mut self.allocs[i];
        let at = (addr - a.base) as usize;
        a.bytes
            .get_mut(at..at + bytes.len())?
            .copy_from_slice(bytes);
        Some(())
    }
}

fn index([a, b, c]: [u8; 3]) -> usize {
    u32::from_le_bytes([a, b, c, 0]) as usize
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn live_lists_unfreed() {
        let mut m = Memory::new();
        let (a, b) = (m.alloc(8), m.alloc(3));
        m.free(a);
        assert_eq!(m.live(|_| false), vec![(3, 0)]);
        assert!(m.live(|x| x == b).is_empty());
    }

    #[test]
    fn a_block_past_the_target_s_addresses_is_not_made() {
        let mut m = Memory::new();
        m.target = Target::named("wasm32").unwrap();
        assert!(m.alloc_at(8, 4096).is_some_and(|a| a % 4096 == 0));
        m.next = (1 << 32) - 64;
        assert_eq!(m.alloc_at(64, 1), None);
        assert!(m.alloc_at(8, 8).is_some());
    }

    /// A `Str` block is known as one at its start while it is live (R303).
    #[test]
    fn a_str_block_is_text_at_its_start_while_live() {
        let mut m = Memory::new();
        let (a, b) = (m.alloc(3), m.alloc(3));
        m.mark_text(a);
        assert!(m.is_text(a));
        assert!(!m.is_text(a + 1) && !m.is_text(b));
        m.free(a);
        assert!(!m.is_text(a));
    }

    /// A freed allocation serves no access, an empty one included (#2530).
    #[test]
    fn a_freed_allocation_serves_no_empty_access() {
        let mut m = Memory::new();
        let a = m.alloc(8);
        assert_eq!(m.read(a, 0), Some(Vec::new()));
        assert_eq!(m.read(a + 8, 0), Some(Vec::new()));
        m.free(a);
        assert_eq!(m.read(a, 0), None);
        assert_eq!(m.read(a + 8, 0), None);
        assert_eq!(m.write(a, &[]), None);
        assert_eq!(m.mark_moved(a, 0), None);
    }
}
