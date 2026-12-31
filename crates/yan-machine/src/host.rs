//! C calls of a program that `yan run` sends to the machine (RFC 0237, #4682).
//!
//! C takes real addresses, and the machine's memory is abstract. So each allocation a call can
//! reach has a mirror, a host block of its size: before the call the machine's bytes go into it,
//! with each pointer to the start of the mirror it names, and after the call the bytes C changed
//! come back. An address C stored stays C's until the program reads the eight bytes as one word,
//! since a smaller field may lie beside what is left of one. A mirror lives as long as the run and keeps its address, since C may hold a pointer
//! between calls. Memory that C allocated has no mirror: the machine reads and writes it in place.
//!
//! C calls a function of the program through one of a few fixed entries (`yan_rt::ffi::host`),
//! which find the function by the context it was passed with (RFC 0240).
//!
//! `--ub` and `--backend machine` have no host: their C calls reach only the closed table (`ffi`).

use std::collections::{BTreeMap, HashMap};

use yan_mir::RtFn;
use yan_rt::ffi::host::{self as rt, Block, Entered};
use yan_rt::ffi::{FLOATS, INTS};

use super::*;

/// Addresses below this are the machine's own or no address at all; a process maps nothing there.
const LOWEST: u64 = 1 << 32;

pub(crate) struct Host {
    /// Reports a stop inside a callback and exits: a C frame is not unwound (12.5).
    leave: fn(Stop) -> !,
    /// The function C was passed with each context, and the one that drops it.
    code: HashMap<(i64, bool), FuncId>,
    /// By allocation.
    mirrors: HashMap<usize, Mirror>,
    /// The allocation mirrored at each host address.
    at: BTreeMap<u64, usize>,
}

struct Mirror {
    block: Block,
    /// The bytes the machine last wrote to the block.
    sent: Vec<u8>,
}

impl Host {
    pub(crate) fn new(leave: fn(Stop) -> !) -> Host {
        Host {
            leave,
            code: HashMap::new(),
            mirrors: HashMap::new(),
            at: BTreeMap::new(),
        }
    }

    /// The host address of the mirror of allocation `id`, made at its first use.
    fn mirror(&mut self, id: usize, size: usize) -> u64 {
        let m = self.mirrors.entry(id).or_insert_with(|| Mirror {
            block: Block::new(size),
            sent: vec![0; size],
        });
        let base = m.block.base();
        self.at.insert(base, id);
        base
    }

    /// The allocation whose mirror holds the host address `addr` or ends there, and the offset.
    fn find(&self, addr: u64) -> Option<(usize, u64)> {
        let (base, id) = self.at.range(..=addr).next_back()?;
        let at = addr - base;
        (at <= self.mirrors[id].block.len() as u64).then_some((*id, at))
    }
}

impl Machine<'_> {
    /// `n` bytes of C's own memory at `addr`; `None` when no C call can have made it.
    pub(super) fn foreign_read(&self, addr: u64, n: u8) -> Option<Val> {
        if addr < LOWEST || !self.called_c {
            return None;
        }
        let w = yan_rt::ffi::host::read(addr, n.into());
        Some(match n {
            8 => self.value_from_c(w),
            _ => Val::I(w.into()),
        })
    }

    /// Writes the low `n` bytes of `v` to C's own memory at `addr`; false when it is not that.
    pub(super) fn foreign_write(&mut self, addr: u64, n: u8, v: Val) -> bool {
        if addr < LOWEST || !self.called_c {
            return false;
        }
        let w = self.host_word(v);
        yan_rt::ffi::host::write(addr, n.into(), w);
        true
    }

    /// The word that C gets for `v`: a pointer into a live allocation is one into its mirror.
    fn host_word(&mut self, v: Val) -> u64 {
        let Val::P(addr, prov) = v else {
            return encode(v);
        };
        match tb::unpack(prov) {
            Some((id, _)) if self.mem.is_live(id) => {
                let base = self.mem.base(id);
                let mirror = (self.host.as_mut())
                    .expect("a host run")
                    .mirror(id, self.mem.size(id));
                mirror.wrapping_add(addr.wrapping_sub(base))
            }
            _ => addr,
        }
    }

    /// The value of the word `w` that C made: an address in a mirror points into its allocation.
    pub(super) fn value_from_c(&self, w: u64) -> Val {
        let host = self.host.as_ref().filter(|_| w >= LOWEST);
        match host.and_then(|h| h.find(w)) {
            Some((id, at)) => Val::P(self.mem.base(id) + at, tb::pack(id, tb::ROOT)),
            None => Val::I(w.into()),
        }
    }

    /// Writes every mirrored allocation to its mirror, and mirrors each one it points to.
    fn send_mirrors(&mut self) {
        let mut todo: Vec<usize> = self.live_mirrors();
        let mut seen: std::collections::HashSet<usize> = todo.iter().copied().collect();
        while let Some(id) = todo.pop() {
            let bytes = (self.mem.read(self.mem.base(id), self.mem.size(id))).expect("live");
            let mut out: Vec<u8> = bytes.iter().map(|b| b.value().unwrap_or(0)).collect();
            for at in (0..bytes.len().saturating_sub(7)).step_by(8) {
                let Some(prov) = self.mem.prov_of(&bytes[at..at + 8]) else {
                    continue;
                };
                let addr = u64::from_le_bytes(out[at..at + 8].try_into().expect("8 bytes"));
                let w = self.host_word(Val::P(addr, prov));
                out[at..at + 8].copy_from_slice(&w.to_le_bytes());
                if let Some((to, _)) = tb::unpack(prov)
                    && self.mem.is_live(to)
                    && seen.insert(to)
                {
                    todo.push(to);
                }
            }
            let host = self.host.as_mut().expect("a host run");
            let m = host.mirrors.get_mut(&id).expect("a mirror");
            m.block.fill(&out);
            m.sent = out;
        }
    }

    /// Brings back the bytes C changed, and those beside them that were a pointer. A byte that was
    /// never written is what C left there.
    fn receive_mirrors(&mut self) {
        for id in self.live_mirrors() {
            let m = &self.host.as_ref().expect("a host run").mirrors[&id];
            let (now, sent) = (m.block.bytes(), &m.sent);
            let base = self.mem.base(id);
            let old = self.mem.read(base, now.len()).expect("live");
            let mut new: Vec<Byte> = (old.iter().zip(now.iter().zip(sent)))
                .map(|(b, (x, s))| {
                    if x == s && *b != Byte::Uninit {
                        *b
                    } else {
                        Byte::Init(*x)
                    }
                })
                .collect();
            for at in (0..now.len().saturating_sub(7)).step_by(8) {
                let word = &now[at..at + 8];
                if word != &sent[at..at + 8] && self.mem.prov_of(&old[at..at + 8]).is_some() {
                    for (d, x) in new[at..at + 8].iter_mut().zip(word) {
                        *d = Byte::Init(*x);
                    }
                }
            }
            self.mem.write(base, &new).expect("live");
        }
    }

    fn live_mirrors(&self) -> Vec<usize> {
        let ids = self.host.iter().flat_map(|h| h.mirrors.keys().copied());
        ids.filter(|id| self.mem.is_live(*id)).collect()
    }

    /// The extern call `f` (`RtFn::FfiCall` or `FfiCallF64`) with arguments `a`, made for real.
    pub(super) fn host_call(&mut self, f: RtFn, a: &[Val]) -> Result<Val, Stop> {
        let (link, sym) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
        let kind = a[2].int() as i64;
        let mut keep = Vec::new();
        let ints = self.host_ints(&a[3..3 + INTS], kind, &mut keep)?;
        let mut floats = [0f64; FLOATS];
        for (d, v) in floats.iter_mut().zip(&a[3 + INTS..]) {
            *d = v.float();
        }
        self.send_mirrors();
        self.called_c = true;
        let checks = kind & yan_rt::ffi::CHECKS;
        let mut called = |e: Entered| self.called(e);
        let r = if f == RtFn::FfiCallF64 {
            rt::with_handler(&mut called, || {
                yan_rt::ffi::call_f64(&link, &sym, checks, ints, floats)
            })
            .map(Val::F)
        } else {
            rt::with_handler(&mut called, || {
                yan_rt::ffi::call(&link, &sym, kind as u8, checks, ints, floats)
            })
            .map(|r| match kind as u8 {
                0 => self.value_from_c(r as u64),
                _ => Val::I(r.into()),
            })
        };
        self.receive_mirrors();
        r.map_err(Stop::Unsupported)
    }

    /// What C gets in the integer registers for `a`, of which `kind` marks the strings and the
    /// code. `keep` holds the strings.
    fn host_ints(
        &mut self,
        a: &[Val],
        kind: i64,
        keep: &mut Vec<std::ffi::CString>,
    ) -> Result<[i64; INTS], Stop> {
        let code = yan_rt::ffi::code_mask(kind);
        let mut ints = [0i64; INTS];
        for (i, v) in a.iter().enumerate() {
            ints[i] = if code >> i & 1 == 1 {
                // `fn, ctx` or `fn, ctx, drop` (12.7).
                let release = i >= 2 && code >> (i - 2) & 1 == 1;
                let context = a[if release { i - 1 } else { i + 1 }];
                self.entry(*v, context, release)?
            } else if kind >> 8 >> i & 1 == 1 {
                let c =
                    yan_rt::ffi::c_string(&self.str_of(v.addr())?).map_err(Stop::Unsupported)?;
                keep.push(c);
                keep.last().expect("just pushed").as_ptr() as i64
            } else {
                self.host_word(*v) as i64
            };
        }
        Ok(ints)
    }

    /// `RtFn::FfiCallRecord`: the call whose registers and stack lie in a block of the machine's
    /// memory, which gets the result registers back.
    pub(super) fn host_call_record(&mut self, a: &[Val]) -> Result<Val, Stop> {
        let (link, sym) = (self.str_of(a[0].addr())?, self.str_of(a[1].addr())?);
        let (kind, at) = (a[2].int() as i64, a[3].addr());
        let bytes = self.mem.read(at, 8 * a[4].int() as usize);
        let bytes = bytes.expect("a live block").to_vec();
        // Padding was never written.
        let word = |b: &[Byte]| {
            let v = std::array::from_fn(|i| b[i].value().unwrap_or(0));
            let v = u64::from_le_bytes(v);
            match self.mem.prov_of(b) {
                Some(p) => Val::P(v, p),
                None => Val::I(v.into()),
            }
        };
        let vals: Vec<Val> = bytes.chunks_exact(8).map(word).collect();
        let mut keep = Vec::new();
        let ints = self.host_ints(&vals[..INTS], kind, &mut keep)?;
        let rest = vals[INTS..].iter().map(|v| self.host_word(*v));
        let rest: Vec<u64> = rest.collect();
        let mut block: Vec<u64> = ints.iter().map(|i| *i as u64).chain(rest).collect();
        let code = a[5].int() as i64;
        for at in yan_rt::ffi::record::stack_strings(code) {
            let s = self.str_of(vals[at].addr())?;
            let c = yan_rt::ffi::c_string(&s).map_err(Stop::Unsupported)?;
            block[at] = c.as_ptr() as u64;
            keep.push(c);
        }
        self.send_mirrors();
        self.called_c = true;
        let checks = kind & yan_rt::ffi::CHECKS;
        let returns = yan_rt::ffi::record::of_code(code);
        let mut called = |e: Entered| self.called(e);
        let r = rt::with_handler(&mut called, || {
            yan_rt::ffi::record::call(&link, &sym, kind as u8, checks, &mut block, returns)
        });
        self.receive_mirrors();
        let r = r.map_err(Stop::Unsupported)?;
        for (i, w) in block
            .iter()
            .enumerate()
            .take(yan_rt::ffi::record::RESULT_AT)
        {
            let bytes = w.to_le_bytes().map(Byte::Init);
            self.mem.write(at + 8 * i as u64, &bytes).expect("live");
        }
        Ok(match kind as u8 {
            0 => self.value_from_c(r as u64),
            _ => Val::I(r.into()),
        })
    }

    /// The address C gets for the function `f`, passed with `context`.
    fn entry(&mut self, f: Val, context: Val, release: bool) -> Result<i64, Stop> {
        let id = FuncId::try_from(f.int() - FUNC_TAG)
            .map_err(|_| Stop::Fault("a callback that is not a function".into()))?;
        let ctx = self.host_word(context) as i64;
        let host = self.host.as_mut().expect("a host run");
        host.code.insert((ctx, release), id);
        if release {
            return Ok(rt::release_entry() as i64);
        }
        let func = &self.prog.funcs[id as usize];
        let ints = func.locals[..func.params as usize - 1].iter();
        let ints = ints.filter(|t| **t != Ty::F64).count();
        Ok(rt::entry(ints, func.ret == [Ty::F64]) as i64)
    }

    /// Runs the function that C called, in the middle of `host_call`.
    fn called(&mut self, e: Entered) -> u64 {
        self.receive_mirrors();
        let host = self.host.as_ref().expect("a host run");
        let (leave, id) = (host.leave, host.code.get(&(e.ctx, e.release)).copied());
        let r = match id {
            Some(id) => self.call_from_c(id, &e),
            None => Err(Stop::Fault(
                "C called back with a context it was not given".into(),
            )),
        };
        let r = r.unwrap_or_else(|stop| leave(stop));
        self.send_mirrors();
        r
    }

    fn call_from_c(&mut self, id: FuncId, e: &Entered) -> Result<u64, Stop> {
        let func = &self.prog.funcs[id as usize];
        let (mut ints, mut floats) = (e.ints.iter(), e.floats.iter());
        let mut args = Vec::new();
        for t in &func.locals[..func.params as usize - 1] {
            args.push(match t {
                Ty::F64 => Val::F(*floats.next().expect("counted")),
                t => match (t, self.value_from_c(*ints.next().expect("counted") as u64)) {
                    (Ty::Int(t), Val::I(v)) => Val::I(ops::wrap(*t, v)),
                    (_, v) => v,
                },
            });
        }
        args.push(self.value_from_c(e.ctx as u64));
        let r = self.call(id, args)?;
        Ok(r.first().map_or(0, |v| self.host_word(*v)))
    }
}
