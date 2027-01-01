//! The functions of an x86-64 executable: how deep each goes by itself, and what it calls where.
//! Every instruction that moves the stack pointer is followed on every path, so a figure holds for
//! the code that runs and not for the source.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::Range;

use iced_x86::{
    Code as Op, Decoder, DecoderOptions, FlowControl, Instruction, InstructionInfoFactory,
    Mnemonic, OpAccess, OpKind, Register,
};
use object::read::elf::ElfFile64;
use object::{Object, ObjectSegment, ObjectSymbol, SegmentFlags, SymbolKind};

use crate::program::{Entry, Pointers};

pub const WORD: i64 = 8;
/// No function has this many depths at one instruction, so more is a loop that pushes.
const MOST_DEPTHS: usize = 64;
/// With so many states at one instruction, what the registers hold is left out of the next.
const MOST_STATES: usize = 192;
/// The registers that a call does not keep.
const CALLEE: [Register; 9] = [
    Register::RAX,
    Register::RCX,
    Register::RDX,
    Register::RSI,
    Register::RDI,
    Register::R8,
    Register::R9,
    Register::R10,
    Register::R11,
];
/// How far before an indirect jump the code looks up its table.
const LOOKUP: usize = 40;

/// A function, as the address it starts at.
pub type At = u64;

/// Why a depth can't be known.
pub type Unknown = String;

/// A call at `depth` bytes, or with `tail` a jump that leaves the frame behind; `to` is none where
/// the address is a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Call {
    pub depth: i64,
    pub to: Option<At>,
    pub tail: bool,
}

/// One function: the deepest its own code goes with its return address, and what it calls.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Body {
    pub deepest: i64,
    pub calls: Vec<Call>,
    /// Set if it comes back: the bytes of its arguments that it takes off the stack then, unless
    /// only what it leaves for knows.
    back: Option<Pops>,
}

type Pops = Option<i64>;

pub struct Code {
    pub names: BTreeMap<At, String>,
    pub bodies: HashMap<At, Result<Body, Unknown>>,
    /// The addresses in the code of each function.
    pub taken: HashMap<At, HashSet<u64>>,
    text: Text,
}

struct Text {
    /// What memory starts with, and the part of it that never changes.
    parts: Vec<(Range<u64>, Vec<u8>)>,
    fixed: Vec<Range<u64>>,
    all: Vec<Instruction>,
    index: HashMap<u64, usize>,
    /// What a call by a value in each function of the program reaches.
    reached: HashMap<At, Vec<At>>,
    /// The code of each function, with the part that the compiler moved away.
    ranges: HashMap<At, Vec<Range<u64>>>,
}

/// What is known where an instruction runs.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct State {
    depth: i64,
    /// The depth that `rbp` holds.
    frame: Option<i64>,
    /// The function whose address each register holds, or 0.
    holds: [At; 16],
}

impl Code {
    /// Reads the executable in `bytes`, whose symbols are still there.
    pub fn read(bytes: &[u8], pointers: &Pointers) -> Result<Code, Unknown> {
        let file = ElfFile64::<object::Endianness>::parse(bytes).map_err(|e| e.to_string())?;
        let mut parts = Vec::new();
        let (mut fixed, mut runs) = (Vec::new(), Vec::new());
        for s in file.segments() {
            let at = s.address()..s.address() + s.size();
            if let SegmentFlags::Elf { p_flags, .. } = s.flags() {
                if p_flags.0 & object::elf::PF_W.0 == 0 {
                    fixed.push(at.clone());
                }
                if p_flags.0 & object::elf::PF_X.0 != 0 {
                    runs.push(at.clone());
                }
            }
            parts.push((at, s.data().map_err(|e| e.to_string())?.to_vec()));
        }
        fixed.extend(relro(&file));
        let mut symbols: Vec<(u64, u64, &str)> = file
            .symbols()
            // Assembly gives its functions no kind.
            .filter(|s| matches!(s.kind(), SymbolKind::Text | SymbolKind::Unknown))
            .filter(|s| runs.iter().any(|r| r.contains(&s.address())))
            .filter_map(|s| Some((s.address(), s.size(), s.name().ok()?)))
            .collect();
        symbols.sort_unstable();
        let mut names = BTreeMap::new();
        let mut ranges: HashMap<At, Vec<Range<u64>>> = HashMap::new();
        let mut cold = Vec::new();
        let mut linked = HashMap::new();
        for (i, &(at, size, name)) in symbols.iter().enumerate() {
            let next = symbols[i..].iter().map(|s| s.0).find(|a| *a > at);
            let end = if size > 0 { Some(at + size) } else { next };
            let Some(end) = end else { continue };
            if let Some(whole) = name.strip_suffix(".cold") {
                cold.push((whole, at..end));
                continue;
            }
            linked.insert(name, at);
            names
                .entry(at)
                .or_insert_with(|| format!("{:#}", rustc_demangle::demangle(name)));
            let parts = ranges.entry(at).or_default();
            if parts.is_empty() {
                parts.push(at..end);
            }
        }
        for (whole, part) in cold {
            let home = linked.get(whole).copied();
            let of = home.ok_or_else(|| format!("{whole}.cold is a part of no function"))?;
            ranges.entry(of).or_default().push(part);
        }
        let mut text = Text {
            parts,
            fixed,
            all: Vec::new(),
            index: HashMap::new(),
            ranges,
            reached: HashMap::new(),
        };
        let taken = text.decode()?;
        let entries: HashMap<Entry, At> = names
            .iter()
            .filter_map(|(at, n)| Some((Entry::of(n)?, *at)))
            .collect();
        for (of, at) in &entries {
            let to = pointers.by_value(*of).iter();
            let to = to.filter_map(|e| entries.get(e)).copied();
            text.reached.insert(*at, to.collect());
        }
        let mut code = Code {
            names,
            bodies: HashMap::new(),
            taken,
            text,
        };
        code.follow();
        Ok(code)
    }

    /// The word that the program starts with at `at`.
    pub fn word(&self, at: u64) -> Option<u64> {
        self.text.word(at)
    }

    /// Whether `at` is in the code of a function.
    pub fn is_code(&self, at: u64) -> bool {
        self.text.index.contains_key(&at)
    }

    /// Every function, with no path after a call that does not come back: the least set of those
    /// that do.
    fn follow(&mut self) {
        let mut back: HashMap<At, Pops> = HashMap::new();
        let mut todo: Vec<At> = self.names.keys().copied().collect();
        loop {
            for at in &todo {
                let body = self.text.body(*at, &self.names, &back);
                self.bodies.insert(*at, body);
            }
            let mut new = HashMap::new();
            for at in &todo {
                let to = self.bodies[at].as_ref().map_or(Some(None), |b| b.back);
                // What one turn found holds in the next, which has more paths.
                if let Some(to) = to
                    && !matches!(back.get(at), Some(old) if old.is_some() || to.is_none())
                {
                    new.insert(*at, to);
                }
            }
            if new.is_empty() {
                return;
            }
            back.extend(&new);
            let calls = |at: &At| match &self.bodies[at] {
                Ok(b) => {
                    let by_value = self.text.reached.get(at);
                    let by_value = by_value.into_iter().flatten().copied();
                    let mut to = b.calls.iter().filter_map(|c| c.to).chain(by_value);
                    to.any(|to| new.contains_key(&to))
                }
                // What it calls may take more off the stack than was known.
                Err(_) => true,
            };
            todo = self.names.keys().copied().filter(calls).collect();
        }
    }
}

/// What the loader makes read-only once the program is in place.
fn relro(file: &ElfFile64<object::Endianness>) -> Option<Range<u64>> {
    use object::read::elf::ProgramHeader;
    let e = file.endian();
    let parts = file.elf_program_headers().iter();
    let mut parts = parts.filter(|p| p.p_type(e) == object::elf::PT_GNU_RELRO);
    parts.next().map(|p| {
        let at = p.p_vaddr(e);
        at..at + p.p_memsz(e)
    })
}

fn is_padding(i: &Instruction) -> bool {
    matches!(i.mnemonic(), Mnemonic::Nop | Mnemonic::Int3) || i.code() == Op::Xchg_rm16_r16
}

impl Text {
    /// Reads every instruction, and gives the addresses that each function names.
    fn decode(&mut self) -> Result<HashMap<At, HashSet<u64>>, Unknown> {
        let mut taken: HashMap<At, HashSet<u64>> = HashMap::new();
        let mut ranges: Vec<(Range<u64>, At)> = self
            .ranges
            .iter()
            .flat_map(|(of, parts)| parts.iter().map(|p| (p.clone(), *of)))
            .collect();
        ranges.sort_unstable_by_key(|(r, _)| r.start);
        for (range, of) in ranges {
            let bytes = self
                .bytes(&range)
                .ok_or("a function without code")?
                .to_vec();
            let mut decoder = Decoder::with_ip(64, &bytes, range.start, DecoderOptions::NONE);
            let named = taken.entry(of).or_default();
            while decoder.can_decode() {
                let i = decoder.decode();
                let near = (0..i.op_count()).any(|k| i.op_kind(k) == OpKind::NearBranch64);
                if near {
                    named.insert(i.near_branch_target());
                }
                named.extend(numbers(&i));
                self.index.insert(i.ip(), self.all.len());
                self.all.push(i);
            }
        }
        Ok(taken)
    }

    fn bytes(&self, at: &Range<u64>) -> Option<&[u8]> {
        let (part, bytes) = self.parts.iter().find(|(p, _)| p.contains(&at.start))?;
        bytes.get((at.start - part.start) as usize..(at.end - part.start) as usize)
    }

    fn word(&self, at: u64) -> Option<u64> {
        let word = self.bytes(&(at..at.checked_add(8)?))?;
        Some(u64::from_le_bytes(word.try_into().ok()?))
    }

    /// The word at `at`, where the program never changes it.
    fn constant(&self, at: u64) -> Option<u64> {
        let fixed = self.fixed.iter().any(|f| f.contains(&at));
        fixed.then(|| self.word(at)).flatten()
    }

    /// The instruction of `function` at `at`. Reading the code from its start can miss one, after
    /// a table that lies inside it.
    fn at(&self, function: At, at: u64) -> Option<Instruction> {
        let range = self.ranges[&function].iter().find(|r| r.contains(&at))?;
        if let Some(k) = self.index.get(&at) {
            return Some(self.all[*k]);
        }
        let bytes = self.bytes(&(at..range.end))?;
        let i = Decoder::with_ip(64, bytes, at, DecoderOptions::NONE).decode();
        (!i.is_invalid()).then_some(i)
    }

    fn before(&self, i: &Instruction) -> Option<&Instruction> {
        let k = self.index[&i.ip()].checked_sub(1)?;
        let b = &self.all[k];
        (b.next_ip() == i.ip()).then_some(b)
    }

    /// Whether nothing but padding is between `at` and a call before it in `function`.
    fn follows_call(&self, function: At, at: u64) -> bool {
        let range = self.ranges[&function].iter().find(|r| r.end == at);
        let last = range.and_then(|r| {
            let first = *self.index.get(&r.start)?;
            let all = self.all[first..].iter();
            let code = all.take_while(|i| i.ip() < at).filter(|i| !is_padding(i));
            code.last()
        });
        let flow = last.map(Instruction::flow_control);
        matches!(flow, Some(FlowControl::Call | FlowControl::IndirectCall))
    }

    fn members(&self, function: At) -> impl Iterator<Item = &Instruction> {
        let parts = self.ranges[&function].iter();
        parts.flat_map(|r| {
            let first = self.index.get(&r.start).copied().unwrap_or(self.all.len());
            self.all[first..].iter().take_while(|i| i.ip() < r.end)
        })
    }

    fn holds(&self, function: At, at: u64) -> bool {
        self.ranges[&function].iter().any(|r| r.contains(&at))
    }

    /// Follows the code of `function` from its start. `back` is what comes back from a call.
    fn body(
        &self,
        function: At,
        names: &BTreeMap<At, String>,
        back: &HashMap<At, Pops>,
    ) -> Result<Body, Unknown> {
        let name = &names[&function];
        let start = State {
            depth: WORD,
            frame: None,
            holds: [0; 16],
        };
        let mut walk = Walk {
            text: self,
            function,
            name,
            names,
            back,
            out: Body {
                deepest: WORD,
                ..Body::default()
            },
            seen: HashMap::new(),
            todo: vec![(function, start)],
            uses: InstructionInfoFactory::new(),
            lost: Vec::new(),
            ends: HashSet::new(),
            wrong: HashSet::new(),
        };
        loop {
            while let Some((at, mut state)) = walk.todo.pop() {
                let states = walk.seen.entry(at).or_default();
                if states.len() >= MOST_STATES {
                    state.holds = [0; 16];
                }
                if !states.insert(state) {
                    continue;
                }
                if states.len() > MOST_STATES + MOST_DEPTHS {
                    return Err(format!("`{name}` pushes in a loop"));
                }
                match self.at(function, at) {
                    Some(i) => walk.step(&i, state)?,
                    None if self.follows_call(function, at) => {}
                    None => return Err(format!("`{name}` runs into {at:#x}, which is no code")),
                }
            }
            if walk.lost.is_empty() {
                break;
            }
            // What only a table of distances leads to has the stack of the jump.
            let mut rest = self.members(function).map(|i| (i.ip(), is_padding(i)));
            let Some((at, _)) = rest.find(|(at, pad)| !pad && !walk.seen.contains_key(at)) else {
                break;
            };
            walk.todo = walk.lost.iter().map(|s| (at, *s)).collect();
        }
        // Where a call never comes back and only the compiler knows, what follows it is another
        // block, whose depth can be another. So a path that is none may end at a wrong depth, but
        // each end has one that is right.
        if walk.wrong.iter().any(|at| !walk.ends.contains(at)) {
            return Err(format!("`{name}` comes back from another depth"));
        }
        let mut out = walk.out;
        out.calls.sort_unstable_by_key(|c| (c.to, c.tail, c.depth));
        out.calls.dedup();
        Ok(out)
    }

    /// Whether the jump `i` adds a distance from a table to the address of the table, and where
    /// that table is.
    fn by_distance(&self, i: &Instruction) -> Option<Option<u64>> {
        // The sum is the last that the register of the jump got, and the distance the last that
        // one of the two got before.
        let add = self.put(i, &[i.op0_register()])?;
        if add.mnemonic() != Mnemonic::Add || add.op1_kind() != OpKind::Register {
            return None;
        }
        let of = [add.op0_register(), add.op1_register()];
        let read = self.put(add, &of)?;
        let is = read.mnemonic() == Mnemonic::Movsxd
            && read.op1_kind() == OpKind::Memory
            && read.memory_index_scale() == 4;
        let base = read.memory_base();
        if !is || !of.contains(&base) || base == read.op0_register() {
            return None;
        }
        let table = self.put(read, &[base]);
        let table = table.filter(|t| t.mnemonic() == Mnemonic::Lea);
        Some(table.and_then(fixed_place))
    }

    /// The last instruction before `i` whose result is in one of `to`.
    fn put(&self, i: &Instruction, to: &[Register]) -> Option<&Instruction> {
        let before = |i: &&Instruction| self.before(i);
        let mut all = std::iter::successors(self.before(i), before).take(LOOKUP);
        all.find(|i| {
            let reads = matches!(
                i.mnemonic(),
                Mnemonic::Cmp | Mnemonic::Test | Mnemonic::Push
            );
            !reads
                && i.op0_kind() == OpKind::Register
                && to.contains(&i.op0_register().full_register())
        })
    }

    /// The places that a table inside the code of `function` leads to. It ends where the first of
    /// them starts.
    fn inline(&self, function: At, table: u64) -> Vec<u64> {
        let mut out = Vec::new();
        let mut end = u64::MAX;
        let mut at = table;
        while at < end {
            let Some(by) = self.bytes(&(at..at + 4)) else {
                break;
            };
            let by = i32::from_le_bytes(by.try_into().expect("four bytes"));
            let to = table.wrapping_add_signed(by.into());
            if !self.holds(function, to) {
                break;
            }
            if to > table {
                end = end.min(to);
            }
            out.push(to);
            at += 4;
        }
        out
    }
}

/// The address that the memory operand of `i` always is.
fn fixed_place(i: &Instruction) -> Option<u64> {
    let fixed = i.is_ip_rel_memory_operand()
        || (i.memory_base() == Register::None && i.memory_index() == Register::None);
    fixed.then(|| i.memory_displacement64())
}

fn is_number(kind: OpKind) -> bool {
    matches!(
        kind,
        OpKind::Immediate32 | OpKind::Immediate32to64 | OpKind::Immediate64
    )
}

/// The numbers in `i` that may be addresses.
fn numbers(i: &Instruction) -> impl Iterator<Item = u64> {
    let memory = (0..i.op_count()).any(|k| i.op_kind(k) == OpKind::Memory);
    let place = memory.then(|| match fixed_place(i) {
        Some(at) => at,
        None => i.memory_displacement64(),
    });
    let number = (0..i.op_count()).find(|k| is_number(i.op_kind(*k)));
    place.into_iter().chain(number.map(|k| i.immediate(k)))
}

struct Walk<'a> {
    text: &'a Text,
    function: At,
    name: &'a str,
    names: &'a BTreeMap<At, String>,
    back: &'a HashMap<At, Pops>,
    out: Body,
    seen: HashMap<u64, HashSet<State>>,
    todo: Vec<(u64, State)>,
    /// The states at the jumps whose table is data.
    lost: Vec<State>,
    /// Where it comes back with its stack as it was, and where a path has another depth.
    ends: HashSet<u64>,
    wrong: HashSet<u64>,
    uses: InstructionInfoFactory,
}

impl Walk<'_> {
    fn call(&mut self, depth: i64, to: Option<At>, tail: bool) {
        self.out.calls.push(Call { depth, to, tail });
        if tail && to.is_none_or(|to| self.back.contains_key(&to)) {
            // It may have moved its return address, to leave other arguments behind it. One that did
            // not shows that a path to another depth is none.
            let by = self.pops(to).map(|by| by + WORD - depth);
            let known = self.out.back.flatten();
            let (first, then) = if depth == WORD {
                (by, known)
            } else {
                (known, by)
            };
            self.out.back = Some(first.or(then));
        }
    }

    /// The function that the operand of `i`, a call or a jump by a value, is the address of.
    fn held(&self, i: &Instruction, state: &State) -> Option<At> {
        let to = match i.op0_kind() {
            OpKind::Memory => self.text.constant(fixed_place(i)?)?,
            _ => state.holds[i.op0_register().number()],
        };
        self.names.contains_key(&to).then_some(to)
    }

    /// The bytes of its arguments that `to` takes off the stack. By a value, every function that it
    /// can be takes the same.
    fn pops(&self, to: Option<At>) -> Pops {
        if let Some(to) = to {
            return self.back.get(&to).copied().flatten();
        }
        match self.text.reached.get(&self.function) {
            Some(all) => all
                .iter()
                .find_map(|to| self.back.get(to).copied().flatten()),
            // A function of the runtime: no such call takes any.
            None => Some(0),
        }
    }

    /// The depth after the call `i`. Where nothing knows yet what it takes off, its caller does,
    /// if it makes the room anew.
    fn after(&self, i: &Instruction, depth: i64, to: Option<At>) -> i64 {
        let room = || {
            let next = self.text.at(self.function, i.next_ip())?;
            let is = next.mnemonic() == Mnemonic::Sub && next.op0_register() == Register::RSP;
            (is && is_signed(next.op1_kind())).then(|| next.immediate(1) as i64)
        };
        depth - self.pops(to).or_else(room).unwrap_or(0)
    }

    fn step(&mut self, i: &Instruction, state: State) -> Result<(), Unknown> {
        let depth = state.depth;
        let mut next = state;
        let mut on = true;
        match i.flow_control() {
            FlowControl::Return => {
                if depth == WORD {
                    let by = (i.op_count() == 1).then(|| i.immediate(0) as i64);
                    self.out.back = Some(Some(by.unwrap_or(0)));
                    self.ends.insert(i.ip());
                } else {
                    self.wrong.insert(i.ip());
                }
                on = false;
            }
            FlowControl::Exception => on = false,
            _ if i.mnemonic() == Mnemonic::Hlt => on = false,
            FlowControl::Call if i.mnemonic() == Mnemonic::Call => {
                self.out.deepest = self.out.deepest.max(depth + WORD);
                let to = i.near_branch_target();
                if !self.names.contains_key(&to) {
                    return Err(format!("`{}` calls {to:#x}", self.name));
                }
                self.call(depth, Some(to), false);
                on = self.back.contains_key(&to);
                next.depth = self.after(i, depth, Some(to));
            }
            FlowControl::IndirectCall => {
                self.out.deepest = self.out.deepest.max(depth + WORD);
                let to = self.held(i, &state);
                on = to.is_none_or(|to| self.back.contains_key(&to));
                self.call(depth, to, false);
                next.depth = self.after(i, depth, to);
            }
            FlowControl::UnconditionalBranch | FlowControl::ConditionalBranch => {
                on = i.flow_control() == FlowControl::ConditionalBranch;
                let to = i.near_branch_target();
                if to != self.function && self.names.contains_key(&to) {
                    self.call(depth, Some(to), true);
                } else if self.text.holds(self.function, to) {
                    self.todo.push((to, state));
                } else {
                    return Err(format!("`{}` jumps into another function", self.name));
                }
            }
            FlowControl::IndirectBranch => {
                on = false;
                self.jump(i, state)?;
            }
            _ => next = self.moved(i, state)?,
        }
        self.out.deepest = self.out.deepest.max(next.depth);
        // What lies beneath the stack pointer is in use too, in a function that calls nothing.
        let memory = (0..i.op_count()).any(|k| i.op_kind(k) == OpKind::Memory);
        let base = match i.memory_base() {
            Register::RSP => Some(depth),
            Register::RBP => state.frame,
            _ => None,
        };
        if memory
            && i.mnemonic() != Mnemonic::Lea
            && let Some(base) = base
        {
            let beneath = -(i.memory_displacement64() as i64);
            self.out.deepest = self.out.deepest.max(base + beneath);
        }
        if on {
            if matches!(
                i.flow_control(),
                FlowControl::Call | FlowControl::IndirectCall
            ) {
                for r in CALLEE {
                    next.holds[r.number()] = 0;
                }
            }
            self.todo.push((i.next_ip(), next));
        }
        Ok(())
    }

    /// A jump by a value: to the places or the functions in a table, or out of the function.
    fn jump(&mut self, i: &Instruction, state: State) -> Result<(), Unknown> {
        let table = i.op0_kind() == OpKind::Memory
            && i.memory_base() == Register::None
            && i.memory_index() != Register::None
            && i.memory_index_scale() == 8;
        let mut inside = Vec::new();
        if table {
            let mut at = i.memory_displacement64();
            while let Some(to) = self.text.constant(at) {
                if self.text.holds(self.function, to) {
                    inside.push(to);
                } else if self.names.contains_key(&to) {
                    self.call(state.depth, Some(to), true);
                } else {
                    break;
                }
                at += 8;
            }
            if at == i.memory_displacement64() {
                return Err(format!("`{}` jumps by an empty table", self.name));
            }
        } else {
            match self.text.by_distance(i) {
                Some(Some(at)) if self.text.holds(self.function, at) => {
                    inside = self.text.inline(self.function, at);
                    if inside.is_empty() {
                        return Err(format!("`{}` jumps by an empty table", self.name));
                    }
                }
                Some(_) => self.lost.push(state),
                None => self.call(state.depth, self.held(i, &state), true),
            }
        }
        self.todo.extend(inside.into_iter().map(|to| (to, state)));
        Ok(())
    }

    /// The state after an instruction that jumps nowhere.
    fn moved(&mut self, i: &Instruction, state: State) -> Result<State, Unknown> {
        let (depth, frame) = self.stack(i, state.depth, state.frame)?;
        let mut holds = state.holds;
        for used in self.uses.info(i).used_registers() {
            let to = used.register().full_register();
            if to.is_gpr64() && !matches!(used.access(), OpAccess::Read | OpAccess::CondRead) {
                holds[to.number()] = 0;
            }
        }
        if i.op0_kind() == OpKind::Register && i.op0_register().is_gpr64() {
            let put = match i.mnemonic() {
                Mnemonic::Lea => fixed_place(i),
                Mnemonic::Mov if i.op1_kind() == OpKind::Memory => {
                    fixed_place(i).and_then(|at| self.text.constant(at))
                }
                Mnemonic::Mov if is_number(i.op1_kind()) => Some(i.immediate(1)),
                Mnemonic::Mov if i.op1_register().is_gpr64() => {
                    Some(state.holds[i.op1_register().number()])
                }
                _ => None,
            };
            if let Some(to) = put.filter(|to| self.names.contains_key(to)) {
                holds[i.op0_register().number()] = to;
            }
        }
        Ok(State {
            depth,
            frame,
            holds,
        })
    }

    /// The depth and the depth in `rbp` after `i`.
    fn stack(
        &self,
        i: &Instruction,
        depth: i64,
        frame: Option<i64>,
    ) -> Result<(i64, Option<i64>), Unknown> {
        let framed = || {
            let none = || format!("`{}` has no frame where it uses one", self.name);
            frame.ok_or_else(none)
        };
        let by = i64::from(i.stack_pointer_increment());
        let to = |r: Register| i.op0_kind() == OpKind::Register && i.op0_register() == r;
        Ok(match i.mnemonic() {
            Mnemonic::Leave => (framed()? - WORD, None),
            Mnemonic::Pop if to(Register::RBP) => (depth - by, None),
            Mnemonic::Mov if to(Register::RBP) && i.op1_register() == Register::RSP => {
                (depth, Some(depth))
            }
            Mnemonic::Cmp | Mnemonic::Test | Mnemonic::Push => (depth - by, frame),
            m if to(Register::RSP) => {
                let number = i.op_count() > 1 && is_signed(i.op1_kind());
                let n = if number { i.immediate(1) as i64 } else { 0 };
                let base = match i.memory_base() {
                    Register::RSP => Some(depth),
                    Register::RBP => frame,
                    _ => None,
                };
                let plain = i.memory_index() == Register::None;
                let new = match m {
                    Mnemonic::Sub if number => depth + n,
                    Mnemonic::Add if number => depth - n,
                    Mnemonic::And if number => depth - n - 1,
                    Mnemonic::Mov if i.op1_register() == Register::RBP => framed()?,
                    Mnemonic::Lea if plain && base.is_some() => {
                        base.unwrap_or_default() - i.memory_displacement64() as i64
                    }
                    _ => return Err(format!("`{}` moves its stack by a value", self.name)),
                };
                (new, frame)
            }
            _ if to(Register::RBP) => (depth, None),
            _ => (depth - by, frame),
        })
    }
}

fn is_signed(kind: OpKind) -> bool {
    matches!(kind, OpKind::Immediate8to64 | OpKind::Immediate32to64)
}
