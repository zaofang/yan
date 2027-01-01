//! What the program's own calls through a pointer reach, from its MIR. The machine code says where
//! such a call is, and its function says what it can be: a function whose address the program
//! takes, with the slot types of the call.

use std::collections::{HashMap, HashSet};

use yan_mir::{FuncId, Inst, Operand, Program, RtFn, Term, Ty};

/// The slot types of a call's arguments and results.
type Slots = (Vec<Ty>, Vec<Ty>);

/// A function of the program in the executable: compiled code calls it, or the runtime does,
/// through its C entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Entry {
    pub func: FuncId,
    pub c: bool,
}

impl Entry {
    /// The function that the symbol `name` is for.
    pub fn of(name: &str) -> Option<Entry> {
        let rest = name.strip_prefix("yan.")?;
        let (c, rest) = match rest.strip_prefix("c.") {
            Some(rest) => (true, rest),
            None => (false, rest),
        };
        let func = rest.split_once('.')?.0.parse().ok()?;
        Some(Entry { func, c })
    }
}

#[derive(Default)]
pub struct Pointers {
    /// The handler of a panic, and those of `alloc`.
    pub abort: Vec<Entry>,
    pub alloc: Vec<Entry>,
    /// In how many places the program binds each handler of `alloc`. One runs under the handler
    /// outside it, so no more than this many of its calls are on the stack.
    pub places: HashMap<Entry, usize>,
    /// How many keys of dicts and sets lie in each other at most: a key of a dict, and what it is
    /// made of.
    pub nested: usize,
    /// The letters of the types in those keys that have no parts.
    pub in_keys: HashSet<char>,
    /// What each function can reach by a call through a pointer.
    by_value: HashMap<FuncId, Vec<Entry>>,
    /// What the program hands to each function of the runtime.
    given: HashMap<RtFn, Vec<Entry>>,
}

impl Pointers {
    pub fn of(p: &Program) -> Pointers {
        let mut out = Pointers::default();
        for s in &p.strings {
            if let Some((depth, of)) = key(s) {
                out.nested = out.nested.max(depth);
                out.in_keys.extend(of);
            }
        }
        let mut taken: HashMap<Slots, Vec<Entry>> = HashMap::new();
        let mut calls: Vec<HashSet<Slots>> = Vec::new();
        let mut next: Vec<HashSet<FuncId>> = Vec::new();
        for f in &p.funcs {
            let (mut slots, mut to) = (HashSet::new(), HashSet::new());
            for b in &f.blocks {
                for i in &b.insts {
                    let mut named = Vec::new();
                    for o in yan_mir::operands(i) {
                        match o {
                            Operand::CFunc(f) => named.push(Entry { func: *f, c: true }),
                            Operand::Func(f) => take(&mut taken, p, *f),
                            _ => {}
                        }
                    }
                    match i {
                        Inst::Call { func, .. } => drop(to.insert(*func)),
                        Inst::CallIndirect { params, ret, .. } => {
                            slots.insert((params.clone(), ret.clone()));
                        }
                        Inst::Rt {
                            f: RtFn::AbortBind, ..
                        } => out.abort.append(&mut named),
                        Inst::Rt {
                            f: RtFn::HeapBind, ..
                        } => {
                            for e in &named {
                                *out.places.entry(*e).or_default() += 1;
                            }
                            out.alloc.append(&mut named);
                        }
                        Inst::Rt { f, .. } => out.given.entry(*f).or_default().append(&mut named),
                        _ => {}
                    }
                }
                for o in yan_mir::term_operands(&b.term) {
                    if let Operand::Func(f) = o {
                        take(&mut taken, p, *f);
                    }
                }
                match &b.term {
                    Term::TailCall { func, .. } => drop(to.insert(*func)),
                    Term::TailCallIndirect { params, ret, .. } => {
                        slots.insert((params.clone(), ret.clone()));
                    }
                    _ => {}
                }
            }
            calls.push(slots);
            next.push(to);
        }
        // A release build puts a function's code into its callers, so what a function does counts
        // for everything that reaches it by plain calls.
        for f in 0..p.funcs.len() {
            let within = closure(&next, f as FuncId);
            let of = |g: &FuncId| *g as usize;
            let slots: HashSet<&Slots> = within.iter().flat_map(|g| &calls[of(g)]).collect();
            let mut by_value: Vec<Entry> = slots
                .into_iter()
                .flat_map(|s| taken.get(s).into_iter().flatten().copied())
                .collect();
            by_value.sort_unstable();
            by_value.dedup();
            out.by_value.insert(f as FuncId, by_value);
        }
        for list in [&mut out.abort, &mut out.alloc]
            .into_iter()
            .chain(out.given.values_mut())
        {
            list.sort_unstable();
            list.dedup();
        }
        out
    }

    /// What a call through a pointer in `f` reaches.
    pub fn by_value(&self, f: Entry) -> &[Entry] {
        self.by_value.get(&f.func).map_or(&[], Vec::as_slice)
    }

    /// What the program hands to the functions of the runtime that `is` picks.
    pub fn given(&self, is: fn(RtFn) -> bool) -> Vec<Entry> {
        let of = self.given.iter().filter(|(f, _)| is(**f));
        of.flat_map(|(_, list)| list).copied().collect()
    }
}

fn take(taken: &mut HashMap<Slots, Vec<Entry>>, p: &Program, f: FuncId) {
    let g = &p.funcs[f as usize];
    let params = g.locals[..g.params as usize].to_vec();
    let of = taken.entry((params, g.ret.clone())).or_default();
    let entry = Entry { func: f, c: false };
    if !of.contains(&entry) {
        of.push(entry);
    }
}

fn closure(next: &[HashSet<FuncId>], from: FuncId) -> HashSet<FuncId> {
    let mut found = HashSet::new();
    let mut todo = vec![from];
    while let Some(f) = todo.pop() {
        if found.insert(f) {
            todo.extend(&next[f as usize]);
        }
    }
    found
}

/// How deep the description of a key goes, as the runtime gets it (`yan_rt::map`), if `text` is
/// one: a letter for a type with no parts, and brackets around the parts of any other. And which
/// letters it has.
fn key(text: &str) -> Option<(usize, HashSet<char>)> {
    fn part(s: &mut &str, of: &mut HashSet<char>) -> Option<usize> {
        let first = s.chars().next()?;
        *s = &s[first.len_utf8()..];
        let end = match first {
            'i' | 'u' => {
                *s = s.trim_start_matches(|c: char| c.is_ascii_digit());
                return Some(1);
            }
            '(' => ')',
            '{' | '<' => {
                *s = s.split_once('|')?.1;
                if first == '{' { '}' } else { '>' }
            }
            _ => {
                of.insert(first);
                return first.is_ascii_alphabetic().then_some(1);
            }
        };
        let mut most = 0;
        loop {
            if let Some(rest) = s.strip_prefix(end) {
                *s = rest;
                return Some(most + 1);
            }
            match s.strip_prefix(';') {
                // The name of the next variant.
                Some(rest) if first == '<' => {
                    *s = match rest.starts_with(end) {
                        true => rest,
                        false => rest.split_once('|')?.1,
                    };
                }
                _ => most = most.max(part(s, of)?),
            }
        }
    }
    let mut rest = text;
    let mut of = HashSet::new();
    let depth = part(&mut rest, &mut of)?;
    rest.is_empty().then_some((depth, of))
}

#[cfg(test)]
mod tests {
    use super::key;

    #[test]
    fn the_depth_of_a_key() {
        for (text, found) in [
            ("s", Some((1, "s"))),
            ("i64", Some((1, ""))),
            ("(i64s)", Some((2, "s"))),
            ("{P|i64(s{Q|f})}", Some((4, "sf"))),
            ("<A|i64;B|(gs);>", Some((3, "gs"))),
            ("a text", None),
            ("", None),
        ] {
            let found = found.map(|(depth, of)| (depth, of.chars().collect()));
            assert_eq!(key(text), found, "{text}");
        }
    }
}
