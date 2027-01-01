//! The greatest depth under each function: its own, or that of what it calls where it calls it.

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::code::{At, Code, Unknown, WORD};
use crate::program::{Entry, Pointers};
use crate::runtime::{self, ONCE, Reached};

/// How deep a function goes, and where it calls what only its callers know: the functions that
/// format the values of a text that they made.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Depth {
    own: i64,
    value: Option<i64>,
}

impl Depth {
    /// This, or what calls `other` at `by` bytes.
    fn below(&mut self, other: Depth, by: i64) {
        self.own = self.own.max(by + other.own);
        self.value = self.value.max(other.value.map(|d| d + by));
    }
}

/// How many calls run already of each function that only so many can.
type Entered = BTreeMap<At, usize>;

pub struct Solver<'a> {
    code: &'a Code,
    pointers: &'a Pointers,
    /// The functions of each name of the runtime, and of each entry of the program.
    entries: HashMap<Entry, At>,
    /// How many calls of a function can be on the stack, where the program or the runtime sees to it.
    most: HashMap<At, usize>,
    formats: HashSet<At>,
    /// What of `most` each function reaches.
    meets: HashMap<At, HashSet<At>>,
    done: HashMap<(At, Entered), Result<Depth, Unknown>>,
    open: Vec<(At, Entered)>,
}

impl<'a> Solver<'a> {
    pub fn new(code: &'a Code, pointers: &'a Pointers) -> Solver<'a> {
        let names = || code.names.iter();
        let entries: HashMap<Entry, At> = names()
            .filter_map(|(at, n)| Some((Entry::of(n)?, *at)))
            .collect();
        let handlers = pointers.places.iter();
        let handlers = handlers.filter_map(|(e, n)| Some((*entries.get(e)?, *n)));
        let most = names()
            .filter(|(_, n)| ONCE.contains(&n.as_str()))
            .map(|(at, _)| (*at, 1))
            .chain(
                names()
                    .filter(|(_, n)| runtime::of_keys(n))
                    .map(|(at, _)| (*at, pointers.nested)),
            )
            .chain(names().filter_map(|(at, n)| Some((*at, runtime::halves(n)?))))
            .chain(names().filter_map(|(at, n)| {
                let held = runtime::of_parts(n)?;
                let held = held.iter().any(|c| pointers.in_keys.contains(c));
                (!held).then_some((*at, 0))
            }))
            .chain(handlers)
            .collect();
        let formats = names().filter(|(_, n)| runtime::formats(n));
        let mut out = Solver {
            code,
            pointers,
            entries,
            most,
            formats: formats.map(|(at, _)| *at).collect(),
            meets: HashMap::new(),
            done: HashMap::new(),
            open: Vec::new(),
        };
        out.meet();
        out
    }

    /// The bytes of stack that the program needs from its first instruction.
    pub fn bound(&mut self) -> Result<u64, Unknown> {
        let start = self.code.names.iter().find(|(_, n)| *n == "_start");
        let (at, _) = start.ok_or("the program has no `_start`")?;
        let depth = self.depth(*at, &Entered::new())?;
        // Nothing calls the first function, so it has no return address.
        Ok((depth.own - WORD).cast_unsigned())
    }

    fn name(&self, at: At) -> &'a str {
        &self.code.names[&at]
    }

    fn meet(&mut self) {
        let mut callers: HashMap<At, Vec<At>> = HashMap::new();
        for at in self.code.names.keys() {
            let Ok(body) = &self.code.bodies[at] else {
                continue;
            };
            let mut to: HashSet<At> = body.calls.iter().filter_map(|c| c.to).collect();
            if body.calls.iter().any(|c| c.to.is_none())
                && let Ok(reached) = self.through(*at)
            {
                to.extend(reached);
            }
            to.extend(self.given(*at));
            for to in to {
                callers.entry(to).or_default().push(*at);
            }
        }
        for at in self.most.keys() {
            let mut todo = vec![*at];
            while let Some(f) = todo.pop() {
                if self.meets.entry(f).or_default().insert(*at) {
                    todo.extend(callers.get(&f).into_iter().flatten());
                }
            }
        }
    }

    fn places(&self, of: &[Entry]) -> Vec<At> {
        of.iter()
            .filter_map(|e| self.entries.get(e))
            .copied()
            .collect()
    }

    /// Whether one more call of `to` can be on the stack.
    fn may(&self, to: At, entered: &Entered) -> bool {
        let most = self.most.get(&to);
        most.is_none_or(|most| entered.get(&to).copied().unwrap_or(0) < *most)
    }

    /// What a call through a pointer in `function` reaches.
    fn through(&self, function: At) -> Result<Vec<At>, Unknown> {
        let name = self.name(function);
        if let Some(e) = Entry::of(name) {
            let to = self.places(self.pointers.by_value(e));
            return match to.is_empty() {
                true => Err(format!(
                    "`{name}` calls a function that the program never names"
                )),
                false => Ok(to),
            };
        }
        let reached = runtime::through(name);
        let reached = reached.ok_or_else(|| format!("`{name}` calls through a pointer"))?;
        Ok(match reached {
            Reached::Abort => self.places(&self.pointers.abort),
            Reached::Alloc => self.places(&self.pointers.alloc),
            Reached::Given(is) => self.places(&self.pointers.given(is)),
            Reached::Named(is) => {
                let named = self.code.names.iter().filter(|(_, n)| is(n));
                named.map(|(at, _)| *at).collect()
            }
        })
    }

    /// The functions that format a value and whose address `function` takes, in its code or in a
    /// constant that its code names.
    fn given(&self, function: At) -> HashSet<At> {
        let mut found = HashSet::new();
        if runtime::writes_values(self.name(function)) {
            return found;
        }
        for at in self.code.taken.get(&function).into_iter().flatten() {
            if self.formats.contains(at) {
                found.insert(*at);
            } else if !self.code.is_code(*at) {
                found.extend(self.listed(*at).filter(|f| self.formats.contains(f)));
            }
        }
        found
    }

    /// The functions in the constant at `at`: the methods of a value of a trait, after how to drop
    /// it, its size and its alignment, or a list of pairs of a value and its function.
    fn listed(&self, at: u64) -> impl Iterator<Item = At> {
        let word = |n: u64| self.code.word(at.checked_add(8 * n)?);
        let drops = word(0).is_some_and(|d| d == 0 || self.code.names.contains_key(&d));
        let aligned = word(2).is_some_and(|a| matches!(a, 1 | 2 | 4 | 8 | 16));
        let (first, by) = if drops && aligned { (3, 1) } else { (1, 2) };
        (0..)
            .map_while(move |k| self.code.word(at.checked_add(8 * (first + by * k))?))
            .take_while(|f| self.code.names.contains_key(f))
    }

    fn depth(&mut self, function: At, entered: &Entered) -> Result<Depth, Unknown> {
        let met = self.meets.get(&function);
        let met = |at: &At| met.is_some_and(|m| m.contains(at));
        let of = entered.iter().filter(|(at, _)| met(at));
        let key = (function, of.map(|(at, n)| (*at, *n)).collect());
        if let Some(from) = self.open.iter().position(|k| *k == key) {
            let around = self.open[from..].iter().map(|(f, _)| *f).chain([function]);
            return Err(self.cycle(around));
        }
        if let Some(done) = self.done.get(&key) {
            return done.clone();
        }
        self.open.push(key.clone());
        let found = self.whole(function, key.1.clone());
        self.open.pop();
        self.done.insert(key, found.clone());
        found
    }

    /// Says what is around a cycle: the program's own functions, where it has any.
    fn cycle(&self, around: impl Iterator<Item = At>) -> Unknown {
        let all: Vec<&str> = around.map(|at| self.name(at)).collect();
        let own: Vec<&str> = all
            .iter()
            .copied()
            .filter(|n| Entry::of(n).is_some())
            .collect();
        let said = if own.is_empty() { all } else { own };
        let said: Vec<String> = said.iter().map(|n| format!("`{}`", plain(n))).collect();
        format!("{} can run again inside itself", said.join(", then "))
    }

    fn whole(&mut self, function: At, mut entered: Entered) -> Result<Depth, Unknown> {
        let name = self.name(function);
        if self.most.contains_key(&function) {
            *entered.entry(function).or_default() += 1;
        }
        let code = self.code;
        let body = code.bodies[&function].as_ref().map_err(Clone::clone)?;
        let mut out = Depth {
            own: body.deepest,
            ..Depth::default()
        };
        for call in &body.calls {
            let by = if call.tail {
                call.depth - WORD
            } else {
                call.depth
            };
            let to = match call.to {
                Some(to) => vec![to],
                None => self.through(function)?,
            };
            if call.to.is_none() && runtime::writes_values(name) {
                out.value = out.value.max(Some(by));
            }
            for to in to {
                if self.may(to, &entered) {
                    out.below(self.depth(to, &entered)?, by);
                }
            }
        }
        if name == runtime::PANICS {
            out.value = None;
        }
        if let Some(by) = out.value {
            for value in self.given(function) {
                if runtime::carries(self.name(value)) {
                    return Err(format!("`{name}` puts a text into a text"));
                }
                out.below(self.depth(value, &entered)?, by);
            }
            if runtime::formats(name) && !runtime::carries(name) {
                out.value = None;
            }
        }
        Ok(out)
    }
}

/// A function of the program as its source names it.
fn plain(name: &str) -> &str {
    match Entry::of(name) {
        Some(e) => name
            .splitn(if e.c { 4 } else { 3 }, '.')
            .last()
            .unwrap_or(name),
        None => name,
    }
}
