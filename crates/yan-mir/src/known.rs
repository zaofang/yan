//! Calls of a function value that its caller knows, inside a plain `par` (RFC 0278, #1632). The
//! items of a `par for` are calls of its body, which reaches `std.sched.par_map` as a function
//! value, and an arm that calls an unknown function stays inline (RFC 0086 D5). So a function that
//! forks and calls a parameter in its arms, itself or through a function it hands the parameter
//! to, is copied for each function it is given, and the copy calls that one directly.

use std::collections::{HashMap, HashSet};

use crate::co::uses_defs;
use crate::*;

/// Which function each parameter of a copy is, in the parameters' order.
type Given = Vec<(Local, FuncId)>;

/// What the function values of a function come from: each local that one copy defines, and what it copies.
struct Held {
    params: u32,
    defs: HashMap<Local, Option<Operand>>,
    given: Given,
}

impl Held {
    fn of(f: &Func, given: &Given) -> Held {
        let mut defs: HashMap<Local, Option<Operand>> = HashMap::new();
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            for d in uses_defs(i).1 {
                let from = match i {
                    Inst::Copy { src, .. } if !defs.contains_key(&d) => Some(src.clone()),
                    _ => None,
                };
                defs.insert(d, from);
            }
        }
        Held {
            params: f.params,
            defs,
            given: given.clone(),
        }
    }

    /// The parameter that `o` is, or what it is a copy of.
    fn source(&self, o: &Operand) -> Option<Operand> {
        let Operand::Local(l) = o else {
            return Some(o.clone());
        };
        match self.defs.get(l) {
            None => (*l < self.params).then(|| o.clone()),
            Some(from) => self.source(from.as_ref()?),
        }
    }

    fn function(&self, o: &Operand) -> Option<FuncId> {
        match self.source(o)? {
            Operand::Func(g) => Some(g),
            Operand::Local(l) => self.given.iter().find(|(p, _)| *p == l).map(|(_, g)| *g),
            _ => None,
        }
    }

    fn param(&self, o: &Operand) -> Option<Local> {
        match self.source(o)? {
            Operand::Local(l) => Some(l),
            _ => None,
        }
    }
}

/// The parameters that each function calls, itself or through a function it gives them to.
fn called_params(p: &Program) -> Vec<Vec<Local>> {
    let held: Vec<Held> = (p.funcs.iter())
        .map(|f| Held::of(f, &Given::new()))
        .collect();
    let mut called: Vec<HashSet<Local>> = (p.funcs.iter().zip(&held))
        .map(|(f, held)| {
            let codes = f.blocks.iter().flat_map(|b| {
                let insts = b.insts.iter().filter_map(|i| match i {
                    Inst::CallIndirect { code, .. } => Some(code),
                    _ => None,
                });
                let last = match &b.term {
                    Term::TailCallIndirect { code, .. } => Some(code),
                    _ => None,
                };
                insts.chain(last)
            });
            codes.filter_map(|c| held.param(c)).collect()
        })
        .collect();
    loop {
        let mut more = Vec::new();
        for (g, f) in p.funcs.iter().enumerate() {
            for (_, _, h, args) in calls(f) {
                for l in &called[h as usize] {
                    if let Some(l) = held[g].param(&args[*l as usize])
                        && !called[g].contains(&l)
                    {
                        more.push((g, l));
                    }
                }
            }
        }
        if more.is_empty() {
            break;
        }
        for (g, l) in more {
            called[g].insert(l);
        }
    }
    let sorted = |c: HashSet<Local>| {
        let mut v: Vec<Local> = c.into_iter().collect();
        v.sort_unstable();
        v
    };
    called.into_iter().map(sorted).collect()
}

/// The calls of `f` by name: the block, the instruction or the block's end, the function and the arguments.
fn calls(f: &Func) -> impl Iterator<Item = (usize, Option<usize>, FuncId, &Vec<Operand>)> {
    f.blocks.iter().enumerate().flat_map(|(b, blk)| {
        let insts = blk
            .insts
            .iter()
            .enumerate()
            .filter_map(move |(k, i)| match i {
                Inst::Call { func, args, .. } => Some((b, Some(k), *func, args)),
                _ => None,
            });
        let last = match &blk.term {
            Term::TailCall { func, args } => Some((b, None, *func, args)),
            _ => None,
        };
        insts.chain(last)
    })
}

/// Copies the functions that fork, and those in `specialized`, for what they are given.
pub(crate) fn run(p: &mut Program, specialized: &HashSet<FuncId>) {
    let forks = |f: &Func| {
        let mut insts = f.blocks.iter().flat_map(|b| &b.insts);
        insts.any(|i| matches!(i, Inst::Arm(ArmEvent::Fork)))
    };
    if specialized.is_empty() && !p.funcs.iter().any(forks) {
        return;
    }
    let called = called_params(p);
    let roots: Vec<bool> = (p.funcs.iter().zip(&called).enumerate())
        .map(|(g, (f, c))| !c.is_empty() && (forks(f) || specialized.contains(&(g as FuncId))))
        .collect();
    let originals = p.funcs.len();
    // Of each function, what it was copied for, and nothing of an original.
    let mut given_of: Vec<Given> = vec![Given::new(); originals];
    let mut copies: HashMap<(FuncId, Given), FuncId> = HashMap::new();
    let mut g = 0;
    // A copy is appended, so its own calls are looked at in turn. There is an end to them: a copy is of an original, for
    // functions that the program has.
    while g < p.funcs.len() {
        let held = Held::of(&p.funcs[g], &given_of[g]);
        let mut wanted = Vec::new();
        for (b, k, h, args) in calls(&p.funcs[g]) {
            // An original calls a copy to enter a `par`, and a copy does to go on with what it knows. What calls one
            // already was copied from an original that does.
            if h as usize >= originals || (g < originals && !roots[h as usize]) {
                continue;
            }
            let given: Given = (called[h as usize].iter())
                .filter_map(|l| held.function(&args[*l as usize]).map(|f| (*l, f)))
                .collect();
            if !given.is_empty() {
                wanted.push((b, k, h, given));
            }
        }
        for (b, k, h, given) in wanted {
            let id = *copies.entry((h, given)).or_insert_with_key(|(h, given)| {
                let copy = copy(&p.funcs, *h, given);
                p.funcs.push(copy);
                given_of.push(given.clone());
                p.funcs.len() as FuncId - 1
            });
            let blk = &mut p.funcs[g].blocks[b];
            match (k, &mut blk.term) {
                (None, Term::TailCall { func, .. }) => *func = id,
                (Some(k), _) => {
                    if let Inst::Call { func, .. } = &mut blk.insts[k] {
                        *func = id;
                    }
                }
                _ => unreachable!("a call found above"),
            }
        }
        g += 1;
    }
}

/// The functions of which the program runs copies alone. One that only such functions call, itself among them, is one too.
pub(crate) fn replaced(p: &Program) -> HashSet<usize> {
    let copied: HashSet<&str> = (p.funcs.iter())
        .flat_map(|f| f.name.match_indices("$of.").map(|(at, _)| &f.name[..at]))
        .collect();
    let mut out: HashSet<usize> = (0..p.funcs.len())
        .filter(|g| copied.contains(p.funcs[*g].name.as_str()))
        .collect();
    if out.is_empty() {
        return out;
    }
    let used: Vec<HashSet<usize>> = (p.funcs.iter())
        .map(|f| {
            let operands = f.blocks.iter().flat_map(|b| {
                let insts = b.insts.iter().flat_map(validate::operands);
                insts.chain(validate::term_operands(&b.term))
            });
            let values = operands.filter_map(|o| match o {
                Operand::Func(h) => Some(*h as usize),
                _ => None,
            });
            calls(f)
                .map(|(_, _, h, _)| h as usize)
                .chain(values)
                .collect()
        })
        .collect();
    loop {
        let run = (used.iter().enumerate())
            .filter(|(f, _)| !out.contains(f))
            .flat_map(|(_, u)| u)
            .copied()
            .collect::<HashSet<_>>();
        let n = out.len();
        out.retain(|g| !run.contains(g));
        if out.len() == n {
            return out;
        }
    }
}

/// `h` with a direct call in place of each call of a parameter that `given` knows.
fn copy(funcs: &[Func], h: FuncId, given: &Given) -> Func {
    let mut f = funcs[h as usize].clone();
    let held = Held::of(&f, given);
    for (_, g) in given {
        f.name = format!("{}$of.{}", f.name, funcs[*g as usize].name);
    }
    for b in &mut f.blocks {
        for i in &mut b.insts {
            if let Inst::CallIndirect {
                dst, code, args, ..
            } = i
                && let Some(func) = held.function(code)
            {
                *i = Inst::Call {
                    dst: std::mem::take(dst),
                    func,
                    args: std::mem::take(args),
                };
            }
        }
        if let Term::TailCallIndirect { code, args, .. } = &mut b.term
            && let Some(func) = held.function(code)
        {
            b.term = Term::TailCall {
                func,
                args: std::mem::take(args),
            };
        }
    }
    f
}
