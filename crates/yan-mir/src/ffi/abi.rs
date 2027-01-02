//! Where the arguments and the result of a C call go when a record crosses by value (12.5, RFC 0083
//! D8), when C reads them with `va_arg` (12.3), or when some go on the stack: the registers and the
//! stack words of the System V x86-64, AAPCS64 and Windows x64 conventions. Printed MIR and the
//! interpreter both follow it, so neither backend knows an ABI.

use yan_core::target::{Arch, Os, Target};
use yan_rt::ffi::record::{FLOATS_AT, MEMORY, RESULT_AT, STACK, STACK_AT};
use yan_rt::ffi::views::{CScalar, Elem};
use yan_rt::ffi::{FLOATS, INTS, Returns};

/// A C calling convention.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abi {
    SysV,
    /// With `apple`, declared arguments on the stack are packed, which is refused, and those of a
    /// C variadic past the declared ones all go there, eight bytes each.
    Aapcs {
        apple: bool,
    },
    /// An argument's place alone says where it goes, so each is a [`Loc::Int`] or on the stack:
    /// the runtime puts the word of a register's place into the floating register too.
    Win64,
}

impl Abi {
    /// That of the target, where records by value are supported.
    pub fn current() -> Option<Abi> {
        let t = Target::current();
        match (t.os, t.arch) {
            (Os::Windows, Arch::Amd64) => Some(Abi::Win64),
            (Os::Linux | Os::Macos, Arch::Amd64) => Some(Abi::SysV),
            (Os::Linux, Arch::Arm64) => Some(Abi::Aapcs { apple: false }),
            (Os::Macos, Arch::Arm64) => Some(Abi::Aapcs { apple: true }),
            _ => None,
        }
    }

    pub fn int_regs(self) -> usize {
        match self {
            Abi::SysV => 6,
            Abi::Aapcs { .. } => INTS,
            Abi::Win64 => 4,
        }
    }
}

/// Where C reads or leaves eight bytes: an integer register, a floating one, or a stack word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Loc {
    Int(usize),
    Float(usize),
    Stack(usize),
}

impl Loc {
    /// The word of the block of `yan_rt::ffi::record` that holds it.
    pub fn word(self) -> usize {
        match self {
            Loc::Int(i) => i,
            Loc::Float(i) => FLOATS_AT + i,
            Loc::Stack(i) => STACK_AT + i,
        }
    }
}

/// The eight bytes at `offset` of a record, or what is left of it there, and their place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Piece {
    pub offset: usize,
    pub loc: Loc,
}

/// What one C parameter is.
#[derive(Clone, Copy, Debug)]
pub enum Param<'a> {
    /// This many integer registers.
    Int(usize),
    Float,
    Record(&'a Elem),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Arg {
    /// A scalar, at the first of its places.
    At(Loc),
    Pieces(Vec<Piece>),
    /// The address of a copy of the record.
    Address(Loc),
}

/// Where a result that is a record comes back.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Back {
    Pieces(Vec<Piece>),
    /// C writes it where the call says; `hidden` when that address is the first integer argument.
    Memory {
        hidden: bool,
    },
}

/// The places of one call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Places {
    pub args: Vec<Arg>,
    /// The stack words of the arguments.
    pub stack: usize,
    pub record: Option<Back>,
    /// How the runtime reads the result registers.
    pub returns: Returns,
}

struct Free {
    abi: Abi,
    ints: usize,
    floats: usize,
    stack: usize,
}

impl Places {
    /// The words of the block of the call.
    pub fn words(&self) -> usize {
        STACK_AT + self.stack
    }

    /// The word of the block that says where C writes the result, if it is in memory.
    pub fn result_at(&self) -> Option<usize> {
        match self.record {
            Some(Back::Memory { hidden: true }) => Some(0),
            Some(Back::Memory { hidden: false }) => Some(RESULT_AT),
            _ => None,
        }
    }
}

impl Free {
    fn push(&mut self) -> Loc {
        self.stack += 1;
        Loc::Stack(self.stack - 1)
    }

    fn int(&mut self) -> Loc {
        if self.ints < self.abi.int_regs() {
            self.ints += 1;
            return Loc::Int(self.ints - 1);
        }
        self.push()
    }

    fn float(&mut self) -> Loc {
        if self.abi == Abi::Win64 {
            return self.int();
        }
        if self.floats < FLOATS {
            self.floats += 1;
            return Loc::Float(self.floats - 1);
        }
        self.push()
    }

    /// `classes` in registers when all of them fit, else all on the stack.
    fn pieces(&mut self, size: usize, classes: Option<&[Class]>) -> Vec<Piece> {
        let whole = vec![Class::Int; size.div_ceil(8)];
        let count = |c| {
            classes
                .iter()
                .flat_map(|cs| cs.iter())
                .filter(|x| **x == c)
                .count()
        };
        let (ints, floats) = (count(Class::Int), count(Class::Float));
        let fits = self.ints + ints <= self.abi.int_regs() && self.floats + floats <= FLOATS;
        let regs = classes.filter(|_| fits);
        if let (None, Some(_), Abi::Aapcs { .. }) = (regs, classes, self.abi) {
            // Once a record of a kind goes to the stack, so does every later argument of the kind.
            match ints > 0 {
                true => self.ints = self.abi.int_regs(),
                false => self.floats = FLOATS,
            }
        }
        let place = |(i, c): (usize, &Class)| Piece {
            offset: 8 * i,
            loc: match (regs, c) {
                (None, _) => self.push(),
                (_, Class::Int) => self.int(),
                (_, Class::Float) => self.float(),
            },
        };
        regs.unwrap_or(&whole)
            .iter()
            .enumerate()
            .map(place)
            .collect()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Class {
    Int,
    Float,
}

/// The class of each eight bytes of `e` when registers take it.
fn classes(abi: Abi, e: &Elem) -> Option<Vec<Class>> {
    let word = |k: usize| {
        let mut fields = e.fields.iter().filter(|f| f.offset / 8 == k);
        match fields.any(|f| f.c != CScalar::F64) {
            true => Class::Int,
            false => Class::Float,
        }
    };
    let words = 0..e.size.div_ceil(8);
    match abi {
        Abi::SysV => {
            let aligned = e.fields.iter().all(|f| f.offset % f.c.size() == 0);
            (e.size <= 16 && aligned).then(|| words.map(word).collect())
        }
        // One to four `double`s and nothing else.
        Abi::Aapcs { .. } if e.fields.iter().all(|f| f.c == CScalar::F64) && e.size <= 32 => {
            Some(vec![Class::Float; words.len()])
        }
        Abi::Aapcs { .. } => (e.size <= 16).then(|| vec![Class::Int; words.len()]),
        Abi::Win64 => matches!(e.size, 1 | 2 | 4 | 8).then(|| vec![Class::Int]),
    }
}

/// The places of a call with `params`, the first `declared` of which C's prototype names, whose
/// result is `record`, or an `f64` when `float`.
pub fn places(
    abi: Abi,
    params: &[Param],
    declared: usize,
    record: Option<&Elem>,
    float: bool,
) -> Result<Places, String> {
    let mut free = Free {
        abi,
        ints: 0,
        floats: 0,
        stack: 0,
    };
    let ret = record.map(|e| match classes(abi, e) {
        None => {
            let hidden = matches!(abi, Abi::SysV | Abi::Win64);
            free.ints += usize::from(hidden);
            Back::Memory { hidden }
        }
        Some(cs) => {
            let mut back = Free {
                abi,
                ints: 0,
                floats: 0,
                stack: 0,
            };
            Back::Pieces(back.pieces(e.size, Some(&cs)))
        }
    });
    let mut args = Vec::new();
    let apple = abi == Abi::Aapcs { apple: true };
    let mut packed = false;
    for (k, p) in params.iter().enumerate() {
        if apple && k == declared {
            packed = free.stack > 0;
            (free.ints, free.floats) = (abi.int_regs(), FLOATS);
        }
        args.push(match p {
            Param::Int(n) => {
                let first = free.int();
                for _ in 1..*n {
                    free.int();
                }
                Arg::At(first)
            }
            Param::Float => Arg::At(free.float()),
            Param::Record(e) => match (classes(abi, e), abi) {
                (None, Abi::Aapcs { .. } | Abi::Win64) => Arg::Address(free.int()),
                (cs, _) => Arg::Pieces(free.pieces(e.size, cs.as_deref())),
            },
        });
    }
    packed |= apple && declared == params.len() && free.stack > 0;
    if packed || free.stack > STACK {
        return Err("an extern call with this many arguments".into());
    }
    if record.is_some_and(|e| e.size > 8 * MEMORY) {
        return Err("an extern call with a result this large".into());
    }
    let returns = match &ret {
        None if float => Returns::Floats,
        None => Returns::Ints,
        Some(Back::Memory { hidden: true }) => Returns::Ints,
        Some(Back::Memory { hidden: false }) => Returns::Memory,
        Some(Back::Pieces(ps)) => match (ps[0].loc, ps.last().map(|p| p.loc)) {
            (Loc::Int(_), Some(Loc::Float(_))) => Returns::IntFloat,
            (Loc::Float(_), Some(Loc::Int(_))) => Returns::FloatInt,
            (Loc::Float(_), _) => Returns::Floats,
            _ => Returns::Ints,
        },
    };
    Ok(Places {
        args,
        stack: free.stack,
        record: ret,
        returns,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use yan_rt::ffi::views::Field;

    fn record(size: usize, fields: &[(usize, CScalar)]) -> Elem {
        let field = |(word, &(offset, c)): (usize, &(usize, CScalar))| Field {
            word,
            offset,
            c,
            path: vec![format!("f{word}")],
            variants: Vec::new(),
        };
        Elem {
            words: fields.len(),
            size,
            fields: fields.iter().enumerate().map(field).collect(),
        }
    }

    const I32: CScalar = CScalar::Int {
        bytes: 4,
        signed: true,
    };
    const I64: CScalar = CScalar::Int {
        bytes: 8,
        signed: true,
    };
    const ARM: Abi = Abi::Aapcs { apple: false };

    fn locs(a: &Arg) -> Vec<Loc> {
        match a {
            Arg::At(l) | Arg::Address(l) => vec![*l],
            Arg::Pieces(ps) => ps.iter().map(|p| p.loc).collect(),
        }
    }

    #[test]
    fn sysv_takes_sixteen_bytes_in_registers_by_the_class_of_each_eight() {
        use Loc::{Float, Int, Stack};
        let mixed = record(16, &[(0, I32), (4, I32), (8, CScalar::F64)]);
        let big = record(24, &[(0, I64), (8, I64), (16, I64)]);
        let pair = record(16, &[(0, I64), (8, I64)]);
        let ps = [
            Param::Record(&mixed),
            Param::Record(&big),
            Param::Int(4),
            Param::Record(&pair),
            Param::Int(1),
            Param::Int(1),
        ];
        let p = places(Abi::SysV, &ps, ps.len(), Some(&big), false).expect("supported");
        assert_eq!(p.record, Some(Back::Memory { hidden: true }));
        let got: Vec<Vec<Loc>> = p.args.iter().map(locs).collect();
        // The address of the result takes the first register. The pair finds none left.
        assert_eq!(
            got,
            [
                vec![Int(1), Float(0)],
                vec![Stack(0), Stack(1), Stack(2)],
                vec![Int(2)],
                vec![Stack(3), Stack(4)],
                vec![Stack(5)],
                vec![Stack(6)],
            ]
        );
        assert_eq!((p.stack, p.returns), (7, Returns::Ints));
        // A record that finds one register left leaves it to a later argument.
        let ps = [Param::Int(5), Param::Record(&pair), Param::Int(1)];
        let p = places(Abi::SysV, &ps, ps.len(), None, false).expect("supported");
        assert_eq!(locs(&p.args[1]), [Stack(0), Stack(1)]);
        assert_eq!(locs(&p.args[2]), [Int(5)]);
    }

    #[test]
    fn aapcs_takes_doubles_apart_and_passes_a_large_record_by_address() {
        use Loc::{Float, Int, Stack};
        let three = record(
            24,
            &[(0, CScalar::F64), (8, CScalar::F64), (16, CScalar::F64)],
        );
        let mixed = record(16, &[(0, I32), (8, CScalar::F64)]);
        let big = record(24, &[(0, I64), (8, I64), (16, I64)]);
        let ps = [
            Param::Record(&three),
            Param::Record(&mixed),
            Param::Record(&big),
            Param::Int(4),
            Param::Record(&mixed),
            Param::Int(1),
        ];
        let p = places(ARM, &ps, ps.len(), Some(&three), false).expect("supported");
        let got: Vec<Vec<Loc>> = p.args.iter().map(locs).collect();
        assert_eq!(
            got,
            [
                vec![Float(0), Float(1), Float(2)],
                vec![Int(0), Int(1)],
                vec![Int(2)],
                vec![Int(3)],
                // One register is left: neither it nor a later argument takes it.
                vec![Stack(0), Stack(1)],
                vec![Stack(2)],
            ]
        );
        assert!(matches!(p.args[2], Arg::Address(_)));
        assert_eq!(p.returns, Returns::Floats);
        let p = places(ARM, &[], 0, Some(&big), false).expect("supported");
        assert_eq!(p.record, Some(Back::Memory { hidden: false }));
        assert_eq!(p.returns, Returns::Memory);
        let apple = Abi::Aapcs { apple: true };
        assert!(places(apple, &ps, ps.len(), None, false).is_err());
    }

    #[test]
    fn windows_counts_places_and_takes_a_record_of_a_registers_size_alone() {
        use Loc::{Int, Stack};
        let small = record(8, &[(0, I32), (4, I32)]);
        let pair = record(16, &[(0, I64), (8, I64)]);
        let ps = [
            Param::Float,
            Param::Record(&small),
            Param::Record(&pair),
            Param::Float,
            Param::Int(1),
        ];
        let p = places(Abi::Win64, &ps, ps.len(), Some(&pair), false).expect("supported");
        assert_eq!(p.record, Some(Back::Memory { hidden: true }));
        let got: Vec<Loc> = p.args.iter().flat_map(locs).collect();
        // The address of the result has the first place.
        assert_eq!(got, [Int(1), Int(2), Int(3), Stack(0), Stack(1)]);
        assert!(matches!(p.args[2], Arg::Address(_)));
        assert_eq!((p.stack, p.returns), (2, Returns::Ints));
        let p = places(Abi::Win64, &ps, ps.len(), Some(&small), false).expect("supported");
        assert_eq!(p.returns, Returns::Ints);
        assert_eq!(locs(&p.args[0]), [Int(0)]);
    }

    #[test]
    fn what_a_variadic_takes_past_its_declared_parameters() {
        use Loc::{Float, Int, Stack};
        let ps = [Param::Int(1), Param::Int(1), Param::Float, Param::Int(1)];
        let at = |abi| {
            let p = places(abi, &ps, 1, None, false).expect("supported");
            p.args.iter().flat_map(locs).collect::<Vec<_>>()
        };
        assert_eq!(at(Abi::SysV), [Int(0), Int(1), Float(0), Int(2)]);
        assert_eq!(at(ARM), [Int(0), Int(1), Float(0), Int(2)]);
        let apple = Abi::Aapcs { apple: true };
        assert_eq!(at(apple), [Int(0), Stack(0), Stack(1), Stack(2)]);
    }
}
