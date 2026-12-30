//! Loads and stores of a [`Cell`]: a scalar narrower than its register is extended from, or cut
//! to, the cell's bytes.

use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use yan_mir::{Cell, Ty};

use crate::Gen;

/// An access that never traps, aligned unless a packed record holds the cell.
fn flags(at: Cell) -> MemFlagsData {
    let mut f = MemFlagsData::trusted();
    if at.align < at.size {
        f = MemFlagsData::new().with_notrap();
    }
    f
}

impl Gen<'_, '_> {
    /// The value of type `t`, kept in a register of type `c`, in cell `at` of the block at `p`.
    /// A `bool` is the cell's first byte.
    pub(crate) fn load_cell(&mut self, t: Ty, c: types::Type, p: Value, at: Cell) -> Value {
        let (flags, off) = (flags(at), at.offset as i32);
        let ins = self.b.ins();
        match (at.size, at.sign_extends(t)) {
            _ if c != types::I64 => ins.load(c, flags, p, off),
            (1, true) => ins.sload8(c, flags, p, off),
            (1, false) => ins.uload8(c, flags, p, off),
            (2, true) => ins.sload16(c, flags, p, off),
            (2, false) => ins.uload16(c, flags, p, off),
            (4, true) => ins.sload32(flags, p, off),
            (4, false) => ins.uload32(flags, p, off),
            _ => ins.load(c, flags, p, off),
        }
    }

    pub(crate) fn store_cell(&mut self, v: Value, p: Value, at: Cell) {
        let (flags, off) = (flags(at), at.offset as i32);
        let wide = self.b.func.dfg.value_type(v) == types::I64;
        let ins = self.b.ins();
        match at.size {
            1 if wide => ins.istore8(flags, v, p, off),
            2 if wide => ins.istore16(flags, v, p, off),
            4 if wide => ins.istore32(flags, v, p, off),
            _ => ins.store(flags, v, p, off),
        };
    }
}

#[cfg(test)]
mod tests {
    use crate::{Jit, compile_with};

    /// Narrow stores leave their neighbours alone, bytes are little endian, and a load extends by
    /// the sign of a type of the cell's size and by zero otherwise. A wrong value exits the test
    /// binary with 101.
    #[test]
    fn narrow_cells_read_back() {
        let checks = [
            ("u8", "[+0:1]", "255"),
            ("u8", "[+1:1]", "0"),
            ("i8", "[+0:1]", "-1"),
            ("i16", "[+2:2]", "-2"),
            ("u16", "[+2:2]", "65534"),
            ("i64", "[+2:2]", "65534"),
            ("i32", "[+4:4]", "-3"),
            ("u32", "[+4:4]", "4294967293"),
            ("u64", "[0]", "18446744065119486207"),
        ];
        let mut locals = String::new();
        let mut body = String::new();
        for (i, (t, cell, want)) in checks.iter().enumerate() {
            let (v, ok, bb) = (2 * i + 1, 2 * i + 2, i + 3);
            locals += &format!("  local %{v}: {t}\n  local %{ok}: bool\n");
            body += &format!(
                "  %{v} = load %0{cell}\n  %{ok} = {t}.eq %{v}, {want}\n  br %{ok}, bb{bb}, bb1\nbb{bb}:\n"
            );
        }
        let text = format!(
            "mir 1\nmain fn0\n\nfn 0 \"main\"() -> (unit) {{\n  local %0: ptr\n{locals}bb0:\n  \
             %0 = rt.alloc(1)\n  store %0[0], -1\n  store %0[+1:1], 0\n  store %0[+2:2], -2\n  \
             store %0[+4:4], -3\n  br true, bb2, bb1\nbb1:\n  panic \"unreachable\"\nbb2:\n{body}  ret ()\n}}\n"
        );
        let p = yan_mir::Program::parse(&text).expect("parses");
        for jit in [Jit::Eager, Jit::Lazy] {
            compile_with(&p, jit).expect("compiles").run();
        }
    }
}
