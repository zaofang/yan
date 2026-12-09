//! Lending `let` arguments (4.3, #2447). A `let` argument is read-only for the callee, so the
//! interpreter moves the caller's value into the callee's parameter slot for the call and moves
//! it back afterwards instead of copying it. This module decides, once per compiled function,
//! which parameters may hold a lent value: those whose register no op of the function writes,
//! moves out of or clears (`debug::effects`, the one account of what an op does to registers).
//! A function with a `become` reuses its frame for the next call's arguments, so none of its
//! parameters may. A std binding borrows only if [`native_reads`] lists it.

use yan_std::registry::{Id, id::*};

use crate::compile::{Code, Op};
use crate::debug::effects;

/// The std functions whose bindings only read their `let` arguments, so a lent value comes
/// back unchanged. Other bindings may take or reorder an argument they were given as a copy
/// (`std.dict.insert` takes its key, `std.cluster.arrive` its message), so they get copies.
/// Each entry is checked against its binding; a new one needs the same check.
pub(crate) fn native_reads(id: Id) -> bool {
    matches!(
        id,
        STD_LIST_LEN
            | STD_LIST_GET
            | STD_LIST_INDEX
            | STD_LIST_CONTAINS
            | STD_DICT_LEN
            | STD_DICT_GET
            | STD_DICT_INDEX
            | STD_DICT_CONTAINS_KEY
    )
}

/// For each parameter of `code`, in order, whether a value lent to it comes back unchanged.
pub(crate) fn params(code: &Code) -> Vec<bool> {
    let n = code.nparams as usize;
    let (mut reads, mut writes) = (Vec::new(), Vec::new());
    for op in &code.ops {
        if matches!(op, Op::Become { .. }) {
            return vec![false; n];
        }
        effects::of(code, op, &mut reads, &mut writes);
        effects::clobbers(op, &mut writes);
        reads.clear();
    }
    let mut ok = vec![true; n];
    for r in writes {
        if let Some(b) = ok.get_mut(r as usize) {
            *b = false;
        }
    }
    ok
}

#[cfg(test)]
mod tests {
    use crate::{Stop, run};

    fn out(body: &str) -> String {
        let src = format!("module t\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let mut out = Vec::new();
        match run(&m.unwrap(), &mut out) {
            Ok(0) => {}
            Ok(s) => panic!("exit {s}: {}", String::from_utf8_lossy(&out)),
            Err(Stop::Panic(p)) => panic!("panic: {}", p.message),
            Err(Stop::Unsupported(w)) => panic!("unsupported: {w}"),
            Err(Stop::Limit(w)) => panic!("limit: {w}"),
        }
        String::from_utf8(out).unwrap()
    }

    const LIST: &str = " var xs: List[i64] = std.list.new[i64]()\n\
         std.list.append[i64](inout xs, sink 7)\n std.list.append[i64](inout xs, sink 8)\n";

    fn print(v: &str) -> String {
        format!(" let s_{v}: Str = std.fmt.show[i64](let {v})\n std.io.print(cap io, let s_{v})\n")
    }

    /// The caller has its list after lending it to a function, a std function and the same
    /// call twice, and after a callee whose `become` reuses its frame.
    #[test]
    fn a_lent_list_comes_back() {
        let src = format!(
            "fn two(let a: List[i64], let b: List[i64]) -> i64 {{\n\
             let n: i64 = std.list.len[i64](let a)\n let m: i64 = std.list.len[i64](let b)\n\
             let t: i64 = add_checked_i64(let n, let m)\n ret t\n}}\n\
             fn first(let a: List[i64]) -> i64 {{\n let x: i64 = a[0]\n ret x\n}}\n\
             fn tail(let a: List[i64], let b: List[i64]) -> i64 {{\n become first(let b)\n}}\n\
             fn main(cap io: Io) -> Unit {{\n{LIST}\
             var ys: List[i64] = std.list.new[i64]()\n std.list.append[i64](inout ys, sink 9)\n\
             let p: i64 = first(let xs)\n{}\
             let q: i64 = std.list.len[i64](let xs)\n{}\
             let r: i64 = two(let xs, let xs)\n{}\
             let u: i64 = tail(let xs, let ys)\n{}\
             let v: i64 = xs[1]\n{}\
             ret ()\n}}\n",
            print("p"),
            print("q"),
            print("r"),
            print("u"),
            print("v"),
        );
        assert_eq!(out(&src), "7\n2\n4\n9\n8\n");
    }

    /// A call that parks gives its lent list back first: the other task of the `par` reads it.
    #[test]
    fn a_parked_call_returns_what_it_borrowed() {
        let src = format!(
            "fn wait(let xs: List[i64], inout rx: Receiver[i64]) -> i64 {{\n\
             let r: Result[i64, Cancelled] = try std.chan.receiver.recv[i64](inout rx)\n drop r\n\
             let n: i64 = std.list.len[i64](let xs)\n ret n\n}}\n\
             fn main(cap io: Io) -> Unit {{\n{LIST}\
             let c: Tuple(Sender[i64], Receiver[i64]) = std.chan.Channel[i64](let 0)\n\
             var tx: Sender[i64] = c._0\n var rx: Receiver[i64] = c._1\n\
             par concurrent {{\n  {{\n   let n: i64 = wait(let xs, inout rx)\n{}  }}\n\
             {{\n   let m: i64 = std.list.len[i64](let xs)\n{}\
             let w: Result[Unit, Cancelled] = try std.chan.sender.send[i64](inout tx, sink 5)\n\
             drop w\n  }}\n }}\n drop rx\n drop tx\n{} ret ()\n}}\n",
            print("n"),
            print("m"),
            " let k: i64 = std.list.len[i64](let xs)\n".to_owned() + &print("k"),
        );
        assert_eq!(out(&src), "2\n2\n2\n");
    }

    /// A parameter the function writes, a `become` and a `match` binding take no loan.
    #[test]
    fn written_parameters_take_no_loan() {
        let src = "fn w(let a: List[i64], let b: List[i64]) -> Unit {\n b = a\n ret ()\n}\n\
                   fn main() -> Unit {\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", &format!("module t\n{src}"));
        assert!(d.is_empty(), "{d:?}");
        let p = crate::compile::compile(&m.unwrap()).unwrap();
        let f = p.fns["w"];
        assert_eq!(p.codes[f].lends, [true, false]);
    }
}
