//! Copying a closure (RFC 0173 D4). A closure is its code and an environment block. The block
//! records how to copy and how to drop what it owns: `closure_alloc` takes a copy thunk beside
//! the drop thunk, both made for the same shape, the captures the environment owns. A copy of
//! the closure (`clone_body` of a function value: a `let` capture of a closure, `copy`, an
//! `old_` snapshot) keeps the code and asks the runtime for a copy of the environment, which
//! copies the words and then runs the copy thunk on the new block. So a closure inside a
//! closure, to any depth, is copied with its ownership kept, and each copy is dropped by its
//! own drop thunk.

use super::actor::Thunk;
use super::*;

impl Fn<'_, '_> {
    /// Whether the environment of `c` owns a capture taken by `conv`, so its drop thunk drops
    /// it and its copy thunk copies it (R1419). It owns a `let` capture's copy, made when the
    /// closure is made, and, for a plain literal, a `sink` capture's value, which the capture
    /// moved in: a plain literal's body only reads its captures (E327, R816), so nothing else
    /// drops it (#4291). The body of a `once` literal may consume a `sink` capture (R816) and
    /// does not yet take the environment's ownership when it is called, so its `sink`
    /// captures stay unowned there (#4291 holes).
    pub(super) fn env_owns(c: &y::Closure, conv: y::Conv) -> bool {
        conv == y::Conv::Let || !c.once
    }

    /// The environment block for `words` capture words, of which the environment owns the
    /// captures `owned` describes (a capture it does not own is a `Unit` per word, so offsets
    /// stay those of the captures). With nothing owned on the heap the words are copied as
    /// they are and nothing is dropped.
    pub(super) fn closure_env(&mut self, words: usize, owned: Shape) -> Operand {
        let size = Operand::Int(words as i128);
        if !Self::has_heap(&owned) {
            return self.rt(RtFn::Alloc, Ty::Ptr, vec![size]);
        }
        let drop = self.thunk_id(Thunk::Drop, &owned);
        let copy = self.thunk_id(Thunk::Copy, &owned);
        self.rt(
            RtFn::ClosureAlloc,
            Ty::Ptr,
            vec![size, Operand::CFunc(drop), Operand::CFunc(copy)],
        )
    }

    /// A copy of the closure `v` (code, environment): the same code and a copy of its
    /// environment that owns its own captures.
    pub(super) fn copy_closure(&mut self, v: Vec<Operand>) -> Vec<Operand> {
        let env = self.rt(RtFn::ClosureCopy, Ty::Ptr, vec![v[1].clone()]);
        vec![v[0].clone(), env]
    }

    /// The body of the copy thunk for `owned`: `block` holds a word-for-word copy of an
    /// environment, and each capture it owns is replaced by a copy of its own. Only the owned
    /// heap captures are touched, so the words of a capture the environment does not own stay
    /// as copied. A `sink` capture native code has no copy of (a `Mutex`, an `Atomic`, an arena
    /// or an actor handle) makes the copy panic when it runs, never share the value: the closure
    /// may be made and dropped without ever being copied.
    pub(super) fn copy_owned_captures(&mut self, owned: &Shape, block: &Operand) {
        let fields = owned
            .fields()
            .expect("a closure's owned captures are a tuple")
            .into_iter()
            .map(|(_, at, s)| (at, s.clone()))
            .collect::<Vec<_>>();
        for (at, s) in fields {
            if !Self::has_heap(&s) {
                continue;
            }
            let at = At::Mem(block.clone(), at as u32);
            let v = self.read(&at, &s);
            let Ok(c) = self.clone_value(v, &s) else {
                self.finish(Term::Panic("value.closure_copy"));
                return;
            };
            self.write(&at, c);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{Inst, RtFn};

    /// The functions of `src` lowered to MIR, by name with their runtime calls.
    fn rt_calls(src: &str) -> Vec<(String, Vec<RtFn>)> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let p = crate::lower(&m.unwrap()).expect("lowers to MIR");
        p.funcs
            .iter()
            .map(|f| {
                let calls = f
                    .blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .filter_map(|i| match i {
                        Inst::Rt { f, .. } => Some(*f),
                        _ => None,
                    })
                    .collect();
                (f.name.clone(), calls)
            })
            .collect()
    }

    /// `g` captures the closure `f` by `let`: lowering no longer refuses the copy of `f`, `g`'s
    /// environment holds a copy of `f`'s environment, and `g`'s environment carries a copy
    /// thunk that copies it again when `g` itself is copied (RFC 0173 D4).
    #[test]
    fn a_closure_that_captures_a_closure_lowers_with_a_copy_thunk() {
        let src = "module m

pub fn main(cap io: Io) -> Unit {
    let f: Fn() -> i64 = fn []() -> i64 {
        ret 1
    }
    let g: Fn() -> i64 = fn [let f]() -> i64 {
        let a: i64 = f()
        ret a
    }
    let h: Fn() -> i64 = fn [let g]() -> i64 {
        let b: i64 = g()
        ret b
    }
    let n: i64 = h()
    let s: Str = std.fmt.show[i64](let n)
    std.io.print(cap io, let s)
    ret ()
}
";
        let funcs = rt_calls(src);
        let main = &funcs.iter().find(|(n, _)| n == "main").expect("main").1;
        assert!(
            main.contains(&RtFn::ClosureCopy),
            "the capture of a closure copies its environment: {main:?}"
        );
        assert!(
            main.contains(&RtFn::ClosureAlloc),
            "an environment that owns a closure has a drop and a copy thunk: {main:?}"
        );
        let copy = funcs
            .iter()
            .find(|(n, _)| n == "copy")
            .expect("a copy thunk");
        assert!(
            copy.1.contains(&RtFn::ClosureCopy),
            "the copy thunk of an environment holding a closure copies that closure: {:?}",
            copy.1
        );
    }

    /// A plain closure owns what it captures by `sink` (R1419, #4291): its environment has a
    /// drop thunk that frees the captured list and a copy thunk that copies it, so dropping the
    /// closure, wherever its owner drops it, frees the capture.
    #[test]
    fn a_plain_closure_owns_its_sink_capture() {
        let src = "module m

fn yes(sink g: Fn() -> i64) -> i64 {
    let n: i64 = g()
    ret n
}

pub fn main(cap io: Io) -> Unit {
    var t: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout t, sink 7)
    let ys: List[i64] = move t
    let f: Fn() -> i64 = fn [sink ys]() -> i64 {
        let n: i64 = std.list.len[i64](let ys)
        ret n
    }
    let n: i64 = yes(sink f)
    ret ()
}
";
        let funcs = rt_calls(src);
        let calls = |name: &str| {
            &funcs
                .iter()
                .find(|(n, _)| n == name)
                .unwrap_or_else(|| panic!("a `{name}` function: {funcs:?}"))
                .1
        };
        assert!(
            calls("main").contains(&RtFn::ClosureAlloc),
            "an environment that owns a list has thunks: {:?}",
            calls("main")
        );
        assert!(
            calls("drop").contains(&RtFn::ListFree),
            "the drop thunk frees the captured list: {:?}",
            calls("drop")
        );
        assert!(
            calls("copy").contains(&RtFn::ListCopy),
            "the copy thunk copies the captured list: {:?}",
            calls("copy")
        );
    }

    /// The body of a `once` literal may consume what it captures by `sink` (R816), so its
    /// environment does not own that capture (a #4291 hole): no thunk would know whether the
    /// body moved it out.
    #[test]
    fn a_once_closure_leaves_its_sink_capture_unowned() {
        let src = "module m

pub fn main(cap io: Io) -> Unit {
    let a: Str = std.text.concat(let \"ab\", let \"cd\")
    let f: once Fn() -> Str = once fn [sink a]() -> Str {
        ret a
    }
    let s: Str = f()
    std.io.print(cap io, let s)
    ret ()
}
";
        let funcs = rt_calls(src);
        let main = &funcs.iter().find(|(n, _)| n == "main").expect("main").1;
        assert!(
            !main.contains(&RtFn::ClosureAlloc) && main.contains(&RtFn::Alloc),
            "a `once` literal's `sink` capture is the body's to consume: {main:?}"
        );
    }
}
