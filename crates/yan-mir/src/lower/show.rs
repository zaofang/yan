use super::*;
use yan_core::facts::BitField;

impl<'a, 'm> Fn<'a, 'm> {
    pub(super) fn concat(&mut self, parts: Vec<Operand>) -> Operand {
        let mut it = parts.into_iter();
        let first = it.next().expect("at least one part");
        it.fold(first, |acc, p| self.concat2(acc, p))
    }

    /// `a` and `b` are fresh blocks or literals, so the result replaces both.
    pub(super) fn concat2(&mut self, a: Operand, b: Operand) -> Operand {
        let r = self.rt(RtFn::Concat, Ty::Ptr, vec![a.clone(), b.clone()]);
        self.free(RtFn::StrFree, a);
        self.free(RtFn::StrFree, b);
        r
    }

    /// CPython's `str` of a value, or its `repr` inside a container (SQ20).
    pub(super) fn show(&mut self, v: &[Operand], s: &Shape, nested: bool) -> R<Operand> {
        if self.outlined(s) {
            return Ok(self.walk_shape(knot::Walk::Show(nested), s, v)[0].clone());
        }
        self.show_body(v, s, nested)
    }

    /// Whether `show` of a value of shape `s` lowers: true of exactly the shapes `show_body`
    /// has a lowering for, with every shape it shows inside them, through named and boxed types
    /// too. A caller that may do without the text (an `assert` message) asks before emitting.
    pub(super) fn showable(&self, s: &Shape) -> bool {
        self.showable_in(s, &mut Vec::new())
    }

    /// `showable`, `seen` holding the recursive types already being asked about.
    fn showable_in(&self, s: &Shape, seen: &mut Vec<String>) -> bool {
        // The std record `s` is, never a module's own record of its name (#4188).
        let std = self.std_shown(s);
        if !std_fields(std, s) {
            return false;
        }
        // A built-in std type, never a module's own record of its name (R1274, #4181), also
        // under its full path beside one (#4189).
        if let Some(name) = self.types.built_in(s) {
            return match name {
                "SortedMap" | "SortedSet" => match super::sorted::kinds(s) {
                    Some((k, e)) => self.showable_each(std::iter::once(&k).chain(e.as_ref()), seen),
                    None => false,
                },
                // `civil_show` takes at most ten words.
                "PlainDate" | "PlainTime" | "PlainDateTime" | "Period" | "MonoInstant" => {
                    s.width() <= 10
                }
                _ => true,
            };
        }
        let s = &*std_copy(s);
        match s {
            Shape::Scalar(Ty::Ptr) => false,
            Shape::Scalar(_) | Shape::Fn(..) => true,
            Shape::Named(k) | Shape::Boxed(k) => {
                if seen.contains(&k.0) {
                    return true;
                }
                seen.push(k.0.clone());
                self.showable_in(k.get(), seen)
            }
            Shape::Chan(..)
            | Shape::Actor(_)
            | Shape::Arena
            | Shape::Ref(_)
            | Shape::Atomic(_)
            | Shape::Mutex(_)
            | Shape::Once(_)
            | Shape::Lazy(_)
            | Shape::Cell(_)
            | Shape::Uninit(_)
            | Shape::Guard(_) => false,
            Shape::Set(k) => self.showable_in(k, seen),
            // `civil_show` takes at most ten words. These std types std declares as classes
            // are records of the program, std's by their origin, not their name (#4181, #4188).
            Shape::Rec(..) if matches!(std, Some("ZonedDateTime" | "TimeError")) => s.width() <= 10,
            Shape::Rec(_, fs) if std == Some("SysError") => {
                fs.first().is_some_and(|(_, f)| self.showable_in(f, seen))
            }
            Shape::Rec(..)
                if matches!(
                    std,
                    Some("CliError" | "ProcError" | "EncodingError" | "JsonError" | "CsvError")
                ) =>
            {
                true
            }
            Shape::Ptr
            | Shape::BigInt
            | Shape::Bytes
            | Shape::ByteArray
            | Shape::Char
            | Shape::Path
            | Shape::WinPath
            | Shape::Str
            | Shape::StrView => true,
            Shape::Rec(_, fs) => self.showable_each(fs.iter().map(|(_, s)| s), seen),
            Shape::Tuple(ss) => self.showable_each(ss.iter(), seen),
            // A union shows as its member, as `Option` shows as its value.
            Shape::Sum(name, vs) if name == "Option" || name == "Union" => self.showable_each(
                vs.iter().filter_map(|(_, fs)| fs.first().map(|(_, s)| s)),
                seen,
            ),
            Shape::Sum(_, vs) => {
                self.showable_each(vs.iter().flat_map(|(_, fs)| fs).map(|(_, s)| s), seen)
            }
            Shape::Map(k, e) => self.showable_each([&**k, &**e], seen),
            Shape::Heap(e) => Self::keyable(e) && self.showable_in(e, seen),
            Shape::View(e) | Shape::Deque(e) | Shape::List(e) => self.showable_in(e, seen),
        }
    }

    /// Whether every one of `ss` is `showable`.
    fn showable_each<'s>(
        &self,
        ss: impl IntoIterator<Item = &'s Shape>,
        seen: &mut Vec<String>,
    ) -> bool {
        ss.into_iter().all(|s| self.showable_in(s, seen))
    }

    /// `show` of a value of built-in std type `name` (`Types::built_in`), of shape `s`.
    fn show_built_in(&mut self, name: &str, v: &[Operand], s: &Shape) -> R<Operand> {
        Ok(match name {
            "SortedMap" | "SortedSet" => self.show_sorted(v, s)?,
            "PlainDate" | "PlainTime" | "PlainDateTime" | "Period" | "MonoInstant" => {
                let op = match name {
                    "PlainDate" => "show.date",
                    "PlainTime" => "show.time",
                    "PlainDateTime" => "show.datetime",
                    "Period" => "show.period",
                    _ => "show.mono",
                };
                self.civil_show(op, v.to_vec())?
            }
            "Secret" => self.lit("Secret(***)"),
            // `Command(['echo', 'hi'])`.
            "Command" => {
                let argv = self.argv(v)?;
                let list = Shape::List(Box::new(Shape::Str));
                let shown = self.show(std::slice::from_ref(&argv), &list, false)?;
                self.glue(&list, &[argv]);
                let (open, close) = (self.lit("Command("), self.lit(")"));
                self.concat(vec![open, shown, close])
            }
            "TimeZone" => self.rt(
                RtFn::TimeShow,
                Ty::Ptr,
                vec![Operand::Int(3), v[0].clone(), Operand::Int(0)],
            ),
            "Duration" | "Instant" | "i128" | "u128" => {
                // `yan_rt::timeabi::time_show` kinds; a `uint128` joins its words unsigned.
                let kind = Operand::Int(match name {
                    "Duration" => 0,
                    "Instant" => 1,
                    "u128" => 4,
                    _ => 2,
                });
                self.rt(
                    RtFn::TimeShow,
                    Ty::Ptr,
                    vec![kind, v[0].clone(), v[1].clone()],
                )
            }
            _ => unreachable!("every built-in record type shows: {name}"),
        })
    }

    /// `show` of `s` with its own type expanded and the types it holds called.
    pub(super) fn show_body(&mut self, v: &[Operand], s: &Shape, nested: bool) -> R<Operand> {
        // The std record `s` is, never a module's own record of its name (#4188).
        let std = self.std_shown(s);
        if !std_fields(std, s) {
            return unsupported(format!(
                "`show` of a record `{}` with other fields than std's, and no copy of std's beside it",
                std.unwrap_or_default()
            ));
        }
        if let Some(name) = self.types.built_in(s) {
            return self.show_built_in(name, v, s);
        }
        let s = &*std_copy(s);
        Ok(match s {
            Shape::Scalar(Ty::Int(t)) => {
                let f = if t.signed {
                    RtFn::ShowI64
                } else {
                    RtFn::ShowU64
                };
                self.rt(f, Ty::Ptr, vec![v[0].clone()])
            }
            Shape::Scalar(Ty::F64) => self.rt(RtFn::ShowF64, Ty::Ptr, vec![v[0].clone()]),
            Shape::Scalar(Ty::Bool) => self.rt(RtFn::ShowBool, Ty::Ptr, vec![v[0].clone()]),
            Shape::Scalar(Ty::Unit) => self.lit("None"),
            Shape::Scalar(Ty::Ptr) => unreachable!("not a Yan Core type"),
            Shape::Fn(..) => self.lit("<function>"),
            Shape::Named(k) => self.walk_call(knot::Walk::Show(nested), k, v)[0].clone(),
            Shape::Boxed(k) => {
                let x = self.unbox(k, &v[0]);
                self.walk_call(knot::Walk::Show(nested), k, &x)[0].clone()
            }
            Shape::Chan(..) => return unsupported("`show` of a channel end"),
            // `Ptr(0x8)`: the address alone, nested or not, as the interpreter shows it (6.6).
            Shape::Ptr => self.rt(RtFn::ShowPtr, Ty::Ptr, vec![v[0].clone()]),
            Shape::Actor(_) => return unsupported("`show` of an actor handle"),
            Shape::Arena | Shape::Ref(_) => return unsupported("`show` of an arena or a `Ref`"),
            Shape::Atomic(_) => return unsupported("`show` of an `Atomic`"),
            Shape::Cell(_) | Shape::Uninit(_) => {
                return unsupported("`show` of a `RawCell` or an `Uninit`");
            }
            Shape::Mutex(_) | Shape::Once(_) | Shape::Lazy(_) | Shape::Guard(_) => {
                return unsupported("`show` of a `Mutex` or a `MutexGuard`");
            }
            Shape::Set(k) => self.show_set(v[0].clone(), k)?,
            // Std types std declares as classes: records of the program, std's by their
            // origin, not their name (#4181, #4188).
            Shape::Rec(..) if std == Some("ZonedDateTime") => {
                self.civil_show("show.zoned", v.to_vec())?
            }
            Shape::Rec(..) if std == Some("TimeError") => {
                self.civil_show("show.error", v.to_vec())?
            }
            Shape::Rec(..) if std == Some("CliError") => {
                let m = self.clone_value(v[..1].to_vec(), &Shape::Str)?;
                m[0].clone()
            }
            // `os error <code>`, never the C library's text (RFC 0135 D3).
            Shape::Rec(_, fs) if std == Some("SysError") => {
                let shown = self.show(&v[..1], &fs[0].1, false)?;
                let open = self.lit("os error ");
                self.concat(vec![open, shown])
            }
            // `<program>: <message>`.
            Shape::Rec(..) if std == Some("ProcError") => {
                let p = self.clone_value(v[..1].to_vec(), &Shape::Str)?;
                let m = self.clone_value(v[v.len() - 1..].to_vec(), &Shape::Str)?;
                let sep = self.lit(": ");
                self.concat(vec![p[0].clone(), sep, m[0].clone()])
            }
            Shape::BigInt => self.rt(RtFn::BigStr, Ty::Ptr, vec![v[0].clone()]),
            Shape::Bytes => self.rt(RtFn::BytesRepr, Ty::Ptr, vec![v[0].clone()]),
            Shape::ByteArray => {
                let r = self.rt(RtFn::BytesRepr, Ty::Ptr, vec![v[0].clone()]);
                let (open, close) = (self.lit("bytearray("), self.lit(")"));
                self.concat(vec![open, r, close])
            }
            // A path prints as its text, also inside a container.
            Shape::Char => {
                let s = self.rt(RtFn::CharStr, Ty::Ptr, vec![v[0].clone()]);
                if !nested {
                    return Ok(s);
                }
                let r = self.rt(RtFn::Repr, Ty::Ptr, vec![s.clone()]);
                self.free(RtFn::StrFree, s);
                r
            }
            Shape::Path | Shape::WinPath => {
                let empty = self.lit("");
                self.rt(RtFn::Concat, Ty::Ptr, vec![v[0].clone(), empty])
            }
            Shape::Str if nested => self.rt(RtFn::Repr, Ty::Ptr, vec![v[0].clone()]),
            Shape::Str => {
                let empty = self.lit("");
                self.rt(RtFn::Concat, Ty::Ptr, vec![v[0].clone(), empty])
            }
            Shape::Rec(..) if std == Some("EncodingError") => self.rt(
                RtFn::EncodingErrorShow,
                Ty::Ptr,
                vec![v[0].clone(), v[1].clone()],
            ),
            Shape::Rec(..) if std == Some("JsonError") => {
                let buf = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(v.len() as i128)]);
                self.write(&At::Words(buf.clone(), 0), v.to_vec());
                let r = self.rt(RtFn::JsonErrorShow, Ty::Ptr, vec![buf.clone()]);
                self.free(RtFn::EnvFree, buf);
                r
            }
            Shape::Rec(..) if std == Some("CsvError") => {
                let buf = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(v.len() as i128)]);
                self.write(&At::Words(buf.clone(), 0), v.to_vec());
                let r = self.rt(RtFn::CsvErrorShow, Ty::Ptr, vec![buf.clone()]);
                self.free(RtFn::EnvFree, buf);
                r
            }
            Shape::Rec(name, fs) => match self.bit_fields(s, v) {
                Some((vs, ints)) => self.show_fields(name, &vs, &ints)?,
                None => self.show_fields(name, v, fs)?,
            },
            Shape::Tuple(ss) => {
                let mut parts = vec![self.lit("(")];
                let mut at = 0;
                for (i, e) in ss.iter().enumerate() {
                    if i > 0 {
                        parts.push(self.lit(", "));
                    }
                    let w = e.width();
                    parts.push(self.show(&v[at..at + w], e, true)?);
                    at += w;
                }
                parts.push(self.lit(if ss.len() == 1 { ",)" } else { ")" }));
                self.concat(parts)
            }
            Shape::Sum(name, vs) => {
                // A union shows as its member, as `Option` shows as its value.
                let option = name == "Option" || name == "Union";
                let out = self.local(Ty::Ptr);
                let join = self.block_new();
                for (n, fs) in vs {
                    let (tag, at, _) = s.variant(n).expect("its own variant");
                    let w: usize = fs.iter().map(|(_, s)| s.width()).sum();
                    let is =
                        self.scalar_op(ScalarOp::Eq, I64, vec![v[0].clone(), Operand::Int(tag)]);
                    let (t, e) = self.branch(is);
                    self.cur = t;
                    let r = match (option, fs.first()) {
                        (true, Some((_, inner))) => self.show(&v[at..at + w], inner, nested)?,
                        (true, None) => self.lit("None"),
                        _ => self.show_fields(n, &v[at..at + w], fs)?,
                    };
                    self.emit(Inst::Copy { dst: out, src: r });
                    self.finish(Term::Jump(join));
                    self.cur = e;
                }
                self.finish(Term::Panic("unreachable"));
                self.cur = join;
                Operand::Local(out)
            }
            Shape::Map(k, e) => self.show_map(v[0].clone(), k, e)?,
            Shape::Heap(e) => {
                let mut schema = String::new();
                self.key_schema(e, &mut schema)?;
                let schema = self.lit(&schema);
                let l = self.rt(RtFn::ListCopy, Ty::Ptr, v.to_vec());
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::HeapSort,
                    args: vec![l.clone(), schema],
                });
                self.restore(&l, e, false);
                let inner = self.show(std::slice::from_ref(&l), &Shape::List(e.clone()), nested)?;
                self.free(RtFn::ListFree, l);
                let open = self.lit("heap(");
                let head = self.concat2(open, inner);
                let close = self.lit(")");
                self.concat2(head, close)
            }
            // A `StrView` shows as the `Str` of its bytes.
            Shape::StrView => {
                let s = self.str_view_copy(v);
                let r = self.show(std::slice::from_ref(&s), &Shape::Str, nested)?;
                self.free(RtFn::StrFree, s);
                r
            }
            // A view shows as the list of the elements it borrows.
            Shape::View(e) => {
                let l = self.view_list(v);
                let inner = self.show(std::slice::from_ref(&l), &Shape::List(e.clone()), nested)?;
                self.free(RtFn::ListFree, l);
                inner
            }
            Shape::Deque(e) => {
                let l = self.rt(RtFn::ListCopy, Ty::Ptr, v.to_vec());
                self.restore(&l, e, false);
                let inner = self.show(std::slice::from_ref(&l), &Shape::List(e.clone()), nested)?;
                self.free(RtFn::ListFree, l);
                let open = self.lit("deque(");
                let head = self.concat2(open, inner);
                let suffix = self.rt(RtFn::DqSuffix, Ty::Ptr, v.to_vec());
                let head = self.concat2(head, suffix);
                let close = self.lit(")");
                self.concat2(head, close)
            }
            Shape::List(e) => {
                let list = v[0].clone();
                let out = self.local(Ty::Ptr);
                let open = self.lit("[");
                self.emit(Inst::Copy {
                    dst: out,
                    src: open,
                });
                let n = self.rt(RtFn::ListLen, I64, vec![list.clone()]);
                let i = self.local(I64);
                self.emit(Inst::Copy {
                    dst: i,
                    src: Operand::Int(0),
                });
                let head = self.block_new();
                self.goto(head);
                let done = self.scalar_op(ScalarOp::Ge, I64, vec![Operand::Local(i), n]);
                let (exit, body) = self.branch(done);
                self.cur = body;
                let first =
                    self.scalar_op(ScalarOp::Eq, I64, vec![Operand::Local(i), Operand::Int(0)]);
                let (skip, sep) = self.branch(first);
                self.cur = sep;
                let comma = self.lit(", ");
                let r = self.concat2(Operand::Local(out), comma);
                self.emit(Inst::Copy { dst: out, src: r });
                self.goto(skip);
                let at = self.item_at(list, Operand::Local(i), s);
                let ev = self.read(&at, e);
                let es = self.show(&ev, e, true)?;
                let r = self.concat2(Operand::Local(out), es);
                self.emit(Inst::Copy { dst: out, src: r });
                let next = self.scalar_op(
                    ScalarOp::AddChecked,
                    I64,
                    vec![Operand::Local(i), Operand::Int(1)],
                );
                self.emit(Inst::Copy { dst: i, src: next });
                self.finish(Term::Jump(head));
                self.cur = exit;
                let close = self.lit("]");
                let r = self.concat2(Operand::Local(out), close);
                self.emit(Inst::Copy { dst: out, src: r });
                Operand::Local(out)
            }
        })
    }

    pub(super) fn show_map(&mut self, m: Operand, k: &Shape, e: &Shape) -> R<Operand> {
        let out = self.local(Ty::Ptr);
        let open = self.lit("{");
        self.emit(Inst::Copy {
            dst: out,
            src: open,
        });
        let n = self.rt(RtFn::MapLen, I64, vec![m.clone()]);
        self.each(n, |me, i| {
            let first = me.scalar_op(ScalarOp::Eq, I64, vec![i.clone(), Operand::Int(0)]);
            let (skip, sep) = me.branch(first);
            me.cur = sep;
            let comma = me.lit(", ");
            let r = me.concat2(Operand::Local(out), comma);
            me.emit(Inst::Copy { dst: out, src: r });
            me.goto(skip);
            let at = me.rt(RtFn::MapAt, Ty::Ptr, vec![m.clone(), i]);
            let kv = me.read(&At::Words(at.clone(), 0), k);
            let ks = me.show(&kv, k, true)?;
            let colon = me.lit(": ");
            let ev = me.read(&At::Words(at, k.width() as u32), e);
            let es = me.show(&ev, e, true)?;
            let r = me.concat(vec![Operand::Local(out), ks, colon, es]);
            me.emit(Inst::Copy { dst: out, src: r });
            Ok(())
        })?;
        let close = self.lit("}");
        Ok(self.concat2(Operand::Local(out), close))
    }

    /// `{a, b}` in insertion order, or `set()` when empty.
    fn show_set(&mut self, m: Operand, k: &Shape) -> R<Operand> {
        let n = self.rt(RtFn::MapLen, I64, vec![m.clone()]);
        let out = self.local(Ty::Ptr);
        let empty = self.scalar_op(ScalarOp::Eq, I64, vec![n.clone(), Operand::Int(0)]);
        let (none, some) = self.branch(empty);
        let join = self.block_new();
        self.cur = none;
        let lit = self.lit("set()");
        self.emit(Inst::Copy { dst: out, src: lit });
        self.goto(join);
        self.cur = some;
        let open = self.lit("{");
        self.emit(Inst::Copy {
            dst: out,
            src: open,
        });
        self.each(n, |me, i| {
            let first = me.scalar_op(ScalarOp::Eq, I64, vec![i.clone(), Operand::Int(0)]);
            let (skip, sep) = me.branch(first);
            me.cur = sep;
            let comma = me.lit(", ");
            let r = me.concat2(Operand::Local(out), comma);
            me.emit(Inst::Copy { dst: out, src: r });
            me.goto(skip);
            let at = me.rt(RtFn::MapAt, Ty::Ptr, vec![m.clone(), i]);
            let kv = me.read(&At::Words(at, 0), k);
            let ks = me.show(&kv, k, true)?;
            let r = me.concat2(Operand::Local(out), ks);
            me.emit(Inst::Copy { dst: out, src: r });
            Ok(())
        })?;
        let close = self.lit("}");
        let r = self.concat2(Operand::Local(out), close);
        self.emit(Inst::Copy { dst: out, src: r });
        self.goto(join);
        Ok(Operand::Local(out))
    }

    /// `i` from 0 below `n`.
    pub(super) fn each(
        &mut self,
        n: Operand,
        mut body: impl FnMut(&mut Self, Operand) -> R<()>,
    ) -> R<()> {
        let i = self.local(I64);
        self.emit(Inst::Copy {
            dst: i,
            src: Operand::Int(0),
        });
        let head = self.block_new();
        self.goto(head);
        let done = self.scalar_op(ScalarOp::Ge, I64, vec![Operand::Local(i), n]);
        let (exit, b) = self.branch(done);
        self.cur = b;
        body(self, Operand::Local(i))?;
        let next = self.scalar_op(
            ScalarOp::AddChecked,
            I64,
            vec![Operand::Local(i), Operand::Int(1)],
        );
        self.emit(Inst::Copy { dst: i, src: next });
        self.finish(Term::Jump(head));
        self.cur = exit;
        Ok(())
    }

    /// A copy of `v` that owns its own blocks.
    pub(super) fn clone_value(&mut self, v: Vec<Operand>, s: &Shape) -> R<Vec<Operand>> {
        if !self.has_heap(s) {
            return Ok(v);
        }
        if self.outlined(s) {
            return Ok(self.walk_shape(knot::Walk::Copy, s, &v));
        }
        self.clone_body(v, s)
    }

    /// `clone_value` of `s` with its own type expanded and the types it holds called.
    pub(super) fn clone_body(&mut self, v: Vec<Operand>, s: &Shape) -> R<Vec<Operand>> {
        if !self.has_heap(s) {
            return Ok(v);
        }
        // The program cannot copy one (E428); an operation that copies its items would.
        if self.custom_drop(s).is_some() {
            return unsupported("this operation on values whose type has its own `Drop`");
        }
        Ok(match s {
            Shape::Scalar(_)
            | Shape::Char
            | Shape::Ptr
            | Shape::Ref(_)
            | Shape::View(_)
            | Shape::StrView => v,
            Shape::Str | Shape::Path | Shape::WinPath => {
                let empty = self.lit("");
                vec![self.rt(RtFn::Concat, Ty::Ptr, vec![v[0].clone(), empty])]
            }
            Shape::Bytes | Shape::ByteArray | Shape::BigInt => {
                vec![self.rt(RtFn::BytesCopy, Ty::Ptr, v)]
            }
            Shape::List(e) | Shape::Heap(e) | Shape::Deque(e) => {
                let l = self.rt(RtFn::ListCopy, Ty::Ptr, v);
                if self.has_heap(e) {
                    let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
                    self.each(n, |me, i| {
                        let at = me.item_at(l.clone(), i, s);
                        let ev = me.read(&at, e);
                        let c = me.clone_value(ev, e)?;
                        me.write(&at, c);
                        Ok(())
                    })?;
                }
                vec![l]
            }
            Shape::Set(k) => self.clone_value(v, &Self::set_map(k))?,
            Shape::Map(k, e) => {
                let m = self.rt(RtFn::MapCopy, Ty::Ptr, v);
                let n = self.rt(RtFn::MapLen, I64, vec![m.clone()]);
                self.each(n, |me, i| {
                    let p = me.rt(RtFn::MapAt, Ty::Ptr, vec![m.clone(), i]);
                    for (at, s) in [(0, k), (k.width() as u32, e)] {
                        if me.has_heap(s) {
                            let at = At::Words(p.clone(), at);
                            let x = me.read(&at, s);
                            let c = me.clone_value(x, s)?;
                            me.write(&at, c);
                        }
                    }
                    Ok(())
                })?;
                vec![m]
            }
            Shape::Rec(..) | Shape::Tuple(_) => {
                let mut out = Vec::with_capacity(v.len());
                for (_, at, fs) in s.fields().expect("an aggregate") {
                    out.extend(self.clone_value(v[at..at + fs.width()].to_vec(), fs)?);
                }
                out
            }
            Shape::Sum(_, vs) => {
                let out = self.var(s.clone());
                self.copy_to(&out.locals, v.clone());
                let Operand::Local(tag) = v[0] else {
                    return unsupported("a copy of a constant sum");
                };
                let join = self.block_new();
                let arms: Vec<BlockId> = vs.iter().map(|_| self.block_new()).collect();
                self.switch(tag, arms.clone());
                let mut at = 1;
                for (arm, (_, fs)) in arms.into_iter().zip(vs) {
                    self.cur = arm;
                    for (_, fs) in fs {
                        let w = fs.width();
                        let c = self.clone_value(v[at..at + w].to_vec(), fs)?;
                        self.copy_to(&out.locals[at..at + w], c);
                        at += w;
                    }
                    self.finish(Term::Jump(join));
                }
                self.cur = join;
                Self::ops(&out)
            }
            Shape::Fn(..) => self.copy_closure(v),
            Shape::Named(k) => self.walk_call(knot::Walk::Copy, k, &v),
            Shape::Boxed(k) => {
                let x = self.unbox(k, &v[0]);
                let x = self.walk_call(knot::Walk::Copy, k, &x);
                vec![self.boxed(x)]
            }
            Shape::Chan(_, sender, ty) => {
                let f = if *sender {
                    RtFn::ChanCloneSender
                } else {
                    RtFn::ChanClone
                };
                vec![self.rt(f, I64, vec![v[0].clone(), self.chan_layout(ty)])]
            }
            Shape::Actor(_) => return unsupported("a copy of an actor handle"),
            Shape::Arena => return unsupported("a copy of an arena"),
            Shape::Atomic(_) => return unsupported("a copy of an `Atomic`"),
            Shape::Cell(_) | Shape::Uninit(_) => {
                return unsupported("a copy of a `RawCell` or an `Uninit`");
            }
            Shape::Mutex(_) | Shape::Once(_) | Shape::Lazy(_) | Shape::Guard(_) => {
                return unsupported("a copy of a `Mutex` or a `MutexGuard`");
            }
        })
    }

    /// How `yan_rt::map` encodes a key of shape `s`.
    pub(super) fn key_schema(&self, s: &Shape, out: &mut String) -> R<()> {
        let bits = &self.types.layouts.bits;
        Self::schema_of(s, out, &|name| self.types.lays_out_own(name), bits)
    }

    /// Whether `s` is a record of std that orders as one value, not by its fields.
    pub(super) fn one_key(&self, s: &Shape) -> bool {
        Self::std_key(s, &|name| self.types.lays_out_own(name)).is_some()
    }

    /// Whether native code can key a dict by shape `s`: whether it has a `yan_rt::map` schema.
    pub(super) fn keyable(s: &Shape) -> bool {
        // Whether a record is the program's own changes its schema, never whether it has one.
        Self::schema_of(s, &mut String::new(), &|_| true, &HashMap::new()).is_ok()
    }

    /// [`Fn::key_schema`], where `own` says whether the program has its own type of a name,
    /// which a record of that name then is in place of the std type of that name (R1417), and
    /// `bits` has the fields of each `@layout(bits(uN))` record.
    fn schema_of(
        s: &Shape,
        out: &mut String,
        own: &dyn std::ops::Fn(&str) -> bool,
        bits: &HashMap<String, Vec<BitField>>,
    ) -> R<()> {
        // A value the interpreter holds as one, which native code holds in two or more words,
        // orders and encodes as that one value (#4172, #4174).
        if let Some(letter) = Self::std_key(s, own) {
            out.push_str(letter);
            return Ok(());
        }
        match s {
            Shape::Scalar(Ty::Int(t)) => {
                out.push(if t.signed { 'i' } else { 'u' });
                out.push_str(&(t.storage_bytes() * 8).to_string());
            }
            Shape::Scalar(Ty::F64) => out.push('f'),
            Shape::Scalar(Ty::Bool) => out.push('b'),
            Shape::Scalar(Ty::Unit) => out.push('n'),
            Shape::Str => out.push('s'),
            Shape::Bytes | Shape::ByteArray => out.push('y'),
            Shape::BigInt => out.push('g'),
            Shape::Path => out.push('p'),
            Shape::WinPath => out.push('w'),
            Shape::Char => out.push('c'),
            Shape::Tuple(ss) => {
                out.push('(');
                for s in ss {
                    Self::schema_of(s, out, own, bits)?;
                }
                out.push(')');
            }
            Shape::Rec(name, fs) => {
                out.push('{');
                out.push_str(name);
                out.push('|');
                if let Some(bits) = bits.get(name) {
                    out.push('#');
                    for b in bits {
                        out.push(if b.signed { 'i' } else { 'u' });
                        out.push_str(&b.width.to_string());
                    }
                    out.push('.');
                } else {
                    for (_, s) in fs {
                        Self::schema_of(s, out, own, bits)?;
                    }
                }
                out.push('}');
            }
            Shape::Sum(_, vs) => {
                out.push('<');
                for (n, fs) in vs {
                    out.push_str(n);
                    out.push('|');
                    for (_, s) in fs {
                        Self::schema_of(s, out, own, bits)?;
                    }
                    out.push(';');
                }
                out.push('>');
            }
            _ => return unsupported("a dict key of this type"),
        }
        Ok(())
    }

    /// The `yan_rt::map` schema of a std key type of shape `s` whose words native code splits
    /// one value across, the value the interpreter encodes: an `int128` or `uint128` as one
    /// integer, a `Duration`, `Instant` or `MonoInstant` as its nanoseconds, the civil types
    /// as theirs (R884, #4174). `None` for any other shape, and for a record of the program's
    /// own type of a std name (`own`), which keeps its own layout and words (R1417).
    fn std_key(s: &Shape, own: &dyn std::ops::Fn(&str) -> bool) -> Option<&'static str> {
        let Shape::Rec(name, fs) = s else {
            return None;
        };
        // A built-in spelled by its full path beside a module's own type of its name (#4189).
        let name = match yan_core::std_copy::built_in(name) {
            Some(bare) => bare,
            None if own(name) => return None,
            None => name.as_str(),
        };
        let letter = match name {
            "i128" => "i128",
            "u128" => "u128",
            "Duration" | "Instant" | "MonoInstant" => "t",
            "PlainDate" => "D",
            "PlainTime" => "T",
            "PlainDateTime" => "X",
            "Period" => "P",
            "TimeZone" => "Z",
            _ => return None,
        };
        let std = match name {
            "i128" | "u128" | "Duration" | "Instant" => super::time::wide(name),
            _ => super::civil::std_type(name)?,
        };
        matches!(&std, Shape::Rec(_, sf) if sf == fs).then_some(letter)
    }

    /// The fields of the `@layout(bits(uN))` record `v` of shape `s`, and their
    /// shapes; `None` for any other shape.
    pub(super) fn bit_fields(
        &mut self,
        s: &Shape,
        v: &[Operand],
    ) -> Option<(Vec<Operand>, Fields)> {
        let (Shape::Rec(name, fs), [word]) = (s, v) else {
            return None;
        };
        let bits = self.types.layouts.bits.get(name)?.clone();
        let from = fs[0].1.tys()[0];
        let fields = bits.into_iter().map(|b| {
            let (v, t) = self.bit_field(word, from, &b);
            (v, (b.name, Shape::Scalar(t)))
        });
        Some(fields.unzip())
    }

    /// The field `b` of a packed `word` of type `from`, and its type.
    fn bit_field(&mut self, word: &Operand, from: Ty, b: &BitField) -> (Operand, Ty) {
        let wrap = |bits, signed| ScalarOp::WrapAs(IntTy { bits, signed });
        let word_ty = Ty::Int(IntTy {
            bits: 64,
            signed: false,
        });
        let word = self.wrapped(wrap(64, false), from, word.clone(), word_ty);
        let at = Operand::Int(b.offset.into());
        let low = self.scalar_op(ScalarOp::Shr, word_ty, vec![word, at]);
        let to = Ty::Int(IntTy {
            bits: b.width as u8,
            signed: b.signed,
        });
        (
            self.wrapped(wrap(b.width as u8, b.signed), word_ty, low, to),
            to,
        )
    }

    fn wrapped(&mut self, op: ScalarOp, from: Ty, x: Operand, to: Ty) -> Operand {
        let dst = self.local(to);
        self.emit(Inst::Scalar {
            dst: Some(dst),
            op,
            ty: from,
            args: vec![x],
        });
        Operand::Local(dst)
    }

    /// The address of `key`'s slots, which live in this function's frame.
    pub(super) fn key_buf(&mut self, key: Vec<Operand>) -> Operand {
        let word = self.pin_words(true, key.len().max(1), |_| I64);
        let buf = self.addr_of(word);
        self.write(&At::Words(buf.clone(), 0), key);
        buf
    }

    /// `v`'s slots in a fresh block, whose size the codecs of `yan-rt` check, freed with `EnvFree`.
    pub(super) fn codec_buf(&mut self, v: Vec<Operand>) -> Operand {
        let buf = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(v.len() as i128)]);
        self.write(&At::Words(buf.clone(), 0), v);
        buf
    }

    /// An argument a `take` parameter owns: a borrowed one is copied.
    pub(super) fn owned(&mut self, conv: &y::Conv, a: &y::Atom, s: &Shape) -> R<Vec<Operand>> {
        let v = self.atom(a, s)?;
        if matches!(conv, y::Conv::Sink) || matches!(a, y::Atom::Lit(..)) {
            return Ok(v);
        }
        self.clone_value(v, s)
    }

    pub(super) fn map_arg(&mut self, a: &y::Atom) -> R<(Operand, Shape, Shape)> {
        let (mut v, s) = self.atom_any(a)?;
        let Shape::Map(k, e) = s else {
            return unsupported("a `std.dict` call on a non-dict");
        };
        Ok((v.remove(0), *k, *e))
    }
}

/// The std records `show` gives std's text, each by its std module, with their fields as std
/// declares them.
const STD_SHOWN: [(&str, &str, &[&str]); 8] = [
    ("encoding", "EncodingError", &["at", "reason"]),
    ("json", "JsonError", &["line", "col", "reason"]),
    (
        "csv",
        "CsvError",
        &["line", "col", "row", "column", "reason"],
    ),
    ("proc", "ProcError", &["program", "reason", "message"]),
    ("cli", "CliError", &["message", "help"]),
    ("ffi", "SysError", &["code"]),
    ("time", "TimeError", &["at", "reason"]),
    ("time", "ZonedDateTime", &["instant", "plain", "zone"]),
];

impl Fn<'_, '_> {
    /// The record of [`STD_SHOWN`] that `s` is by its origin (`Types::is_std_rec`), by its bare
    /// name: never a module's own record of the name (#4188).
    fn std_shown(&self, s: &Shape) -> Option<&'static str> {
        (STD_SHOWN.iter())
            .find(|(m, n, _)| self.types.is_std_rec(s, m, n))
            .map(|(_, n, _)| *n)
    }
}

/// Whether record shape `s`, std's record `std` by its origin, has the fields std declares
/// ([`STD_SHOWN`]). A bare std name with other fields and no copy of std's beside it, as
/// hand-written Yan Core may write, is refused, never shown from slots it lacks (#4188).
fn std_fields(std: Option<&str>, s: &Shape) -> bool {
    let (Some(n), Shape::Rec(_, fs)) = (std, s) else {
        return true;
    };
    STD_SHOWN
        .iter()
        .find(|(_, k, _)| *k == n)
        .is_none_or(|(_, _, want)| {
            fs.len() == want.len() && fs.iter().zip(*want).all(|((f, _), w)| f == w)
        })
}

/// A std record that a module shadows is copied in under its full path, `std.<module>.<name>`,
/// which no module item takes (`yan_core::std_copy`, #4110); it shows as that std record.
fn std_copy(s: &Shape) -> std::borrow::Cow<'_, Shape> {
    match s {
        Shape::Rec(n, fs) if yan_core::std_copy::bare(n) != n => std::borrow::Cow::Owned(
            Shape::Rec(yan_core::std_copy::bare(n).to_owned(), fs.clone()),
        ),
        _ => std::borrow::Cow::Borrowed(s),
    }
}
