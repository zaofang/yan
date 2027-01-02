use super::*;

/// A call of a local function value: its code address, the arguments with its environment
/// first, their slot types and its result shape.
pub(super) struct ClosureCall {
    pub code: Operand,
    pub args: Vec<Operand>,
    pub params: Vec<Ty>,
    pub ret: Shape,
}

impl<'a, 'm> Fn<'a, 'm> {
    /// The filesystem ABI takes the handle of the active Fs binding.
    pub(super) fn fs_handler(&self, c: &y::Call) -> R<Operand> {
        if let Some(y::Arg::Cap(n, _)) = c.args.first()
            && let Some(v) = self.names.get(n)
            && v.handler == Some("Fs")
        {
            return Ok(Self::ops(v)[0].clone());
        }
        unsupported("a filesystem operation without an active Fs handler")
    }

    pub(super) fn closure_call(&mut self, c: &y::Call) -> R<Option<ClosureCall>> {
        let (
            [n],
            Some(Var {
                shape: Shape::Fn(ps, ret),
                locals,
                ..
            }),
        ) = (
            c.path.as_slice(),
            self.names.get(&c.path.join(".")).cloned(),
        )
        else {
            return Ok(None);
        };
        let args = Self::value_args(c)?;
        if args.len() != ps.len() {
            return unsupported(format!("call of `{n}` with these arguments"));
        }
        let mut ops = vec![Operand::Local(locals[1])];
        let mut tys = vec![Ty::Ptr];
        for ((_, a), s) in args.into_iter().zip(&ps) {
            ops.extend(self.atom(a, s)?);
            tys.extend(s.tys());
        }
        Ok(Some(ClosureCall {
            code: Operand::Local(locals[0]),
            args: ops,
            params: tys,
            ret: *ret,
        }))
    }

    pub(super) fn call(&mut self, c: &y::Call, dst: Option<Var>) -> R<()> {
        if self.literal_call(c, &dst)? {
            return Ok(());
        }
        if self.yan_handler_call(c, dst.clone())? {
            return Ok(());
        }
        self.call_host(c, dst)
    }

    /// `call` with the handler a host handler.
    pub(super) fn call_host(&mut self, c: &y::Call, dst: Option<Var>) -> R<()> {
        let name = c.path.join(".");
        if let Some(func) = self.callee(c)? {
            self.call_measure(func, c)?;
            let (args, back) = self.user_args(func, c)?;
            let mut d = match dst {
                Some(v) => v.locals,
                None => self.var(self.sig(func).ret.clone()).locals,
            };
            d.extend(back);
            self.emit(Inst::Call { dst: d, func, args });
            return Ok(());
        }
        if let Some(ClosureCall {
            code,
            args,
            params,
            ret,
        }) = self.closure_call(c)?
        {
            let d = match dst {
                Some(v) => v.locals,
                None => self.var(ret.clone()).locals,
            };
            self.emit(Inst::CallIndirect {
                dst: d,
                code,
                args,
                params,
                ret: ret.tys(),
            });
            return Ok(());
        }
        if self.extern_call(c, dst.clone())? {
            return Ok(());
        }
        if self.wide_call(&name, c, dst.clone())? {
            return Ok(());
        }
        if name == "exclusive_check" && !c.targs.is_empty() {
            return self.keys_apart(c);
        }
        if let Some((op, ty)) = scalar(&name)
            .or_else(|| float_negate(&name))
            .or_else(|| int_float(&name))
        {
            let args = Self::value_args(c)?;
            let dst1 = dst.as_ref().and_then(|v| v.locals.first().copied());
            let args = args
                .iter()
                .map(|(_, a)| self.scalar1(a))
                .collect::<R<Vec<_>>>()?;
            let ty = match ty {
                Some(t) => t,
                None => match args.first() {
                    Some(Operand::Local(l)) => self.locals[*l as usize],
                    _ => I64,
                },
            };
            self.emit(Inst::Scalar {
                dst: dst1,
                op,
                ty,
                args,
            });
            return Ok(());
        }
        let Some(id) = registry::id(&name) else {
            return unsupported(format!("call of `{name}`"));
        };
        if let Some(cap) = registry::entry(id).capability {
            self.require_caps(
                c,
                [y::Named {
                    path: vec![cap.to_owned()],
                    args: vec![],
                }],
            )?;
        }
        if matches!(
            id,
            id::STD_JSON_DUMP | id::STD_JSON_PARSE | id::STD_CSV_DUMP | id::STD_CSV_PARSE
        ) {
            self.checked_codec(c, id, dst.as_ref())?;
        }
        if self.site_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.hooked_call(id, c, dst.clone())? {
            return Ok(());
        }
        if matches!(
            id,
            id::STD_LIST_MUT_VIEW | id::STD_ENCODING_BYTEARRAY_MUT_VIEW
        ) && let [y::Arg::Place(p, _)] = c.args.as_slice()
        {
            return self.mut_view_of(p, dst.as_ref());
        }
        let args = Self::value_args(c)?;
        if [
            id::STD_ITER_OPS_DONE,
            id::STD_ITER_OPS_CURRENT,
            id::STD_ITER_OPS_NEXT,
            id::STD_ITER_OPS_COLLECT,
            id::STD_ITER_OPS_COUNT,
            id::STD_ITER_OPS_SUM,
            id::STD_ITER_OPS_FOLD,
        ]
        .contains(&id)
            && self.is_pipe_call(id, c)
        {
            return self.pipe_consume(id, c, dst);
        }
        let dst1 = dst.as_ref().and_then(|v| v.locals.first().copied());
        let ct = match id {
            id::STD_CT_CT_SELECT => Some(ScalarOp::CtSelect),
            id::STD_CT_CT_EQ => Some(ScalarOp::CtEq),
            id::STD_CT_CT_LT => Some(ScalarOp::CtLt),
            _ => None,
        };
        if let Some(op) = ct {
            let args = args
                .iter()
                .map(|(_, a)| self.scalar1(a))
                .collect::<R<Vec<_>>>()?;
            self.emit(Inst::Scalar {
                dst: dst1,
                op,
                ty: I64,
                args,
            });
            return Ok(());
        }
        if self.civil_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.env_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.proc_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.log_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.metrics_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.replay_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.prop_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.view_call(id, c, dst.as_ref())? {
            return Ok(());
        }
        if self.str_view_call(id, c, dst.as_ref())? {
            return Ok(());
        }
        if self.str_index_call(id, c, dst.as_ref())? {
            return Ok(());
        }
        if self.time_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.big_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.floored_call(id, c, dst.clone())? {
            return Ok(());
        }
        if self.int_num_call(id, c, dst.as_ref())? {
            return Ok(());
        }
        let set = |me: &mut Self, v: Operand| {
            if let Some(d) = dst1 {
                me.emit(Inst::Copy { dst: d, src: v });
            }
        };
        if [
            id::STD_DICT_NEW,
            id::STD_DICT_INSERT,
            id::STD_DICT_INDEX,
            id::STD_DICT_GET,
            id::STD_DICT_CONTAINS_KEY,
            id::STD_DICT_LEN,
            id::STD_DICT_REMOVE,
            id::STD_DICT_SETDEFAULT,
            id::STD_DICT_ITEMS,
            id::STD_DICT_KEYS,
            id::STD_DICT_VALUES,
            id::STD_DICT_ITER,
        ]
        .contains(&id)
        {
            return self.dict_call(id, c, dst);
        }
        if sets::IDS.contains(&id) {
            return self.set_call(id, c, dst);
        }
        self.yield_before(id);
        if self.actor_call(id, c, dst.as_ref())? {
            return Ok(());
        }
        if self.cluster_call(id, c, dst.as_ref())? {
            return Ok(());
        }
        if sorted::IDS.contains(&id) {
            return self.sorted_call(id, c, dst);
        }
        if id == id::STD_ERROR_CONTEXT {
            return self.error_call(c, dst);
        }
        if [
            id::STD_REGEX_COMPILE,
            id::STD_REGEX_ESCAPE,
            id::STD_REGEX_SEARCH,
            id::STD_REGEX_MATCH,
            id::STD_REGEX_FULLMATCH,
            id::STD_REGEX_FIND_ALL,
            id::STD_REGEX_GROUP_COUNT,
            id::STD_REGEX_SPLIT,
            id::STD_REGEX_SUB,
            id::STD_REGEX_GROUP,
            id::STD_REGEX_NAMED,
        ]
        .contains(&id)
        {
            return self.regex_call(id, c, dst);
        }
        if [
            id::STD_TEXT_CHARS,
            id::STD_TEXT_ITER,
            id::STD_TEXT_CHAR_AT,
            id::STD_PRELUDE_ORD,
            id::STD_TEXT_COUNT,
            id::STD_TEXT_IS_DIGIT,
            id::STD_TEXT_IS_ALPHA,
            id::STD_TEXT_IS_ALNUM,
            id::STD_TEXT_IS_UPPER,
            id::STD_TEXT_IS_LOWER,
            id::STD_TEXT_IS_SPACE,
            id::STD_TEXT_ISDIGIT,
            id::STD_TEXT_ISALPHA,
            id::STD_TEXT_ISALNUM,
            id::STD_TEXT_ISUPPER,
            id::STD_TEXT_ISLOWER,
            id::STD_TEXT_ISSPACE,
        ]
        .contains(&id)
        {
            return self.chars_call(id, c, dst);
        }
        if [
            id::STD_PRELUDE_PATH,
            id::STD_TEXT_AS_PATH,
            id::STD_PATH_AS_PATH,
            id::STD_PATH_TEXT,
            id::STD_PATH_PARENT,
            id::STD_PATH_NAME,
            id::STD_PATH_SUFFIX,
            id::STD_PATH_STEM,
            id::STD_PATH_NORMALIZE,
            id::STD_PATH_WITH_NAME,
            id::STD_PATH_WITH_SUFFIX,
            id::STD_PATH_JOIN,
            id::STD_PATH_IS_ABSOLUTE,
            id::STD_PATH_STARTS_WITH,
            id::STD_PATH_PARTS,
            id::STD_PATH_RELATIVE_TO,
            id::STD_PRELUDE_WINDOWSPATH,
            id::STD_PATH_WINDOWS_TEXT,
            id::STD_PATH_WINDOWS_PARENT,
            id::STD_PATH_WINDOWS_NAME,
            id::STD_PATH_WINDOWS_SUFFIX,
            id::STD_PATH_WINDOWS_STEM,
            id::STD_PATH_WINDOWS_NORMALIZE,
            id::STD_PATH_WINDOWS_WITH_NAME,
            id::STD_PATH_WINDOWS_WITH_SUFFIX,
            id::STD_PATH_WINDOWS_JOIN,
            id::STD_PATH_WINDOWS_IS_ABSOLUTE,
            id::STD_PATH_WINDOWS_STARTS_WITH,
            id::STD_PATH_WINDOWS_PARTS,
            id::STD_PATH_WINDOWS_RELATIVE_TO,
            id::STD_PATH_WINDOWS_DRIVE,
            id::STD_PATH_WINDOWS_ROOT,
            id::STD_PATH_WINDOWS_ANCHOR,
            id::STD_PATH_WINDOWS_TO_POSIX,
        ]
        .contains(&id)
        {
            return self.path_call(id, c, dst);
        }
        if [id::STD_PRELUDE_MIN, id::STD_PRELUDE_MAX].contains(&id) {
            return self.prelude_extreme(id, c, dst);
        }
        if [
            id::STD_ITER_OPS_COUNT,
            id::STD_ITER_OPS_SUM,
            id::STD_ITER_OPS_SUM_FLOAT,
            id::STD_ITER_OPS_MIN,
            id::STD_ITER_OPS_MAX,
            id::STD_ITER_OPS_MIN_NONEMPTY,
            id::STD_ITER_OPS_MAX_NONEMPTY,
            id::STD_ITER_OPS_MAP,
            id::STD_ITER_OPS_FILTER,
            id::STD_ITER_OPS_TAKE_WHILE,
            id::STD_ITER_OPS_DROP_WHILE,
            id::STD_ITER_OPS_FOLD,
            id::STD_ITER_OPS_ANY,
            id::STD_ITER_OPS_ALL,
            id::STD_ITER_OPS_FIND,
        ]
        .contains(&id)
        {
            return self.iter_closure_call(id, c, dst);
        }
        if [
            id::STD_ITER_OPS_ENUMERATE,
            id::STD_ITER_OPS_STEP_BY,
            id::STD_ITER_OPS_ZIP,
            id::STD_ITER_OPS_CHAIN,
            id::STD_ITER_OPS_TAKE,
            id::STD_ITER_OPS_SKIP,
            id::STD_ITER_OPS_WINDOWS,
            id::STD_ITER_OPS_CHUNKS,
            id::STD_ITER_OPS_NEXT,
            id::STD_ITER_OPS_COLLECT,
        ]
        .contains(&id)
        {
            return self.iter_call(id, c, dst);
        }
        if [
            id::STD_LIST_REVERSE,
            id::STD_LIST_SORT,
            id::STD_LIST_SORT_UNSTABLE,
            id::STD_PRELUDE_SORTED,
            id::STD_LIST_BISECT_LEFT,
            id::STD_LIST_BISECT_RIGHT,
            id::STD_LIST_INSORT,
            id::STD_LIST_INDEX,
            id::STD_LIST_CONTAINS,
            id::STD_MUT_SLICES_REVERSE,
            id::STD_MUT_SLICES_SORT,
            id::STD_MUT_SLICES_SORT_UNSTABLE,
        ]
        .contains(&id)
        {
            return self.ordering_call(id, c, dst);
        }
        if [
            id::STD_ENCODING_DECODE_UTF8,
            id::STD_PRELUDE_CHR,
            id::STD_ENCODING_HEX_DECODE,
            id::STD_ENCODING_BASE64_DECODE,
        ]
        .contains(&id)
        {
            return self.encoding_call(id, c, dst);
        }
        if super::scope::SCOPE_IDS.contains(&id) {
            return self.scope_call(id, c, dst);
        }
        if super::mutex::MUTEX_IDS.contains(&id) {
            return self.mutex_call(id, c, dst);
        }
        if super::once::ONCE_IDS.contains(&id) {
            return self.once_call(id, c, dst);
        }
        if super::sync::ATOMIC_IDS.contains(&id) {
            return self.atomic_call(id, c, dst);
        }
        if yan_core::arena::IDS.contains(&id) {
            return self.arena_call(id, c, dst);
        }
        if super::jsonvalue::JSON_VALUE_IDS.contains(&id) {
            return self.json_value_call(id, c, dst);
        }
        if super::ptr::PTR_IDS.contains(&id) {
            return self.ptr_call(id, c, dst);
        }
        if super::storage::STORAGE_IDS.contains(&id) {
            return self.storage_call(id, c, dst);
        }
        if id == id::STD_PANIC_HANDLED_BY {
            return self.abort_handler(c);
        }
        if super::fault::FAULT_IDS.contains(&id) {
            return self.fault_call(id, c, dst);
        }
        if super::crypto_rand::CRYPTO_RAND_IDS.contains(&id) {
            return self.crypto_rand_call(id, c, dst);
        }
        if super::rand::RAND_IDS.contains(&id) {
            return self.rand_call(id, c, dst);
        }
        if DEQUE_IDS.contains(&id) {
            return self.deque_call(id, c, dst);
        }
        if ITERTOOLS_IDS.contains(&id) {
            return self.itertools_call(id, c, dst);
        }
        if [
            id::STD_PRELUDE_HEAP,
            id::STD_COLLECTIONS_HEAP_PUSH,
            id::STD_COLLECTIONS_HEAP_POP,
            id::STD_COLLECTIONS_HEAP_PEEK,
            id::STD_COLLECTIONS_HEAP_PUSHPOP,
            id::STD_COLLECTIONS_HEAP_INTO_SORTED,
            id::STD_COLLECTIONS_HEAP_LEN,
        ]
        .contains(&id)
        {
            return self.heap_call(id, c, dst);
        }
        match (id, args.as_slice()) {
            (id::STD_IO_PRINT, [(_, a)]) => {
                let s = self.scalar1(a)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::Print,
                    args: vec![s],
                });
            }
            (id::STD_IO_EPRINT, [(_, a)]) => {
                let s = self.scalar1(a)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::Eprint,
                    args: vec![s],
                });
            }
            (
                id::STD_FS_READ | id::STD_FS_LIST_DIR | id::STD_FS_READ_OS | id::STD_FS_READ_DIR,
                [(_, path)],
            ) => {
                let (name, f) = match id {
                    id::STD_FS_READ => ("fs.read", RtFn::FsRead),
                    id::STD_FS_READ_OS => ("fs.read_os", RtFn::FsReadOs),
                    id::STD_FS_READ_DIR => ("fs.read_dir", RtFn::FsReadDir),
                    _ => ("fs.list_dir", RtFn::FsListDir),
                };
                let Some(dst) = dst else {
                    return unsupported(format!("`{name}` without a result"));
                };
                let Some((_, _, efs)) = dst.shape.variant("Err") else {
                    return unsupported(format!("`{name}` without its failure"));
                };
                // std's `FsError` and `OsStr`, never a module's own of the name (#4188).
                let fs_error = &efs[0].1;
                if !(self.types.is_std_rec(fs_error, "fs", "FsError")
                    && matches!(fs_error, Shape::Rec(_, fs) if fs.len() == 2))
                {
                    return unsupported(format!("`{name}` with another failure type"));
                }
                let path = if id == id::STD_FS_READ_OS {
                    // An `OsStr` is its one `bytes` slot.
                    let (v, shape) = self.atom_any(path)?;
                    if !(self.types.is_std_rec(&shape, "encoding", "OsStr")
                        && matches!(&shape, Shape::Rec(_, fs) if fs.len() == 1))
                    {
                        return unsupported("`fs.read_os` of a value that is not an `OsStr`");
                    }
                    v[0].clone()
                } else {
                    self.scalar1(path)?
                };
                let h = self.fs_handler(c)?;
                let p = self.rt(f, Ty::Ptr, vec![h, path.clone()]);
                let failed = self.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
                let (e, o) = self.branch(failed);
                let join = self.block_new();
                self.cur = e;
                let at = self.rt(RtFn::FsFailedAt, Ty::Ptr, vec![]);
                let reason = self.rt(RtFn::FsReason, Ty::Ptr, vec![]);
                let err = Self::variant_value(&dst.shape, "Err", vec![at, reason]);
                self.copy_to(&dst.locals, err);
                self.goto(join);
                self.cur = o;
                let ok = Self::variant_value(&dst.shape, "Ok", vec![p]);
                self.copy_to(&dst.locals, ok);
                self.goto(join);
            }
            (id::STD_TEST_FAKE_FS, [(c1, files), (c2, os_files)]) => {
                let (m, s) = self.atom_any(files)?;
                let (om, os) = self.atom_any(os_files)?;
                let h = self.rt(RtFn::FsFake, I64, vec![m[0].clone(), om[0].clone()]);
                if matches!(c1, y::Conv::Sink) {
                    self.glue(&s, &m);
                }
                if matches!(c2, y::Conv::Sink) {
                    self.glue(&os, &om);
                }
                set(self, h);
            }
            (id::STD_FS_ONLY, [(c1, read), (c2, write)]) => {
                let h = self.fs_handler(c)?;
                let ((r, sr), (w, sw)) = (self.atom_any(read)?, self.atom_any(write)?);
                let derived = self.rt(RtFn::FsOnly, I64, vec![h, r[0].clone()]);
                if matches!(c1, y::Conv::Sink) {
                    self.glue(&sr, &r);
                }
                if matches!(c2, y::Conv::Sink) {
                    self.glue(&sw, &w);
                }
                set(self, derived);
            }
            (id::STD_FS_SUB, [(conv, dir)]) => {
                let h = self.fs_handler(c)?;
                let (d, s) = self.atom_any(dir)?;
                let derived = self.rt(RtFn::FsSub, I64, vec![h, d[0].clone()]);
                if matches!(conv, y::Conv::Sink) {
                    self.glue(&s, &d);
                }
                set(self, derived);
            }
            (id::STD_IO_READ_ALL, []) => {
                let r = self.rt(RtFn::ReadAll, Ty::Ptr, vec![]);
                set(self, r);
            }
            (id::STD_IO_READ_LINE, []) => {
                let Some(dst) = dst else {
                    return unsupported("`read_line` without a result");
                };
                let p = self.rt(RtFn::ReadLine, Ty::Ptr, vec![]);
                let eof = self.scalar_op(ScalarOp::Eq, I64, vec![p.clone(), Operand::Int(0)]);
                let (e, o) = self.branch(eof);
                let join = self.block_new();
                self.cur = e;
                let none = Self::variant_value(&dst.shape, "None", Vec::new());
                self.copy_to(&dst.locals, none);
                self.goto(join);
                self.cur = o;
                let some = Self::variant_value(&dst.shape, "Some", vec![p]);
                self.copy_to(&dst.locals, some);
                self.goto(join);
                self.cur = join;
            }
            (id::STD_TEXT_UPPER | id::STD_TEXT_LOWER | id::STD_TEXT_STRIP, [(_, a)]) => {
                let f = match id {
                    id::STD_TEXT_UPPER => RtFn::StrUpper,
                    id::STD_TEXT_LOWER => RtFn::StrLower,
                    _ => RtFn::StrStrip,
                };
                let a = self.scalar1(a)?;
                let r = self.rt(f, Ty::Ptr, vec![a]);
                set(self, r);
            }
            (
                id::STD_TEXT_STARTSWITH | id::STD_TEXT_ENDSWITH | id::STD_TEXT_CONTAINS,
                [(_, a), (_, p)],
            ) => {
                let (pv, ps) = self.atom_any(p)?;
                let f = match (id, ps) {
                    (id::STD_TEXT_STARTSWITH, _) => RtFn::StrStarts,
                    (id::STD_TEXT_ENDSWITH, _) => RtFn::StrEnds,
                    (_, Shape::Char) => RtFn::StrContainsChar,
                    _ => RtFn::StrContains,
                };
                let a = self.scalar1(a)?;
                let r = self.rt(f, Ty::Bool, vec![a, pv[0].clone()]);
                set(self, r);
            }
            (id::STD_TEXT_REPLACE, [(_, a), (_, p), (_, q)]) => {
                let (a, p, q) = (self.scalar1(a)?, self.scalar1(p)?, self.scalar1(q)?);
                let r = self.rt(RtFn::StrReplace, Ty::Ptr, vec![a, p, q]);
                set(self, r);
            }
            (id::STD_TEXT_JOIN, [(_, sep), (_, l)]) => {
                let (sep, l) = (self.scalar1(sep)?, self.scalar1(l)?);
                let r = self.rt(RtFn::StrJoin, Ty::Ptr, vec![sep, l]);
                set(self, r);
            }
            (id::STD_TEXT_REPEAT, [(_, a), (_, n)]) => {
                let (a, n) = (self.scalar1(a)?, self.scalar1(n)?);
                let r = self.rt(RtFn::StrRepeat, Ty::Ptr, vec![a, n]);
                set(self, r);
            }
            (id::STD_FMT_SHOW_FIXED, [(_, x), (_, p)]) => {
                let (x, p) = (self.scalar1(x)?, self.scalar1(p)?);
                let r = self.rt(RtFn::ShowFixed, Ty::Ptr, vec![x, p]);
                set(self, r);
            }
            (id::STD_FMT_SHOW_FLOAT, [(_, x), (_, p), (_, f)]) => {
                let (x, p, f) = (self.scalar1(x)?, self.scalar1(p)?, self.scalar1(f)?);
                let r = self.rt(RtFn::ShowFloat, Ty::Ptr, vec![x, p, f]);
                set(self, r);
            }
            (id::STD_TEXT_CONCAT, [(_, a), (_, b)]) => {
                let (a, b) = (self.scalar1(a)?, self.scalar1(b)?);
                let r = self.rt(RtFn::Concat, Ty::Ptr, vec![a, b]);
                set(self, r);
            }
            (id::STD_FMT_SHOW, [(_, a)]) => {
                let (v, s) = match self.targ(c)? {
                    Some(s) => (self.atom(a, &s)?, s),
                    None => self.atom_any(a)?,
                };
                let r = self.show(&v, &s, false)?;
                set(self, r);
            }
            (id::STD_JSON_DUMP, [(_, a), (_, schema)]) => {
                let Some(shape) = self.targ(c)? else {
                    return unsupported("`json.dump` without its type");
                };
                let v = self.atom(a, &shape)?;
                let schema = self.codec_schema(c, schema, false)?;
                let buf = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(v.len() as i128)]);
                self.write(&At::Words(buf.clone(), 0), v);
                let r = self.rt(RtFn::JsonDump, Ty::Ptr, vec![buf.clone(), schema]);
                self.free(RtFn::EnvFree, buf);
                set(self, r);
            }
            (id::STD_CHAN_CHANNEL, [(_, cap)]) => {
                let ([y::TArg::Type(ty)], Some(dst)) = (c.targs.as_slice(), dst) else {
                    return unsupported("`Channel` without its type or result");
                };
                let e = self.shape(ty)?;
                let ty = yan_core::type_text(ty);
                let Shape::Tuple(ends) = &dst.shape else {
                    return unsupported("a Channel result without both endpoints");
                };
                let [tx, rx] = ends.as_slice() else {
                    return unsupported("a Channel result without both endpoints");
                };
                self.chan_endpoint(tx, &ty, true)?;
                self.chan_endpoint(rx, &ty, false)?;
                let cap = self.scalar1(cap)?;
                let words = Operand::Int(e.width() as i128);
                let rx = self.rt(RtFn::ChanNew, I64, vec![cap, words, self.chan_layout(&ty)]);
                let tx = self.chan_sender(rx.clone());
                self.copy_to(&dst.locals, vec![tx, rx]);
            }
            (id::STD_CHAN_SENDER_SEND, [(_, tx), (_, a)]) => {
                let ([y::TArg::Type(ty)], Some(dst)) = (c.targs.as_slice(), dst) else {
                    return unsupported("`send` without its type or result");
                };
                let e = self.shape(ty)?;
                let ty = yan_core::type_text(ty);
                let y::Atom::Name(name, _) = tx else {
                    return unsupported("a send without a Sender");
                };
                self.chan_endpoint(&self.name(name)?.shape, &ty, true)?;
                let tx = self.open_sender(tx)?;
                let v = self.chan_payload(a, &e)?;
                let buf = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(v.len() as i128)]);
                self.write(&At::Words(buf.clone(), 0), v);
                let st = self.blocking(
                    RtFn::ChanSend,
                    vec![
                        tx,
                        buf.clone(),
                        Operand::Int(e.width() as i128),
                        self.chan_layout(&ty),
                    ],
                );
                self.free(RtFn::EnvFree, buf);
                self.chan_result(&dst, st, |_| Vec::new())?;
            }
            (id::STD_CHAN_RECEIVER_RECV, [(_, rx)]) => {
                let ([y::TArg::Type(ty)], Some(dst)) = (c.targs.as_slice(), dst) else {
                    return unsupported("`recv` without its type or result");
                };
                let e = self.shape(ty)?;
                let ty = yan_core::type_text(ty);
                let y::Atom::Name(name, _) = rx else {
                    return unsupported("a receive without a Receiver");
                };
                self.chan_endpoint(&self.name(name)?.shape, &ty, false)?;
                self.chan_out(&dst.shape, "Some", &e)?;
                let rx = self.scalar1(rx)?;
                let out = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(e.width() as i128)]);
                let st = self.blocking(
                    RtFn::ChanRecv,
                    vec![
                        rx,
                        out.clone(),
                        Operand::Int(e.width() as i128),
                        self.chan_layout(&ty),
                    ],
                );
                self.chan_result_with(&dst, st, true, |me| {
                    me.read(&At::Words(out.clone(), 0), &e)
                })?;
                self.free(RtFn::EnvFree, out);
            }
            (id::STD_CHAN_RECEIVER_SELECT_KEY | id::STD_CHAN_SENDER_SELECT_KEY, [(_, ch)]) => {
                // The handle reserves its low two bits for the arm kind (`yan_rt::chan`).
                let key = if id == id::STD_CHAN_SENDER_SELECT_KEY {
                    let ch = self.open_sender(ch)?;
                    self.scalar_op(ScalarOp::AddChecked, I64, vec![ch, Operand::Int(1)])
                } else {
                    self.scalar1(ch)?
                };
                set(self, key);
            }
            (id::STD_PRELUDE_SELECT_WAIT, [(_, keys), (_, at)]) => {
                let Some(dst) = dst else {
                    return unsupported("`select_wait` without its result");
                };
                let (keys, at) = (self.scalar1(keys)?, self.scalar1(at)?);
                let out = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(1)]);
                let st = self.blocking(RtFn::SelectWait, vec![keys, at, out.clone()]);
                self.chan_result(&dst, st, |me| {
                    me.read(&At::Words(out.clone(), 0), &Shape::Scalar(I64))
                })?;
                self.free(RtFn::EnvFree, out);
            }
            (id::STD_CHAN_SENDER_CLOSE, [(_, y::Atom::Name(tx, _))]) => {
                // A closed `Sender` is the null channel: its drop does nothing (`yan_rt::chan`).
                let tx = self.name(tx)?.clone();
                let Shape::Chan(_, true, ty) = &tx.shape else {
                    return unsupported("`close` without a Sender layout");
                };
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::ChanDropSender,
                    args: vec![Self::ops(&tx)[0].clone(), self.chan_layout(ty)],
                });
                self.copy_to(&tx.locals, vec![Operand::Int(0)]);
            }
            (id::STD_CHAN_SENDER_TRY_SEND, [(_, tx), (_, a)]) => {
                let ([y::TArg::Type(ty)], Some(dst)) = (c.targs.as_slice(), dst) else {
                    return unsupported("`try_send` without its type or result");
                };
                let e = self.shape(ty)?;
                let ty = yan_core::type_text(ty);
                let y::Atom::Name(name, _) = tx else {
                    return unsupported("a try_send without a Sender");
                };
                self.chan_endpoint(&self.name(name)?.shape, &ty, true)?;
                let tx = self.open_sender(tx)?;
                let v_ops = self.chan_payload(a, &e)?;
                let buf = self.rt(
                    RtFn::Alloc,
                    Ty::Ptr,
                    vec![Operand::Int(v_ops.len() as i128)],
                );
                self.write(&At::Words(buf.clone(), 0), v_ops.clone());
                let in_task = Operand::Int(i128::from(self.in_task()));
                let st = self.rt(
                    RtFn::ChanTrySend,
                    I64,
                    vec![
                        tx,
                        buf.clone(),
                        Operand::Int(e.width() as i128),
                        self.chan_layout(&ty),
                        in_task,
                    ],
                );
                self.free(RtFn::EnvFree, buf);
                self.try_send_result(&dst, st, v_ops)?;
            }
            (id::STD_CHAN_RECEIVER_TRY_RECV, [(_, rx)]) => {
                let ([y::TArg::Type(ty)], Some(dst)) = (c.targs.as_slice(), dst) else {
                    return unsupported("`try_recv` without its type or result");
                };
                let e = self.shape(ty)?;
                let ty = yan_core::type_text(ty);
                let y::Atom::Name(name, _) = rx else {
                    return unsupported("a receive without a Receiver");
                };
                self.chan_endpoint(&self.name(name)?.shape, &ty, false)?;
                self.chan_out(&dst.shape, "Got", &e)?;
                let rx = self.scalar1(rx)?;
                let out = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(e.width() as i128)]);
                let in_task = Operand::Int(i128::from(self.in_task()));
                let st = self.rt(
                    RtFn::ChanTryRecv,
                    I64,
                    vec![
                        rx,
                        out.clone(),
                        Operand::Int(e.width() as i128),
                        self.chan_layout(&ty),
                        in_task,
                    ],
                );
                self.try_recv_result(&dst, st, |me| me.read(&At::Words(out.clone(), 0), &e))?;
                self.free(RtFn::EnvFree, out);
            }
            (id::STD_JSON_PARSE, [(_, a), (_, schema)]) => {
                let Some(dst) = dst else {
                    return unsupported("`json.parse` without a result");
                };
                let src = self.scalar1(a)?;
                let schema = self.codec_schema(c, schema, false)?;
                let buf = self.rt(
                    RtFn::Alloc,
                    Ty::Ptr,
                    vec![Operand::Int(dst.locals.len() as i128)],
                );
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::JsonParse,
                    args: vec![buf.clone(), src, schema],
                });
                let v = self.read(&At::Words(buf.clone(), 0), &dst.shape);
                self.copy_to(&dst.locals, v);
                self.free(RtFn::EnvFree, buf);
            }
            (id::STD_CSV_DUMP, [(_, rows), (_, delim), (_, schema)]) => {
                let (rows, delim, schema) = (
                    self.scalar1(rows)?,
                    self.scalar1(delim)?,
                    self.codec_schema(c, schema, true)?,
                );
                let r = self.rt(RtFn::CsvDump, Ty::Ptr, vec![rows, delim, schema]);
                set(self, r);
            }
            (id::STD_CSV_PARSE, [(_, a), (_, delim), (_, schema)]) => {
                let Some(dst) = dst else {
                    return unsupported("`csv.parse` without a result");
                };
                let (src, delim, schema) = (
                    self.scalar1(a)?,
                    self.scalar1(delim)?,
                    self.codec_schema(c, schema, true)?,
                );
                let buf = self.rt(
                    RtFn::Alloc,
                    Ty::Ptr,
                    vec![Operand::Int(dst.locals.len() as i128)],
                );
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::CsvParse,
                    args: vec![buf.clone(), src, delim, schema],
                });
                let v = self.read(&At::Words(buf.clone(), 0), &dst.shape);
                self.copy_to(&dst.locals, v);
                self.free(RtFn::EnvFree, buf);
            }
            (id::STD_TEXT_CHAR_COUNT, [(_, a)]) => {
                let s = self.scalar1(a)?;
                let r = self.rt(RtFn::CharCount, I64, vec![s]);
                set(self, r);
            }
            (id::STD_TEXT_GRAPHEME_COUNT, [(_, a)]) => {
                let s = self.scalar1(a)?;
                let r = self.rt(RtFn::GraphemeCount, I64, vec![s]);
                set(self, r);
            }
            (id::STD_TEXT_PARTITION, [(_, a), (_, sep)]) => {
                let (s, sep) = (self.scalar1(a)?, self.scalar1(sep)?);
                let parts = (0..3)
                    .map(|i| {
                        let args = vec![s.clone(), sep.clone(), Operand::Int(i)];
                        self.rt(RtFn::StrPartition, Ty::Ptr, args)
                    })
                    .collect();
                if let Some(d) = &dst {
                    self.copy_to(&d.locals.clone(), parts);
                }
            }
            (id::STD_TEXT_BYTE_LEN, [(_, a)]) => {
                let s = self.scalar1(a)?;
                let r = self.rt(RtFn::ByteLen, I64, vec![s]);
                set(self, r);
            }
            (
                id::STD_TEXT_SLICE_CLAMPED | id::STD_LIST_SLICE_CLAMPED,
                [(_, a), (_, b), (_, c), (_, d)],
            ) => {
                let (mut v, s) = self.atom_any(a)?;
                let mut args = vec![v.remove(0)];
                let opt = option(Shape::Scalar(I64));
                for bound in [b, c, d] {
                    args.extend(self.atom(bound, &opt)?);
                }
                let r = match &s {
                    Shape::Str if id == id::STD_TEXT_SLICE_CLAMPED => {
                        self.rt(RtFn::StrSlice, Ty::Ptr, args)
                    }
                    Shape::List(e) if id == id::STD_LIST_SLICE_CLAMPED => {
                        let l = self.rt(RtFn::ListSlice, Ty::Ptr, args);
                        if self.has_heap(e) {
                            let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
                            self.each(n, |me, i| {
                                let at = me.elem_at(l.clone(), i, e);
                                let ev = me.read(&at, e);
                                let c = me.clone_value(ev, e)?;
                                me.write(&at, c);
                                Ok(())
                            })?;
                        }
                        l
                    }
                    _ => return unsupported("a slice of this type"),
                };
                set(self, r);
            }
            (id::STD_PRELUDE_INT, [(_, a)]) => {
                let x = self.scalar1(a)?;
                let r = self.rt(RtFn::TruncF64, I64, vec![x]);
                set(self, r);
            }
            (id::STD_PRELUDE_ROUND, [(_, a)]) => {
                let x = self.scalar1(a)?;
                let r = self.rt(RtFn::RoundF64, I64, vec![x]);
                set(self, r);
            }
            // An integer's `abs` and `float` are `int_num_call`'s.
            (id::STD_PRELUDE_ABS, [(_, a)]) => {
                let (v, s) = self.atom_any(a)?;
                if s != Shape::Scalar(Ty::F64) {
                    return unsupported("`abs` of this type");
                }
                let r = self.rt(RtFn::AbsF64, Ty::F64, v);
                set(self, r);
            }
            (
                id::STD_MATH_FLOOR
                | id::STD_MATH_CEIL
                | id::STD_MATH_TRUNC
                | id::STD_MATH_NEXT_UP
                | id::STD_MATH_NEXT_DOWN,
                [(_, a)],
            ) => {
                let x = self.scalar1(a)?;
                let f = match id {
                    id::STD_MATH_FLOOR => RtFn::Floor,
                    id::STD_MATH_CEIL => RtFn::Ceil,
                    id::STD_MATH_TRUNC => RtFn::TruncF,
                    id::STD_MATH_NEXT_UP => RtFn::NextUp,
                    _ => RtFn::NextDown,
                };
                let r = self.rt(f, Ty::F64, vec![x]);
                set(self, r);
            }
            (id::STD_MATH_FMOD | id::STD_MATH_COPYSIGN, [(_, a), (_, b)]) => {
                let x = self.scalar1(a)?;
                let y = self.scalar1(b)?;
                let f = if id == id::STD_MATH_FMOD {
                    RtFn::Fmod
                } else {
                    RtFn::Copysign
                };
                let r = self.rt(f, Ty::F64, vec![x, y]);
                set(self, r);
            }
            // Two arguments: the default rounding, nearest-even. A directed mode is refused.
            (id::STD_MATH_POW, [(_, x), (_, y), (_, round)]) if self.nearest_even(round) => {
                let (x, y) = (self.scalar1(x)?, self.scalar1(y)?);
                let r = self.rt(RtFn::Pow, Ty::F64, vec![x, y]);
                set(self, r);
            }
            (id::STD_MATH_SQRT, [(_, x), (_, round)]) if self.nearest_even(round) => {
                let x = self.scalar1(x)?;
                let r = self.rt(RtFn::Sqrt, Ty::F64, vec![x]);
                set(self, r);
            }
            (_, [(_, x), (_, round)]) if math::MATH1.contains(&id) && self.nearest_even(round) => {
                let op = math::MATH1.iter().position(|&i| i == id).unwrap_or(0) as i128;
                let x = self.scalar1(x)?;
                let r = self.rt(RtFn::Math1, Ty::F64, vec![Operand::Int(op), x]);
                set(self, r);
            }
            (_, [(_, x), (_, y), rest @ ..])
                if math::MATH2.contains(&id)
                    && match rest {
                        [] => id == id::STD_MATH_REMAINDER,
                        [(_, round)] => self.nearest_even(round),
                        _ => false,
                    } =>
            {
                let op = math::MATH2.iter().position(|&i| i == id).unwrap_or(0) as i128;
                let (x, y) = (self.scalar1(x)?, self.scalar1(y)?);
                let r = self.rt(RtFn::Math2, Ty::F64, vec![Operand::Int(op), x, y]);
                set(self, r);
            }
            (_, [xs @ .., (_, round)])
                if math::rounded_op(id).is_some_and(|(_, n)| xs.len() == n)
                    && self.round_mode(round).is_some() =>
            {
                let (op, _) = math::rounded_op(id).unwrap_or((0, 0));
                let mode = self.round_mode(round).unwrap_or(Operand::Int(0));
                let mut ops = vec![Operand::Int(op), mode];
                for (_, a) in xs {
                    ops.push(self.scalar1(a)?);
                }
                ops.resize(5, Operand::F64(0.0));
                let r = self.rt(RtFn::Rounded, Ty::F64, ops);
                set(self, r);
            }
            // `math.fsum` is the Python name of `sum_exact` (R630).
            (
                id::STD_MATH_SUM_EXACT | id::STD_MATH_FSUM | id::STD_MATH_DOT_EXACT,
                [lists @ .., (_, round)],
            ) if lists.len() == if id == id::STD_MATH_DOT_EXACT { 2 } else { 1 }
                && self.round_mode(round).is_some() =>
            {
                let mode = self.round_mode(round).unwrap_or(Operand::Int(0));
                let mut ops = Vec::new();
                for (_, a) in lists {
                    ops.push(self.scalar1(a)?);
                }
                ops.resize(2, Operand::Int(0));
                ops.push(mode);
                let r = self.rt(RtFn::DotExact, Ty::F64, ops);
                set(self, r);
            }
            (id::STD_MATH_LDEXP, [(_, x), (_, n)]) => {
                let (x, n) = (self.scalar1(x)?, self.scalar1(n)?);
                let r = self.rt(RtFn::Ldexp, Ty::F64, vec![x, n]);
                set(self, r);
            }
            (id::STD_MATH_FREXP, [(_, x)]) => {
                let x = self.scalar1(x)?;
                let m = self.rt(RtFn::FrexpM, Ty::F64, vec![x.clone()]);
                let e = self.rt(RtFn::FrexpE, I64, vec![x]);
                if let Some(d) = &dst {
                    self.copy_to(&d.locals.clone(), vec![m, e]);
                }
            }
            // Only the default rounding, nearest-even; a directed mode is refused like the interpreter.
            (id::STD_MATH_POWN, [(_, x), (_, n), (_, round)]) if self.nearest_even(round) => {
                let (x, n) = (self.scalar1(x)?, self.scalar1(n)?);
                let r = self.rt(RtFn::Pown, Ty::F64, vec![x, n]);
                set(self, r);
            }
            (id::STD_MATH_IS_NAN | id::STD_MATH_IS_INF | id::STD_MATH_IS_FINITE, [(_, a)]) => {
                let x = self.scalar1(a)?;
                let f = match id {
                    id::STD_MATH_IS_NAN => RtFn::IsNan,
                    id::STD_MATH_IS_INF => RtFn::IsInf,
                    _ => RtFn::IsFinite,
                };
                let r = self.rt(f, Ty::Bool, vec![x]);
                set(self, r);
            }
            (
                id::STD_TEXT_PARSE_INT | id::STD_TEXT_PARSE_FLOAT | id::STD_TEXT_PARSE_HEX_FLOAT,
                [(_, a)],
            ) => {
                let Some(d) = &dst else {
                    return Ok(());
                };
                let ds = d.shape.clone();
                let locals = d.locals.clone();
                let s = self.scalar1(a)?;
                let (f, ty) = match id {
                    id::STD_TEXT_PARSE_INT => (RtFn::ParseInt, I64),
                    id::STD_TEXT_PARSE_FLOAT => (RtFn::ParseFloat, Ty::F64),
                    _ => (RtFn::ParseHexFloat, Ty::F64),
                };
                let buf = self.rt(RtFn::Alloc, Ty::Ptr, vec![Operand::Int(1)]);
                let ok = self.rt(f, Ty::Bool, vec![s, buf.clone()]);
                let (some, none) = self.branch(ok);
                let join = self.block_new();
                self.cur = some;
                let v = self.read(&At::Words(buf.clone(), 0), &Shape::Scalar(ty));
                self.copy_to(&locals, Self::variant_value(&ds, "Some", v));
                self.goto(join);
                self.cur = none;
                self.copy_to(&locals, Self::variant_value(&ds, "None", vec![]));
                self.goto(join);
                self.free(RtFn::EnvFree, buf);
            }
            (id::STD_TEXT_SPLITLINES, [(_, a)]) => {
                let s = self.scalar1(a)?;
                let r = self.rt(RtFn::StrSplitLines, Ty::Ptr, vec![s]);
                set(self, r);
            }
            (id::STD_TEXT_PIECE_FROM | id::STD_TEXT_PIECE_TO | id::STD_TEXT_PIECE, args) => {
                let (f, ty) = match id {
                    id::STD_TEXT_PIECE_FROM => (RtFn::StrPieceFrom, I64),
                    id::STD_TEXT_PIECE_TO => (RtFn::StrPieceTo, I64),
                    _ => (RtFn::StrPiece, Ty::Ptr),
                };
                let args = (args.iter().map(|(_, a)| self.scalar1(a))).collect::<Result<_, _>>()?;
                let r = self.rt(f, ty, args);
                set(self, r);
            }
            (id::STD_TEXT_SPLIT, [(_, a), (_, sep)]) => {
                let s = self.scalar1(a)?;
                let (tag, sep) = match sep {
                    y::Atom::Name(n, _) if n == "None" => (Operand::Int(1), Operand::Int(0)),
                    _ => {
                        let (v, shape) = self.atom_any(sep)?;
                        match shape {
                            Shape::Str => (Operand::Int(0), v[0].clone()),
                            Shape::Sum(_, vs) if vs.len() == 2 => (v[0].clone(), v[1].clone()),
                            _ => return unsupported("`std.text.split` with this separator"),
                        }
                    }
                };
                let r = self.rt(RtFn::StrSplit, Ty::Ptr, vec![s, tag, sep]);
                set(self, r);
            }
            (
                id::STD_TEXT_BYTES
                | id::STD_TEXT_INTO_BYTES
                | id::STD_ENCODING_FROM_LIST
                | id::STD_ENCODING_TO_LIST
                | id::STD_ENCODING_HEX
                | id::STD_ENCODING_DECODE_UTF8_LOSSY,
                [(_, a)],
            ) => {
                let x = self.scalar1(a)?;
                let (f, ty) = match id {
                    id::STD_TEXT_BYTES => (RtFn::BytesOfStr, Ty::Ptr),
                    id::STD_TEXT_INTO_BYTES => (RtFn::BytesFromStr, Ty::Ptr),
                    id::STD_ENCODING_FROM_LIST => (RtFn::BytesFromList, Ty::Ptr),
                    id::STD_ENCODING_TO_LIST => (RtFn::BytesToList, Ty::Ptr),
                    id::STD_ENCODING_HEX => (RtFn::BytesHex, Ty::Ptr),
                    _ => (RtFn::BytesLossy, Ty::Ptr),
                };
                let r = self.rt(f, ty, vec![x]);
                set(self, r);
            }
            (id::STD_ENCODING_BASE64, [(_, a), (_, url), (_, pad)]) => {
                let (x, url, pad) = (self.scalar1(a)?, self.scalar1(url)?, self.scalar1(pad)?);
                let r = self.rt(RtFn::Base64, Ty::Ptr, vec![x, url, pad]);
                set(self, r);
            }
            // A `set` is a dict block without values.
            (id::STD_SET_LEN, [(_, a)]) => {
                let (m, _) = self.atom_any(a)?;
                let r = self.rt(RtFn::MapLen, I64, vec![m[0].clone()]);
                set(self, r);
            }
            (id::STD_PRELUDE_BYTEARRAY, []) => {
                let empty = self.lit("");
                let r = self.rt(RtFn::BytesOfStr, Ty::Ptr, vec![empty]);
                set(self, r);
            }
            (
                id::STD_ENCODING_BYTEARRAY_FROM_BYTES | id::STD_ENCODING_BYTEARRAY_TO_BYTES,
                [(_, a)],
            ) => {
                let x = self.scalar1(a)?;
                let r = self.rt(RtFn::BytesCopy, Ty::Ptr, vec![x]);
                set(self, r);
            }
            (id::STD_ENCODING_BYTEARRAY_LEN, [(_, a)]) => {
                let x = self.scalar1(a)?;
                let r = self.rt(RtFn::BytesLen, I64, vec![x]);
                set(self, r);
            }
            (
                id::STD_ENCODING_BYTEARRAY_APPEND | id::STD_ENCODING_BYTEARRAY_EXTEND,
                [(_, a), (_, b)],
            ) => {
                let (x, y) = (self.scalar1(a)?, self.scalar1(b)?);
                let f = if id == id::STD_ENCODING_BYTEARRAY_APPEND {
                    RtFn::BytesPush
                } else {
                    RtFn::BytesExtend
                };
                self.emit(Inst::Rt {
                    dst: None,
                    f,
                    args: vec![x, y],
                });
            }
            (id::STD_ENCODING_BYTEARRAY_CLEAR, [(_, a)]) => {
                let x = self.scalar1(a)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::BytesClear,
                    args: vec![x],
                });
            }
            (id::STD_ENCODING_BYTEARRAY_POP, [(_, a)]) => {
                let x = self.scalar1(a)?;
                let r = self.rt(RtFn::BytesPop, I64, vec![x]);
                let empty = self.scalar_op(ScalarOp::Le, I64, vec![r.clone(), Operand::Int(-1)]);
                let (bad, good) = self.branch(empty);
                self.cur = bad;
                self.finish(Term::Panic("bounds.pop_bytearray"));
                self.cur = good;
                set(self, r);
            }
            (id::STD_ENCODING_LEN, [(_, a)]) => {
                let x = self.scalar1(a)?;
                let r = self.rt(RtFn::BytesLen, I64, vec![x]);
                set(self, r);
            }
            (
                id::STD_ENCODING_CONCAT | id::STD_ENCODING_STARTS_WITH | id::STD_ENCODING_ENDS_WITH,
                [(_, a), (_, b)],
            ) => {
                let (x, y) = (self.scalar1(a)?, self.scalar1(b)?);
                let (f, ty) = match id {
                    id::STD_ENCODING_CONCAT => (RtFn::BytesConcat, Ty::Ptr),
                    id::STD_ENCODING_STARTS_WITH => (RtFn::BytesStarts, Ty::Bool),
                    _ => (RtFn::BytesEnds, Ty::Bool),
                };
                let r = self.rt(f, ty, vec![x, y]);
                set(self, r);
            }
            (id::STD_ENCODING_SLICE_EXACT, [(_, a), (_, b), (_, c)]) => {
                let (x, i, j) = (self.scalar1(a)?, self.scalar1(b)?, self.scalar1(c)?);
                let r = self.rt(RtFn::BytesSlice, Ty::Ptr, vec![x, i, j]);
                set(self, r);
            }
            (id::STD_ENCODING_AT | id::STD_ENCODING_FIND, [(_, a), (_, b)]) => {
                let Some(d) = &dst else {
                    return Ok(());
                };
                let ds = d.shape.clone();
                let (x, y) = (self.scalar1(a)?, self.scalar1(b)?);
                let f = if id == id::STD_ENCODING_AT {
                    RtFn::BytesAt
                } else {
                    RtFn::BytesFind
                };
                let r = self.rt(f, I64, vec![x, y]);
                let missing = self.scalar_op(ScalarOp::Le, I64, vec![r.clone(), Operand::Int(-1)]);
                let (none, some) = self.branch(missing);
                let join = self.block_new();
                let locals = d.locals.clone();
                self.cur = none;
                self.copy_to(&locals, Self::variant_value(&ds, "None", vec![]));
                self.goto(join);
                self.cur = some;
                self.copy_to(&locals, Self::variant_value(&ds, "Some", vec![r]));
                self.goto(join);
            }
            (id::STD_TEXT_INT_OF, [(_, a)]) => {
                let s = self.scalar1(a)?;
                let r = self.rt(RtFn::IntOf, I64, vec![s]);
                set(self, r);
            }
            (id::STD_TEXT_FLOAT_OF, [(_, a)]) => {
                let s = self.scalar1(a)?;
                let r = self.rt(RtFn::FloatOf, Ty::F64, vec![s]);
                set(self, r);
            }
            (id::STD_LIST_NEW, []) => {
                let Some(e) = self.targ(c)? else {
                    return unsupported("`std.list.new` without its element type");
                };
                let r = match self.literals.start() {
                    Some(n) => self.list_filled(&e, n),
                    None => self.list_new(&e),
                };
                set(self, r);
            }
            (id::STD_LIST_APPEND, [(_, y::Atom::Name(l, _)), (_, x)]) => {
                let list = self.name(l)?.clone();
                let Shape::List(e) = &list.shape else {
                    return unsupported(format!("call of `{name}`"));
                };
                let v = self.atom(x, e)?;
                if let Some(i) = self.literals.next(l) {
                    let at = self.elem_at(Self::ops(&list)[0].clone(), Operand::Int(i), e);
                    self.write(&at, v);
                } else {
                    self.append(&Self::ops(&list)[0], e, v);
                }
            }
            (id::STD_LIST_POP, [(_, y::Atom::Name(l, _))]) => {
                let list = self.name(l)?.clone();
                let Shape::List(e) = &list.shape else {
                    return unsupported(format!("call of `{name}`"));
                };
                let lp = Self::ops(&list)[0].clone();
                let n = self.rt(RtFn::ListLen, I64, vec![lp.clone()]);
                let empty = self.scalar_op(ScalarOp::Eq, I64, vec![n.clone(), Operand::Int(0)]);
                let (bad, good) = self.branch(empty);
                self.cur = bad;
                self.finish(Term::Panic("bounds.pop_list"));
                self.cur = good;
                let last = self.scalar_op(ScalarOp::SubChecked, I64, vec![n, Operand::Int(1)]);
                let v = self.take_at(&lp, &last, e);
                match &dst {
                    Some(d) => self.copy_to(&d.locals.clone(), v),
                    None => self.glue(e, &v),
                }
            }
            (id::STD_LIST_GET, [(_, a), (_, i)]) => {
                let Some(d) = &dst else {
                    return Ok(());
                };
                let (ds, locals) = (d.shape.clone(), d.locals.clone());
                let (l, s) = self.atom_any(a)?;
                let Shape::List(e) = &s else {
                    return unsupported(format!("call of `{name}`"));
                };
                let list = l[0].clone();
                let i = self.scalar1(i)?;
                let n = self.rt(RtFn::ListLen, I64, vec![list.clone()]);
                let join = self.block_new();
                let below = self.scalar_op(ScalarOp::Lt, I64, vec![i.clone(), Operand::Int(0)]);
                let (neg, rest) = self.branch(below);
                self.cur = rest;
                let past = self.scalar_op(ScalarOp::Ge, I64, vec![i.clone(), n]);
                let (over, some) = self.branch(past);
                for b in [neg, over] {
                    self.cur = b;
                    self.copy_to(&locals, Self::variant_value(&ds, "None", vec![]));
                    self.goto(join);
                }
                self.cur = some;
                let v = self.element(&list, i, e)?;
                self.copy_to(&locals, Self::variant_value(&ds, "Some", v));
                self.goto(join);
            }
            (id::STD_LIST_INSERT, [(_, y::Atom::Name(l, _)), (_, i), (_, x)]) => {
                let list = self.name(l)?.clone();
                let Shape::List(e) = &list.shape else {
                    return unsupported(format!("call of `{name}`"));
                };
                let i = self.scalar1(i)?;
                let v = self.atom(x, e)?;
                self.insert_at(&Self::ops(&list)[0], &i, e, v);
            }
            (id::STD_LIST_SLICE_EXACT, [(_, a), (_, i), (_, j)]) => {
                let (v, s) = self.atom_any(a)?;
                let Shape::List(e) = &s else {
                    return unsupported(format!("call of `{name}`"));
                };
                let (i, j) = (self.scalar1(i)?, self.scalar1(j)?);
                let l = self.rt(RtFn::ListSliceExact, Ty::Ptr, vec![v[0].clone(), i, j]);
                if self.has_heap(e) {
                    let n = self.rt(RtFn::ListLen, I64, vec![l.clone()]);
                    self.each(n, |me, i| {
                        let at = me.elem_at(l.clone(), i, e);
                        let ev = me.read(&at, e);
                        let c = me.clone_value(ev, e)?;
                        me.write(&at, c);
                        Ok(())
                    })?;
                }
                set(self, l);
            }
            (id::STD_LIST_CONCAT, [(_, a), (_, b)]) => {
                let (av, s) = self.atom_any(a)?;
                let (bv, _) = self.atom_any(b)?;
                let Shape::List(e) = &s else {
                    return unsupported(format!("call of `{name}`"));
                };
                let out = self.list_new(e);
                for src in [av[0].clone(), bv[0].clone()] {
                    let n = self.rt(RtFn::ListLen, I64, vec![src.clone()]);
                    self.each(n, |me, i| {
                        let x = me.element(&src, i, e)?;
                        me.append(&out, e, x);
                        Ok(())
                    })?;
                }
                set(self, out);
            }
            (id::STD_LIST_REPEAT, [(_, a), (_, n)]) => {
                let (av, s) = self.atom_any(a)?;
                let Shape::List(e) = &s else {
                    return unsupported(format!("call of `{name}`"));
                };
                let n = self.scalar1(n)?;
                let out = self.rt(RtFn::ListRepeat, Ty::Ptr, vec![av[0].clone(), n]);
                if self.has_heap(e) {
                    let len = self.rt(RtFn::ListLen, I64, vec![out.clone()]);
                    self.each(len, |me, i| {
                        let at = me.elem_at(out.clone(), i, e);
                        let x = me.read(&at, e);
                        let x = me.clone_value(x, e)?;
                        me.write(&at, x);
                        Ok(())
                    })?;
                }
                set(self, out);
            }
            (id::STD_PRELUDE_SUM_FLOAT, [(_, a)]) => {
                let l = self.scalar1(a)?;
                let r = self.rt(RtFn::SumF64, Ty::F64, vec![l, Operand::Int(0)]);
                set(self, r);
            }
            // An `iter` is its list, its cursor in the `limit` slot.
            (id::STD_LIST_ITER, [(conv, a)]) => {
                let (_, s) = self.atom_any(a)?;
                let v = self.owned(conv, a, &s)?;
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::DqLimit,
                    args: vec![v[0].clone(), Operand::Int(0)],
                });
                set(self, v[0].clone());
            }
            (id::STD_PRELUDE_SET, [(conv, a)]) => {
                let r = self.set_of(conv, a)?;
                set(self, r);
            }
            (id::STD_PRELUDE_DICT, [(conv, a)]) => {
                let r = self.dict_of(conv, a)?;
                set(self, r);
            }
            (id::STD_PRELUDE_RANGE, [..]) if (1..=2).contains(&args.len()) => {
                let r = self.range_list(&args)?;
                set(self, r);
            }
            (id::STD_PRELUDE_LIST, [(conv, a)]) => {
                let (_, s) = self.atom_any(a)?;
                if !matches!(s, Shape::List(_)) {
                    return unsupported("`list` of a non-list");
                }
                let v = self.owned(conv, a, &s)?;
                set(self, v[0].clone());
            }
            // The cursor of an `iter` from `std.itertools` is the list block's `limit` slot.
            (id::STD_ITER_OPS_DONE, [(_, a)]) => {
                let l = self.scalar1(a)?;
                let pos = self.rt(RtFn::DqMaxlen, I64, vec![l.clone()]);
                let n = self.rt(RtFn::ListLen, I64, vec![l]);
                let done = self.scalar_op(ScalarOp::Ge, I64, vec![pos, n]);
                set(self, done);
            }
            (id::STD_CMP_EQ | id::STD_CMP_NE, [(_, a), (_, b)]) => {
                let (x, sx, y, sy) = self.atom_pair(a, b, self.targ(c)?)?;
                // A `Node` is its id (R403).
                let node = cluster::std_type("Node");
                let text =
                    |s: &Shape| matches!(s, Shape::Str | Shape::Path) || Some(s) == node.as_ref();
                let win = sx == Shape::WinPath;
                if sx != sy {
                    return unsupported(format!("call of `{name}` on this type"));
                }
                // Pointers compare by address alone (6.6).
                let mut r = if sx == Shape::Ptr {
                    self.scalar_op(ScalarOp::Eq, I64, vec![x[0].clone(), y[0].clone()])
                } else if win {
                    self.rt(RtFn::WinPathEq, Ty::Bool, vec![x[0].clone(), y[0].clone()])
                } else if text(&sx) {
                    self.rt(RtFn::StrEq, Ty::Bool, vec![x[0].clone(), y[0].clone()])
                } else {
                    self.eq_value(&sx, &x, &y)?
                };
                if id == id::STD_CMP_NE {
                    r = self.scalar_op(ScalarOp::Not, Ty::Bool, vec![r]);
                }
                set(self, r);
            }
            (
                id::STD_CMP_LT | id::STD_CMP_LE | id::STD_CMP_GT | id::STD_CMP_GE,
                [(_, a), (_, b)],
            ) => {
                let (x, sx, y, sy) = self.atom_pair(a, b, self.targ(c)?)?;
                if sx != sy {
                    return unsupported(format!("call of `{name}` on this type"));
                }
                let o = self.cmp_value(&sx, &x, &y)?;
                let r = match id {
                    id::STD_CMP_LT => self.scalar_op(ScalarOp::Le, I64, vec![o, Operand::Int(-1)]),
                    id::STD_CMP_LE => self.scalar_op(ScalarOp::Le, I64, vec![o, Operand::Int(0)]),
                    id::STD_CMP_GT => self.scalar_op(ScalarOp::Ge, I64, vec![o, Operand::Int(1)]),
                    _ => self.scalar_op(ScalarOp::Ge, I64, vec![o, Operand::Int(0)]),
                };
                set(self, r);
            }
            // The total order of `TotalOrd` (7.7, RFC 0169 D3): -1, 0 or 1.
            (id::STD_PRELUDE_TOTAL_CMP, [(_, a), (_, b)]) => {
                let (x, sx, y, sy) = self.atom_pair(a, b, self.targ(c)?)?;
                if sx != sy {
                    return unsupported(format!("call of `{name}` on this type"));
                }
                let o = self.cmp_value(&sx, &x, &y)?;
                set(self, o);
            }
            (id::STD_ITER_OPS_CURRENT, [(_, a)]) => {
                let (v, s) = self.atom_any(a)?;
                let Shape::List(e) = s else {
                    return unsupported("`current` of this iterator");
                };
                let l = v[0].clone();
                let pos = self.rt(RtFn::DqMaxlen, I64, vec![l.clone()]);
                let x = self.element(&l, pos.clone(), &e)?;
                let next = self.scalar_op(ScalarOp::AddChecked, I64, vec![pos, Operand::Int(1)]);
                self.emit(Inst::Rt {
                    dst: None,
                    f: RtFn::DqLimit,
                    args: vec![l, next],
                });
                if let Some(d) = &dst {
                    self.copy_to(&d.locals.clone(), x);
                }
            }
            (id::STD_LIST_LEN, [(_, a)]) => {
                let l = self.scalar1(a)?;
                let r = self.rt(RtFn::ListLen, I64, vec![l]);
                set(self, r);
            }
            _ => return unsupported(format!("call of `{name}`")),
        }
        Ok(())
    }
}

/// `neg_f64`, IEEE `negate` (RFC 0170 D1): kept out of `scalar`, whose module takes no new code.
fn float_negate(name: &str) -> Option<(ScalarOp, Option<Ty>)> {
    (name == "neg_f64").then_some((ScalarOp::Neg, Some(Ty::F64)))
}

/// `to_f64_<int>` and `trunc_f64_<int>`, the conversions between `f64` and a fixed-width integer
/// type of at most 64 bits (RFC 0172 D1, D2), with their operand type. `bigint` goes through
/// `big_call`, and a wider type is refused.
fn int_float(name: &str) -> Option<(ScalarOp, Option<Ty>)> {
    if let Some(to) = name.strip_prefix("trunc_f64_") {
        let Ty::Int(to) = scalar_ty(to)? else {
            return None;
        };
        return Some((ScalarOp::TruncF64(to), Some(Ty::F64)));
    }
    let from = scalar_ty(name.strip_prefix("to_f64_")?)?;
    matches!(from, Ty::Int(_)).then_some((ScalarOp::ToF64, Some(from)))
}
