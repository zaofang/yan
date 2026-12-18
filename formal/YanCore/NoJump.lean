import YanCore.RefCont

/-! Calls end with no `jump` (formal core, phase 2, T2, 4.5).

A function turns a `jump` that leaves it into an unsupported construct (`Sig.escape`), so a run of
a right-hand side, a contract clause or a call never ends with a `jump`, and nor does a `let`, an
assignment, an `assert` or a statement of a right-hand side (`Stmt.mayJump`). `YanCore.T2` needs
this where a join point body is checked at each `jump` to it (#3846). -/

namespace YanCore

open M

/-- A signal a loop or a join point takes: a `jump`, `break` or `continue` (#3854). -/
def Sig.esc : Sig → Bool
  | .jump .. | .brk _ | .cont _ => true
  | _ => false

/-- Whether a result is a `jump`, `break` or `continue`. -/
def Res.esc : Res α → Bool
  | .ok .. => false
  | .err e _ => e.esc

/-- A result that is not a `jump`, `break` or `continue`. -/
def NoJump (r : Res α) : Prop := r.esc = false

/-- An action that never ends with a `jump`. -/
def NJ (m : M α) : Prop := ∀ s, NoJump (m s)

theorem NoJump.err {s s' : St} (h : NoJump (Res.err e s : Res α)) : NoJump (Res.err e s' : Res β) := by
  cases e <;> first | rfl | cases h

theorem NJ.pure (a : α) : NJ (pure a : M α) := fun _ => rfl

theorem NJ.throw {e : Sig} (h : e.esc = false) : NJ (throw e : M α) := fun _ => h

theorem NJ.unsupported (w : String) : NJ (unsupported w : M α) := fun _ => rfl

theorem NJ.panic (w : String) : NJ (panic w : M α) := fun _ => rfl

theorem NJ.get : NJ (get : M St) := fun _ => rfl

theorem NJ.modify (f : St → St) : NJ (modify f : M Unit) := fun _ => rfl

theorem NJ.bind {m : M α} {k : α → M β} (hm : NJ m) (hk : ∀ a, NJ (k a)) : NJ (m >>= k) := by
  intro s
  simp only [bind_apply]
  have h1 := hm s
  cases h : m s with
  | ok a s' => exact hk a s'
  | err e s' => rw [h] at h1; exact h1.err

theorem NJ.ite {c : Prop} [Decidable c] {a b : M α} (ha : NJ a) (hb : NJ b) : NJ (if c then a else b) := by
  split <;> assumption

theorem NJ.mapM_loop {f : α → M β} (hf : ∀ a, NJ (f a)) :
    ∀ (as : List α) (acc : List β), NJ (List.mapM.loop f as acc)
  | [], acc => by simp only [List.mapM.loop]; exact NJ.pure _
  | a :: as, acc => by
    show NJ (f a >>= fun b => List.mapM.loop f as (b :: acc))
    exact NJ.bind (hf a) fun b => NJ.mapM_loop hf as _

theorem NJ.mapM {f : α → M β} (hf : ∀ a, NJ (f a)) (as : List α) : NJ (as.mapM f) := NJ.mapM_loop hf as []

theorem NJ.forM {f : α → M PUnit} (hf : ∀ a, NJ (f a)) : ∀ as : List α, NJ (as.forM f)
  | [] => NJ.pure _
  | a :: as => NJ.bind (hf a) fun _ => NJ.forM hf as

theorem NoJump.andThen {k : α → M β} (hk : ∀ a, NJ (k a)) {r : Res α} (h : NoJump r) : NoJump (r.andThen k) := by
  cases r with
  | ok a s => exact hk a s
  | err e s => exact h.err

theorem NJ.ofOutOnly {m : M α} (h : Ref.OutOnly m) : NJ m := fun s => by
  rcases h s s rfl with ⟨a, o, h1, -⟩ | ⟨e, o, he, h1, -⟩ <;> rw [h1]
  · rfl
  · cases e <;> first | rfl | cases he

theorem nj_escape (e : Sig) : NJ (throw e.escape : M α) := fun _ => by
  cases e <;> rfl

theorem nj_getVar : NJ (getVar x) := by
  unfold getVar
  exact NJ.bind NJ.get fun s => by split <;> first | exact NJ.pure _ | exact NJ.unsupported _

theorem nj_atomValue : NJ (atomValue p a) := by
  cases a with
  | lit => exact NJ.pure _
  | var x =>
    unfold atomValue
    exact NJ.bind NJ.get fun s => by
      split
      · exact NJ.pure _
      · exact NJ.ite (NJ.pure _) (NJ.unsupported _)

theorem nj_asBool : NJ (asBool v) := by
  unfold asBool; split
  · exact NJ.pure _
  · exact NJ.unsupported _

theorem nj_readPath (v : Value) (path : List Step) : NJ (readPath v path) := by
  induction path generalizing v with
  | nil => intro s; cases v <;> rfl
  | cons stp rest ih =>
    intro s
    cases stp with
    | field f =>
      cases v <;> simp only [readPath]
      all_goals first | rfl | skip
      rename_i fs
      cases fs.lookup f with
      | some w => exact ih w s
      | none => rfl
    | index a => cases v <;> rfl

theorem nj_writePath (v : Value) (path : List Step) (new : Value) : NJ (writePath v path new) := by
  induction path generalizing v with
  | nil => intro s; cases v <;> rfl
  | cons stp rest ih =>
    cases stp with
    | field f =>
      cases v
      case data n fs =>
        simp only [writePath]
        exact NJ.bind NJ.get fun s => by
          split
          · exact NJ.bind (ih _) fun _ => NJ.pure _
          · exact NJ.unsupported _
      all_goals exact fun s => rfl
    | index a => cases v <;> exact fun s => rfl

theorem nj_setVar : NJ (setVar x v) := NJ.modify _

theorem nj_closValue : NJ (closValue f caps) := by
  unfold closValue
  exact NJ.bind (NJ.mapM (fun _ => nj_getVar) _) fun _ => NJ.pure _

theorem nj_evalArgs : NJ (evalArgs p args) := by
  unfold evalArgs
  exact NJ.mapM (fun a => by split <;> first | exact nj_atomValue | exact nj_getVar | exact nj_closValue) _

theorem nj_letTail : NJ (letTail p pat v) := by
  unfold letTail; split
  · exact NJ.modify _
  · exact NJ.panic _

theorem nj_assignTail : NJ (assignTail pl v) := by
  unfold assignTail
  exact NJ.bind nj_getVar fun _ => NJ.bind (nj_writePath _ _ _) fun _ => nj_setVar

theorem nj_assertTail : NJ (assertTail v) := by
  unfold assertTail
  exact NJ.bind nj_asBool fun b => NJ.ite (NJ.pure _) (NJ.panic _)

theorem nj_simpleRhs : NJ (simpleRhs p rhs) := by
  cases rhs with
  | atom => exact nj_atomValue
  | ctor n fs =>
    unfold simpleRhs
    exact NJ.bind (NJ.mapM (fun _ => NJ.bind nj_atomValue fun _ => NJ.pure _) _) fun _ => NJ.pure _
  | tuple xs => unfold simpleRhs; exact NJ.bind (NJ.mapM (fun _ => nj_atomValue) _) fun _ => NJ.pure _
  | proj pl | copy pl | move pl => unfold simpleRhs; exact NJ.bind nj_getVar fun _ => nj_readPath _ _
  | closure => exact nj_closValue
  | call | prop | try_ => exact NJ.unsupported _

theorem nj_updateCaps : NJ (updateCaps x g outs) := by
  unfold updateCaps
  exact NJ.bind NJ.get fun s => by
    split
    · exact NJ.ite nj_setVar (NJ.pure _)
    · exact NJ.pure _

theorem nj_inoutVals : NJ (inoutVals f) := by
  unfold inoutVals
  exact NJ.mapM (fun _ => NJ.ite (NJ.bind nj_getVar fun _ => NJ.pure _) (NJ.pure _)) _

theorem nj_restoreEnv : NJ (restoreEnv saved) := NJ.modify _

theorem nj_writeCaps : NJ (writeCaps caps vs) := by
  unfold writeCaps
  exact NJ.forM (fun a => by split <;> first | exact nj_setVar | exact NJ.pure _) _

theorem nj_writeBack : NJ (writeBack args outs) := by
  unfold writeBack
  exact NJ.forM (fun a => by
    split
    · exact nj_setVar
    · exact NJ.ite nj_writeCaps (NJ.pure _)
    · exact NJ.pure _) _

theorem nj_abort : NJ (abort f saved e : M α) := by
  unfold abort
  split
  · exact NJ.bind nj_inoutVals fun _ => NJ.bind nj_restoreEnv fun _ => NJ.throw rfl
  · exact NJ.bind nj_restoreEnv fun _ => nj_escape _

theorem nj_leave : NJ (leave f saved v) := by
  unfold leave
  exact NJ.bind nj_inoutVals fun _ => NJ.bind nj_restoreEnv fun _ => NJ.pure _

theorem nj_callRet : NJ (callRet c r) := by
  unfold callRet
  exact NJ.bind nj_writeBack fun _ => NJ.pure _

theorem nj_closRet : NJ (closRet c g f k r) := by
  unfold closRet
  exact NJ.bind nj_writeBack fun _ => NJ.bind nj_updateCaps fun _ => NJ.pure _

theorem NoJump.catchThen {r : Res α} {h : Sig → M α} {k : α → M β} (hr : NoJump r)
    (hh : ∀ e, e.esc = false → NJ (h e)) (hk : ∀ a, NJ (k a)) : NoJump (r.catchThen h k) := by
  cases r with
  | ok a s => exact hk a s
  | err e s =>
    exact NoJump.andThen hk (hh e hr s)

theorem nj_failHandler (he : e.esc = false) : NJ (failHandler c f e) := by
  unfold failHandler
  split
  · exact NJ.bind nj_writeBack fun _ => NJ.throw rfl
  · exact NJ.throw he

theorem nj_closFailHandler (he : e.esc = false) : NJ (closFailHandler c g f n e) := by
  unfold closFailHandler
  split
  · exact NJ.bind nj_writeBack fun _ => NJ.bind nj_updateCaps fun _ => NJ.throw rfl
  · exact NJ.throw he

/-! ## Every judgment -/

def JInvoke (_ : Prog) (_ : Env) (_ : Fn) (_ : List Value) (_ : St)
    (r : Res (Value × List (Option Value))) : Prop := NoJump r
def JAfter (_ : Prog) (_ : Env) (_ : Fn) (_ : Option Sig) (_ : St)
    (r : Res (Value × List (Option Value))) : Prop := NoJump r
def JCheck (_ : Prog) (_ : St) (_ : List Rhs) (r : Res Unit) : Prop := NoJump r
def JCall (_ : Prog) (_ : St) (_ : Call) (r : Res Value) : Prop := NoJump r
def JRhs (_ : Prog) (_ : St) (_ : Rhs) (r : Res Value) : Prop := NoJump r

theorem nj_invokeLoop_requiresErr (_ : CheckAll p (frame f args st) f.requires (.err e s))
    (_ : JCheck p (frame f args st) f.requires (.err e s)) : JInvoke p saved f args st (abort f saved e s) :=
  nj_abort s

theorem nj_invokeLoop_body (_ : CheckAll p (frame f args st) f.requires (.ok () s))
    (_ : ExecBlock p s f.body r) (_ : AfterBody p saved f r.sig r.st r')
    (_ : JCheck p (frame f args st) f.requires (.ok () s)) (_ : True)
    (ih : JAfter p saved f r.sig r.st r') : JInvoke p saved f args st r' := ih

theorem nj_afterBody_become (_ : p.fns[g]? = some g') (_ : InvokeLoop p saved g' gargs st r)
    (ih : JInvoke p saved g' gargs st r) : JAfter p saved f (some (.become g gargs)) st r := ih

theorem nj_afterBody_becomeUnknown (_ : p.fns[g]? = none) :
    JAfter p saved f (some (.become g gargs)) st (.err (.unsupported w) (withEnv saved st)) := rfl

theorem nj_afterBody_ret (_ : sig = none ∨ ∃ v, sig = some (.ret v))
    (_ : CheckAll p (setOut (retValue sig) st) f.ensures r) (_ : JCheck p (setOut (retValue sig) st) f.ensures r) :
    JAfter p saved f sig st (r.elim (abort f saved) fun _ => leave f saved (retValue sig)) := by
  cases r with
  | ok _ s => exact nj_leave s
  | err e s => exact nj_abort s

theorem nj_afterBody_abort (_ : s.plain) : JAfter p saved f (some s) st (abort f saved s st) := nj_abort st

theorem nj_checkAll_nil : JCheck p st [] (.ok () st) := rfl

theorem nj_checkAll_err (_ : EvalRhs p st r (.err e s)) (ih : JRhs p st r (.err e s)) :
    JCheck p st (r :: rs) (.err e s) := NoJump.err ih

theorem nj_checkAll_notBool (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .err e s')
    (_ : JRhs p st r (.ok v s)) : JCheck p st (r :: rs) (.err e s') := by
  have := nj_asBool (v := v) s; rw [h] at this; exact this.err

theorem nj_checkAll_false (_ : EvalRhs p st r (.ok v s)) (_ : asBool v s = .ok false s')
    (_ : JRhs p st r (.ok v s)) : JCheck p st (r :: rs) (.err (.panic "contract") s') := rfl

theorem nj_checkAll_true (_ : EvalRhs p st r (.ok v s)) (_ : asBool v s = .ok true s')
    (_ : CheckAll p s' rs r') (_ : JRhs p st r (.ok v s)) (ih2 : JCheck p s' rs r') :
    JCheck p st (r :: rs) r' := ih2

theorem nj_callFn_argsErr (h : evalArgs p c.args st = .err e s) : JCall p st c (.err e s) := by
  have := nj_evalArgs (p := p) (args := c.args) st; rw [h] at this; exact this.err

theorem nj_callFn_builtin (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (h3 : builtin c vs = some act) : JCall p st c (act s) :=
  NJ.ofOutOnly (Ref.builtin_outOnly h3) _

theorem nj_callFn_unknown (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : builtin c vs = none) (_ : p.fns[c.callee]? = none) : JCall p st c (.err (.unsupported w) s) := rfl

theorem nj_callFn_fn (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false) (_ : builtin c vs = none)
    (_ : p.fns[c.callee]? = some f) (_ : InvokeLoop p s.env f vs s r)
    (ih : JInvoke p s.env f vs s r) : JCall p st c (r.catchThen (failHandler c f) (callRet c)) :=
  NoJump.catchThen ih (fun _ he => nj_failHandler he) fun _ => nj_callRet

theorem nj_callFn_closNone (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = none) : JCall p st c (.err (.unsupported w) s) := rfl

theorem nj_callFn_closUnknown (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (_ : closFn p g cv.length c.args = none) :
    JCall p st c (.err (.unsupported w) s) := rfl

theorem nj_callFn_clos (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (_ : closFn p g cv.length c.args = some f)
    (_ : InvokeLoop p s.env f (cv ++ vs) s r) (ih : JInvoke p s.env f (cv ++ vs) s r) :
    JCall p st c (r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length)) :=
  NoJump.catchThen ih (fun _ he => nj_closFailHandler he) fun _ => nj_closRet

theorem nj_evalRhs_try (_ : CallFn p st c r) (ih : JCall p st c r) :
    JRhs p st (.try_ c) ((r.map tryOk).catch tryHandler) := by
  cases r with
  | ok => rfl
  | err e s =>
    show NoJump (tryHandler e s)
    unfold tryHandler; split
    · rfl
    · exact ih

theorem evalRhs_noJump (h : EvalRhs p st rhs r) : NoJump r :=
  EvalRhs.rec
    (motive_1 := fun p saved f args st r _ => JInvoke p saved f args st r)
    (motive_2 := fun p saved f sig st r _ => JAfter p saved f sig st r)
    (motive_3 := fun p st rs r _ => JCheck p st rs r)
    (motive_4 := fun p st c r _ => JCall p st c r)
    (motive_5 := fun p st rhs r _ => JRhs p st rhs r)
    (motive_6 := fun _ _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ _ _ => True)
    (motive_8 := fun _ _ _ _ _ _ _ => True)
    (motive_9 := fun _ _ _ _ _ => True)
    (motive_10 := fun _ _ _ _ _ _ => True)
    (motive_11 := fun _ _ _ _ _ => True)
    nj_invokeLoop_requiresErr nj_invokeLoop_body
    nj_afterBody_become nj_afterBody_becomeUnknown nj_afterBody_ret nj_afterBody_abort
    nj_checkAll_nil nj_checkAll_err nj_checkAll_notBool nj_checkAll_false nj_checkAll_true
    nj_callFn_argsErr nj_callFn_builtin nj_callFn_unknown nj_callFn_fn
    nj_callFn_closNone nj_callFn_closUnknown nj_callFn_clos
    (fun _ ih => ih) (fun _ ih => ih) nj_evalRhs_try (fun _ => nj_simpleRhs _)
    (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    h

/-- A `let`, an assignment, an `assert` or a statement of a right-hand side ends with no `jump`. -/
theorem execStmt_noJump (h : ExecStmt p st s r) (hs : Stmt.mayJump s = false) : NoJump r := by
  cases h with
  | let_ h1 => exact (evalRhs_noJump h1).andThen fun _ => nj_letTail
  | assign h1 => exact (evalRhs_noJump h1).andThen fun _ => nj_assignTail
  | assert h1 => exact (evalRhs_noJump h1).andThen fun _ => nj_assertTail
  | rhs h1 => exact (evalRhs_noJump h1).andThen fun _ => NJ.pure _
  | simple hc => cases s <;> simp_all [Stmt.mayJump, Stmt.compound] <;> rfl
  | _ => simp [Stmt.mayJump] at hs

theorem mayJump_of_exec (h : ExecStmt p st s (.err (.jump k args) s1)) : Stmt.mayJump s = true := by
  cases e : Stmt.mayJump s
  · have := execStmt_noJump h e; cases this
  · rfl

end YanCore
