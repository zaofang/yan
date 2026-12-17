import YanCore.RefViews

/-! The entry a `ret` hands back in the reference semantics (formal core, phase 2, T2, 4.5).

A `ret` of a variable hands back the variable's view entry with the value (`Res.retMark`), and a
function's body that ends with it passes the entry on to the call (`AfterBody.ret`). What
`YanCore.T2` needs of that, proved of `YanCore.Ref` alone: a run of some text that ends with a
`ret` hands back the entry of a variable some `ret` of the text returns, which holds the value
(`RetAt`), and a run of a right-hand side, a contract clause or a call never ends with a `ret`,
since a call turns a `ret` that escapes it into an unsupported construct (`NoRet`). -/

namespace YanCore.Ref

open M

/-! ## The variables a text returns -/

mutual
/-- The variables the `ret` statements of a statement return, nested blocks included. -/
def Stmt.rets : Stmt → List String
  | .ret (.var x) => [x]
  | .if_ _ t e => Block.rets t ++ Block.rets e
  | .match_ _ arms => Stmt.retsArms arms
  | .loop _ b => Block.rets b
  | .jp _ _ b => Block.rets b
  | .par bs => Stmt.retsBranches bs
  | _ => []

def Block.rets : Block → List String
  | [] => []
  | s :: ss => Stmt.rets s ++ Block.rets ss

def Stmt.retsArms : List (Pat × Block) → List String
  | [] => []
  | (_, b) :: rest => Block.rets b ++ Stmt.retsArms rest

def Stmt.retsBranches : List Block → List String
  | [] => []
  | b :: bs => Block.rets b ++ Stmt.retsBranches bs
end

/-- The variables the bodies of some join points return. -/
def jpsRets (jps : List (String × (List String × Block))) : List String :=
  jps.flatMap fun j => Block.rets j.2.2

variable {p : Prog} {ρ : String → String}

theorem rets_mem : ∀ {b : Block} {s : Stmt}, s ∈ b → Stmt.rets s ⊆ Block.rets b
  | s' :: ss, s, h => by
    simp only [Block.rets]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact (rets_mem h).trans (List.subset_append_right _ _)

theorem jpsRets_block (b : Block) : jpsRets (blockJps b) ⊆ Block.rets b := by
  intro x h
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 hj
  cases s with
  | jp n ps body =>
    simp only [Option.some.injEq] at e; subst e
    exact rets_mem hs (by simpa [Stmt.rets] using hx)
  | _ => cases e

theorem jpsRets_lookup : ∀ {jps : List (String × (List String × Block))},
    jps.lookup k = some (ps, body) → Block.rets body ⊆ jpsRets jps
  | [], h => by cases h
  | (k', j) :: jps, h => by
    rw [lookup_cons'] at h
    simp only [jpsRets, List.flatMap_cons] at *
    split at h
    · cases h; exact List.subset_append_left _ _
    · exact (jpsRets_lookup h).trans (List.subset_append_right _ _)

theorem rets_armB (a : Atom) (q : Pat) (b : Block) : Block.rets (p.armB a q b) = Block.rets b := by
  unfold Prog.armB; split <;> simp [Block.rets, Stmt.rets]

theorem selectArmQ_rets : ∀ {arms : List (Pat × Block)}, selectArmQ p arms v = some (q, bs, b) →
    Block.rets b ⊆ Stmt.retsArms arms
  | [], h => by simp [selectArmQ] at h
  | (q', b') :: arms, h => by
    simp only [selectArmQ, List.findSome?_cons] at h
    simp only [Stmt.retsArms]
    cases hm : matchPat p q' v with
    | none => rw [hm] at h; exact (selectArmQ_rets (by simpa using h)).trans (List.subset_append_right _ _)
    | some bs' =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h; exact List.subset_append_left _ _

mutual
theorem rets_ren_stmt : ∀ s : Stmt, Stmt.rets (Stmt.ren p ρ s) = (Stmt.rets s).map (rn p ρ)
  | .ret a => by cases a <;> rfl
  | .if_ c t e => by
    simp only [Stmt.ren, Stmt.rets, List.map_append, rets_ren_block t, rets_ren_block e]
  | .match_ a arms => by simp only [Stmt.ren, Stmt.rets, rets_ren_arms arms]
  | .loop l b => by simp only [Stmt.ren, Stmt.rets, rets_ren_block b]
  | .jp k ps b => by simp only [Stmt.ren, Stmt.rets, rets_ren_block b]
  | .par bs => by simp only [Stmt.ren, Stmt.rets, rets_ren_branches bs]
  | .let_ _ _ _ _ | .assign _ _ | .break_ _ _ | .continue_ _ | .jump _ _ | .fail _ | .become _ | .assert _
  | .unreachable | .rhs _ => rfl

theorem rets_ren_block : ∀ b : Block, Block.rets (Block.ren p ρ b) = (Block.rets b).map (rn p ρ)
  | [] => rfl
  | s :: ss => by simp only [Block.ren, Block.rets, List.map_append, rets_ren_stmt s, rets_ren_block ss]

theorem rets_ren_arms : ∀ arms : List (Pat × Block),
    Stmt.retsArms (Stmt.renArms p ρ arms) = (Stmt.retsArms arms).map (rn p ρ)
  | [] => rfl
  | (q, b) :: rest => by
    simp only [Stmt.renArms, Stmt.retsArms, List.map_append, rets_ren_block b, rets_ren_arms rest]

theorem rets_ren_branches : ∀ bs : List Block,
    Stmt.retsBranches (Stmt.renBranches p ρ bs) = (Stmt.retsBranches bs).map (rn p ρ)
  | [] => rfl
  | b :: bs => by
    simp only [Stmt.renBranches, Stmt.retsBranches, List.map_append, rets_ren_block b, rets_ren_branches bs]
end

/-! ## Results that do not end with a `ret` -/

def _root_.YanCore.Sig.isRet : Sig → Bool
  | .ret _ => true
  | _ => false

def _root_.YanCore.Res.isRet : Res α → Bool
  | .ok .. => false
  | .err e _ => e.isRet

/-- A result that is not a `ret`. -/
def NoRet (r : Res α) : Prop := r.isRet = false

/-- An action that never ends with a `ret`. -/
def NR (m : M α) : Prop := ∀ s, NoRet (m s)

theorem NR.pure (a : α) : NR (pure a : M α) := fun _ => rfl

theorem NR.throw {e : Sig} (h : ∀ v, e ≠ .ret v) : NR (throw e : M α) := fun _ => by
  cases e <;> first | rfl | exact absurd rfl (h _)

theorem NR.unsupported (w : String) : NR (unsupported w : M α) := fun _ => rfl

theorem NR.panic (w : String) : NR (panic w : M α) := fun _ => rfl

theorem NR.get : NR (get : M St) := fun _ => rfl

theorem NR.modify (f : St → St) : NR (modify f : M Unit) := fun _ => rfl

theorem NR.bind {m : M α} {k : α → M β} (hm : NR m) (hk : ∀ a, NR (k a)) : NR (m >>= k) := by
  intro s
  simp only [bind_apply]
  have h1 := hm s
  cases h : m s with
  | ok a s' => exact hk a s'
  | err e s' => rw [h] at h1; exact h1

theorem NR.ite {c : Prop} [Decidable c] {a b : M α} (ha : NR a) (hb : NR b) : NR (if c then a else b) := by
  split <;> assumption

theorem NR.mapM_loop {f : α → M β} (hf : ∀ a, NR (f a)) :
    ∀ (as : List α) (acc : List β), NR (List.mapM.loop f as acc)
  | [], acc => by simp only [List.mapM.loop]; exact NR.pure _
  | a :: as, acc => by
    show NR (f a >>= fun b => List.mapM.loop f as (b :: acc))
    exact NR.bind (hf a) fun b => NR.mapM_loop hf as _

theorem NR.mapM {f : α → M β} (hf : ∀ a, NR (f a)) (as : List α) : NR (as.mapM f) := NR.mapM_loop hf as []

theorem NoRet.andThen {k : α → M β} (hk : ∀ a, NR (k a)) {r : Res α} (h : NoRet r) : NoRet (r.andThen k) := by
  cases r with
  | ok a s => exact hk a s
  | err e s => exact h

theorem NoRet.record {r : Res Unit} (h : NoRet r) (o : Option (String × (String × Nat × Nat))) :
    NoRet (r.record o) := by
  rcases o with _ | ⟨k, e⟩ <;> cases r <;> exact h

theorem NoRet.eraseView {r : Res α} (h : NoRet r) (k : String) : NoRet (r.eraseView k) := by
  cases r <;> exact h

theorem NoRet.setRview {r : Res α} (h : NoRet r) (e : Option (String × Nat × Nat)) : NoRet (r.setRview e) := by
  cases r <;> exact h

/-- Copying out a call's `inout` views keeps a result that is no `ret` (`copyEnd`). -/
theorem NoRet.copyOut {r : Res Value} (h : NoRet r) (srcs : List String) (cs : List (String × String)) :
    NoRet (copyEnd srcs cs r) := by
  unfold copyEnd; split <;> first | rfl | exact h

/-- The copies a call through a closure makes keep a result that is no `ret` (`copyBackEnd`). -/
theorem NoRet.copyBack {r : Res Value} (h : NoRet r) (cs : List (String × String)) :
    NoRet (copyBackEnd cs r) := by
  unfold copyBackEnd; split <;> first | rfl | exact h

theorem NoRet.err {r : Res α} (h : NoRet r) (hr : r = .err (.ret v) t) : False := by
  subst hr; cases h

theorem nr_getVar : NR (getVar x) := by
  unfold getVar
  exact NR.bind NR.get fun s => by split <;> first | exact NR.pure _ | exact NR.unsupported _

theorem nr_atomValue : NR (atomValue p a) := by
  cases a with
  | lit => exact NR.pure _
  | var x =>
    unfold atomValue
    exact NR.bind NR.get fun s => by
      split
      · exact NR.pure _
      · exact NR.ite (NR.pure _) (NR.unsupported _)

theorem nr_asBool : NR (asBool v) := by
  unfold asBool; split
  · exact NR.pure _
  · exact NR.unsupported _

theorem nr_readPath (v : Value) (path : List Step) : NR (readPath v path) := by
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

theorem nr_writePath (v : Value) (path : List Step) (new : Value) : NR (writePath v path new) := by
  induction path generalizing v with
  | nil => intro s; cases v <;> rfl
  | cons stp rest ih =>
    cases stp with
    | field f =>
      cases v
      case data n fs =>
        simp only [writePath]
        exact NR.bind NR.get fun s => by
          split
          · exact NR.bind (ih _) fun _ => NR.pure _
          · exact NR.unsupported _
      all_goals exact fun s => rfl
    | index a => cases v <;> exact fun s => rfl

theorem nr_setVar : NR (setVar x v) := NR.modify _

theorem nr_closValue : NR (closValue f caps) := by
  unfold closValue
  exact NR.bind (NR.mapM (fun _ => nr_getVar) _) fun _ => NR.pure _

theorem nr_evalArgs : NR (evalArgs p args) := by
  unfold evalArgs
  exact NR.mapM (fun a => by split <;> first | exact nr_atomValue | exact nr_getVar | exact nr_closValue) _

theorem nr_letTail : NR (letTail p pat v) := by
  unfold letTail; split
  · exact NR.modify _
  · exact NR.panic _

theorem nr_assignTail : NR (assignTail pl v) := by
  unfold assignTail
  exact NR.bind nr_getVar fun _ => NR.bind (nr_writePath _ _ _) fun _ => nr_setVar

theorem nr_letTailT : NR (letTailT p pat v) := fun s => by
  unfold letTailT; split
  · rfl
  · exact NR.panic _ s

theorem nr_assignTailT : NR (assignTailT pl v) := fun s => by
  have := nr_assignTail (pl := pl) (v := v) s
  unfold assignTailT; cases h : assignTail pl v s <;> rw [h] at this <;> exact this

theorem NoRet.assign {r1 : Res Value} (h : NoRet r1) : NoRet (YanCore.Ref.repoint p st pl rhs r1) := by
  unfold YanCore.Ref.repoint; split
  · exact ((h.eraseView _).andThen fun _ => nr_assignTailT).record _
  · exact h.andThen fun _ => nr_assignTailT

theorem nr_assertTail : NR (assertTail v) := by
  unfold assertTail
  exact NR.bind nr_asBool fun b => NR.ite (NR.pure _) (NR.panic _)

theorem nr_simpleRhs : NR (simpleRhs p rhs) := by
  cases rhs with
  | atom => exact nr_atomValue
  | ctor n fs =>
    unfold simpleRhs
    exact NR.bind (NR.mapM (fun _ => NR.bind nr_atomValue fun _ => NR.pure _) _) fun _ => NR.pure _
  | tuple xs => unfold simpleRhs; exact NR.bind (NR.mapM (fun _ => nr_atomValue) _) fun _ => NR.pure _
  | proj pl | copy pl | move pl => unfold simpleRhs; exact NR.bind nr_getVar fun _ => nr_readPath _ _
  | closure => exact nr_closValue
  | call | prop | try_ => exact NR.unsupported _

theorem nr_updateCaps : NR (updateCaps x g outs) := by
  unfold updateCaps
  exact NR.bind NR.get fun s => by
    split
    · exact NR.ite nr_setVar (NR.pure _)
    · exact NR.pure _

theorem NR.ofOutOnly {m : M α} (h : OutOnly m) : NR m := fun s => by
  rcases h s s rfl with ⟨a, o, h1, -⟩ | ⟨e, o, he, h1, -⟩ <;> rw [h1]
  · rfl
  · cases e <;> first | rfl | cases he

theorem escape_noRet (e : Sig) (s : St) : NoRet ((throw e.escape : M α) s) := by
  cases e <;> rfl

theorem atomValue_cases (p : Prog) (a : Atom) (st : St) :
    (∃ v, atomValue p a st = .ok v st) ∨ ∃ w, atomValue p a st = .err (.unsupported w) st := by
  cases a with
  | lit => exact .inl ⟨_, rfl⟩
  | var x =>
    simp only [atomValue, bind_apply, get_apply]
    cases st.env[x]? with
    | some v => exact .inl ⟨v, rfl⟩
    | none =>
      simp only
      split
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩

theorem atomValue_st (h : atomValue p a st = .ok v s) : s = st := by
  rcases atomValue_cases p a st with ⟨w, e⟩ | ⟨w, e⟩ <;> rw [e] at h <;> cases h
  all_goals rfl

/-- Reading a variable reads the store's variables alone. -/
theorem atomValue_var_env {s t s' : St} (h : t.env = s.env) (ha : atomValue p (.var x) s = .ok v s') :
    atomValue p (.var x) t = .ok v t := by
  cases hx : s.env[x]? with
  | some w =>
    simp [atomValue, hx] at ha
    simp [atomValue, h, hx, ha.1]
  | none =>
    simp [atomValue, hx] at ha
    simp [atomValue, h, hx]
    split at ha
    · rename_i hs; simp only [hs, if_true, pure_apply, Res.ok.injEq] at ha ⊢; exact ⟨ha.1, trivial⟩
    · cases ha
/-- A simple statement other than `ret` never ends with one. -/
theorem nr_simpleStmt (hs : ∀ a, s ≠ .ret a) : NR (simpleStmt p s) := by
  cases s with
  | break_ | continue_ => exact NR.throw fun _ => nofun
  | jump => unfold simpleStmt; exact NR.bind (NR.mapM (fun _ => nr_atomValue) _) fun _ => NR.throw fun _ => nofun
  | ret a => exact absurd rfl (hs a)
  | fail => unfold simpleStmt; exact NR.bind nr_atomValue fun _ => NR.throw fun _ => nofun
  | become c =>
    unfold simpleStmt
    exact NR.ite (NR.bind nr_evalArgs fun _ => NR.throw fun _ => nofun) (NR.unsupported _)
  | unreachable => exact NR.panic _
  | _ => exact NR.pure _

theorem retMark_of_ne {r : Res Unit} (hs : ∀ a, s ≠ .ret a) : r.retMark s = r := by
  unfold Res.retMark; split
  · rename_i a e s'; exact absurd rfl (hs a)
  · rfl

/-! ## Every judgment -/

/-- A run that ended with a `ret` handed back the entry of a variable `L` names, which holds the
returned value. -/
def RetAt (L : List String) (r : Res Unit) : Prop :=
  ∀ v t e, r = .err (.ret v) t → t.rview = some e →
    ∃ x ∈ L, atomValue p (.var x) t = .ok v t ∧ t.views[x]? = some e

theorem RetAt.mono {L L' : List String} (h : RetAt (p := p) L r) (hl : L ⊆ L') : RetAt (p := p) L' r :=
  fun v t e hr he => let ⟨x, hx, h1, h2⟩ := h v t e hr he; ⟨x, hl hx, h1, h2⟩

theorem RetAt.of_noRet {r : Res Unit} (h : NoRet r) : RetAt (p := p) L r :=
  fun _ _ _ hr _ => (h.err hr).elim

def NInvoke (_ : Prog) (_ : List (Option String)) (_ : Fn) (_ : List Value) (_ : St) (r : Res Value) : Prop := NoRet r
def NAfter (_ : Prog) (_ : List (Option String)) (_ : Fn) (_ : String → String) (_ : Option Sig) (_ : St)
    (r : Res Value) : Prop := NoRet r
def NCheck (_ : Prog) (_ : St) (_ : List Rhs) (r : Res Unit) : Prop := NoRet r
def NCall (_ : Prog) (_ : St) (_ : Call) (r : Res Value) : Prop := NoRet r
def NRhs (_ : Prog) (_ : St) (_ : Rhs) (r : Res Value) : Prop := NoRet r
def NBlock (p : Prog) (_ : St) (b : Block) (r : Res Unit) : Prop := RetAt (p := p) (Block.rets b) r
def NSeq (p : Prog) (jps : List (String × (List String × Block))) (_ : St) (ss : List Stmt) (r : Res Unit) : Prop :=
  RetAt (p := p) (Block.rets ss ++ jpsRets jps) r
def NJp (p : Prog) (jps : List (String × (List String × Block))) (_ : St) (_ : String) (_ : List Value)
    (r : Res Unit) : Prop := RetAt (p := p) (jpsRets jps) r
def NStmt (p : Prog) (_ : St) (s : Stmt) (r : Res Unit) : Prop := RetAt (p := p) (Stmt.rets s) r
def NLoop (p : Prog) (_ : St) (_ : String) (body : Block) (r : Res Unit) : Prop := RetAt (p := p) (Block.rets body) r
def NPar (p : Prog) (_ : St) (bs : List Block) (r : Res Unit) : Prop := RetAt (p := p) (Stmt.retsBranches bs) r

variable {st : St}

theorem nr_requiresErr (_ : CheckAll p (enter f tgt args st) rs (.err e s))
    (_ : NCheck p (enter f tgt args st) rs (.err e s)) : NInvoke p tgt f args st (.err e.escape s) :=
  escape_noRet e s

theorem nr_body (_ : TgtFree p f tgt) (_ : CheckAll p (enter f tgt args st) rs (.ok () s))
    (_ : ExecBlock p s b r) (_ : AfterBody p tgt f ρ r.sig r.st r')
    (_ : NCheck p (enter f tgt args st) rs (.ok () s)) (_ : NBlock p s b r)
    (ih : NAfter p tgt f ρ r.sig r.st r') : NInvoke p tgt f args st r' := ih

theorem nr_become (_ : p.fns[g]? = some g') (_ : InvokeLoop p tgt g' gargs st r)
    (ih : NInvoke p tgt g' gargs st r) :
    NAfter p tgt f ρ (some (.become g gargs)) st (passEnd (becomeCopies f tgt ρ g' st.next) r) := by
  unfold passEnd; split <;> first | rfl | exact ih

theorem nr_becomeUnknown (_ : p.fns[g]? = none) :
    NAfter p tgt f ρ (some (.become g gargs)) st (.err (.unsupported w) st) := rfl

theorem nr_ret (_ : sig = none ∨ ∃ v, sig = some (.ret v)) (_ : CheckAll p st' rs r) (_ : NCheck p st' rs r) :
    NAfter p tgt f ρ sig st ((r.elim (fun e => throw e.escape) fun _ => pure (retValue sig)).setRview x) := by
  apply NoRet.setRview
  cases r with
  | ok => rfl
  | err e s => exact escape_noRet e s

theorem nr_abort (_ : s.plain) : NAfter p tgt f ρ (some s) st (.err s.escape st) := escape_noRet s st

theorem nr_checkAll_nil : NCheck p st [] (.ok () st) := rfl

theorem nr_checkAll_err (_ : EvalRhs p st r (.err e s)) (ih : NRhs p st r (.err e s)) :
    NCheck p st (r :: rs) (.err e s) := ih

theorem nr_checkAll_notBool (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .err e s')
    (_ : NRhs p st r (.ok v s)) : NCheck p st (r :: rs) (.err e s') := by
  have := nr_asBool (v := v) s; rw [h] at this; exact this

theorem nr_checkAll_false (_ : EvalRhs p st r (.ok v s)) (_ : asBool v s = .ok false s')
    (_ : NRhs p st r (.ok v s)) : NCheck p st (r :: rs) (.err (.panic "contract") s') := rfl

theorem nr_checkAll_true (_ : EvalRhs p st r (.ok v s)) (_ : asBool v s = .ok true s')
    (_ : CheckAll p s' rs r') (_ : NRhs p st r (.ok v s)) (ih2 : NCheck p s' rs r') :
    NCheck p st (r :: rs) r' := ih2

theorem nr_callFn_argsErr (h : evalArgs p c.args st = .err e s) : NCall p st c (.err e s) := by
  have := nr_evalArgs (p := p) (args := c.args) st; rw [h] at this; exact this

theorem nr_callFn_builtin (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : strName c.callee → LiveArgs s c.args) (h3 : builtin c (viewArgs s c vs) = some act) : NCall p st c (act { s with rview := none }) :=
  NR.ofOutOnly (builtin_outOnly h3) _

theorem nr_callFn_unknown (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : builtin c vs = none) (_ : p.fns[c.callee]? = none) : NCall p st c (.err (.unsupported w) s) := rfl

theorem nr_callFn_fn (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false) (_ : builtin c vs = none)
    (_ : p.fns[c.callee]? = some f) (_ : LiveArgs s c.args) (_ : InvokeLoop p tgt f vs G r)
    (ih : NInvoke p tgt f vs G r) : NCall p st c (copyEnd srcs cs (r.setRview x)) :=
  (NoRet.setRview ih _).copyOut _ _

theorem nr_callFn_closNone (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = none) : NCall p st c (.err (.unsupported w) s) := rfl

theorem nr_callFn_closUnknown (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (_ : closFn p g cv.length c.args = none) :
    NCall p st c (.err (.unsupported w) s) := rfl

theorem closEnd_noRet {r : Res Value} (h : NoRet r) : NoRet (closEnd x g tc r) := by
  unfold closEnd
  split
  · exact NoRet.andThen (fun _ => NR.pure _) (nr_updateCaps _)
  · exact NoRet.andThen (fun _ => NR.throw fun _ h => by cases h) (nr_updateCaps _)
  · exact h

theorem nr_callFn_clos (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (_ : closFn p g cv.length c.args = some f)
    (_ : InvokeLoop p tgt f (cv ++ vs) G r)
    (ih : NInvoke p tgt f (cv ++ vs) G r) : NCall p st c (closEnd c.callee g tc (copyBackEnd cs r)) :=
  closEnd_noRet (ih.copyBack cs)

theorem nr_evalRhs_call (_ : CallFn p st c r) (ih : NCall p st c r) : NRhs p st (.call c) r := ih

theorem nr_evalRhs_prop (_ : CallFn p st c r) (ih : NCall p st c r) : NRhs p st (.prop c) r := ih

theorem nr_evalRhs_try (_ : CallFn p st c r) (ih : NCall p st c r) :
    NRhs p st (.try_ c) ((r.map tryOk).catch tryHandler) := by
  cases r with
  | ok => rfl
  | err e s =>
    show NoRet (tryHandler e s)
    unfold tryHandler; split
    · rfl
    · exact ih

theorem nr_evalRhs_simple (_ : rhs.calls = false) : NRhs p st rhs (simpleRhs p rhs st) := nr_simpleRhs st

theorem nr_execBlock_mk (_ : ExecSeq p (blockJps b) st b r) (ih : NSeq p (blockJps b) st b r) : NBlock p st b r :=
  ih.mono (List.append_subset.2 ⟨List.Subset.refl _, jpsRets_block b⟩)

theorem rseq_head : Stmt.rets s ⊆ Block.rets (s :: ss) ++ J := by
  simp only [Block.rets]; exact (List.subset_append_left _ _).trans (List.subset_append_left _ _)

theorem rseq_tail : Block.rets ss ++ J ⊆ Block.rets (s :: ss) ++ J := by
  simp only [Block.rets]; intro x hx; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]

theorem rseq_jps : J ⊆ Block.rets ss ++ J := List.subset_append_right _ _

theorem nr_execSeq_nil : NSeq p jps st [] (.ok () st) := RetAt.of_noRet rfl

theorem nr_execSeq_jp (_ : s.isJp = true) (_ : ExecSeq p jps st ss r) (ih : NSeq p jps st ss r) :
    NSeq p jps st (s :: ss) r := ih.mono rseq_tail

theorem nr_execSeq_ok (_ : s.isJp = false) (_ : ExecStmt p st s (.ok () s1)) (_ : ExecSeq p jps s1 ss r)
    (_ : NStmt p st s (.ok () s1)) (ih2 : NSeq p jps s1 ss r) : NSeq p jps st (s :: ss) r :=
  ih2.mono rseq_tail

theorem nr_execSeq_err (_ : s.isJp = false) (_ : ExecStmt p st s (.err e s1)) (_ : ∀ k a, e ≠ .jump k a)
    (ih : NStmt p st s (.err e s1)) : NSeq p jps st (s :: ss) (.err e s1) := ih.mono rseq_head

theorem nr_execSeq_jumpOk (_ : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.ok () s2)) (_ : ExecSeq p jps s2 ss r)
    (_ : NStmt p st s (.err (.jump k args) s1)) (_ : NJp p jps s1 k args (.ok () s2))
    (ih3 : NSeq p jps s2 ss r) : NSeq p jps st (s :: ss) r := ih3.mono rseq_tail

theorem nr_execSeq_jumpErr (_ : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.err e s2)) (_ : NStmt p st s (.err (.jump k args) s1))
    (ih2 : NJp p jps s1 k args (.err e s2)) : NSeq p jps st (s :: ss) (.err e s2) := ih2.mono rseq_jps

theorem nr_runJp_unknown (_ : jps.lookup k = none) : NJp p jps st k args (.err (.jump k args) st) :=
  RetAt.of_noRet rfl

theorem nr_runJp_done (h1 : jps.lookup k = some (ps, body)) (_ : ExecBlock p (bindT (ps.zip args) st) body r)
    (_ : r.jump? = none) (ih : NBlock p (bindT (ps.zip args) st) body r) : NJp p jps st k args r :=
  ih.mono (jpsRets_lookup h1)

theorem nr_runJp_jump (_ : jps.lookup k = some (ps, body))
    (_ : ExecBlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s)) (_ : RunJp p jps s k' a' r)
    (_ : NBlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s)) (ih2 : NJp p jps s k' a' r) :
    NJp p jps st k args r := ih2

theorem nr_execStmt_let (_ : EvalRhs p st r r1) (ih : NRhs p st r r1) :
    NStmt p st (.let_ m pat t r)
      ((r1.andThen (letTailT p pat)).record ((letEntry p st t pat r).or (callEntry pat r r1.st))) :=
  RetAt.of_noRet ((NoRet.andThen (fun _ => nr_letTailT) ih).record _)

theorem nr_execStmt_assign (_ : EvalRhs p st r r1) (ih : NRhs p st r r1) :
    NStmt p st (.assign pl r) (repoint p st pl r r1) :=
  RetAt.of_noRet ih.assign

theorem nr_execStmt_ifErr (h : (atomValue p c >>= asBool) st = .err e s) : NStmt p st (.if_ c t el) (.err e s) :=
  RetAt.of_noRet (by
    have := NR.bind (m := atomValue p c) (k := asBool) nr_atomValue (fun _ => nr_asBool) st
    rw [h] at this; exact this)

theorem nr_execStmt_ifTrue (_ : (atomValue p c >>= asBool) st = .ok true s) (_ : ExecBlock p s t r)
    (ih : NBlock p s t r) : NStmt p st (.if_ c t el) r := by
  unfold NStmt; simp only [Stmt.rets]; exact ih.mono (List.subset_append_left _ _)

theorem nr_execStmt_ifFalse (_ : (atomValue p c >>= asBool) st = .ok false s) (_ : ExecBlock p s el r)
    (ih : NBlock p s el r) : NStmt p st (.if_ c t el) r := by
  unfold NStmt; simp only [Stmt.rets]; exact ih.mono (List.subset_append_right _ _)

theorem nr_execStmt_matchErr (h : atomValue p a st = .err e s) : NStmt p st (.match_ a arms) (.err e s) :=
  RetAt.of_noRet (by have := nr_atomValue (p := p) (a := a) st; rw [h] at this; exact this)

theorem nr_execStmt_matchArm (_ : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (_ : p.armLet a q = none) (_ : ExecBlock p (bindT bs s) b r) (ih : NBlock p (bindT bs s) b r) :
    NStmt p st (.match_ a arms) r := by
  unfold NStmt; simp only [Stmt.rets]; exact ih.mono (selectArmQ_rets h2)

theorem nr_execStmt_matchLet (_ : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (_ : p.armLet a q = some xy) (_ : ExecBlock p s (p.armB a q b) r) (ih : NBlock p s (p.armB a q b) r) :
    NStmt p st (.match_ a arms) r := by
  unfold NStmt NBlock at *; simp only [Stmt.rets]; rw [rets_armB] at ih; exact ih.mono (selectArmQ_rets h2)

theorem nr_execStmt_matchNone (_ : atomValue p a st = .ok v s) (_ : selectArm p arms v = none) :
    NStmt p st (.match_ a arms) (.err (.panic "unreachable") s) := RetAt.of_noRet rfl

theorem nr_execStmt_loop (_ : LoopIter p st l body r) (ih : NLoop p st l body r) : NStmt p st (.loop l body) r := ih

theorem nr_execStmt_par (_ : ExecPar p st bs r) (ih : NPar p st bs r) : NStmt p st (.par bs) r := ih

theorem nr_execStmt_assert (_ : EvalRhs p st r r1) (ih : NRhs p st r r1) :
    NStmt p st (.assert r) (r1.andThen assertTail) :=
  RetAt.of_noRet (NoRet.andThen (fun _ => nr_assertTail) ih)

theorem nr_execStmt_rhs (_ : EvalRhs p st r r1) (ih : NRhs p st r r1) :
    NStmt p st (.rhs r) (r1.andThen fun _ => pure ()) :=
  RetAt.of_noRet (NoRet.andThen (fun _ => NR.pure _) ih)

theorem nr_execStmt_simple (_ : s.compound = false) (_ : RetLive st s) : NStmt p st s ((simpleStmt p s st).retMark s) := by
  by_cases hs : ∃ a, s = .ret a
  · obtain ⟨a, rfl⟩ := hs
    intro v t e hr he
    simp only [simpleStmt] at hr
    cases ha : atomValue p a st with
    | err e' s' =>
      have := nr_atomValue (p := p) (a := a) st
      rw [ha] at this
      simp only [bind_apply, ha, Res.retMark, Res.err.injEq] at hr
      rw [hr.1] at this
      simp [NoRet, Res.isRet, Sig.isRet] at this
    | ok w s' =>
      simp only [bind_apply, ha, throw_apply, Res.retMark, Res.err.injEq, Sig.ret.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      cases a with
      | lit l => simp [retView] at he
      | var x =>
        obtain rfl := atomValue_st ha
        refine ⟨x, by simp [Stmt.rets], atomValue_var_env (s := s') rfl ha, ?_⟩
        simpa [retView] using he
  · have hs' : ∀ a, s ≠ .ret a := fun a e => hs ⟨a, e⟩
    rw [retMark_of_ne hs']
    exact RetAt.of_noRet (nr_simpleStmt hs' st)

theorem nr_loopIter_again (_ : ExecBlock p st body r1) (_ : loopStep l r1 = .ok true s)
    (_ : LoopIter p (dropViews (loopDrops p body) s) l body r) (_ : NBlock p st body r1)
    (ih2 : NLoop p (dropViews (loopDrops p body) s) l body r) : NLoop p st l body r := ih2

theorem nr_loopIter_exit (_ : ExecBlock p st body r1) (_ : loopStep l r1 = .ok false s) (_ : NBlock p st body r1) :
    NLoop p st l body (.ok () s) := RetAt.of_noRet rfl

theorem nr_loopIter_err (_ : ExecBlock p st body r1) (h2 : loopStep l r1 = .err e s)
    (ih : NBlock p st body r1) : NLoop p st l body (.err e s) := by
  intro v t e' hr he
  cases hr
  cases r1 with
  | ok => cases h2
  | err e1 s1 =>
    simp only [loopStep, loopHandler] at h2
    split at h2
    · split at h2 <;> cases h2
    · split at h2 <;> cases h2
    · cases h2; exact ih _ _ _ rfl he

theorem nr_execPar_nil : NPar p st [] (.ok () st) := RetAt.of_noRet rfl

theorem nr_execPar_err (_ : ExecBlock p st b (.err e s)) (ih : NBlock p st b (.err e s)) :
    NPar p st (b :: bs) (.err e s) := by
  unfold NPar; simp only [Stmt.retsBranches]; exact ih.mono (List.subset_append_left _ _)

theorem nr_execPar_ok (_ : ExecBlock p st b (.ok () s)) (_ : ExecPar p s bs r) (_ : NBlock p st b (.ok () s))
    (ih2 : NPar p s bs r) : NPar p st (b :: bs) r := by
  unfold NPar; simp only [Stmt.retsBranches]; exact ih2.mono (List.subset_append_right _ _)

/-- A body that ended with a `ret` handed back the entry of a variable one of its `ret`s returns. -/
theorem rets_execBlock (h : ExecBlock p st b r) : NBlock p st b r :=
  ExecBlock.rec
    (motive_1 := fun p tgt f args G r _ => NInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => NAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => NCheck p G rs r)
    (motive_4 := fun p G c r _ => NCall p G c r)
    (motive_5 := fun p G rhs r _ => NRhs p G rhs r)
    (motive_6 := fun p G b r _ => NBlock p G b r)
    (motive_7 := fun p jps G ss r _ => NSeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => NJp p jps G k args r)
    (motive_9 := fun p G s r _ => NStmt p G s r)
    (motive_10 := fun p G l body r _ => NLoop p G l body r)
    (motive_11 := fun p G bs r _ => NPar p G bs r)
    nr_requiresErr nr_body nr_become nr_becomeUnknown nr_ret nr_abort
    nr_checkAll_nil nr_checkAll_err nr_checkAll_notBool nr_checkAll_false nr_checkAll_true
    nr_callFn_argsErr nr_callFn_builtin nr_callFn_unknown nr_callFn_fn
    nr_callFn_closNone nr_callFn_closUnknown nr_callFn_clos
    nr_evalRhs_call nr_evalRhs_prop nr_evalRhs_try nr_evalRhs_simple
    nr_execBlock_mk
    nr_execSeq_nil nr_execSeq_jp nr_execSeq_ok nr_execSeq_err nr_execSeq_jumpOk nr_execSeq_jumpErr
    nr_runJp_unknown nr_runJp_done nr_runJp_jump
    nr_execStmt_let nr_execStmt_assign nr_execStmt_ifErr nr_execStmt_ifTrue nr_execStmt_ifFalse
    nr_execStmt_matchErr nr_execStmt_matchArm nr_execStmt_matchLet nr_execStmt_matchNone nr_execStmt_loop nr_execStmt_par
    nr_execStmt_assert nr_execStmt_rhs nr_execStmt_simple
    nr_loopIter_again nr_loopIter_exit nr_loopIter_err
    nr_execPar_nil nr_execPar_err nr_execPar_ok
    h

end YanCore.Ref
