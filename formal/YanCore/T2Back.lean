import YanCore.T2

/-! T2, the converse (formal core, phase 2).

Every run of the reference semantics of a clean module is a run of the copy semantics, with the
same outcome and output (`t2_back`). With `t2` and the determinism of `YanCore.Sem`, a clean module
runs to an end under one semantics exactly when it does under the other, and the two runs agree
(`t2_equiv`): a program cannot observe whether `inout` passes a copy or a pointer.

The proof mirrors `YanCore.T2`: rule induction over `YanCore.Ref`, where each judgment is about
renamed text and the copy run is built for the text it came from. -/

namespace YanCore.Ref

open M

variable {p : Prog} {ρ : String → String} {L L' : String → Prop} {st G G1 G2 : St}

/-! ## The motives -/

def BInvoke (p : Prog) (tgt : List (Option String)) (f : Fn) (args : List Value) (G : St)
    (r' : Res Value) : Prop :=
  ∀ saved st, Good p → f.clean p = true → TgtOk f args tgt G → Clean G → PClean G (G.next + 1) →
    EntOk f args tgt G → VEntOk p f args tgt G → st.out = G.out → TgtFree p f tgt → EntMv p G →
    ∃ r, YanCore.InvokeLoop p saved f args st r ∧ CallRel saved (f.params.map (·.name)) tgt G r r' ∧
      RetSync G.next tgt r' ∧ CopyOuts p f tgt G r r'

def BAfter (p : Prog) (tgt : List (Option String)) (f : Fn) (ρ : String → String) (sig' : Option Sig)
    (G : St) (r' : Res Value) : Prop :=
  ∀ saved st G0 sig, ρ = frameRen f tgt G0.next → Good p → f.clean p = true → TgtFree p f tgt →
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt →
    (tgt.filterMap id).Nodup → OSigRel sig sig' → st.out = G.out →
    (OStrong sig → Rel p (· ∈ f.ensNames) ρ st G ∧ Frame f tgt G0 G ∧ VFrame p f tgt G0 G) →
    (∀ g ga, sig = some (.become g ga) → BecOk p f.inouts (Bec (Block.noWrite · f.body)) (.err (.become g ga) st : Res Unit)) →
    RetIn p ρ sig' G →
    ∃ r, YanCore.AfterBody p saved f sig st r ∧ CallRel saved (f.params.map (·.name)) tgt G0 r r' ∧
      RetSync G0.next tgt r' ∧ CopyOuts p f tgt G0 r r'

def BCheck (p : Prog) (G : St) (rs' : List Rhs) (r' : Res Unit) : Prop :=
  ∀ ρ st rs later, rs' = rs.map (Rhs.ren p ρ) → Good p → Rel p (· ∈ rs.flatMap Rhs.names ++ later) ρ st G → Kept p ρ G (fun x => rs.all (Rhs.noWrite x)) →
    VKept p ρ G (QLive (rs.flatMap Rhs.names ++ later) fun y => rs.all (Rhs.noWrite y)) →
    rs.all (fun r => r.clean p && Rhs.noCopy p r) = true →
    ∃ r, YanCore.CheckAll p st rs r ∧ Sim p (· ∈ later) ρ G r r'

def BCall (p : Prog) (G : St) (c' : Call) (r' : Res Value) : Prop :=
  ∀ ρ st c later, c' = Call.ren p ρ c → Good p → Rel p (· ∈ c.names ++ later) ρ st G → Kept p ρ G (fun x => Rhs.noWriteC p x (.call c)) →
    VKept p ρ G (QLive (c.names ++ later) fun y => c.noWrite y) → c.clean p = true →
    ∃ r, YanCore.CallFn p st c r ∧ Sim p (· ∈ later) ρ G r r' ∧ NoBec r ∧ (c.viaVar = false → RetOk r')

def BRhs (p : Prog) (G : St) (rhs' : Rhs) (r' : Res Value) : Prop :=
  ∀ ρ st rhs later, rhs' = Rhs.ren p ρ rhs → Good p → Rel p (· ∈ rhs.names ++ later) ρ st G → Kept p ρ G (fun x => Rhs.noWriteC p x rhs) →
    VKept p ρ G (QLive (rhs.names ++ later) fun y => Rhs.noWrite y rhs) → rhs.clean p = true →
    ∃ r, YanCore.EvalRhs p st rhs r ∧ Sim p (· ∈ later) ρ G r r' ∧ NoBec r ∧
      ∀ c, rhs = .call c → c.viaVar = false → RetOk r'

def BBlock (p : Prog) (G : St) (b' : Block) (r' : Res Unit) : Prop :=
  ∀ ρ st b io later, b' = Block.ren p ρ b → Good p → Rel p (· ∈ Block.names b ++ later) ρ st G → Kept p ρ G (fun x => Block.noWriteK p x b) →
    VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Block.vkeepsB p later C y b = true) →
    Block.clean p io b = true → Block.jpsKeep p b = true → Block.vsrcOk p later (blockJps b) b = true →
    ∃ r, YanCore.ExecBlock p st b r ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec (Block.noWrite · b)) r

def BSeq (p : Prog) (jps' : List (String × (List String × Block))) (G : St) (ss' : List Stmt)
    (r' : Res Unit) : Prop :=
  ∀ ρ st jps ss io later, jps' = jpsRen p ρ jps → ss' = Block.ren p ρ ss → Good p → Rel p (· ∈ Block.names ss ++ jpsNames jps ++ later) ρ st G →
    Kept p ρ G (fun x => Block.noWriteK p x ss && jpsNoWriteK p x jps) → VKept p ρ G (QSeq p jps later ss) →
    Block.clean p io ss = true → (∀ x ∈ vkeys (Block.vletsOut p ss), jpsNoWriteK p x jps = true) → JpsOk p io jps →
    Block.vsrcOk p later jps ss = true →
    ∃ r, YanCore.ExecSeq p jps st ss r ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec fun x => Block.noWrite x ss && jpsNoWrite x jps) r

def BJp (p : Prog) (jps' : List (String × (List String × Block))) (G : St) (k : String)
    (args : List Value) (r' : Res Unit) : Prop :=
  ∀ ρ st jps io later, jps' = jpsRen p ρ jps → Good p → Rel p (· ∈ jpsNames jps ++ later) ρ st G → Kept p ρ G (fun x => jpsNoWriteK p x jps) →
    VKept p ρ G (QLive (jpsNames jps ++ later) fun y => jpsKeepSrc y jps) → JpsOk p io jps →
    ∃ r, YanCore.RunJp p jps st k args r ∧ Sim p (· ∈ jpsNames jps ++ later) ρ G r r' ∧ BecOk p io (Bec (jpsNoWrite · jps)) r ∧
      DropsOnly p ρ G r'

def BStmt (p : Prog) (G : St) (s' : Stmt) (r' : Res Unit) : Prop :=
  ∀ ρ st s io later, s' = Stmt.ren p ρ s → Good p → Rel p (· ∈ Stmt.names s ++ later) ρ st G → Kept p ρ G (fun x => Stmt.noWriteK p x s) →
    VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Stmt.vkeep p later C y s = true) →
    Stmt.clean p io s = true → Stmt.vsrcOk p later s = true →
    ∃ r, YanCore.ExecStmt p st s r ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec (Stmt.noWrite · s)) r

def BLoop (p : Prog) (G : St) (l : String) (body' : Block) (r' : Res Unit) : Prop :=
  ∀ ρ st body io later, body' = Block.ren p ρ body → Good p → Rel p (· ∈ Block.names body ++ later) ρ st G → Kept p ρ G (fun x => Block.noWriteK p x body) →
    VKept p ρ G (QLive (Block.names body ++ later) fun y => Block.noWrite y body && Block.noMove y body) →
    Block.clean p io body = true → Block.loopOkL p l body = true →
    Block.vsrcOk p (Block.loopNames body ++ later) (blockJps body) body = true →
    ∃ r, YanCore.LoopIter p st l body r ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec (Block.noWrite · body)) r

def BPar (p : Prog) (G : St) (bs' : List Block) (r' : Res Unit) : Prop :=
  ∀ ρ st bs io later, bs' = Stmt.renBranches p ρ bs → Good p → Rel p (· ∈ Stmt.namesBranches bs ++ later) ρ st G → Kept p ρ G (fun x => Stmt.noWriteKBranches p x bs) →
    VKept p ρ G (QLive (Stmt.namesBranches bs ++ later) fun y => Stmt.noWriteBranches y bs && Stmt.noMoveBranches y bs) →
    Stmt.cleanBranches p io bs = true → Stmt.parKeys p bs = true → Stmt.vsrcOkBranches p later bs = true →
    ∃ r, YanCore.ExecPar p st bs r ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec (Stmt.noWriteBranches · bs)) r

/-! ## Results read backwards -/

theorem Sim.okInv' {r : Res α} (hs : Sim p L ρ G r (.ok a t)) : ∃ s, r = .ok a s ∧ Rel p L ρ s t ∧ Mono p ρ G t := by
  obtain ⟨h1, h2⟩ := hs
  cases r with
  | err => exact h1.elim
  | ok a' s => obtain ⟨rfl, hr⟩ := h1; exact ⟨s, rfl, hr, h2 trivial⟩

theorem Sim.errInv {r : Res α} (hs : Sim p L ρ G r (.err e t)) : ∃ e0 s, r = .err e0 s ∧ SigRel e0 e := by
  obtain ⟨h1, -⟩ := hs
  cases r with
  | ok => exact h1.elim
  | err e0 s => exact ⟨e0, s, rfl, h1.1⟩

theorem SigRel.eq_of_strong (h : SigRel e0 e) (hw : e.weak = false) : e0 = e := by
  cases e0 <;> simp only [SigRel] at h <;> first | exact h.symm | (obtain ⟨w, rfl⟩ := h; cases hw)

theorem Sim.strong' {r : Res α} (hs : Sim p L ρ G r (.err e t)) (hw : e.weak = false) :
    ∃ s, r = .err e s ∧ Rel p L ρ s t ∧ Mono p ρ G t := by
  obtain ⟨e0, s, rfl, he⟩ := hs.errInv
  obtain rfl := he.eq_of_strong hw
  obtain ⟨t', e1, hr, hm⟩ := hs.strong hw
  cases e1
  exact ⟨s, rfl, hr, hm⟩

theorem SigRel.noJump' (h : SigRel e0 e) (hj : ∀ k a, e ≠ .jump k a) : ∀ k a, e0 ≠ .jump k a :=
  fun k a e1 => by subst e1; simp only [SigRel] at h; exact hj k a h

theorem SigRel.plain' (h : SigRel e0 e) (hp : e.plain = true) : e0.plain = true := by
  cases e0 <;> simp only [SigRel] at h <;> first | rfl | (subst h; exact hp)

theorem OSigRel.become_eq (h : OSigRel sig (some (.become g a))) : sig = some (.become g a) := by
  cases sig with
  | none => exact h.elim
  | some e0 => rw [SigRel.eq_of_strong h rfl]

theorem OSigRel.ret_eq (h1 : sig' = none ∨ ∃ v, sig' = some (.ret v)) (h : OSigRel sig sig') : sig = sig' := by
  rcases h1 with rfl | ⟨v, rfl⟩ <;> cases sig <;> simp only [OSigRel] at h
  all_goals first | rfl | rw [SigRel.eq_of_strong h rfl]

/-! ## Renamed text, read backwards -/

theorem ren_let (he : Stmt.let_ m pat t r = Stmt.ren p ρ s0) :
    ∃ pat0 r0, s0 = .let_ m pat0 t r0 ∧ pat = Pat.ren p ρ pat0 ∧ r = Rhs.ren p ρ r0 := by
  cases s0 <;> simp [Stmt.ren] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he; exact ⟨_, _, rfl, rfl, rfl⟩

theorem ren_assign (he : Stmt.assign pl r = Stmt.ren p ρ s0) :
    ∃ pl0 r0, s0 = .assign pl0 r0 ∧ pl = Place.ren p ρ pl0 ∧ r = Rhs.ren p ρ r0 := by
  cases s0 <;> simp [Stmt.ren] at he
  obtain ⟨rfl, rfl⟩ := he; exact ⟨_, _, rfl, rfl, rfl⟩

theorem ren_if (he : Stmt.if_ c t el = Stmt.ren p ρ s0) :
    ∃ c0 t0 el0, s0 = .if_ c0 t0 el0 ∧ c = Atom.ren p ρ c0 ∧ t = Block.ren p ρ t0 ∧ el = Block.ren p ρ el0 := by
  cases s0 <;> simp [Stmt.ren] at he
  obtain ⟨rfl, rfl, rfl⟩ := he; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem ren_match (he : Stmt.match_ a arms = Stmt.ren p ρ s0) :
    ∃ a0 arms0, s0 = .match_ a0 arms0 ∧ a = Atom.ren p ρ a0 ∧ arms = Stmt.renArms p ρ arms0 := by
  cases s0 <;> simp [Stmt.ren] at he
  obtain ⟨rfl, rfl⟩ := he; exact ⟨_, _, rfl, rfl, rfl⟩

theorem ren_loop (he : Stmt.loop l body = Stmt.ren p ρ s0) :
    ∃ body0, s0 = .loop l body0 ∧ body = Block.ren p ρ body0 := by
  cases s0 <;> simp [Stmt.ren] at he
  obtain ⟨rfl, rfl⟩ := he; exact ⟨_, rfl, rfl⟩

theorem ren_par (he : Stmt.par bs = Stmt.ren p ρ s0) :
    ∃ bs0, s0 = .par bs0 ∧ bs = Stmt.renBranches p ρ bs0 := by
  cases s0 <;> simp [Stmt.ren] at he
  subst he; exact ⟨_, rfl, rfl⟩

theorem ren_assert (he : Stmt.assert r = Stmt.ren p ρ s0) : ∃ r0, s0 = .assert r0 ∧ r = Rhs.ren p ρ r0 := by
  cases s0 <;> simp [Stmt.ren] at he
  subst he; exact ⟨_, rfl, rfl⟩

theorem ren_rhs (he : Stmt.rhs r = Stmt.ren p ρ s0) : ∃ r0, s0 = .rhs r0 ∧ r = Rhs.ren p ρ r0 := by
  cases s0 <;> simp [Stmt.ren] at he
  subst he; exact ⟨_, rfl, rfl⟩

theorem ren_cons (he : s :: ss = Block.ren p ρ b) :
    ∃ s0 ss0, b = s0 :: ss0 ∧ s = Stmt.ren p ρ s0 ∧ ss = Block.ren p ρ ss0 := by
  cases b <;> simp [Block.ren] at he
  obtain ⟨rfl, rfl⟩ := he; exact ⟨_, _, rfl, rfl, rfl⟩

theorem ren_nil (he : [] = Block.ren p ρ b) : b = [] := by
  cases b <;> simp [Block.ren] at he; rfl

theorem renBr_cons (he : b :: bs = Stmt.renBranches p ρ bs0) :
    ∃ b0 bs1, bs0 = b0 :: bs1 ∧ b = Block.ren p ρ b0 ∧ bs = Stmt.renBranches p ρ bs1 := by
  cases bs0 <;> simp [Stmt.renBranches] at he
  obtain ⟨rfl, rfl⟩ := he; exact ⟨_, _, rfl, rfl, rfl⟩

theorem renBr_nil (he : [] = Stmt.renBranches p ρ bs0) : bs0 = [] := by
  cases bs0 <;> simp [Stmt.renBranches] at he; rfl

theorem ren_map_cons (he : r :: rs = rs0.map (Rhs.ren p ρ)) :
    ∃ r0 rs1, rs0 = r0 :: rs1 ∧ r = Rhs.ren p ρ r0 ∧ rs = rs1.map (Rhs.ren p ρ) := by
  cases rs0 <;> simp at he
  obtain ⟨rfl, rfl⟩ := he; exact ⟨_, _, rfl, rfl, rfl⟩

theorem lookup_jpsRen_some (h : (jpsRen p ρ jps).lookup k = some (ps, body)) :
    ∃ ps0 b0, jps.lookup k = some (ps0, b0) ∧ ps = ps0.map (rn p ρ) ∧ body = Block.ren p ρ b0 := by
  rw [lookup_jpsRen] at h
  cases e : jps.lookup k with
  | none => rw [e] at h; cases h
  | some j =>
    obtain ⟨ps0, b0⟩ := j
    rw [e] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨_, _, rfl, rfl, rfl⟩

/-! ## Contracts, right-hand sides and calls -/

theorem back_checkAll_nil : BCheck p G [] (.ok () G) := fun ρ st rs later he _ h _ _ _ => by
  cases rs with
  | nil => exact ⟨_, .nil, Sim.ok (h.mono msub) Mono.refl⟩
  | cons => cases he

theorem back_checkAll_err (_ : EvalRhs p G r (.err e s)) (ih : BRhs p G r (.err e s)) :
    BCheck p G (r :: rs) (.err e s) := fun ρ st rs0 later he hp h hk hq hc => by
  obtain ⟨r0, rs1, rfl, rfl, rfl⟩ := ren_map_cons he
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r1, h1, hs, -⟩ := ih ρ st r0 (rs1.flatMap Rhs.names ++ later) rfl hp (h.mono msub)
    (hk.head.imp fun _ hx => by simp [Rhs.noWriteC, hx]) hq.head hc.1.1
  obtain ⟨e1, s1, rfl, -⟩ := hs.errInv
  exact ⟨_, .err h1, hs.monoL msub⟩

theorem back_checkAll_notBool (_ : EvalRhs p G r (.ok v s)) (h2 : asBool v s = .err e s')
    (ih : BRhs p G r (.ok v s)) : BCheck p G (r :: rs) (.err e s') := fun ρ st rs0 later he hp h hk hq hc => by
  obtain ⟨r0, rs1, rfl, rfl, rfl⟩ := ren_map_cons he
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r1, h1, hs, -⟩ := ih ρ st r0 (rs1.flatMap Rhs.names ++ later) rfl hp (h.mono msub)
    (hk.head.imp fun _ hx => by simp [Rhs.noWriteC, hx]) hq.head hc.1.1
  obtain ⟨t, rfl, hr, -⟩ := hs.okInv'
  rcases asBool_ro (st := t) (G := s) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h2
  · cases h2
  · cases h2
    exact ⟨_, .notBool h1 e1, Sim.weakErr rfl ⟨w', rfl⟩ hr.out⟩

theorem back_checkAll_false (_ : EvalRhs p G r (.ok v s)) (h2 : asBool v s = .ok false s')
    (ih : BRhs p G r (.ok v s)) : BCheck p G (r :: rs) (.err (.panic "contract") s') :=
  fun ρ st rs0 later he hp h hk hq hc => by
  obtain ⟨r0, rs1, rfl, rfl, rfl⟩ := ren_map_cons he
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r1, h1, hs, -⟩ := ih ρ st r0 (rs1.flatMap Rhs.names ++ later) rfl hp (h.mono msub)
    (hk.head.imp fun _ hx => by simp [Rhs.noWriteC, hx]) hq.head hc.1.1
  obtain ⟨t, rfl, hr, -⟩ := hs.okInv'
  rcases asBool_ro (st := t) (G := s) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h2
  · cases h2
    exact ⟨_, .false_ h1 e1, Sim.panic hr.out⟩
  · cases h2

theorem back_checkAll_true (h0 : EvalRhs p G r (.ok v s)) (h2 : asBool v s = .ok true s')
    (_ : CheckAll p s' rs r') (ih1 : BRhs p G r (.ok v s)) (ih2 : BCheck p s' rs r') :
    BCheck p G (r :: rs) r' := fun ρ st rs0 later he hp h hk hq hc => by
  obtain ⟨r0, rs1, rfl, rfl, rfl⟩ := ren_map_cons he
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r1, h1, hs, -⟩ := ih1 ρ st r0 (rs1.flatMap Rhs.names ++ later) rfl hp (h.mono msub)
    (hk.head.imp fun _ hx => by simp [Rhs.noWriteC, hx]) hq.head hc.1.1
  obtain ⟨t, rfl, hr, hm⟩ := hs.okInv'
  rcases asBool_ro (st := t) (G := s) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h2
  · cases h2
    have hv := views_evalRhs_noCopy hp hc.1.2 h0
    obtain ⟨r2, h3, hs2⟩ := ih2 ρ t rs1 later rfl hp hr (hk.tail.call hm h.inv hv) (hq.tail.call h.inv hv) hc.2
    exact ⟨_, .true_ h1 e1 h3, hs2.mono hm⟩
  · cases h2

theorem back_evalRhs_call (_ : CallFn p G c r) (ih : BCall p G c r) : BRhs p G (.call c) r :=
  fun ρ st rhs later he hp h hk hq hc => by
  cases rhs <;> simp [Rhs.ren] at he
  subst he
  obtain ⟨r1, h1, hs, hn, hro⟩ := ih ρ st _ later rfl hp h hk hq hc
  exact ⟨r1, .call h1, hs, hn, fun c' e hv => by cases e; exact hro hv⟩

theorem back_evalRhs_prop (_ : CallFn p G c r) (ih : BCall p G c r) : BRhs p G (.prop c) r :=
  fun ρ st rhs later he hp h hk hq hc => by
  cases rhs <;> simp [Rhs.ren] at he
  subst he
  obtain ⟨r1, h1, hs, hn, -⟩ := ih ρ st _ later rfl hp h hk hq hc
  exact ⟨r1, .prop h1, hs, hn, fun _ e => by cases e⟩

theorem back_evalRhs_try (_ : CallFn p G c r) (ih : BCall p G c r) :
    BRhs p G (.try_ c) ((r.map tryOk).catch tryHandler) := fun ρ st rhs later he hp h hk hq hc => by
  cases rhs <;> simp [Rhs.ren] at he
  subst he
  obtain ⟨r1, h1, hs, hn, -⟩ := ih ρ st _ later rfl hp h hk hq hc
  refine ⟨_, .try_ h1, try_sim hs, fun g a s e => ?_, fun _ e => by cases e⟩
  cases r1 with
  | ok => cases e
  | err e' s' =>
    simp only [Res.map, Res.catch] at e
    cases e' with
    | fail => cases e
    | become g' a' => exact hn g' a' s' rfl
    | _ => simp only [tryHandler, throw_apply] at e; cases e

theorem back_evalRhs_simple (hc : rhs.calls = false) : BRhs p G rhs (simpleRhs p rhs G) :=
  fun ρ st rhs0 later he hp h _ _ _ => by
  subst he
  have hc' := (calls_ren rhs0).symm.trans hc
  have ho := simpleRhs_ren hp h rhs0 hc'
  refine ⟨_, .simple hc', (ho.sim h).monoL msub, ho.noBec, fun c e => ?_⟩
  subst e; simp [Rhs.calls] at hc'

theorem back_callFn_argsErr (h1 : evalArgs p c.args G = .err e s) : BCall p G c (.err e s) :=
  fun ρ st c0 later he hp h _ _ _ => by
  subst he
  have h1' : evalArgs p (c0.args.map (Arg.ren p ρ)) G = .err e s := h1
  rcases evalArgs_ren hp h c0.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1'
  · cases h1'
  · cases h1'
    exact ⟨_, .argsErr e1, Sim.weakErr rfl ⟨w', rfl⟩ h.out, (fun _ _ _ e => by cases e), fun _ => RetOk.err⟩

theorem back_callFn_builtin (h1 : evalArgs p c.args G = .ok vs s) (hv : c.viaVar = false)
    (_ : strName c.callee → LiveArgs s c.args) (h2 : builtin c (viewArgs s c vs) = some act) :
    BCall p G c (act { s with rview := none }) := fun ρ st c0 later he hp h hk hq hc => by
  subst he
  have h1' : evalArgs p (c0.args.map (Arg.ren p ρ)) G = .ok vs s := h1
  rcases evalArgs_ren hp h c0.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1'
  · cases h1'
    have h2' : builtin c0 vs = some act := by
      rwa [viewArgs_eq hp h.inv (fun y hy => List.mem_append_left _ hy) e2, builtin_ren (c := c0) hv] at h2
    have hm := builtin_outOnly h2'
    exact ⟨_, .builtin e1 hv h2', (hm.sim h none).monoL msub, hm.noBec _, fun _ => retOk_builtin h2 _⟩
  · cases h1'

theorem back_callFn_unknown (h1 : evalArgs p c.args G = .ok vs s) (hv : c.viaVar = false)
    (h2 : builtin c vs = none)
    (h3 : p.fns[c.callee]? = none) :
    BCall p G c (.err (.unsupported s!"call to `{c.callee}`") s) := fun ρ st c0 later he hp h hk hq hc => by
  subst he
  have h1' : evalArgs p (c0.args.map (Arg.ren p ρ)) G = .ok vs s := h1
  rcases evalArgs_ren hp h c0.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1'
  · cases h1'
    have h2' : builtin c0 vs = none := by rwa [builtin_ren (c := c0) hv] at h2
    have h3' : p.fns[c0.callee]? = none := by rwa [Call.ren_callee (c := c0) hv] at h3
    exact ⟨_, .unknown e1 hv h2' h3', Sim.weakErr rfl ⟨_, rfl⟩ h.out, (fun _ _ _ e => by cases e), fun _ => RetOk.err⟩
  · cases h1'

theorem back_callFn_fn (h1 : evalArgs p c.args G = .ok vs s) (hv : c.viaVar = false)
    (h2 : builtin c vs = none)
    (h3 : p.fns[c.callee]? = some f) (_ : LiveArgs s c.args)
    (h4r : InvokeLoop p (targets p c f) f vs
      (addViews (viewBinds p s.next f c.args s) (addPtrs (ptrBinds s.next f c.args) s)) r)
    (ih : BInvoke p (targets p c f) f vs
      (addViews (viewBinds p s.next f c.args s) (addPtrs (ptrBinds s.next f c.args) s)) r) :
    BCall p G c (copyEnd ((viewBinds p s.next f c.args s).map (·.2.1)) (copies p s.next c f)
      (r.setRview (retEntry p f c.args s r.st.rview))) := fun ρ st c0 later he hp h hk hq hc => by
  subst he
  have h1' : evalArgs p (c0.args.map (Arg.ren p ρ)) G = .ok vs s := h1
  rcases evalArgs_ren hp h c0.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1'
  · cases h1'
    have h2' : builtin c0 vs = none := by rwa [builtin_ren (c := c0) hv] at h2
    have h3' : p.fns[c0.callee]? = some f := by rwa [Call.ren_callee (c := c0) hv] at h3
    rw [targets_ptr h.inv hc hv h3'] at ih
    obtain ⟨ht, hpc, hen, hve, hvb⟩ := call_pre hp h hc hv h3' hk hq (fun y hy => List.mem_append_left _ hy) e1
      fun y hy => List.mem_append_left _ hy
    obtain ⟨hmv, hem⟩ := call_mv hp h.inv hc hv h3' ht.conv
    obtain ⟨r0, h4, hr, hrs, hco⟩ := ih st.env st hp (hp.fns _ _ h3') ht h.inv.clean hpc hen hve h.out hmv hem
    have hvc := callSt_vcall (views_invokeLoop h4r hp (hp.fns _ _ h3'))
    refine ⟨_, .fn e1 hv h2' h3' h4, (call_simC hp h hc hv h3' hk hq (fun _ hw => hw) e1 hvb (hr.setRview _)
        (hco.setRview _) (by rw [Res.setRview_st]; exact hvc)).monoL msub, callRes_noBec hr.noBec,
      fun _ => RetOk.copyEnd (retOk_fn (Fn.clean_nodup (hp.fns _ _ h3')) hve hrs) ?_⟩
    exact retEntry_notCopy hp h hc hv h3' hvb
  · cases h1'

theorem back_callFn_closNone (h1 : evalArgs p c.args G = .ok vs s) (hv : c.viaVar = true)
    (h2 : closAt s c.callee = none) :
    BCall p G c (.err (.unsupported s!"`{c.callee}` is not a closure") s) := fun ρ st c0 later he hp h hk hq hc => by
  subst he
  have h1' : evalArgs p (c0.args.map (Arg.ren p ρ)) G = .ok vs s := h1
  rcases evalArgs_ren hp h c0.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1'
  · cases h1'
    have hv0 : c0.viaVar = true := hv
    have h2' : closAt st c0.callee = none := by rwa [Call.ren_via (c := c0) hv0, closAt_ren h] at h2
    exact ⟨_, .closNone e1 hv0 h2', Sim.weakErr rfl ⟨_, rfl⟩ h.out, (fun _ _ _ e => by cases e), fun _ => RetOk.err⟩
  · cases h1'

theorem back_callFn_closUnknown (h1 : evalArgs p c.args G = .ok vs s) (hv : c.viaVar = true)
    (h2 : closAt s c.callee = some (g, cv)) (h3 : closFn p g cv.length c.args = none) :
    BCall p G c (.err (.unsupported s!"closure of `{g}`") s) := fun ρ st c0 later he hp h hk hq hc => by
  subst he
  have h1' : evalArgs p (c0.args.map (Arg.ren p ρ)) G = .ok vs s := h1
  rcases evalArgs_ren hp h c0.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1'
  · cases h1'
    have hv0 : c0.viaVar = true := hv
    have h2' : closAt st c0.callee = some (g, cv) := by rwa [Call.ren_via (c := c0) hv0, closAt_ren h] at h2
    have h3' : closFn p g cv.length c0.args = none := (closFn_ren (p := p) (ρ := ρ) c0.args).symm.trans h3
    exact ⟨_, .closUnknown e1 hv0 h2' h3', Sim.weakErr rfl ⟨_, rfl⟩ h.out, (fun _ _ _ e => by cases e), fun _ => RetOk.err⟩
  · cases h1'

theorem back_callFn_clos (h1 : evalArgs p c.args G = .ok vs s) (hv : c.viaVar = true)
    (h2 : closAt s c.callee = some (g, cv)) (h3 : closFn p g cv.length c.args = some f)
    (h4r : InvokeLoop p (viewMask p f.params (capTargets s.next f cv.length (ptrsAt s c.callee) ++ viaTargets f cv.length c.args))
      f (cv ++ vs) (capAlloc f cv (ptrsAt s c.callee) s) r)
    (ih : BInvoke p (viewMask p f.params (capTargets s.next f cv.length (ptrsAt s c.callee) ++ viaTargets f cv.length c.args))
      f (cv ++ vs) (capAlloc f cv (ptrsAt s c.callee) s) r) :
    BCall p G c (closEnd c.callee g (capTargets s.next f cv.length (ptrsAt s c.callee))
      (copyBackEnd (viewCopies p (s.next + 1) f.params
        (capTargets s.next f cv.length (ptrsAt s c.callee) ++ viaTargets f cv.length c.args)) r)) :=
  fun ρ st c0 later he hp h hk hq hc => by
  have hfc := hp.fns _ _ (closFn_some h3).1
  subst he
  replace hk : Kept p ρ G (fun x => c0.noWrite x) := hk.imp fun x hx => by
    simpa [Rhs.noWriteC, Rhs.copyPairs, show c0.viaVar = true from hv, Rhs.noWrite] using hx
  have h1' : evalArgs p (c0.args.map (Arg.ren p ρ)) G = .ok vs s := h1
  rcases evalArgs_ren hp h c0.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1'
  · cases h1'
    have hv0 : c0.viaVar = true := hv
    have h2' : closAt st c0.callee = some (g, cv) := by rwa [Call.ren_via (c := c0) hv0, closAt_ren h] at h2
    have h3' : closFn p g cv.length c0.args = some f := (closFn_ren (p := p) (ρ := ρ) c0.args).symm.trans h3
    obtain ⟨hf, hl⟩ := closFn_some h3'
    have hcl := closAt_some h2'
    have hx : p.nul c0.callee = false := by
      cases e : p.nul c0.callee
      · rfl
      · rw [h.nonul _ e] at hcl; cases hcl
    have hL := locsOk h hx hcl
    have ht : viaTargets f cv.length (Call.ren p ρ c0).args =
        (mask (f.params.drop cv.length) c0.args).map fun a => a.inoutVar?.map ρ :=
      viaTargets_ren (Call.clean_via hc hv0).1
    rw [ht, Call.ren_via (c := c0) hv0, rn_of hx] at ih h4r ⊢
    have hT := tgtOk_clos hp h hc hv0 hk hfc hL hl e1
    have hT' := hT.viewMask (p := p)
    obtain ⟨r0, h4, hr, -, hco⟩ := ih st.env st hp hfc hT'
      h.inv.clean.capAlloc (h.inv.pclean.capAlloc (by show G.next ≤ G.next + 1 + 1; omega))
      (EntOk.none (h.inv.pclean.capAlloc (Nat.le_succ _)))
      (VEntOk.none fun k hk => (h.inv.vclean k hk).mono (Nat.le_succ _)) h.out
      (TgtFree.of_conv hfc hT'.conv (fun _ _ hm => viewMask_zip hm) (tgtMv_clos h.inv hc hv0 hfc hx))
      (EntMv.none (h.inv.pclean.capAlloc (Nat.le_succ _)))
    have hr2 := copyBack_rel hT.nodup (clos_keyed hT) (clos_noPtr h.inv.pclean) hr hco
    obtain ⟨hs, hnb⟩ := clos_sim hp h hc hv0 hk hq (fun _ hw => hw) hx hcl hl hr2 (g := g)
      (VCall.copyBack (VStep.trans (VStep.of_eq (G := G) (G' := capAlloc f cv (ptrsAt G (ρ c0.callee)) G) rfl
        (Nat.le_succ _)) (views_invokeLoop h4r hp hfc).1) _)
    exact ⟨_, .clos e1 hv0 h2' h3' h4, hs.monoL msub, hnb, fun e => by rw [hv0] at e; cases e⟩
  · cases h1'

/-! ## Function bodies -/

theorem back_invokeLoop_requiresErr
    (_ : CheckAll p (enter f tgt args G) (f.requires.map (Rhs.ren p (frameRen f tgt G.next))) (.err e s))
    (ih : BCheck p (enter f tgt args G) (f.requires.map (Rhs.ren p (frameRen f tgt G.next))) (.err e s)) :
    BInvoke p tgt f args G (.err e.escape s) := fun saved st hp hf ht hc hpc hen hve ho hmv hem => by
  obtain ⟨hreq, -, -⟩ := fnClean_parts hf
  have hr := enter_rel (L := fun _ => True) hp hf ht hc hpc hen hve ho hmv hem
  have hF := enter_frame hp hf ht hc hpc hen hve (ht.val.length.trans ht.conv.length.symm) ho hmv hem
  obtain ⟨r1, h1, hs1⟩ := ih _ _ _ [] rfl hp (hr.mono fun _ _ => trivial) ((hF.kept fun x hx => enter_mark hf ht hve (fun _ _ => rfl) hx).imp fun x hx => Fn.keepsV_req hx)
    (VKept.enter ht hve) hreq
  obtain ⟨e0, s0, rfl, -⟩ := hs1.errInv
  obtain ⟨hsig, hout, hstr⟩ := hs1.parts
  exact ⟨_, .requiresErr h1, abort_call hf ht.conv hout hsig (fun hw =>
    let ⟨a, b⟩ := hstr hw; ⟨a, hF.mono b a.inv⟩), RetSync.err,
    abort_copy hf ht.conv fun hw => let ⟨a, b⟩ := hstr hw;
      ⟨a, hF.mono b a.inv, fun y e0 he => b.foreign (enter_foreign ht hve he)⟩⟩

theorem back_invokeLoop_body (_ : TgtFree p f tgt)
    (h1r : CheckAll p (enter f tgt args G) (f.requires.map (Rhs.ren p (frameRen f tgt G.next))) (.ok () s))
    (h2r : ExecBlock p s (Block.ren p (frameRen f tgt G.next) f.body) r)
    (_ : AfterBody p tgt f (frameRen f tgt G.next) r.sig r.st r')
    (ih1 : BCheck p (enter f tgt args G) (f.requires.map (Rhs.ren p (frameRen f tgt G.next))) (.ok () s))
    (ih2 : BBlock p s (Block.ren p (frameRen f tgt G.next) f.body) r)
    (ih3 : BAfter p tgt f (frameRen f tgt G.next) r.sig r.st r') : BInvoke p tgt f args G r' :=
  fun saved st hp hf ht hc hpc hen hve ho hmv hem => by
  obtain ⟨hreq, -, hbody⟩ := fnClean_parts hf
  have hr := enter_rel (L := fun _ => True) hp hf ht hc hpc hen hve ho hmv hem
  have hF := enter_frame hp hf ht hc hpc hen hve (ht.val.length.trans ht.conv.length.symm) ho hmv hem
  have hK := hF.kept (p := p) fun x hx => enter_mark hf ht hve (fun _ _ => rfl) hx
  obtain ⟨r1, h1, hs1⟩ := ih1 _ _ _ (Block.names f.body ++ f.ensNames) rfl hp (hr.mono fun _ _ => trivial)
    (hK.imp fun x hx => Fn.keepsV_req hx) (VKept.enter ht hve) hreq
  obtain ⟨t, rfl, hrt, hmt⟩ := hs1.okInv'
  have hv1 : VCall (enter f tgt args G) s := views_checkAll_vcall hp (Fn.clean_req hf) h1r
  obtain ⟨rb, h2, hsb, hbec⟩ := ih2 _ _ _ _ f.ensNames rfl hp hrt ((hK.imp fun x hx => Fn.keepsV_body hx).call hmt hr.inv hv1)
    ((VKept.enter ht hve).call hr.inv hv1) hbody (Fn.clean_views hf).2.2.1 (Fn.clean_vsrc hf)
  have hv2 : FStep ((Block.vlets p f.body).map (rn2 p (frameRen f tgt G.next))) s r.st := by
    exact ((views_execBlock h2r hp).all (vmade_srcs_block _)).mono (vlets_ren_block hrt.inv.mvrn _)
  obtain ⟨hsig, hout, hstr⟩ := hsb.parts
  obtain ⟨r0, h3, hcr, hrs, hco⟩ := ih3 saved rb.st G rb.sig rfl hp hf hmv ht.conv ht.nodup hsig hout
    (fun hs => let ⟨a, b⟩ := hstr hs; ⟨a, (hF.mono hmt hrt.inv).mono b a.inv, vframe_body hf hmv ht hve hrt.inv (hr.inv.mono fun _ _ => trivial) hv1 hv2 (hmt.trans b)⟩)
    (fun g ga e => hbec.of_sig e) (retIn_body h2r)
  exact ⟨r0, .body h1 h2 h3, hcr, hrs, hco⟩

theorem back_afterBody_become (h1 : p.fns[g]? = some g') (_ : InvokeLoop p tgt g' gargs G r)
    (ih : BInvoke p tgt g' gargs G r) :
    BAfter p tgt f ρ (some (.become g gargs)) G (passEnd (becomeCopies f tgt ρ g' G.next) r) :=
  fun saved st G0 sig hρ hp hf hmv hconv hnd hsig ho hst hbec _ => by
  subst hρ
  obtain rfl := OSigRel.become_eq hsig
  obtain ⟨hr, hF, hV⟩ := hst rfl
  obtain ⟨hK, hbs⟩ := hbec g gargs rfl g gargs st rfl
  obtain ⟨hl, hb, hvw⟩ := hbs g' h1
  obtain ⟨-, hout⟩ := outsOk_frame hf hconv hr hF
  obtain ⟨hc', hv⟩ := bec_tgt f.params tgt gargs g'.params hconv hout hb
    (hl.symm.trans (by simp [Fn.inouts])) fun k hk => (hF.keyed k hk).mono (Nat.le_of_lt hF.next)
  have hne : ∀ k, some k ∈ tgt → G.ptrs[k]? = none := fun k hk => by
    rw [hF.pkeep k ((hF.keyed k hk).mono (Nat.le_succ _))]; exact hF.noent k hk
  obtain ⟨r0, h2, hcr, hrs, hco⟩ := ih saved st hp (hp.fns g g' h1) ⟨hc', hv, hnd, hne, fun k hk => (hr.inv.vclean k hk).mono (Nat.le_succ _), hV.tnone⟩ hF.clean
    (hF.pclean.mono (Nat.le_succ _)) (EntOk.none hF.pclean) (VEntOk.none hr.inv.vclean) ho
    (TgtFree.of_conv (hp.fns g g' h1) hc'
      (bec_noView f.params tgt g'.params hvw fun q k hm => (hmv q k hm).2) (hmv.tgts hconv.length)) (EntMv.none hF.pclean)
  obtain ⟨h3, h4, h5⟩ := become_end hf hF (hF.noEnt hf (hF.noEntBec hK)) hl hb (views_invokeLoop ‹InvokeLoop p tgt g' gargs G r› hp (hp.fns g g' h1)).2 hcr hrs hco
  exact ⟨r0, .become h1 h2, h3, h4, h5⟩

theorem back_afterBody_becomeUnknown (h1 : p.fns[g]? = none) :
    BAfter p tgt f ρ (some (.become g gargs)) G (.err (.unsupported s!"become to `{g}`") G) :=
  fun saved st G0 sig _ _ _ _ _ _ hsig ho _ _ _ => by
  obtain rfl := OSigRel.become_eq hsig
  exact ⟨_, .becomeUnknown h1, ⟨ho, by simp [Sig.weak, SigRel]⟩, RetSync.err, fun _ _ e => by cases e⟩

theorem back_afterBody_ret (h1 : sig = none ∨ ∃ v, sig = some (.ret v))
    (_ : CheckAll p { G with env := G.env.insert (rn p ρ "out") (retValue sig) }
      (f.ensures.map (Rhs.ren p ρ)) r)
    (ih : BCheck p { G with env := G.env.insert (rn p ρ "out") (retValue sig) }
      (f.ensures.map (Rhs.ren p ρ)) r) :
    BAfter p tgt f ρ sig G ((r.elim (fun e => throw e.escape) fun _ => pure (retValue sig)).setRview
      (if sig.isSome then G.rview else none)) :=
  fun saved st G0 sig0 hρ hp hf _ hconv _ hsig _ hst _ hR => by
  subst hρ
  obtain rfl := OSigRel.ret_eq h1 hsig
  obtain ⟨-, hens, -⟩ := fnClean_parts hf
  obtain ⟨hr, hF, hV⟩ := hst (by rcases h1 with rfl | ⟨v, rfl⟩ <;> simp [OStrong, Sig.weak])
  have hx := out_nnul hf
  rw [rn_of hx] at ih
  have hvo : ¬VMark p (frameRen f tgt G0.next) G "out" := fun hm => (hV.mark _ hx hm).elim
    (Fn.clean_views hf).2.2.2.2 fun h' => by simp [Fn.keepsV] at h'
  have hn : G.ptrs[frameRen f tgt G0.next "out"]? = none := by
    cases e : G.ptrs[frameRen f tgt G0.next "out"]?
    · rfl
    · have := hF.keeps (x := "out") (by rw [e]; rfl); simp [Fn.keeps] at this
  obtain ⟨r0, h2, hs⟩ := ih _ _ _ [] rfl hp
    ((hr.insert hp hx _ (VMark.freeV hvo) (SyncAt.of_none hn)).mono fun x hx => by simpa [Fn.ensNames] using hx)
    ((hF.keptEns hf hV).env _) (fun w y e hw hy he => Frame.vkeptEns hf hV w y e hw hy he) hens
  have hr0 := hr.mono (L' := (· ∈ ([] : List String))) fun _ h => by simp at h
  exact ⟨_, .ret h1 h2, (ret_call hf hconv hr0 hF hvo hn _ hs).setRview _, retSync_ret hp h1 hr0.inv hR hx hs,
    (ret_copy hf hconv hr0 hF hV.vfor hvo hn _ hs).setRview _⟩

theorem back_afterBody_abort (h1 : s.plain = true) : BAfter p tgt f ρ (some s) G (.err s.escape G) :=
  fun saved st G0 sig hρ _ hf _ hconv _ hsig ho hst _ _ => by
  subst hρ
  cases sig with
  | none => exact hsig.elim
  | some e0 => exact ⟨_, .abort (hsig.plain' h1), abort_call hf hconv ho hsig (fun hw =>
    let ⟨a, b, _⟩ := hst hw; ⟨a, b⟩), RetSync.err,
    abort_copy hf hconv fun hw => let ⟨a, b, c⟩ := hst hw; ⟨a, b, c.vfor⟩⟩

/-! ## Blocks and join points -/

theorem back_execBlock_mk (_ : ExecSeq p (blockJps b) G b r) (ih : BSeq p (blockJps b) G b r) :
    BBlock p G b r := fun ρ st b0 io later he hp h hk hq hc hv hsv => by
  subst he
  obtain ⟨r0, h1, hs, hb⟩ := ih ρ st (blockJps b0) b0 io later (blockJps_ren b0) rfl hp
    (h.mono fun x hx => by
      simp only [List.mem_append] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact .inl hx
      · exact .inl (jpsNames_block b0 hx)
      · exact .inr hx)
    (hk.imp fun x hx => by rw [hx, jpsNoWriteK_block b0 hx]; rfl) (hq.imp fun _ _ _ h => QSeq.block h) hc
    (by simpa only [Block.jpsKeep, List.all_eq_true] using hv) (jpsOk_block b0 hc) hsv
  exact ⟨r0, .mk h1, hs, hb.mono Bec.block⟩

theorem back_execSeq_nil : BSeq p jps G [] (.ok () G) := fun ρ st jps0 ss io later _ he _ h _ _ _ _ _ _ => by
  obtain rfl := ren_nil he
  exact ⟨_, .nil, Sim.ok (h.mono msub) Mono.refl, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem back_execSeq_jp (h1 : s.isJp = true) (_ : ExecSeq p jps G ss r) (ih : BSeq p jps G ss r) :
    BSeq p jps G (s :: ss) r := fun ρ st jps0 b io later hj he hp h hk hq hc hv hjo hsv => by
  obtain ⟨s0, ss0, rfl, rfl, rfl⟩ := ren_cons he
  simp only [Block.clean, Bool.and_eq_true] at hc
  have hsn : Stmt.rpk p s0 = [] := by
    have h1' := (isJp_ren s0).symm.trans h1
    cases s0 with
    | jp => rfl
    | _ => simp [Stmt.isJp] at h1'
  obtain ⟨r0, h2, hs, hb⟩ := ih ρ st jps0 ss0 io later hj rfl hp (h.mono msub) hk.seqTail
    (hq.imp fun _ _ _ h => h.skipR hsn) hc.1.2 (fun x hx => hv x (vkeys_mono vletsOut_tail hx)) hjo (vsrcOk_tail hsv)
  exact ⟨r0, .jp ((isJp_ren s0).symm.trans h1) h2, hs, hb.mono Bec.seqTail⟩

theorem back_execSeq_ok (h1 : s.isJp = false) (h2r : ExecStmt p G s (.ok () G1))
    (_ : ExecSeq p jps G1 ss r) (ih1 : BStmt p G s (.ok () G1)) (ih2 : BSeq p jps G1 ss r) :
    BSeq p jps G (s :: ss) r := fun ρ st jps0 b io later hj he hp h hk hq hc hv hjo hsv => by
  obtain ⟨s0, ss0, rfl, rfl, rfl⟩ := ren_cons he
  simp only [Block.clean, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ st s0 io (Block.names ss0 ++ jpsNames jps0 ++ later) rfl hp (h.mono msub) hk.seqHead
    (hq.imp fun _ _ _ h => h.head) hc.1.1 (vsrcOk_head hsv)
  obtain ⟨t, rfl, hr, hm⟩ := hs1.okInv'
  have hk1 : Kept p ρ G1 (fun x => Block.noWriteK p x ss0 && jpsNoWriteK p x jps0) :=
    hk.seqTail.stmt hp hm h.inv h2r rfl hc.1.1 fun w hw => by
      simp only [Bool.and_eq_true]; exact ⟨hc.2 w hw, hv w (vkeys_mono (vletsOut_head ((isJp_ren s0).symm.trans h1)) hw)⟩
  obtain ⟨r0, h3, hs, hb⟩ := ih2 ρ t jps0 ss0 io later hj rfl hp hr hk1
    ((hq.stmtR hp h.inv h2r cont_ok rfl hc.1.1).impNe hr.inv fun _ _ _ hne h => QSeq.tail hsv hne h) hc.1.2
    (fun x hx => hv x (vkeys_mono vletsOut_tail hx)) hjo (vsrcOk_tail hsv)
  exact ⟨r0, .ok ((isJp_ren s0).symm.trans h1) h2 h3, hs.mono hm, hb.mono Bec.seqTail⟩

theorem back_execSeq_err (h1 : s.isJp = false) (_ : ExecStmt p G s (.err e G1))
    (h3 : ∀ k a, e ≠ .jump k a) (ih : BStmt p G s (.err e G1)) :
    BSeq p jps G (s :: ss) (.err e G1) := fun ρ st jps0 b io later _ he hp h hk hq hc _ _ hsv => by
  obtain ⟨s0, ss0, rfl, rfl, rfl⟩ := ren_cons he
  simp only [Block.clean, Bool.and_eq_true] at hc
  obtain ⟨r1, h2, hs, hb⟩ := ih ρ st s0 io (Block.names ss0 ++ jpsNames jps0 ++ later) rfl hp (h.mono msub) hk.seqHead
    (hq.imp fun _ _ _ h => h.head) hc.1.1 (vsrcOk_head hsv)
  obtain ⟨e0, s1, rfl, he0⟩ := hs.errInv
  exact ⟨_, .err ((isJp_ren s0).symm.trans h1) h2 (he0.noJump' h3), hs.monoL msub, hb.mono Bec.seqHead⟩

theorem back_execSeq_jumpOk (h1 : s.isJp = false) (h2r : ExecStmt p G s (.err (.jump k args) G1))
    (h3r : RunJp p jps G1 k args (.ok () G2)) (_ : ExecSeq p jps G2 ss r)
    (ih1 : BStmt p G s (.err (.jump k args) G1)) (ih2 : BJp p jps G1 k args (.ok () G2))
    (ih3 : BSeq p jps G2 ss r) : BSeq p jps G (s :: ss) r := fun ρ st jps0 b io later hj he hp h hk hq hc hv hjo hsv => by
  subst hj
  obtain ⟨s0, ss0, rfl, rfl, rfl⟩ := ren_cons he
  simp only [Block.clean, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ st s0 io (Block.names ss0 ++ jpsNames jps0 ++ later) rfl hp (h.mono msub) hk.seqHead
    (hq.imp fun _ _ _ h => h.head) hc.1.1 (vsrcOk_head hsv)
  obtain ⟨t1, rfl, hr1, hm1⟩ := hs1.strong' rfl
  have hk1 : Kept p ρ G1 (fun x => Block.noWriteK p x ss0 && jpsNoWriteK p x jps0) :=
    hk.seqTail.stmt hp hm1 h.inv h2r rfl hc.1.1 fun w hw => by
      simp only [Bool.and_eq_true]; exact ⟨hc.2 w hw, hv w (vkeys_mono (vletsOut_head ((isJp_ren s0).symm.trans h1)) hw)⟩
  have hq1 : VKept p ρ G1 (QSeq p jps0 later ss0) :=
    (hq.stmtR hp h.inv h2r cont_jump rfl hc.1.1).impNe hr1.inv fun _ _ _ hne h => QSeq.tail hsv hne h
  obtain ⟨r2, h3, hs2, -, hd⟩ := ih2 ρ t1 jps0 io (Block.names ss0 ++ later) rfl hp (hr1.mono msub) hk1.seqJps
    ((hq.stmtR hp h.inv h2r cont_jump rfl hc.1.1).impNe hr1.inv fun _ _ _ hne h hw => QSeq.jumpKeep hsv (mayJump_of_exec h2) hne h (by
      simp only [List.mem_append, or_assoc] at hw ⊢
      rcases hw with hw | hw | hw
      · exact .inr (.inl hw)
      · exact .inl hw
      · exact .inr (.inr hw))) hjo
  obtain ⟨t2, rfl, hr2, hm2⟩ := hs2.okInv'
  obtain ⟨r0, h4, hs, hb⟩ := ih3 ρ t2 jps0 ss0 io later rfl rfl hp (hr2.mono msub) (hk1.sub hm2 (hd G2 rfl))
    (hq1.sub (hd G2 rfl)) hc.1.2 (fun x hx => hv x (vkeys_mono vletsOut_tail hx)) hjo (vsrcOk_tail hsv)
  exact ⟨r0, .jumpOk ((isJp_ren s0).symm.trans h1) h2 h3 h4, hs.mono (hm1.trans hm2),
    hb.mono Bec.seqTail⟩

theorem back_execSeq_jumpErr (h1 : s.isJp = false) (h2r : ExecStmt p G s (.err (.jump k args) G1))
    (_ : RunJp p jps G1 k args (.err e G2))
    (ih1 : BStmt p G s (.err (.jump k args) G1)) (ih2 : BJp p jps G1 k args (.err e G2)) :
    BSeq p jps G (s :: ss) (.err e G2) := fun ρ st jps0 b io later hj he hp h hk hq hc hv hjo hsv => by
  obtain ⟨s0, ss0, rfl, rfl, rfl⟩ := ren_cons he
  simp only [Block.clean, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ st s0 io (Block.names ss0 ++ jpsNames jps0 ++ later) rfl hp (h.mono msub) hk.seqHead
    (hq.imp fun _ _ _ h => h.head) hc.1.1 (vsrcOk_head hsv)
  obtain ⟨t1, rfl, hr1, hm1⟩ := hs1.strong' rfl
  have hk1 : Kept p ρ G1 (fun x => Block.noWriteK p x ss0 && jpsNoWriteK p x jps0) :=
    hk.seqTail.stmt hp hm1 h.inv h2r rfl hc.1.1 fun w hw => by
      simp only [Bool.and_eq_true]; exact ⟨hc.2 w hw, hv w (vkeys_mono (vletsOut_head ((isJp_ren s0).symm.trans h1)) hw)⟩
  obtain ⟨r2, h3, hs2, hb, -⟩ := ih2 ρ t1 jps0 io later hj hp (hr1.mono msub) hk1.seqJps
    ((hq.stmtR hp h.inv h2r cont_jump rfl hc.1.1).impNe hr1.inv fun _ _ _ hne h hw => QSeq.jumpKeep hsv (mayJump_of_exec h2) hne h
      (by simp only [List.mem_append, or_assoc] at hw ⊢; exact .inr hw)) hjo
  obtain ⟨e0, s2, rfl, -⟩ := hs2.errInv
  exact ⟨_, .jumpErr ((isJp_ren s0).symm.trans h1) h2 h3, (hs2.mono hm1).monoL msub, hb.mono Bec.seqJps⟩

theorem back_runJp_unknown (h1 : jps.lookup k = none) : BJp p jps G k args (.err (.jump k args) G) :=
  fun ρ st jps0 io later hj _ h _ _ _ => by
  subst hj
  rw [lookup_jpsRen] at h1
  refine ⟨_, .unknown ?_, Sim.err h Mono.refl, BecOk.of_err (fun _ _ _ e => by cases e), fun _ e => by cases e⟩
  cases e : jps0.lookup k with
  | none => rfl
  | some => rw [e] at h1; cases h1

theorem back_runJp_done (h1 : jps.lookup k = some (ps, body))
    (h2r : ExecBlock p (bindT (ps.zip args) G) body r) (h3 : r.jump? = none)
    (ih : BBlock p (bindT (ps.zip args) G) body r) : BJp p jps G k args (r.dropOk (loopDrops p body)) :=
    fun ρ st jps0 io later hj hp h hk hq hjo => by
  subst hj
  obtain ⟨ps0, b0, e1, rfl, rfl⟩ := lookup_jpsRen_some h1
  obtain ⟨hn, hc, hok⟩ := hjo k ps0 b0 e1
  obtain ⟨hjk, hl, hsv⟩ := jpOk_parts (N := jpsNames jps0 ++ later) hok
  obtain ⟨hk1, hk2⟩ := hk.jp hq (fun _ hw => hw) e1 hn
  obtain ⟨hr, hm⟩ := bind_rel hp h hn hk1 args
  obtain ⟨r0, h2, hs, hb⟩ := ih ρ _ b0 io (jpsNames jps0 ++ later) rfl hp
    (hr.mono fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (jpsNames_lookup e1 hx)
      · exact hx) (hk2.call hm h.inv (VStep.of_vk ⟨rfl, rfl⟩)) ((hq.jp e1).callM hm h.inv (VStep.of_vk ⟨rfl, rfl⟩))
    hc hjk hsv
  refine ⟨r0, .done e1 h2 (by rw [hs.1.jump, h3]), (hs.mono hm).dropOk, hb.mono (Bec.jp e1), fun t e x hx => ?_⟩
  cases r with
  | err => cases e
  | ok u t0 =>
    cases e
    exact jpDrop_views (G := bindT ((ps0.map (rn p ρ)).zip args) G) hr.inv ((views_execBlock h2r hp).all (vmade_srcs_block _)) hc hl hx

theorem back_runJp_jump (h1 : jps.lookup k = some (ps, body))
    (h2r : ExecBlock p (bindT (ps.zip args) G) body (.err (.jump k' a') G1))
    (_ : RunJp p jps (dropViews (loopDrops p body) G1) k' a' r)
    (ih1 : BBlock p (bindT (ps.zip args) G) body (.err (.jump k' a') G1))
    (ih2 : BJp p jps (dropViews (loopDrops p body) G1) k' a' r) : BJp p jps G k args r :=
    fun ρ st jps0 io later hj hp h hk hq hjo => by
  subst hj
  obtain ⟨ps0, b0, e1, rfl, rfl⟩ := lookup_jpsRen_some h1
  obtain ⟨hn, hc, hok⟩ := hjo k ps0 b0 e1
  obtain ⟨hjk, hl, hsv⟩ := jpOk_parts (N := jpsNames jps0 ++ later) hok
  obtain ⟨hk1, hk2⟩ := hk.jp hq (fun _ hw => hw) e1 hn
  obtain ⟨hr, hm⟩ := bind_rel hp h hn hk1 args
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ _ b0 io (jpsNames jps0 ++ later) rfl hp
    (hr.mono fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (jpsNames_lookup e1 hx)
      · exact hx) (hk2.call hm h.inv (VStep.of_vk ⟨rfl, rfl⟩)) ((hq.jp e1).callM hm h.inv (VStep.of_vk ⟨rfl, rfl⟩))
    hc hjk hsv
  obtain ⟨t, rfl, hr1, hm1⟩ := hs1.strong' rfl
  have hd : ∀ x, p.nul x = false → (dropViews (loopDrops p (Block.ren p ρ b0)) G1).views[ρ x]? = none ∨
      (dropViews (loopDrops p (Block.ren p ρ b0)) G1).views[ρ x]? = G.views[ρ x]? := fun x hx =>
    jpDrop_views (G := bindT ((ps0.map (rn p ρ)).zip args) G) hr.inv ((views_execBlock h2r hp).all (vmade_srcs_block _)) hc hl hx
  obtain ⟨r0, h3, hs, hb, hd'⟩ := ih2 ρ t jps0 io later rfl hp (hr1.drop fun _ hx _ => .inl hx)
    (hk.sub (hm.trans hm1).drop hd) (hq.sub hd) hjo
  refine ⟨r0, .jump e1 h2 h3, hs.mono (hm.trans hm1).drop, hb, fun t' e x hx => ?_⟩
  rcases hd' t' e x hx with h' | h'
  · exact .inl h'
  · rw [h']; exact hd x hx

/-! ## Statements, loops and `par` -/

theorem back_execStmt_let (h1r : EvalRhs p G r r1) (ih : BRhs p G r r1) :
    BStmt p G (.let_ m pat t r) ((r1.andThen (letTailT p pat)).record ((letEntry p G t pat r).or (callEntry pat r r1.st))) :=
  fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨pat0, r0, rfl, rfl, rfl⟩ := ren_let he
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  obtain ⟨r2, h1, hs, hn, hro⟩ := ih ρ st r0 (Stmt.names (.let_ m pat0 t r0) ++ later) rfl hp (h.mono msub)
    (hk.imp fun x hx => by simp only [Stmt.noWriteK, Bool.and_eq_true] at hx; exact hx.2)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC (by mmem hw) with h' | ⟨h', ha⟩
      · replace h' := keepsSrc_noWrite h'; simp only [Stmt.noWrite, Bool.and_eq_true] at h'; exact h'.2
      · exact (vleaf_let h' ha).1) hc.1.1
  exact ⟨_, .let_ h1, let_sim hp h (fun y hy => by simp [Stmt.names, hy]) hk hq (fun _ hw => hw) hc.1.2 hc.1.1 hc.2 h1r
    (hs.monoL msub) hro, BecOk.of_err (hn.andThen fun a s => letTail_noBec pat0 a s)⟩

theorem back_execStmt_assign (h1r : EvalRhs p G r r1) (ih : BRhs p G r r1) :
    BStmt p G (.assign pl r) (repoint p G pl r r1) := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨pl0, r0, rfl, rfl, rfl⟩ := ren_assign he
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  obtain ⟨r2, h1, hs, hn, hro⟩ := ih ρ st r0 (Stmt.names (.assign pl0 r0) ++ later) rfl hp (h.mono msub)
    (hk.imp fun x hx => by simp only [Stmt.noWriteK, Bool.and_eq_true] at hx; exact hx.2)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC (by mmem hw) with h' | ⟨h', ha⟩
      · replace h' := keepsSrc_noWrite h'; simp only [Stmt.noWrite, Bool.and_eq_true] at h'; exact h'.2
      · exact vleaf_assign h' ha) hc.1.1
  refine ⟨_, .assign h1, ?_, BecOk.of_err (hn.andThen fun a s => assignTail_noBec pl0 a s)⟩
  have hcond : ((Place.ren p ρ pl0).path.isEmpty && p.mv (Place.ren p ρ pl0).root &&
      !(Rhs.letSrcs p (tyName "StrView") (Rhs.ren p ρ r0)).isEmpty) =
      (pl0.path.isEmpty && p.mv pl0.root && !(Rhs.letSrcs p (tyName "StrView") r0).isEmpty) := by
    simp only [Place.ren, List.isEmpty_map, h.inv.mvrn, letSrcs_ren]
  unfold repoint
  by_cases hrp : (pl0.path.isEmpty && p.mv pl0.root && !(Rhs.letSrcs p (tyName "StrView") r0).isEmpty) = true
  · rw [if_pos (hcond.trans hrp)]
    have hc2 := vassignOk_nul hrp hc.1.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrp
    obtain ⟨⟨hpl, hmv⟩, hsn⟩ := hrp
    exact repoint_sim hp h (fun y hy => by simp [Stmt.names, hy]) hq (fun _ hw => hw) hpl hmv hsn hc2 hc.1.1 hc.2 h1r
      (hs.monoL msub) hro
  · rw [if_neg (by rw [hcond]; exact hrp)]
    have hK : Stmt.noWriteK p pl0.root (.assign pl0 r0) = false := by
      have e := Bool.eq_false_iff.2 hrp
      simp only [Stmt.noWriteK, e, bne_self_eq_false, Bool.false_or, Bool.false_and]
    exact (hs.monoL msub).andThenOk fun a _ t' he hr hm => assignTailT_sim hp hr pl0 a fun hx =>
      hk.freeRhs hq h.inv hm (by have := rhs_fstep hp h.inv h1r; rw [he] at this; exact this)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by simp only [Stmt.vlets]; exact List.subset_append_right _ _) hc.1.1
        (fun w hw => by
          have hne : w ≠ pl0.root := by simpa using copyFresh_key hc.2 hw
          simp [Stmt.noWriteK, Ne.symm hne, noWriteC_key hw])
        (fun hs => copyFresh_src hc.2 hs (List.mem_singleton_self _)) hx hK (by simp [Stmt.noWrite]) fun _ hw => hw

theorem back_execStmt_assert (_ : EvalRhs p G r r1) (ih : BRhs p G r r1) :
    BStmt p G (.assert r) (r1.andThen assertTail) := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨r0, rfl, rfl⟩ := ren_assert he
  obtain ⟨r2, h1, hs, hn, -⟩ := ih ρ st r0 later rfl hp h (hk.imp fun x hx => by simpa only [Stmt.noWriteK] using hx)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC hw with h' | ⟨h', ha⟩
      · replace h' := keepsSrc_noWrite h'; simpa only [Stmt.noWrite] using h'
      · exact vleaf_assert h' ha) hc
  exact ⟨_, .assert h1, hs.andThen fun a _ _ hr _ => assertTail_sim hr a,
    BecOk.of_err (hn.andThen fun a s => assertTail_noBec a s)⟩

theorem back_execStmt_rhs (_ : EvalRhs p G r r1) (ih : BRhs p G r r1) :
    BStmt p G (.rhs r) (r1.andThen fun _ => pure ()) := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨r0, rfl, rfl⟩ := ren_rhs he
  obtain ⟨r2, h1, hs, hn, -⟩ := ih ρ st r0 later rfl hp h (hk.imp fun x hx => by simpa only [Stmt.noWriteK] using hx)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC hw with h' | ⟨h', ha⟩
      · replace h' := keepsSrc_noWrite h'; simpa only [Stmt.noWrite] using h'
      · exact vleaf_rhs h' ha) hc
  exact ⟨_, .rhs h1, hs.andThen fun _ _ _ hr _ => Sim.ok hr Mono.refl,
    BecOk.of_err (hn.andThen fun _ _ => noBec_ok)⟩

theorem back_execStmt_ifErr (h1 : (atomValue p c >>= asBool) G = .err e s) :
    BStmt p G (.if_ c t el) (.err e s) := fun ρ st s0 io later he hp h _ _ _ _ => by
  obtain ⟨c0, t0, el0, rfl, rfl, rfl, rfl⟩ := ren_if he
  rcases cond_ro hp h c0 with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1
  · cases h1
  · cases h1
    exact ⟨_, .ifErr e1, Sim.weakErr rfl ⟨w', rfl⟩ h.out, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem back_execStmt_ifTrue (h1 : (atomValue p c >>= asBool) G = .ok true s)
    (_ : ExecBlock p s t r) (ih : BBlock p s t r) : BStmt p G (.if_ c t el) r := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨c0, t0, el0, rfl, rfl, rfl, rfl⟩ := ren_if he
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  rcases cond_ro hp h c0 with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1
  · cases h1
    obtain ⟨r0, h2, hs, hb⟩ := ih ρ st t0 io later rfl hp (h.mono msub)
      (hk.imp fun x hx => by simp only [Stmt.noWriteK, Bool.and_eq_true] at hx; exact hx.1)
      (hq.imp fun _ _ _ ⟨C, hC, hv⟩ => ⟨C, hC, by rw [vkeep_if, Bool.and_eq_true] at hv; exact hv.1⟩)
      hc.1.1.1 hc.1.2 (by rw [vsrcOk_if, Bool.and_eq_true] at hsv; exact hsv.1)
    exact ⟨r0, .ifTrue e1 h2, hs, hb.mono Bec.ifThen⟩
  · cases h1

theorem back_execStmt_ifFalse (h1 : (atomValue p c >>= asBool) G = .ok false s)
    (_ : ExecBlock p s el r) (ih : BBlock p s el r) : BStmt p G (.if_ c t el) r := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨c0, t0, el0, rfl, rfl, rfl, rfl⟩ := ren_if he
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  rcases cond_ro hp h c0 with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1
  · cases h1
    obtain ⟨r0, h2, hs, hb⟩ := ih ρ st el0 io later rfl hp (h.mono msub)
      (hk.imp fun x hx => by simp only [Stmt.noWriteK, Bool.and_eq_true] at hx; exact hx.2)
      (hq.imp fun _ _ _ ⟨C, hC, hv⟩ => ⟨C, hC, by rw [vkeep_if, Bool.and_eq_true] at hv; exact hv.2⟩)
      hc.1.1.2 hc.2 (by rw [vsrcOk_if, Bool.and_eq_true] at hsv; exact hsv.2)
    exact ⟨r0, .ifFalse e1 h2, hs, hb.mono Bec.ifElse⟩
  · cases h1

theorem back_execStmt_matchErr (h1 : atomValue p a G = .err e s) :
    BStmt p G (.match_ a arms) (.err e s) := fun ρ st s0 io later he hp h _ _ _ _ => by
  obtain ⟨a0, arms0, rfl, rfl, rfl⟩ := ren_match he
  rcases atomValue_ren hp h a0 with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1
  · cases h1
  · cases h1
    exact ⟨_, .matchErr e1, Sim.weakErr rfl ⟨w', rfl⟩ h.out, BecOk.of_err fun _ _ _ e => by cases e⟩

/-- A run of `let x = a; ss` where `a` reads `v`, a value `x` matches: the run of `ss` after the
binding. -/
theorem seq_let_inv (hs : YanCore.ExecSeq p jps st (.let_ m q t (.atom a) :: ss) r)
    (h1 : atomValue p a st = .ok v s) (hm : matchPat p q v = some bs) :
    YanCore.ExecSeq p jps (bindSt bs s) ss r := by
  have hlet : ∀ r1, YanCore.ExecStmt p st (.let_ m q t (.atom a)) r1 → r1 = .ok () (bindSt bs s) := by
    intro r1 h
    cases h with
    | let_ he =>
      cases he with
      | simple _ =>
        show (atomValue p a st).andThen (letTail p q) = _
        rw [h1]; show letTail p q v s = _
        unfold letTail; rw [hm]; rfl
    | simple hc => simp [Stmt.compound] at hc
  cases hs with
  | jp h => simp [Stmt.isJp] at h
  | ok _ h2 h3 => cases hlet _ h2; exact h3
  | err _ h2 _ => cases hlet _ h2
  | jumpOk _ h2 _ _ => cases hlet _ h2
  | jumpErr _ h2 _ => cases hlet _ h2

theorem back_execStmt_matchArm (h1 : atomValue p a G = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (h3 : p.armLet a q = none) (_ : ExecBlock p (bindT bs s) b r) (ih : BBlock p (bindT bs s) b r) :
    BStmt p G (.match_ a arms) r := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨a0, arms0, rfl, rfl, rfl⟩ := ren_match he
  have hn : ∀ x, p.nul x = false → p.nul (ρ x) = false := fun x hx => h.inv.nnul hp hx
  rcases atomValue_ren hp h a0 with ⟨v', e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1
  · cases h1
    rw [selectArmQ_ren hn] at h2
    cases e3 : selectArmQ p arms0 v with
    | none => rw [e3] at h2; cases h2
    | some t =>
      obtain ⟨q0, bs0, b0⟩ := t
      rw [e3] at h2
      simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      have hl : p.armLet a0 q0 = none := by
        rw [armLet_ren_eq hn] at h3; cases e : p.armLet a0 q0 with
        | none => rfl
        | some _ => rw [e] at h3; cases h3
      have harm : p.armB a0 q0 b0 = b0 := by unfold Prog.armB; rw [hl]
      obtain ⟨hqm, hqp, hcb, hkb⟩ := selectArmQ_mem e3 hc
      rw [harm] at hcb hkb
      have hb := matchPat_nonul q0 v bs0 hqp
      have h' : Rel p (· ∈ Block.names b0 ++ later) ρ st G := h.mono fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_right _ (namesArms_mem hqm hx))
        · exact List.mem_append_right _ hx
      have he : ∀ b' ∈ bs0, Free p (· ∈ Block.names b0 ++ later) ρ G b'.1 := fun b' hb' => by
        have hy := matchPat_names q0 v bs0 hqp b' hb'
        cases e : Stmt.noWriteK p b'.1 (.match_ a0 arms0)
        · refine hk.freeQ hq (hb b' hb') e fun w _ hl ⟨C, hC, hv⟩ => ?_
          rw [vkeep_match] at hv
          rcases (vkeepArms_mem hqm hv).1 with h1 | h1
          · rw [List.contains_iff_mem.mpr hy] at h1; cases h1
          · rw [List.any_eq_true.2 ⟨w, hl, by simp [hC]⟩] at h1; cases h1
        · have := (noWriteKArms_mem hqm (by simpa only [Stmt.noWriteK] using e)).1
          rw [List.contains_iff_mem.mpr hy] at this; cases this
      obtain ⟨hrb, hm⟩ := bindT_rel hp h' bs0 hb he
      obtain ⟨r0, h4, hs, hbo⟩ := ih ρ _ b0 io later rfl hp hrb
        ((hk.imp fun x hx => (noWriteKArms_mem hqm (by simpa only [Stmt.noWriteK] using hx)).2).call hm h.inv
          (VStep.of_vk ⟨rfl, rfl⟩))
        ((hq.imp fun _ _ _ ⟨C, hC, hv⟩ => ⟨C, hC, by
          rw [vkeep_match] at hv; have := (vkeepArms_mem hqm hv).2; rwa [harm] at this⟩).callM
          hm h.inv (VStep.of_vk ⟨rfl, rfl⟩)) hcb hkb
        (by rw [vsrcOk_match] at hsv; have := vsrcOkArms_mem hqm hsv; rwa [harm] at this)
      have e4 : selectArm p arms0 v = some (bs0, b0) := by rw [selectArm_q, e3]; rfl
      exact ⟨r0, .matchArm e1 e4 h4, hs.mono hm, hbo.mono fun h => Bec.arm hqm (by rw [harm]; exact h)⟩
  · cases h1

theorem back_execStmt_matchLet (h1 : atomValue p a G = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (h3 : p.armLet a q = some xy) (_ : ExecBlock p s (p.armB a q b) r) (ih : BBlock p s (p.armB a q b) r) :
    BStmt p G (.match_ a arms) r := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨a0, arms0, rfl, rfl, rfl⟩ := ren_match he
  have hn : ∀ x, p.nul x = false → p.nul (ρ x) = false := fun x hx => h.inv.nnul hp hx
  rcases atomValue_ren hp h a0 with ⟨v', e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1
  · cases h1
    rw [selectArmQ_ren hn] at h2
    cases e3 : selectArmQ p arms0 v with
    | none => rw [e3] at h2; cases h2
    | some t =>
      obtain ⟨q0, bs0, b0⟩ := t
      rw [e3] at h2
      simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      obtain ⟨hqm, hqp, hcb, hkb⟩ := selectArmQ_mem e3 hc
      rw [armLet_ren_eq hn] at h3
      cases hl : p.armLet a0 q0 with
      | none => rw [hl] at h3; cases h3
      | some y =>
      obtain ⟨rfl, -⟩ := armLet_some hl
      have hkw : ∀ x', Stmt.noWriteK p x' (.match_ (.var y) arms0) = true →
          (Pat.names q0).contains x' = false ∧ Block.noWriteK p x' b0 = true := fun x' hx' =>
        noWriteKArms_mem hqm (by simpa only [Stmt.noWriteK] using hx')
      obtain ⟨r0, h4, hs, hbo⟩ := ih ρ st (p.armB (.var y) q0 b0) io later (armB_ren hn _ _ _) hp
        (h.mono fun u hu => by
          simp only [List.mem_append] at hu ⊢
          rcases hu with hu | hu
          · rcases names_armB hu with hu | hu | hu
            · exact .inl (List.mem_append_left _ hu)
            · exact .inl (List.mem_append_right _ (namesArms_pat hqm hu))
            · exact .inl (List.mem_append_right _ (namesArms_mem hqm hu))
          · exact .inr hu)
        (hk.imp fun x' hx' => by rw [noWriteK_armB (hkw x' hx').1]; exact (hkw x' hx').2)
        (hq.imp fun _ _ _ ⟨C, hC, hv⟩ => ⟨C, hC, by rw [vkeep_match] at hv; exact (vkeepArms_mem hqm hv).2⟩)
        hcb hkb (by rw [vsrcOk_match] at hsv; exact vsrcOkArms_mem hqm hsv)
      have harm : p.armB (.var y) q0 b0 = armStmt q0 y :: b0 := by
        unfold Prog.armB; rw [hl]
      have hj := blockJps_armB (p := p) (.var y) q0 b0
      rw [harm] at h4 hj
      cases h4 with
      | mk hseq =>
      rw [hj] at hseq
      have e4 : selectArm p arms0 v = some (bs0, b0) := by rw [selectArm_q, e3]; rfl
      exact ⟨r0, .matchArm e1 e4 (.mk (seq_let_inv hseq e1 hqp)), hs, hbo.mono (Bec.arm hqm)⟩
  · cases h1

theorem back_execStmt_matchNone (h1 : atomValue p a G = .ok v s) (h2 : selectArm p arms v = none) :
    BStmt p G (.match_ a arms) (.err (.panic "unreachable") s) := fun ρ st s0 io later he hp h _ _ _ _ => by
  obtain ⟨a0, arms0, rfl, rfl, rfl⟩ := ren_match he
  rcases atomValue_ren hp h a0 with ⟨v', e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e2] at h1
  · cases h1
    rw [selectArm_ren (fun x hx => h.inv.nnul hp hx)] at h2
    cases e3 : selectArm p arms0 v with
    | some => rw [e3] at h2; cases h2
    | none => exact ⟨_, .matchNone e1 e3, Sim.panic h.out, BecOk.of_err fun _ _ _ e => by cases e⟩
  · cases h1

theorem back_execStmt_loop (_ : LoopIter p G l body r) (ih : BLoop p G l body r) :
    BStmt p G (.loop l body) r := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨body0, rfl, rfl⟩ := ren_loop he
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  obtain ⟨r0, h1, hs, hb⟩ := ih ρ st body0 io later rfl hp (h.mono msub) (hk.imp fun x hx => by simpa only [Stmt.noWriteK] using hx)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC hw with h' | ⟨h', ha⟩
      · simpa only [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove] using h'
      · exact vleaf_loop h' ha)
    hc.1 hc.2 (by simpa only [Stmt.vsrcOk] using hsv)
  exact ⟨r0, .loop h1, hs, hb.mono Bec.loop⟩

theorem back_execStmt_par (_ : ExecPar p G bs r) (ih : BPar p G bs r) :
    BStmt p G (.par bs) r := fun ρ st s0 io later he hp h hk hq hc hsv => by
  obtain ⟨bs0, rfl, rfl⟩ := ren_par he
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  obtain ⟨r0, h1, hs, hb⟩ := ih ρ st bs0 io later rfl hp (h.mono msub) (hk.imp fun x hx => by simpa only [Stmt.noWriteK] using hx)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC hw with h' | ⟨h', ha⟩
      · simpa only [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove] using h'
      · exact vleaf_par h' ha)
    hc.1 hc.2 (by simpa only [Stmt.vsrcOk] using hsv)
  exact ⟨r0, .par h1, hs, hb.mono Bec.par⟩

theorem back_execStmt_simple (hc : s.compound = false) (_ : RetLive G s) : BStmt p G s ((simpleStmt p s G).retMark s) :=
  fun ρ st s0 io later he hp h hk hq hcl _ => by
  subst he
  have hc' := (compound_ren s0).symm.trans hc
  exact ⟨_, .simple hc', ((simpleStmt_sim hp h s0 hc').retMark _).monoL msub, simpleStmt_bec s0 hcl fun c e => by
    subst e; exact fun _ => by simp [Stmt.noWrite]⟩

theorem back_loopIter_again (h1r : ExecBlock p G body r1) (h2 : loopStep l r1 = .ok true s)
    (_ : LoopIter p (dropViews (loopDrops p body) s) l body r) (ih1 : BBlock p G body r1)
    (ih2 : BLoop p (dropViews (loopDrops p body) s) l body r) :
    BLoop p G l body r := fun ρ st body0 io later he hp h hk hq hc hv hsv => by
  subst he
  obtain ⟨r0, h1, hs1, -⟩ := ih1 ρ st body0 io (Block.loopNames body0 ++ later) rfl hp (h.mono fun _ => loopNames_sub) hk hq.loopBody hc
    (loopOk_jpsKeep hv) hsv
  have hl := loopStep_sim hs1 l
  rw [h2] at hl
  obtain ⟨t, e, hr, hm⟩ := hl.okInv'
  have hG : r1.st = s := by rw [← loopStep_st_eq l r1, h2]; rfl
  obtain ⟨r', h3, hs, hb⟩ := ih2 ρ t body0 io later rfl hp (hr.loopDrop hk h.inv (hG ▸ (views_execBlock h1r hp).all (vmade_srcs_block _)))
    (hk.loopIter hp hm h.inv h1r hG hc (loopOkL_again hv h1r h2))
    (hq.loopIter hp hk h.inv h1r hG hc (loopOkL_again hv h1r h2)) hc hv hsv
  exact ⟨r', .again h1 e h3, hs.mono hm.drop, hb⟩

theorem back_loopIter_exit (_ : ExecBlock p G body r1) (h2 : loopStep l r1 = .ok false s)
    (ih1 : BBlock p G body r1) : BLoop p G l body (.ok () s) := fun ρ st body0 io later he hp h hk hq hc hv hsv => by
  subst he
  obtain ⟨r0, h1, hs1, -⟩ := ih1 ρ st body0 io (Block.loopNames body0 ++ later) rfl hp (h.mono fun _ => loopNames_sub) hk hq.loopBody hc
    (loopOk_jpsKeep hv) hsv
  have hl := loopStep_sim hs1 l
  rw [h2] at hl
  obtain ⟨t, e, hr, hm⟩ := hl.okInv'
  exact ⟨_, .exit h1 e, Sim.ok (hr.mono msub) hm, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem back_loopIter_err (_ : ExecBlock p G body r1) (h2 : loopStep l r1 = .err e s)
    (ih1 : BBlock p G body r1) : BLoop p G l body (.err e s) := fun ρ st body0 io later he hp h hk hq hc hv hsv => by
  subst he
  obtain ⟨r0, h1, hs1, hb1⟩ := ih1 ρ st body0 io (Block.loopNames body0 ++ later) rfl hp (h.mono fun _ => loopNames_sub) hk hq.loopBody hc
    (loopOk_jpsKeep hv) hsv
  have hl := loopStep_sim hs1 l
  have hb := loopStep_bec hb1 l
  rw [h2] at hl
  obtain ⟨e0, s0, e3, -⟩ := hl.errInv
  rw [e3] at hb hl
  exact ⟨_, .err h1 e3, hl.monoL msub, hb.cast⟩

theorem back_execPar_nil : BPar p G [] (.ok () G) := fun ρ st bs0 io later he _ h _ _ _ _ _ => by
  obtain rfl := renBr_nil he
  exact ⟨_, .nil, Sim.ok (h.mono msub) Mono.refl, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem back_execPar_err (_ : ExecBlock p G b (.err e s)) (ih : BBlock p G b (.err e s)) :
    BPar p G (b :: bs) (.err e s) := fun ρ st bs0 io later he hp h hk hq hc hv hsv => by
  obtain ⟨b0, bs1, rfl, rfl, rfl⟩ := renBr_cons he
  simp only [Stmt.cleanBranches, Bool.and_eq_true] at hc
  simp only [Stmt.parKeys, Bool.and_eq_true] at hv
  simp only [Stmt.vsrcOkBranches, Bool.and_eq_true] at hsv
  obtain ⟨r0, h1, hs, hb⟩ := ih ρ st b0 io (Stmt.namesBranches bs1 ++ later) rfl hp (h.mono msub)
    (hk.imp fun x hx => by simp only [Stmt.noWriteKBranches, Bool.and_eq_true] at hx; exact hx.1) hq.parHead hc.1
    hv.1.1 hsv.1.1
  obtain ⟨e0, s0, rfl, -⟩ := hs.errInv
  exact ⟨_, .err h1, hs.monoL msub, hb.mono Bec.parHead⟩

theorem back_execPar_ok (h1r : ExecBlock p G b (.ok () s)) (_ : ExecPar p s bs r)
    (ih1 : BBlock p G b (.ok () s)) (ih2 : BPar p s bs r) : BPar p G (b :: bs) r :=
  fun ρ st bs0 io later he hp h hk hq hc hv hsv => by
  obtain ⟨b0, bs1, rfl, rfl, rfl⟩ := renBr_cons he
  simp only [Stmt.cleanBranches, Bool.and_eq_true] at hc
  simp only [Stmt.parKeys, Bool.and_eq_true] at hv
  simp only [Stmt.vsrcOkBranches, Bool.and_eq_true] at hsv
  obtain ⟨r1, h1, hs1, -⟩ := ih1 ρ st b0 io (Stmt.namesBranches bs1 ++ later) rfl hp (h.mono msub)
    (hk.imp fun x hx => by simp only [Stmt.noWriteKBranches, Bool.and_eq_true] at hx; exact hx.1) hq.parHead hc.1
    hv.1.1 hsv.1.1
  obtain ⟨t, rfl, hr, hm⟩ := hs1.okInv'
  obtain ⟨r', h2, hs, hb⟩ := ih2 ρ t bs1 io later rfl hp hr
    ((hk.imp (Q := fun x => Stmt.noWriteKBranches p x bs1) fun x hx => by
      simp only [Stmt.noWriteKBranches, Bool.and_eq_true] at hx; exact hx.2).block hp hm h.inv h1r rfl hc.1
      (List.all_eq_true.1 hv.1.2))
    (hq.parIter hp h.inv h1r rfl hc.1 hsv.1.2) hc.2 hv.2 hsv.2
  exact ⟨r', .ok h1 h2, hs.mono hm, hb.mono Bec.parTail⟩

/-! ## The theorem -/

theorem back_invokeLoop (h : InvokeLoop p tgt f args G r) : BInvoke p tgt f args G r :=
  InvokeLoop.rec
    (motive_1 := fun p tgt f args G r _ => BInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => BAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => BCheck p G rs r)
    (motive_4 := fun p G c r _ => BCall p G c r)
    (motive_5 := fun p G rhs r _ => BRhs p G rhs r)
    (motive_6 := fun p G b r _ => BBlock p G b r)
    (motive_7 := fun p jps G ss r _ => BSeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => BJp p jps G k args r)
    (motive_9 := fun p G s r _ => BStmt p G s r)
    (motive_10 := fun p G l body r _ => BLoop p G l body r)
    (motive_11 := fun p G bs r _ => BPar p G bs r)
    back_invokeLoop_requiresErr back_invokeLoop_body
    back_afterBody_become back_afterBody_becomeUnknown back_afterBody_ret back_afterBody_abort
    back_checkAll_nil back_checkAll_err back_checkAll_notBool back_checkAll_false back_checkAll_true
    back_callFn_argsErr back_callFn_builtin back_callFn_unknown back_callFn_fn
    back_callFn_closNone back_callFn_closUnknown back_callFn_clos
    back_evalRhs_call back_evalRhs_prop back_evalRhs_try back_evalRhs_simple
    back_execBlock_mk
    back_execSeq_nil back_execSeq_jp back_execSeq_ok back_execSeq_err back_execSeq_jumpOk back_execSeq_jumpErr
    back_runJp_unknown back_runJp_done back_runJp_jump
    back_execStmt_let back_execStmt_assign back_execStmt_ifErr back_execStmt_ifTrue back_execStmt_ifFalse
    back_execStmt_matchErr back_execStmt_matchArm back_execStmt_matchLet back_execStmt_matchNone back_execStmt_loop back_execStmt_par
    back_execStmt_assert back_execStmt_rhs back_execStmt_simple
    back_loopIter_again back_loopIter_exit back_loopIter_err
    back_execPar_nil back_execPar_err back_execPar_ok
    h

/-- The converse of `t2`: a run of a clean module under the reference semantics is a run under
copy-in, copy-out with the same outcome and output. -/
theorem t2_back (hp : Good (Prog.ofModule m)) (h : RunsTo m o') :
    ∃ o, YanCore.RunsTo m o ∧ OutcomeRel o o' := by
  cases h with
  | noMain hf => exact ⟨_, .noMain hf, OutcomeRel.refl _⟩
  | main hf h =>
    obtain ⟨r, h', hr⟩ := back_invokeLoop h {} {} hp (hp.fns _ _ hf) (tgtOk_main _) clean_empty pclean_empty
      (EntOk.none pclean_empty) (VEntOk.none fun k hk => by simp at hk) rfl
      (TgtFree.of_conv (hp.fns _ _ hf) (tgtOk_main _).conv (fun _ _ hm => by simpa using (List.of_mem_zip hm).2)
        fun k hk => by simp at hk) (EntMv.none pclean_empty)
    exact ⟨_, .main hf h', outcome_rel hr.1⟩

/-- T2: a clean module ends under one semantics exactly when it ends under the other, and the two
runs agree. -/
theorem t2_equiv (hp : Good (Prog.ofModule m)) :
    ((∃ o, YanCore.RunsTo m o) ↔ ∃ o', RunsTo m o') ∧
      ∀ o o', YanCore.RunsTo m o → RunsTo m o' → OutcomeRel o o' := by
  refine ⟨⟨fun ⟨o, h⟩ => ?_, fun ⟨o', h⟩ => ?_⟩, fun o o' h1 h2 => ?_⟩
  · obtain ⟨o', h', -⟩ := t2 hp h; exact ⟨o', h'⟩
  · obtain ⟨o, h, -⟩ := t2_back hp h; exact ⟨o, h⟩
  · obtain ⟨o1, h3, hr⟩ := t2_back hp h2
    rw [YanCore.RunsTo.det h1 h3]; exact hr

/-- T2 for a well-typed clean module, whose closures capture by copy. -/
theorem t2_equiv_typed (hm : m.typeOk = true) (hc : m.clean = true) :
    ((∃ o, YanCore.RunsTo m o) ↔ ∃ o', RunsTo m o') ∧
      ∀ o o', YanCore.RunsTo m o → RunsTo m o' → OutcomeRel o o' :=
  t2_equiv (good_of_typeOk hm hc)

end YanCore.Ref
