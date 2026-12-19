import YanCore.RefViews
import YanCore.NoJump

/-! Runs that end normally or with a `jump` (formal core, phase 2, T2, 4.5, #3854).

What `YanCore.T2` needs to drop, past a statement, the views a block copies and then re-points: a
run of a statement that ends normally or with a `jump` leaves each entry it does not re-point
(`Stmt.csum`'s `kill`) as it found it, makes it as `Stmt.vsum` allows, or copies it as
`Stmt.csum`'s `copy` allows (`FStepC`). -/

namespace YanCore.Ref

open M

variable {p : Prog} {st G G' G'' : St}

/-- A run that ends normally or with a `jump`, `break` or `continue` (`Sig.esc`): a loop takes the
last two (#3854). -/
def Cont (r : Res α) : Prop := ∀ e s, r = .err e s → e.esc = true

theorem cont_ok : Cont (.ok a s : Res α) := fun _ _ h => by cases h

theorem cont_jump : Cont (.err (.jump k a) s : Res α) := fun _ _ h => by cases h; rfl

theorem Cont.noJump {r : Res α} (hc : Cont r) (hn : NoJump r) (he : r = .err e s) : False := by
  have := hc e s he
  subst he; simp [NoJump, Res.esc, this] at hn

/-- Within the frame `G` runs in: an entry at a view it does not re-point is the one in `G`, or
one `S` makes, or a copy `C` allows of an entry in `G` (#3854). -/
def VNewC (S : VSum) (C : CSum) (G G' : St) : Prop :=
  ∀ k e, Keyed k G.next → G'.views[k]? = some e → (k ∉ C.kill ∧ G.views[k]? = some e) ∨ (k, e.1) ∈ S.made ∨
    ∃ k', (k, k') ∈ C.copy ∧ ∃ e', G.views[k']? = some e' ∧ e'.1 = e.1

/-- A run of text that ends normally or with a `jump`, as `FStepR` allows at its own frame, with
the views `C.kill` re-pointed and only the copies of `C.copy`. -/
def FStepC (S : VSum) (C : CSum) (G G' : St) : Prop :=
  G.next ≤ G'.next ∧ ((∀ kk ∈ S.copy, Keyed kk.2 G.next) → VNewC S C G G')

theorem FStepC.of_call (h : VStep (fun _ => False) G G') (hk : C.kill = []) : FStepC S C G G' :=
  ⟨h.1, fun _ _ _ hk' he => .inl ⟨by simp [hk], by rw [← h.keep hk']; exact he⟩⟩

theorem FStepC.ofR (h : FStepR L S G G') : FStepC S (CSum.any S) G G' :=
  ⟨h.1.1, fun hc k e hk he => by
    rcases h.2 _ (Nat.le_refl _) hc k e hk he with h' | h' | h'
    · exact .inl ⟨List.not_mem_nil, h'⟩
    · exact .inr (.inl h')
    · exact .inr (.inr h')⟩

theorem FStepC.mono (h : FStepC S C G G') (hS : S.Le S') (hC : C.Le C') : FStepC S' C' G G' :=
  ⟨h.1, fun hc k e hk he => by
    rcases h.2 (fun kk h' => hc kk (hS.2 h')) k e hk he with ⟨h1, h2⟩ | h' | ⟨k', h1, h2⟩
    · exact .inl ⟨fun hm => h1 (hC.1 hm), h2⟩
    · exact .inr (.inl (hS.1 h'))
    · exact .inr (.inr ⟨k', hC.2 h1, h2⟩)⟩

theorem FStepC.call_l (h1 : VStep (fun _ => False) G G') (hC : C.copy ⊆ S.copy) (h2 : FStepC S C G' G'') :
    FStepC S C G G'' :=
  ⟨Nat.le_trans h1.1 h2.1, fun hc k e hk he => by
    rcases h2.2 (fun kk h => (hc kk h).mono h1.1) k e (hk.mono h1.1) he with ⟨h3, h4⟩ | h' | ⟨k', hk', e', he', h4⟩
    · exact .inl ⟨h3, by rw [← h1.keep hk]; exact h4⟩
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨k', hk', e', by rw [← h1.keep (hc _ (hC hk'))]; exact he', h4⟩)⟩

theorem FStepC.call_r (h1 : FStepC S C G G') (h2 : VStep (fun _ => False) G' G'') : FStepC S C G G'' :=
  ⟨Nat.le_trans h1.1 h2.1, fun hc k e hk he => h1.2 hc k e hk (by rw [← h2.keep (hk.mono h1.1)]; exact he)⟩

/-- A run of text, then a run of more text: a view the second re-points keeps no entry the first
copied, and an entry the second copies from a view the first re-points is one the first made or
copied. -/
theorem FStepC.seq (h1 : FStepC S1 C1 G G') (h2 : FStepC S2 C2 G' G'') (hc2 : C2.copy ⊆ S2.copy) :
    FStepC (S1.seq S2) (C1.seq C2) G G'' := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun hc k e hk he => ?_⟩
  have hc1 : ∀ kk ∈ S1.copy, Keyed kk.2 G.next := fun kk h => hc kk (VSum.le_seq_l.2 h)
  have hc2' : ∀ kk ∈ S2.copy, Keyed kk.2 G.next := fun kk h => hc kk (VSum.le_seq_r.2 h)
  have hcp : ∀ {x}, x ∈ C1.copy.filter (·.1 ∉ C2.kill) ++ C2.copy.filter (·.2 ∉ C1.kill) ++ vcomp C2.copy C1.copy →
      x ∈ (C1.seq C2).copy := fun h => mem_eraseDups.2 h
  rcases h2.2 (fun kk h => (hc2' kk h).mono h1.1) k e (hk.mono h1.1) he with ⟨hn2, he'⟩ | hm | ⟨k', hk', e', he', he1⟩
  · rcases h1.2 hc1 k e hk he' with ⟨hn1, h0⟩ | hm | ⟨k'', hk'', h3⟩
    · refine .inl ⟨fun hm => ?_, h0⟩
      rcases List.mem_append.1 (mem_eraseDups.1 hm) with h | h
      · exact hn1 h
      · exact hn2 h
    · exact .inr (.inl (VSum.le_seq_l.1 hm))
    · exact .inr (.inr ⟨k'', hcp (List.mem_append_left _ (List.mem_append_left _
        (List.mem_filter.2 ⟨hk'', decide_eq_true hn2⟩))), h3⟩)
  · exact .inr (.inl (VSum.le_seq_r.1 hm))
  · rcases h1.2 hc1 k' e' (hc2' _ (hc2 hk')) he' with ⟨hn1, h0⟩ | hm | ⟨k'', hk'', e'', he'', he1'⟩
    · exact .inr (.inr ⟨k', hcp (List.mem_append_left _ (List.mem_append_right _
        (List.mem_filter.2 ⟨hk', decide_eq_true hn1⟩))), e', h0, he1⟩)
    · refine .inr (.inl (VSum.raw_le_seq.1 (List.mem_append_right _ (mem_vcomp.2 ⟨k', hc2 hk', ?_⟩))))
      rw [← he1]; exact hm
    · exact .inr (.inr ⟨k'', hcp (List.mem_append_right _ (mem_vcomp.2 ⟨k', hk', hk''⟩)), e'', he'', he1'.trans he1⟩)

/-! ## Statements that end with a `jump` -/

theorem _root_.YanCore.NoJump.record' {r : Res Unit} (h : NoJump r) (o : Option (String × (String × Nat × Nat))) :
    NoJump (r.record o) := by
  unfold Res.record; split
  · rfl
  · exact h

theorem _root_.YanCore.NoJump.eraseView' {r : Res α} (h : NoJump r) (k : String) : NoJump (r.eraseView k) := by
  cases r with
  | ok => rfl
  | err => exact h.err

theorem nj_letTailT : NJ (letTailT p pat v) := fun s => by unfold letTailT; split <;> rfl

theorem nj_assignTailT : NJ (assignTailT pl v) := fun s => by
  have h := nj_assignTail (pl := pl) (v := v) s
  unfold assignTailT
  cases e : assignTail pl v s with
  | ok => rfl
  | err => rw [e] at h; exact h

theorem calls_of_jump (h1 : EvalRhs p st r r1) (h : NoJump r1 → False) : r.calls = true := by
  cases h1 with
  | simple => exact (h (nj_simpleRhs _)).elim
  | _ => rfl

/-- A statement that ends with a `jump` may (`Stmt.mayJumpR`). -/
theorem mayJumpR_of_jump (h : ExecStmt p st s r) (hr : ¬NoJump r) : Stmt.mayJumpR s = true := by
  cases h with
  | let_ h1 => exact calls_of_jump h1 fun hn => hr ((hn.andThen fun _ => nj_letTailT).record' _)
  | assign h1 =>
    refine calls_of_jump h1 fun hn => hr ?_
    unfold repoint; split
    · exact ((hn.eraseView' _).andThen fun _ => nj_assignTailT).record' _
    · exact hn.andThen fun _ => nj_assignTailT
  | assert h1 => exact calls_of_jump h1 fun hn => hr (hn.andThen fun _ => nj_assertTail)
  | rhs h1 => exact calls_of_jump h1 fun hn => hr (hn.andThen fun _ => NJ.pure _)
  | simple hc =>
    cases s <;> simp only [Stmt.compound, Bool.true_eq_false] at hc <;> try rfl
    exact (hr rfl).elim
  | _ => rfl

/-- A block ends with a `jump`, `break` or `continue` only where one of its statements may (#3928). -/
theorem execSeq_mayJumpR : ∀ {st ss} {r : Res Unit}, ExecSeq p jps st ss r → ¬NoJump r → ss.any Stmt.mayJumpR = true
  | _, _, _, .nil, hr => (hr rfl).elim
  | _, _, _, .jp _ h, hr => by simp [execSeq_mayJumpR h hr]
  | _, _, _, .ok _ _ h2, hr => by simp [execSeq_mayJumpR h2 hr]
  | _, _, _, .err _ h1 _, hr => by simp [mayJumpR_of_jump h1 hr]
  | _, _, _, .jumpOk _ h1 _ _, _ => by simp [mayJumpR_of_jump h1 (by simp [NoJump, Res.esc, Sig.esc])]
  | _, _, _, .jumpErr _ h1 _, _ => by simp [mayJumpR_of_jump h1 (by simp [NoJump, Res.esc, Sig.esc])]

theorem execBlock_mayJumpR (h : ExecBlock p st b r) (hr : ¬NoJump r) : Block.mayJumpR b = true := by
  cases h with
  | mk h => exact execSeq_mayJumpR h hr

/-! ## The rules -/

/-- A block's statements under join points `jps`, as `seqSum`: in order where the join points make
no views. -/
def seqCSum (p : Prog) (jps : List (String × (List String × Block))) (ss : List Stmt) : CSum :=
  if (jpsVlets p jps).isEmpty then Block.csum p ss else CSum.any (seqSum p jps ss)

theorem seqCSum_le : (seqCSum p jps ss).copy ⊆ (seqSum p jps ss).copy := by
  unfold seqCSum seqSum; split
  · exact csum_le_block ss
  · exact List.Subset.refl _

theorem seqC_cons (hj : (jpsVlets p jps).isEmpty = true) :
    ((Stmt.csum p s).seq (seqCSum p jps ss)).Le (seqCSum p jps (s :: ss)) := by
  simp only [seqCSum, hj, ↓reduceIte, Block.csum]
  split
  · exact CSum.le_union_r
  · exact CSum.Le.refl _

theorem seqC_head (hj : (jpsVlets p jps).isEmpty = true) (hm : Stmt.mayJumpR s = true) :
    (Stmt.csum p s).Le (seqCSum p jps (s :: ss)) := by
  simp only [seqCSum, hj, ↓reduceIte, Block.csum, hm]
  exact CSum.le_union_l

theorem seqC_jp (hs : s.isJp = true) : (seqCSum p jps ss).Le (seqCSum p jps (s :: ss)) := by
  cases s <;> simp only [Stmt.isJp, Bool.false_eq_true] at hs
  unfold seqCSum; split
  · simp only [Block.csum, Stmt.mayJumpR, Stmt.mayJump, Bool.false_eq_true, ↓reduceIte, Stmt.csum, Stmt.vsum,
      CSum.any, CSum.seq, VSum.nil]
    refine ⟨fun _ h => ?_, fun _ h => mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_right _ ?_))⟩
    · simpa using mem_eraseDups.1 h
    · exact List.mem_filter.2 ⟨h, by simp⟩
  · exact ⟨List.nil_subset _, seqSum_tail.2⟩

theorem seqSum_block : (seqSum p (blockJps b) b).Le (Block.vsumB p b) := by
  unfold seqSum Block.vsumB
  by_cases h : (jpsVlets p (blockJps b)).isEmpty = true
  · rw [if_pos h, if_pos h]; exact VSum.Le.refl _
  · rw [if_neg h, if_neg h]
    exact VSum.prod_mono (List.append_subset.2 ⟨List.Subset.refl _, jpsVlets_block b⟩)
      (List.append_subset.2 ⟨List.Subset.refl _, jpsVmade_block b⟩)

theorem seqC_block : (seqCSum p (blockJps b) b).Le (Block.csumB p b) := by
  have h := (seqSum_block (p := p) (b := b)).2
  unfold seqCSum Block.csumB seqSum Block.vsumB at *
  split
  · exact CSum.Le.refl _
  · rename_i hj; rw [if_neg hj, if_neg hj] at h; exact ⟨List.nil_subset _, h⟩

theorem selectArmQ_csum : ∀ {arms : List (Pat × Block)}, selectArmQ p arms v = some (q, bs, b) →
    (Block.csumB p (p.armB a q b)).Le (Stmt.csumArms p a arms)
  | [], h => by simp [selectArmQ] at h
  | (q', b') :: arms, h => by
    simp only [selectArmQ, List.findSome?_cons] at h
    cases hm : matchPat p q' v with
    | none =>
      rw [hm] at h
      have h' := selectArmQ_csum (a := a) (by simpa using h)
      rcases csumArms_le_cons a q' b' arms with hl | rfl
      · exact h'.trans hl
      · simp [selectArmQ] at h
    | some bs' =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h; exact csumArm_le a _ _ arms

def ABlockC (p : Prog) (G : St) (b : Block) (r : Res Unit) : Prop :=
  Good p → Cont r → FStepC (Block.vsumB p b) (Block.csumB p b) G r.st
def ASeqC (p : Prog) (jps : List (String × (List String × Block))) (G : St) (ss : List Stmt) (r : Res Unit) : Prop :=
  Good p → Cont r → FStepC (seqSum p jps ss) (seqCSum p jps ss) G r.st
def AStmtC (p : Prog) (G : St) (s : Stmt) (r : Res Unit) : Prop :=
  Good p → Cont r → FStepC (Stmt.vsum p s) (Stmt.csum p s) G r.st
def AParC (p : Prog) (G : St) (bs : List Block) (r : Res Unit) : Prop :=
  Good p → Cont r → FStepC (VSum.prod (Stmt.vletsBranches p bs) (Stmt.vmadeBranches p bs)) (Stmt.csumPar p bs) G r.st

theorem seqC_ofR (hj : ¬(jpsVlets p jps).isEmpty = true) (h : ExecSeq p jps st ss r) : ASeqC p jps st ss r :=
  fun hp _ => by unfold seqCSum; rw [if_neg hj]; exact FStepC.ofR (views_execSeq h hp)

theorem stmtC_ofR (h : ExecStmt p st s r) (hs : Stmt.csum p s = CSum.any (Stmt.vsum p s)) : AStmtC p st s r :=
  fun hp _ => by rw [hs]; exact FStepC.ofR (views_execStmtR h hp)

theorem jp_call (h : RunJp p jps st k args r) (hp : Good p) (hj : (jpsVlets p jps).isEmpty = true) :
    VStep (fun _ => False) st r.st :=
  (views_runJp h hp).vcall (List.isEmpty_iff.1 hj)

theorem cs_execBlock_mk (_ : ExecSeq p (blockJps b) st b r) (ih : ASeqC p (blockJps b) st b r) : ABlockC p st b r :=
  fun hp hc => (ih hp hc).mono seqSum_block seqC_block

theorem cs_execSeq_nil : ASeqC p jps st [] (.ok () st) :=
  fun _ _ => FStepC.of_call VStep.refl (by unfold seqCSum; split <;> rfl)

theorem cs_execSeq_jp (hs : s.isJp = true) (h : ExecSeq p jps st ss r) (ih : ASeqC p jps st ss r) :
    ASeqC p jps st (s :: ss) r := by
  by_cases hj : (jpsVlets p jps).isEmpty = true
  · exact fun hp hc => (ih hp hc).mono seqSum_tail (seqC_jp hs)
  · exact seqC_ofR hj (.jp hs h)

theorem cs_execSeq_ok (hs : s.isJp = false) (h1 : ExecStmt p st s (.ok () s1)) (h2 : ExecSeq p jps s1 ss r)
    (ih1 : AStmtC p st s (.ok () s1)) (ih2 : ASeqC p jps s1 ss r) : ASeqC p jps st (s :: ss) r := by
  by_cases hj : (jpsVlets p jps).isEmpty = true
  · exact fun hp hc => ((ih1 hp cont_ok).seq (ih2 hp hc) seqCSum_le).mono seqSum_cons (seqC_cons hj)
  · exact seqC_ofR hj (.ok hs h1 h2)

/-- A `break` or `continue` ends the block where its statement ends. -/
theorem cs_execSeq_err (hs : s.isJp = false) (h1 : ExecStmt p st s (.err e s1)) (hn : ∀ k a, e ≠ .jump k a)
    (ih1 : AStmtC p st s (.err e s1)) : ASeqC p jps st (s :: ss) (.err e s1) := by
  by_cases hj : (jpsVlets p jps).isEmpty = true
  · exact fun hp hc => (ih1 hp hc).mono seqSum_head
      (seqC_head hj (mayJumpR_of_jump h1 (by simp [NoJump, Res.esc, hc e s1 rfl])))
  · exact seqC_ofR hj (.err hs h1 hn)

theorem cs_execSeq_jumpOk (hs : s.isJp = false) (h1 : ExecStmt p st s (.err (.jump k args) s1))
    (h2 : RunJp p jps s1 k args (.ok () s2)) (h3 : ExecSeq p jps s2 ss r)
    (ih1 : AStmtC p st s (.err (.jump k args) s1)) (_ : True) (ih3 : ASeqC p jps s2 ss r) :
    ASeqC p jps st (s :: ss) r := by
  by_cases hj : (jpsVlets p jps).isEmpty = true
  · exact fun hp hc => (((ih1 hp cont_jump).call_r (jp_call h2 hp hj)).seq (ih3 hp hc) seqCSum_le).mono
      seqSum_cons (seqC_cons hj)
  · exact seqC_ofR hj (.jumpOk hs h1 h2 h3)

theorem cs_execSeq_jumpErr (hs : s.isJp = false) (h1 : ExecStmt p st s (.err (.jump k args) s1))
    (h2 : RunJp p jps s1 k args (.err e s2)) (ih1 : AStmtC p st s (.err (.jump k args) s1)) (_ : True) :
    ASeqC p jps st (s :: ss) (.err e s2) := by
  by_cases hj : (jpsVlets p jps).isEmpty = true
  · exact fun hp _ => ((ih1 hp cont_jump).call_r (jp_call h2 hp hj)).mono seqSum_head
      (seqC_head hj (mayJumpR_of_jump h1 (by simp [NoJump, Res.esc, Sig.esc])))
  · exact seqC_ofR hj (.jumpErr hs h1 h2)

theorem cs_execStmt_let (h1 : EvalRhs p st r r1) (_ : True) :
    AStmtC p st (.let_ m pat t r)
      ((r1.andThen (letTailT p pat)).record ((letEntry p st t pat r).or (callEntry pat r r1.st))) :=
  stmtC_ofR (.let_ h1) rfl

/-- An assignment that re-points a view (`Stmt.kill`) leaves it no entry from before, whether the
right-hand side ended normally (`repoint_root`) or not (the entry is erased). -/
theorem cs_execStmt_assign (h1 : EvalRhs p st r r1) (_ : True) :
    AStmtC p st (.assign pl r) (repoint p st pl r r1) := fun hp _ => by
  have hR := views_execStmtR (ExecStmt.assign (pl := pl) h1) hp
  refine ⟨hR.1.1, fun hc k e hk he => ?_⟩
  rcases hR.2 _ (Nat.le_refl _) hc k e hk he with h' | h' | h'
  · by_cases hkk : k ∈ Stmt.kill p (.assign pl r)
    · simp only [Stmt.kill] at hkk
      split at hkk
      · rename_i hcond
        obtain rfl := List.mem_singleton.1 hkk
        cases r1 with
        | err x s1 =>
          unfold repoint at he; rw [if_pos hcond] at he
          simp [Res.eraseView, Res.andThen, Res.record, Res.st] at he
        | ok v t0 =>
          obtain ⟨y, hy, hm | ⟨e', he', he1⟩⟩ := repoint_root hp h1 hcond he
          · exact .inr (.inl (mem_vprod.2 ⟨List.mem_map.2 ⟨_, hy, rfl⟩, hm⟩))
          · exact .inr (.inr ⟨y, mem_vprod.2 ⟨List.mem_map.2 ⟨_, hy, rfl⟩, List.mem_map.2 ⟨_, hy, rfl⟩⟩, e', he', he1⟩)
      · cases hkk
    · exact .inl ⟨hkk, h'⟩
  · exact .inr (.inl h')
  · exact .inr (.inr h')

theorem cs_execStmt_ifErr (h : (atomValue p c >>= asBool) st = .err e s) : AStmtC p st (.if_ c t el) (.err e s) :=
  fun _ hc => (hc.noJump (by have := NJ.bind (nj_atomValue (p := p) (a := c)) (fun v => nj_asBool (v := v)) st; rw [h] at this; exact this.err) rfl).elim

theorem cs_execStmt_ifTrue (h : (atomValue p c >>= asBool) st = .ok true s) (_ : ExecBlock p s t r)
    (ih : ABlockC p s t r) : AStmtC p st (.if_ c t el) r :=
  fun hp hc => FStepC.call_l (VStep.of_ok h (VK.bind vk_atomValue fun _ => vk_asBool)) (csum_le_stmt _)
    ((ih hp hc).mono (by simp only [Stmt.vsum, Block.vsumB]; exact VSum.le_union_l)
      (by simp only [Stmt.csum, Block.csumB]; exact CSum.le_union_l))

theorem cs_execStmt_ifFalse (h : (atomValue p c >>= asBool) st = .ok false s) (_ : ExecBlock p s el r)
    (ih : ABlockC p s el r) : AStmtC p st (.if_ c t el) r :=
  fun hp hc => FStepC.call_l (VStep.of_ok h (VK.bind vk_atomValue fun _ => vk_asBool)) (csum_le_stmt _)
    ((ih hp hc).mono (by simp only [Stmt.vsum, Block.vsumB]; exact VSum.le_union_r)
      (by simp only [Stmt.csum, Block.csumB]; exact CSum.le_union_r))

theorem cs_execStmt_matchErr (h : atomValue p a st = .err e s) : AStmtC p st (.match_ a arms) (.err e s) :=
  fun _ hc => (hc.noJump (by have := nj_atomValue (p := p) (a := a) st; rw [h] at this; exact this.err) rfl).elim

theorem cs_execStmt_matchArm (h1 : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (h3 : p.armLet a q = none) (_ : ExecBlock p (bindT bs s) b r) (ih : ABlockC p (bindT bs s) b r) :
    AStmtC p st (.match_ a arms) r := fun hp hc => by
  have hb : p.armB a q b = b := by simp [Prog.armB, h3]
  have hS := selectArmQ_vsum (a := a) h2
  have hC := selectArmQ_csum (a := a) h2
  rw [hb] at hS hC
  exact FStepC.call_l (VStep.of_ok h1 vk_atomValue) (csum_le_stmt _) (FStepC.call_l (VStep.of_vk ⟨rfl, rfl⟩)
    (csum_le_stmt _) ((ih hp hc).mono (by simpa only [Stmt.vsum] using hS) (by simpa only [Stmt.csum] using hC)))

theorem cs_execStmt_matchLet (h1 : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (_ : p.armLet a q = some xy) (_ : ExecBlock p s (p.armB a q b) r) (ih : ABlockC p s (p.armB a q b) r) :
    AStmtC p st (.match_ a arms) r :=
  fun hp hc => FStepC.call_l (VStep.of_ok h1 vk_atomValue) (csum_le_stmt _)
    ((ih hp hc).mono (by simp only [Stmt.vsum]; exact selectArmQ_vsum h2)
      (by simp only [Stmt.csum]; exact selectArmQ_csum h2))

theorem cs_execStmt_matchNone (_ : atomValue p a st = .ok v s) (_ : selectArm p arms v = none) :
    AStmtC p st (.match_ a arms) (.err (.panic "unreachable") s) :=
  fun _ hc => (hc.noJump rfl rfl).elim

theorem cs_execStmt_par (_ : ExecPar p st bs r) (ih : AParC p st bs r) : AStmtC p st (.par bs) r :=
  fun hp hc => by simpa only [Stmt.vsum, Stmt.csum, Stmt.vlets, Stmt.vmade] using ih hp hc

theorem cs_execPar_nil : AParC p st [] (.ok () st) :=
  fun _ _ => FStepC.of_call VStep.refl rfl

/-- A branch that ends with a `jump` ends the `par`; a branch none of whose statements may `jump`
does not (#3928). -/
theorem cs_execPar_err (h : ExecBlock p st b (.err e s)) (ih : ABlockC p st b (.err e s)) :
    AParC p st (b :: bs) (.err e s) := fun hp hc => by
  rw [csumPar_cons]
  split
  · exact (ih hp hc).mono ((vsumB_le b).trans (VSum.prod_mono (List.subset_append_left _ _) (List.subset_append_left _ _)))
      CSum.le_union_l
  · rename_i hj
    exact (hj (execBlock_mayJumpR h (by simp [NoJump, Res.esc, hc e s rfl]))).elim

/-- A branch that ends normally, then the later ones. -/
theorem cs_execPar_ok (_ : ExecBlock p st b (.ok () s)) (_ : ExecPar p s bs r) (ih1 : ABlockC p st b (.ok () s))
    (ih2 : AParC p s bs r) : AParC p st (b :: bs) r := fun hp hc => by
  rw [csumPar_cons]
  refine (((ih1 hp cont_ok).mono (vsumB_le b) (CSum.Le.refl _)).seq (ih2 hp hc) (csum_le_par bs)).mono
    VSum.prod_seq_le ?_
  split
  · exact CSum.le_union_r
  · exact CSum.Le.refl _

/-! ## Loops -/

/-- A loop's body ran on, and ends as the loop's run does: normally, with a `continue` or a
`break` of the loop, or with a signal the loop passes on. -/
theorem loopStep_cont (h : loopStep l r1 = r') (hc : Cont r') : Cont r1 := by
  subst h
  cases r1 with
  | ok => exact cont_ok
  | err e s =>
    intro e' s' he; cases he
    cases e with
    | brk l' => rfl
    | cont l' => rfl
    | _ => exact hc _ s rfl

/-- The entries a run from `G` with some views dropped leaves are entries it may leave from `G`. -/
theorem FStepC.undrop (h : FStepC S C (dropViews ks G) G') : FStepC S C G G' := by
  refine ⟨h.1, fun hc k e hk he => ?_⟩
  have hd : ∀ (k : String) (e : String × Nat × Nat), (dropViews ks G).views[k]? = some e → G.views[k]? = some e := by
    intro k e he; simp only [dropViews, Ref.eraseAll_get] at he; split at he
    · cases he
    · exact he
  rcases h.2 hc k e hk he with ⟨h1, h2⟩ | h' | ⟨k', hk', e', he', h4⟩
  · exact .inl ⟨h1, hd _ _ h2⟩
  · exact .inr (.inl h')
  · exact .inr (.inr ⟨k', hk', e', hd _ _ he', h4⟩)

/-- The runs of a loop whose body makes views under no join point: one run of the body or more,
the views it binds dropped between them (#3854). -/
def ALoopC (p : Prog) (G : St) (_l : String) (b : Block) (r : Res Unit) : Prop :=
  (jpsVlets p (blockJps b)).isEmpty = true → Good p → Cont r →
    FStepC (VSum.prod (Block.vlets p b) (Block.vmade p b)) (Block.csum p b).star G r.st

theorem loop_body (hj : (jpsVlets p (blockJps b)).isEmpty = true) (h2 : loopStep l r1 = r')
    (ih1 : ABlockC p G b r1) (hp : Good p) (hc : Cont r') :
    FStepC (VSum.prod (Block.vlets p b) (Block.vmade p b)) (Block.csum p b) G r'.st := by
  have h := ((ih1 hp (loopStep_cont h2 hc)).mono (vsumB_le b) (CSum.Le.refl _)).call_r
    (VStep.of_vk (h2 ▸ loopStep_st l r1))
  unfold Block.csumB at h; rwa [if_pos hj] at h

theorem cs_loopIter_again (_ : ExecBlock p G b r1) (h2 : loopStep l r1 = .ok true s)
    (_ : LoopIter p (dropViews (loopDrops p b) s) l b r) (ih1 : ABlockC p G b r1)
    (ih2 : ALoopC p (dropViews (loopDrops p b) s) l b r) : ALoopC p G l b r := fun hj hp hc =>
  (((loop_body hj h2 ih1 hp cont_ok).seq (ih2 hj hp hc).undrop
    (CSum.star_copy ((csum_le_block b).trans (vsum_le_block b).2))).mono
    (VSum.prod_seq_le.trans (VSum.prod_mono (List.append_subset.2 ⟨List.Subset.refl _, List.Subset.refl _⟩)
      (List.append_subset.2 ⟨List.Subset.refl _, List.Subset.refl _⟩))) (CSum.seq_star _))

theorem cs_loopIter_exit (_ : ExecBlock p G b r1) (h2 : loopStep l r1 = .ok false s)
    (ih1 : ABlockC p G b r1) : ALoopC p G l b (.ok () s) := fun hj hp _ =>
  (loop_body hj h2 ih1 hp cont_ok).mono (VSum.Le.refl _) (CSum.le_star _)

theorem cs_loopIter_err (_ : ExecBlock p G b r1) (h2 : loopStep l r1 = .err e s)
    (ih1 : ABlockC p G b r1) : ALoopC p G l b (.err e s) := fun hj hp hc =>
  (loop_body hj h2 ih1 hp fun _ _ h => by cases h; exact hc e s rfl).mono (VSum.Le.refl _) (CSum.le_star _)

/-- A loop whose body may run again, under no join point that makes views, is its body's runs one
after another; any other loop is what any run of it may leave. -/
theorem cs_execStmt_loop (h : LoopIter p G l b r) (ih : ALoopC p G l b r) : AStmtC p G (.loop l b) r := by
  by_cases hk : ((jpsVlets p (blockJps b)).isEmpty && !Block.once l b) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
    intro hp hc
    have hs : Stmt.vsum p (.loop l b) = VSum.prod (Block.vlets p b) (Block.vmade p b) := by
      simp [Stmt.vsum, hk.2]
    have hc' : Stmt.csum p (.loop l b) = (Block.csum p b).star := by simp [Stmt.csum, hk.1, hk.2]
    rw [hs, hc']; exact ih hk.1 hp hc
  · exact stmtC_ofR (.loop h) (by simp only [Stmt.csum]; rw [if_neg hk])

theorem csum_noncomp (h : s.compound = false) : Stmt.csum p s = CSum.any (Stmt.vsum p s) := by
  cases s <;> first | rfl | cases h

/-- A run of a statement that ends normally or with a `jump` (#3854). -/
theorem views_execStmtC (h : ExecStmt p st s r) : AStmtC p st s r :=
  ExecStmt.rec
    (motive_1 := fun _ _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ _ => True)
    (motive_6 := fun p G b r _ => ABlockC p G b r)
    (motive_7 := fun p jps G ss r _ => ASeqC p jps G ss r)
    (motive_8 := fun _ _ _ _ _ _ _ => True)
    (motive_9 := fun p G s r _ => AStmtC p G s r)
    (motive_10 := fun p G l b r _ => ALoopC p G l b r)
    (motive_11 := fun p G bs r _ => AParC p G bs r)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    cs_execBlock_mk
    cs_execSeq_nil cs_execSeq_jp cs_execSeq_ok cs_execSeq_err cs_execSeq_jumpOk cs_execSeq_jumpErr
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    cs_execStmt_let cs_execStmt_assign cs_execStmt_ifErr cs_execStmt_ifTrue cs_execStmt_ifFalse
    cs_execStmt_matchErr cs_execStmt_matchArm cs_execStmt_matchLet cs_execStmt_matchNone
    cs_execStmt_loop cs_execStmt_par
    (fun h _ => stmtC_ofR (.assert h) rfl) (fun h _ => stmtC_ofR (.rhs h) rfl)
    (fun hc hl => stmtC_ofR (.simple hc hl) (csum_noncomp hc))
    cs_loopIter_again cs_loopIter_exit cs_loopIter_err
    cs_execPar_nil cs_execPar_err cs_execPar_ok
    h

end YanCore.Ref
