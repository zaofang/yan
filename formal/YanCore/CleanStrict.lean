import YanCore.VKeep

/-! # The relaxed borrow rule generalises the strict one (#3074)

Up to #3043, `Block.clean` kept a view's source for the rest of the block: no later statement
wrote the view or what it views, and no join point of the block wrote either. #3128 adds that none
moves what it views. #3074 keeps the
source only while the view is still to be read (`Block.vsrcOk`), unless the function copies a
view, where it keeps the strict rule. The strict rule is `Module.cleanStrict` (in `Typing.lean`),
and `Module.clean_of_strict` shows every module it accepts is clean, so T2 holds on every module it
held on before. -/

namespace YanCore.Ref

theorem all_vkeys {l : List (String × String)} {P : String → Bool} (h : (vnames l).all P = true) :
    (vkeys l).all P = true :=
  List.all_eq_true.2 fun x hx => List.all_eq_true.1 h x (vkeys_vnames hx)

theorem jpsKeep_of_strict (h : Block.jpsKeepStrict p b = true) : Block.jpsKeep p b = true :=
  List.all_eq_true.2 fun x hx => jpsNoWriteK_of (jpsNoWrite_of_keepSrc (List.all_eq_true.1 (all_vkeys h) x hx))

mutual
theorem stmt_clean_of_strict : ∀ s : Stmt, Stmt.cleanStrict p io s = true → Stmt.clean p io s = true
  | .let_ .., h | .assign .., h | .assert _, h | .rhs _, h | .become _, h => by
    simpa only [Stmt.cleanStrict, Stmt.clean] using h
  | .if_ a t e, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨block_clean_of_strict t h.1.1.1, block_clean_of_strict e h.1.1.2⟩, jpsKeep_of_strict h.1.2⟩,
      jpsKeep_of_strict h.2⟩
  | .match_ a arms, h => by
    simp only [Stmt.cleanStrict, Stmt.clean] at h ⊢; exact arms_clean_of_strict arms h
  | .loop l b, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨block_clean_of_strict b h.1, h.2⟩
  | .jp k ps b, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, block_clean_of_strict b h.1.2⟩, h.2⟩
  | .par bs, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨branches_clean_of_strict bs h.1, h.2⟩
  | .break_ .., _ | .continue_ _, _ | .jump .., _ | .ret _, _ | .fail _, _ | .unreachable, _ => by
    simp only [Stmt.clean]

theorem block_clean_of_strict : ∀ b : Block, Block.cleanStrict p io b = true → Block.clean p io b = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Block.cleanStrict, Block.clean, Bool.and_eq_true] at h ⊢
    exact ⟨⟨stmt_clean_of_strict s h.1.1, block_clean_of_strict ss h.1.2⟩, all_vkeys (List.all_eq_true.2 fun x hx => by
      have := List.all_eq_true.1 h.2 x hx; simp only [Bool.and_eq_true] at this; exact noWriteK_of_block _ this.1)⟩

theorem arms_clean_of_strict : ∀ arms : List (Pat × Block),
    Stmt.cleanArmsStrict p io arms = true → Stmt.cleanArms p io arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [Stmt.cleanArmsStrict, Stmt.cleanArms, Bool.and_eq_true] at h ⊢
    exact ⟨⟨block_clean_of_strict b h.1.1, jpsKeep_of_strict h.1.2⟩, arms_clean_of_strict rest h.2⟩

theorem branches_clean_of_strict : ∀ bs : List Block,
    Stmt.cleanBranchesStrict p io bs = true → Stmt.cleanBranches p io bs = true
  | [], _ => rfl
  | b :: bs, h => by
    simp only [Stmt.cleanBranchesStrict, Stmt.cleanBranches, Bool.and_eq_true] at h ⊢
    exact ⟨block_clean_of_strict b h.1, branches_clean_of_strict bs h.2⟩
end

mutual
/-- Under the strict rule a view's source is kept for the rest of its block and by the block's
join points, so it is kept while the view is still to be read. -/
theorem stmt_vsrcOk_of_strict : ∀ (s : Stmt) {later : List String},
    Stmt.cleanStrict p io s = true → Stmt.vsrcOk p later s = true
  | .if_ a t e, later, h => by
    simp only [Stmt.cleanStrict, Bool.and_eq_true] at h
    simp only [Stmt.vsrcOk, Bool.and_eq_true]
    exact ⟨block_vsrcOk_of_strict t h.1.1.1 (List.all_eq_true.1 h.1.2),
      block_vsrcOk_of_strict e h.1.1.2 (List.all_eq_true.1 h.2)⟩
  | .match_ a arms, later, h => by
    simp only [Stmt.cleanStrict] at h; simp only [Stmt.vsrcOk]; exact arms_vsrcOk_of_strict arms h
  | .let_ .., _, _ | .assign .., _, _ | .loop .., _, _ | .break_ .., _, _ | .continue_ .., _, _
  | .jp .., _, _ | .jump .., _, _ | .ret .., _, _ | .fail .., _, _ | .become .., _, _
  | .par .., _, _ | .assert .., _, _ | .unreachable, _, _ | .rhs .., _, _ => by simp only [Stmt.vsrcOk]

theorem block_vsrcOk_of_strict : ∀ (b : Block) {later : List String} {jps : List (String × (List String × Block))},
    Block.cleanStrict p io b = true → (∀ x ∈ vnames (Block.vlets p b), jpsKeepSrc x jps = true) →
    Block.vsrcOk p later jps b = true
  | [], _, _, _, _ => rfl
  | s :: ss, later, jps, h, hj => by
    simp only [Block.cleanStrict, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Block.vsrcOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨stmt_vsrcOk_of_strict s h.1.1, block_vsrcOk_of_strict ss h.1.2 fun x hx => hj x ?_⟩,
      fun x _ u hu => ⟨vkeeps_of_keepsSrc ss (h.2 u (vsrcs_vnames hu)).1 (h.2 u (vsrcs_vnames hu)).2,
        .inr (hj u ?_)⟩⟩
    · simp only [Block.vlets, vnames_append, List.mem_append]; exact .inr hx
    · simp only [Block.vlets, vnames_append, List.mem_append]; exact .inl (vsrcs_vnames hu)

theorem arms_vsrcOk_of_strict : ∀ (arms : List (Pat × Block)) {later : List String},
    Stmt.cleanArmsStrict p io arms = true → Stmt.vsrcOkArms p later arms = true
  | [], _, _ => rfl
  | (_, b) :: rest, later, h => by
    simp only [Stmt.cleanArmsStrict, Bool.and_eq_true] at h
    simp only [Stmt.vsrcOkArms, Bool.and_eq_true]
    exact ⟨block_vsrcOk_of_strict b h.1.1 (List.all_eq_true.1 h.1.2), arms_vsrcOk_of_strict rest h.2⟩
end

theorem Fn.clean_of_strict {f : Fn} (h : f.cleanStrict p = true) : f.clean p = true := by
  simp only [Fn.cleanStrict, Fn.viewsCleanStrict, Bool.and_eq_true] at h
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true]
  exact ⟨⟨⟨h.1.1, block_clean_of_strict _ h.1.2⟩, ⟨⟨⟨⟨jpsKeep_of_strict h.2.1.1.1.1, h.2.1.1.1.2⟩, h.2.1.1.2⟩, h.2.1.2⟩, h.2.2⟩⟩,
    block_vsrcOk_of_strict _ h.1.2 (List.all_eq_true.1 h.2.1.1.1.1)⟩

/-- The relaxed rule is a strict generalisation: every module the rule up to #3043 accepted is
clean, so T2 and `t2_equiv` hold on it. -/
theorem Module.clean_of_strict {m : Module} (h : m.cleanStrict = true) : m.clean = true := by
  simp only [Module.cleanStrict, Module.clean, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact fun f hf => ⟨Fn.clean_of_strict (h f hf), .inr (h f hf)⟩

end YanCore.Ref
