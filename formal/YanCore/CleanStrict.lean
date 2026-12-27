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
  List.all_eq_true.2 fun x hx => jpsNoWriteK_of (jpsNoWrite_of_keepSrc
    (List.all_eq_true.1 (all_vkeys h) x (vkeys_mono vletsOut_sub hx)))

/-- A join point body that makes no view passes `Block.jpOk`. -/
theorem jpOk_of_nil (h : Block.vlets p b = []) : Block.jpOk p b = true := by
  simp [Block.jpOk, Block.jpsKeep, vletsOut_nil h, h, vkeys, vsrcOk_block_nil b h]

theorem armClean_of_strict {p : Prog} (h : p.armCleanStrict a q b = true) : p.armClean a q b = true := by
  unfold Prog.armCleanStrict at h; unfold Prog.armClean; split
  · rename_i z hl
    rw [hl] at h; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_append] at h
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨h.1, fun x hx => noWriteK_of_block _ (h.2 x (.inl hx)).1⟩
  · rfl

/-- The source of an arm's view `let` is kept by the arm's join points, under the strict rule. -/
theorem jpsKeepSrc_armB {p : Prog} (hl : p.armLet a q = some z) (h : Block.jpsKeepStrict p (p.armB a q b) = true) :
    jpsKeepSrc z (blockJps b) = true := by
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil _ (armLet_some hl).2.2.2.1
  simp only [Block.jpsKeepStrict, vlets_armB, blockJps_armB, Prog.armPairs, hl, List.all_eq_true] at h
  exact h z (mem_vnames.2 ⟨(x0, z), List.mem_append_left _ (List.mem_map.2 ⟨x0, hx0, rfl⟩), .inr rfl⟩)

mutual
theorem loopOk_of_nil (h : Block.vlets p b = []) : Block.loopOk p b = true := by
  simp [Block.loopOk, Block.jpsKeep, vletsOut_nil h, h, vkeys, vsrcs]

theorem loopOkL_of_nil (h : Block.vlets p b = []) : Block.loopOkL p l b = true := by
  simp [Block.loopOkL, loopOk_of_nil h, Block.jpsKeep, vletsOut_nil h, h, vkeys]

theorem stmt_clean_of_strict : ∀ s : Stmt, Stmt.cleanStrict p io s = true → Stmt.clean p io s = true
  | .let_ .., h | .assign .., h | .assert _, h | .rhs _, h | .become _, h => by
    simpa only [Stmt.cleanStrict, Stmt.clean] using h
  | .if_ a t e, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨block_clean_of_strict t h.1.1.1, block_clean_of_strict e h.1.1.2⟩, jpsKeep_of_strict h.1.2⟩,
      jpsKeep_of_strict h.2⟩
  | .match_ a arms, h => by
    simp only [Stmt.cleanStrict, Stmt.clean] at h ⊢; exact arms_clean_of_strict a arms h
  | .loop l b, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true, List.isEmpty_iff] at h ⊢
    exact ⟨block_clean_of_strict b h.1, loopOkL_of_nil h.2⟩
  | .jp k ps b, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true, List.isEmpty_iff] at h ⊢
    exact ⟨⟨h.1.1, block_clean_of_strict b h.1.2⟩, jpOk_of_nil h.2⟩
  | .par bs, h => by
    simp only [Stmt.cleanStrict, Stmt.clean, Bool.and_eq_true, List.isEmpty_iff] at h ⊢
    exact ⟨branches_clean_of_strict bs h.1, parKeys_of_nil h.2⟩
  | .break_ .., _ | .continue_ _, _ | .jump .., _ | .ret _, _ | .fail _, _ | .unreachable, _ => by
    simp only [Stmt.clean]

theorem block_clean_of_strict : ∀ b : Block, Block.cleanStrict p io b = true → Block.clean p io b = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Block.cleanStrict, Block.clean, Bool.and_eq_true] at h ⊢
    exact ⟨⟨stmt_clean_of_strict s h.1.1, block_clean_of_strict ss h.1.2⟩, all_vkeys (List.all_eq_true.2 fun x hx => by
      have := List.all_eq_true.1 h.2 x hx; simp only [Bool.and_eq_true] at this; exact noWriteK_of_block _ this.1)⟩

theorem arms_clean_of_strict : ∀ (a : Atom) (arms : List (Pat × Block)),
    Stmt.cleanArmsStrict p io a arms = true → Stmt.cleanArms p io a arms = true
  | _, [], _ => rfl
  | a, (_, b) :: rest, h => by
    simp only [Stmt.cleanArmsStrict, Stmt.cleanArms, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨block_clean_of_strict b h.1.1.1, armClean_of_strict h.1.1.2⟩, jpsKeep_of_strict h.1.2⟩,
      arms_clean_of_strict a rest h.2⟩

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
    simp only [Stmt.cleanStrict] at h; simp only [Stmt.vsrcOk]; exact arms_vsrcOk_of_strict a arms h
  | .loop _ b, _, h => by
    simp only [Stmt.cleanStrict, Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [Stmt.vsrcOk]; exact vsrcOk_block_nil b h.2
  | .par bs, _, h => by
    simp only [Stmt.cleanStrict, Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [Stmt.vsrcOk]; exact vsrcOk_branches_nil bs h.2
  | .let_ .., _, _ | .assign .., _, _ | .break_ .., _, _ | .continue_ .., _, _
  | .jp .., _, _ | .jump .., _, _ | .ret .., _, _ | .fail .., _, _ | .become .., _, _
  | .assert .., _, _ | .unreachable, _, _ | .rhs .., _, _ => by simp only [Stmt.vsrcOk]

theorem block_vsrcOk_of_strict : ∀ (b : Block) {later : List String} {jps : List (String × (List String × Block))},
    Block.cleanStrict p io b = true → (∀ x ∈ vnames (Block.vlets p b), jpsKeepSrc x jps = true) →
    Block.vsrcOk p later jps b = true
  | [], _, _, _, _ => rfl
  | s :: ss, later, jps, h, hj => by
    simp only [Block.cleanStrict, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Block.vsrcOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨stmt_vsrcOk_of_strict s h.1.1, block_vsrcOk_of_strict ss h.1.2 fun x hx => hj x ?_⟩,
      fun xu hxu => ?_⟩
    · simp only [Block.vlets, vnames_append, List.mem_append]; exact .inr hx
    have hu := (mem_vprod.1 ((vsum_le_stmt (p := p) s).1 hxu)).2
    have hk := hj _ (by
      simp only [Block.vlets, vnames_append, List.mem_append]; exact .inl (vsrcs_vnames (vmade_srcs_stmt s hu)))
    exact .inr ⟨⟨vkeeps_of_keepsSrc ss (h.2 _ (vsrcs_vnames (vmade_srcs_stmt s hu))).1
        (h.2 _ (vsrcs_vnames (vmade_srcs_stmt s hu))).2, .inr hk⟩, jkeeps_of_jks hk ss⟩

theorem arms_vsrcOk_of_strict : ∀ (a : Atom) (arms : List (Pat × Block)) {later : List String},
    Stmt.cleanArmsStrict p io a arms = true → Stmt.vsrcOkArms p later a arms = true
  | _, [], _, _ => rfl
  | a, (q, b) :: rest, later, h => by
    simp only [Stmt.cleanArmsStrict, Bool.and_eq_true] at h
    simp only [Stmt.vsrcOkArms, Bool.and_eq_true]
    refine ⟨block_vsrcOk_of_strict b h.1.1.1 fun x hx => ?_, arms_vsrcOk_of_strict a rest h.2⟩
    have := h.1.2; simp only [Block.jpsKeepStrict, vlets_armB, blockJps_armB, List.all_eq_true] at this
    exact this x (by simp only [vnames_append, List.mem_append]; exact .inr hx)
end

/-- A program none of whose functions takes a variable `inout` that may hold a view (as the strict
rule asks of each) has no parameter a call copies, so no contract of it copies (`Rhs.noCopy`). -/
theorem noCopy_of_noMv (hn : ∀ (n : String) (g : Fn), p.fns[n]? = some g → ∀ q ∈ g.params, (q.conv != .inout || !p.mv q.name) = true) :
    ∀ r : Rhs, Rhs.noCopy p r = true := by
  have hq : ∀ (n : String) (g : Fn), p.fns[n]? = some g → ∀ q ∈ g.params, Param.viewIn p q = false := fun n g hg q hq => by
    have h2 := hn n g hg q hq
    unfold Param.viewIn
    revert h2; cases q.conv <;> cases p.mv q.name <;> intro h2 <;> first | rfl | exact absurd h2 (by decide) | simp
  intro r
  cases r <;> simp only [Rhs.noCopy] <;> rename_i c <;>
  · cases hg : p.fns[c.callee]? with
    | none => simp
    | some g =>
      simp only [Bool.or_eq_true]
      refine .inr (List.all_eq_true.2 fun qa hqa => ?_)
      rw [hq _ g hg qa.1 (List.of_mem_zip hqa).1]; rfl

theorem Fn.clean_of_strict {f : Fn} (h : f.cleanStrict p = true)
    (hn : ∀ (n : String) (g : Fn), p.fns[n]? = some g → ∀ q ∈ g.params, (q.conv != .inout || !p.mv q.name) = true) :
    f.clean p = true := by
  have hc := noCopy_of_noMv hn
  simp only [Fn.cleanStrict, Fn.viewsCleanStrict, Bool.and_eq_true] at h
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true]
  have hrq : (f.requires.all fun r => r.clean p && Rhs.noCopy p r) = true :=
    List.all_eq_true.2 fun r hr => by rw [List.all_eq_true.1 h.1.1.1.2 r hr, hc r]; rfl
  have hen : (f.ensures.all fun r => r.clean p && Rhs.noCopy p r) = true :=
    List.all_eq_true.2 fun r hr => by rw [List.all_eq_true.1 h.1.1.2 r hr, hc r]; rfl
  have hio : (f.params.all fun q => ((q.conv != .inout || !p.mv q.name) || q.viewIn p) &&
      (!q.viewIn p || f.keepsV p q.name)) = true :=
    List.all_eq_true.2 fun q hq => by
      have h2 := List.all_eq_true.1 h.2.2 q hq
      have hvi : Param.viewIn p q = false := by
        unfold Param.viewIn
        revert h2; cases q.conv <;> cases p.mv q.name <;> intro h2 <;> first | rfl | exact absurd h2 (by decide) | simp
      rw [h2, hvi]; rfl
  have hvl : ((Block.vlets p f.body).all fun xy => f.params.all fun q => q.name != xy.1 || q.viewIn p) = true :=
    List.all_eq_true.2 fun xy hxy => List.all_eq_true.2 fun q hq => by
      rw [List.all_eq_true.1 (List.all_eq_true.1 h.2.1.1.1.2 xy hxy) q hq]; rfl
  exact ⟨⟨⟨⟨⟨h.1.1.1.1, hrq⟩, hen⟩, block_clean_of_strict _ h.1.2⟩, ⟨⟨⟨⟨jpsKeep_of_strict h.2.1.1.1.1, hvl⟩, h.2.1.1.2⟩,
      List.all_eq_true.2 fun q hq => by rw [List.all_eq_true.1 h.2.1.2 q hq]; rfl⟩, hio⟩⟩,
    block_vsrcOk_of_strict _ h.1.2 (List.all_eq_true.1 h.2.1.1.1.1)⟩

theorem foldl_insert_fn : ∀ (l : List Fn) (init : Std.HashMap String Fn) {n : String} {g : Fn},
    (l.foldl (fun h f => h.insert f.name f) init)[n]? = some g → g ∈ l ∨ init[n]? = some g
  | [], _, _, _, h => .inr h
  | a :: l, init, n, g, h => by
    rcases foldl_insert_fn l _ h with hb | h
    · exact .inl (List.mem_cons_of_mem _ hb)
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · cases h; exact .inl (List.mem_cons_self ..)
      · exact .inr h

theorem ofModule_fns_mem {m : Module} {n : String} {g : Fn} (h : (Prog.ofModule m).fns[n]? = some g) :
    ∃ g' ∈ m.fns, g' = g := by
  rcases foldl_insert_fn m.fns {} h with hg | hg
  · exact ⟨g, hg, rfl⟩
  · simp at hg

/-- The relaxed rule is a strict generalisation: every module the rule up to #3043 accepted is
clean, so T2 and `t2_equiv` hold on it. -/
theorem Module.clean_of_strict {m : Module} (h : m.cleanStrict = true) : m.clean = true := by
  simp only [Module.cleanStrict, Module.clean, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  have hn : ∀ (n : String) (g : Fn), (Prog.ofModule m).fns[n]? = some g → ∀ q ∈ g.params,
      (q.conv != .inout || !(Prog.ofModule m).mv q.name) = true := fun n g hg q hq => by
    obtain ⟨g', hg', rfl⟩ := ofModule_fns_mem hg
    have h1 := h g' hg'
    simp only [Fn.cleanStrict, Fn.viewsCleanStrict, Bool.and_eq_true] at h1
    exact List.all_eq_true.1 h1.2.2 q hq
  exact fun f hf => ⟨Fn.clean_of_strict (h f hf) hn, .inr (h f hf)⟩

end YanCore.Ref
