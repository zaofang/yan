import YanCore.RefViews

/-! # The check that keeps a view's source (#3074)

Facts on syntax about `Block.vkeeps`, `Stmt.vkeep` and `Block.vsrcOk`: a statement that writes
nothing keeps every source; one that names no view of `C` keeps a source of `C` whatever it
writes; a block that makes no views checks. -/

namespace YanCore.Ref

/-! The views a block's statements make, but for its join points' bodies (`Block.vletsOut`). -/

theorem vletsOut_sub : ∀ {b : Block}, Block.vletsOut p b ⊆ Block.vlets p b
  | [] => List.Subset.refl _
  | s :: ss => by
    simp only [Block.vletsOut, Block.vlets]
    refine append_sub ?_ vletsOut_sub
    split
    · exact List.nil_subset _
    · exact List.Subset.refl _

theorem vletsOut_nil (h : Block.vlets p b = []) : Block.vletsOut p b = [] :=
  List.subset_nil.1 (h ▸ vletsOut_sub)

theorem vletsOut_head (h : s.isJp = false) : Stmt.vlets p s ⊆ Block.vletsOut p (s :: ss) := by
  simp only [Block.vletsOut, h]; exact List.subset_append_left _ _

theorem vletsOut_tail : Block.vletsOut p ss ⊆ Block.vletsOut p (s :: ss) := by
  simp only [Block.vletsOut]; exact List.subset_append_right _ _

/-! An arm that copies a view runs `Prog.armB`: the facts the static rules state of the arm are
those they state of that block. -/

theorem blockJps_armB {p : Prog} (a : Atom) (q : Pat) (b : Block) : blockJps (p.armB a q b) = blockJps b := by
  unfold Prog.armB; split
  · exact blockJps_cons_nonJp rfl
  · rfl

theorem vkeepArms_cons {p : Prog} : Stmt.vkeepArms p later C y a ((q, b) :: rest) =
    ((!(Pat.names q).contains y || !(Block.names b ++ later).any (· ∈ C)) &&
      (Block.vkeeps p (jpsNames (blockJps b) ++ later) C y (p.armB a q b) &&
        Block.jkeeps p (blockJps b) later C y (p.armB a q b)) &&
      Stmt.vkeepArms p later C y a rest) := by
  simp only [Stmt.vkeepArms]
  unfold Prog.armB; split
  · simp only [Block.vkeeps, armStmt, Stmt.vkeep, Stmt.declKeepsSrc, List.append_assoc]
  · rfl

theorem vsrcOkArms_cons {p : Prog} : Stmt.vsrcOkArms p later a ((q, b) :: rest) =
    (Block.vsrcOk p later (blockJps b) (p.armB a q b) && Stmt.vsrcOkArms p later a rest) := by
  simp only [Stmt.vsrcOkArms]
  unfold Prog.armB; split
  · rename_i z h
    have e : Stmt.vsum p (armStmt q z) = VSum.prod (Stmt.vlets p (armStmt q z)) (Stmt.vmade p (armStmt q z)) := by
      unfold armStmt; rfl
    have hs : (Stmt.vsum p (armStmt q z)).made = [] := by
      rw [e, armStmt_vmade h]; simp [VSum.prod, vprod]
    have hv : ∀ L, Stmt.vsrcOk p L (armStmt q z) = true := fun _ => by unfold armStmt; rfl
    simp only [Block.vsrcOk, hs, hv, List.all_nil, Bool.true_and, Bool.and_true]
  · simp

theorem clean_armB {p : Prog} (a : Atom) (q : Pat) (b : Block) :
    Block.clean p io (p.armB a q b) = (Block.clean p io b && p.armClean a q b) := by
  unfold Prog.armB Prog.armClean; split
  · rename_i z h
    simp [Block.clean, armStmt_clean h, armStmt_vlets h, vkeys, Function.comp_def, Bool.and_assoc, Bool.and_left_comm]
  · simp

theorem cleanStrict_armB {p : Prog} (a : Atom) (q : Pat) (b : Block) :
    Block.cleanStrict p io (p.armB a q b) = (Block.cleanStrict p io b && p.armCleanStrict a q b) := by
  unfold Prog.armB Prog.armCleanStrict; split
  · rename_i z h
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil _ (armLet_some h).2.2.2.1
    rw [Bool.eq_iff_iff]
    simp [Block.cleanStrict, armStmt_cleanStrict h, armStmt_vlets h, vnames, List.all_eq_true, or_imp, forall_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨h2, h1, h3, h4 x0 hx0, h5 x0 hx0⟩
    · rintro ⟨h2, h1, h3, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h3, fun _ _ => h4, fun _ _ => h5⟩
  · simp

theorem jpsNoWrite_block : ∀ b : Block, Block.noWrite x b = true → jpsNoWrite x (blockJps b) = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Block.noWrite, Bool.and_eq_true] at h
    have ih := jpsNoWrite_block ss h.2
    simp only [blockJps, List.filterMap_cons] at ih ⊢
    cases s with
    | jp n ps body =>
      simp only [Stmt.noWrite, Bool.and_eq_true] at h
      simp only [jpsNoWrite, List.all_cons, List.all_map, Bool.and_eq_true] at ih ⊢
      exact ⟨⟨by simpa [Function.comp_def] using h.1.1, h.1.2⟩, ih⟩
    | _ => exact ih

theorem jpsKeepSrc_block : ∀ b : Block, Block.noWrite x b = true → Block.noMove x b = true →
    jpsKeepSrc x (blockJps b) = true
  | [], _, _ => rfl
  | s :: ss, h, hm => by
    simp only [Block.noWrite, Block.noMove, Bool.and_eq_true] at h hm
    have ih := jpsKeepSrc_block ss h.2 hm.2
    simp only [blockJps, List.filterMap_cons] at ih ⊢
    cases s with
    | jp n ps body =>
      simp only [Stmt.noWrite, Stmt.noMove, Bool.and_eq_true] at h hm
      simp only [jpsKeepSrc, List.all_cons, List.all_map, Bool.and_eq_true] at ih ⊢
      exact ⟨⟨⟨by simpa [Function.comp_def] using h.1.1, h.1.2⟩, hm.1⟩, ih⟩
    | _ => exact ih

mutual
theorem noWriteK_of_stmt : ∀ s : Stmt, Stmt.noWrite x s = true → Stmt.noWriteK p x s = true
  | .assign pl r, h => by
    simp only [Stmt.noWrite, Stmt.noWriteK, Rhs.noWriteC, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨.inl h.1, .inl h.2⟩
  | .let_ _ _ _ _, h | .assert _, h | .rhs _, h => by
    simp only [Stmt.noWrite, Stmt.noWriteK, Rhs.noWriteC, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    first | exact ⟨h.1, .inl h.2⟩ | exact .inl h
  | .if_ _ t e, h => by
    simp only [Stmt.noWrite, Stmt.noWriteK, Bool.and_eq_true] at h ⊢
    exact ⟨noWriteK_of_block t h.1, noWriteK_of_block e h.2⟩
  | .match_ _ arms, h => by simp only [Stmt.noWrite, Stmt.noWriteK] at h ⊢; exact noWriteK_of_arms arms h
  | .jp _ ps b, h => by
    simp only [Stmt.noWrite, Stmt.noWriteK, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noWriteK_of_block b h.2⟩
  | .loop _ b, h => by simp only [Stmt.noWrite, Stmt.noWriteK] at h ⊢; exact noWriteK_of_block b h
  | .par bs, h => by simp only [Stmt.noWrite, Stmt.noWriteK] at h ⊢; exact noWriteK_of_branches bs h
  | .become _, h => by simp [Stmt.noWrite] at h
  | .break_ .., h | .continue_ _, h | .jump .., h
  | .ret _, h | .fail _, h | .unreachable, h => by simpa only [Stmt.noWriteK] using h

theorem noWriteK_of_block : ∀ b : Block, Block.noWrite x b = true → Block.noWriteK p x b = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Block.noWrite, Block.noWriteK, Bool.and_eq_true] at h ⊢
    exact ⟨noWriteK_of_stmt s h.1, noWriteK_of_block ss h.2⟩

theorem noWriteK_of_arms : ∀ arms : List (Pat × Block), Stmt.noWriteArms x arms = true → Stmt.noWriteKArms p x arms = true
  | [], _ => rfl
  | (_, b) :: rest, h => by
    simp only [Stmt.noWriteArms, Stmt.noWriteKArms, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, noWriteK_of_block b h.1.2⟩, noWriteK_of_arms rest h.2⟩

theorem noWriteK_of_branches : ∀ bs : List Block, Stmt.noWriteBranches x bs = true → Stmt.noWriteKBranches p x bs = true
  | [], _ => rfl
  | b :: bs, h => by
    simp only [Stmt.noWriteBranches, Stmt.noWriteKBranches, Bool.and_eq_true] at h ⊢
    exact ⟨noWriteK_of_block b h.1, noWriteK_of_branches bs h.2⟩

end

theorem jpsNoWriteK_of : ∀ {jps : List (String × (List String × Block))}, jpsNoWrite x jps = true → jpsNoWriteK p x jps = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [jpsNoWrite, jpsNoWriteK, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, noWriteK_of_block _ h.1.2⟩, jpsNoWriteK_of (by simpa only [jpsNoWrite] using h.2)⟩

theorem jpsNoWriteK_block : ∀ b : Block, Block.noWriteK p x b = true → jpsNoWriteK p x (blockJps b) = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Block.noWriteK, Bool.and_eq_true] at h
    have ih := jpsNoWriteK_block ss h.2
    simp only [blockJps, List.filterMap_cons] at ih ⊢
    cases s with
    | jp n ps body =>
      simp only [Stmt.noWriteK, Bool.and_eq_true] at h
      simp only [jpsNoWriteK, List.all_cons, List.all_map, Bool.and_eq_true] at ih ⊢
      exact ⟨⟨by simpa [Function.comp_def] using h.1.1, h.1.2⟩, ih⟩
    | _ => exact ih

theorem jpsNoWrite_of_noWriteK {jps : List (String × (List String × Block))} (h : jpsNoWriteK p x jps = false) :
    jpsNoWrite x jps = false := by
  cases e : jpsNoWrite x jps
  · rfl
  · rw [jpsNoWriteK_of e] at h; cases h

theorem jpsNoWrite_of_keepSrc : ∀ {jps : List (String × (List String × Block))},
    jpsKeepSrc x jps = true → jpsNoWrite x jps = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [jpsKeepSrc, jpsNoWrite, List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, jpsNoWrite_of_keepSrc (by simpa only [jpsKeepSrc] using h.2)⟩

theorem keepsSrc_noWrite (h : Stmt.keepsSrc y s = true) : Stmt.noWrite y s = true :=
  (Bool.and_eq_true _ _ ▸ h).1

/-- A join point's variables are its block's. -/
theorem jpsNames_block : ∀ (b : Block) {x : String}, x ∈ jpsNames (blockJps b) → x ∈ Block.names b
  | [], _, h => by simp [blockJps, jpsNames] at h
  | s :: ss, x, h => by
    have ih := jpsNames_block ss (x := x)
    cases s with
    | jp n ps body =>
      simp only [blockJps, List.filterMap_cons, jpsNames, List.flatMap_cons, List.mem_append] at h ih
      simp only [Block.names, Stmt.names, List.mem_append]
      rcases h with h | h
      · exact .inl (.inr h)
      · exact .inr (ih h)
    | _ =>
      simp only [blockJps, List.filterMap_cons] at h
      exact List.mem_append_right _ (ih h)

theorem viewSrc_names {r : Rhs} (h : r.viewSrc? = some z) : z ∈ Rhs.names r := by
  cases r with
  | call c =>
    simp only [Rhs.viewSrc?] at h
    split at h
    · split at h
      · rename_i y rest e
        cases h
        simp [Rhs.names, Call.names, e, Arg.names, Arg.var?]
      · cases h
    · cases h
  | _ => simp [Rhs.viewSrc?] at h


theorem viewSrcs_names {r : Rhs} (h : z ∈ Rhs.viewSrcs p r) : z ∈ Rhs.names r := by
  unfold Rhs.viewSrcs at h
  cases hs : r.viewSrc? with
  | some y =>
    rw [hs] at h
    simp only [List.mem_singleton] at h
    subst h; exact viewSrc_names hs
  | none =>
    rw [hs] at h
    cases r with
    | call c =>
      simp only at h
      split at h
      · simp at h
      · split at h
        · rename_i f _
          split at h
          · unfold Fn.fromVars at h
            obtain ⟨⟨q, a⟩, hm, he⟩ := List.mem_filterMap.1 h
            simp only at he
            split at he
            · split at he
              · rename_i k y
                cases he
                simp only [Rhs.names, Call.names, List.mem_append, List.mem_flatMap]
                exact .inr ⟨_, (List.of_mem_zip hm).2, by simp [Arg.names, Arg.var?]⟩
              · cases he
            · cases he
          · simp at h
        · simp at h
    | _ => simp at h

theorem letSrcs_names {r : Rhs} (h : z ∈ Rhs.letSrcs p ty r) : z ∈ Rhs.names r := by
  rcases List.mem_append.1 h with h | h
  · exact viewSrcs_names h
  · cases r with
    | atom a =>
      cases a with
      | var y =>
        simp only [Rhs.copySrcs] at h
        split at h
        · simp only [List.mem_singleton] at h; subst h; simp [Rhs.names, Atom.names]
        · simp at h
      | _ => simp [Rhs.copySrcs] at h
    | tuple as =>
      simp only [Rhs.copySrcs] at h
      repeat' split at h
      all_goals (try simp at h)
      rename_i i _ ha
      subst h
      simp only [Rhs.names, List.mem_flatMap]
      exact ⟨_, List.mem_of_getElem? ha, by simp [Atom.names]⟩
    | ctor n fs =>
      simp only [Rhs.copySrcs] at h
      split at h
      · cases e : someVar? n fs with
        | none => rw [e] at h; simp at h
        | some y =>
          rw [e] at h; simp only [Option.toList_some, List.mem_singleton] at h; subst h
          obtain ⟨-, rfl⟩ := someVar_some e
          simp [Rhs.names, Atom.names]
      · simp at h
    | _ => simp [Rhs.copySrcs] at h

theorem namesItems_get : ∀ (qs : List Pat) (i : Nat), qs[i]? = some q → Pat.names q ⊆ Pat.namesItems qs
  | [], _, h => by simp at h
  | _ :: _, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [Pat.namesItems]; exact List.subset_append_left _ _
  | _ :: qs, i + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [Pat.namesItems]; exact (namesItems_get qs i h).trans (List.subset_append_right _ _)

/-- A view a tuple pattern copies out, and the variable it copies it from, are names of the
`let` (#3806 item 2). -/
theorem unpackPair_names (h : (x, y) ∈ Pat.unpackPairs ty pat r) : x ∈ Pat.names pat ∧ y ∈ Rhs.names r := by
  obtain ⟨rfl, -⟩ := unpackPairs_mem h
  exact ⟨unpackPair_mem h, by simp [Rhs.names, Atom.names]⟩

theorem copyPairs_names {p : Prog} {r : Rhs} (h : z ∈ vnames (Rhs.copyPairs p r)) : z ∈ Rhs.names r := by
  obtain ⟨⟨w, x⟩, hxy, e⟩ := mem_vnames.1 h
  obtain ⟨c, f, hr, -, -, hw, hx⟩ := copyPairs_call hxy
  have hc : z ∈ Call.names c := by
    simp only [Call.names, List.mem_append, List.mem_flatMap]
    right
    rcases e with rfl | rfl
    · exact ⟨_, copyKeys_mem hw, by simp [Arg.names, Arg.var?]⟩
    · obtain ⟨k, hk⟩ := entSrcs_mem hx; exact ⟨_, hk, by simp [Arg.names, Arg.var?]⟩
  rcases hr with rfl | rfl | rfl <;> exact hc

/-- A variable a call passes by copy is one it writes. -/
theorem copyPairs_noWrite {p : Prog} {r : Rhs} (h : (w, x) ∈ Rhs.copyPairs p r) : Rhs.noWrite w r = false := by
  obtain ⟨c, f, hr, -, -, hw, -⟩ := copyPairs_call h
  have : c.noWrite w = false := by
    simp only [Call.noWrite, Bool.not_eq_false']
    exact List.elem_iff.2 (List.mem_flatMap.2 ⟨_, copyKeys_mem hw, by simp [Arg.writes, Arg.inoutVar?]⟩)
  rcases hr with rfl | rfl | rfl <;> exact this

mutual
/-- A view a statement makes, and what it views, are names of the statement. -/
theorem vlets_names_stmt : ∀ s : Stmt, ∀ z ∈ vnames (Stmt.vlets p s), z ∈ Stmt.names s
  | .let_ m pat t r, z, hz => by
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    rotate_left
    · simp only [Stmt.names, List.mem_append]; exact .inr (copyPairs_names hz)
    cases pat with
    | bind x =>
      simp only at hz
      obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxy
      simp only [Stmt.names, Pat.names, List.mem_append]
      rcases e with rfl | rfl
      · exact .inl (by simp)
      · exact .inr (letSrcs_names hy)
    | _ =>
      simp only at hz
      obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
      obtain ⟨h1, h2⟩ := unpackPair_names hxy
      simp only [Stmt.names, List.mem_append]
      rcases e with rfl | rfl
      · exact .inl h1
      · exact .inr h2
  | .if_ c t e, z, hz => by
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    simp only [Stmt.names, List.mem_append]
    rcases hz with hz | hz
    · exact .inl (.inr (vlets_names_block t z hz))
    · exact .inr (vlets_names_block e z hz)
  | .match_ a arms, z, hz => by
    simp only [Stmt.vlets] at hz
    simp only [Stmt.names, List.mem_append]; exact vlets_names_arms a arms z hz
  | .loop l b, z, hz => by simp only [Stmt.vlets] at hz; simp only [Stmt.names]; exact vlets_names_block b z hz
  | .jp k ps b, z, hz => by
    simp only [Stmt.vlets] at hz
    simp only [Stmt.names, List.mem_append]; exact .inr (vlets_names_block b z hz)
  | .par bs, z, hz => by simp only [Stmt.vlets] at hz; simp only [Stmt.names]; exact vlets_names_branches bs z hz
  | .assign pl r, z, hz => by
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    rotate_left
    · simp only [Stmt.names, List.mem_append]; exact .inr (copyPairs_names hz)
    split at hz
    · obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxy
      simp only [Stmt.names, Place.names, List.mem_append]
      rcases e with rfl | rfl
      · exact .inl (by simp)
      · exact .inr (letSrcs_names hy)
    · simp [vnames] at hz
  | .assert r, z, hz | .rhs r, z, hz => by
    simp only [Stmt.vlets] at hz; simp only [Stmt.names]; exact copyPairs_names hz
  | .break_ _ _, z, hz | .continue_ _, z, hz | .jump _ _, z, hz
  | .ret _, z, hz | .fail _, z, hz | .become _, z, hz
  | .unreachable, z, hz => by simp [Stmt.vlets, vnames] at hz

theorem vlets_names_block : ∀ b : Block, ∀ z ∈ vnames (Block.vlets p b), z ∈ Block.names b
  | [], z, hz => by simp [Block.vlets, vnames] at hz
  | s :: ss, z, hz => by
    simp only [Block.vlets, vnames_append, List.mem_append] at hz
    simp only [Block.names, List.mem_append]
    rcases hz with hz | hz
    · exact .inl (vlets_names_stmt s z hz)
    · exact .inr (vlets_names_block ss z hz)

theorem armLet_names {p : Prog} (h : p.armLet a q = some y) : y ∈ Atom.names a := by
  obtain ⟨rfl, -⟩ := armLet_some h
  simp [Atom.names]

theorem vlets_names_arms (a : Atom) : ∀ arms : List (Pat × Block), ∀ z ∈ vnames (Stmt.vletsArms p a arms),
    z ∈ Atom.names a ∨ z ∈ Stmt.namesArms arms
  | [], z, hz => by simp [Stmt.vletsArms, vnames] at hz
  | (q, b) :: rest, z, hz => by
    simp only [Stmt.vletsArms, vnames_append, List.mem_append] at hz
    simp only [Stmt.namesArms, List.mem_append]
    rcases hz with (hz | hz) | hz
    · cases h : p.armLet a q with
      | none => simp [h, vnames, Prog.armPairs] at hz
      | some y =>
        have hn := armLet_names h
        obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
        simp only [Prog.armPairs, h, List.mem_map] at hxy
        obtain ⟨x, hx, rfl⟩ := hxy
        rcases e with rfl | rfl
        · exact .inr (.inl (.inl hx))
        · exact .inl hn
    · exact .inr (.inl (.inr (vlets_names_block b z hz)))
    · exact (vlets_names_arms a rest z hz).imp id .inr

theorem vlets_names_branches : ∀ bs : List Block, ∀ z ∈ vnames (Stmt.vletsBranches p bs), z ∈ Stmt.namesBranches bs
  | [], z, hz => by simp [Stmt.vletsBranches, vnames] at hz
  | b :: bs, z, hz => by
    simp only [Stmt.vletsBranches, vnames_append, List.mem_append] at hz
    simp only [Stmt.namesBranches, List.mem_append]
    rcases hz with hz | hz
    · exact .inl (vlets_names_block b z hz)
    · exact .inr (vlets_names_branches bs z hz)
end

theorem any_mem_false {N C : List String} (h : ∀ u ∈ C, u ∉ N) : N.any (· ∈ C) = false := by
  simp only [List.any_eq_false, decide_eq_true_eq]; exact fun x hx hc => h x hc hx

theorem vcar_nil (h : ∀ u ∈ C, u ∉ Stmt.names s) : Stmt.vcar p C s = [] := by
  unfold Stmt.vcar
  split
  · refine List.eq_nil_iff_forall_not_mem.2 fun w hw => ?_
    obtain ⟨⟨k, u⟩, hm, rfl⟩ := List.mem_map.1 hw
    have hm' := List.mem_filter.1 hm
    exact h u (of_decide_eq_true hm'.2) (vlets_names_stmt s u (vsrcs_vnames (csum_copy_vprod hm'.1).2))
  · rw [any_mem_false fun u hu hm => h u hu (vlets_names_stmt s u (vsrcs_vnames hm))]; rfl

theorem branches_armStmt : Stmt.branches (armStmt q y) = false := rfl

theorem branches_false (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms) (h4 : ∀ bs, s ≠ .par bs)
    (h5 : ∀ l b, s ≠ .loop l b) : Stmt.branches s = false := by
  cases s <;> first | rfl | exact (h1 _ _ _ rfl).elim | exact (h2 _ _ rfl).elim | exact (h4 _ rfl).elim | exact (h5 _ _ rfl).elim

theorem mem_vnext (h : u ∈ Stmt.vnext p C s) : (u ∈ C ∧ u ∉ Stmt.rpk p s) ∨ u ∈ Stmt.vcar p C s := by
  simp only [Stmt.vnext, List.mem_append, List.mem_filter, Bool.not_eq_true'] at h
  refine h.imp_left fun h' => ⟨h'.1, fun hm => ?_⟩
  rw [List.contains_iff_mem.2 hm] at h'; cases h'.2

theorem vnext_sub (h : ∀ u ∈ C, u ∉ Stmt.names s) : ∀ u ∈ Stmt.vnext p C s, u ∈ C := fun u hu => by
  rcases mem_vnext hu with h' | h'
  · exact h'.1
  · rw [vcar_nil h] at h'; cases h'

theorem jkeeps_of_jks {jps : List (String × (List String × Block))} (h : jpsKeepSrc y jps = true) :
    ∀ (ss : Block) {C : List String}, Block.jkeeps p jps later C y ss = true
  | [], _ => rfl
  | _ :: ss, _ => by simp only [Block.jkeeps, h, Bool.or_true, Bool.true_and]; exact jkeeps_of_jks h ss

/-- Where no view of `C` is read after `ss` starts, the join points need keep nothing. -/
theorem jkeeps_of_disj {jps : List (String × (List String × Block))} :
    ∀ (ss : Block) {C : List String}, (∀ u ∈ C, u ∉ Block.names ss ++ (jpsNames jps ++ later)) →
      Block.jkeeps p jps later C y ss = true
  | [], _, _ => rfl
  | s :: ss, C, h => by
    have hs := vnext_sub (p := p) (s := s) fun u hu hm => h u hu (by
      simp only [Block.names, List.mem_append]; exact .inl (.inl hm))
    have h' : ∀ u ∈ Stmt.vnext p C s, u ∉ Block.names ss ++ (jpsNames jps ++ later) := fun u hu hm => by
      refine h u (hs u hu) ?_
      simp only [Block.names, List.mem_append] at hm ⊢
      rcases hm with hm | hm | hm
      · exact .inl (.inr hm)
      · exact .inr (.inl hm)
      · exact .inr (.inr hm)
    simp only [Block.jkeeps, Bool.and_eq_true]
    refine ⟨?_, jkeeps_of_disj ss h'⟩
    rw [any_mem_false fun u hu hm => h' u hu (by rwa [List.append_assoc] at hm)]
    simp

/-- A statement that is not an `if` or `match`: it keeps `y` as `Stmt.vleaf` says, or whole while a
view of `C` is read after it. -/
theorem vkeep_simple' (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms) :
    Stmt.vkeep p later C y s = if later.any (· ∈ C ++ Stmt.vcar p C s) then Stmt.declKeepsSrc y s else Stmt.vleaf p C y s := by
  cases s with
  | if_ a t e => exact (h1 a t e rfl).elim
  | match_ a arms => exact (h2 a arms rfl).elim
  | _ => simp only [Stmt.vkeep]

/-- A simple statement that declares no join point: one that runs (`Stmt.declKeepsSrc`). -/
theorem vkeep_simple (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h3 : ∀ k ps b, s ≠ .jp k ps b) :
    Stmt.vkeep p later C y s = if later.any (· ∈ C ++ Stmt.vcar p C s) then Stmt.keepsSrc y s else Stmt.vleaf p C y s := by
  rw [vkeep_simple' h1 h2]
  cases s with
  | jp k ps b => exact (h3 k ps b rfl).elim
  | _ => rfl

theorem declKeepsSrc_of_keepsSrc (h : Stmt.keepsSrc y s = true) : Stmt.declKeepsSrc y s = true := by
  cases s <;> first | rfl | exact h

theorem vleaf_of_keepsSrc (h : Stmt.keepsSrc y s = true) : Stmt.vleaf p C y s = true := by
  unfold Stmt.vleaf
  simp only [Bool.or_eq_true]; right
  cases s with
  | let_ m pat t r =>
    simp only [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove, Bool.and_eq_true] at h
    simp only [h.1.2, h.2, Bool.true_and, Bool.or_eq_true]; exact .inl h.1.1
  | assign pl r =>
    simp only [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove, Bool.and_eq_true] at h
    have hk : (Stmt.vlets p (.assign pl r)).any (fun x => x.1 == y && decide (x.2 ∈ C)) = false := by
      simp only [Stmt.vlets, List.any_append, Bool.or_eq_false_iff]
      refine ⟨?_, ?_⟩
      · split
        · simp only [List.any_map, List.any_eq_false, Function.comp, Bool.and_eq_true, beq_iff_eq, not_and]
          intro _ _ e; simp [e] at h
        · rfl
      · simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
        rintro ⟨w, x⟩ hm rfl
        rw [copyPairs_noWrite hm] at h; simp at h
    simp only [h.1.2, h.2, hk, Bool.and_self, Bool.not_false]
  | assert r => simpa only [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove] using h
  | rhs r => simpa only [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove] using h
  | jp => rfl
  | _ => exact h

theorem vleaf_of_declKeepsSrc (h : Stmt.declKeepsSrc y s = true) : Stmt.vleaf p C y s = true := by
  cases s with
  | jp => unfold Stmt.vleaf; simp only [Bool.or_eq_true]; exact .inr rfl
  | _ => exact vleaf_of_keepsSrc h

theorem vleaf_of_disj (h : ∀ u ∈ C, u ∉ Stmt.names s) : Stmt.vleaf p C y s = true := by
  unfold Stmt.vleaf; rw [any_mem_false h]; rfl

theorem vkeep_simple_of_keepsSrc (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h : Stmt.keepsSrc y s = true) : Stmt.vkeep p later C y s = true := by
  rw [vkeep_simple' h1 h2]; split
  · exact declKeepsSrc_of_keepsSrc h
  · exact vleaf_of_keepsSrc h

/-- An arm's block keeps `y` where its view `let`, if any, does and its body does from any views. -/
theorem vkeeps_armB {p : Prog} {L C : List String}
    (hl : ∀ z, p.armLet a q = some z →
      Stmt.vkeep p (Block.names b ++ L) C y (armStmt q z) = true)
    (hb : ∀ C', (∀ u ∈ C', u ∈ C ∨ ∃ z, p.armLet a q = some z ∧ z ∈ C ∧ u ∈ Pat.names q) →
      Block.vkeeps p L C' y b = true) :
    Block.vkeeps p L C y (p.armB a q b) = true := by
  unfold Prog.armB; split
  · rename_i z h
    simp only [Block.vkeeps, Bool.and_eq_true]
    refine ⟨hl z h, hb _ fun u hu => ?_⟩
    rcases mem_vnext hu with h' | h'
    · exact .inl h'.1
    · simp only [Stmt.vcar, branches_armStmt, Bool.false_eq_true, ↓reduceIte, armStmt_vlets h] at h'
      split at h'
      · rename_i hc
        obtain ⟨w, hw, hwc⟩ := List.any_eq_true.1 hc
        simp only [vsrcs, List.map_map, List.mem_map] at hw
        obtain ⟨x, -, rfl⟩ := hw
        simp only [vkeys, List.map_map, List.mem_map] at h'
        obtain ⟨x', hx', rfl⟩ := h'
        exact .inr ⟨z, h, by simpa using hwc, hx'⟩
      · cases h'
  · exact hb C fun u hu => .inl hu

theorem names_armB {p : Prog} (h : u ∈ Block.names (p.armB a q b)) :
    u ∈ Atom.names a ∨ u ∈ Pat.names q ∨ u ∈ Block.names b := by
  unfold Prog.armB at h; split at h
  · rename_i z hl
    have hn := armLet_names hl
    simp only [Block.names, armStmt_names, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | rfl) | h
    · exact .inr (.inl h)
    · exact .inl hn
    · exact .inr (.inr h)
  · exact .inr (.inr h)

theorem noWrite_armB {p : Prog} (hy : (Pat.names q).contains y = false) :
    Block.noWrite y (p.armB a q b) = Block.noWrite y b := by
  unfold Prog.armB; split
  · rename_i z hl
    have hy' : y ∉ Pat.names q := by simpa using hy
    simp [Block.noWrite, armStmt, Stmt.noWrite, Rhs.noWrite, hy']
  · rfl

theorem noMove_armB {p : Prog} : Block.noMove y (p.armB a q b) = Block.noMove y b := by
  unfold Prog.armB; split
  · simp [Block.noMove, armStmt, Stmt.noMove, Rhs.noMove]
  · rfl

theorem vkeep_simple_of_disj (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h : ∀ u ∈ C, u ∉ Stmt.names s ++ later) : Stmt.vkeep p later C y s = true := by
  rw [vkeep_simple' h1 h2, vcar_nil fun u hu hm => h u hu (List.mem_append_left _ hm), List.append_nil,
    any_mem_false fun u hu hm => h u hu (List.mem_append_right _ hm)]
  exact vleaf_of_disj fun u hu hm => h u hu (List.mem_append_left _ hm)

mutual
/-- A statement that writes and moves `y` nowhere keeps it. -/
theorem vkeep_of_keepsSrc : ∀ (s : Stmt) {later C : List String}, Stmt.noWrite y s = true → Stmt.noMove y s = true →
    Stmt.vkeep p later C y s = true
  | .if_ a t e, later, C, h, hm => by
    simp only [Stmt.noWrite, Stmt.noMove, Bool.and_eq_true] at h hm
    simp only [Stmt.vkeep, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨vkeeps_of_keepsSrc t h.1 hm.1, jkeeps_of_jks (jpsKeepSrc_block t h.1 hm.1) t⟩,
      ⟨vkeeps_of_keepsSrc e h.2 hm.2, jkeeps_of_jks (jpsKeepSrc_block e h.2 hm.2) e⟩⟩
  | .match_ a arms, later, C, h, hm => by
    simp only [Stmt.noWrite, Stmt.noMove] at h hm; simp only [Stmt.vkeep]; exact vkeepArms_of_keepsSrc a arms h hm
  | .let_ .., _, _, h, hm | .assign .., _, _, h, hm | .loop .., _, _, h, hm | .break_ .., _, _, h, hm
  | .continue_ .., _, _, h, hm | .jp .., _, _, h, hm | .jump .., _, _, h, hm | .ret .., _, _, h, hm
  | .fail .., _, _, h, hm | .become .., _, _, h, hm | .par .., _, _, h, hm | .assert .., _, _, h, hm
  | .unreachable, _, _, h, hm | .rhs .., _, _, h, hm =>
    vkeep_simple_of_keepsSrc (by intros; simp) (by intros; simp) (by simp only [Stmt.keepsSrc, h, hm, Bool.and_self])

theorem vkeeps_of_keepsSrc : ∀ (b : Block) {later C : List String}, Block.noWrite y b = true → Block.noMove y b = true →
    Block.vkeeps p later C y b = true
  | [], _, _, _, _ => rfl
  | t :: ts, later, C, h, hm => by
    simp only [Block.noWrite, Block.noMove, Bool.and_eq_true] at h hm
    simp only [Block.vkeeps, Bool.and_eq_true]
    exact ⟨vkeep_of_keepsSrc t h.1 hm.1, vkeeps_of_keepsSrc ts h.2 hm.2⟩

theorem vkeepArms_of_keepsSrc : ∀ (a : Atom) (arms : List (Pat × Block)) {later C : List String},
    Stmt.noWriteArms y arms = true → Stmt.noMoveArms y arms = true → Stmt.vkeepArms p later C y a arms = true
  | _, [], _, _, _, _ => rfl
  | a, (q, b) :: rest, later, C, h, hm => by
    simp only [Stmt.noWriteArms, Stmt.noMoveArms, Bool.and_eq_true] at h hm
    rw [vkeepArms_cons]
    simp only [Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨.inl h.1.1, vkeeps_armB (fun z hl => vkeep_simple_of_keepsSrc (by intros; simp [armStmt]) (by intros; simp [armStmt]) ?_)
      (fun _ _ => vkeeps_of_keepsSrc b h.1.2 hm.1), jkeeps_of_jks (jpsKeepSrc_block b h.1.2 hm.1) _⟩,
      vkeepArms_of_keepsSrc a rest h.2 hm.2⟩
    have hy' : y ∉ Pat.names q := by simpa using h.1.1
    simp [Stmt.keepsSrc, armStmt, Stmt.noWrite, Stmt.noMove, Rhs.noWrite, Rhs.noMove, hy']
end

theorem vkeepsB_of_keepsSrc (h : (Block.noWrite y b && Block.noMove y b) = true) : Block.vkeepsB p later C y b = true := by
  simp only [Bool.and_eq_true] at h
  simp only [Block.vkeepsB, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨vkeeps_of_keepsSrc b h.1 h.2, jkeeps_of_jks (jpsKeepSrc_block b h.1 h.2) b⟩

theorem jps_disj {b : Block} {C later : List String} (h : ∀ u ∈ C, u ∉ Block.names b ++ later) :
    ∀ u ∈ C, u ∉ Block.names b ++ (jpsNames (blockJps b) ++ later) := fun u hu hm => by
  simp only [List.mem_append] at hm
  rcases hm with hm | hm | hm
  · exact h u hu (List.mem_append_left _ hm)
  · exact h u hu (List.mem_append_left _ (jpsNames_block b hm))
  · exact h u hu (List.mem_append_right _ hm)

mutual
/-- A statement that names no view of `C`, after which none is read, keeps their source whatever it
writes. -/
theorem vkeep_of_disj : ∀ (s : Stmt) {later C : List String}, (∀ u ∈ C, u ∉ Stmt.names s ++ later) →
    Stmt.vkeep p later C y s = true
  | .if_ a t e, later, C, h => by
    have ht : ∀ u ∈ C, u ∉ Block.names t ++ later := fun u hu hm => h u hu (by
      simp only [Stmt.names, List.mem_append] at hm ⊢; rcases hm with hm | hm
      · exact .inl (.inl (.inr hm))
      · exact .inr hm)
    have he : ∀ u ∈ C, u ∉ Block.names e ++ later := fun u hu hm => h u hu (by
      simp only [Stmt.names, List.mem_append] at hm ⊢; rcases hm with hm | hm
      · exact .inl (.inr hm)
      · exact .inr hm)
    simp only [Stmt.vkeep, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    exact ⟨⟨vkeeps_of_disj t (jps_disj ht), jkeeps_of_disj t (jps_disj ht)⟩,
      ⟨vkeeps_of_disj e (jps_disj he), jkeeps_of_disj e (jps_disj he)⟩⟩
  | .match_ a arms, later, C, h => by
    simp only [Stmt.vkeep]
    exact vkeepArms_of_disj a arms fun u hu hm => h u hu (by simpa only [Stmt.names] using hm)
  | .let_ .., _, _, h | .assign .., _, _, h | .loop .., _, _, h | .break_ .., _, _, h | .continue_ .., _, _, h
  | .jp .., _, _, h | .jump .., _, _, h | .ret .., _, _, h | .fail .., _, _, h | .become .., _, _, h
  | .par .., _, _, h | .assert .., _, _, h | .unreachable, _, _, h | .rhs .., _, _, h =>
    vkeep_simple_of_disj (by intros; simp) (by intros; simp) h

theorem vkeeps_of_disj : ∀ (b : Block) {later C : List String}, (∀ u ∈ C, u ∉ Block.names b ++ later) →
    Block.vkeeps p later C y b = true
  | [], _, _, _ => rfl
  | t :: ts, later, C, h => by
    simp only [Block.vkeeps, Bool.and_eq_true]
    have hsub := vnext_sub (p := p) (s := t) fun u hu hm =>
      h u hu (by simp only [Block.names, List.mem_append]; exact .inl (.inl hm))
    refine ⟨vkeep_of_disj t fun u hu hm => h u hu ?_, vkeeps_of_disj ts fun u hu hm => h u (hsub u hu) ?_⟩
    · simp only [Block.names, List.mem_append] at hm ⊢
      rcases hm with hm | hm | hm
      · exact .inl (.inl hm)
      · exact .inl (.inr hm)
      · exact .inr hm
    · simp only [Block.names, List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · exact .inl (.inr hm)
      · exact .inr hm

theorem vkeepArms_of_disj : ∀ (a : Atom) (arms : List (Pat × Block)) {later C : List String},
    (∀ u ∈ C, u ∉ Atom.names a ++ Stmt.namesArms arms ++ later) → Stmt.vkeepArms p later C y a arms = true
  | _, [], _, _, _ => rfl
  | a, (q, b) :: rest, later, C, h => by
    have h' : ∀ u ∈ C, u ∉ Atom.names a ∧ u ∉ Pat.names q ∧ u ∉ Block.names b ∧ u ∉ later := fun u hu => by
      have := h u hu; simp only [Stmt.namesArms, List.mem_append, not_or] at this
      exact ⟨this.1.1, this.1.2.1.1, this.1.2.1.2, this.2⟩
    have hb : ∀ u ∈ C, u ∉ Block.names b ++ later := fun u hu hm => by
      have := h' u hu; rcases List.mem_append.1 hm with hm | hm
      · exact this.2.2.1 hm
      · exact this.2.2.2 hm
    have hB : ∀ u ∈ C, u ∉ Block.names (p.armB a q b) ++ later := fun u hu hm => by
      have := h' u hu
      rcases List.mem_append.1 hm with hm | hm
      · rcases names_armB hm with hm | hm | hm
        · exact this.1 hm
        · exact this.2.1 hm
        · exact this.2.2.1 hm
      · exact this.2.2.2 hm
    rw [vkeepArms_cons]
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨.inr (any_mem_false hb), vkeeps_armB (fun z hl => vkeep_simple_of_disj (by intros; simp [armStmt]) (by intros; simp [armStmt])
      fun u hu hm => ?_) (fun C' hC' => vkeeps_of_disj b (jps_disj fun u hu => ?_)),
      jkeeps_of_disj _ (by have := jps_disj hB; rwa [blockJps_armB] at this)⟩,
      vkeepArms_of_disj a rest fun u hu hm => ?_⟩
    · have hn := armLet_names hl
      have := h' u hu
      have hj := jps_disj hb u hu
      rw [List.mem_append, armStmt_names] at hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm hj
      rcases hm with (hm | rfl) | hm
      · exact this.2.1 hm
      · exact this.1 hn
      · exact hj hm
    · rcases hC' u hu with hu | ⟨z, hl, hz, -⟩
      · exact hb u hu
      · exact absurd (armLet_names hl) (h' z hz).1
    · apply h u hu; simp only [Stmt.namesArms, List.mem_append] at hm ⊢
      rcases hm with (hm | hm) | hm
      · exact .inl (.inl hm)
      · exact .inl (.inr (.inr hm))
      · exact .inr hm
end

theorem vkeepsB_of_disj (h : ∀ u ∈ C, u ∉ Block.names b ++ later) : Block.vkeepsB p later C y b = true := by
  simp only [Block.vkeepsB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  exact ⟨vkeeps_of_disj b (jps_disj h), jkeeps_of_disj b (jps_disj h)⟩

/-- A block that writes `y` only where `w` is no longer read keeps it for `w`. -/
theorem vkeepsB_of (h : w ∈ Block.names b ++ later → (Block.noWrite y b && Block.noMove y b) = true) :
    Block.vkeepsB p later [w] y b = true := by
  by_cases hw : w ∈ Block.names b ++ later
  · exact vkeepsB_of_keepsSrc (h hw)
  · exact vkeepsB_of_disj fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact hw

/-- A simple statement keeps `y` while a view of `C` is read after it. -/
theorem vkeep_live (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h3 : ∀ k ps b, s ≠ .jp k ps b)
    (h : Stmt.vkeep p later C y s = true) (hw : w ∈ C) (hl : w ∈ later) : Stmt.noWrite y s = true := by
  rw [vkeep_simple h1 h2 h3, if_pos (List.any_eq_true.2 ⟨w, hl, by simp [hw]⟩)] at h; exact keepsSrc_noWrite h

/-- A simple statement keeps `y` while a view it makes from a view of `C` is read after it
(`Stmt.vcar`): a call that copies a view of `C` into `w` carries the group to `w` (#3134). -/
theorem vkeep_carry (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h3 : ∀ k ps b, s ≠ .jp k ps b) (h4 : ∀ bs, s ≠ .par bs) (h5 : ∀ l b, s ≠ .loop l b)
    (h : Stmt.vkeep p later C y s = true) (hw' : w' ∈ C) (hs : w' ∈ vsrcs (Stmt.vlets p s))
    (hk : w ∈ vkeys (Stmt.vlets p s)) (hl : w ∈ later) : Stmt.noWrite y s = true := by
  have hc : Stmt.vcar p C s = vkeys (Stmt.vlets p s) := by
    unfold Stmt.vcar; rw [branches_false h1 h2 h4 h5, if_neg Bool.false_ne_true, if_pos (List.any_eq_true.2 ⟨w', hs, by simp [hw']⟩)]
  rw [vkeep_simple h1 h2 h3, if_pos (List.any_eq_true.2 ⟨w, hl, by simp [hc, hk]⟩)] at h
  exact keepsSrc_noWrite h

/-- A simple statement that names, or runs before a read of, a view of `C`: it writes and moves `y`
nowhere, or does as `Stmt.vleaf` allows. -/
theorem vkeep_names (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h3 : ∀ k ps b, s ≠ .jp k ps b)
    (h : Stmt.vkeep p later C y s = true) (hw : w ∈ C) (hl : w ∈ Stmt.names s ++ later) :
    Stmt.keepsSrc y s = true ∨ (Stmt.vleaf p C y s = true ∧ (Stmt.names s).any (· ∈ C) = true) := by
  rw [vkeep_simple h1 h2 h3] at h
  split at h
  · exact .inl h
  · rename_i hn
    rcases List.mem_append.1 hl with hl | hl
    · exact .inr ⟨h, List.any_eq_true.2 ⟨w, hl, by simp [hw]⟩⟩
    · exact (hn (List.any_eq_true.2 ⟨w, hl, by simp [hw]⟩)).elim

theorem vleaf_let (h : Stmt.vleaf p C y (.let_ m pat t r) = true)
    (ha : (Stmt.names (.let_ m pat t r)).any (· ∈ C) = true) :
    Rhs.noWrite y r = true ∧ ((Pat.names pat).contains y = false ∨
      (Rhs.letSrcs p t r).any (· ∈ C) = false ∧ (Pat.unpackPairs t pat r).any (·.2 ∈ C) = false) := by
  unfold Stmt.vleaf at h
  rw [ha] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.2⟩

theorem vleaf_assign (h : Stmt.vleaf p C y (.assign pl r) = true)
    (ha : (Stmt.names (.assign pl r)).any (· ∈ C) = true) : Rhs.noWrite y r = true := by
  unfold Stmt.vleaf at h
  rw [ha] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.1.1

theorem vleaf_assert (h : Stmt.vleaf p C y (.assert r) = true)
    (ha : (Stmt.names (.assert r)).any (· ∈ C) = true) : Rhs.noWrite y r = true := by
  unfold Stmt.vleaf at h
  rw [ha] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.1

theorem vleaf_rhs (h : Stmt.vleaf p C y (.rhs r) = true)
    (ha : (Stmt.names (.rhs r)).any (· ∈ C) = true) : Rhs.noWrite y r = true := by
  unfold Stmt.vleaf at h
  rw [ha] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.1

/-- A `let` binding `x` to a view of `z` keeps `x` for no view `z` of `C`: were `z` a view of `x`
still to be read, the `let` would point `x` at itself. -/
theorem vkeep_let_src (h : Stmt.vkeep p later C x (.let_ m pat t r) = true) (hz : z ∈ C)
    (hzs : z ∈ Rhs.letSrcs p t r) (hx : x ∈ Pat.names pat) : False := by
  have hnw : Stmt.noWrite x (.let_ m pat t r) = false := by
    simp [Stmt.noWrite, hx]
  have hzn : z ∈ Stmt.names (.let_ m pat t r) ++ later := by
    simp only [Stmt.names, List.mem_append]; exact .inl (.inr (letSrcs_names hzs))
  rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) h hz hzn with h' | ⟨h', ha⟩
  · rw [Stmt.keepsSrc, hnw] at h'; cases h'
  · rcases (vleaf_let h' ha).2 with h'' | h''
    · rw [List.contains_iff_mem.2 hx] at h''; cases h''
    · rw [List.any_eq_true.2 ⟨z, hzs, by simp [hz]⟩] at h''; cases h''.1

/-- A tuple pattern that takes apart `z` keeps `x` for no view `z` of `C`, as `vkeep_let_src`
(#3806 item 2). -/
theorem vkeep_unpack_src (h : Stmt.vkeep p later C x (.let_ m pat t r) = true) (hz : z ∈ C)
    (hu : (w, z) ∈ Pat.unpackPairs t pat r) (hx : x ∈ Pat.names pat) : False := by
  have hnw : Stmt.noWrite x (.let_ m pat t r) = false := by
    simp [Stmt.noWrite, hx]
  have hzn : z ∈ Stmt.names (.let_ m pat t r) ++ later := by
    simp only [Stmt.names, List.mem_append]; exact .inl (.inr (unpackPair_names hu).2)
  rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) h hz hzn with h' | ⟨h', ha⟩
  · rw [Stmt.keepsSrc, hnw] at h'; cases h'
  · rcases (vleaf_let h' ha).2 with h'' | h''
    · rw [List.contains_iff_mem.2 hx] at h''; cases h''
    · have := List.any_eq_false.1 h''.2 _ hu; simp [hz] at this

/-- An assignment that re-points `x` to a view of `z` keeps `x` for no view `z` of `C`, as
`vkeep_let_src` for a `let`. -/
theorem vkeep_assign_src (h : Stmt.vkeep p later C pl.root (.assign pl r) = true) (hz : z ∈ C)
    (hzs : z ∈ Rhs.letSrcs p (tyName "StrView") r) (hpl : pl.path.isEmpty = true) (hmv : p.mv pl.root = true) :
    False := by
  have hnw : Stmt.noWrite pl.root (.assign pl r) = false := by simp [Stmt.noWrite]
  have hzn : z ∈ Stmt.names (.assign pl r) ++ later := by
    simp only [Stmt.names, List.mem_append]; exact .inl (.inr (letSrcs_names hzs))
  rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) h hz hzn with h' | ⟨h', ha⟩
  · rw [Stmt.keepsSrc, hnw] at h'; cases h'
  · unfold Stmt.vleaf at h'
    rw [ha] at h'
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h'
    have h2 := h'.2
    simp only [Stmt.vlets, hpl, hmv, Bool.and_self, ite_true, List.any_append, Bool.or_eq_false_iff,
      List.any_map, List.any_eq_false] at h2
    exact h2.1 z hzs (by simp [hz])

theorem vleaf_loop (h : Stmt.vleaf p C y (.loop l b) = true) (ha : (Stmt.names (.loop l b)).any (· ∈ C) = true) :
    (Block.noWrite y b && Block.noMove y b) = true := by
  unfold Stmt.vleaf at h
  rw [ha] at h
  simpa only [Bool.not_true, Bool.false_or, Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove] using h

theorem vleaf_par (h : Stmt.vleaf p C y (.par bs) = true) (ha : (Stmt.names (.par bs)).any (· ∈ C) = true) :
    (Stmt.noWriteBranches y bs && Stmt.noMoveBranches y bs) = true := by
  unfold Stmt.vleaf at h
  rw [ha] at h
  simpa only [Bool.not_true, Bool.false_or, Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove] using h

theorem vkeep_if : Stmt.vkeep p later C y (.if_ a t e) = (Block.vkeepsB p later C y t && Block.vkeepsB p later C y e) := by
  simp only [Stmt.vkeep, Block.vkeepsB]

theorem vsrcOk_if : Stmt.vsrcOk p later (.if_ a t e) =
    (Block.vsrcOk p later (blockJps t) t && Block.vsrcOk p later (blockJps e) e) := by
  simp only [Stmt.vsrcOk]

/-- The check of a `match`, for one of its arms: the arm's pattern binds `y` only where no view of
`C` is read in the arm or after it. -/
theorem vkeepArms_mem : ∀ {arms : List (Pat × Block)}, (q, b) ∈ arms → Stmt.vkeepArms p later C y a arms = true →
    ((Pat.names q).contains y = false ∨ (Block.names b ++ later).any (· ∈ C) = false) ∧
      Block.vkeepsB p later C y (p.armB a q b) = true
  | [], h, _ => by cases h
  | (q', b') :: arms, h, hv => by
    rw [vkeepArms_cons] at hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
    rcases List.mem_cons.1 h with e | h
    · cases e
      refine ⟨hv.1.1, ?_⟩
      simp only [Block.vkeepsB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', blockJps_armB]
      exact hv.1.2
    · exact vkeepArms_mem h hv.2

theorem vsrcOkArms_mem : ∀ {arms : List (Pat × Block)}, (q, b) ∈ arms → Stmt.vsrcOkArms p later a arms = true →
    Block.vsrcOk p later (blockJps (p.armB a q b)) (p.armB a q b) = true
  | [], h, _ => by cases h
  | (q', b') :: arms, h, hv => by
    rw [vsrcOkArms_cons, Bool.and_eq_true] at hv
    rcases List.mem_cons.1 h with e | h
    · cases e; rw [blockJps_armB]; exact hv.1
    · exact vsrcOkArms_mem h hv.2

theorem vkeep_match : Stmt.vkeep p later C y (.match_ a arms) = Stmt.vkeepArms p later C y a arms := by
  simp only [Stmt.vkeep]

theorem vsrcOk_match : Stmt.vsrcOk p later (.match_ a arms) = Stmt.vsrcOkArms p later a arms := by
  simp only [Stmt.vsrcOk]

mutual
/-- Text that makes no views checks. -/
theorem vsrcOk_stmt_nil : ∀ (s : Stmt) {later : List String}, Stmt.vlets p s = [] → Stmt.vsrcOk p later s = true
  | .if_ a t e, later, h => by
    simp only [Stmt.vlets, List.append_eq_nil_iff] at h
    simp only [Stmt.vsrcOk, Bool.and_eq_true]
    exact ⟨vsrcOk_block_nil t h.1, vsrcOk_block_nil e h.2⟩
  | .match_ a arms, later, h => by
    simp only [Stmt.vlets] at h; simp only [Stmt.vsrcOk]; exact vsrcOk_arms_nil a arms h
  | .loop _ b, later, h => by simp only [Stmt.vlets] at h; simp only [Stmt.vsrcOk]; exact vsrcOk_block_nil b h
  | .par bs, later, h => by
    simp only [Stmt.vlets] at h; simp only [Stmt.vsrcOk]; exact vsrcOk_branches_nil bs h
  | .let_ .., _, _ | .assign .., _, _ | .break_ .., _, _ | .continue_ .., _, _
  | .jp .., _, _ | .jump .., _, _ | .ret .., _, _ | .fail .., _, _ | .become .., _, _
  | .assert .., _, _ | .unreachable, _, _ | .rhs .., _, _ => by simp only [Stmt.vsrcOk]

theorem vsrcOk_branches_nil : ∀ (bs : List Block) {later : List String},
    Stmt.vletsBranches p bs = [] → Stmt.vsrcOkBranches p later bs = true
  | [], _, _ => rfl
  | b :: bs, later, h => by
    simp only [Stmt.vletsBranches, List.append_eq_nil_iff] at h
    simp only [Stmt.vsrcOkBranches, h.1, vkeys, List.map_nil, List.all_nil, Bool.true_or, Bool.and_true,
      Bool.and_eq_true]
    exact ⟨vsrcOk_block_nil b h.1, vsrcOk_branches_nil bs h.2⟩

theorem vsrcOk_block_nil : ∀ (b : Block) {later : List String} {jps : List (String × (List String × Block))},
    Block.vlets p b = [] → Block.vsrcOk p later jps b = true
  | [], _, _, _ => rfl
  | s :: ss, later, jps, h => by
    simp only [Block.vlets, List.append_eq_nil_iff] at h
    simp only [Block.vsrcOk, vsum_made_nil h.1, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨vsrcOk_stmt_nil s h.1, vsrcOk_block_nil ss h.2⟩

theorem vsrcOk_arms_nil : ∀ (a : Atom) (arms : List (Pat × Block)) {later : List String},
    Stmt.vletsArms p a arms = [] → Stmt.vsrcOkArms p later a arms = true
  | _, [], _, _ => rfl
  | a, (q, b) :: rest, later, h => by
    simp only [Stmt.vletsArms, List.append_eq_nil_iff] at h
    rw [vsrcOkArms_cons]
    have hb : p.armB a q b = b := by
      unfold Prog.armB; split
      · rename_i z hl; simp [Prog.armPairs, hl, (armLet_some hl).2.2.2.1] at h
      · rfl
    rw [hb, Bool.and_eq_true]
    exact ⟨vsrcOk_block_nil b h.1.2, vsrcOk_arms_nil a rest h.2⟩
end


/-! The variables a loop body binds: none of them is kept by the body (`Stmt.noWriteK` reads a
`let`, a join point parameter or an arm pattern as a write), and renaming renames them (#3035). -/


mutual
theorem binds_ren_stmt : ∀ s : Stmt, (Stmt.binds (Stmt.ren p ρ s)).map Prod.fst = (Stmt.binds s).map (rn p ρ ∘ Prod.fst)
  | .let_ m q t r => by
    cases q <;> simp [Stmt.ren, Pat.ren, Stmt.binds, names_ren_pat, names_ren_fields, names_ren_items, Pat.names,
      Function.comp_def]
  | .if_ c t e => by simp only [Stmt.ren, Stmt.binds, List.map_append, binds_ren_block t, binds_ren_block e]
  | .match_ a arms => by simp only [Stmt.ren, Stmt.binds]; exact binds_ren_arms arms
  | .loop l b => by simp only [Stmt.ren, Stmt.binds]; exact binds_ren_block b
  | .jp k ps b => by
    simp only [Stmt.ren, Stmt.binds, List.map_append, List.map_map, binds_ren_block b]; rfl
  | .par bs => by simp only [Stmt.ren, Stmt.binds]; exact binds_ren_branches bs
  | .assign .. | .break_ .. | .continue_ _ | .jump .. | .ret _ | .fail _ | .become _ | .assert _
  | .unreachable | .rhs _ => rfl

theorem binds_ren_block : ∀ b : Block, (Block.binds (Block.ren p ρ b)).map Prod.fst = (Block.binds b).map (rn p ρ ∘ Prod.fst)
  | [] => rfl
  | s :: ss => by simp only [Block.ren, Block.binds, List.map_append, binds_ren_stmt s, binds_ren_block ss]

theorem binds_ren_arms : ∀ arms : List (Pat × Block),
    (Stmt.bindsArms (Stmt.renArms p ρ arms)).map Prod.fst = (Stmt.bindsArms arms).map (rn p ρ ∘ Prod.fst)
  | [] => rfl
  | (q, b) :: rest => by
    simp only [Stmt.renArms, Stmt.bindsArms, List.map_append, binds_ren_block b, binds_ren_arms rest, List.map_map,
      names_ren_pat]; rfl

theorem binds_ren_branches : ∀ bs : List Block,
    (Stmt.bindsBranches (Stmt.renBranches p ρ bs)).map Prod.fst = (Stmt.bindsBranches bs).map (rn p ρ ∘ Prod.fst)
  | [] => rfl
  | b :: bs => by simp only [Stmt.renBranches, Stmt.bindsBranches, List.map_append, binds_ren_block b, binds_ren_branches bs]
end

theorem locals_ren (b : Block) : Block.locals (Block.ren p ρ b) = (Block.locals b).map (rn p ρ) := by
  simp only [Block.locals, binds_ren_block, List.map_map]

mutual
theorem binds_noWrite_stmt : ∀ s : Stmt, Stmt.noWrite x s = true → x ∉ (Stmt.binds s).map Prod.fst
  | .let_ m q t r, h => by
    simp only [Stmt.noWrite, Bool.and_eq_true] at h
    cases q <;> simp_all [Stmt.binds, Pat.names]
  | .if_ c t e, h => by
    simp only [Stmt.noWrite, Bool.and_eq_true] at h
    simp only [Stmt.binds, List.map_append, List.mem_append, not_or]
    exact ⟨binds_noWrite_block t h.1, binds_noWrite_block e h.2⟩
  | .match_ a arms, h => by simp only [Stmt.noWrite] at h; simp only [Stmt.binds]; exact binds_noWrite_arms arms h
  | .loop l b, h => by simp only [Stmt.noWrite] at h; simp only [Stmt.binds]; exact binds_noWrite_block b h
  | .jp k ps b, h => by
    simp only [Stmt.noWrite, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Stmt.binds, List.map_append, List.map_map, List.mem_append, not_or, List.mem_map, Function.comp_def,
      not_exists, not_and]
    exact ⟨fun q hq e => h.1 q hq e, by simpa only [List.mem_map, not_exists, not_and] using binds_noWrite_block b h.2⟩
  | .par bs, h => by simp only [Stmt.noWrite] at h; simp only [Stmt.binds]; exact binds_noWrite_branches bs h
  | .assign .., _ | .break_ .., _ | .continue_ _, _ | .jump .., _ | .ret _, _ | .fail _, _ | .become _, _
  | .assert _, _ | .unreachable, _ | .rhs _, _ => by simp [Stmt.binds]

theorem binds_noWrite_block : ∀ b : Block, Block.noWrite x b = true → x ∉ (Block.binds b).map Prod.fst
  | [], _ => by simp [Block.binds]
  | s :: ss, h => by
    simp only [Block.noWrite, Bool.and_eq_true] at h
    simp only [Block.binds, List.map_append, List.mem_append, not_or]
    exact ⟨binds_noWrite_stmt s h.1, binds_noWrite_block ss h.2⟩

theorem binds_noWrite_arms : ∀ arms : List (Pat × Block), Stmt.noWriteArms x arms = true → x ∉ (Stmt.bindsArms arms).map Prod.fst
  | [], _ => by simp [Stmt.bindsArms]
  | (q, b) :: rest, h => by
    simp only [Stmt.noWriteArms, Bool.and_eq_true] at h
    simp only [Stmt.bindsArms, List.map_append, List.mem_append, not_or, List.map_map, Function.comp_def, List.map_id']
    exact ⟨⟨by simpa using h.1.1, binds_noWrite_block b h.1.2⟩, binds_noWrite_arms rest h.2⟩

theorem binds_noWrite_branches : ∀ bs : List Block, Stmt.noWriteBranches x bs = true → x ∉ (Stmt.bindsBranches bs).map Prod.fst
  | [], _ => by simp [Stmt.bindsBranches]
  | b :: bs, h => by
    simp only [Stmt.noWriteBranches, Bool.and_eq_true] at h
    simp only [Stmt.bindsBranches, List.map_append, List.mem_append, not_or]
    exact ⟨binds_noWrite_block b h.1, binds_noWrite_branches bs h.2⟩
end

mutual
theorem binds_noWriteK_stmt : ∀ s : Stmt, Stmt.noWriteK p x s = true → x ∉ (Stmt.binds s).map Prod.fst
  | .if_ c t e, h => by
    simp only [Stmt.noWriteK, Bool.and_eq_true] at h
    simp only [Stmt.binds, List.map_append, List.mem_append, not_or]
    exact ⟨binds_noWriteK_block t h.1, binds_noWriteK_block e h.2⟩
  | .match_ a arms, h => by simp only [Stmt.noWriteK] at h; simp only [Stmt.binds]; exact binds_noWriteK_arms arms h
  | .loop l b, h => by simp only [Stmt.noWriteK] at h; simp only [Stmt.binds]; exact binds_noWriteK_block b h
  | .jp k ps b, h => by
    simp only [Stmt.noWriteK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Stmt.binds, List.map_append, List.map_map, List.mem_append, not_or, List.mem_map, Function.comp_def,
      not_exists, not_and]
    exact ⟨fun q hq e => h.1 q hq e, by simpa only [List.mem_map, not_exists, not_and] using binds_noWriteK_block b h.2⟩
  | .assign .., _ => by simp [Stmt.binds]
  | .par bs, h => by simp only [Stmt.noWriteK] at h; simp only [Stmt.binds]; exact binds_noWriteK_branches bs h
  | .let_ m q t r, h => by
    simp only [Stmt.noWriteK, Bool.and_eq_true] at h
    cases q <;> simp_all [Stmt.binds, Pat.names]
  | .assert _, _ | .rhs _, _ | .become _, _ => by simp [Stmt.binds]
  | .break_ .., h | .continue_ _, h | .jump .., h | .ret _, h | .fail _, h
  | .unreachable, h => binds_noWrite_stmt _ (by simpa only [Stmt.noWriteK] using h)

theorem binds_noWriteK_block : ∀ b : Block, Block.noWriteK p x b = true → x ∉ (Block.binds b).map Prod.fst
  | [], _ => by simp [Block.binds]
  | s :: ss, h => by
    simp only [Block.noWriteK, Bool.and_eq_true] at h
    simp only [Block.binds, List.map_append, List.mem_append, not_or]
    exact ⟨binds_noWriteK_stmt s h.1, binds_noWriteK_block ss h.2⟩

theorem binds_noWriteK_arms : ∀ arms : List (Pat × Block), Stmt.noWriteKArms p x arms = true →
    x ∉ (Stmt.bindsArms arms).map Prod.fst
  | [], _ => by simp [Stmt.bindsArms]
  | (q, b) :: rest, h => by
    simp only [Stmt.noWriteKArms, Bool.and_eq_true] at h
    simp only [Stmt.bindsArms, List.map_append, List.mem_append, not_or, List.map_map, Function.comp_def, List.map_id']
    exact ⟨⟨by simpa using h.1.1, binds_noWriteK_block b h.1.2⟩, binds_noWriteK_arms rest h.2⟩

theorem binds_noWriteK_branches : ∀ bs : List Block, Stmt.noWriteKBranches p x bs = true →
    x ∉ (Stmt.bindsBranches bs).map Prod.fst
  | [], _ => by simp [Stmt.bindsBranches]
  | b :: bs, h => by
    simp only [Stmt.noWriteKBranches, Bool.and_eq_true] at h
    simp only [Stmt.bindsBranches, List.map_append, List.mem_append, not_or]
    exact ⟨binds_noWriteK_block b h.1, binds_noWriteK_branches bs h.2⟩
end

/-- A `par` block whose branches make no views passes `Stmt.parKeys`. -/
theorem parKeys_of_nil : ∀ {bs : List Block}, Stmt.vletsBranches p bs = [] → Stmt.parKeys p bs = true
  | [], _ => rfl
  | b :: bs, h => by
    simp only [Stmt.vletsBranches, List.append_eq_nil_iff] at h
    simp only [Stmt.parKeys, Block.jpsKeep, vletsOut_nil h.1, h.1, vkeys, List.map_nil, List.all_nil, Bool.and_true,
      Bool.true_and]
    exact parKeys_of_nil h.2

/-- A body keeps none of the variables it binds. -/
theorem noWriteK_locals (h : x ∈ Block.locals b) : Block.noWriteK p x b = false := by
  cases e : Block.noWriteK p x b
  · rfl
  · exact (binds_noWriteK_block b e h).elim

/-! ## The order of a renamed text (`Stmt.vsum`, #3134)

A renamed text leaves its entries in the order the text does, where the renaming keeps its views
apart (`vsum_ren_stmt`). -/

section Ren

variable {p : Prog} {ρ : String → String}

def jpsRen (p : Prog) (ρ : String → String) (jps : List (String × (List String × Block))) :
    List (String × (List String × Block)) :=
  jps.map fun j => (j.1, (j.2.1.map (rn p ρ), Block.ren p ρ j.2.2))

theorem blockJps_ren : ∀ b : Block, blockJps (Block.ren p ρ b) = jpsRen p ρ (blockJps b)
  | [] => by simp [Block.ren, blockJps, jpsRen]
  | s :: ss => by
    have ih := blockJps_ren ss
    simp only [blockJps, jpsRen] at ih ⊢
    simp only [Block.ren, List.filterMap_cons, ih]
    cases s <;> simp [Stmt.ren, Function.comp_def]

theorem jpsVlets_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) :
    ∀ jps : List (String × (List String × Block)),
    jpsVlets p (jpsRen p ρ jps) ⊆ (jpsVlets p jps).map (rn2 p ρ)
  | [] => List.nil_subset _
  | j :: jps => by
    have ih := jpsVlets_ren hρ jps
    simp only [jpsVlets, jpsRen, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    exact append_sub (vlets_ren_block hρ _) ih

theorem jpsEmpty_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) (h : (jpsVlets p (blockJps b)).isEmpty = true) :
    (jpsVlets p (blockJps (Block.ren p ρ b))).isEmpty = true := by
  rw [blockJps_ren]
  have := jpsVlets_ren hρ (blockJps b)
  rw [List.isEmpty_iff] at h ⊢; rw [h] at this; exact List.subset_nil.1 this

mutual
theorem exits_ren_stmt : ∀ s : Stmt, Stmt.exits l c (Stmt.ren p ρ s) = Stmt.exits l c s
  | .if_ _ t e => by simp only [Stmt.ren, Stmt.exits, exits_ren_block t, exits_ren_block e]
  | .match_ _ arms => by simp only [Stmt.ren, Stmt.exits, exits_ren_arms arms]
  | .loop _ b => by simp only [Stmt.ren, Stmt.exits, exits_ren_block b]
  | .jp _ _ b => by simp only [Stmt.ren, Stmt.exits, exits_ren_block b]
  | .par bs => by simp only [Stmt.ren, Stmt.exits, exits_ren_branches bs]
  | .let_ .. | .assign .. | .break_ .. | .continue_ _ | .jump .. | .ret _ | .fail _ | .become _ | .assert _
  | .unreachable | .rhs _ => rfl

theorem exits_ren_block : ∀ b : Block, Block.exits l c (Block.ren p ρ b) = Block.exits l c b
  | [] => rfl
  | s :: ss => by simp only [Block.ren, Block.exits, exits_ren_stmt s, exits_ren_block ss]

theorem exits_ren_arms : ∀ arms : List (Pat × Block), Stmt.exitsArms l c (Stmt.renArms p ρ arms) = Stmt.exitsArms l c arms
  | [] => rfl
  | (_, b) :: rest => by simp only [Stmt.renArms, Stmt.exitsArms, exits_ren_block b, exits_ren_arms rest]

theorem exits_ren_branches : ∀ bs : List Block, Stmt.exitsBranches l c (Stmt.renBranches p ρ bs) = Stmt.exitsBranches l c bs
  | [] => rfl
  | b :: bs => by simp only [Stmt.renBranches, Stmt.exitsBranches, exits_ren_block b, exits_ren_branches bs]
end

theorem endsLeaving_ren : ∀ b : Block, Block.endsLeaving (Block.ren p ρ b) = Block.endsLeaving b
  | [] => rfl
  | [s] => by cases s <;> rfl
  | _ :: s2 :: ss => by simp only [Block.ren, Block.endsLeaving]; exact endsLeaving_ren (s2 :: ss)

theorem once_ren (l : String) (b : Block) : Block.once l (Block.ren p ρ b) = Block.once l b := by
  simp only [Block.once, exits_ren_block, endsLeaving_ren]

theorem vsum_map_mono {a b : VSum} (h : a.Le b) : (a.map (rn2 p ρ)).Le (b.map (rn2 p ρ)) :=
  ⟨List.map_subset _ h.1, List.map_subset _ h.2⟩

theorem vsum_union_map {a a' b b' : VSum} (h1 : a'.Le (a.map (rn2 p ρ))) (h2 : b'.Le (b.map (rn2 p ρ))) :
    (a'.union b').Le ((a.union b).map (rn2 p ρ)) := by
  refine VSum.union_le_raw.trans (VSum.Le.trans ?_ (vsum_map_mono VSum.raw_le_union))
  simp only [VSum.Le, VSum.map, List.map_append]; exact ⟨append_sub h1.1 h2.1, append_sub h1.2 h2.2⟩

/-- Every name of `a` is a variable, not a nullary variant. -/
def VNamed (p : Prog) (a : VSum) : Prop := ∀ xy, xy ∈ a.made ∨ xy ∈ a.copy → p.nul xy.1 = false ∧ p.nul xy.2 = false

theorem vcomp_map (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y)
    {C R : List (String × String)} (hC : ∀ xy ∈ C, p.nul xy.2 = false) (hR : ∀ xy ∈ R, p.nul xy.1 = false) :
    vcomp (C.map (rn2 p ρ)) (R.map (rn2 p ρ)) ⊆ (vcomp C R).map (rn2 p ρ) := by
  rintro ⟨k, u⟩ h
  obtain ⟨m, h1, h2⟩ := mem_vcomp.1 h
  obtain ⟨⟨k0, m0⟩, hk0, e1⟩ := List.mem_map.1 h1
  obtain ⟨⟨m1, u1⟩, hm1, e2⟩ := List.mem_map.1 h2
  simp only [rn2, Prod.mk.injEq] at e1 e2
  have : m0 = m1 := hI _ _ (hC _ hk0) (hR _ hm1) (e1.2.trans e2.1.symm)
  subst this
  exact List.mem_map.2 ⟨(k0, u1), mem_vcomp.2 ⟨m0, hk0, hm1⟩, by simp [rn2, e1.1, e2.2]⟩

/-- A renaming that keeps the names of `a` and `b` apart renames a run of `a` then `b`. -/
theorem vsum_seq_map (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y)
    {a a' b b' : VSum} (ha : VNamed p a) (hb : VNamed p b)
    (h1 : a'.Le (a.map (rn2 p ρ))) (h2 : b'.Le (b.map (rn2 p ρ))) : (a'.seq b').Le ((a.seq b).map (rn2 p ρ)) := by
  refine VSum.seq_le_raw.trans (VSum.Le.trans ?_ (vsum_map_mono VSum.raw_le_seq))
  simp only [VSum.Le, VSum.map, List.map_append]
  refine ⟨append_sub (append_sub h1.1 h2.1) ((vcomp_mono h2.2 h1.1).trans (vcomp_map hI ?_ ?_)),
    append_sub (append_sub h1.2 h2.2) ((vcomp_mono h2.2 h1.2).trans (vcomp_map hI ?_ ?_))⟩
  · exact fun xy h => (hb xy (.inr h)).2
  · exact fun xy h => (ha xy (.inl h)).1
  · exact fun xy h => (hb xy (.inr h)).2
  · exact fun xy h => (ha xy (.inr h)).1

theorem vsum_prod_map {L L' : List (String × String)} {Ms Ms' : List String}
    (hL : L' ⊆ L.map (rn2 p ρ)) (hM : Ms' ⊆ Ms.map (rn p ρ)) :
    (VSum.prod L' Ms').Le ((VSum.prod L Ms).map (rn2 p ρ)) := by
  constructor
  · rintro ⟨k, u⟩ h
    obtain ⟨hk, hu⟩ := mem_vprod.1 h
    have hk' := vkeys_mono hL hk; rw [vkeys_map] at hk'
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk'
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 (hM hu)
    exact List.mem_map.2 ⟨(k0, u0), mem_vprod.2 ⟨hk0, hu0⟩, rfl⟩
  · rintro ⟨k, u⟩ h
    obtain ⟨hk, hu⟩ := mem_vprod.1 h
    have hk' := vkeys_mono hL hk; rw [vkeys_map] at hk'
    have hu' := vsrcs_mono hL hu; rw [vsrcs_map] at hu'
    obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hk'
    obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 hu'
    exact List.mem_map.2 ⟨(k0, u0), mem_vprod.2 ⟨hk0, hu0⟩, rfl⟩

theorem vnamed_stmt (hs : ∀ z ∈ vnames (Stmt.vlets p s), p.nul z = false) : VNamed p (Stmt.vsum p s) := by
  intro xy h
  rcases h with h | h
  · have := mem_vprod.1 ((vsum_le_stmt s).1 h)
    exact ⟨hs _ (vkeys_vnames this.1), hs _ (vsrcs_vnames (vmade_srcs_stmt s this.2))⟩
  · have := mem_vprod.1 ((vsum_le_stmt s).2 h)
    exact ⟨hs _ (vkeys_vnames this.1), hs _ (vsrcs_vnames this.2)⟩

theorem vnamed_block (hs : ∀ z ∈ vnames (Block.vlets p b), p.nul z = false) : VNamed p (Block.vsum p b) := by
  intro xy h
  rcases h with h | h
  · have := mem_vprod.1 ((vsum_le_block b).1 h)
    exact ⟨hs _ (vkeys_vnames this.1), hs _ (vsrcs_vnames (vmade_srcs_block b this.2))⟩
  · have := mem_vprod.1 ((vsum_le_block b).2 h)
    exact ⟨hs _ (vkeys_vnames this.1), hs _ (vsrcs_vnames this.2)⟩

theorem vsumB_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hb : (Block.vsum p (Block.ren p ρ b)).Le ((Block.vsum p b).map (rn2 p ρ))) :
    (Block.vsumB p (Block.ren p ρ b)).Le ((Block.vsumB p b).map (rn2 p ρ)) := by
  by_cases h : (jpsVlets p (blockJps b)).isEmpty = true
  · have e1 : Block.vsumB p b = Block.vsum p b := by simp only [Block.vsumB, h, ↓reduceIte]
    have e2 : Block.vsumB p (Block.ren p ρ b) = Block.vsum p (Block.ren p ρ b) := by
      simp only [Block.vsumB, jpsEmpty_ren hρ h, ↓reduceIte]
    rw [e1, e2]; exact hb
  · have e1 : Block.vsumB p b = VSum.prod (Block.vlets p b) (Block.vmade p b) := by
      simp only [Block.vsumB, h, Bool.false_eq_true, ↓reduceIte]
    rw [e1]; exact (vsumB_le _).trans (vsum_prod_map (vlets_ren_block hρ b) (vmade_ren_block hρ b))

theorem vlets_letS (h : p.armLet a q = some y) (_ : Block) :
    Stmt.vlets p (armStmt q y) = (Pat.names q).map (·, y) := armStmt_vlets h

theorem vmade_letS (h : p.armLet a q = some y) (_ : Block) :
    Stmt.vmade p (armStmt q y) = [] := armStmt_vmade h

theorem vsumB_armB_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) (a : Atom) (q : Pat) (b : Block)
    (hb : (Block.vsum p (Block.ren p ρ b)).Le ((Block.vsum p b).map (rn2 p ρ)))
    (hs : ∀ z ∈ vnames (Block.vlets p (p.armB a q b)), p.nul z = false) :
    (Block.vsumB p (p.armB (Atom.ren p ρ a) (Pat.ren p ρ q) (Block.ren p ρ b))).Le
      ((Block.vsumB p (p.armB a q b)).map (rn2 p ρ)) := by
  have hl := armLet_ren (p := p) (ρ := ρ) a q
  by_cases hj : (jpsVlets p (blockJps b)).isEmpty = true
  · have e1 : Block.vsumB p (p.armB a q b) = Block.vsum p (p.armB a q b) := by
      simp only [Block.vsumB, blockJps_armB, hj, ↓reduceIte]
    have e2 : Block.vsumB p (p.armB (Atom.ren p ρ a) (Pat.ren p ρ q) (Block.ren p ρ b)) =
        Block.vsum p (p.armB (Atom.ren p ρ a) (Pat.ren p ρ q) (Block.ren p ρ b)) := by
      simp only [Block.vsumB, blockJps_armB, jpsEmpty_ren hρ hj, ↓reduceIte]
    rw [e1, e2]
    cases h : p.armLet a q with
    | none =>
      simp only [Prog.armPairs, h] at hl
      have h' : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) = none := by
        cases h'' : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) with
        | none => rfl
        | some _ => simp [h'', (armLet_some h'').2.2.2.1] at hl
      simp only [Prog.armB, h, h']; exact hb
    | some y =>
      have hsb : p.armB a q b = armStmt q y :: b := by
        simp [Prog.armB, h]
      rw [hsb] at hs
      simp only [Block.vlets, vnames_append, List.mem_append] at hs
      cases h' : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) with
      | none =>
        simp only [Prog.armB, h, h', Block.vsum]
        exact hb.trans (vsum_map_mono VSum.le_seq_r)
      | some y' =>
        simp only [Prog.armPairs, h, h'] at hl
        simp only [Prog.armB, h, h', Block.vsum]
        refine vsum_seq_map hI (vnamed_stmt fun z hz => hs z (.inl hz)) (vnamed_block fun z hz => hs z (.inr hz)) ?_ hb
        show (VSum.prod (Stmt.vlets p (armStmt (Pat.ren p ρ q) y')) (Stmt.vmade p (armStmt (Pat.ren p ρ q) y'))).Le
          ((VSum.prod (Stmt.vlets p (armStmt q y)) (Stmt.vmade p (armStmt q y))).map _)
        refine vsum_prod_map ?_ ?_
        · rw [vlets_letS h b, vlets_letS h' (Block.ren p ρ b)]; exact hl
        · rw [vmade_letS h' (Block.ren p ρ b)]; exact List.nil_subset _
  · have e1 : Block.vsumB p (p.armB a q b) = VSum.prod (Block.vlets p (p.armB a q b)) (Block.vmade p (p.armB a q b)) := by
      simp only [Block.vsumB, blockJps_armB, hj, Bool.false_eq_true, ↓reduceIte]
    rw [e1]
    refine (vsumB_le _).trans (vsum_prod_map ?_ ?_)
    · rw [vlets_armB, vlets_armB, List.map_append]; exact append_sub hl (vlets_ren_block hρ b)
    · rw [vmade_armB, vmade_armB]; exact vmade_ren_block hρ b

theorem vsumArms_ren_cons (a : Atom) (q : Pat) (b : Block) (rest : List (Pat × Block)) :
    Stmt.vsumArms p (Atom.ren p ρ a) (Stmt.renArms p ρ ((q, b) :: rest)) =
      (Block.vsumB p (p.armB (Atom.ren p ρ a) (Pat.ren p ρ q) (Block.ren p ρ b))).union
        (Stmt.vsumArms p (Atom.ren p ρ a) (Stmt.renArms p ρ rest)) := by
  simp only [Stmt.renArms]; exact vsumArms_cons _ _ _ _

mutual
/-- A renaming that keeps a statement's views apart renames the order it makes its entries in. -/
theorem vsum_ren_stmt (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) :
    ∀ s : Stmt, (∀ z ∈ vnames (Stmt.vlets p s), p.nul z = false) →
      (Stmt.vsum p (Stmt.ren p ρ s)).Le ((Stmt.vsum p s).map (rn2 p ρ))
  | .if_ c t e, hs => by
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hs
    show ((Block.vsumB p (Block.ren p ρ t)).union (Block.vsumB p (Block.ren p ρ e))).Le
      (((Block.vsumB p t).union (Block.vsumB p e)).map (rn2 p ρ))
    exact vsum_union_map (vsumB_ren hρ (vsum_ren_block hρ hI t fun z hz => hs z (.inl hz)))
      (vsumB_ren hρ (vsum_ren_block hρ hI e fun z hz => hs z (.inr hz)))
  | .match_ a arms, hs => by
    show (Stmt.vsumArms p (Atom.ren p ρ a) (Stmt.renArms p ρ arms)).Le ((Stmt.vsumArms p a arms).map (rn2 p ρ))
    exact vsum_ren_arms hρ hI a arms hs
  | .loop l b, hs => by
    by_cases hc : (Block.once l b && (jpsVlets p (blockJps b)).isEmpty) = true
    · have e1 : Stmt.vsum p (.loop l b) = Block.vsum p b := by simp only [Stmt.vsum, hc, ↓reduceIte]
      have hc' : (Block.once l (Block.ren p ρ b) && (jpsVlets p (blockJps (Block.ren p ρ b))).isEmpty) = true := by
        simp only [Bool.and_eq_true] at hc ⊢; exact ⟨by rw [once_ren]; exact hc.1, jpsEmpty_ren hρ hc.2⟩
      have e2 : Stmt.vsum p (Stmt.ren p ρ (.loop l b)) = Block.vsum p (Block.ren p ρ b) := by
        simp only [Stmt.ren, Stmt.vsum, hc', ↓reduceIte]
      rw [e1, e2]; exact vsum_ren_block hρ hI b hs
    · have e1 : Stmt.vsum p (.loop l b) = VSum.prod (Block.vlets p b) (Block.vmade p b) := by
        simp only [Stmt.vsum, hc, Bool.false_eq_true, ↓reduceIte]
      rw [e1]; exact (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ (.loop l b)) (vmade_ren_stmt hρ (.loop l b)))
  | .jp _ _ _, _ => VSum.nil_le _
  | .let_ m pat t r, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.let_ m pat t r)))
  | .assign pl r, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.assign pl r)))
  | .par bs, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.par bs)))
  | .assert r, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.assert r)))
  | .rhs r, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.rhs r)))
  | .break_ l v, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.break_ l v)))
  | .continue_ l, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.continue_ l)))
  | .jump k as, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.jump k as)))
  | .ret a, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.ret a)))
  | .fail a, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.fail a)))
  | .become c, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ (.become c)))
  | .unreachable, _ => (vsum_le_stmt _).trans (vsum_prod_map (vlets_ren_stmt hρ _) (vmade_ren_stmt hρ .unreachable))

theorem vsum_ren_block (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) :
    ∀ b : Block, (∀ z ∈ vnames (Block.vlets p b), p.nul z = false) →
      (Block.vsum p (Block.ren p ρ b)).Le ((Block.vsum p b).map (rn2 p ρ))
  | [], _ => VSum.nil_le _
  | s :: ss, hs => by
    simp only [Block.vlets, vnames_append, List.mem_append] at hs
    show ((Stmt.vsum p (Stmt.ren p ρ s)).seq (Block.vsum p (Block.ren p ρ ss))).Le
      (((Stmt.vsum p s).seq (Block.vsum p ss)).map (rn2 p ρ))
    exact vsum_seq_map hI (vnamed_stmt fun z hz => hs z (.inl hz)) (vnamed_block fun z hz => hs z (.inr hz))
      (vsum_ren_stmt hρ hI s fun z hz => hs z (.inl hz)) (vsum_ren_block hρ hI ss fun z hz => hs z (.inr hz))

theorem vsum_ren_arms (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) (a : Atom) :
    ∀ arms : List (Pat × Block), (∀ z ∈ vnames (Stmt.vletsArms p a arms), p.nul z = false) →
      (Stmt.vsumArms p (Atom.ren p ρ a) (Stmt.renArms p ρ arms)).Le ((Stmt.vsumArms p a arms).map (rn2 p ρ))
  | [], _ => VSum.nil_le _
  | (q, b) :: rest, hs => by
    simp only [Stmt.vletsArms, vnames_append, List.mem_append] at hs
    rw [vsumArms_ren_cons, vsumArms_cons]
    refine vsum_union_map (vsumB_armB_ren hρ hI a q b (vsum_ren_block hρ hI b fun z hz => hs z (.inl (.inr hz)))
      fun z hz => ?_) (vsum_ren_arms hρ hI a rest fun z hz => hs z (.inr hz))
    rw [vlets_armB, vnames_append, List.mem_append] at hz
    exact hs z (.inl hz)
end

/-! The same for the runs that end normally or with a `jump` (`Stmt.csum`, #3854). -/

/-- `C` renamed. -/
def cren (p : Prog) (ρ : String → String) (C : CSum) : CSum := ⟨C.kill.map (rn p ρ), C.copy.map (rn2 p ρ)⟩

theorem cren_mono {a b : CSum} (h : a.Le b) : (cren p ρ a).Le (cren p ρ b) :=
  ⟨List.map_subset _ h.1, List.map_subset _ h.2⟩

theorem cren_any {S S' : VSum} (h : S'.Le (S.map (rn2 p ρ))) : (CSum.any S').Le (cren p ρ (CSum.any S)) :=
  ⟨fun _ h' => by simp [cren, CSum.any] at h', h.2⟩

/-- A renaming renames runs of one or more. -/
theorem cren_star {a a' : CSum} (h : a'.Le (cren p ρ a)) : a'.star.Le (cren p ρ a.star) := by
  refine ⟨h.1, fun ⟨k, u⟩ hx => ?_⟩
  obtain ⟨hk, hu⟩ := mem_vprod.1 hx
  obtain ⟨⟨k1, u1⟩, h1, rfl⟩ := List.mem_map.1 (mem_eraseDups.1 hk)
  obtain ⟨⟨k2, u2⟩, h2, rfl⟩ := List.mem_map.1 (mem_eraseDups.1 hu)
  obtain ⟨⟨k3, u3⟩, h3, e3⟩ := List.mem_map.1 (h.2 h1)
  obtain ⟨⟨k4, u4⟩, h4, e4⟩ := List.mem_map.1 (h.2 h2)
  simp only [rn2, Prod.mk.injEq] at e3 e4
  exact List.mem_map.2 ⟨(k3, u4), mem_vprod.2 ⟨mem_eraseDups.2 (List.mem_map.2 ⟨_, h3, rfl⟩),
    mem_eraseDups.2 (List.mem_map.2 ⟨_, h4, rfl⟩)⟩,
    by simp [rn2, e3.1, e4.2]⟩

theorem cren_union {a a' b b' : CSum} (h1 : a'.Le (cren p ρ a)) (h2 : b'.Le (cren p ρ b)) :
    (a'.union b').Le (cren p ρ (a.union b)) := by
  refine ⟨fun x hx => ?_, CSum.union_copy (h1.2.trans (List.map_subset _ CSum.le_union_l.2))
    (h2.2.trans (List.map_subset _ CSum.le_union_r.2))⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hza, hzb⟩ := List.mem_filter.1 hz
  exact List.mem_filter.2 ⟨h1.1 (List.mem_map_of_mem hza), decide_eq_true (h2.1 (List.mem_map_of_mem (of_decide_eq_true hzb)))⟩

theorem cren_seq (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) {a a' b b' : CSum}
    (ha : ∀ xy ∈ a.copy, p.nul xy.1 = false) (hb : ∀ xy ∈ b.copy, p.nul xy.2 = false)
    (h1 : a'.Le (cren p ρ a)) (h2 : b'.Le (cren p ρ b)) : (a'.seq b').Le (cren p ρ (a.seq b)) := by
  refine ⟨fun x hx => ?_, fun xy hxy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    refine mem_eraseDups.2 ?_
    rcases List.mem_append.1 (mem_eraseDups.1 hz) with hz | hz
    · exact List.mem_append_left _ (h1.1 (List.mem_map_of_mem hz))
    · exact List.mem_append_right _ (h2.1 (List.mem_map_of_mem hz))
  · have hk : ∀ {C : CSum} {C' : CSum}, C'.Le (cren p ρ C) → ∀ z, z ∈ C.kill → rn p ρ z ∈ C'.kill :=
      fun h z hz => h.1 (List.mem_map_of_mem hz)
    refine List.mem_map.2 ?_
    rcases List.mem_append.1 (mem_eraseDups.1 hxy) with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨h, hn⟩ := List.mem_filter.1 h
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (h1.2 h)
        refine ⟨u, mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.2 ⟨hu, ?_⟩))), rfl⟩
        exact decide_eq_true fun hk' => of_decide_eq_true hn (hk h2 _ hk')
      · obtain ⟨h, hn⟩ := List.mem_filter.1 h
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (h2.2 h)
        refine ⟨u, mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.2 ⟨hu, ?_⟩))), rfl⟩
        exact decide_eq_true fun hk' => of_decide_eq_true hn (hk h1 _ hk')
    · obtain ⟨u, hu, e⟩ := List.mem_map.1 ((vcomp_mono h2.2 h1.2).trans (vcomp_map hI hb ha) h)
      exact ⟨u, mem_eraseDups.2 (List.mem_append_right _ hu), e⟩

theorem le_seq_any {S : VSum} {b : CSum} : b.Le ((CSum.any S).seq b) :=
  ⟨fun _ h => by simpa [CSum.seq, CSum.any, mem_eraseDups] using h,
    fun _ h => mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.2 ⟨h, by simp [CSum.any]⟩)))⟩

theorem calls_ren' (r : Rhs) : (Rhs.ren p ρ r).calls = r.calls := by cases r <;> rfl

theorem mayJumpR_ren (s : Stmt) : Stmt.mayJumpR (Stmt.ren p ρ s) = Stmt.mayJumpR s := by
  cases s <;> simp [Stmt.ren, Stmt.mayJumpR, Stmt.mayJump, calls_ren']

theorem blockMayJumpR_ren : ∀ b : Block, Block.mayJumpR (Block.ren p ρ b) = Block.mayJumpR b
  | [] => rfl
  | s :: ss => by
    simp only [Block.ren, Block.mayJumpR, List.any_cons, mayJumpR_ren]
    rw [show (Block.ren p ρ ss).any Stmt.mayJumpR = ss.any Stmt.mayJumpR from blockMayJumpR_ren ss]

theorem kill_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) (pl : Place) (r : Rhs) :
    (Stmt.kill p (.assign pl r)).map (rn p ρ) ⊆ Stmt.kill p (Stmt.ren p ρ (.assign pl r)) := by
  simp only [Stmt.ren, Stmt.kill, Place.ren, List.isEmpty_map, hρ, letSrcs_ren]
  split <;> simp

/-- A statement's copies name only its variables. -/
theorem csum_named (hs : ∀ z ∈ vnames (Stmt.vlets p s), p.nul z = false) :
    ∀ xy ∈ (Stmt.csum p s).copy, p.nul xy.1 = false ∧ p.nul xy.2 = false :=
  fun xy h => vnamed_stmt hs xy (.inr (csum_le_stmt s h))

theorem csumB_named (hs : ∀ z ∈ vnames (Block.vlets p b), p.nul z = false) :
    ∀ xy ∈ (Block.csum p b).copy, p.nul xy.1 = false ∧ p.nul xy.2 = false :=
  fun xy h => vnamed_block hs xy (.inr (csum_le_block b h))

/-- A block whose join points make views: its runs are as any run. -/
theorem cren_jps (h : Block.csumB p b = CSum.any (Block.vsumB p b))
    (hv : (Block.vsumB p b').Le ((Block.vsumB p b).map (rn2 p ρ))) : (Block.csumB p b').Le (cren p ρ (Block.csumB p b)) :=
  ⟨by rw [h]; exact List.nil_subset _, by rw [h]; exact (csumB_le b').trans hv.2⟩

theorem csumB_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hb : (Block.csum p (Block.ren p ρ b)).Le (cren p ρ (Block.csum p b)))
    (hv : (Block.vsum p (Block.ren p ρ b)).Le ((Block.vsum p b).map (rn2 p ρ))) :
    (Block.csumB p (Block.ren p ρ b)).Le (cren p ρ (Block.csumB p b)) := by
  by_cases h : (jpsVlets p (blockJps b)).isEmpty = true
  · simp only [Block.csumB, h, jpsEmpty_ren hρ h, ↓reduceIte]; exact hb
  · exact cren_jps (by simp only [Block.csumB, Block.vsumB, h, Bool.false_eq_true, ↓reduceIte]) (vsumB_ren hρ hv)

theorem csumB_armB_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) (a : Atom) (q : Pat) (b : Block)
    (hb : (Block.csum p (Block.ren p ρ b)).Le (cren p ρ (Block.csum p b)))
    (hv : (Block.vsum p (Block.ren p ρ b)).Le ((Block.vsum p b).map (rn2 p ρ)))
    (hs : ∀ z ∈ vnames (Block.vlets p (p.armB a q b)), p.nul z = false) :
    (Block.csumB p (p.armB (Atom.ren p ρ a) (Pat.ren p ρ q) (Block.ren p ρ b))).Le
      (cren p ρ (Block.csumB p (p.armB a q b))) := by
  have hl := armLet_ren (p := p) (ρ := ρ) a q
  by_cases hj : (jpsVlets p (blockJps b)).isEmpty = true
  · simp only [Block.csumB, blockJps_armB, hj, jpsEmpty_ren hρ hj, ↓reduceIte]
    cases h : p.armLet a q with
    | none =>
      simp only [Prog.armPairs, h] at hl
      have h' : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) = none := by
        cases h'' : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) with
        | none => rfl
        | some _ => simp [h'', (armLet_some h'').2.2.2.1] at hl
      simp only [Prog.armB, h, h']; exact hb
    | some y =>
      have hsb : p.armB a q b = armStmt q y :: b := by simp [Prog.armB, h]
      rw [hsb] at hs
      simp only [Block.vlets, vnames_append, List.mem_append] at hs
      have e1 : Block.csum p (armStmt q y :: b) = (CSum.any (Stmt.vsum p (armStmt q y))).seq (Block.csum p b) := by
        simp [Block.csum, Stmt.csum, Stmt.mayJumpR, Rhs.calls, armStmt]
      cases h' : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) with
      | none =>
        simp only [Prog.armB, h, h']; rw [e1]; exact hb.trans (cren_mono le_seq_any)
      | some y' =>
        simp only [Prog.armPairs, h, h'] at hl
        simp only [Prog.armB, h, h']
        have e2 : Block.csum p (armStmt (Pat.ren p ρ q) y' :: Block.ren p ρ b) =
            (CSum.any (Stmt.vsum p (armStmt (Pat.ren p ρ q) y'))).seq (Block.csum p (Block.ren p ρ b)) := by
          simp [Block.csum, Stmt.csum, Stmt.mayJumpR, Rhs.calls, armStmt]
        rw [e1, e2]
        refine cren_seq hI (fun xy h => (csum_named (s := armStmt q y) (fun z hz => hs z (.inl hz)) xy h).1)
          (fun xy h => (csumB_named (fun z hz => hs z (.inr hz)) xy h).2) (cren_any ?_) hb
        show (VSum.prod (Stmt.vlets p (armStmt (Pat.ren p ρ q) y')) (Stmt.vmade p (armStmt (Pat.ren p ρ q) y'))).Le
          ((VSum.prod (Stmt.vlets p (armStmt q y)) (Stmt.vmade p (armStmt q y))).map _)
        refine vsum_prod_map ?_ ?_
        · rw [vlets_letS h b, vlets_letS h' (Block.ren p ρ b)]; exact hl
        · rw [vmade_letS h' (Block.ren p ρ b)]; exact List.nil_subset _
  · refine cren_jps ?_ (vsumB_armB_ren hρ hI a q b hv hs)
    simp only [Block.csumB, Block.vsumB, blockJps_armB, hj, Bool.false_eq_true, ↓reduceIte]

theorem csumArms_ren_cons (a : Atom) (q : Pat) (b : Block) (rest : List (Pat × Block)) :
    Stmt.csumArms p (Atom.ren p ρ a) (Stmt.renArms p ρ ((q, b) :: rest)) =
      if rest.isEmpty then Block.csumB p (p.armB (Atom.ren p ρ a) (Pat.ren p ρ q) (Block.ren p ρ b))
      else (Block.csumB p (p.armB (Atom.ren p ρ a) (Pat.ren p ρ q) (Block.ren p ρ b))).union
        (Stmt.csumArms p (Atom.ren p ρ a) (Stmt.renArms p ρ rest)) := by
  simp only [Stmt.renArms]; rw [csumArms_cons]; cases rest <;> rfl

mutual
/-- A renaming that keeps a statement's views apart renames what its runs that end normally or with
a `jump` re-point and copy. -/
theorem csum_ren_stmt (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) :
    ∀ s : Stmt, (∀ z ∈ vnames (Stmt.vlets p s), p.nul z = false) →
      (Stmt.csum p (Stmt.ren p ρ s)).Le (cren p ρ (Stmt.csum p s))
  | .if_ c t e, hs => by
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hs
    show ((Block.csumB p (Block.ren p ρ t)).union (Block.csumB p (Block.ren p ρ e))).Le
      (cren p ρ ((Block.csumB p t).union (Block.csumB p e)))
    exact cren_union
      (csumB_ren hρ (csum_ren_block hρ hI t fun z hz => hs z (.inl hz)) (vsum_ren_block hρ hI t fun z hz => hs z (.inl hz)))
      (csumB_ren hρ (csum_ren_block hρ hI e fun z hz => hs z (.inr hz)) (vsum_ren_block hρ hI e fun z hz => hs z (.inr hz)))
  | .match_ a arms, hs => csum_ren_arms hρ hI a arms hs
  | .assign pl r, hs => ⟨kill_ren hρ pl r, (vsum_ren_stmt hρ hI (.assign pl r) hs).2⟩
  | .loop l b, hs => by
    by_cases hk : ((jpsVlets p (blockJps b)).isEmpty && !Block.once l b) = true
    · have hk' : ((jpsVlets p (blockJps (Block.ren p ρ b))).isEmpty && !Block.once l (Block.ren p ρ b)) = true := by
        simp only [Bool.and_eq_true] at hk ⊢; exact ⟨jpsEmpty_ren hρ hk.1, by rw [once_ren]; exact hk.2⟩
      have e1 : Stmt.csum p (.loop l b) = (Block.csum p b).star := by simp only [Stmt.csum, hk, ↓reduceIte]
      have e2 : Stmt.csum p (Stmt.ren p ρ (.loop l b)) = (Block.csum p (Block.ren p ρ b)).star := by
        simp only [Stmt.ren, Stmt.csum, hk', ↓reduceIte]
      rw [e1, e2]; exact cren_star (csum_ren_block hρ hI b hs)
    · have e1 : Stmt.csum p (.loop l b) = CSum.any (Stmt.vsum p (.loop l b)) := by
        simp only [Stmt.csum, hk, Bool.false_eq_true, ↓reduceIte]
      rw [e1]
      exact ⟨fun _ h' => by simp [cren, CSum.any] at h', (csum_le_stmt _).trans (vsum_ren_stmt hρ hI (.loop l b) hs).2⟩
  | .jp k ps b, hs => cren_any (vsum_ren_stmt hρ hI (.jp k ps b) hs)
  | .let_ m pat t r, hs => cren_any (vsum_ren_stmt hρ hI (.let_ m pat t r) hs)
  | .par bs, hs => csum_ren_par hρ hI bs hs
  | .assert r, hs => cren_any (vsum_ren_stmt hρ hI (.assert r) hs)
  | .rhs r, hs => cren_any (vsum_ren_stmt hρ hI (.rhs r) hs)
  | .break_ l v, hs => cren_any (vsum_ren_stmt hρ hI (.break_ l v) hs)
  | .continue_ l, hs => cren_any (vsum_ren_stmt hρ hI (.continue_ l) hs)
  | .jump k as, hs => cren_any (vsum_ren_stmt hρ hI (.jump k as) hs)
  | .ret a, hs => cren_any (vsum_ren_stmt hρ hI (.ret a) hs)
  | .fail a, hs => cren_any (vsum_ren_stmt hρ hI (.fail a) hs)
  | .become c, hs => cren_any (vsum_ren_stmt hρ hI (.become c) hs)
  | .unreachable, hs => cren_any (vsum_ren_stmt hρ hI .unreachable hs)

theorem csum_ren_block (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) :
    ∀ b : Block, (∀ z ∈ vnames (Block.vlets p b), p.nul z = false) →
      (Block.csum p (Block.ren p ρ b)).Le (cren p ρ (Block.csum p b))
  | [], _ => CSum.Le.refl _
  | s :: ss, hs => by
    simp only [Block.vlets, vnames_append, List.mem_append] at hs
    have h1 := csum_ren_stmt hρ hI s fun z hz => hs z (.inl hz)
    have h2 := cren_seq hI (fun xy h => (csum_named (fun z hz => hs z (.inl hz)) xy h).1)
      (fun xy h => (csumB_named (fun z hz => hs z (.inr hz)) xy h).2) h1
      (csum_ren_block hρ hI ss fun z hz => hs z (.inr hz))
    simp only [Block.ren, Block.csum, mayJumpR_ren]; split
    · exact cren_union h1 h2
    · exact h2

theorem csum_ren_arms (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) (a : Atom) :
    ∀ arms : List (Pat × Block), (∀ z ∈ vnames (Stmt.vletsArms p a arms), p.nul z = false) →
      (Stmt.csumArms p (Atom.ren p ρ a) (Stmt.renArms p ρ arms)).Le (cren p ρ (Stmt.csumArms p a arms))
  | [], _ => CSum.Le.refl _
  | (q, b) :: rest, hs => by
    simp only [Stmt.vletsArms, vnames_append, List.mem_append] at hs
    have hb := csumB_armB_ren hρ hI a q b (csum_ren_block hρ hI b fun z hz => hs z (.inl (.inr hz)))
      (vsum_ren_block hρ hI b fun z hz => hs z (.inl (.inr hz))) fun z hz => by
        rw [vlets_armB, vnames_append, List.mem_append] at hz
        exact hs z (.inl hz)
    rw [csumArms_ren_cons, csumArms_cons]
    by_cases hr : rest.isEmpty = true <;> simp only [hr, ↓reduceIte, Bool.false_eq_true]
    · exact hb
    · exact cren_union hb (csum_ren_arms hρ hI a rest fun z hz => hs z (.inr hz))

theorem csum_ren_par (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x)
    (hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y) :
    ∀ bs : List Block, (∀ z ∈ vnames (Stmt.vletsBranches p bs), p.nul z = false) →
      (Stmt.csumPar p (Stmt.renBranches p ρ bs)).Le (cren p ρ (Stmt.csumPar p bs))
  | [], _ => CSum.Le.refl _
  | b :: bs, hs => by
    simp only [Stmt.vletsBranches, vnames_append, List.mem_append] at hs
    simp only [Stmt.renBranches]
    rw [csumPar_cons, csumPar_cons, blockMayJumpR_ren]
    have h1 := csumB_ren hρ (csum_ren_block hρ hI b fun z hz => hs z (.inl hz))
      (vsum_ren_block hρ hI b fun z hz => hs z (.inl hz))
    have h2 := cren_seq hI (fun xy h => hs _ (.inl (vkeys_vnames (csumB_vprod h).1)))
      (fun xy h => hs _ (.inr (vsrcs_vnames (csumPar_vprod h).2))) h1
      (csum_ren_par hρ hI bs fun z hz => hs z (.inr hz))
    split
    · exact cren_union h1 h2
    · exact h2
end

end Ren

/-! ## Fewer names still to be read (#3806 item 6)

`Block.vkeeps` and `Block.vsrcOk` read `later` only at the views they follow: the views of a group
and the views the text makes. A check that passes where some of those are still to be read passes
where fewer are. A join point body is checked with every view it makes still to be read
(`Block.jpOk`), which covers any `later` its `jump`s give it. -/

theorem any_anti {M L L' D : List String} (h : (M ++ L').any (· ∈ D) = true) (hL : ∀ x ∈ D, x ∈ L' → x ∈ L) :
    (M ++ L).any (· ∈ D) = true := by
  obtain ⟨x, hx, hd⟩ := List.any_eq_true.1 h
  refine List.any_eq_true.2 ⟨x, ?_, hd⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (hL x (of_decide_eq_true hd) hx)

theorem any_anti' {L L' D : List String} (h : L'.any (· ∈ D) = true) (hL : ∀ x ∈ D, x ∈ L' → x ∈ L) :
    L.any (· ∈ D) = true := by
  simpa using any_anti (M := []) (by simpa using h) hL

theorem orAny_anti {M L L' C : List String} {k : Bool} (h : (!(M ++ L).any (· ∈ C) || k) = true)
    (hL : ∀ x ∈ C, x ∈ L' → x ∈ L) : (!(M ++ L').any (· ∈ C) || k) = true := by
  cases e : (M ++ L').any (· ∈ C)
  · rfl
  · simp only [any_anti e hL, Bool.not_true, Bool.false_or] at h; simp [h]

theorem orContains_anti {M L L' : List String} {k : Bool} (h : (!(M ++ L).contains x || k) = true)
    (hL : x ∈ L' → x ∈ L) : (!(M ++ L').contains x || k) = true := by
  cases e : (M ++ L').contains x
  · rfl
  · have hm := List.contains_iff_mem.1 e
    have : (M ++ L).contains x = true := List.contains_iff_mem.2 (by
      rcases List.mem_append.1 hm with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (hL hm))
    simp only [this, Bool.not_true, Bool.false_or] at h; simp [h]

theorem ite_anti {c c' a b : Bool} (h : (if c = true then a else b) = true) (hc : c' = true → c = true)
    (hab : a = true → b = true) : (if c' = true then a else b) = true := by
  by_cases h' : c' = true
  · rw [if_pos h']; rw [if_pos (hc h')] at h; exact h
  · rw [if_neg h']
    by_cases h'' : c = true
    · rw [if_pos h''] at h; exact hab h
    · rw [if_neg h''] at h; exact h

theorem pre_anti {V M L L' : List String} (hL : ∀ x ∈ V, x ∈ L' → x ∈ L) : ∀ x ∈ V, x ∈ M ++ L' → x ∈ M ++ L :=
  fun x hx hm => by
    rcases List.mem_append.1 hm with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (hL x hx hm)

theorem sub_anti {V V' L L' : List String} (hs : ∀ x ∈ V', x ∈ V) (hL : ∀ x ∈ V, x ∈ L' → x ∈ L) :
    ∀ x ∈ V', x ∈ L' → x ∈ L := fun x hx => hL x (hs x hx)

theorem vcar_sub : Stmt.vcar p C s ⊆ vkeys (Stmt.vlets p s) := by
  unfold Stmt.vcar; split
  · intro w hw
    obtain ⟨⟨k, u⟩, hm, rfl⟩ := List.mem_map.1 hw
    exact (csum_copy_vprod (List.mem_filter.1 hm).1).1
  · split
    · exact List.Subset.refl _
    · exact List.nil_subset _

theorem mem_vkeys_app {l l' : List (String × String)} : x ∈ vkeys (l ++ l') ↔ x ∈ vkeys l ∨ x ∈ vkeys l' := by
  simp only [vkeys, List.map_append, List.mem_append]

theorem jkeeps_anti {jps : List (String × (List String × Block))} : ∀ (ss : Block) {L L' C : List String},
    Block.jkeeps p jps L C y ss = true → (∀ x ∈ C ++ vkeys (Block.vlets p ss), x ∈ L' → x ∈ L) →
    Block.jkeeps p jps L' C y ss = true
  | [], _, _, _, _, _ => rfl
  | s :: ss, L, L', C, h, hL => by
    have hn : ∀ x ∈ Stmt.vnext p C s ++ vkeys (Block.vlets p ss), x ∈ L' → x ∈ L := sub_anti (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · rcases mem_vnext hx with hx | hx
        · exact List.mem_append_left _ hx.1
        · exact List.mem_append_right _ (by simp only [Block.vlets, mem_vkeys_app]; exact .inl (vcar_sub hx))
      · exact List.mem_append_right _ (by simp only [Block.vlets, mem_vkeys_app]; exact .inr hx)) hL
    simp only [Block.jkeeps, Bool.and_eq_true] at h ⊢
    refine ⟨?_, jkeeps_anti ss h.2 hn⟩
    have h1 := h.1
    cases hm : Stmt.mayJump s
    · simp
    · simp only [hm, Bool.not_true, Bool.false_or] at h1 ⊢
      exact orAny_anti h1 fun x hx => hn x (List.mem_append_left _ hx)

mutual
theorem vkeep_anti : ∀ (s : Stmt) {L L' C : List String}, Stmt.vkeep p L C y s = true →
    (∀ x ∈ C ++ vkeys (Stmt.vlets p s), x ∈ L' → x ∈ L) → Stmt.vkeep p L' C y s = true
  | .if_ a t e, L, L', C, h, hL => by
    have hC : ∀ x ∈ C, x ∈ L' → x ∈ L := sub_anti (fun x hx => List.mem_append_left _ hx) hL
    have ht : ∀ x ∈ C ++ vkeys (Block.vlets p t), x ∈ L' → x ∈ L := sub_anti (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (by simp only [Stmt.vlets, mem_vkeys_app]; exact .inl hx)) hL
    have he : ∀ x ∈ C ++ vkeys (Block.vlets p e), x ∈ L' → x ∈ L := sub_anti (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (by simp only [Stmt.vlets, mem_vkeys_app]; exact .inr hx)) hL
    simp only [Stmt.vkeep, Bool.and_eq_true] at h ⊢
    exact ⟨⟨vkeeps_anti t h.1.1 (pre_anti ht), jkeeps_anti t h.1.2 ht⟩, ⟨vkeeps_anti e h.2.1 (pre_anti he), jkeeps_anti e h.2.2 he⟩⟩
  | .match_ a arms, L, L', C, h, hL => by
    simp only [Stmt.vkeep] at h ⊢
    exact vkeepArms_anti a arms h (by simpa only [Stmt.vlets] using hL)
  | .let_ .., L, L', C, h, hL | .assign .., L, L', C, h, hL | .loop .., L, L', C, h, hL
  | .break_ .., L, L', C, h, hL | .continue_ .., L, L', C, h, hL | .jp .., L, L', C, h, hL
  | .jump .., L, L', C, h, hL | .ret .., L, L', C, h, hL | .fail .., L, L', C, h, hL
  | .become .., L, L', C, h, hL | .par .., L, L', C, h, hL | .assert .., L, L', C, h, hL
  | .unreachable, L, L', C, h, hL | .rhs .., L, L', C, h, hL => by
    rw [vkeep_simple' (by intros; simp) (by intros; simp)] at h ⊢
    exact ite_anti h (fun hc => any_anti' hc (sub_anti (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (vcar_sub hx)) hL)) vleaf_of_declKeepsSrc

theorem vkeeps_anti : ∀ (b : Block) {L L' C : List String}, Block.vkeeps p L C y b = true →
    (∀ x ∈ C ++ vkeys (Block.vlets p b), x ∈ L' → x ∈ L) → Block.vkeeps p L' C y b = true
  | [], _, _, _, _, _ => rfl
  | t :: ts, L, L', C, h, hL => by
    simp only [Block.vkeeps, Bool.and_eq_true] at h ⊢
    refine ⟨vkeep_anti t h.1 (pre_anti (sub_anti (fun x hx => ?_) hL)), vkeeps_anti ts h.2 (sub_anti (fun x hx => ?_) hL)⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (by simp only [Block.vlets, mem_vkeys_app]; exact .inl hx)
    · rcases List.mem_append.1 hx with hx | hx
      · rcases mem_vnext hx with hx | hx
        · exact List.mem_append_left _ hx.1
        · exact List.mem_append_right _ (by simp only [Block.vlets, mem_vkeys_app]; exact .inl (vcar_sub hx))
      · exact List.mem_append_right _ (by simp only [Block.vlets, mem_vkeys_app]; exact .inr hx)

theorem vkeepArms_anti : ∀ (a : Atom) (arms : List (Pat × Block)) {L L' C : List String},
    Stmt.vkeepArms p L C y a arms = true → (∀ x ∈ C ++ vkeys (Stmt.vletsArms p a arms), x ∈ L' → x ∈ L) →
    Stmt.vkeepArms p L' C y a arms = true
  | _, [], _, _, _, _, _ => rfl
  | a, (q, b) :: rest, L, L', C, h, hL => by
    have hC : ∀ x ∈ C, x ∈ L' → x ∈ L := sub_anti (fun x hx => List.mem_append_left _ hx) hL
    have hb : ∀ x ∈ vkeys (Block.vlets p b), x ∈ C ++ vkeys (Stmt.vletsArms p a ((q, b) :: rest)) := fun x hx =>
      List.mem_append_right _ (by simp only [Stmt.vletsArms, mem_vkeys_app]; exact .inl (.inr hx))
    have hr : ∀ x ∈ C ++ vkeys (Stmt.vletsArms p a rest), x ∈ L' → x ∈ L := sub_anti (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (by simp only [Stmt.vletsArms, mem_vkeys_app]; exact .inr hx)) hL
    simp only [Stmt.vkeepArms, Bool.and_eq_true] at h ⊢
    refine ⟨⟨by rw [Bool.or_comm] at h ⊢; exact orAny_anti (M := Block.names b) h.1.1 hC, ?_, ?_⟩,
      vkeepArms_anti a rest h.2 hr⟩
    rotate_left
    · have hj := h.1.2.2
      cases hl : p.armLet a q with
      | some z =>
        have harm : p.armB a q b = armStmt q z :: b := by unfold Prog.armB; rw [hl]
        rw [harm] at hj ⊢
        simp only [Block.jkeeps, show Stmt.mayJump (armStmt q z) = false from rfl, Bool.not_false, Bool.true_or,
          Bool.true_and] at hj ⊢
        refine jkeeps_anti b hj (sub_anti (fun u hu => ?_) hL)
        rcases List.mem_append.1 hu with hu | hu
        · rcases mem_vnext hu with hu | hu
          · exact List.mem_append_left _ hu.1
          · have := vcar_sub hu
            rw [armStmt_vlets hl] at this
            refine List.mem_append_right _ ?_
            simp only [Stmt.vletsArms, mem_vkeys_app, Prog.armPairs, hl]
            exact .inl (.inl this)
        · exact hb u hu
      | none =>
        have harm : p.armB a q b = b := by unfold Prog.armB; rw [hl]
        rw [harm] at hj ⊢
        exact jkeeps_anti b hj (sub_anti (fun u hu => by
          rcases List.mem_append.1 hu with hu | hu
          · exact List.mem_append_left _ hu
          · exact hb u hu) hL)
    have hm := h.1.2.1
    cases hl : p.armLet a q with
    | some z =>
      simp only [hl, Bool.and_eq_true] at hm ⊢
      have hx : ∀ u ∈ C ++ Stmt.vcar p C (armStmt q z), u ∈ C ++ vkeys (Stmt.vletsArms p a ((q, b) :: rest)) := fun u hu => by
        rcases List.mem_append.1 hu with hu | hu
        · exact List.mem_append_left _ hu
        · have := vcar_sub hu
          rw [armStmt_vlets hl] at this
          refine List.mem_append_right _ ?_
          simp only [Stmt.vletsArms, mem_vkeys_app, Prog.armPairs, hl]
          exact .inl (.inl this)
      refine ⟨ite_anti hm.1 (fun hc => any_anti hc (pre_anti (sub_anti hx hL))) vleaf_of_keepsSrc,
        vkeeps_anti b hm.2 (pre_anti (sub_anti (fun u hu => ?_) hL))⟩
      rcases List.mem_append.1 hu with hu | hu
      · rcases mem_vnext hu with hu | hu
        · exact List.mem_append_left _ hu.1
        · exact hx u (List.mem_append_right _ hu)
      · exact hb u hu
    | none =>
      simp only [hl] at hm ⊢
      exact vkeeps_anti b hm (pre_anti (sub_anti (fun u hu => by
        rcases List.mem_append.1 hu with hu | hu
        · exact List.mem_append_left _ hu
        · exact hb u hu) hL))
end

mutual
theorem vsrcOk_stmt_anti : ∀ (s : Stmt) {L L' : List String}, Stmt.vsrcOk p L s = true →
    (∀ x ∈ vkeys (Stmt.vlets p s), x ∈ L' → x ∈ L) → Stmt.vsrcOk p L' s = true
  | .if_ _ t e, L, L', h, hL => by
    simp only [Stmt.vsrcOk, Bool.and_eq_true] at h ⊢
    exact ⟨vsrcOk_block_anti t h.1 (sub_anti (fun x hx => by simp only [Stmt.vlets, mem_vkeys_app]; exact .inl hx) hL),
      vsrcOk_block_anti e h.2 (sub_anti (fun x hx => by simp only [Stmt.vlets, mem_vkeys_app]; exact .inr hx) hL)⟩
  | .match_ a arms, L, L', h, hL => by
    simp only [Stmt.vsrcOk] at h ⊢
    exact vsrcOkArms_anti a arms h (by simpa only [Stmt.vlets] using hL)
  | .loop _ b, L, L', h, hL => by
    simp only [Stmt.vsrcOk] at h ⊢
    exact vsrcOk_block_anti b h (pre_anti (by simpa only [Stmt.vlets] using hL))
  | .par bs, L, L', h, hL => by
    simp only [Stmt.vsrcOk] at h ⊢
    exact vsrcOkBranches_anti bs h (by simpa only [Stmt.vlets] using hL)
  | .let_ .., _, _, _, _ | .assign .., _, _, _, _ | .break_ .., _, _, _, _ | .continue_ .., _, _, _, _
  | .jp .., _, _, _, _ | .jump .., _, _, _, _ | .ret .., _, _, _, _ | .fail .., _, _, _, _
  | .become .., _, _, _, _ | .assert .., _, _, _, _ | .unreachable, _, _, _, _ | .rhs .., _, _, _, _ => rfl

theorem vsrcOk_block_anti : ∀ (b : Block) {L L' : List String} {jps : List (String × (List String × Block))},
    Block.vsrcOk p L jps b = true → (∀ x ∈ vkeys (Block.vlets p b), x ∈ L' → x ∈ L) → Block.vsrcOk p L' jps b = true
  | [], _, _, _, _, _ => rfl
  | s :: ss, L, L', jps, h, hL => by
    have hs : ∀ x ∈ vkeys (Stmt.vlets p s), x ∈ L' → x ∈ L :=
      sub_anti (fun x hx => by simp only [Block.vlets, mem_vkeys_app]; exact .inl hx) hL
    have hss : ∀ x ∈ vkeys (Block.vlets p ss), x ∈ L' → x ∈ L :=
      sub_anti (fun x hx => by simp only [Block.vlets, mem_vkeys_app]; exact .inr hx) hL
    simp only [Block.vsrcOk, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨⟨vsrcOk_stmt_anti s h.1.1 (pre_anti hs), vsrcOk_block_anti ss h.1.2 hss⟩, fun xu hxu => ?_⟩
    have hk : xu.1 ∈ vkeys (Stmt.vlets p s) := (mem_vprod.1 ((vsum_le_stmt s).1 hxu)).1
    have := h.2 xu hxu
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
    have hsub : ∀ x ∈ [xu.1] ++ vkeys (Block.vlets p ss), x ∈ vkeys (Block.vlets p (s :: ss)) := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · simp only [List.mem_singleton] at hx; subst hx
        simp only [Block.vlets, mem_vkeys_app]; exact .inl hk
      · simp only [Block.vlets, mem_vkeys_app]; exact .inr hx
    rcases this with h1 | ⟨⟨h1, h2⟩, h3⟩
    · exact .inl h1
    · refine .inr ⟨⟨vkeeps_anti ss h1 (pre_anti (sub_anti hsub hL)), ?_⟩, jkeeps_anti ss h3 (sub_anti hsub hL)⟩
      rcases h2 with (h2 | h2) | h2
      · exact .inl (.inl h2)
      · exact .inl (.inr (by
          simpa only [Bool.or_false] using orContains_anti (M := Block.names ss ++ jpsNames jps) (k := false)
            (by rw [Bool.or_false]; exact h2) (hs _ hk)))
      · exact .inr h2

theorem vsrcOkArms_anti : ∀ (a : Atom) (arms : List (Pat × Block)) {L L' : List String},
    Stmt.vsrcOkArms p L a arms = true → (∀ x ∈ vkeys (Stmt.vletsArms p a arms), x ∈ L' → x ∈ L) →
    Stmt.vsrcOkArms p L' a arms = true
  | _, [], _, _, _, _ => rfl
  | a, (q, b) :: rest, L, L', h, hL => by
    simp only [Stmt.vsrcOkArms, Bool.and_eq_true] at h ⊢
    exact ⟨vsrcOk_block_anti b h.1 (sub_anti (fun x hx => by
        simp only [Stmt.vletsArms, mem_vkeys_app]; exact .inl (.inr hx)) hL),
      vsrcOkArms_anti a rest h.2 (sub_anti (fun x hx => by
        simp only [Stmt.vletsArms, mem_vkeys_app]; exact .inr hx) hL)⟩

theorem vsrcOkBranches_anti : ∀ (bs : List Block) {L L' : List String},
    Stmt.vsrcOkBranches p L bs = true → (∀ x ∈ vkeys (Stmt.vletsBranches p bs), x ∈ L' → x ∈ L) →
    Stmt.vsrcOkBranches p L' bs = true
  | [], _, _, _, _ => rfl
  | b :: bs, L, L', h, hL => by
    have hb : ∀ x ∈ vkeys (Block.vlets p b), x ∈ L' → x ∈ L :=
      sub_anti (fun x hx => by simp only [Stmt.vletsBranches, mem_vkeys_app]; exact .inl hx) hL
    simp only [Stmt.vsrcOkBranches, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h ⊢
    refine ⟨⟨vsrcOk_block_anti b h.1.1 (pre_anti hb), h.1.2.imp_left fun h' x hx => ?_⟩,
      vsrcOkBranches_anti bs h.2 (sub_anti (fun x hx => by simp only [Stmt.vletsBranches, mem_vkeys_app]; exact .inr hx) hL)⟩
    simpa using orContains_anti (k := false) (by simpa using h' x hx) (hb x hx)
end

/-- A join point body checked with every view it makes still to be read checks with any `later`. -/
theorem vsrcOk_jp (h : Block.vsrcOk p (vkeys (Block.vlets p b)) jps b = true) : Block.vsrcOk p L jps b = true :=
  vsrcOk_block_anti b h fun _ hx _ => hx

end YanCore.Ref
