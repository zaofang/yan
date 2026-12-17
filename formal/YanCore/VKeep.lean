import YanCore.RefViews

/-! # The check that keeps a view's source (#3074)

Facts on syntax about `Block.vkeeps`, `Stmt.vkeep` and `Block.vsrcOk`: a statement that writes
nothing keeps every source; one that names no view of `C` keeps a source of `C` whatever it
writes; a block that makes no views checks. -/

namespace YanCore.Ref

/-! An arm that copies a view runs `Prog.armB`: the facts the static rules state of the arm are
those they state of that block. -/

theorem blockJps_armB {p : Prog} (a : Atom) (q : Pat) (b : Block) : blockJps (p.armB a q b) = blockJps b := by
  unfold Prog.armB; split <;> simp [blockJps]

theorem vkeepArms_cons {p : Prog} : Stmt.vkeepArms p later C y a ((q, b) :: rest) =
    ((!(Pat.names q).contains y || !(Block.names b ++ later).any (· ∈ C)) &&
      (Block.vkeeps p (jpsNames (blockJps b) ++ later) C y (p.armB a q b) &&
        (!(Block.names (p.armB a q b) ++ later).any (· ∈ C) || jpsKeepSrc y (blockJps b))) &&
      Stmt.vkeepArms p later C y a rest) := by
  simp only [Stmt.vkeepArms]
  unfold Prog.armB; split <;> simp only [Block.vkeeps, Stmt.vkeep]

theorem vsrcOkArms_cons {p : Prog} : Stmt.vsrcOkArms p later a ((q, b) :: rest) =
    (Block.vsrcOk p later (blockJps b) (p.armB a q b) && Stmt.vsrcOkArms p later a rest) := by
  simp only [Stmt.vsrcOkArms]
  unfold Prog.armB; split
  · simp [Block.vsrcOk, Stmt.vsrcOk, Stmt.vlets, Stmt.vmade, Rhs.madeSrcs, Rhs.copyMade, Rhs.letSrcs, Rhs.viewSrcs,
      Rhs.viewSrc?, Rhs.copySrcs, Rhs.copyPairs, vkeys]
  · simp

theorem clean_armB {p : Prog} (a : Atom) (q : Pat) (b : Block) :
    Block.clean p io (p.armB a q b) = (Block.clean p io b && p.armClean a q b) := by
  unfold Prog.armB Prog.armClean; split
  · simp [Block.clean, Stmt.clean, Rhs.clean, Stmt.vlets, Rhs.letSrcs, Rhs.viewSrcs, Rhs.viewSrc?, Rhs.copySrcs,
      Rhs.copyPairs, Rhs.copyFresh, vkeys, vletOk, Bool.and_comm, Bool.and_left_comm]
  · simp

theorem cleanStrict_armB {p : Prog} (a : Atom) (q : Pat) (b : Block) :
    Block.cleanStrict p io (p.armB a q b) = (Block.cleanStrict p io b && p.armCleanStrict a q b) := by
  unfold Prog.armB Prog.armCleanStrict; split
  · simp [Block.cleanStrict, Stmt.cleanStrict, Rhs.clean, Stmt.vlets, Rhs.letSrcs, Rhs.viewSrcs, Rhs.viewSrc?,
      Rhs.copySrcs, Rhs.copyPairs, Rhs.copyFresh, vnames, vletOk, Bool.and_comm, Bool.and_left_comm]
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
    | _ => simp [Rhs.copySrcs] at h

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
    | _ => simp [vnames] at hz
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

theorem armLet_names {p : Prog} (h : p.armLet a q = some (x, y)) : x ∈ Pat.names q ∧ y ∈ Atom.names a := by
  cases a <;> cases q <;> simp only [Prog.armLet, reduceCtorEq] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h; simp [Pat.names, Atom.names]

theorem vlets_names_arms (a : Atom) : ∀ arms : List (Pat × Block), ∀ z ∈ vnames (Stmt.vletsArms p a arms),
    z ∈ Atom.names a ∨ z ∈ Stmt.namesArms arms
  | [], z, hz => by simp [Stmt.vletsArms, vnames] at hz
  | (q, b) :: rest, z, hz => by
    simp only [Stmt.vletsArms, vnames_append, List.mem_append] at hz
    simp only [Stmt.namesArms, List.mem_append]
    rcases hz with (hz | hz) | hz
    · cases h : p.armLet a q with
      | none => simp [h, vnames] at hz
      | some xy =>
        obtain ⟨x, y⟩ := xy
        have hn := armLet_names h
        simp [h, vnames] at hz
        rcases hz with rfl | rfl
        · exact .inr (.inl (.inl hn.1))
        · exact .inl hn.2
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
  rw [any_mem_false fun u hu hm => h u hu (vlets_names_stmt s u (vsrcs_vnames hm))]; rfl

theorem mem_vnext (h : u ∈ Stmt.vnext p C s) : (u ∈ C ∧ u ∉ Stmt.rpk p s) ∨ u ∈ Stmt.vcar p C s := by
  simp only [Stmt.vnext, List.mem_append, List.mem_filter, Bool.not_eq_true'] at h
  refine h.imp_left fun h' => ⟨h'.1, fun hm => ?_⟩
  rw [List.contains_iff_mem.2 hm] at h'; cases h'.2

theorem vnext_sub (h : ∀ u ∈ C, u ∉ Stmt.names s) : ∀ u ∈ Stmt.vnext p C s, u ∈ C := fun u hu => by
  rcases mem_vnext hu with h' | h'
  · exact h'.1
  · rw [vcar_nil h] at h'; cases h'

/-- A statement that is not an `if` or `match`: it keeps `y` as `Stmt.vleaf` says, or whole while a
view of `C` is read after it. -/
theorem vkeep_simple (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms) :
    Stmt.vkeep p later C y s = if later.any (· ∈ C ++ Stmt.vcar p C s) then Stmt.keepsSrc y s else Stmt.vleaf p C y s := by
  cases s with
  | if_ a t e => exact (h1 a t e rfl).elim
  | match_ a arms => exact (h2 a arms rfl).elim
  | _ => simp only [Stmt.vkeep]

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
  | _ => exact h

theorem vleaf_of_disj (h : ∀ u ∈ C, u ∉ Stmt.names s) : Stmt.vleaf p C y s = true := by
  unfold Stmt.vleaf; rw [any_mem_false h]; rfl

theorem vkeep_simple_of_keepsSrc (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h : Stmt.keepsSrc y s = true) : Stmt.vkeep p later C y s = true := by
  rw [vkeep_simple h1 h2]; split
  · exact h
  · exact vleaf_of_keepsSrc h

/-- An arm's block keeps `y` where its view `let`, if any, does and its body does from any views. -/
theorem vkeeps_armB {p : Prog} {L C : List String}
    (hl : ∀ x z, p.armLet a q = some (x, z) →
      Stmt.vkeep p (Block.names b ++ L) C y (.let_ false (.bind x) (tyName "StrView") (.atom (.var z))) = true)
    (hb : ∀ C', (∀ u ∈ C', u ∈ C ∨ ∃ x z, p.armLet a q = some (x, z) ∧ z ∈ C ∧ u = x) →
      Block.vkeeps p L C' y b = true) :
    Block.vkeeps p L C y (p.armB a q b) = true := by
  unfold Prog.armB; split
  · rename_i x z h
    simp only [Block.vkeeps, Bool.and_eq_true]
    refine ⟨hl x z h, hb _ fun u hu => ?_⟩
    rcases mem_vnext hu with h' | h'
    · exact .inl h'.1
    · simp only [Stmt.vcar, Stmt.vlets, Rhs.letSrcs, Rhs.viewSrcs, Rhs.viewSrc?, Rhs.copySrcs, Rhs.copyPairs,
        List.append_nil, vsrcs, vkeys] at h'
      by_cases hz : z ∈ C
      · simp [hz] at h'; exact .inr ⟨x, z, h, hz, h'⟩
      · simp [hz] at h'
  · exact hb C fun u hu => .inl hu

theorem names_armB {p : Prog} (h : u ∈ Block.names (p.armB a q b)) :
    u ∈ Atom.names a ∨ u ∈ Pat.names q ∨ u ∈ Block.names b := by
  unfold Prog.armB at h; split at h
  · rename_i x z hl
    have hn := armLet_names hl
    simp only [Block.names, Stmt.names, Pat.names, Rhs.names, Atom.names, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | h
    · exact .inr (.inl hn.1)
    · exact .inl hn.2
    · exact .inr (.inr h)
  · exact .inr (.inr h)

theorem noWrite_armB {p : Prog} (hy : (Pat.names q).contains y = false) :
    Block.noWrite y (p.armB a q b) = Block.noWrite y b := by
  unfold Prog.armB; split
  · rename_i x z hl
    have hn := armLet_names hl
    have : x ≠ y := fun e => by subst e; simp [hn.1] at hy
    simp [Block.noWrite, Stmt.noWrite, Pat.names, Rhs.noWrite, Ne.symm this]
  · rfl

theorem noMove_armB {p : Prog} : Block.noMove y (p.armB a q b) = Block.noMove y b := by
  unfold Prog.armB; split
  · simp [Block.noMove, Stmt.noMove, Rhs.noMove]
  · rfl

theorem vkeep_simple_of_disj (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h : ∀ u ∈ C, u ∉ Stmt.names s ++ later) : Stmt.vkeep p later C y s = true := by
  rw [vkeep_simple h1 h2, vcar_nil fun u hu hm => h u hu (List.mem_append_left _ hm), List.append_nil,
    any_mem_false fun u hu hm => h u hu (List.mem_append_right _ hm)]
  exact vleaf_of_disj fun u hu hm => h u hu (List.mem_append_left _ hm)

mutual
/-- A statement that writes and moves `y` nowhere keeps it. -/
theorem vkeep_of_keepsSrc : ∀ (s : Stmt) {later C : List String}, Stmt.noWrite y s = true → Stmt.noMove y s = true →
    Stmt.vkeep p later C y s = true
  | .if_ a t e, later, C, h, hm => by
    simp only [Stmt.noWrite, Stmt.noMove, Bool.and_eq_true] at h hm
    simp only [Stmt.vkeep, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨vkeeps_of_keepsSrc t h.1 hm.1, .inr (jpsKeepSrc_block t h.1 hm.1)⟩,
      ⟨vkeeps_of_keepsSrc e h.2 hm.2, .inr (jpsKeepSrc_block e h.2 hm.2)⟩⟩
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
    refine ⟨⟨.inl h.1.1, vkeeps_armB (fun x z hl => vkeep_simple_of_keepsSrc (by intros; simp) (by intros; simp) ?_)
      (fun _ _ => vkeeps_of_keepsSrc b h.1.2 hm.1), .inr (jpsKeepSrc_block b h.1.2 hm.1)⟩,
      vkeepArms_of_keepsSrc a rest h.2 hm.2⟩
    have hn := (armLet_names hl).1
    have : x ≠ y := fun e => by subst e; simp [hn] at h
    simp [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove, Pat.names, Rhs.noWrite, Rhs.noMove, Ne.symm this]
end

theorem vkeepsB_of_keepsSrc (h : (Block.noWrite y b && Block.noMove y b) = true) : Block.vkeepsB p later C y b = true := by
  simp only [Bool.and_eq_true] at h
  simp only [Block.vkeepsB, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨vkeeps_of_keepsSrc b h.1 h.2, .inr (jpsKeepSrc_block b h.1 h.2)⟩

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
    exact ⟨⟨vkeeps_of_disj t (jps_disj ht), .inl (any_mem_false ht)⟩, ⟨vkeeps_of_disj e (jps_disj he), .inl (any_mem_false he)⟩⟩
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
    refine ⟨⟨.inr (any_mem_false hb), vkeeps_armB (fun x z hl => vkeep_simple_of_disj (by intros; simp) (by intros; simp)
      fun u hu hm => ?_) (fun C' hC' => vkeeps_of_disj b (jps_disj fun u hu => ?_)), .inl (any_mem_false hB)⟩,
      vkeepArms_of_disj a rest fun u hu hm => ?_⟩
    · have hn := armLet_names hl
      have := h' u hu
      have hj := jps_disj hb u hu
      simp only [Stmt.names, Pat.names, Rhs.names, Atom.names, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hm hj
      rcases hm with (rfl | rfl) | hm
      · exact this.2.1 hn.1
      · exact this.1 hn.2
      · exact hj hm
    · rcases hC' u hu with hu | ⟨x, z, hl, hz, -⟩
      · exact hb u hu
      · exact absurd (armLet_names hl).2 (h' z hz).1
    · apply h u hu; simp only [Stmt.namesArms, List.mem_append] at hm ⊢
      rcases hm with (hm | hm) | hm
      · exact .inl (.inl hm)
      · exact .inl (.inr (.inr hm))
      · exact .inr hm
end

theorem vkeepsB_of_disj (h : ∀ u ∈ C, u ∉ Block.names b ++ later) : Block.vkeepsB p later C y b = true := by
  simp only [Block.vkeepsB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  exact ⟨vkeeps_of_disj b (jps_disj h), .inl (any_mem_false h)⟩

/-- A block that writes `y` only where `w` is no longer read keeps it for `w`. -/
theorem vkeepsB_of (h : w ∈ Block.names b ++ later → (Block.noWrite y b && Block.noMove y b) = true) :
    Block.vkeepsB p later [w] y b = true := by
  by_cases hw : w ∈ Block.names b ++ later
  · exact vkeepsB_of_keepsSrc (h hw)
  · exact vkeepsB_of_disj fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact hw

/-- A simple statement keeps `y` while a view of `C` is read after it. -/
theorem vkeep_live (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h : Stmt.vkeep p later C y s = true) (hw : w ∈ C) (hl : w ∈ later) : Stmt.noWrite y s = true := by
  rw [vkeep_simple h1 h2, if_pos (List.any_eq_true.2 ⟨w, hl, by simp [hw]⟩)] at h; exact keepsSrc_noWrite h

/-- A simple statement keeps `y` while a view it makes from a view of `C` is read after it
(`Stmt.vcar`): a call that copies a view of `C` into `w` carries the group to `w` (#3134). -/
theorem vkeep_carry (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h : Stmt.vkeep p later C y s = true) (hw' : w' ∈ C) (hs : w' ∈ vsrcs (Stmt.vlets p s))
    (hk : w ∈ vkeys (Stmt.vlets p s)) (hl : w ∈ later) : Stmt.noWrite y s = true := by
  have hc : Stmt.vcar p C s = vkeys (Stmt.vlets p s) := by
    unfold Stmt.vcar; rw [if_pos (List.any_eq_true.2 ⟨w', hs, by simp [hw']⟩)]
  rw [vkeep_simple h1 h2, if_pos (List.any_eq_true.2 ⟨w, hl, by simp [hc, hk]⟩)] at h
  exact keepsSrc_noWrite h

/-- A simple statement that names, or runs before a read of, a view of `C`: it writes and moves `y`
nowhere, or does as `Stmt.vleaf` allows. -/
theorem vkeep_names (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms)
    (h : Stmt.vkeep p later C y s = true) (hw : w ∈ C) (hl : w ∈ Stmt.names s ++ later) :
    Stmt.keepsSrc y s = true ∨ (Stmt.vleaf p C y s = true ∧ (Stmt.names s).any (· ∈ C) = true) := by
  rw [vkeep_simple h1 h2] at h
  split at h
  · exact .inl h
  · rename_i hn
    rcases List.mem_append.1 hl with hl | hl
    · exact .inr ⟨h, List.any_eq_true.2 ⟨w, hl, by simp [hw]⟩⟩
    · exact (hn (List.any_eq_true.2 ⟨w, hl, by simp [hw]⟩)).elim

theorem vleaf_let (h : Stmt.vleaf p C y (.let_ m pat t r) = true)
    (ha : (Stmt.names (.let_ m pat t r)).any (· ∈ C) = true) :
    Rhs.noWrite y r = true ∧ ((Pat.names pat).contains y = false ∨ (Rhs.letSrcs p t r).any (· ∈ C) = false) := by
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
  rcases vkeep_names (by intros; simp) (by intros; simp) h hz hzn with h' | ⟨h', ha⟩
  · rw [Stmt.keepsSrc, hnw] at h'; cases h'
  · rcases (vleaf_let h' ha).2 with h'' | h''
    · rw [List.contains_iff_mem.2 hx] at h''; cases h''
    · rw [List.any_eq_true.2 ⟨z, hzs, by simp [hz]⟩] at h''; cases h''

/-- An assignment that re-points `x` to a view of `z` keeps `x` for no view `z` of `C`, as
`vkeep_let_src` for a `let`. -/
theorem vkeep_assign_src (h : Stmt.vkeep p later C pl.root (.assign pl r) = true) (hz : z ∈ C)
    (hzs : z ∈ Rhs.letSrcs p (tyName "StrView") r) (hpl : pl.path.isEmpty = true) (hmv : p.mv pl.root = true) :
    False := by
  have hnw : Stmt.noWrite pl.root (.assign pl r) = false := by simp [Stmt.noWrite]
  have hzn : z ∈ Stmt.names (.assign pl r) ++ later := by
    simp only [Stmt.names, List.mem_append]; exact .inl (.inr (letSrcs_names hzs))
  rcases vkeep_names (by intros; simp) (by intros; simp) h hz hzn with h' | ⟨h', ha⟩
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
    simp only [Block.vsrcOk, h.1, vkeys, List.map_nil, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨vsrcOk_stmt_nil s h.1, vsrcOk_block_nil ss h.2⟩

theorem vsrcOk_arms_nil : ∀ (a : Atom) (arms : List (Pat × Block)) {later : List String},
    Stmt.vletsArms p a arms = [] → Stmt.vsrcOkArms p later a arms = true
  | _, [], _, _ => rfl
  | a, (q, b) :: rest, later, h => by
    simp only [Stmt.vletsArms, List.append_eq_nil_iff] at h
    rw [vsrcOkArms_cons]
    have hb : p.armB a q b = b := by
      unfold Prog.armB; split
      · rename_i x z hl; simp [hl] at h
      · rfl
    rw [hb, Bool.and_eq_true]
    exact ⟨vsrcOk_block_nil b h.1.2, vsrcOk_arms_nil a rest h.2⟩
end


/-! The variables a loop body binds: none of them is kept by the body (`Stmt.noWriteK` reads a
`let`, a join point parameter or an arm pattern as a write), and renaming renames them (#3035). -/

mutual
theorem names_ren_pat : ∀ q : Pat, Pat.names (Pat.ren p ρ q) = (Pat.names q).map (rn p ρ)
  | .bind x => rfl
  | .ctor _ fs _ => by simp only [Pat.ren, Pat.names]; exact names_ren_fields fs
  | .tuple qs => by simp only [Pat.ren, Pat.names]; exact names_ren_items qs
  | .alt a b => by simp only [Pat.ren, Pat.names, List.map_append, names_ren_pat a, names_ren_pat b]
  | .wild | .lit _ => rfl

theorem names_ren_fields : ∀ fs : List (String × Pat), Pat.namesFields (Pat.renFields p ρ fs) = (Pat.namesFields fs).map (rn p ρ)
  | [] => rfl
  | (_, q) :: rest => by
    simp only [Pat.renFields, Pat.namesFields, List.map_append, names_ren_pat q, names_ren_fields rest]

theorem names_ren_items : ∀ qs : List Pat, Pat.namesItems (Pat.renItems p ρ qs) = (Pat.namesItems qs).map (rn p ρ)
  | [] => rfl
  | q :: qs => by simp only [Pat.renItems, Pat.namesItems, List.map_append, names_ren_pat q, names_ren_items qs]
end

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
    simp only [Stmt.parKeys, Block.jpsKeep, h.1, vkeys, List.map_nil, List.all_nil, Bool.and_true, Bool.true_and]
    exact parKeys_of_nil h.2

/-- A body keeps none of the variables it binds. -/
theorem noWriteK_locals (h : x ∈ Block.locals b) : Block.noWriteK p x b = false := by
  cases e : Block.noWriteK p x b
  · rfl
  · exact (binds_noWriteK_block b e h).elim

end YanCore.Ref
