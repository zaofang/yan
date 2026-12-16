import YanCore.RefViews

/-! # The check that keeps a view's source (#3074)

Facts on syntax about `Block.vkeeps`, `Stmt.vkeep` and `Block.vsrcOk`: a statement that writes
nothing keeps every source; one that names no view of `C` keeps a source of `C` whatever it
writes; a block that makes no views checks. -/

namespace YanCore.Ref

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
    simp only [Stmt.noWrite, Stmt.noWriteK, Bool.and_eq_true, Bool.or_eq_true] at h ⊢; exact ⟨.inl h.1, h.2⟩
  | .if_ _ t e, h => by
    simp only [Stmt.noWrite, Stmt.noWriteK, Bool.and_eq_true] at h ⊢
    exact ⟨noWriteK_of_block t h.1, noWriteK_of_block e h.2⟩
  | .match_ _ arms, h => by simp only [Stmt.noWrite, Stmt.noWriteK] at h ⊢; exact noWriteK_of_arms arms h
  | .jp _ ps b, h => by
    simp only [Stmt.noWrite, Stmt.noWriteK, Bool.and_eq_true] at h ⊢; exact ⟨h.1, noWriteK_of_block b h.2⟩
  | .loop .., h | .par _, h | .let_ .., h | .become _, h | .assert _, h | .rhs _, h | .break_ .., h | .continue_ _, h | .jump .., h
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

mutual
/-- A view a statement makes, and what it views, are names of the statement. -/
theorem vlets_names_stmt : ∀ s : Stmt, ∀ z ∈ vnames (Stmt.vlets p s), z ∈ Stmt.names s
  | .let_ m pat t r, z, hz => by
    cases pat with
    | bind x =>
      simp only [Stmt.vlets] at hz
      obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxy
      simp only [Stmt.names, Pat.names, List.mem_append]
      rcases e with rfl | rfl
      · exact .inl (by simp)
      · exact .inr (letSrcs_names hy)
    | _ => simp [Stmt.vlets, vnames] at hz
  | .if_ c t e, z, hz => by
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    simp only [Stmt.names, List.mem_append]
    rcases hz with hz | hz
    · exact .inl (.inr (vlets_names_block t z hz))
    · exact .inr (vlets_names_block e z hz)
  | .match_ a arms, z, hz => by
    simp only [Stmt.vlets] at hz
    simp only [Stmt.names, List.mem_append]; exact .inr (vlets_names_arms arms z hz)
  | .loop l b, z, hz => by simp only [Stmt.vlets] at hz; simp only [Stmt.names]; exact vlets_names_block b z hz
  | .jp k ps b, z, hz => by
    simp only [Stmt.vlets] at hz
    simp only [Stmt.names, List.mem_append]; exact .inr (vlets_names_block b z hz)
  | .par bs, z, hz => by simp only [Stmt.vlets] at hz; simp only [Stmt.names]; exact vlets_names_branches bs z hz
  | .assign pl r, z, hz => by
    simp only [Stmt.vlets] at hz
    split at hz
    · obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxy
      simp only [Stmt.names, Place.names, List.mem_append]
      rcases e with rfl | rfl
      · exact .inl (by simp)
      · exact .inr (letSrcs_names hy)
    · simp [vnames] at hz
  | .break_ _ _, z, hz | .continue_ _, z, hz | .jump _ _, z, hz
  | .ret _, z, hz | .fail _, z, hz | .become _, z, hz | .assert _, z, hz
  | .unreachable, z, hz | .rhs _, z, hz => by simp [Stmt.vlets, vnames] at hz

theorem vlets_names_block : ∀ b : Block, ∀ z ∈ vnames (Block.vlets p b), z ∈ Block.names b
  | [], z, hz => by simp [Block.vlets, vnames] at hz
  | s :: ss, z, hz => by
    simp only [Block.vlets, vnames_append, List.mem_append] at hz
    simp only [Block.names, List.mem_append]
    rcases hz with hz | hz
    · exact .inl (vlets_names_stmt s z hz)
    · exact .inr (vlets_names_block ss z hz)

theorem vlets_names_arms : ∀ arms : List (Pat × Block), ∀ z ∈ vnames (Stmt.vletsArms p arms), z ∈ Stmt.namesArms arms
  | [], z, hz => by simp [Stmt.vletsArms, vnames] at hz
  | (q, b) :: rest, z, hz => by
    simp only [Stmt.vletsArms, vnames_append, List.mem_append] at hz
    simp only [Stmt.namesArms, List.mem_append]
    rcases hz with hz | hz
    · exact .inl (.inr (vlets_names_block b z hz))
    · exact .inr (vlets_names_arms rest z hz)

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
      simp only [Stmt.vlets]; split
      · simp only [List.any_map, List.any_eq_false, Function.comp, Bool.and_eq_true, beq_iff_eq, not_and]
        intro _ _ e; simp [e] at h
      · rfl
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
    simp only [Stmt.noWrite, Stmt.noMove] at h hm; simp only [Stmt.vkeep]; exact vkeepArms_of_keepsSrc arms h hm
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

theorem vkeepArms_of_keepsSrc : ∀ (arms : List (Pat × Block)) {later C : List String},
    Stmt.noWriteArms y arms = true → Stmt.noMoveArms y arms = true → Stmt.vkeepArms p later C y arms = true
  | [], _, _, _, _ => rfl
  | (q, b) :: rest, later, C, h, hm => by
    simp only [Stmt.noWriteArms, Stmt.noMoveArms, Bool.and_eq_true] at h hm
    simp only [Stmt.vkeepArms, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨.inl h.1.1, vkeeps_of_keepsSrc b h.1.2 hm.1, .inr (jpsKeepSrc_block b h.1.2 hm.1)⟩,
      vkeepArms_of_keepsSrc rest h.2 hm.2⟩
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
    exact vkeepArms_of_disj arms fun u hu hm => h u hu (by
      simp only [Stmt.names, List.mem_append] at hm ⊢; rcases hm with hm | hm
      · exact .inl (.inr hm)
      · exact .inr hm)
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

theorem vkeepArms_of_disj : ∀ (arms : List (Pat × Block)) {later C : List String},
    (∀ u ∈ C, u ∉ Stmt.namesArms arms ++ later) → Stmt.vkeepArms p later C y arms = true
  | [], _, _, _ => rfl
  | (q, b) :: rest, later, C, h => by
    have hb : ∀ u ∈ C, u ∉ Block.names b ++ later := fun u hu hm => h u hu (by
      simp only [Stmt.namesArms, List.mem_append] at hm ⊢; rcases hm with hm | hm
      · exact .inl (.inl (.inr hm))
      · exact .inr hm)
    simp only [Stmt.vkeepArms, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    exact ⟨⟨.inr (any_mem_false hb), vkeeps_of_disj b (jps_disj hb), .inl (any_mem_false hb)⟩,
      vkeepArms_of_disj rest fun u hu hm => h u hu (by
        simp only [Stmt.namesArms, List.mem_append] at hm ⊢; rcases hm with hm | hm
        · exact .inl (.inr hm)
        · exact .inr hm)⟩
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
    simp only [Stmt.vlets, hpl, hmv, Bool.and_self, ite_true, List.any_map, List.any_eq_false] at h2
    exact h2 z hzs (by simp [hz])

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
theorem vkeepArms_mem : ∀ {arms : List (Pat × Block)}, (q, b) ∈ arms → Stmt.vkeepArms p later C y arms = true →
    ((Pat.names q).contains y = false ∨ (Block.names b ++ later).any (· ∈ C) = false) ∧
      Block.vkeepsB p later C y b = true
  | [], h, _ => by cases h
  | (q', b') :: arms, h, hv => by
    simp only [Stmt.vkeepArms, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
    rcases List.mem_cons.1 h with e | h
    · cases e
      refine ⟨hv.1.1, ?_⟩
      simp only [Block.vkeepsB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      exact hv.1.2
    · exact vkeepArms_mem h hv.2

theorem vsrcOkArms_mem : ∀ {arms : List (Pat × Block)}, (q, b) ∈ arms → Stmt.vsrcOkArms p later arms = true →
    Block.vsrcOk p later (blockJps b) b = true
  | [], h, _ => by cases h
  | (q', b') :: arms, h, hv => by
    simp only [Stmt.vsrcOkArms, Bool.and_eq_true] at hv
    rcases List.mem_cons.1 h with e | h
    · cases e; exact hv.1
    · exact vsrcOkArms_mem h hv.2

theorem vkeep_match : Stmt.vkeep p later C y (.match_ a arms) = Stmt.vkeepArms p later C y arms := by
  simp only [Stmt.vkeep]

theorem vsrcOk_match : Stmt.vsrcOk p later (.match_ a arms) = Stmt.vsrcOkArms p later arms := by
  simp only [Stmt.vsrcOk]

mutual
/-- Text that makes no views checks. -/
theorem vsrcOk_stmt_nil : ∀ (s : Stmt) {later : List String}, Stmt.vlets p s = [] → Stmt.vsrcOk p later s = true
  | .if_ a t e, later, h => by
    simp only [Stmt.vlets, List.append_eq_nil_iff] at h
    simp only [Stmt.vsrcOk, Bool.and_eq_true]
    exact ⟨vsrcOk_block_nil t h.1, vsrcOk_block_nil e h.2⟩
  | .match_ a arms, later, h => by
    simp only [Stmt.vlets] at h; simp only [Stmt.vsrcOk]; exact vsrcOk_arms_nil arms h
  | .let_ .., _, _ | .assign .., _, _ | .loop .., _, _ | .break_ .., _, _ | .continue_ .., _, _
  | .jp .., _, _ | .jump .., _, _ | .ret .., _, _ | .fail .., _, _ | .become .., _, _
  | .par .., _, _ | .assert .., _, _ | .unreachable, _, _ | .rhs .., _, _ => by simp only [Stmt.vsrcOk]

theorem vsrcOk_block_nil : ∀ (b : Block) {later : List String} {jps : List (String × (List String × Block))},
    Block.vlets p b = [] → Block.vsrcOk p later jps b = true
  | [], _, _, _ => rfl
  | s :: ss, later, jps, h => by
    simp only [Block.vlets, List.append_eq_nil_iff] at h
    simp only [Block.vsrcOk, h.1, vkeys, List.map_nil, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨vsrcOk_stmt_nil s h.1, vsrcOk_block_nil ss h.2⟩

theorem vsrcOk_arms_nil : ∀ (arms : List (Pat × Block)) {later : List String},
    Stmt.vletsArms p arms = [] → Stmt.vsrcOkArms p later arms = true
  | [], _, _ => rfl
  | (q, b) :: rest, later, h => by
    simp only [Stmt.vletsArms, List.append_eq_nil_iff] at h
    simp only [Stmt.vsrcOkArms, Bool.and_eq_true]
    exact ⟨vsrcOk_block_nil b h.1, vsrcOk_arms_nil rest h.2⟩
end

end YanCore.Ref
