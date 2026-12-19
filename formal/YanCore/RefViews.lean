import YanCore.RefCont

/-! Views in the reference semantics (formal core, phase 2, T2, 4.5).

What `YanCore.T2` and `YanCore.T2Back` need of the view table `St.views`, proved of
`YanCore.Ref` alone. A call changes no entry at a location of an older frame (`VStep`): the
entries it records are at its own frame's locations, since no view of a clean function is a
parameter. Within a frame, a run of some text changes only the entries at the views the text
makes, and each entry it records points at a view or source of the text or at the source of an
entry it found (`FStep`, `VNew`). -/

namespace YanCore.Ref

open M

/-! ## The program -/

/-- What T2 needs of a program: no nullary variant is named like a location, and every function
is clean. -/
structure Good (p : Prog) : Prop where
  nul_head : ∀ x, p.nul x = true → x.data.head? ≠ some '\x00'
  fns : ∀ (g : String) (f : Fn), p.fns[g]? = some f → f.clean p = true

/-! ## Locations -/

variable {p : Prog} {ρ : String → String} {st G G' G'' : St}

theorem rep_inj : ∀ (m n : Nat) (a b : List Char),
    List.replicate m 'a' ++ '\x00' :: a = List.replicate n 'a' ++ '\x00' :: b → m = n ∧ a = b
  | 0, 0, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | m + 1, n + 1, a, b, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := rep_inj m n a b h
    exact ⟨by rw [h1], h2⟩

theorem key_inj (h : key m x = key n y) : m = n ∧ x = y := by
  have h' := congrArg String.data h
  simp only [key, List.cons.injEq, true_and] at h'
  obtain ⟨h1, h2⟩ := rep_inj m n _ _ h'
  refine ⟨h1, ?_⟩
  cases x; cases y; simp_all

theorem nul_key (hp : Good p) : p.nul (key m y) = false := by
  cases h : p.nul (key m y)
  · rfl
  · exact absurd rfl (hp.nul_head _ h)

def Keyed (z : String) (n : Nat) : Prop := ∃ m y, z = key m y ∧ m < n

theorem Keyed.mono (h : Keyed z n) (hn : n ≤ n') : Keyed z n' :=
  let ⟨m, y, e, hm⟩ := h; ⟨m, y, e, by omega⟩

theorem Keyed.ne_key (h : Keyed z n) : z ≠ key n y := fun e => by
  obtain ⟨m, y', rfl, hm⟩ := h
  have := (key_inj e).1; omega

theorem Keyed.nul (hp : Good p) (h : Keyed z n) : p.nul z = false := by
  obtain ⟨m, y, rfl, -⟩ := h; exact nul_key hp

theorem rn_nul (h : p.nul x = true) : rn p ρ x = x := by simp [rn, h]
theorem rn_of (h : p.nul x = false) : rn p ρ x = ρ x := by simp [rn, h]

theorem lookup_none : ∀ {l : List (String × β)} {x : String}, x ∉ l.map Prod.fst → l.lookup x = none
  | [], _, _ => rfl
  | (k, b) :: l, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookup_cons', if_neg h.1, lookup_none h.2]

theorem lookup_mem : ∀ {l : List (String × β)} {x : String} {b : β}, l.lookup x = some b → (x, b) ∈ l
  | [], _, _, h => by cases h
  | (k, c) :: l, x, b, h => by
    rw [lookup_cons'] at h
    split at h
    · cases h; subst_vars; simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem closFn_some (h : closFn p g k args = some f) :
    p.fns[g]? = some f ∧ k + args.length = f.params.length := by
  unfold closFn at h
  cases e : p.fns[g]? with
  | none => rw [e] at h; cases h
  | some f' =>
    rw [e, Option.filter_some] at h
    split at h
    · cases h; rename_i hl; exact ⟨rfl, by simpa using hl⟩
    · cases h

/-! ## Actions that keep the view table -/

/-- An action that leaves the view table and the frame counter as they were. -/
def VK (m : M α) : Prop := ∀ s, (m s).st.views = s.views ∧ (m s).st.next = s.next

theorem VK.pure (a : α) : VK (pure a : M α) := fun _ => ⟨rfl, rfl⟩

theorem VK.throw (e : Sig) : VK (throw e : M α) := fun _ => ⟨rfl, rfl⟩

theorem VK.unsupported (w : String) : VK (unsupported w : M α) := fun _ => ⟨rfl, rfl⟩

theorem VK.panic (w : String) : VK (panic w : M α) := fun _ => ⟨rfl, rfl⟩

theorem VK.get : VK (get : M St) := fun _ => ⟨rfl, rfl⟩

theorem VK.modify {f : St → St} (h : ∀ s, (f s).views = s.views ∧ (f s).next = s.next) :
    VK (modify f : M Unit) := fun s => h s

theorem VK.bind {m : M α} {k : α → M β} (hm : VK m) (hk : ∀ a, VK (k a)) : VK (m >>= k) := by
  intro s
  simp only [bind_apply]
  have h1 := hm s
  cases h : m s with
  | ok a s' => rw [h] at h1; have h2 := hk a s'; exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  | err e s' => rw [h] at h1; exact h1

theorem VK.ite {c : Prop} [Decidable c] {a b : M α} (ha : VK a) (hb : VK b) : VK (if c then a else b) := by
  split <;> assumption

theorem VK.mapM_loop {f : α → M β} (hf : ∀ a, VK (f a)) :
    ∀ (as : List α) (acc : List β), VK (List.mapM.loop f as acc)
  | [], acc => by simp only [List.mapM.loop]; exact VK.pure _
  | a :: as, acc => by
    show VK (f a >>= fun b => List.mapM.loop f as (b :: acc))
    exact VK.bind (hf a) fun b => VK.mapM_loop hf as _

theorem VK.mapM {f : α → M β} (hf : ∀ a, VK (f a)) (as : List α) : VK (as.mapM f) := VK.mapM_loop hf as []

theorem VK.andThen {k : α → M β} (hk : ∀ a, VK (k a)) (r : Res α) :
    (r.andThen k).st.views = r.st.views ∧ (r.andThen k).st.next = r.st.next := by
  cases r with
  | ok a s => exact hk a s
  | err e s => exact ⟨rfl, rfl⟩

theorem vk_getVar : VK (getVar x) := by
  unfold getVar
  exact VK.bind VK.get fun s => by split <;> first | exact VK.pure _ | exact VK.throw _

theorem vk_atomValue : VK (atomValue p a) := by
  cases a with
  | lit => exact VK.pure _
  | var x =>
    unfold atomValue
    exact VK.bind VK.get fun s => by
      split
      · exact VK.pure _
      · exact VK.ite (VK.pure _) (VK.unsupported _)

theorem vk_asBool : VK (asBool v) := by
  unfold asBool; split
  · exact VK.pure _
  · exact VK.unsupported _

theorem vk_readPath (v : Value) (path : List Step) : VK (readPath v path) := by
  induction path generalizing v with
  | nil => intro s; cases v <;> exact ⟨rfl, rfl⟩
  | cons stp rest ih =>
    intro s
    cases stp with
    | field f =>
      cases v <;> simp only [readPath]
      all_goals first | exact ⟨rfl, rfl⟩ | skip
      rename_i fs
      cases fs.lookup f with
      | some w => exact ih w s
      | none => exact ⟨rfl, rfl⟩
    | index a => cases v <;> exact ⟨rfl, rfl⟩

theorem vk_writePath (v : Value) (path : List Step) (new : Value) : VK (writePath v path new) := by
  induction path generalizing v with
  | nil => intro s; cases v <;> exact ⟨rfl, rfl⟩
  | cons stp rest ih =>
    cases stp with
    | field f =>
      cases v
      case data n fs =>
        simp only [writePath]
        exact VK.bind VK.get fun s => by
          split
          · exact VK.bind (ih _) fun _ => VK.pure _
          · exact VK.unsupported _
      all_goals exact fun s => ⟨rfl, rfl⟩
    | index a => cases v <;> exact fun s => ⟨rfl, rfl⟩

theorem vk_setVar : VK (setVar x v) := VK.modify fun _ => ⟨rfl, rfl⟩

theorem vk_closValue : VK (closValue f caps) := by
  unfold closValue
  exact VK.bind (VK.mapM (fun _ => vk_getVar) _) fun _ => VK.pure _

theorem vk_evalArgs : VK (evalArgs p args) := by
  unfold evalArgs
  exact VK.mapM (fun a => by split <;> first | exact vk_atomValue | exact vk_getVar | exact vk_closValue) _

theorem vk_letTail : VK (letTail p pat v) := by
  unfold letTail; split
  · exact VK.modify fun _ => ⟨rfl, rfl⟩
  · exact VK.panic _

theorem vk_assignTail : VK (assignTail pl v) := by
  unfold assignTail
  exact VK.bind vk_getVar fun _ => VK.bind (vk_writePath _ _ _) fun _ => vk_setVar

theorem vk_letTailT : VK (letTailT p pat v) := fun s => by
  unfold letTailT; split
  · exact ⟨rfl, rfl⟩
  · exact VK.panic _ s

theorem vk_assignTailT : VK (assignTailT pl v) := fun s => by
  have := vk_assignTail (pl := pl) (v := v) s
  unfold assignTailT; cases h : assignTail pl v s <;> rw [h] at this <;> exact this

theorem vk_assertTail : VK (assertTail v) := by
  unfold assertTail
  exact VK.bind vk_asBool fun b => VK.ite (VK.pure _) (VK.panic _)

theorem vk_simpleRhs : VK (simpleRhs p rhs) := by
  cases rhs with
  | atom => exact vk_atomValue
  | ctor n fs =>
    unfold simpleRhs
    exact VK.bind (VK.mapM (fun _ => VK.bind vk_atomValue fun _ => VK.pure _) _) fun _ => VK.pure _
  | tuple xs => unfold simpleRhs; exact VK.bind (VK.mapM (fun _ => vk_atomValue) _) fun _ => VK.pure _
  | proj pl | copy pl | move pl => unfold simpleRhs; exact VK.bind vk_getVar fun _ => vk_readPath _ _
  | closure => exact vk_closValue
  | call | prop | try_ => exact VK.unsupported _

theorem vk_simpleStmt : VK (simpleStmt p s) := by
  cases s with
  | break_ | continue_ => exact VK.throw _
  | jump => unfold simpleStmt; exact VK.bind (VK.mapM (fun _ => vk_atomValue) _) fun _ => VK.throw _
  | ret | fail => unfold simpleStmt; exact VK.bind vk_atomValue fun _ => VK.throw _
  | become c =>
    unfold simpleStmt
    exact VK.ite (VK.bind vk_evalArgs fun _ => VK.throw _) (VK.unsupported _)
  | unreachable => exact VK.panic _
  | _ => exact VK.pure _

theorem vk_updateCaps : VK (updateCaps x g outs) := by
  unfold updateCaps
  exact VK.bind VK.get fun s => by
    split
    · exact VK.ite vk_setVar (VK.pure _)
    · exact VK.pure _

theorem vk_loopHandler : VK (loopHandler l e) := by
  unfold loopHandler; split
  · exact VK.ite (VK.pure _) (VK.throw _)
  · exact VK.ite (VK.pure _) (VK.throw _)
  · exact VK.throw _

theorem vk_tryHandler : VK (tryHandler e) := by
  unfold tryHandler; split
  · exact VK.pure _
  · exact VK.throw _

theorem VK.ofOutOnly {m : M α} (h : OutOnly m) : VK m := fun s => by
  rcases h s s rfl with ⟨a, o, h1, -⟩ | ⟨e, o, -, h1, -⟩ <;> rw [h1] <;> exact ⟨rfl, rfl⟩

theorem loopStep_st (l : String) (r : Res Unit) :
    (loopStep l r).st.views = r.st.views ∧ (loopStep l r).st.next = r.st.next := by
  cases r with
  | ok => exact ⟨rfl, rfl⟩
  | err e s => exact vk_loopHandler s

theorem closEnd_st (x g : String) (tc : List (Option String)) (r : Res Value) :
    (closEnd x g tc r).st.views = r.st.views ∧ (closEnd x g tc r).st.next = r.st.next := by
  unfold closEnd
  split
  · exact VK.andThen (fun _ => VK.pure _) _ |>.imp (·.trans (vk_updateCaps _).1) (·.trans (vk_updateCaps _).2)
  · exact VK.andThen (fun _ => VK.throw _) _ |>.imp (·.trans (vk_updateCaps _).1) (·.trans (vk_updateCaps _).2)
  · exact ⟨rfl, rfl⟩

theorem try_st (r : Res Value) :
    ((r.map tryOk).catch tryHandler).st.views = r.st.views ∧ ((r.map tryOk).catch tryHandler).st.next = r.st.next := by
  cases r with
  | ok => exact ⟨rfl, rfl⟩
  | err e s => exact vk_tryHandler s

theorem VK.eq {m : M α} (h : VK m) (e : m s = r) : r.st.views = s.views ∧ r.st.next = s.next := by
  rw [← e]; exact h s

/-! ## The views a text makes -/

theorem vnames_append (a b : List (String × String)) : vnames (a ++ b) = vnames a ++ vnames b := by
  simp [vnames, List.flatMap_append]

theorem mem_vnames {l : List (String × String)} : z ∈ vnames l ↔ ∃ xy ∈ l, z = xy.1 ∨ z = xy.2 := by
  simp [vnames]

theorem vkeys_vnames {l : List (String × String)} (h : k ∈ vkeys l) : k ∈ vnames l := by
  obtain ⟨xy, hm, rfl⟩ := List.mem_map.1 h
  exact mem_vnames.2 ⟨xy, hm, .inl rfl⟩

theorem vkeys_mono {l l' : List (String × String)} (h : l ⊆ l') (hk : k ∈ vkeys l) : k ∈ vkeys l' := by
  obtain ⟨xy, hm, rfl⟩ := List.mem_map.1 hk
  exact List.mem_map.2 ⟨xy, h hm, rfl⟩

theorem vnames_mono {l l' : List (String × String)} (h : l ⊆ l') (hz : z ∈ vnames l) : z ∈ vnames l' := by
  obtain ⟨xy, hm, e⟩ := mem_vnames.1 hz
  exact mem_vnames.2 ⟨xy, h hm, e⟩

theorem vsrcs_vnames {l : List (String × String)} (h : y ∈ vsrcs l) : y ∈ vnames l := by
  obtain ⟨xy, hm, rfl⟩ := List.mem_map.1 h
  exact mem_vnames.2 ⟨xy, hm, .inr rfl⟩

theorem vsrcs_mono {l l' : List (String × String)} (h : l ⊆ l') (hy : y ∈ vsrcs l) : y ∈ vsrcs l' := by
  obtain ⟨xy, hm, rfl⟩ := List.mem_map.1 hy
  exact List.mem_map.2 ⟨xy, h hm, rfl⟩

theorem vlets_mem : ∀ {b : Block} {s : Stmt}, s ∈ b → Stmt.vlets p s ⊆ Block.vlets p b
  | s' :: ss, s, h => by
    simp only [Block.vlets]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact (vlets_mem h).trans (List.subset_append_right _ _)

theorem jpsVlets_block (b : Block) : jpsVlets p (blockJps b) ⊆ Block.vlets p b := by
  intro xy h
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 hj
  cases s with
  | jp n ps body =>
    simp only [Option.some.injEq] at e; subst e
    exact vlets_mem hs (by simpa [Stmt.vlets] using hx)
  | _ => cases e

theorem jpsVlets_lookup : ∀ {jps : List (String × (List String × Block))},
    jps.lookup k = some (ps, body) → Block.vlets p body ⊆ jpsVlets p jps
  | [], h => by cases h
  | (k', j) :: jps, h => by
    rw [lookup_cons'] at h
    simp only [jpsVlets, List.flatMap_cons] at *
    split at h
    · cases h; exact List.subset_append_left _ _
    · exact (jpsVlets_lookup h).trans (List.subset_append_right _ _)

theorem vlets_armB (a : Atom) (q : Pat) (b : Block) :
    Block.vlets p (p.armB a q b) = p.armPairs a q ++ Block.vlets p b := by
  cases h : p.armLet a q with
  | none => simp [Prog.armB, Prog.armPairs, h]
  | some y => simp [Prog.armB, Prog.armPairs, h, Block.vlets, armStmt_vlets h]

theorem selectArmQ_vlets : ∀ {arms : List (Pat × Block)}, selectArmQ p arms v = some (q, bs, b) →
    Block.vlets p (p.armB a q b) ⊆ Stmt.vletsArms p a arms
  | [], h => by simp [selectArmQ] at h
  | (q', b') :: arms, h => by
    simp only [selectArmQ, List.findSome?_cons] at h
    simp only [Stmt.vletsArms, vlets_armB]
    cases hm : matchPat p q' v with
    | none =>
      rw [hm] at h
      have := selectArmQ_vlets (a := a) (by simpa using h)
      rw [vlets_armB] at this; exact this.trans (List.subset_append_right _ _)
    | some bs' =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h; exact List.subset_append_left _ _

theorem vmade_mem : ∀ {b : Block} {s : Stmt}, s ∈ b → Stmt.vmade p s ⊆ Block.vmade p b
  | s' :: ss, s, h => by
    simp only [Block.vmade]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact (vmade_mem h).trans (List.subset_append_right _ _)

theorem jpsVmade_block (b : Block) : jpsVmade p (blockJps b) ⊆ Block.vmade p b := by
  intro y h
  obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 hj
  cases s with
  | jp n ps body =>
    simp only [Option.some.injEq] at e; subst e
    exact vmade_mem hs (by simpa [Stmt.vmade] using hx)
  | _ => cases e

theorem jpsVmade_lookup : ∀ {jps : List (String × (List String × Block))},
    jps.lookup k = some (ps, body) → Block.vmade p body ⊆ jpsVmade p jps
  | [], h => by cases h
  | (k', j) :: jps, h => by
    rw [lookup_cons'] at h
    simp only [jpsVmade, List.flatMap_cons] at *
    split at h
    · cases h; exact List.subset_append_left _ _
    · exact (jpsVmade_lookup h).trans (List.subset_append_right _ _)

/-- An arm binder makes no entry: it copies the matched variable's. -/
theorem vmade_armB (a : Atom) (q : Pat) (b : Block) : Block.vmade p (p.armB a q b) = Block.vmade p b := by
  cases h : p.armLet a q with
  | none => simp [Prog.armB, h]
  | some y => simp [Prog.armB, h, Block.vmade, armStmt_vmade h]

theorem selectArmQ_vmade : ∀ {arms : List (Pat × Block)}, selectArmQ p arms v = some (q, bs, b) →
    Block.vmade p b ⊆ Stmt.vmadeArms p arms
  | [], h => by simp [selectArmQ] at h
  | (q', b') :: arms, h => by
    simp only [selectArmQ, List.findSome?_cons] at h
    simp only [Stmt.vmadeArms]
    cases hm : matchPat p q' v with
    | none =>
      rw [hm] at h
      exact (selectArmQ_vmade (by simpa using h)).trans (List.subset_append_right _ _)
    | some bs' =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h; exact List.subset_append_left _ _

theorem viewSrc_ren : ∀ r : Rhs, (Rhs.ren p ρ r).viewSrc? = r.viewSrc?.map (rn p ρ)
  | .call ⟨callee, args, viaVar⟩ => by
    cases viaVar
    · simp only [Rhs.ren, Call.ren, Rhs.viewSrc?, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_and]
      split
      · rcases args with _ | ⟨a, as⟩
        · rfl
        · rcases a with ⟨k, a⟩ | n | ⟨g, caps⟩
          · cases k <;> cases a <;> rfl
          · rfl
          · rfl
      · rfl
    · simp [Rhs.ren, Call.ren, Rhs.viewSrc?]
  | .atom _ | .prop _ | .try_ _ | .ctor _ _ | .tuple _ | .proj _ | .copy _ | .move _ | .closure _ _ => rfl

theorem fromVars_ren (f : Fn) (args : List Arg) :
    f.fromVars (args.map (Arg.ren p ρ)) = (f.fromVars args).map (rn p ρ) := by
  unfold Fn.fromVars
  rw [List.zip_map_right, List.filterMap_map, List.map_filterMap]
  congr 1
  funext ⟨q, a⟩
  simp only [Function.comp_apply]
  by_cases hq : q.name ∈ f.from_
  · rcases a with ⟨k, a⟩ | n | ⟨g, caps⟩
    · cases a <;> simp [Arg.ren, Atom.ren, hq]
    · simp [Arg.ren, hq]
    · simp [Arg.ren, hq]
  · simp [hq]

theorem viewSrcs_ren (r : Rhs) : Rhs.viewSrcs p (Rhs.ren p ρ r) = (Rhs.viewSrcs p r).map (rn p ρ) := by
  unfold Rhs.viewSrcs
  rw [viewSrc_ren]
  cases hs : r.viewSrc? with
  | some y => rfl
  | none =>
    simp only [Option.map_none]
    cases r with
    | call c =>
      simp only [Rhs.ren, Call.ren]
      cases hv : c.viaVar
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases p.fns[c.callee]? with
        | none => rfl
        | some f =>
          simp only
          split
          · exact fromVars_ren f c.args
          · rfl
      · simp
    | _ => rfl

theorem viewSrcs_some {r : Rhs} (h : r.viewSrc? = some z) : Rhs.viewSrcs p r = [z] := by
  unfold Rhs.viewSrcs; rw [h]

theorem someVar_ren (n : String) :
    ∀ fs : List (String × Atom), someVar? n (fs.map fun (f, a) => (f, Atom.ren p ρ a)) = (someVar? n fs).map (rn p ρ)
  | [] => rfl
  | [(f, .var y)] => by simp only [List.map_cons, List.map_nil, Atom.ren, someVar?]; split <;> rfl
  | [(_, .lit _)] => rfl
  | (_, a) :: _ :: _ => by cases a <;> rfl

theorem copySrcs_ren (ty : Ty) (r : Rhs) : Rhs.copySrcs ty (Rhs.ren p ρ r) = (Rhs.copySrcs ty r).map (rn p ρ) := by
  cases r with
  | atom a => cases a <;> simp only [Rhs.ren, Atom.ren, Rhs.copySrcs] <;> (try split) <;> rfl
  | tuple as =>
    simp only [Rhs.ren, Rhs.copySrcs, List.getElem?_map]
    cases ty.viewItem? with
    | none => rfl
    | some i =>
      simp only
      cases as[i]? with
      | none => rfl
      | some a => cases a <;> rfl
  | ctor n fs =>
    simp only [Rhs.ren, Rhs.copySrcs, someVar_ren]
    split
    · cases someVar? n fs <;> rfl
    · rfl
  | _ => rfl

theorem renItems_get : ∀ (qs : List Pat) (i : Nat), (Pat.renItems p ρ qs)[i]? = (qs[i]?).map (Pat.ren p ρ)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: qs, i + 1 => by simp only [Pat.renItems, List.getElem?_cons_succ]; exact renItems_get qs i

theorem letSrcs_ren (ty : Ty) (r : Rhs) : Rhs.letSrcs p ty (Rhs.ren p ρ r) = (Rhs.letSrcs p ty r).map (rn p ρ) := by
  simp only [Rhs.letSrcs, viewSrcs_ren, copySrcs_ren, List.map_append]

@[simp] theorem copySrcs_call : Rhs.copySrcs ty (.call c) = [] := rfl

theorem letSrcs_call : Rhs.letSrcs p ty (.call c) = Rhs.viewSrcs p (.call c) := by
  simp [Rhs.letSrcs]

/-- A view `let`'s right-hand side: a std function on views of a variable it reads. -/
theorem viewSrc_call {c : Call} (h : (Rhs.call c).viewSrc? = some z) : c.viaVar = false ∧
    (c.callee = "std.text.view" ∨ c.callee = "std.str_slices.slice_clamped") ∧
    ∃ rest, c.args = .val .let_ (.var z) :: rest := by
  simp only [Rhs.viewSrc?] at h
  by_cases hc : (!c.viaVar && (c.callee == "std.text.view" || c.callee == "std.str_slices.slice_clamped")) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hc
    refine ⟨hc.1, hc.2, ?_⟩
    split at h
    · rename_i rest hargs; cases h; exact ⟨rest, hargs⟩
    · cases h
  · rw [if_neg hc] at h; cases h

theorem copyKeys_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) (f : Fn) (c : Call) :
    (Call.ren p ρ c).copyKeys p f = (c.copyKeys p f).map (rn p ρ) := by
  simp only [Call.copyKeys, Call.ren]
  rw [List.zip_map_right, List.filterMap_map, List.map_filterMap]
  congr 1
  funext ⟨q, a⟩
  rcases a with ⟨k, a⟩ | n | ⟨g, caps⟩
  · cases k <;> cases a <;> simp only [Function.comp_apply, Prod.map, id, Arg.ren, Atom.ren, hρ] <;>
      (try split) <;> simp
  · simp [Prod.map, Arg.ren]
  · simp [Prod.map, Arg.ren]

theorem entSrcs_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) (f : Fn) (c : Call) :
    (Call.ren p ρ c).entSrcs p f = (c.entSrcs p f).map (rn p ρ) := by
  simp only [Call.entSrcs, Call.ren]
  rw [List.zip_map_right, List.filterMap_map, List.map_filterMap]
  congr 1
  funext ⟨q, a⟩
  rcases a with ⟨k, a⟩ | n | ⟨g, caps⟩
  · cases k <;> cases a <;> simp only [Function.comp_apply, Prod.map, id, Arg.ren, Atom.ren, hρ] <;>
      (try split) <;> simp
  · simp [Prod.map, Arg.ren]
  · simp [Prod.map, Arg.ren]

theorem copyPairs_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) (r : Rhs) :
    Rhs.copyPairs p (Rhs.ren p ρ r) = (Rhs.copyPairs p r).map fun xy => (rn p ρ xy.1, rn p ρ xy.2) := by
  have hc : ∀ c : Call, Rhs.copyPairs p (.call (Call.ren p ρ c)) =
      (Rhs.copyPairs p (.call c)).map fun xy => (rn p ρ xy.1, rn p ρ xy.2) := fun c => by
    simp only [Rhs.copyPairs, Call.ren]
    cases hv : c.viaVar
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases p.fns[c.callee]? with
      | none => rfl
      | some f =>
        have h1 := copyKeys_ren hρ f c
        have h2 := entSrcs_ren hρ f c
        simp only [Call.ren, hv, Bool.false_eq_true, ↓reduceIte] at h1 h2
        simp only [h1, h2, List.flatMap_map, List.map_flatMap, List.map_map]
        rfl
    · simp
  cases r with
  | call c => exact hc c
  | prop c => have := hc c; simpa [Rhs.copyPairs, Rhs.ren] using this
  | try_ c => have := hc c; simpa [Rhs.copyPairs, Rhs.ren] using this
  | _ => rfl

theorem copyKeys_mem {c : Call} {f : Fn} (h : w ∈ c.copyKeys p f) : Arg.val .inout (.var w) ∈ c.args := by
  unfold Call.copyKeys at h
  obtain ⟨⟨q, a⟩, hm, e⟩ := List.mem_filterMap.1 h
  have ha := (List.of_mem_zip hm).2
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq] at e
    · obtain ⟨-, e⟩ := e; cases e; exact ha
  · simp at e
  · simp at e

theorem entSrcs_mem {c : Call} {f : Fn} (h : x ∈ c.entSrcs p f) : ∃ k, Arg.val k (.var x) ∈ c.args := by
  unfold Call.entSrcs at h
  obtain ⟨⟨q, a⟩, hm, e⟩ := List.mem_filterMap.1 h
  have ha := (List.of_mem_zip hm).2
  rcases a with ⟨k, a⟩ | _ | _
  · cases a <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq] at e
    · obtain ⟨-, e⟩ := e; cases e; exact ⟨k, ha⟩
  · simp at e
  · simp at e

theorem copyPairs_call {r : Rhs} (h : (w, x) ∈ Rhs.copyPairs p r) : ∃ c f, (r = .call c ∨ r = .prop c ∨ r = .try_ c) ∧
    c.viaVar = false ∧ p.fns[c.callee]? = some f ∧ w ∈ c.copyKeys p f ∧ x ∈ c.entSrcs p f := by
  have key : ∀ c : Call, (w, x) ∈ Rhs.copyPairs p (.call c) → ∃ f, c.viaVar = false ∧ p.fns[c.callee]? = some f ∧
      w ∈ c.copyKeys p f ∧ x ∈ c.entSrcs p f := fun c h => by
    simp only [Rhs.copyPairs] at h
    split at h
    · simp at h
    · rename_i hv
      cases hf : p.fns[c.callee]? with
      | none => rw [hf] at h; simp at h
      | some f =>
        rw [hf] at h
        obtain ⟨w', hw, hm⟩ := List.mem_flatMap.1 h
        obtain ⟨x', hx, e⟩ := List.mem_map.1 hm
        cases e
        exact ⟨f, by simpa using hv, rfl, hw, hx⟩
  cases r with
  | call c => obtain ⟨f, h1⟩ := key c h; exact ⟨c, f, .inl rfl, h1⟩
  | prop c => obtain ⟨f, h1⟩ := key c h; exact ⟨c, f, .inr (.inl rfl), h1⟩
  | try_ c => obtain ⟨f, h1⟩ := key c h; exact ⟨c, f, .inr (.inr rfl), h1⟩
  | _ => simp [Rhs.copyPairs] at h

/-! ### Chars of a string -/

theorem sub_length {s : String} (h1 : lo ≤ hi) (h2 : hi ≤ s.length) : (sub s lo hi).length = hi - lo := by
  simp only [sub, String.length, List.length_take, List.length_drop]
  simp only [String.length] at h2
  omega

theorem sub_all (s : String) : sub s 0 s.length = s := by
  simp [sub, String.length]

theorem sub_sub {s : String} (h1 : lo ≤ hi) (h3 : a ≤ b) (h4 : b ≤ hi - lo) :
    sub (sub s lo hi) a b = sub s (lo + a) (lo + b) := by
  simp only [sub, List.drop_take, List.drop_drop, List.take_take]
  congr 2 <;> omega

theorem clampR_le (n : Nat) (a b : Option Int) : (clampR n a b).1 ≤ (clampR n a b).2 ∧ (clampR n a b).2 ≤ n := by
  unfold clampR
  cases a <;> cases b <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] <;>
    (try split) <;> (try split) <;> omega

theorem sliceClamped_eq (s : String) (a b : Option Int) :
    sliceClamped s a b = sub s (clampR s.length a b).1 (clampR s.length a b).2 := by
  unfold sliceClamped clampR sub
  cases a <;> cases b <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] <;>
    congr 2 <;> (try split) <;> (try split) <;> omega


/-- A view's two names, renamed. -/
abbrev rn2 (p : Prog) (ρ : String → String) (xy : String × String) : String × String := (rn p ρ xy.1, rn p ρ xy.2)

theorem append_sub {a b c d : List α} (h1 : a ⊆ c) (h2 : b ⊆ d) : a ++ b ⊆ c ++ d :=
  List.append_subset.2 ⟨h1.trans (List.subset_append_left _ _), h2.trans (List.subset_append_right _ _)⟩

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

theorem someBind_ren (n : String) :
    ∀ fs : List (String × Pat), someBind? n (Pat.renFields p ρ fs) = (someBind? n fs).map (rn p ρ)
  | [] => rfl
  | [(f, q)] => by
    cases q with
    | bind x => simp only [Pat.renFields, Pat.ren, someBind?]; split <;> rfl
    | _ => rfl
  | (_, q) :: _ :: _ => by cases q <;> rfl

theorem bindsTy_ren : ∀ (qs : List Pat) (ts : List Ty), bindsTy (Pat.renItems p ρ qs) ts = (bindsTy qs ts).map (rn p ρ)
  | [], _ => rfl
  | q :: qs, [] => by cases q <;> rfl
  | q :: qs, t :: ts => by
    cases q with
    | bind x =>
      simp only [Pat.renItems, Pat.ren, bindsTy, List.map_append, bindsTy_ren qs ts]
      split <;> rfl
    | ctor n fs r =>
      simp only [Pat.renItems, Pat.ren, bindsTy, List.map_append, bindsTy_ren qs ts, someBind_ren]
      split
      · cases someBind? n fs <;> rfl
      · rfl
    | _ => simp only [Pat.renItems, Pat.ren, bindsTy]; exact bindsTy_ren qs ts

/-- A renamed pattern copies out the views the pattern does, renamed (#3806 item 2). -/
theorem unpackPairs_ren (ty : Ty) (q : Pat) (r : Rhs) :
    Pat.unpackPairs ty (Pat.ren p ρ q) (Rhs.ren p ρ r) = (Pat.unpackPairs ty q r).map (rn2 p ρ) := by
  cases q with
  | tuple qs =>
    cases r with
    | atom a =>
      cases a with
      | var y =>
        simp only [Pat.ren, Rhs.ren, Atom.ren, Pat.unpackPairs, Ty.bindsAt]
        split
        · simp [bindsTy_ren, List.map_map, Function.comp_def]
        · rfl
      | _ => rfl
    | _ => rfl
  | ctor n fs rest =>
    cases r with
    | atom a =>
      cases a with
      | var y =>
        simp only [Pat.ren, Rhs.ren, Atom.ren, Pat.unpackPairs, someBind_ren]
        split
        · cases someBind? n fs <;> rfl
        · rfl
      | _ => rfl
    | _ => rfl
  | _ => cases r <;> rfl

theorem armItemTy_ren (q : Pat) : (Pat.ren p ρ q).armItemTy = q.armItemTy := by
  cases q with
  | ctor n fs r => simp only [Pat.ren, Pat.armItemTy, someBind_ren, Option.isSome_map]
  | _ => rfl

theorem armTy_ren (q : Pat) : (Pat.ren p ρ q).armTy = q.armTy := by
  cases q with
  | tuple qs =>
    simp only [Pat.ren, Pat.armTy, Ty.named.injEq, true_and]
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [Pat.renItems, List.map_cons, armItemTy_ren, ih]
  | _ => rfl

theorem armStmt_ren (q : Pat) (y : String) :
    Stmt.ren p ρ (armStmt q y) = armStmt (Pat.ren p ρ q) (rn p ρ y) := by
  simp [armStmt, Stmt.ren, Rhs.ren, Atom.ren, armTy_ren]

theorem unpackPair_mem (h : (x, y) ∈ Pat.unpackPairs ty q r) : x ∈ Pat.names q := by
  obtain ⟨-, ⟨qs, rfl, hx⟩ | ⟨rest, rfl, -⟩⟩ := unpackPairs_mem h
  · simp only [Pat.names]
    simp only [Ty.bindsAt] at hx
    split at hx
    · exact bindsTy_mem hx
    · cases hx
  · simp [Pat.names, Pat.namesFields]

theorem armItem_ren (q : Pat) : (Pat.ren p ρ q).armItem = q.armItem := by
  cases q with
  | bind => rfl
  | wild => rfl
  | lit => rfl
  | ctor n fs r => simp [Pat.ren, Pat.armItem, Pat.names, names_ren_fields, someBind_ren]
  | tuple qs => simp [Pat.ren, Pat.armItem, Pat.names, names_ren_items]
  | alt a b => simp [Pat.ren, Pat.armItem, Pat.names, names_ren_pat, ← List.map_append]

theorem armItems_ren : ∀ qs : List Pat, (Pat.renItems p ρ qs).all Pat.armItem = qs.all Pat.armItem
  | [] => rfl
  | q :: qs => by simp only [Pat.renItems, List.all_cons, armItem_ren, armItems_ren qs]

theorem armShape_ren (q : Pat) : (Pat.ren p ρ q).armShape = q.armShape := by
  cases q with
  | tuple qs => simp only [Pat.ren, Pat.armShape, armItems_ren, names_ren_items, List.isEmpty_map]
  | ctor n fs r => simp only [Pat.ren, Pat.armShape, someBind_ren, Option.isSome_map]
  | _ => rfl

/-- A renamed arm copies a view only where the arm does: a binder or variable the renaming sends
to a nullary variant copies none. -/
theorem armLet_ren_some (h : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) = some y') :
    ∃ y, p.armLet a q = some y ∧ y' = rn p ρ y := by
  have hnn : ∀ z, p.nul (rn p ρ z) = false → p.nul z = false := fun z hz => by
    by_cases hn : p.nul z
    · simp [rn, hn] at hz
    · simpa using hn
  cases a with
  | lit => simp [Atom.ren, Prog.armLet] at h
  | var y =>
    simp only [Atom.ren, Prog.armLet, armShape_ren, names_ren_pat, List.all_map] at h
    split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Function.comp_apply] at hc
      obtain ⟨⟨hs, hall⟩, hy⟩ := hc
      refine ⟨y, ?_, rfl⟩
      simp only [Prog.armLet]
      rw [if_pos]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
      exact ⟨⟨hs, fun x hx => by simpa using hnn x (by simpa using hall x hx)⟩, hnn y (by simpa using hy)⟩
    · cases h

theorem armLet_ren (a : Atom) (q : Pat) :
    p.armPairs (Atom.ren p ρ a) (Pat.ren p ρ q) ⊆ (p.armPairs a q).map (rn2 p ρ) := by
  cases e : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) with
  | none => simp [Prog.armPairs, e]
  | some y' =>
    obtain ⟨y, h, rfl⟩ := armLet_ren_some e
    simp only [Prog.armPairs, e, h, names_ren_pat, List.map_map]
    exact List.Subset.refl _

theorem armLet_ren_eq (hρ : ∀ x, p.nul x = false → p.nul (ρ x) = false) (a : Atom) (q : Pat) :
    p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) = (p.armLet a q).map (rn p ρ) := by
  cases e : p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q) with
  | some y' =>
    obtain ⟨y, h, rfl⟩ := armLet_ren_some e
    simp [h]
  | none =>
    cases h : p.armLet a q with
    | none => rfl
    | some y =>
      exfalso
      have hrn : ∀ z, p.nul z = false → p.nul (rn p ρ z) = false := fun z hz => by
        simp [rn, hz, hρ z hz]
      cases a with
      | lit => simp [Prog.armLet] at h
      | var y0 =>
        simp only [Prog.armLet] at h
        split at h
        · rename_i hc; cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
          obtain ⟨⟨hs, hall⟩, hy⟩ := hc
          simp only [Atom.ren, Prog.armLet, armShape_ren, names_ren_pat, List.all_map] at e
          split at e
          · cases e
          · rename_i hc'
            apply hc'
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Function.comp_apply]
            exact ⟨⟨hs, fun x hx => by simpa using hrn x (by simpa using hall x hx)⟩, by simpa using hrn _ (by simpa using hy)⟩
        · cases h

-- The views a renamed statement makes are among the statement's, renamed.
mutual
theorem vlets_ren_stmt (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) : ∀ s : Stmt, Stmt.vlets p (Stmt.ren p ρ s) ⊆ (Stmt.vlets p s).map (rn2 p ρ)
  | .let_ m pat t r => by
    simp only [Stmt.ren, Stmt.vlets, copyPairs_ren hρ, List.map_append]
    refine append_sub ?_ (List.Subset.refl _)
    have hu := unpackPairs_ren (p := p) (ρ := ρ) t pat r
    cases pat with
    | bind x =>
      simp only [Pat.ren, letSrcs_ren, List.map_map]
      exact List.Subset.refl _
    | _ =>
      simp only [Pat.ren] at hu ⊢
      rw [hu]; exact List.Subset.refl _
  | .if_ c t e => by
    simp only [Stmt.ren, Stmt.vlets, List.map_append]
    exact append_sub (vlets_ren_block hρ t) (vlets_ren_block hρ e)
  | .match_ a arms => by simp only [Stmt.ren, Stmt.vlets]; exact vlets_ren_arms hρ a arms
  | .loop l b => by simp only [Stmt.ren, Stmt.vlets]; exact vlets_ren_block hρ b
  | .jp k ps b => by simp only [Stmt.ren, Stmt.vlets]; exact vlets_ren_block hρ b
  | .par bs => by simp only [Stmt.ren, Stmt.vlets]; exact vlets_ren_branches hρ bs
  | .assign pl r => by
    simp only [Stmt.ren, Stmt.vlets, Place.ren, List.isEmpty_map, hρ, copyPairs_ren hρ, List.map_append]
    refine append_sub ?_ (List.Subset.refl _)
    split
    · simp only [letSrcs_ren, List.map_map]; exact List.Subset.refl _
    · exact List.nil_subset _
  | .assert r | .rhs r => by
    simp only [Stmt.ren, Stmt.vlets, copyPairs_ren hρ]; exact List.Subset.refl _
  | .break_ _ _ | .continue_ _ | .jump _ _ | .ret _ | .fail _ | .become _
  | .unreachable => List.nil_subset _

theorem vlets_ren_block (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) : ∀ b : Block, Block.vlets p (Block.ren p ρ b) ⊆ (Block.vlets p b).map (rn2 p ρ)
  | [] => List.nil_subset _
  | s :: ss => by
    simp only [Block.ren, Block.vlets, List.map_append]
    exact append_sub (vlets_ren_stmt hρ s) (vlets_ren_block hρ ss)

theorem vlets_ren_arms (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) (a : Atom) : ∀ arms : List (Pat × Block),
    Stmt.vletsArms p (Atom.ren p ρ a) (Stmt.renArms p ρ arms) ⊆ (Stmt.vletsArms p a arms).map (rn2 p ρ)
  | [] => List.nil_subset _
  | (q, b) :: rest => by
    simp only [Stmt.renArms, Stmt.vletsArms, List.map_append]
    exact append_sub (append_sub (armLet_ren a q) (vlets_ren_block hρ b)) (vlets_ren_arms hρ a rest)

theorem vlets_ren_branches (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) : ∀ bs : List Block,
    Stmt.vletsBranches p (Stmt.renBranches p ρ bs) ⊆ (Stmt.vletsBranches p bs).map (rn2 p ρ)
  | [] => List.nil_subset _
  | b :: bs => by
    simp only [Stmt.renBranches, Stmt.vletsBranches, List.map_append]
    exact append_sub (vlets_ren_block hρ b) (vlets_ren_branches hρ bs)
end

theorem vnames_map (l : List (String × String)) : vnames (l.map (rn2 p ρ)) = (vnames l).map (rn p ρ) := by
  induction l with
  | nil => rfl
  | cons xy l ih => simp [vnames] at ih ⊢; exact ih

theorem vkeys_map (l : List (String × String)) : vkeys (l.map (rn2 p ρ)) = (vkeys l).map (rn p ρ) := by
  simp [vkeys]

theorem vsrcs_map (l : List (String × String)) : vsrcs (l.map (rn2 p ρ)) = (vsrcs l).map (rn p ρ) := by
  simp [vsrcs, rn2]

/-! ### The sources at which a text may make an entry (`Stmt.vmade`, #3134) -/

theorem strVars_ren (f : Fn) (args : List Arg) :
    f.strVars (args.map (Arg.ren p ρ)) = (f.strVars args).map (rn p ρ) := by
  unfold Fn.strVars
  rw [List.zip_map_right, List.filterMap_map, List.map_filterMap]
  congr 1
  funext ⟨q, a⟩
  simp only [Function.comp_apply]
  by_cases hq : f.strFrom q = true
  · rcases a with ⟨k, a⟩ | n | ⟨g, caps⟩
    · cases a <;> simp [Arg.ren, Atom.ren, hq]
    · simp [Arg.ren, hq]
    · simp [Arg.ren, hq]
  · simp [hq]

theorem madeSrcs_ren (r : Rhs) : Rhs.madeSrcs p (Rhs.ren p ρ r) = (Rhs.madeSrcs p r).map (rn p ρ) := by
  unfold Rhs.madeSrcs
  rw [viewSrc_ren]
  cases hs : r.viewSrc? with
  | some y => rfl
  | none =>
    simp only [Option.map_none]
    cases r with
    | call c =>
      simp only [Rhs.ren, Call.ren]
      cases hv : c.viaVar
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases p.fns[c.callee]? with
        | none => rfl
        | some f =>
          simp only
          split
          · exact strVars_ren f c.args
          · rfl
      · simp
    | _ => rfl

theorem copyMade_ren (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) (r : Rhs) :
    Rhs.copyMade p (Rhs.ren p ρ r) = (Rhs.copyMade p r).map (rn p ρ) := by
  have hc : ∀ c : Call, Rhs.copyMade p (.call (Call.ren p ρ c)) = (Rhs.copyMade p (.call c)).map (rn p ρ) := fun c => by
    simp only [Rhs.copyMade, Call.ren]
    cases hv : c.viaVar
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases p.fns[c.callee]? with
      | none => rfl
      | some f =>
        have h1 := copyKeys_ren hρ f c
        have h2 := strVars_ren (p := p) (ρ := ρ) f c.args
        simp only [Call.ren, hv, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [h1, h2, List.flatMap_map, List.map_flatMap]
    · simp
  cases r with
  | call c => exact hc c
  | prop c => have := hc c; simpa [Rhs.copyMade, Rhs.ren] using this
  | try_ c => have := hc c; simpa [Rhs.copyMade, Rhs.ren] using this
  | _ => rfl

mutual
theorem vmade_ren_stmt (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) : ∀ s : Stmt,
    Stmt.vmade p (Stmt.ren p ρ s) ⊆ (Stmt.vmade p s).map (rn p ρ)
  | .let_ m pat t r => by
    simp only [Stmt.ren, Stmt.vmade, copyMade_ren hρ, List.map_append]
    refine append_sub ?_ (List.Subset.refl _)
    cases pat with
    | bind x => simp only [Pat.ren, madeSrcs_ren]; exact List.Subset.refl _
    | _ => simp only [Pat.ren]; exact List.nil_subset _
  | .if_ c t e => by
    simp only [Stmt.ren, Stmt.vmade, List.map_append]
    exact append_sub (vmade_ren_block hρ t) (vmade_ren_block hρ e)
  | .match_ a arms => by simp only [Stmt.ren, Stmt.vmade]; exact vmade_ren_arms hρ arms
  | .loop l b => by simp only [Stmt.ren, Stmt.vmade]; exact vmade_ren_block hρ b
  | .jp k ps b => by simp only [Stmt.ren, Stmt.vmade]; exact vmade_ren_block hρ b
  | .par bs => by simp only [Stmt.ren, Stmt.vmade]; exact vmade_ren_branches hρ bs
  | .assign pl r => by
    simp only [Stmt.ren, Stmt.vmade, Place.ren, List.isEmpty_map, hρ, copyMade_ren hρ, List.map_append]
    refine append_sub ?_ (List.Subset.refl _)
    split
    · simp only [madeSrcs_ren]; exact List.Subset.refl _
    · exact List.nil_subset _
  | .assert r | .rhs r => by
    simp only [Stmt.ren, Stmt.vmade, copyMade_ren hρ]; exact List.Subset.refl _
  | .break_ _ _ | .continue_ _ | .jump _ _ | .ret _ | .fail _ | .become _
  | .unreachable => List.nil_subset _

theorem vmade_ren_block (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) : ∀ b : Block,
    Block.vmade p (Block.ren p ρ b) ⊆ (Block.vmade p b).map (rn p ρ)
  | [] => List.nil_subset _
  | s :: ss => by
    simp only [Block.ren, Block.vmade, List.map_append]
    exact append_sub (vmade_ren_stmt hρ s) (vmade_ren_block hρ ss)

theorem vmade_ren_arms (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) : ∀ arms : List (Pat × Block),
    Stmt.vmadeArms p (Stmt.renArms p ρ arms) ⊆ (Stmt.vmadeArms p arms).map (rn p ρ)
  | [] => List.nil_subset _
  | (q, b) :: rest => by
    simp only [Stmt.renArms, Stmt.vmadeArms, List.map_append]
    exact append_sub (vmade_ren_block hρ b) (vmade_ren_arms hρ rest)

theorem vmade_ren_branches (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) : ∀ bs : List Block,
    Stmt.vmadeBranches p (Stmt.renBranches p ρ bs) ⊆ (Stmt.vmadeBranches p bs).map (rn p ρ)
  | [] => List.nil_subset _
  | b :: bs => by
    simp only [Stmt.renBranches, Stmt.vmadeBranches, List.map_append]
    exact append_sub (vmade_ren_block hρ b) (vmade_ren_branches hρ bs)
end

theorem strVars_fromVars {f : Fn} {args : List Arg} (h : y ∈ f.strVars args) : y ∈ f.fromVars args := by
  unfold Fn.strVars at h
  obtain ⟨⟨q, a⟩, hm, e⟩ := List.mem_filterMap.1 h
  unfold Fn.fromVars
  refine List.mem_filterMap.2 ⟨(q, a), hm, ?_⟩
  simp only at e ⊢
  split at e
  · rename_i hq
    have : f.from_.contains q.name = true := by
      simp only [Fn.strFrom, Bool.and_eq_true] at hq; exact hq.2
    rw [if_pos this]; exact e
  · cases e

theorem strVars_entSrcs {c : Call} {f : Fn} (h : y ∈ f.strVars c.args) : y ∈ c.entSrcs p f := by
  unfold Fn.strVars at h
  obtain ⟨⟨q, a⟩, hm, e⟩ := List.mem_filterMap.1 h
  unfold Call.entSrcs
  refine List.mem_filterMap.2 ⟨(q, a), hm, ?_⟩
  simp only at e
  split at e
  · rename_i hq
    rcases a with ⟨k, a⟩ | _ | _
    · cases a <;> simp only [Option.some.injEq, reduceCtorEq] at e
      subst e; simp [hq]
    · cases e
    · cases e
  · cases e

theorem madeSrcs_viewSrcs (r : Rhs) : Rhs.madeSrcs p r ⊆ Rhs.viewSrcs p r := by
  intro y hy
  unfold Rhs.madeSrcs at hy; unfold Rhs.viewSrcs
  cases hs : r.viewSrc? with
  | some z => rw [hs] at hy; exact hy
  | none =>
    rw [hs] at hy
    cases r with
    | call c =>
      simp only at hy ⊢
      cases hv : c.viaVar
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        cases hf : p.fns[c.callee]? with
        | none => rw [hf] at hy; cases hy
        | some f =>
          rw [hf] at hy; simp only at hy ⊢
          split at hy
          · rename_i hr; rw [if_pos hr]; exact strVars_fromVars hy
          · cases hy
      · simp [hv] at hy
    | _ => cases hy

theorem copyMade_srcs (r : Rhs) : Rhs.copyMade p r ⊆ vsrcs (Rhs.copyPairs p r) := by
  have hc : ∀ c : Call, Rhs.copyMade p (.call c) ⊆ vsrcs (Rhs.copyPairs p (.call c)) := fun c y hy => by
    simp only [Rhs.copyMade, Rhs.copyPairs] at hy ⊢
    split at hy
    · cases hy
    · rename_i hv
      rw [if_neg hv]
      split at hy
      · rename_i f hf
        obtain ⟨w, hw, hy⟩ := List.mem_flatMap.1 hy
        exact List.mem_map.2 ⟨(w, y), List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨y, strVars_entSrcs hy, rfl⟩⟩, rfl⟩
      · cases hy
  cases r with
  | call c => exact hc c
  | prop c => exact hc c
  | try_ c => exact hc c
  | _ => intro y hy; cases hy

mutual
theorem vmade_srcs_stmt : ∀ s : Stmt, Stmt.vmade p s ⊆ vsrcs (Stmt.vlets p s)
  | .let_ m pat t r => by
    simp only [Stmt.vmade, Stmt.vlets, vsrcs, List.map_append]
    refine append_sub ?_ (copyMade_srcs r)
    cases pat with
    | bind x =>
      simp only [List.map_map]
      intro y hy
      exact List.mem_map.2 ⟨y, List.mem_append_left _ (madeSrcs_viewSrcs r hy), rfl⟩
    | _ => exact List.nil_subset _
  | .assign pl r => by
    simp only [Stmt.vmade, Stmt.vlets, vsrcs, List.map_append]
    refine append_sub ?_ (copyMade_srcs r)
    split
    · simp only [List.map_map]
      intro y hy
      exact List.mem_map.2 ⟨y, List.mem_append_left _ (madeSrcs_viewSrcs r hy), rfl⟩
    · exact List.nil_subset _
  | .assert r | .rhs r => by simp only [Stmt.vmade, Stmt.vlets]; exact copyMade_srcs r
  | .if_ c t e => by
    simp only [Stmt.vmade, Stmt.vlets, vsrcs, List.map_append]
    exact append_sub (vmade_srcs_block t) (vmade_srcs_block e)
  | .match_ a arms => by simp only [Stmt.vmade, Stmt.vlets]; exact vmade_srcs_arms a arms
  | .loop l b => by simp only [Stmt.vmade, Stmt.vlets]; exact vmade_srcs_block b
  | .jp k ps b => by simp only [Stmt.vmade, Stmt.vlets]; exact vmade_srcs_block b
  | .par bs => by simp only [Stmt.vmade, Stmt.vlets]; exact vmade_srcs_branches bs
  | .break_ _ _ | .continue_ _ | .jump _ _ | .ret _ | .fail _ | .become _
  | .unreachable => List.nil_subset _

theorem vmade_srcs_block : ∀ b : Block, Block.vmade p b ⊆ vsrcs (Block.vlets p b)
  | [] => List.nil_subset _
  | s :: ss => by
    simp only [Block.vmade, Block.vlets, vsrcs, List.map_append]
    exact append_sub (vmade_srcs_stmt s) (vmade_srcs_block ss)

theorem vmade_srcs_arms (a : Atom) : ∀ arms : List (Pat × Block),
    Stmt.vmadeArms p arms ⊆ vsrcs (Stmt.vletsArms p a arms)
  | [] => List.nil_subset _
  | (q, b) :: rest => by
    simp only [Stmt.vmadeArms, Stmt.vletsArms, vsrcs, List.map_append]
    exact append_sub ((vmade_srcs_block b).trans (List.subset_append_right _ _)) (vmade_srcs_arms a rest)

theorem vmade_srcs_branches : ∀ bs : List Block, Stmt.vmadeBranches p bs ⊆ vsrcs (Stmt.vletsBranches p bs)
  | [] => List.nil_subset _
  | b :: bs => by
    simp only [Stmt.vmadeBranches, Stmt.vletsBranches, vsrcs, List.map_append]
    exact append_sub (vmade_srcs_block b) (vmade_srcs_branches bs)
end

theorem jpsVmade_srcs (jps : List (String × (List String × Block))) : jpsVmade p jps ⊆ vsrcs (jpsVlets p jps) := by
  intro y hy
  obtain ⟨j, hj, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 (vmade_srcs_block _ hy)
  exact List.mem_map.2 ⟨xy, List.mem_flatMap.2 ⟨j, hj, hxy⟩, rfl⟩

/-- A name of a view `let`: not a nullary variant, not `out`. -/
def NoOut (p : Prog) (z : String) : Prop := p.nul z = false ∧ z ≠ "out"

/-- A view a clean tuple or `Some` pattern copies out (`Pat.unpackPairs`, #3806 item 2) and the
variable it copies it from: distinct, neither `out` nor a nullary variant. -/
theorem vletOk_unpack (hv : vletOk p pat t r = true) (h : (x, y) ∈ Pat.unpackPairs t pat r) :
    x ≠ y ∧ NoOut p x ∧ NoOut p y := by
  have key : (x != y && x != "out" && y != "out" && !p.nul x && !p.nul y) = true := by
    cases pat with
    | bind => simp at h
    | _ => simp only [vletOk, List.all_eq_true] at hv; exact hv _ h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at key
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := key
  exact ⟨h1, ⟨h4, h2⟩, ⟨h5, h3⟩⟩

theorem copyPairs_noOut {r : Rhs} (hc : r.clean p = true) : ∀ z ∈ vnames (Rhs.copyPairs p r), NoOut p z := by
  have key : ∀ c : Call, c.clean p = true → ∀ z ∈ vnames (Rhs.copyPairs p (.call c)), NoOut p z := by
    intro c hc z hz
    obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
    cases hv : c.viaVar
    · simp only [Call.clean, hv, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
      have h := List.all_eq_true.1 hc.1.2 xy hxy
      obtain ⟨w, x⟩ := xy
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
      rcases e with rfl | rfl
      · exact ⟨h.1.2, h.1.1.1⟩
      · exact ⟨h.2, h.1.1.2⟩
    · simp [Rhs.copyPairs, hv] at hxy
  cases r with
  | call c => exact key c hc
  | prop c => exact key c hc
  | try_ c => exact key c hc
  | _ => intro z hz; simp [Rhs.copyPairs, vnames] at hz

mutual
theorem vlets_nonnul_stmt : ∀ s : Stmt, Stmt.clean p io s = true → ∀ z ∈ vnames (Stmt.vlets p s), NoOut p z
  | .let_ m pat t r, hc, z, hz => by
    simp only [Stmt.clean, Bool.and_eq_true] at hc
    have hv := hc.1.2
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    rotate_left
    · exact copyPairs_noOut hc.1.1 z hz
    cases pat with
    | bind x =>
      simp only at hz
      simp only [vletOk, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hv
      obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxy
      have hv := hv y hy
      rcases e with rfl | rfl
      · exact ⟨hv.1.2, hv.1.1.1.2⟩
      · exact ⟨hv.2, hv.1.1.2⟩
    | _ =>
      simp only at hz
      obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
      obtain ⟨-, h1, h2⟩ := vletOk_unpack hv hxy
      rcases e with rfl | rfl
      · exact h1
      · exact h2
  | .if_ c t e, hc, z, hz => by
    simp only [Stmt.clean, Bool.and_eq_true] at hc
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact vlets_nonnul_block t hc.1.1.1 z hz
    · exact vlets_nonnul_block e hc.1.1.2 z hz
  | .match_ a arms, hc, z, hz => vlets_nonnul_arms a arms hc z hz
  | .loop l b, hc, z, hz => by
    simp only [Stmt.clean, Bool.and_eq_true] at hc; exact vlets_nonnul_block b hc.1 z hz
  | .jp k ps b, hc, z, hz => by
    simp only [Stmt.clean, Bool.and_eq_true] at hc; exact vlets_nonnul_block b hc.1.2 z hz
  | .par bs, hc, z, hz => by
    simp only [Stmt.clean, Bool.and_eq_true] at hc; exact vlets_nonnul_branches bs hc.1 z hz
  | .assign pl r, hc, z, hz => by
    simp only [Stmt.clean, Bool.and_eq_true] at hc
    have hv := hc.1.2
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    rotate_left
    · exact copyPairs_noOut hc.1.1 z hz
    split at hz
    · rename_i hm
      obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxy
      have hne : (Rhs.letSrcs p (tyName "StrView") r).isEmpty = false :=
        List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hy)
      simp only [vassignOk, hm, hne, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne,
        ne_eq] at hv
      obtain ⟨⟨hs, ho⟩, hn⟩ := hv y hy
      rcases e with rfl | rfl
      · exact ⟨hn, ho⟩
      · rcases hs with rfl | ⟨⟨-, hyo⟩, hyn⟩
        · exact ⟨hn, ho⟩
        · exact ⟨hyn, hyo⟩
    · simp [vnames] at hz
  | .assert r, hc, z, hz | .rhs r, hc, z, hz => by
    simp only [Stmt.clean] at hc; simp only [Stmt.vlets] at hz; exact copyPairs_noOut hc z hz
  | .break_ _ _, _, z, hz | .continue_ _, _, z, hz | .jump _ _, _, z, hz
  | .ret _, _, z, hz | .fail _, _, z, hz | .become _, _, z, hz
  | .unreachable, _, z, hz => by simp [Stmt.vlets, vnames] at hz

theorem vlets_nonnul_block : ∀ b : Block, Block.clean p io b = true → ∀ z ∈ vnames (Block.vlets p b), NoOut p z
  | [], _, z, hz => by simp [Block.vlets, vnames] at hz
  | s :: ss, hc, z, hz => by
    simp only [Block.clean, Bool.and_eq_true] at hc
    simp only [Block.vlets, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact vlets_nonnul_stmt s hc.1.1 z hz
    · exact vlets_nonnul_block ss hc.1.2 z hz

theorem vlets_nonnul_arms (a : Atom) : ∀ arms : List (Pat × Block), Stmt.cleanArms p io a arms = true →
    ∀ z ∈ vnames (Stmt.vletsArms p a arms), NoOut p z
  | [], _, z, hz => by simp [Stmt.vletsArms, vnames] at hz
  | (q, b) :: rest, hc, z, hz => by
    simp only [Stmt.cleanArms, Bool.and_eq_true] at hc
    simp only [Stmt.vletsArms, vnames_append, List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · have hk := hc.1.1.2
      simp only [Prog.armClean] at hk
      cases h : p.armLet a q with
      | none => simp [h, vnames, Prog.armPairs] at hz
      | some w =>
        simp only [h, armStmt_vletOk h, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hk
        obtain ⟨xy, hxy, e⟩ := mem_vnames.1 hz
        simp only [Prog.armPairs, h, List.mem_map] at hxy
        obtain ⟨x, hx, rfl⟩ := hxy
        have hv := hk.1 x hx
        rcases e with rfl | rfl
        · exact ⟨hv.1.2, hv.1.1.1.2⟩
        · exact ⟨hv.2, hv.1.1.2⟩
    · exact vlets_nonnul_block b hc.1.1.1 z hz
    · exact vlets_nonnul_arms a rest hc.2 z hz

theorem vlets_nonnul_branches : ∀ bs : List Block, Stmt.cleanBranches p io bs = true →
    ∀ z ∈ vnames (Stmt.vletsBranches p bs), NoOut p z
  | [], _, z, hz => by simp [Stmt.vletsBranches, vnames] at hz
  | b :: bs, hc, z, hz => by
    simp only [Stmt.cleanBranches, Bool.and_eq_true] at hc
    simp only [Stmt.vletsBranches, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact vlets_nonnul_block b hc.1 z hz
    · exact vlets_nonnul_branches bs hc.2 z hz
end

/-- What `Fn.clean` says of the views a function makes. -/
theorem Fn.clean_views {f : Fn} (hf : f.clean p = true) :
    (∀ z ∈ vnames (Block.vlets p f.body), p.nul z = false) ∧
      (∀ xy ∈ Block.vlets p f.body, xy.1 ∉ f.params.map (·.name) ∨ p.mv xy.1 = true) ∧ Block.jpsKeep p f.body = true ∧
      (∀ x ∈ vnames (Block.vlets p f.body), f.ensures.all (Rhs.noWrite x) = true) ∧
      "out" ∉ vnames (Block.vlets p f.body) := by
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true, List.all_eq_true] at hf
  have hf := hf.1
  refine ⟨fun z hz => (vlets_nonnul_block _ hf.1.2 z hz).1, fun xy hxy => ?_, hf.2.1.1.1.1,
    fun x hx => List.all_eq_true.2 (hf.2.1.1.2 x hx), fun hm => (vlets_nonnul_block _ hf.1.2 _ hm).2 rfl⟩
  by_cases hm : xy.1 ∈ f.params.map (·.name)
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    have := hf.2.1.1.1.2 xy hxy q hq
    simp only [e, bne_self_eq_false, Bool.false_or] at this
    simp only [Param.viewIn, Bool.and_eq_true] at this
    exact .inr (e ▸ this.2)
  · exact .inl hm

/-- A view a clean function makes is a variable of its own, or a parameter that may hold a view,
which a call passes by copy. -/
theorem Fn.clean_vkeys {f : Fn} (hf : f.clean p = true) :
    ∀ xy ∈ Block.vlets p f.body, xy.1 ∉ f.params.map (·.name) ∨ p.mv xy.1 = true :=
  (Fn.clean_views hf).2.1

/-- A clean function keeps the parameters a direct call passes as views of its arguments, a `let`
parameter of view type but for passing it on through a `become` (`Fn.keepsV`, #3134). -/
theorem Fn.clean_borrows {f : Fn} (hf : f.clean p = true) {q : Param} (hq : q ∈ f.params) (hv : f.borrows q = true) :
    f.keeps q.name = true ∨ f.keepsV p q.name = true := by
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true, List.all_eq_true] at hf
  have := hf.1.2.1.2 q hq
  simp only [hv, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at this
  exact this.elim .inl fun h => .inr h.2

/-- A clean function's `inout` parameter that may hold a view is one a call passes by copy
(`Param.viewIn`). -/
theorem Fn.clean_inoutMv {f : Fn} (hf : f.clean p = true) {q : Param} (hq : q ∈ f.params) (hi : q.conv = .inout)
    (hm : p.mv q.name = true) : q.viewIn p = true := by
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true, List.all_eq_true] at hf
  have h2 := hf.1.2.2 q hq
  have h1 := h2.1
  rw [hi, hm] at h1
  simpa [show (Conv.inout != Conv.inout) = false from rfl] using h1

/-- A clean function keeps, but for re-pointing it, each `inout` parameter a call passes by copy
(`Fn.keepsV`). -/
theorem Fn.clean_keepsV {f : Fn} (hf : f.clean p = true) {q : Param} (hq : q ∈ f.params) (hv : q.viewIn p = true) :
    f.keepsV p q.name = true := by
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true, List.all_eq_true] at hf
  have h2 := hf.1.2.2 q hq
  simp only [Bool.and_eq_true] at h2
  have := h2.2
  simpa [hv] using this

theorem copyOut_rview' {srcs : List String} : (copyOut srcs G kz).rview = G.rview := by
  unfold copyOut; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem copyEnd_rview {srcs : List String} {cs : List (String × String)} (r : Res Value) :
    (copyEnd srcs cs r).st.rview = r.st.rview := by
  have h : ∀ (cs : List (String × String)) (G : St), (cs.foldl (copyOut srcs) G).rview = G.rview := by
    intro cs; induction cs with
    | nil => intro _; rfl
    | cons kz cs ih => intro G; rw [List.foldl_cons, ih, copyOut_rview']
  unfold copyEnd; split <;> simp [Res.st, h]

/-- Ending a call that passes nothing by copy changes nothing. -/
theorem copyEnd_nil (srcs : List String) (r : Res Value) : copyEnd srcs [] r = r := by
  unfold copyEnd; split <;> rfl

theorem copyBack_vk (st : St) (kz : String × String) : (copyBack st kz).views = st.views ∧ (copyBack st kz).next = st.next := by
  unfold copyBack; split <;> exact ⟨rfl, rfl⟩

theorem copyBacks_vk : ∀ (cs : List (String × String)) (st : St),
    (cs.foldl copyBack st).views = st.views ∧ (cs.foldl copyBack st).next = st.next
  | [], _ => ⟨rfl, rfl⟩
  | kz :: cs, st => by
    obtain ⟨h1, h2⟩ := copyBacks_vk cs (copyBack st kz)
    exact ⟨h1.trans (copyBack_vk st kz).1, h2.trans (copyBack_vk st kz).2⟩

/-- The copies a call through a closure makes when it ends change no entry. -/
theorem copyBackEnd_st (cs : List (String × String)) (r : Res Value) :
    (copyBackEnd cs r).st.views = r.st.views ∧ (copyBackEnd cs r).st.next = r.st.next := by
  unfold copyBackEnd; split
  · exact copyBacks_vk _ _
  · exact copyBacks_vk _ _
  · exact ⟨rfl, rfl⟩

theorem passOut_vk (st : St) (kz : String × String) : (passOut st kz).next = st.next ∧
    ∀ k, (passOut st kz).views[k]? ≠ st.views[k]? → k = kz.1 := by
  unfold passOut; split
  · exact ⟨rfl, fun _ h => (h rfl).elim⟩
  · refine ⟨rfl, fun k hk => Classical.byContradiction fun hne => hk ?_⟩
    show (st.views.erase kz.1)[k]? = _
    rw [Std.HashMap.getElem?_erase]
    simp [Ne.symm hne]

theorem passOuts_vk : ∀ (cs : List (String × String)) (st : St), (cs.foldl passOut st).next = st.next ∧
    ∀ k, (cs.foldl passOut st).views[k]? ≠ st.views[k]? → ∃ z, (k, z) ∈ cs
  | [], _ => ⟨rfl, fun _ h => (h rfl).elim⟩
  | kz :: cs, st => by
    obtain ⟨h1, h2⟩ := passOuts_vk cs (passOut st kz)
    obtain ⟨g1, g2⟩ := passOut_vk st kz
    refine ⟨h1.trans g1, fun k hk => ?_⟩
    by_cases e : (passOut st kz).views[k]? = st.views[k]?
    · obtain ⟨z, hz⟩ := h2 k (by rwa [e])
      exact ⟨z, List.mem_cons_of_mem _ hz⟩
    · refine ⟨kz.2, ?_⟩
      rw [g2 k e]
      exact List.mem_cons_self

/-- What a `become` hands back changes an entry only at the frame's locations it copies to. -/
theorem passEnd_vk (cs : List (String × String)) (r : Res Value) : (passEnd cs r).st.next = r.st.next ∧
    ∀ k, (passEnd cs r).st.views[k]? ≠ r.st.views[k]? → ∃ z, (k, z) ∈ cs := by
  unfold passEnd; split
  · exact passOuts_vk _ _
  · exact passOuts_vk _ _
  · exact ⟨rfl, fun _ h => (h rfl).elim⟩

/-- The locations of the parameters of a frame of `f` that have no location of the caller's
(`tgt`): a bound on where a `become` hands back by copy. `becomeCopies` hands back only `inout`
parameters, so this set may also hold `let` ones. -/
def BecKeys (f : Fn) (tgt : List (Option String)) (ρ : String → String) (k : String) : Prop :=
  ∃ q, (q, none) ∈ f.params.zip tgt ∧ k = ρ q.name

theorem becomeCopies_mem {f g : Fn} {tgt : List (Option String)} {ρ : String → String} {m : Nat} {k z : String}
    (h : (k, z) ∈ becomeCopies f tgt ρ g m) : BecKeys f tgt ρ k := by
  obtain ⟨⟨⟨q, t⟩, q'⟩, hm, e⟩ := List.mem_filterMap.1 h
  simp only at e
  split at e
  · rename_i hc
    cases e
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    exact ⟨q, by rw [← hc.2]; exact (List.of_mem_zip hm).1, rfl⟩
  · cases e

theorem Fn.clean_names {f : Fn} (hf : f.clean p = true) : (f.params.map (·.name)).Nodup := by
  simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.1.1.1.1.1.1.2

theorem lookup_names : ∀ {ps : List Param} {ts : List (Option String)} {q : Param} {t : Option String},
    (ps.map (·.name)).Nodup → (q, t) ∈ ps.zip ts → ((ps.map (·.name)).zip ts).lookup q.name = some t
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | q' :: ps, t' :: ts, q, t, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, List.zip_cons_cons, lookup_cons']
    rcases List.mem_cons.1 h with e | h
    · cases e; rw [if_pos rfl]
    · have hne : q.name ≠ q'.name := fun e => hn.1 (e ▸ List.mem_map.2 ⟨q, (List.of_mem_zip h).1, rfl⟩)
      rw [if_neg hne]
      exact lookup_names hn.2 h

/-- An `inout` parameter with no location of the caller's is at the frame's own location. -/
theorem frameRen_none {f : Fn} {tgt : List (Option String)} {q : Param} (hn : (f.params.map (·.name)).Nodup)
    (hq : (q, none) ∈ f.params.zip tgt) : frameRen f tgt n q.name = key n q.name := by
  unfold frameRen; rw [lookup_names hn hq]; rfl

theorem frameRen_mv {f : Fn} (ht : TgtFree p f tgt) (x : String) : p.mv (rn p (frameRen f tgt n) x) = p.mv x := by
  unfold rn; split
  · rfl
  unfold frameRen
  cases h : ((f.params.map (·.name)).zip tgt).lookup x with
  | none => simp [mv_key]
  | some o =>
    cases o with
    | none => simp [mv_key]
    | some k =>
      have hm := lookup_mem h
      rw [List.zip_map_left] at hm
      obtain ⟨⟨q, t⟩, hq, e⟩ := List.mem_map.1 hm
      simp only [Prod.map, id, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have := ht q k hq
      simp [this.1, this.2]

/-- A name that may hold a view stands for a location of the frame: no `inout` location of the
caller takes it (`TgtFree`), so an `inout` parameter of view type is one the call passes by copy. -/
theorem frameRen_mvLocal {f : Fn} (ht : TgtFree p f tgt) (h : p.mv x = true) : frameRen f tgt n x = key n x := by
  unfold frameRen
  cases hl : ((f.params.map (·.name)).zip tgt).lookup x with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some k =>
      have hm := lookup_mem hl
      rw [List.zip_map_left] at hm
      obtain ⟨⟨q, t⟩, hq, e⟩ := List.mem_map.1 hm
      simp only [Prod.map, id, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have := (ht q k hq).2
      rw [h] at this; cases this

theorem frameRen_local {f : Fn} (h : x ∉ f.params.map (·.name)) : frameRen f tgt n x = key n x := by
  unfold frameRen
  rw [lookup_none (fun hm => h (by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hm
    exact (List.of_mem_zip hab).1))]
  rfl

/-! ## How a run changes the view table -/

/-- From `G` to `G'` the frame counter only grows, and the view table changes only at locations
`S` holds and at locations of frames started in between. -/
def VStep (S : String → Prop) (G G' : St) : Prop :=
  G.next ≤ G'.next ∧ ∀ k, G'.views[k]? ≠ G.views[k]? → S k ∨ (¬Keyed k G.next ∧ Keyed k G'.next)

theorem VStep.refl : VStep S G G := ⟨Nat.le_refl _, fun _ h => (h rfl).elim⟩

theorem VStep.of_eq (hv : G'.views = G.views) (hn : G.next ≤ G'.next) : VStep S G G' :=
  ⟨hn, fun _ h => (h (by rw [hv])).elim⟩

theorem VStep.of_vk (h : G'.views = G.views ∧ G'.next = G.next) : VStep S G G' :=
  VStep.of_eq h.1 (Nat.le_of_eq h.2.symm)

theorem VStep.trans (h1 : VStep S G G') (h2 : VStep S G' G'') : VStep S G G'' := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun k hk => ?_⟩
  by_cases e : G'.views[k]? = G.views[k]?
  · rcases h2.2 k (by rwa [e]) with h | ⟨h3, h4⟩
    · exact .inl h
    · exact .inr ⟨fun hk' => h3 (hk'.mono h1.1), h4⟩
  · rcases h1.2 k e with h | ⟨h3, h4⟩
    · exact .inl h
    · exact .inr ⟨h3, h4.mono h2.1⟩

theorem VStep.mono (h : VStep S G G') (hs : ∀ k, S k → S' k) : VStep S' G G' :=
  ⟨h.1, fun k hk => (h.2 k hk).imp (hs k) id⟩

theorem VStep.drop (h : VStep S G G') (hs : ∀ k, S k → ¬Keyed k G.next ∧ Keyed k G'.next) :
    VStep (fun _ => False) G G' :=
  ⟨h.1, fun k hk => (h.2 k hk).elim (fun h => .inr (hs k h)) .inr⟩

theorem VStep.keep (h : VStep (fun _ => False) G G') (hk : Keyed k G.next) : G'.views[k]? = G.views[k]? :=
  Classical.byContradiction fun e => by
    rcases h.2 k e with h | ⟨h, -⟩
    · exact h
    · exact h hk

theorem VStep.of_ok {m : M α} (e : m s = .ok a s') (h : VK m) : VStep S s s' :=
  VStep.of_vk (by have := h s; rw [e] at this; exact this)

theorem VStep.of_err {m : M α} (e : m s = .err x s') (h : VK m) : VStep S s s' :=
  VStep.of_vk (by have := h s; rw [e] at this; exact this)

/-- Within a frame: an entry at a location of the frames started before frame `n` is the one in
`G`, or is at a name in `K` and points at a name in `M` or where an entry in `G` at a name in `N`
points. -/
def VNew (n : Nat) (K N M : List String) (G G' : St) : Prop :=
  ∀ k e, Keyed k n → G'.views[k]? = some e → G.views[k]? = some e ∨
    (k ∈ K ∧ (e.1 ∈ M ∨ ∃ k' ∈ N, ∃ e', G.views[k']? = some e' ∧ e'.1 = e.1))

theorem VNew.of_keep (h : ∀ k, Keyed k n → G'.views[k]? = G.views[k]?) : VNew n K N D G G' :=
  fun k e hk he => .inl (by rw [← h k hk]; exact he)

theorem VNew.trans (hN : ∀ z ∈ N, Keyed z n) (h1 : VNew n K N D G G') (h2 : VNew n K N D G' G'') :
    VNew n K N D G G'' := by
  intro k e hk he
  rcases h2 k e hk he with h | ⟨hkN, h⟩
  · exact h1 k e hk h
  · refine .inr ⟨hkN, ?_⟩
    rcases h with h | ⟨k', hk', e', he', he1⟩
    · exact .inl h
    · rcases h1 k' e' (hN k' hk') he' with h | ⟨-, h⟩
      · exact .inr ⟨k', hk', e', h, he1⟩
      · rw [← he1]; exact h

/-- A run of text that makes the views `L`, within a frame, where an entry it makes at a view of
`L` points at a name of `Ms` or where an entry at a source of `L` pointed: `Ms` holds the sources
at which the text may make an entry (`Stmt.vmade`), and every other entry it records copies a
source's own (#3134). -/
def FStepM (L : List (String × String)) (Ms : List String) (G G' : St) : Prop :=
  VStep (· ∈ vkeys L) G G' ∧
    ∀ n K N M, n ≤ G.next → (∀ z ∈ N, Keyed z n) → (∀ z ∈ vkeys L, z ∈ K) → (∀ z ∈ vsrcs L, z ∈ N) →
      (∀ z ∈ Ms, z ∈ M) → VNew n K N M G G'

/-- A run of text that makes the views `L`, any source of which may get an entry made at it. -/
abbrev FStep (L : List (String × String)) (G G' : St) : Prop := FStepM L (vsrcs L) G G'

theorem FStepM.refl : FStepM L Ms G G := ⟨VStep.refl, fun _ _ _ _ _ _ _ _ _ => VNew.of_keep fun _ _ => rfl⟩

theorem FStepM.of_call (h : VStep (fun _ => False) G G') : FStepM L Ms G G' :=
  ⟨h.mono fun _ e => e.elim, fun _ _ _ _ hn _ _ _ _ => VNew.of_keep fun _ hk => h.keep (hk.mono hn)⟩

theorem FStepM.of_vk (h : G'.views = G.views ∧ G'.next = G.next) : FStepM L Ms G G' :=
  FStepM.of_call (VStep.of_vk h)

theorem FStepM.mono (h : FStepM L Ms G G') (hl : L ⊆ L') (hm : Ms ⊆ Ms') : FStepM L' Ms' G G' :=
  ⟨h.1.mono fun _ hk => vkeys_mono hl hk, fun n K N M hn hN hK hL hM =>
    h.2 n K N M hn hN (fun z hz => hK z (vkeys_mono hl hz)) (fun z hz => hL z (vsrcs_mono hl hz))
      fun z hz => hM z (hm hz)⟩

theorem FStepM.trans (h1 : FStepM L Ms G G') (h2 : FStepM L Ms G' G'') : FStepM L Ms G G'' :=
  ⟨h1.1.trans h2.1, fun n K N M hn hN hK hL hM =>
    (h1.2 n K N M hn hN hK hL hM).trans hN (h2.2 n K N M (Nat.le_trans hn h1.1.1) hN hK hL hM)⟩

theorem FStepM.call_l (h1 : VStep (fun _ => False) G G') (h2 : FStepM L Ms G' G'') : FStepM L Ms G G'' :=
  (FStepM.of_call h1).trans h2

theorem FStepM.call_r (h1 : FStepM L Ms G G') (h2 : VStep (fun _ => False) G' G'') : FStepM L Ms G G'' :=
  h1.trans (FStepM.of_call h2)

/-- Forgetting which sources the text made entries at, where each is a source of `L`. -/
theorem FStepM.all (h : FStepM L Ms G G') (hm : ∀ z ∈ Ms, z ∈ vsrcs L) : FStep L G G' :=
  h.mono (List.Subset.refl _) hm

theorem FStep.refl : FStep L G G := FStepM.refl

theorem FStep.of_call (h : VStep (fun _ => False) G G') : FStep L G G' := FStepM.of_call h

theorem FStep.of_vk (h : G'.views = G.views ∧ G'.next = G.next) : FStep L G G' := FStepM.of_vk h

theorem FStep.mono (h : FStep L G G') (hl : L ⊆ L') : FStep L' G G' :=
  FStepM.mono h hl fun _ hz => vsrcs_mono hl hz

theorem FStep.trans (h1 : FStep L G G') (h2 : FStep L G' G'') : FStep L G G'' := FStepM.trans h1 h2

theorem FStep.call_l (h1 : VStep (fun _ => False) G G') (h2 : FStep L G' G'') : FStep L G G'' :=
  FStepM.call_l h1 h2

theorem FStep.call_r (h1 : FStep L G G') (h2 : VStep (fun _ => False) G' G'') : FStep L G G'' :=
  FStepM.call_r h1 h2

/-! ### Where a run leaves a view's entry, in order (`VSum`, #3134) -/

theorem mem_vprod {ks ms : List String} {xy : String × String} : xy ∈ vprod ks ms ↔ xy.1 ∈ ks ∧ xy.2 ∈ ms := by
  obtain ⟨k, u⟩ := xy
  simp only [vprod, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk, u', hu, rfl, rfl⟩; exact ⟨hk, hu⟩
  · rintro ⟨hk, hu⟩; exact ⟨k, hk, u, hu, rfl, rfl⟩

theorem mem_vcomp {C R : List (String × String)} : (k, u) ∈ vcomp C R ↔ ∃ m, (k, m) ∈ C ∧ (m, u) ∈ R := by
  simp only [vcomp, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k', m⟩, hkm, ⟨m', u'⟩, ⟨hmu, e⟩, rfl, rfl⟩
    simp only at e; subst e; exact ⟨_, hkm, hmu⟩
  · rintro ⟨m, hkm, hmu⟩; exact ⟨(k, m), hkm, (m, u), ⟨hmu, rfl⟩, rfl, rfl⟩

theorem vcomp_mono {C C' R R' : List (String × String)} (hC : C ⊆ C') (hR : R ⊆ R') : vcomp C R ⊆ vcomp C' R' :=
  fun ⟨_, _⟩ h => by
    obtain ⟨m, h1, h2⟩ := mem_vcomp.1 h; exact mem_vcomp.2 ⟨m, hC h1, hR h2⟩

theorem vcomp_nil_l (R : List (String × String)) : vcomp [] R = [] := rfl

theorem vcomp_nil_r (C : List (String × String)) : vcomp C [] = [] := by
  simp [vcomp]

/-- Erasing repeats keeps every element (Lean core has no such lemma). -/
theorem mem_eraseDups [BEq α] [LawfulBEq α] {a : α} {l : List α} : a ∈ l.eraseDups ↔ a ∈ l := by
  match l with
  | [] => simp
  | b :: bs =>
    have : (bs.filter fun c => !c == b).length < bs.length + 1 := Nat.lt_add_one_of_le (List.length_filter_le _ bs)
    rw [List.eraseDups_cons, List.mem_cons, List.mem_cons, mem_eraseDups, List.mem_filter]
    by_cases h : a = b <;> simp [h]
termination_by l.length

end YanCore.Ref

namespace YanCore.VSum

open YanCore.Ref

/-- The pairs of `a` are pairs of `b`. -/
def Le (a b : VSum) : Prop := a.made ⊆ b.made ∧ a.copy ⊆ b.copy

/-- `a` with its pairs renamed. -/
def map (f : String × String → String × String) (a : VSum) : VSum := ⟨a.made.map f, a.copy.map f⟩

theorem Le.refl (a : VSum) : a.Le a := ⟨List.Subset.refl _, List.Subset.refl _⟩

theorem Le.trans {a b c : VSum} (h1 : a.Le b) (h2 : b.Le c) : a.Le c := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem nil_le (a : VSum) : nil.Le a := ⟨List.nil_subset _, List.nil_subset _⟩

/-- Erasing repeats keeps every pair (`norm`): the facts below are about the pairs, so each holds
of `union` and `seq` as of the lists they erase repeats from. -/
theorem le_norm (a : VSum) : a.Le a.norm := ⟨fun _ h => mem_eraseDups.2 h, fun _ h => mem_eraseDups.2 h⟩

theorem norm_le (a : VSum) : a.norm.Le a := ⟨fun _ h => mem_eraseDups.1 h, fun _ h => mem_eraseDups.1 h⟩

/-- The pairs of a run of `a` then one of `b`, before repeats are erased. -/
theorem seq_le_raw {a b : VSum} :
    (a.seq b).Le ⟨a.made ++ b.made ++ vcomp b.copy a.made, a.copy ++ b.copy ++ vcomp b.copy a.copy⟩ := norm_le _

theorem raw_le_seq {a b : VSum} :
    VSum.Le ⟨a.made ++ b.made ++ vcomp b.copy a.made, a.copy ++ b.copy ++ vcomp b.copy a.copy⟩ (a.seq b) := le_norm _

theorem union_le_raw {a b : VSum} : (a.union b).Le ⟨a.made ++ b.made, a.copy ++ b.copy⟩ := norm_le _

theorem raw_le_union {a b : VSum} : VSum.Le ⟨a.made ++ b.made, a.copy ++ b.copy⟩ (a.union b) := le_norm _

theorem le_union_l {a b : VSum} : a.Le (a.union b) :=
  Le.trans ⟨List.subset_append_left _ _, List.subset_append_left _ _⟩ raw_le_union

theorem le_union_r {a b : VSum} : b.Le (a.union b) :=
  Le.trans ⟨List.subset_append_right _ _, List.subset_append_right _ _⟩ raw_le_union

theorem union_le {a b c : VSum} (h1 : a.Le c) (h2 : b.Le c) : (a.union b).Le c :=
  union_le_raw.trans ⟨List.append_subset.2 ⟨h1.1, h2.1⟩, List.append_subset.2 ⟨h1.2, h2.2⟩⟩

theorem le_seq_l {a b : VSum} : a.Le (a.seq b) :=
  Le.trans ⟨(List.subset_append_left _ _).trans (List.subset_append_left _ _),
    (List.subset_append_left _ _).trans (List.subset_append_left _ _)⟩ raw_le_seq

theorem le_seq_r {a b : VSum} : b.Le (a.seq b) :=
  Le.trans ⟨(List.subset_append_right _ _).trans (List.subset_append_left _ _),
    (List.subset_append_right _ _).trans (List.subset_append_left _ _)⟩ raw_le_seq

theorem seq_mono {a a' b b' : VSum} (ha : a.Le a') (hb : b.Le b') : (a.seq b).Le (a'.seq b') :=
  seq_le_raw.trans (Le.trans ⟨append_sub (append_sub ha.1 hb.1) (vcomp_mono hb.2 ha.1),
    append_sub (append_sub ha.2 hb.2) (vcomp_mono hb.2 ha.2)⟩ raw_le_seq)

theorem seq_nil (a : VSum) : (a.seq nil).Le a := by
  refine seq_le_raw.trans ?_
  simp only [Le, nil, vcomp_nil_l, List.append_nil]; exact ⟨List.Subset.refl _, List.Subset.refl _⟩

theorem nil_seq (a : VSum) : (nil.seq a).Le a := by
  refine seq_le_raw.trans ?_
  simp only [Le, nil, vcomp_nil_r, List.append_nil, List.nil_append]
  exact ⟨List.Subset.refl _, List.Subset.refl _⟩

theorem prod_mono {L L' : List (String × String)} {Ms Ms' : List String} (hl : L ⊆ L') (hm : Ms ⊆ Ms') :
    (prod L Ms).Le (prod L' Ms') :=
  ⟨fun _ h => mem_vprod.2 ⟨vkeys_mono hl (mem_vprod.1 h).1, hm (mem_vprod.1 h).2⟩,
    fun _ h => mem_vprod.2 ⟨vkeys_mono hl (mem_vprod.1 h).1, vsrcs_mono hl (mem_vprod.1 h).2⟩⟩

/-- A run that may make anything of `L` and `Ms`, twice, may make nothing more. -/
theorem prod_seq (L : List (String × String)) (Ms : List String) : ((prod L Ms).seq (prod L Ms)).Le (prod L Ms) := by
  refine seq_le_raw.trans ⟨List.append_subset.2 ⟨List.append_subset.2 ⟨List.Subset.refl _, List.Subset.refl _⟩, ?_⟩,
    List.append_subset.2 ⟨List.append_subset.2 ⟨List.Subset.refl _, List.Subset.refl _⟩, ?_⟩⟩ <;>
  · rintro ⟨k, u⟩ h
    obtain ⟨m, h1, h2⟩ := mem_vcomp.1 h
    exact mem_vprod.2 ⟨(mem_vprod.1 h1).1, (mem_vprod.1 h2).2⟩

theorem prod_seq_le {L1 L2 : List (String × String)} {M1 M2 : List String} :
    ((prod L1 M1).seq (prod L2 M2)).Le (prod (L1 ++ L2) (M1 ++ M2)) :=
  (seq_mono (prod_mono (List.subset_append_left _ _) (List.subset_append_left _ _))
    (prod_mono (List.subset_append_right _ _) (List.subset_append_right _ _))).trans (prod_seq _ _)

end YanCore.VSum

namespace YanCore.CSum

open YanCore.Ref

/-- `a` says more than `b`: it re-points each view `b` does, and copies only what `b` may (#3854). -/
def Le (a b : CSum) : Prop := b.kill ⊆ a.kill ∧ a.copy ⊆ b.copy

theorem Le.refl (a : CSum) : a.Le a := ⟨List.Subset.refl _, List.Subset.refl _⟩

theorem Le.trans {a b c : CSum} (h1 : a.Le b) (h2 : b.Le c) : a.Le c := ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

theorem le_union_l {a b : CSum} : a.Le (a.union b) :=
  ⟨fun _ h => (List.mem_filter.1 h).1, fun _ h => mem_eraseDups.2 (List.mem_append_left _ h)⟩

theorem le_union_r {a b : CSum} : b.Le (a.union b) :=
  ⟨fun _ h => of_decide_eq_true (List.mem_filter.1 h).2, fun _ h => mem_eraseDups.2 (List.mem_append_right _ h)⟩

theorem union_copy {a b : CSum} {R : List (String × String)} (h1 : a.copy ⊆ R) (h2 : b.copy ⊆ R) :
    (a.union b).copy ⊆ R :=
  fun _ h => (List.mem_append.1 (mem_eraseDups.1 h)).elim (fun h => h1 h) (fun h => h2 h)

/-- The copies of a run of `a` then `b` are among those of the same runs at any end. -/
theorem seq_copy {a b : CSum} {A B : VSum} (h1 : a.copy ⊆ A.copy) (h2 : b.copy ⊆ B.copy) :
    (a.seq b).copy ⊆ (A.seq B).copy := fun _ h => by
  refine VSum.raw_le_seq.2 ?_
  rcases List.mem_append.1 (mem_eraseDups.1 h) with h | h
  · rcases List.mem_append.1 h with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (h1 (List.mem_filter.1 h).1))
    · exact List.mem_append_left _ (List.mem_append_right _ (h2 (List.mem_filter.1 h).1))
  · exact List.mem_append_right _ (vcomp_mono h2 h1 h)

theorem star_copy {a : CSum} {K M : List String} (h : a.copy ⊆ vprod K M) : a.star.copy ⊆ vprod K M := by
  intro ⟨k, u⟩ hx
  obtain ⟨hk, hu⟩ := mem_vprod.1 hx
  obtain ⟨⟨k1, u1⟩, h1, rfl⟩ := List.mem_map.1 (mem_eraseDups.1 hk)
  obtain ⟨⟨k2, u2⟩, h2, rfl⟩ := List.mem_map.1 (mem_eraseDups.1 hu)
  exact mem_vprod.2 ⟨(mem_vprod.1 (h h1)).1, (mem_vprod.1 (h h2)).2⟩

/-- One run is a run of one or more. -/
theorem le_star (a : CSum) : a.Le a.star :=
  ⟨List.Subset.refl _, fun ⟨k, u⟩ h =>
    mem_vprod.2 ⟨mem_eraseDups.2 (List.mem_map_of_mem h), mem_eraseDups.2 (List.mem_map_of_mem h)⟩⟩

/-- A run, then runs of one or more, are runs of one or more. -/
theorem seq_star (a : CSum) : (a.seq a.star).Le a.star := by
  refine ⟨fun _ h => mem_eraseDups.2 (List.mem_append_left _ h), fun ⟨k, u⟩ h => ?_⟩
  have hs := le_star a
  rcases List.mem_append.1 (mem_eraseDups.1 h) with h | h
  · rcases List.mem_append.1 h with h | h
    · exact hs.2 (List.mem_filter.1 h).1
    · exact (List.mem_filter.1 h).1
  · obtain ⟨m, h1, h2⟩ := mem_vcomp.1 h
    exact mem_vprod.2 ⟨(mem_vprod.1 h1).1, mem_eraseDups.2 (List.mem_map.2 ⟨(m, u), h2, rfl⟩)⟩

end YanCore.CSum

namespace YanCore.Ref

open M

variable {p : Prog} {ρ : String → String} {st G G' G'' : St}

/-- Within frame `n`: an entry at a location of the frames started before `n` is the one in `G`,
or one `S` allows: at `k` with a source `u` where `(k, u) ∈ S.made`, or pointing where the entry
in `G` at `k'` pointed where `(k, k') ∈ S.copy`. -/
def VNewR (n : Nat) (S : VSum) (G G' : St) : Prop :=
  ∀ k e, Keyed k n → G'.views[k]? = some e → G.views[k]? = some e ∨ (k, e.1) ∈ S.made ∨
    ∃ k', (k, k') ∈ S.copy ∧ ∃ e', G.views[k']? = some e' ∧ e'.1 = e.1

/-- A run of text that makes the views `L`, within a frame, where an entry it makes is one `S`
allows (`VNewR`): as `FStepM`, but each view paired with its own sources, in the order the text
runs (#3134). -/
def FStepR (L : List (String × String)) (S : VSum) (G G' : St) : Prop :=
  VStep (· ∈ vkeys L) G G' ∧ ∀ n, n ≤ G.next → (∀ kk ∈ S.copy, Keyed kk.2 n) → VNewR n S G G'

theorem FStepR.refl : FStepR L S G G := ⟨VStep.refl, fun _ _ _ _ _ _ he => .inl he⟩

theorem FStepR.of_call (h : VStep (fun _ => False) G G') : FStepR L S G G' :=
  ⟨h.mono fun _ e => e.elim, fun _ hn _ _ _ hk he => .inl (by rw [← h.keep (hk.mono hn)]; exact he)⟩

theorem FStepR.of_vk (h : G'.views = G.views ∧ G'.next = G.next) : FStepR L S G G' :=
  FStepR.of_call (VStep.of_vk h)

theorem FStepR.mono (h : FStepR L S G G') (hl : L ⊆ L') (hS : S.Le S') : FStepR L' S' G G' :=
  ⟨h.1.mono fun _ hk => vkeys_mono hl hk, fun n hn hc k e hk he => by
    rcases h.2 n hn (fun kk hkk => hc kk (hS.2 hkk)) k e hk he with h' | h' | ⟨k', h1, h2⟩
    · exact .inl h'
    · exact .inr (.inl (hS.1 h'))
    · exact .inr (.inr ⟨k', hS.2 h1, h2⟩)⟩

/-- A run of text, then a run of more text: an entry the second copies is one the first found,
made or copied. -/
theorem FStepR.seq (h1 : FStepR L S1 G G') (h2 : FStepR L S2 G' G'') : FStepR L (S1.seq S2) G G'' := by
  refine FStepR.mono (S := ⟨S1.made ++ S2.made ++ vcomp S2.copy S1.made, S1.copy ++ S2.copy ++ vcomp S2.copy S1.copy⟩)
    ?_ (List.Subset.refl _) VSum.raw_le_seq
  refine ⟨h1.1.trans h2.1, fun n hn hc k e hk he => ?_⟩
  have hc1 : ∀ kk ∈ S1.copy, Keyed kk.2 n := fun kk h =>
    hc kk (List.mem_append_left _ (List.mem_append_left _ h))
  have hc2 : ∀ kk ∈ S2.copy, Keyed kk.2 n := fun kk h =>
    hc kk (List.mem_append_left _ (List.mem_append_right _ h))
  rcases h2.2 n (Nat.le_trans hn h1.1.1) hc2 k e hk he with h' | h' | ⟨k', hk', e', he', he1⟩
  · rcases h1.2 n hn hc1 k e hk h' with h'' | h'' | ⟨k'', hk'', h3⟩
    · exact .inl h''
    · exact .inr (.inl (List.mem_append_left _ (List.mem_append_left _ h'')))
    · exact .inr (.inr ⟨k'', List.mem_append_left _ (List.mem_append_left _ hk''), h3⟩)
  · exact .inr (.inl (List.mem_append_left _ (List.mem_append_right _ h')))
  · rcases h1.2 n hn hc1 k' e' (hc2 _ hk') he' with h'' | h'' | ⟨k'', hk'', e'', he'', he1'⟩
    · exact .inr (.inr ⟨k', List.mem_append_left _ (List.mem_append_right _ hk'), e', h'', he1⟩)
    · exact .inr (.inl (List.mem_append_right _ (mem_vcomp.2 ⟨k', hk', by rw [← he1]; exact h''⟩)))
    · exact .inr (.inr ⟨k'', List.mem_append_right _ (mem_vcomp.2 ⟨k', hk', hk''⟩), e'', he'', he1'.trans he1⟩)

theorem FStepR.trans (h1 : FStepR L S G G') (h2 : FStepR L S G' G'') (hS : (S.seq S).Le S) : FStepR L S G G'' :=
  (h1.seq h2).mono (List.Subset.refl _) hS

theorem FStepR.call_l (h1 : VStep (fun _ => False) G G') (h2 : FStepR L S G' G'') : FStepR L S G G'' :=
  ((FStepR.of_call (S := VSum.nil) h1).seq h2).mono (List.Subset.refl _) (VSum.nil_seq S)

theorem FStepR.call_r (h1 : FStepR L S G G') (h2 : VStep (fun _ => False) G' G'') : FStepR L S G G'' :=
  (h1.seq (FStepR.of_call (S := VSum.nil) h2)).mono (List.Subset.refl _) (VSum.seq_nil S)

/-- A step that may make any source of `Ms` at any view of `L`, in order or not. -/
theorem FStepM.rel (h : FStepM L Ms G G') : FStepR L (VSum.prod L Ms) G G' := by
  refine ⟨h.1, fun n hn hc k e hk he => ?_⟩
  have hN : ∀ z ∈ vsrcs L, Keyed z n := fun z hz => by
    obtain ⟨⟨k0, z'⟩, hm, rfl⟩ := List.mem_map.1 hz
    exact hc (k0, z') (mem_vprod.2 ⟨List.mem_map.2 ⟨_, hm, rfl⟩, hz⟩)
  rcases h.2 n (vkeys L) (vsrcs L) Ms hn hN (fun _ h => h) (fun _ h => h) (fun _ h => h) k e hk he with
    h' | ⟨hkK, h' | ⟨k', hk', e', he', he1⟩⟩
  · exact .inl h'
  · exact .inr (.inl (mem_vprod.2 ⟨hkK, h'⟩))
  · exact .inr (.inr ⟨k', mem_vprod.2 ⟨hkK, hk'⟩, e', he', he1⟩)

/-- Forgetting the order: a step every pair of which is among those of `L` and `Ms`. -/
theorem FStepR.toM (h : FStepR L S G G') (hS : S.Le (VSum.prod L Ms)) : FStepM L Ms G G' := by
  refine ⟨h.1, fun n K N M hn hN hK hL hM k e hk he => ?_⟩
  rcases h.2 n hn (fun kk hkk => hN _ (hL _ (mem_vprod.1 (hS.2 hkk)).2)) k e hk he with h' | h' | ⟨k', hk', h3⟩
  · exact .inl h'
  · exact .inr ⟨hK _ (mem_vprod.1 (hS.1 h')).1, .inl (hM _ (mem_vprod.1 (hS.1 h')).2)⟩
  · exact .inr ⟨hK _ (mem_vprod.1 (hS.2 hk')).1, .inr ⟨k', hL _ (mem_vprod.1 (hS.2 hk')).2, h3⟩⟩

/-- Forgetting the order and which sources the text made entries at. -/
theorem FStepR.all (h : FStepR L S G G') (hS : S.Le (VSum.prod L Ms)) (hm : Ms ⊆ vsrcs L) : FStep L G G' :=
  (h.toM hS).all hm

/-! ### The order a text makes its entries in (`Stmt.vsum`) -/

theorem blockJps_cons_nonJp (h : s.isJp = false) : blockJps (s :: b) = blockJps b := by
  cases s <;> simp_all [blockJps, Stmt.isJp]

theorem vsumArms_cons (a : Atom) (q : Pat) (b : Block) (rest : List (Pat × Block)) :
    Stmt.vsumArms p a ((q, b) :: rest) = (Block.vsumB p (p.armB a q b)).union (Stmt.vsumArms p a rest) := by
  simp only [Stmt.vsumArms, Block.vsumB]
  cases h : p.armLet a q with
  | none => simp [Prog.armB, h]
  | some y =>
    simp [Prog.armB, h, blockJps_cons_nonJp (b := b) (s := .let_ false q q.armTy (.atom (.var y))) rfl, Block.vsum,
      Stmt.vsum, armStmt]

theorem vsumB_armB_le (hb : (Block.vsum p b).Le (VSum.prod (Block.vlets p b) (Block.vmade p b))) :
    (Block.vsumB p (p.armB a q b)).Le (VSum.prod (Block.vlets p (p.armB a q b)) (Block.vmade p (p.armB a q b))) := by
  unfold Block.vsumB; split
  · cases h : p.armLet a q with
    | none => simp only [Prog.armB, h]; exact hb
    | some y =>
      simp only [Prog.armB, h, Block.vsum, Block.vlets, Block.vmade, armStmt, Stmt.vsum]
      exact (VSum.seq_mono (VSum.Le.refl _) hb).trans VSum.prod_seq_le
  · exact VSum.Le.refl _

mutual
/-- Each pair a statement's run may leave is a view it makes with one of its sources. -/
theorem vsum_le_stmt : ∀ s : Stmt, (Stmt.vsum p s).Le (VSum.prod (Stmt.vlets p s) (Stmt.vmade p s))
  | .if_ c t e => by
    simp only [Stmt.vsum, Stmt.vlets, Stmt.vmade]
    refine VSum.union_le ?_ ?_
    · split
      · exact (vsum_le_block t).trans (VSum.prod_mono (List.subset_append_left _ _) (List.subset_append_left _ _))
      · exact VSum.prod_mono (List.subset_append_left _ _) (List.subset_append_left _ _)
    · split
      · exact (vsum_le_block e).trans (VSum.prod_mono (List.subset_append_right _ _) (List.subset_append_right _ _))
      · exact VSum.prod_mono (List.subset_append_right _ _) (List.subset_append_right _ _)
  | .match_ a arms => by simp only [Stmt.vsum, Stmt.vlets, Stmt.vmade]; exact vsum_le_arms a arms
  | .loop l b => by
    simp only [Stmt.vsum, Stmt.vlets, Stmt.vmade]; split
    · exact vsum_le_block b
    · exact VSum.Le.refl _
  | .jp _ _ _ => VSum.nil_le _
  | .let_ .. | .assign .. | .par _ | .assert _ | .rhs _ | .break_ _ _ | .continue_ _ | .jump _ _ | .ret _
  | .fail _ | .become _ | .unreachable => VSum.Le.refl _

theorem vsum_le_block : ∀ b : Block, (Block.vsum p b).Le (VSum.prod (Block.vlets p b) (Block.vmade p b))
  | [] => VSum.nil_le _
  | s :: ss => by
    simp only [Block.vsum, Block.vlets, Block.vmade]
    exact (VSum.seq_mono (vsum_le_stmt s) (vsum_le_block ss)).trans VSum.prod_seq_le

theorem vsum_le_arms (a : Atom) : ∀ arms : List (Pat × Block),
    (Stmt.vsumArms p a arms).Le (VSum.prod (Stmt.vletsArms p a arms) (Stmt.vmadeArms p arms))
  | [] => VSum.nil_le _
  | (q, b) :: rest => by
    rw [vsumArms_cons]
    simp only [Stmt.vletsArms, Stmt.vmadeArms]
    refine VSum.union_le ?_ ((vsum_le_arms a rest).trans
      (VSum.prod_mono (List.subset_append_right _ _) (List.subset_append_right _ _)))
    refine (vsumB_armB_le (vsum_le_block b)).trans ?_
    rw [vlets_armB, vmade_armB]
    exact VSum.prod_mono (List.subset_append_left _ _) (List.subset_append_left _ _)
end

theorem vsumB_le (b : Block) : (Block.vsumB p b).Le (VSum.prod (Block.vlets p b) (Block.vmade p b)) := by
  unfold Block.vsumB; split
  · exact vsum_le_block b
  · exact VSum.Le.refl _

theorem vsum_made_nil (h : Stmt.vlets p s = []) : (Stmt.vsum p s).made = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun xu hm => by
    have := (vsum_le_stmt (p := p) s).1 hm
    rw [h] at this; simp [VSum.prod, vprod, vkeys] at this

/-- A block's statements under join points `jps`: in order where the join points make no views. -/
def seqSum (p : Prog) (jps : List (String × (List String × Block))) (ss : List Stmt) : VSum :=
  if (jpsVlets p jps).isEmpty then Block.vsum p ss
  else VSum.prod (Block.vlets p ss ++ jpsVlets p jps) (Block.vmade p ss ++ jpsVmade p jps)

theorem seqSum_le : (seqSum p jps ss).Le (VSum.prod (Block.vlets p ss ++ jpsVlets p jps) (Block.vmade p ss ++ jpsVmade p jps)) := by
  unfold seqSum; split
  · exact (vsum_le_block ss).trans (VSum.prod_mono (List.subset_append_left _ _) (List.subset_append_left _ _))
  · exact VSum.Le.refl _

theorem seqSum_cons : ((Stmt.vsum p s).seq (seqSum p jps ss)).Le (seqSum p jps (s :: ss)) := by
  unfold seqSum; split
  · exact VSum.Le.refl _
  · refine (VSum.seq_mono (vsum_le_stmt s) (VSum.Le.refl _)).trans ?_
    refine VSum.prod_seq_le.trans (VSum.prod_mono ?_ ?_)
    · intro _ h; simp only [Block.vlets, List.mem_append] at h ⊢; rcases h with h | h | h <;> simp [h]
    · intro _ h; simp only [Block.vmade, List.mem_append] at h ⊢; rcases h with h | h | h <;> simp [h]

theorem seqSum_tail : (seqSum p jps ss).Le (seqSum p jps (s :: ss)) :=
  VSum.le_seq_r.trans seqSum_cons

theorem seqSum_head : (Stmt.vsum p s).Le (seqSum p jps (s :: ss)) :=
  VSum.le_seq_l.trans seqSum_cons

/-- A jump's join point runs between the statement that jumps and the statements after it. -/
theorem seqSum_jump :
    (((Stmt.vsum p s).seq (VSum.prod (jpsVlets p jps) (jpsVmade p jps))).seq (seqSum p jps ss)).Le
      (seqSum p jps (s :: ss)) := by
  by_cases hj : (jpsVlets p jps).isEmpty
  · have hn : (VSum.prod (jpsVlets p jps) (jpsVmade p jps)).Le VSum.nil := by
      rw [List.isEmpty_iff.1 hj]; exact ⟨fun _ h => by simp [VSum.prod, vprod, vkeys] at h, fun _ h => by
        simp [VSum.prod, vprod, vkeys] at h⟩
    exact (VSum.seq_mono ((VSum.seq_mono (VSum.Le.refl _) hn).trans (VSum.seq_nil _)) (VSum.Le.refl _)).trans seqSum_cons
  · have hs : ∀ ss', seqSum p jps ss' = VSum.prod (Block.vlets p ss' ++ jpsVlets p jps) (Block.vmade p ss' ++ jpsVmade p jps) :=
      fun _ => by simp [seqSum, hj]
    rw [hs, hs]
    refine (VSum.seq_mono (VSum.seq_mono (vsum_le_stmt s) (VSum.Le.refl _)) (VSum.Le.refl _)).trans ?_
    refine (VSum.seq_mono VSum.prod_seq_le (VSum.Le.refl _)).trans (VSum.prod_seq_le.trans (VSum.prod_mono ?_ ?_))
    · intro _ h; simp only [Block.vlets, List.mem_append] at h ⊢
      rcases h with (h | h) | h | h <;> simp [h]
    · intro _ h; simp only [Block.vmade, List.mem_append] at h ⊢
      rcases h with (h | h) | h | h <;> simp [h]

/-! ### Runs that end normally or with a `jump` (`Stmt.csum`, #3854) -/

mutual
/-- What a statement's runs that end normally or with a `jump` may copy, any run of it may. -/
theorem csum_le_stmt : ∀ s : Stmt, (Stmt.csum p s).copy ⊆ (Stmt.vsum p s).copy
  | .if_ c t e => by
    simp only [Stmt.csum, Stmt.vsum]
    refine CSum.union_copy (List.Subset.trans ?_ VSum.le_union_l.2) (List.Subset.trans ?_ VSum.le_union_r.2)
    · by_cases h : (jpsVlets p (blockJps t)).isEmpty = true
      · simp only [h, ↓reduceIte]; exact csum_le_block t
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact List.Subset.refl _
    · by_cases h : (jpsVlets p (blockJps e)).isEmpty = true
      · simp only [h, ↓reduceIte]; exact csum_le_block e
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact List.Subset.refl _
  | .match_ a arms => csum_le_arms a arms
  | .par bs => by simp only [Stmt.csum, Stmt.vsum, Stmt.vlets, Stmt.vmade]; exact csum_le_par bs
  | .loop l b => by
    simp only [Stmt.csum]; split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      simp only [Stmt.vsum, h.2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact CSum.star_copy ((csum_le_block b).trans (vsum_le_block b).2)
    · exact List.Subset.refl _
  | .jp _ _ _ | .let_ .. | .assign .. | .assert _ | .rhs _ | .break_ _ _ | .continue_ _
  | .jump _ _ | .ret _ | .fail _ | .become _ | .unreachable => List.Subset.refl _

theorem csum_le_block : ∀ b : Block, (Block.csum p b).copy ⊆ (Block.vsum p b).copy
  | [] => List.Subset.refl _
  | s :: ss => by
    simp only [Block.csum, Block.vsum]
    have h := CSum.seq_copy (csum_le_stmt s) (csum_le_block ss)
    split
    · exact CSum.union_copy ((csum_le_stmt s).trans VSum.le_seq_l.2) h
    · exact h

theorem csum_le_arms (a : Atom) : ∀ arms : List (Pat × Block), (Stmt.csumArms p a arms).copy ⊆ (Stmt.vsumArms p a arms).copy
  | [] => List.Subset.refl _
  | (q, b) :: rest => by
    have fin : ∀ {C : CSum} {V : VSum}, C.copy ⊆ V.copy →
        (if rest.isEmpty then C else C.union (Stmt.csumArms p a rest)).copy ⊆ (V.union (Stmt.vsumArms p a rest)).copy := by
      intro C V hc; split
      · exact hc.trans VSum.le_union_l.2
      · exact CSum.union_copy (hc.trans VSum.le_union_l.2) ((csum_le_arms a rest).trans VSum.le_union_r.2)
    simp only [Stmt.csumArms, Stmt.vsumArms]
    refine fin ?_
    by_cases h : (jpsVlets p (blockJps b)).isEmpty = true
    · simp only [h, ↓reduceIte]
      cases p.armLet a q with
      | none => exact csum_le_block b
      | some y => exact CSum.seq_copy (List.Subset.refl _) (csum_le_block b)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact List.Subset.refl _

theorem csum_le_par : ∀ bs : List Block,
    (Stmt.csumPar p bs).copy ⊆ (VSum.prod (Stmt.vletsBranches p bs) (Stmt.vmadeBranches p bs)).copy
  | [] => List.nil_subset _
  | b :: bs => by
    simp only [Stmt.csumPar, Stmt.vletsBranches, Stmt.vmadeBranches]
    have hc : (if (jpsVlets p (blockJps b)).isEmpty then Block.csum p b
        else CSum.any (VSum.prod (Block.vlets p b) (Block.vmade p b))).copy ⊆
          (VSum.prod (Block.vlets p b) (Block.vmade p b)).copy := by
      split
      · exact (csum_le_block b).trans (vsum_le_block b).2
      · exact List.Subset.refl _
    have hl := (VSum.prod_mono (List.subset_append_left (Block.vlets p b) (Stmt.vletsBranches p bs))
      (List.subset_append_left (Block.vmade p b) (Stmt.vmadeBranches p bs))).2
    have hs := (CSum.seq_copy hc (csum_le_par bs)).trans VSum.prod_seq_le.2
    split
    · exact CSum.union_copy (hc.trans hl) hs
    · exact hs
end

theorem csumB_le (b : Block) : (Block.csumB p b).copy ⊆ (Block.vsumB p b).copy := by
  unfold Block.csumB Block.vsumB; split
  · exact csum_le_block b
  · exact List.Subset.refl _

/-- A pair a statement's runs that end normally or with a `jump` may copy is a view it makes with
one of its sources. -/
theorem csum_copy_vprod (h : (k, u) ∈ (Stmt.csum p s).copy) :
    k ∈ vkeys (Stmt.vlets p s) ∧ u ∈ vsrcs (Stmt.vlets p s) :=
  mem_vprod.1 ((vsum_le_stmt s).2 (csum_le_stmt s h))

/-- Apart from an `if`, `match`, `par` or loop, a statement's runs that end normally may copy what any may. -/
theorem csum_simple (h : Stmt.branches s = false) : (Stmt.csum p s).copy = (Stmt.vsum p s).copy := by
  cases s <;> first | rfl | cases h

/-- A `match` re-points what every arm does: the last arm ends the fold, which a union with
`CSum.nil` would empty. -/
theorem csumArms_cons (a : Atom) (q : Pat) (b : Block) (rest : List (Pat × Block)) :
    Stmt.csumArms p a ((q, b) :: rest) =
      if rest.isEmpty then Block.csumB p (p.armB a q b)
      else (Block.csumB p (p.armB a q b)).union (Stmt.csumArms p a rest) := by
  simp only [Stmt.csumArms, Block.csumB]
  cases h : p.armLet a q with
  | none => simp [Prog.armB, h]
  | some y =>
    simp [Prog.armB, h, blockJps_cons_nonJp (b := b) (s := .let_ false q q.armTy (.atom (.var y))) rfl, Block.csum,
      Stmt.csum, Stmt.vsum, Stmt.mayJumpR, Rhs.calls, armStmt]

/-- An arm's runs are runs of the `match`. -/
theorem csumArm_le (a : Atom) (q : Pat) (b : Block) (rest : List (Pat × Block)) :
    (Block.csumB p (p.armB a q b)).Le (Stmt.csumArms p a ((q, b) :: rest)) := by
  rw [csumArms_cons]; split
  · exact CSum.Le.refl _
  · exact CSum.le_union_l

/-- A later arm's runs are runs of the `match`. -/
theorem csumArms_le_cons (a : Atom) (q : Pat) (b : Block) (rest : List (Pat × Block)) :
    (Stmt.csumArms p a rest).Le (Stmt.csumArms p a ((q, b) :: rest)) ∨ rest = [] := by
  rw [csumArms_cons]; split
  · rename_i h; exact .inr (List.isEmpty_iff.1 h)
  · exact .inl CSum.le_union_r


theorem csumPar_cons : Stmt.csumPar p (b :: bs) =
    if Block.mayJumpR b then (Block.csumB p b).union ((Block.csumB p b).seq (Stmt.csumPar p bs))
    else (Block.csumB p b).seq (Stmt.csumPar p bs) := by
  simp only [Stmt.csumPar, Block.csumB]

/-- The copies of a `par`'s runs name views its branches make and their sources. -/
theorem csumPar_vprod (h : xy ∈ (Stmt.csumPar p bs).copy) :
    xy.1 ∈ vkeys (Stmt.vletsBranches p bs) ∧ xy.2 ∈ vsrcs (Stmt.vletsBranches p bs) :=
  mem_vprod.1 (csum_le_par bs h)

theorem csumB_vprod (h : xy ∈ (Block.csumB p b).copy) : xy.1 ∈ vkeys (Block.vlets p b) ∧ xy.2 ∈ vsrcs (Block.vlets p b) :=
  mem_vprod.1 ((vsumB_le b).2 (csumB_le b h))

/-! ### A view `let` -/

theorem Res.record_none (r : Res Unit) : r.record none = r := by cases r <;> rfl

theorem viewOf_src (h : viewOf st y = some e) : e.1 = y ∨ st.views[y]? = some e := by
  unfold viewOf at h
  split at h
  · cases h; exact .inr (by assumption)
  · split at h
    · cases h; exact .inl rfl
    · cases h

theorem holdEntry_some (h : holdEntry p st pat r x y = some (k, e)) : k = x ∧ st.views[y]? = some e := by
  unfold holdEntry at h
  repeat' split at h
  all_goals (try cases h)
  obtain ⟨e0, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2; exact ⟨rfl, h1⟩

theorem letEntry_some (h : letEntry p st t pat r = some (k, e)) :
    ∃ y, (k, y) ∈ Stmt.vlets p (.let_ m pat t r) ∧
      (e.1 ∈ Stmt.vmade p (.let_ m pat t r) ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1) := by
  cases pat with
  | bind x =>
    cases r with
    | call c =>
      simp only [letEntry, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e0, h, rfl, rfl⟩ := h
      unfold viewEntry at h
      split at h
      · cases h
      · rename_i y hy
        have hmade : y ∈ Rhs.madeSrcs p (.call c) := by simp [Rhs.madeSrcs, hy]
        refine ⟨y, by simp [Stmt.vlets, letSrcs_call, viewSrcs_some hy], ?_⟩
        split at h
        · rcases viewOf_src h with h | h
          · exact .inl (by simp only [Stmt.vmade]; exact List.mem_append_left _ (by subst h; exact hmade))
          · exact .inr ⟨_, h, rfl⟩
        · repeat' split at h
          all_goals (try cases h)
          rename_i hv
          rcases viewOf_src hv with h | h
          · exact .inl (by simp only [Stmt.vmade]; exact List.mem_append_left _ (by subst h; exact hmade))
          · exact .inr ⟨_, h, rfl⟩
    | atom a =>
      cases a with
      | var y =>
        simp only [letEntry] at h
        split at h
        · rename_i hty
          obtain ⟨e0, hy, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨y, by simp [Stmt.vlets, Rhs.letSrcs, Rhs.copySrcs, hty], .inr ⟨_, hy, rfl⟩⟩
        · cases h
      | _ => simp [letEntry] at h
    | tuple as =>
      simp only [letEntry] at h
      split at h
      · rename_i y hy
        obtain ⟨rfl, he⟩ := holdEntry_some h
        refine ⟨y, ?_, .inr ⟨_, he, rfl⟩⟩
        simp only [Stmt.vlets, Rhs.letSrcs, hy]; simp
      · cases h
    | ctor n fs =>
      simp only [letEntry] at h
      split at h
      · rename_i y hy
        obtain ⟨rfl, he⟩ := holdEntry_some h
        refine ⟨y, ?_, .inr ⟨_, he, rfl⟩⟩
        simp only [Stmt.vlets, Rhs.letSrcs, hy]; simp
      · cases h
    | _ => simp [letEntry] at h
  | tuple ps =>
    cases r with
    | atom a =>
      cases a with
      | var y =>
        simp only [letEntry] at h
        obtain ⟨⟨x, z⟩, hxz, h⟩ := List.exists_of_findSome?_eq_some h
        have h' : holdEntry p st _ _ x y = some (k, e) := h
        obtain ⟨rfl, he⟩ := holdEntry_some h'
        have := unpackPair_rhs hxz; subst this
        exact ⟨_, by simp [Stmt.vlets, hxz], .inr ⟨_, he, rfl⟩⟩
      | _ => simp [letEntry] at h
    | _ => simp [letEntry] at h
  | ctor n fs rest =>
    cases r with
    | atom a =>
      cases a with
      | var y =>
        simp only [letEntry] at h
        obtain ⟨⟨x, z⟩, hxz, h⟩ := List.exists_of_findSome?_eq_some h
        have h' : holdEntry p st _ _ x y = some (k, e) := h
        obtain ⟨rfl, he⟩ := holdEntry_some h'
        have := unpackPair_rhs hxz; subst this
        exact ⟨_, by simp [Stmt.vlets, hxz], .inr ⟨_, he, rfl⟩⟩
      | _ => simp [letEntry] at h
    | _ => simp [letEntry] at h
  | _ => simp [letEntry] at h

/-- After a run that makes the views `L`, an entry at `k` from a source of a view `(k, y)` of `L`:
one made at a source of `Ms`, or a copy of `y`'s own. -/
theorem stamp_fstep {L : List (String × String)} (hl : (k, y) ∈ L)
    (hy : e.1 ∈ Ms ∨ ∃ e', G.views[y]? = some e' ∧ e'.1 = e.1) (h0 : FStepM L Ms G s) :
    FStepM L Ms G (stamp k e s) := by
  have hs : ∀ k', k ≠ k' → (stamp k e s).views[k']? = s.views[k']? := fun k' ek => by
    simp [stamp, Std.HashMap.getElem?_insert, ek]
  refine ⟨⟨h0.1.1, fun k' hk' => ?_⟩, fun n K N M hn hN hK hL hM => ?_⟩
  · by_cases ek : k = k'
    · subst ek; exact .inl (List.mem_map.2 ⟨_, hl, rfl⟩)
    · rw [hs k' ek] at hk'; exact h0.1.2 k' hk'
  · intro k' e' hk' he'
    by_cases ek : k = k'
    · subst ek
      simp only [stamp, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he'
      subst he'
      have hkN : k ∈ K := hK k (List.mem_map.2 ⟨_, hl, rfl⟩)
      have hyN : y ∈ N := hL y (List.mem_map.2 ⟨_, hl, rfl⟩)
      refine .inr ⟨hkN, ?_⟩
      rcases hy with h | ⟨e'', h, h'⟩
      · exact .inl (hM _ h)
      · exact .inr ⟨y, hyN, e'', h, h'⟩
    · rw [hs k' ek] at he'; exact h0.2 n K N M hn hN hK hL hM k' e' hk' he'

theorem record_step {R R' : Res Unit} {L : List (String × String)} (hl : (k, y) ∈ L)
    (hy : e.1 ∈ Ms ∨ ∃ e', G.views[y]? = some e' ∧ e'.1 = e.1) (h0 : FStepM L Ms G R.st)
    (hrec : R' = R.record (some (k, e))) : FStepM L Ms G R'.st := by
  subst hrec
  cases R with
  | err => exact h0
  | ok u s => exact stamp_fstep hl hy h0

theorem builtin_str {c : Call} (hn : strName c.callee = true) : builtin c vs = some (strOp c.callee vs) := by
  simp only [strName, Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with ((h | h) | h) | h <;> simp [builtin, intrinsic, strName, h]

/-- A view `let` of a std function on views calls a built-in. -/
theorem viewSrc_builtin {c : Call} (h : (Rhs.call c).viewSrc? = some z) : builtin c vs ≠ none := by
  obtain ⟨-, hname, -⟩ := viewSrc_call h
  have hstr : strName c.callee = true := by rcases hname with h | h <;> simp [strName, h]
  rw [builtin_str hstr]; exact fun h => by cases h

/-- A source of the entries a call records at its callee's `from` parameters: a variable passed
in a `from` position of type `Str` (`Fn.strVars`), or where a variable of a `from` position's entry
points. -/
theorem fromSrcs_mem (h : z ∈ fromSrcs p f args st) :
    ∃ y ∈ f.fromVars args, (z = y ∧ y ∈ f.strVars args) ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = z := by
  unfold fromSrcs at h
  obtain ⟨⟨q, a⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · rename_i hq
    rcases a with ⟨k, a⟩ | n | ⟨g, caps⟩
    · cases a with
      | var y =>
        refine ⟨y, List.mem_filterMap.2 ⟨(q, .val k (.var y)), hm, by simp only [hq, ↓reduceIte]⟩, ?_⟩
        simp only [viewArgEnt, Option.map_eq_some_iff] at he
        obtain ⟨e', he', rfl⟩ := he
        split at he'
        · exact .inr ⟨e', he', rfl⟩
        · split at he'
          · rename_i hsf
            rcases viewOf_src he' with h | h
            · exact .inl ⟨h, List.mem_filterMap.2 ⟨(q, .val k (.var y)), hm, by simp [hsf]⟩⟩
            · exact .inr ⟨e', h, rfl⟩
          · split at he'
            · exact .inr ⟨e', he', rfl⟩
            · cases he'
      | _ => simp [viewArgEnt] at he
    · simp [viewArgEnt] at he
    · simp [viewArgEnt] at he
  · cases he

theorem retEntry_src (h : retEntry p f args st e0 = some e) :
    f.ret = tyName "StrView" ∧ e0 = some e ∧ ∃ y ∈ f.fromVars args,
      (e.1 = y ∧ y ∈ f.strVars args) ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1 := by
  unfold retEntry at h
  split at h
  · rename_i hr
    rw [Option.filter_eq_some_iff] at h
    obtain ⟨y, hy, hs⟩ := fromSrcs_mem (List.contains_iff_mem.1 h.2)
    exact ⟨by simpa using hr, h.1, y, hy, hs⟩
  · cases h

theorem Res.setRview_st (r : Res α) (e : Option (String × Nat × Nat)) :
    (r.setRview e).st = { r.st with rview := e } := by cases r <;> rfl

theorem Res.retMark_vk (r : Res Unit) (s : Stmt) :
    (r.retMark s).st.views = r.st.views ∧ (r.retMark s).st.next = r.st.next := by
  unfold Res.retMark; split <;> exact ⟨rfl, rfl⟩

/-- What a built-in leaves as the entry handed back: none, from a store that hands back none. -/
theorem builtin_rview (h : builtin c vs = some act) (s : St) : (act { s with rview := none }).st.rview = none := by
  rcases builtin_outOnly h { s with rview := none } { s with rview := none } rfl with ⟨a, o, e1, -⟩ | ⟨x, o, -, e1, -⟩ <;>
    rw [e1] <;> rfl

/-- A direct call hands back only an entry at a variable it passes in a `from` position of type
`Str` of a function of the module that returns a view (`Rhs.madeSrcs`), or where a variable of a
`from` position's entry points. -/
theorem callFn_rsrc (hp : Good p) (h : CallFn p st c r) (hv : c.viaVar = false) (hr : r = .ok v t) (he : t.rview = some e) :
    ∃ y ∈ Rhs.viewSrcs p (.call c),
      (e.1 = y ∧ y ∈ Rhs.madeSrcs p (.call c)) ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1 := by
  cases h with
  | argsErr _ => cases hr
  | builtin h1 h1' hl h3 =>
    rename_i vs s act
    have := builtin_rview h3 s
    rw [hr] at this
    have h' : t.rview = none := this
    rw [h'] at he; cases he
  | unknown _ _ _ _ => cases hr
  | fn h1 h1' h2 h3 hl h4 =>
    rename_i vs s f r'
    have hvk := vk_evalArgs (p := p) (args := c.args) st
    rw [h1] at hvk
    have ht : t.rview = retEntry p f c.args s r'.st.rview := by
      have := congrArg (fun r => r.st.rview) hr
      simp only [copyEnd_rview, Res.setRview_st] at this
      exact this.symm
    rw [he] at ht
    obtain ⟨hret, -, y, hy, hs⟩ := retEntry_src ht.symm
    have hns : (Rhs.call c).viewSrc? = none := by
      cases hz : (Rhs.call c).viewSrc? with
      | none => rfl
      | some z => exact absurd h2 (viewSrc_builtin hz)
    refine ⟨y, ?_, ?_⟩
    · unfold Rhs.viewSrcs; rw [hns]; simp [hv, h3, hret, hy]
    · rcases hs with ⟨hs, hsv⟩ | ⟨e', h', h''⟩
      · exact .inl ⟨hs, by unfold Rhs.madeSrcs; rw [hns]; simp [hv, h3, hret, hsv]⟩
      · exact .inr ⟨e', by rw [← hvk.1]; exact h', h''⟩
  | closNone _ hv' _ => rw [hv] at hv'; cases hv'
  | closUnknown _ hv' _ _ => rw [hv] at hv'; cases hv'
  | clos _ hv' _ _ _ => rw [hv] at hv'; cases hv'

theorem evalRhs_rsrc (hp : Good p) (h : EvalRhs p st (.call c) r) (hv : c.viaVar = false) (hr : r = .ok v t) (he : t.rview = some e) :
    ∃ y ∈ Rhs.viewSrcs p (.call c),
      (e.1 = y ∧ y ∈ Rhs.madeSrcs p (.call c)) ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1 := by
  cases h with
  | call h => exact callFn_rsrc hp h hv hr he
  | simple hc => simp [Rhs.calls] at hc

/-! ### What a call records -/

theorem addViews_get : ∀ (bs : List (String × (String × Nat × Nat))) (G : St) (k : String),
    (addViews bs G).views[k]? = (bs.foldl (fun m b => m.insert b.1 b.2) G.views)[k]? := fun _ _ _ => rfl

theorem foldl_insert_ne {β : Type} : ∀ (bs : List (String × β)) (m : Std.HashMap String β) (k : String),
    (bs.foldl (fun m b => m.insert b.1 b.2) m)[k]? ≠ m[k]? → k ∈ bs.map Prod.fst
  | [], _, _, h => (h rfl).elim
  | (y, v) :: bs, m, k, h => by
    simp only [List.foldl_cons] at h
    simp only [List.map_cons, List.mem_cons]
    by_cases hk : k = y
    · exact .inl hk
    · refine .inr (foldl_insert_ne bs (m.insert y v) k fun e => h ?_)
      rw [e, Std.HashMap.getElem?_insert, if_neg (by simpa using Ne.symm hk)]

/-- Recording entries changes the view table only at their keys. -/
theorem addViews_step {bs : List (String × (String × Nat × Nat))} (h : ∀ k, k ∈ bs.map Prod.fst → S k) :
    VStep S G (addViews bs G) :=
  ⟨Nat.le_refl _, fun k hk => .inl (h k (foldl_insert_ne bs G.views k hk))⟩

theorem binds_mem {β : Type} (h : Param → Arg → Option β) : ∀ (ps : List Param) (args : List Arg) {k : String} {e : β},
    (k, e) ∈ (ps.zip args).filterMap (fun (q, a) => (h q a).map (key n q.name, ·)) →
    ∃ (j : Nat) (q : Param) (a : Arg), ps[j]? = some q ∧ args[j]? = some a ∧ k = key n q.name ∧ h q a = some e
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, hm => by simp at hm
  | q :: ps, a :: args, k, e, hm => by
    simp only [List.zip_cons_cons, List.filterMap_cons] at hm
    have hrest : (k, e) ∈ (ps.zip args).filterMap (fun (q, a) => (h q a).map (key n q.name, ·)) →
        ∃ (j : Nat) (q' : Param) (a' : Arg), (q :: ps)[j]? = some q' ∧ (a :: args)[j]? = some a' ∧ k = key n q'.name ∧
          h q' a' = some e := fun hm => by
      obtain ⟨j, q', a', h1, h2, h3, h4⟩ := binds_mem h ps args hm
      exact ⟨j + 1, q', a', h1, h2, h3, h4⟩
    cases hpa : h q a with
    | none => rw [hpa] at hm; exact hrest hm
    | some e' =>
      rw [hpa] at hm
      simp only [Option.map_some, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact ⟨0, q, a, rfl, rfl, rfl, hpa⟩
      · exact hrest hm

theorem viewBinds_key (h : k ∈ (viewBinds p n f args G).map Prod.fst) : ∃ y, k = key n y := by
  obtain ⟨⟨k', e⟩, hm, rfl⟩ := List.mem_map.1 h
  obtain ⟨j, q, a, -, -, hk, -⟩ := binds_mem (n := n) (viewArgEnt p f G) f.params args hm
  exact ⟨q.name, hk⟩

/-! ### Every judgment -/

/-- No entry of an older frame changes. -/
abbrev VCall : St → St → Prop := VStep fun _ => False

/-- The variables a direct call passes by copy are its copy keys (`Call.copyKeys`). -/
theorem copies_fst (n : Nat) (c : Call) (f : Fn) : (copies p n c f).map (·.1) = c.copyKeys p f := by
  unfold copies Call.copyKeys
  rw [List.map_filterMap]
  congr 1
  funext ⟨q, a⟩
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> dsimp only <;> (try rfl) <;> (split <;> rfl)
  · rfl
  · rfl

/-- A variable a call passes by copy is a source of the views it re-points (`Call.entSrcs`). -/
theorem copyKeys_entSrcs {c : Call} {f : Fn} (h : w ∈ c.copyKeys p f) : w ∈ c.entSrcs p f := by
  unfold Call.copyKeys at h
  unfold Call.entSrcs
  obtain ⟨⟨q, a⟩, hm, e⟩ := List.mem_filterMap.1 h
  refine List.mem_filterMap.2 ⟨(q, a), hm, ?_⟩
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq] at e
    obtain ⟨hc, e⟩ := e; cases e
    simp [hc]
  · simp at e
  · simp at e

/-- A variable a call passes by copy is a key of the views the call re-points. -/
theorem copyKeys_pairs {c : Call} {f : Fn} (hv : c.viaVar = false) (hf : p.fns[c.callee]? = some f)
    (h : w ∈ c.copyKeys p f) : (w, w) ∈ Rhs.copyPairs p (.call c) := by
  simp only [Rhs.copyPairs, hv, Bool.false_eq_true, ↓reduceIte, hf]
  exact List.mem_flatMap.2 ⟨w, h, List.mem_map.2 ⟨w, copyKeys_entSrcs h, rfl⟩⟩

/-- A view a statement re-points by copy is among the sources it re-points it from. -/
theorem copyPairs_self {r : Rhs} (h : (w, x) ∈ Rhs.copyPairs p r) : (w, w) ∈ Rhs.copyPairs p r := by
  obtain ⟨c, f, hr, hv, hf, hw, -⟩ := copyPairs_call h
  rcases hr with rfl | rfl | rfl <;> exact copyKeys_pairs hv hf hw

theorem entSrcs_pairs {c : Call} {f : Fn} (hv : c.viaVar = false) (hf : p.fns[c.callee]? = some f)
    (hw : w ∈ c.copyKeys p f) (hx : x ∈ c.entSrcs p f) : (w, x) ∈ Rhs.copyPairs p (.call c) := by
  simp only [Rhs.copyPairs, hv, Bool.false_eq_true, ↓reduceIte, hf]
  exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- An entry a call records for a parameter comes from a variable it passes, which is a source of
the views it re-points (`Call.entSrcs`): the entry is that variable's, or covers it. -/
theorem viewArgEnt_src {c : Call} {f : Fn} (hm : (q, a) ∈ f.params.zip c.args)
    (h : viewArgEnt p f s q a = some e) :
    ∃ y, y ∈ c.entSrcs p f ∧ ((e.1 = y ∧ y ∈ f.strVars c.args) ∨ ∃ e', s.views[y]? = some e' ∧ e'.1 = e.1) := by
  rcases a with ⟨k, a⟩ | _ | _
  · cases a with
    | var y =>
      refine ⟨y, ?_, ?_⟩
      · unfold Call.entSrcs
        refine List.mem_filterMap.2 ⟨(q, .val k (.var y)), hm, ?_⟩
        simp only [viewArgEnt] at h
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, and_true]
        by_cases h1 : q.viewLet = true
        · simp [h1]
        · by_cases h2 : f.strFrom q = true
          · simp [h2]
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · rename_i h3; simp [h3]
            · cases h
      · simp only [viewArgEnt] at h
        split at h
        · exact .inr ⟨e, h, rfl⟩
        · split at h
          · rename_i hsf
            rcases viewOf_src h with h | h
            · exact .inl ⟨h, List.mem_filterMap.2 ⟨(q, .val k (.var y)), hm, by simp [hsf]⟩⟩
            · exact .inr ⟨e, h, rfl⟩
          · split at h
            · exact .inr ⟨e, h, rfl⟩
            · cases h
    | _ => simp [viewArgEnt] at h
  · simp [viewArgEnt] at h
  · simp [viewArgEnt] at h

theorem viewBinds_src {c : Call} {f : Fn} (h : z ∈ (viewBinds p n f c.args s).map (·.2.1)) :
    ∃ y, y ∈ c.entSrcs p f ∧ ((z = y ∧ y ∈ f.strVars c.args) ∨ ∃ e', s.views[y]? = some e' ∧ e'.1 = z) := by
  obtain ⟨⟨k, e⟩, hb, rfl⟩ := List.mem_map.1 h
  unfold viewBinds at hb
  obtain ⟨⟨q, a⟩, hm, he⟩ := List.mem_filterMap.1 hb
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at he
  obtain ⟨e0, h0, -, rfl⟩ := he
  exact viewArgEnt_src hm h0

/-- Copying a parameter out changes the view table only at the variable passed, which takes no
entry or one whose source is in `srcs`. -/
theorem copyOut_views (srcs : List String) (s : St) (kz : String × String) (k : String) :
    (copyOut srcs s kz).views[k]? = s.views[k]? ∨
      (k = kz.1 ∧ ∀ e, (copyOut srcs s kz).views[k]? = some e → e.1 ∈ srcs) := by
  unfold copyOut
  split
  · exact .inl rfl
  · by_cases ek : kz.1 = k
    · subst ek
      refine .inr ⟨rfl, fun e he => ?_⟩
      split at he
      · split at he
        · rename_i e0 _ hc
          simp only [stamp, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he
          subst he
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
          exact hc.1
        · simp [touch] at he
      · simp [touch] at he
    · refine .inl ?_
      split
      · split <;> simp [stamp, touch, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, ek]
      · simp [touch, Std.HashMap.getElem?_erase, ek]

theorem copyOut_next (srcs : List String) (s : St) (kz : String × String) : (copyOut srcs s kz).next = s.next := by
  unfold copyOut
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem copyOuts_views (srcs : List String) : ∀ (cs : List (String × String)) (s : St) (k : String),
    (cs.foldl (copyOut srcs) s).views[k]? = s.views[k]? ∨
      (k ∈ cs.map (·.1) ∧ ∀ e, (cs.foldl (copyOut srcs) s).views[k]? = some e → e.1 ∈ srcs)
  | [], _, _ => .inl rfl
  | kz :: cs, s, k => by
    simp only [List.foldl_cons, List.map_cons, List.mem_cons]
    rcases copyOuts_views srcs cs (copyOut srcs s kz) k with h | ⟨hk, h⟩
    · rw [h]
      rcases copyOut_views srcs s kz k with h' | ⟨hk, h'⟩
      · exact .inl h'
      · exact .inr ⟨.inl hk, h'⟩
    · exact .inr ⟨.inr hk, h⟩

theorem copyOuts_next (srcs : List String) : ∀ (cs : List (String × String)) (s : St),
    (cs.foldl (copyOut srcs) s).next = s.next
  | [], _ => rfl
  | kz :: cs, s => by simp only [List.foldl_cons]; rw [copyOuts_next srcs cs, copyOut_next]

theorem copyEnd_st (srcs : List String) (cs : List (String × String)) (r : Res Value) :
    (copyEnd srcs cs r).st = r.st ∨ (copyEnd srcs cs r).st = cs.foldl (copyOut srcs) r.st := by
  unfold copyEnd; split <;> simp [Res.st]

/-- From `G` to `G'` the view table changes only at frames started in between and at the
variables `ks`, each taking no entry or one whose source is in `srcs`; then the views that make
it are those `L` re-points from where the call reads its sources. -/
theorem FStep.of_copies {L : List (String × String)} {ks srcs : List String} (h0 : VCall G G1)
    (hv : ∀ k, G'.views[k]? = G1.views[k]? ∨ (k ∈ ks ∧ ∀ e, G'.views[k]? = some e → e.1 ∈ srcs))
    (hn : G'.next = G1.next) (hk : ∀ k ∈ ks, k ∈ vkeys L)
    (hs : ∀ k ∈ ks, ∀ z ∈ srcs, z ∈ Ms ∨ ∃ y, y ∈ vsrcs L ∧ ∃ e', G.views[y]? = some e' ∧ e'.1 = z) :
    FStepM L Ms G G' := by
  refine ⟨⟨by rw [hn]; exact h0.1, fun k hk' => ?_⟩, fun n K N M hn' hN hK hL hM k e hk' he => ?_⟩
  · rcases hv k with h | ⟨h, -⟩
    · rw [h] at hk'
      rcases h0.2 k hk' with h | ⟨h1, h2⟩
      · exact h.elim
      · exact .inr ⟨h1, by rw [hn]; exact h2⟩
    · exact .inl (hk k h)
  · rcases hv k with h | ⟨hks, h⟩
    · rw [h, h0.keep (hk'.mono hn')] at he; exact .inl he
    · by_cases ek : G'.views[k]? = G.views[k]?
      · rw [ek] at he; exact .inl he
      · refine .inr ⟨hK k (hk k hks), ?_⟩
        rcases hs k hks e.1 (h e he) with hz | ⟨y, hy, e', h1, h2⟩
        · exact .inl (hM _ hz)
        · exact .inr ⟨y, hL y hy, e', h1, h2⟩

theorem FStepM.nil (h : FStepM [] Ms G G') : VCall G G' := h.1.mono fun _ e => by simp [vkeys] at e

theorem FStep.nil (h : FStep [] G G') : VCall G G' := FStepM.nil h

def AInvoke (p : Prog) (_ : List (Option String)) (f : Fn) (_ : List Value) (G : St) (r : Res Value) : Prop :=
  Good p → f.clean p = true → VCall G r.st ∧ G.next < r.st.next
def AAfter (p : Prog) (tgt : List (Option String)) (f : Fn) (ρ : String → String) (_ : Option Sig) (G : St)
    (r : Res Value) : Prop := Good p → f.clean p = true → VStep (BecKeys f tgt ρ) G r.st
def ACheck (p : Prog) (G : St) (rs : List Rhs) (r : Res Unit) : Prop :=
  Good p → FStepM (rs.flatMap (Rhs.copyPairs p)) (rs.flatMap (Rhs.copyMade p)) G r.st
def ACall (p : Prog) (G : St) (c : Call) (r : Res Value) : Prop :=
  Good p → FStepM (Rhs.copyPairs p (.call c)) (Rhs.copyMade p (.call c)) G r.st
def ARhs (p : Prog) (G : St) (rhs : Rhs) (r : Res Value) : Prop :=
  Good p → FStepM (Rhs.copyPairs p rhs) (Rhs.copyMade p rhs) G r.st

theorem FStepM.vcall (h : FStepM L Ms G G') (hl : L = []) : VCall G G' := by subst hl; exact h.nil

theorem FStep.vcall (h : FStep L G G') (hl : L = []) : VCall G G' := FStepM.vcall h hl

theorem noCopy_call {c : Call} (h : Rhs.noCopy p (.call c) = true) : Rhs.copyPairs p (.call c) = [] := by
  simp only [Rhs.noCopy, Bool.or_eq_true] at h
  simp only [Rhs.copyPairs]
  cases hv : c.viaVar
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hv] at h
    cases hf : p.fns[c.callee]? with
    | none => rfl
    | some f =>
      rw [hf] at h
      have hk : c.copyKeys p f = [] := by
        unfold Call.copyKeys
        refine List.filterMap_eq_nil_iff.2 fun ⟨q, a⟩ hm => ?_
        have := List.all_eq_true.1 (h.resolve_left (by simp)) _ hm
        rcases a with ⟨k, b⟩ | _ | _ <;> try rfl
        cases k <;> cases b <;> try rfl
        simp only [Arg.inoutVar?, Option.isNone_some, Bool.or_false, Bool.not_eq_true'] at this
        simp [this]
      simp [hk]
  · rfl

/-- A right-hand side that passes nothing `inout` to a parameter that may hold a view copies
nothing. -/
theorem noCopy_pairs {r : Rhs} (h : Rhs.noCopy p r = true) : Rhs.copyPairs p r = [] := by
  cases r with
  | call c => exact noCopy_call h
  | prop c => exact noCopy_call (c := c) h
  | try_ c => exact noCopy_call (c := c) h
  | _ => rfl

theorem inoutVar_isNone_ren (a : Arg) : (Arg.ren p ρ a).inoutVar?.isNone = a.inoutVar?.isNone := by
  rcases a with ⟨k, b⟩ | _ | _ <;> try rfl
  cases k <;> cases b <;> rfl

theorem noCopy_ren_call (c : Call) : Rhs.noCopy p (.call (Call.ren p ρ c)) = Rhs.noCopy p (.call c) := by
  simp only [Rhs.noCopy]
  cases hv : c.viaVar
  · have hc : (Call.ren p ρ c).callee = c.callee := by simp [Call.ren, hv]
    have hv' : (Call.ren p ρ c).viaVar = false := by simp [Call.ren, hv]
    rw [hv', hc]
    cases p.fns[c.callee]? with
    | none => rfl
    | some f =>
      simp only [Bool.false_or, Call.ren, List.zip_map_right, List.all_map, Function.comp_def, Prod.map_fst,
        Prod.map_snd, id, inoutVar_isNone_ren]
  · have hv' : (Call.ren p ρ c).viaVar = true := by simp [Call.ren, hv]
    rw [hv']; rfl

theorem noCopy_ren (r : Rhs) : Rhs.noCopy p (Rhs.ren p ρ r) = Rhs.noCopy p r := by
  cases r with
  | call c => exact noCopy_ren_call c
  | prop c => exact noCopy_ren_call (p := p) (ρ := ρ) c
  | try_ c => exact noCopy_ren_call (p := p) (ρ := ρ) c
  | _ => rfl

/-- Contracts that pass nothing by copy re-point no view, renamed or not. -/
theorem contracts_nocopyR {rs : List Rhs} (h : ∀ r ∈ rs, Rhs.noCopy p r = true) :
    (rs.map (Rhs.ren p ρ)).flatMap (Rhs.copyPairs p) = [] := by
  simp only [List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨r, hr, rfl⟩
  exact noCopy_pairs (by rw [noCopy_ren]; exact h r hr)

theorem Fn.clean_req {f : Fn} (hf : f.clean p = true) : ∀ r ∈ f.requires, Rhs.noCopy p r = true := by
  simp only [Fn.clean, Bool.and_eq_true, List.all_eq_true] at hf
  exact fun r hr => (hf.1.1.1.1.2 r hr).2

theorem Fn.clean_ens {f : Fn} (hf : f.clean p = true) : ∀ r ∈ f.ensures, Rhs.noCopy p r = true := by
  simp only [Fn.clean, Bool.and_eq_true, List.all_eq_true] at hf
  exact fun r hr => (hf.1.1.1.2 r hr).2
def ABlock (p : Prog) (G : St) (b : Block) (r : Res Unit) : Prop :=
  Good p → FStepR (Block.vlets p b) (Block.vsumB p b) G r.st
def ASeq (p : Prog) (jps : List (String × (List String × Block))) (G : St) (ss : List Stmt) (r : Res Unit) : Prop :=
  Good p → FStepR (Block.vlets p ss ++ jpsVlets p jps) (seqSum p jps ss) G r.st
def AJp (p : Prog) (jps : List (String × (List String × Block))) (G : St) (_ : String) (_ : List Value)
    (r : Res Unit) : Prop := Good p → FStepM (jpsVlets p jps) (jpsVmade p jps) G r.st
def AStmtM (p : Prog) (G : St) (s : Stmt) (r : Res Unit) : Prop :=
  Good p → FStepM (Stmt.vlets p s) (Stmt.vmade p s) G r.st
def AStmt (p : Prog) (G : St) (s : Stmt) (r : Res Unit) : Prop :=
  Good p → FStepR (Stmt.vlets p s) (Stmt.vsum p s) G r.st
def ALoop (p : Prog) (G : St) (l : String) (body : Block) (r : Res Unit) : Prop :=
  Good p → FStepR (Block.vlets p body) (Stmt.vsum p (.loop l body)) G r.st
def APar (p : Prog) (G : St) (bs : List Block) (r : Res Unit) : Prop :=
  Good p → FStepM (Stmt.vletsBranches p bs) (Stmt.vmadeBranches p bs) G r.st

theorem vs_requiresErr
    (_ : CheckAll p (enter f tgt args st) (f.requires.map (Rhs.ren p (frameRen f tgt st.next))) (.err e s))
    (ih : ACheck p (enter f tgt args st) (f.requires.map (Rhs.ren p (frameRen f tgt st.next))) (.err e s)) :
    AInvoke p tgt f args st (.err e.escape s) :=
  fun hp hf => ⟨(VStep.of_eq (G := st) (G' := enter f tgt args st) rfl (Nat.le_succ _)).trans
    ((ih hp).vcall (contracts_nocopyR (Fn.clean_req hf))),
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (ih hp).1.1⟩

theorem vs_body (ht : TgtFree p f tgt)
    (_ : CheckAll p (enter f tgt args st) (f.requires.map (Rhs.ren p (frameRen f tgt st.next))) (.ok () s))
    (_ : ExecBlock p s (Block.ren p (frameRen f tgt st.next) f.body) r)
    (_ : AfterBody p tgt f (frameRen f tgt st.next) r.sig r.st r')
    (ih1 : ACheck p (enter f tgt args st) (f.requires.map (Rhs.ren p (frameRen f tgt st.next))) (.ok () s))
    (ih2 : ABlock p s (Block.ren p (frameRen f tgt st.next) f.body) r)
    (ih3 : AAfter p tgt f (frameRen f tgt st.next) r.sig r.st r') : AInvoke p tgt f args st r' := fun hp hf => by
  have hc1 := (ih1 hp).vcall (contracts_nocopyR (Fn.clean_req hf))
  have h1 : st.next + 1 ≤ s.next := hc1.1
  have h2 := (ih2 hp).1
  have h3 := ih3 hp hf
  have hlt : st.next + 1 ≤ r'.st.next := Nat.le_trans h1 (Nat.le_trans h2.1 h3.1)
  refine ⟨?_, hlt⟩
  refine ((((VStep.of_eq (G := st) (G' := enter f tgt args st) rfl (Nat.le_succ _)).trans (hc1.mono fun _ e => e.elim)).trans
    (h2.mono (S' := fun k => _ ∨ BecKeys f tgt (frameRen f tgt st.next) k) fun _ e => Or.inl e)).trans
    (h3.mono fun _ e => Or.inr e)).drop fun k hk => ?_
  rcases hk with hk | ⟨q, hq, rfl⟩
  rotate_left
  · rw [frameRen_none (Fn.clean_names hf) hq]; exact ⟨fun hk => hk.ne_key rfl, ⟨st.next, _, rfl, by omega⟩⟩
  simp only [vkeys] at hk
  obtain ⟨xy', hxy', rfl⟩ := List.mem_map.1 hk
  obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 (vlets_ren_block (frameRen_mv ht) _ hxy')
  simp only [rn2]
  obtain ⟨hn, -, -, -, -⟩ := Fn.clean_views hf
  rw [rn_of (hn _ (mem_vnames.2 ⟨xy, hxy, .inl rfl⟩))]
  rcases Fn.clean_vkeys hf xy hxy with hpar | hmv
  · rw [frameRen_local hpar]; exact ⟨fun hk => hk.ne_key rfl, ⟨st.next, _, rfl, by omega⟩⟩
  · rw [frameRen_mvLocal ht hmv]; exact ⟨fun hk => hk.ne_key rfl, ⟨st.next, _, rfl, by omega⟩⟩

theorem vs_become (h1 : p.fns[g]? = some g') (_ : InvokeLoop p tgt g' gargs st r)
    (ih : AInvoke p tgt g' gargs st r) :
    AAfter p tgt f ρ (some (.become g gargs)) st (passEnd (becomeCopies f tgt ρ g' st.next) r) :=
  fun hp _ => by
  have h := (ih hp (hp.fns _ _ h1)).1
  obtain ⟨hn, hv⟩ := passEnd_vk (becomeCopies f tgt ρ g' st.next) r
  refine ⟨by rw [hn]; exact h.1, fun k hk => ?_⟩
  by_cases e : (passEnd (becomeCopies f tgt ρ g' st.next) r).st.views[k]? = r.st.views[k]?
  · rcases h.2 k (by rwa [e] at hk) with h' | h'
    · exact h'.elim
    · rw [hn]; exact .inr h'
  · obtain ⟨z, hz⟩ := hv k e
    exact .inl (becomeCopies_mem hz)

theorem vs_becomeUnknown (_ : p.fns[g]? = none) :
    AAfter p tgt f ρ (some (.become g gargs)) st (.err (.unsupported w) st) := fun _ _ => VStep.refl

theorem vs_ret (_ : sig = none ∨ ∃ v, sig = some (.ret v))
    (_ : CheckAll p { st with env := E } (f.ensures.map (Rhs.ren p ρ)) r)
    (ih : ACheck p { st with env := E } (f.ensures.map (Rhs.ren p ρ)) r) :
    AAfter p tgt f ρ sig st ((r.elim (fun e => throw e.escape) fun _ => pure (retValue sig)).setRview x) := fun hp hf => by
  have h := (VStep.of_eq (G' := { st with env := E }) rfl (Nat.le_refl _)).trans
    ((ih hp).vcall (contracts_nocopyR (Fn.clean_ens hf)))
  rw [Res.setRview_st]
  cases r <;> exact h.mono fun _ e => e.elim

theorem vs_abort (_ : s.plain) : AAfter p tgt f ρ (some s) st (.err s.escape st) := fun _ _ => VStep.refl

theorem vs_checkAll_nil : ACheck p st [] (.ok () st) := fun _ => FStepM.refl

theorem checkAll_head : Rhs.copyPairs p r ⊆ (r :: rs).flatMap (Rhs.copyPairs p) := by
  simp only [List.flatMap_cons]; exact List.subset_append_left _ _

theorem checkAll_tail : rs.flatMap (Rhs.copyPairs p) ⊆ (r :: rs).flatMap (Rhs.copyPairs p) := by
  simp only [List.flatMap_cons]; exact List.subset_append_right _ _

theorem checkAll_headM : Rhs.copyMade p r ⊆ (r :: rs).flatMap (Rhs.copyMade p) := by
  simp only [List.flatMap_cons]; exact List.subset_append_left _ _

theorem checkAll_tailM : rs.flatMap (Rhs.copyMade p) ⊆ (r :: rs).flatMap (Rhs.copyMade p) := by
  simp only [List.flatMap_cons]; exact List.subset_append_right _ _

theorem copyMade_mem {c : Call} {f : Fn} (hv : c.viaVar = false) (hf : p.fns[c.callee]? = some f)
    (hk : k ∈ c.copyKeys p f) (hy : y ∈ f.strVars c.args) : y ∈ Rhs.copyMade p (.call c) := by
  simp only [Rhs.copyMade, hv, Bool.false_eq_true, ↓reduceIte, hf]
  exact List.mem_flatMap.2 ⟨k, hk, hy⟩

theorem vs_checkAll_err (_ : EvalRhs p st r (.err e s)) (ih : ARhs p st r (.err e s)) :
    ACheck p st (r :: rs) (.err e s) := fun hp => (ih hp).mono checkAll_head checkAll_headM

theorem vs_checkAll_notBool (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .err e s')
    (ih : ARhs p st r (.ok v s)) : ACheck p st (r :: rs) (.err e s') :=
  fun hp => ((ih hp).call_r (VStep.of_err (m := asBool v) h vk_asBool)).mono checkAll_head checkAll_headM

theorem vs_checkAll_false (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .ok false s')
    (ih : ARhs p st r (.ok v s)) : ACheck p st (r :: rs) (.err (.panic "contract") s') :=
  fun hp => ((ih hp).call_r (VStep.of_ok (m := asBool v) h vk_asBool)).mono checkAll_head checkAll_headM

theorem vs_checkAll_true (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .ok true s')
    (_ : CheckAll p s' rs r') (ih1 : ARhs p st r (.ok v s)) (ih2 : ACheck p s' rs r') :
    ACheck p st (r :: rs) r' :=
  fun hp => (((ih1 hp).call_r (VStep.of_ok (m := asBool v) h vk_asBool)).mono checkAll_head checkAll_headM).trans
    ((ih2 hp).mono checkAll_tail checkAll_tailM)

theorem vs_callFn_argsErr (h : evalArgs p c.args st = .err e s) : ACall p st c (.err e s) :=
  fun _ => FStepM.of_call (VStep.of_err (m := evalArgs p c.args) h vk_evalArgs)

theorem vs_callFn_builtin (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : strName c.callee → LiveArgs s c.args) (h3 : builtin c (viewArgs s c vs) = some act) : ACall p st c (act { s with rview := none }) :=
  fun _ => FStepM.of_call (((VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs).trans (VStep.of_vk (G' := { s with rview := none }) ⟨rfl, rfl⟩)).trans
    (VStep.of_vk (VK.ofOutOnly (builtin_outOnly h3) _)))

theorem vs_callFn_unknown (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : builtin c vs = none) (_ : p.fns[c.callee]? = none) : ACall p st c (.err (.unsupported w) s) :=
  fun _ => FStepM.of_call (VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs)

theorem vcall_fn {c : Call} {r : Res Value} (h1 : evalArgs p c.args st = .ok vs s)
    (h2 : VCall (addViews (viewBinds p s.next f c.args s) (addPtrs bs s)) r.st)
    (hlt : (addViews (viewBinds p s.next f c.args s) (addPtrs bs s)).next < r.st.next) : VCall st r.st := by
  refine (VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs).trans
    ((((VStep.of_eq (S := fun k => ∃ y, k = key s.next y) (G := s) (G' := addPtrs bs s) rfl (Nat.le_refl _)).trans
      (addViews_step (fun k hk => viewBinds_key hk))).trans (h2.mono fun _ e => e.elim)).drop ?_)
  rintro k ⟨y, rfl⟩
  exact ⟨fun hk => hk.ne_key rfl, ⟨s.next, y, rfl, hlt⟩⟩

theorem vs_callFn_fn (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false) (_ : builtin c vs = none)
    (hf : p.fns[c.callee]? = some f) (_ : LiveArgs s c.args)
    (_ : InvokeLoop p tgt f vs (addViews (viewBinds p s.next f c.args s) (addPtrs bs s)) r)
    (ih : AInvoke p tgt f vs (addViews (viewBinds p s.next f c.args s) (addPtrs bs s)) r) :
    ACall p st c (copyEnd ((viewBinds p s.next f c.args s).map (·.2.1)) (copies p s.next c f) (r.setRview x)) :=
  fun hp => by
  obtain ⟨h2, hlt⟩ := ih hp (hp.fns _ _ hf)
  have hvk := vk_evalArgs (p := p) (args := c.args) st
  rw [h1] at hvk
  have h0 : VCall st (r.setRview x).st := by
    rw [Res.setRview_st]
    exact vcall_fn h1 h2 hlt
  have hv' : ∀ k, (copyEnd ((viewBinds p s.next f c.args s).map (·.2.1)) (copies p s.next c f) (r.setRview x)).st.views[k]? =
      (r.setRview x).st.views[k]? ∨ (k ∈ c.copyKeys p f ∧ ∀ e,
        (copyEnd ((viewBinds p s.next f c.args s).map (·.2.1)) (copies p s.next c f) (r.setRview x)).st.views[k]? = some e →
          e.1 ∈ (viewBinds p s.next f c.args s).map (·.2.1)) := fun k => by
    rcases copyEnd_st ((viewBinds p s.next f c.args s).map (·.2.1)) (copies p s.next c f) (r.setRview x) with e | e <;>
      rw [e]
    · exact .inl rfl
    · rw [← copies_fst s.next c f]; exact copyOuts_views _ _ _ k
  have hn' : (copyEnd ((viewBinds p s.next f c.args s).map (·.2.1)) (copies p s.next c f) (r.setRview x)).st.next =
      (r.setRview x).st.next := by
    rcases copyEnd_st ((viewBinds p s.next f c.args s).map (·.2.1)) (copies p s.next c f) (r.setRview x) with e | e <;>
      rw [e]
    exact copyOuts_next _ _ _
  refine FStep.of_copies h0 hv' hn' (fun k hk => List.mem_map.2 ⟨(k, k), copyKeys_pairs hv hf hk, rfl⟩) fun k hk z hz => ?_
  obtain ⟨y, hy, hz⟩ := viewBinds_src hz
  rcases hz with ⟨rfl, hys⟩ | ⟨e', h1, h2⟩
  · exact .inl (copyMade_mem hv hf hk hys)
  · refine .inr ⟨y, List.mem_map.2 ⟨(k, y), entSrcs_pairs hv hf hk hy, rfl⟩, e', ?_, h2⟩
    rwa [show s.views = st.views from hvk.1] at h1

theorem vs_callFn_closNone (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = none) : ACall p st c (.err (.unsupported w) s) :=
  fun _ => FStepM.of_call (VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs)

theorem vs_callFn_closUnknown (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (_ : closFn p g cv.length c.args = none) :
    ACall p st c (.err (.unsupported w) s) :=
  fun _ => FStepM.of_call (VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs)

theorem vs_callFn_clos (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (hf : closFn p g cv.length c.args = some f)
    (_ : InvokeLoop p tgt f (cv ++ vs) (capAlloc f cv ls s) r)
    (ih : AInvoke p tgt f (cv ++ vs) (capAlloc f cv ls s) r) :
    ACall p st c (closEnd c.callee g tc (copyBackEnd cs r)) :=
  fun hp => by
  have e := closEnd_st c.callee g tc (copyBackEnd cs r)
  rw [(copyBackEnd_st cs r).1, (copyBackEnd_st cs r).2] at e
  exact FStepM.of_call ((((VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs).trans
    (VStep.of_eq (G := s) (G' := capAlloc f cv ls s) rfl (Nat.le_succ _))).trans
    (ih hp (hp.fns _ _ (closFn_some hf).1)).1).trans (VStep.of_vk e))

theorem vs_evalRhs_call (_ : CallFn p st c r) (ih : ACall p st c r) : ARhs p st (.call c) r := ih

theorem vs_evalRhs_prop (_ : CallFn p st c r) (ih : ACall p st c r) : ARhs p st (.prop c) r := ih

theorem vs_evalRhs_try (_ : CallFn p st c r) (ih : ACall p st c r) :
    ARhs p st (.try_ c) ((r.map tryOk).catch tryHandler) := fun hp => (ih hp).call_r (VStep.of_vk (try_st r))

theorem vs_evalRhs_simple (_ : rhs.calls = false) : ARhs p st rhs (simpleRhs p rhs st) :=
  fun _ => FStepM.of_vk (vk_simpleRhs st)

theorem vs_execBlock_mk (_ : ExecSeq p (blockJps b) st b r) (ih : ASeq p (blockJps b) st b r) : ABlock p st b r :=
  fun hp => (ih hp).mono (List.append_subset.2 ⟨List.Subset.refl _, jpsVlets_block b⟩) (by
    unfold seqSum Block.vsumB
    by_cases h : (jpsVlets p (blockJps b)).isEmpty = true
    · rw [if_pos h, if_pos h]; exact VSum.Le.refl _
    · rw [if_neg h, if_neg h]
      exact VSum.prod_mono (List.append_subset.2 ⟨List.Subset.refl _, jpsVlets_block b⟩)
        (List.append_subset.2 ⟨List.Subset.refl _, jpsVmade_block b⟩))

theorem seq_head : Stmt.vlets p s ⊆ Block.vlets p (s :: ss) ++ J := by
  simp only [Block.vlets]; exact (List.subset_append_left _ _).trans (List.subset_append_left _ _)

theorem seq_tail : Block.vlets p ss ++ J ⊆ Block.vlets p (s :: ss) ++ J := by
  simp only [Block.vlets]; intro x hx; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]

theorem seq_jps : J ⊆ Block.vlets p ss ++ J := List.subset_append_right _ _

theorem seq_headM : Stmt.vmade p s ⊆ Block.vmade p (s :: ss) ++ J := by
  simp only [Block.vmade]; exact (List.subset_append_left _ _).trans (List.subset_append_left _ _)

theorem seq_tailM : Block.vmade p ss ++ J ⊆ Block.vmade p (s :: ss) ++ J := by
  simp only [Block.vmade]; intro x hx; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]

theorem seq_jpsM : J ⊆ Block.vmade p ss ++ J := List.subset_append_right _ _

theorem vs_execSeq_nil : ASeq p jps st [] (.ok () st) := fun _ => FStepR.refl

theorem vs_execSeq_jp (_ : s.isJp = true) (_ : ExecSeq p jps st ss r) (ih : ASeq p jps st ss r) :
    ASeq p jps st (s :: ss) r := fun hp => (ih hp).mono seq_tail seqSum_tail

theorem vs_execSeq_ok (_ : s.isJp = false) (_ : ExecStmt p st s (.ok () s1)) (_ : ExecSeq p jps s1 ss r)
    (ih1 : AStmt p st s (.ok () s1)) (ih2 : ASeq p jps s1 ss r) : ASeq p jps st (s :: ss) r :=
  fun hp => (((ih1 hp).mono seq_head (VSum.Le.refl _)).seq ((ih2 hp).mono seq_tail (VSum.Le.refl _))).mono
    (List.Subset.refl _) seqSum_cons

theorem vs_execSeq_err (_ : s.isJp = false) (_ : ExecStmt p st s (.err e s1)) (_ : ∀ k a, e ≠ .jump k a)
    (ih : AStmt p st s (.err e s1)) : ASeq p jps st (s :: ss) (.err e s1) := fun hp => (ih hp).mono seq_head seqSum_head

theorem vs_execSeq_jumpOk (_ : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.ok () s2)) (_ : ExecSeq p jps s2 ss r)
    (ih1 : AStmt p st s (.err (.jump k args) s1)) (ih2 : AJp p jps s1 k args (.ok () s2))
    (ih3 : ASeq p jps s2 ss r) : ASeq p jps st (s :: ss) r :=
  fun hp => ((((ih1 hp).mono seq_head (VSum.Le.refl _)).seq ((ih2 hp).rel.mono seq_jps (VSum.Le.refl _))).seq
    ((ih3 hp).mono seq_tail (VSum.Le.refl _))).mono (List.Subset.refl _) seqSum_jump

theorem vs_execSeq_jumpErr (_ : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.err e s2)) (ih1 : AStmt p st s (.err (.jump k args) s1))
    (ih2 : AJp p jps s1 k args (.err e s2)) : ASeq p jps st (s :: ss) (.err e s2) :=
  fun hp => (((ih1 hp).mono seq_head (VSum.Le.refl _)).seq ((ih2 hp).rel.mono seq_jps (VSum.Le.refl _))).mono
    (List.Subset.refl _) (VSum.le_seq_l.trans seqSum_jump)

/-- Dropping entries at views of `L` is a step that makes the views `L`. -/
theorem FStepM.drop (hk : ∀ k ∈ ks, k ∈ vkeys L) : FStepM L Ms G (dropViews ks G) := by
  refine ⟨⟨Nat.le_refl _, fun k h => .inl ?_⟩, fun _ _ _ _ _ _ _ _ _ k e _ he => .inl ?_⟩
  · simp only [dropViews, eraseAll_get] at h
    split at h
    · exact hk k (by assumption)
    · exact (h rfl).elim
  · simp only [dropViews, eraseAll_get] at he
    split at he
    · cases he
    · exact he

/-- A join point body's views it binds, taken off where it ended normally (#3806 item 6). -/
theorem loopDrops_vkeys : ∀ k ∈ loopDrops p body, k ∈ vkeys (Block.vlets p body) := fun _ hk =>
  of_decide_eq_true (List.mem_filter.1 hk).2

theorem FStepM.dropOk {r : Res Unit} (h : FStepM L Ms G r.st) (hk : ∀ k ∈ ks, k ∈ vkeys L) :
    FStepM L Ms G (r.dropOk ks).st := by
  cases r with
  | ok => exact h.trans (FStepM.drop hk)
  | err => exact h

theorem vs_runJp_unknown (_ : jps.lookup k = none) : AJp p jps st k args (.err (.jump k args) st) :=
  fun _ => FStepM.refl

theorem vs_runJp_done (h1 : jps.lookup k = some (ps, body)) (_ : ExecBlock p (bindT (ps.zip args) st) body r)
    (_ : r.jump? = none) (ih : ABlock p (bindT (ps.zip args) st) body r) :
    AJp p jps st k args (r.dropOk (loopDrops p body)) :=
  fun hp => ((FStepM.of_vk ⟨rfl, rfl⟩).trans (((ih hp).toM (vsumB_le _)).mono (jpsVlets_lookup h1) (jpsVmade_lookup h1))).dropOk
    fun _ hk => vkeys_mono (jpsVlets_lookup h1) (loopDrops_vkeys _ hk)

theorem vs_runJp_jump (h1 : jps.lookup k = some (ps, body))
    (_ : ExecBlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s))
    (_ : RunJp p jps (dropViews (loopDrops p body) s) k' a' r)
    (ih1 : ABlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s))
    (ih2 : AJp p jps (dropViews (loopDrops p body) s) k' a' r) :
    AJp p jps st k args r :=
  fun hp => (((FStepM.of_vk ⟨rfl, rfl⟩).trans (((ih1 hp).toM (vsumB_le _)).mono (jpsVlets_lookup h1)
    (jpsVmade_lookup h1))).trans (FStepM.drop fun _ hk => vkeys_mono (jpsVlets_lookup h1) (loopDrops_vkeys _ hk))).trans (ih2 hp)

/-- The entry a `let` of a direct call records: at the variable it binds, pointing at a variable
of a `from` position or where that variable's entry points. -/
theorem callEntry_some (hp : Good p) (h1 : EvalRhs p st r (.ok v t0)) (h : callEntry pat r t0 = some (k, e)) :
    ∃ y, (k, y) ∈ Stmt.vlets p (.let_ m pat t r) ∧
      (e.1 ∈ Stmt.vmade p (.let_ m pat t r) ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1) := by
  cases pat with
  | bind x =>
    cases r with
    | call c =>
      simp only [callEntry] at h
      split at h
      · cases h
      · rename_i hv
        simp only [Bool.not_eq_true] at hv
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨e0, h, rfl, rfl⟩ := h
        obtain ⟨y, hy, hs⟩ := evalRhs_rsrc hp h1 hv rfl h
        refine ⟨y, by simp [Stmt.vlets, letSrcs_call, hy], hs.imp (fun hs => ?_) id⟩
        simp only [Stmt.vmade]; exact List.mem_append_left _ (by rw [hs.1]; exact hs.2)
    | _ => simp [callEntry] at h
  | _ => simp [callEntry] at h

theorem vs_execStmt_letM (h1 : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmtM p st (.let_ m pat t r)
      ((r1.andThen (letTailT p pat)).record ((letEntry p st t pat r).or (callEntry pat r r1.st))) := fun hp => by
  have h0 : FStepM (Stmt.vlets p (.let_ m pat t r)) (Stmt.vmade p (.let_ m pat t r)) st (r1.andThen (letTailT p pat)).st :=
    ((ih hp).call_r (VStep.of_vk (VK.andThen (fun _ => vk_letTailT) r1))).mono
      (by simp only [Stmt.vlets]; exact List.subset_append_right _ _)
      (by simp only [Stmt.vmade]; exact List.subset_append_right _ _)
  cases hE : letEntry p st t pat r with
  | some ke =>
    obtain ⟨k, e⟩ := ke
    obtain ⟨y, hl, hy⟩ := letEntry_some (t := t) hE
    exact record_step hl hy h0 rfl
  | none =>
    rw [Option.none_or]
    cases r1 with
    | err x s1 =>
      have : ∀ o, ((Res.err x s1 : Res Value).andThen (letTailT p pat)).record o = .err x s1 := fun o => by
        rcases o with _ | ⟨k, e⟩ <;> rfl
      rw [this]; exact h0
    | ok v t0 =>
      rw [show (Res.ok v t0 : Res Value).st = t0 from rfl]
      cases hC : callEntry pat r t0 with
      | none => rw [Res.record_none]; exact h0
      | some ke =>
        obtain ⟨k, e⟩ := ke
        obtain ⟨y, hl, hy⟩ := callEntry_some (m := m) (t := t) hp h1 hC
        exact record_step hl hy h0 rfl

/-- After a run that makes the views `L`, a record of an entry from a source of a view of `L`. -/
theorem record_at {R : Res Unit} {L : List (String × String)}
    (hy : ∀ k' e u s, o = some (k', e) → R = .ok u s →
      ∃ y, (k', y) ∈ L ∧ (e.1 ∈ Ms ∨ ∃ e', G.views[y]? = some e' ∧ e'.1 = e.1))
    (h0 : FStepM L Ms G R.st) : FStepM L Ms G (R.record o).st := by
  rcases o with _ | ⟨k', e⟩
  · rw [Res.record_none]; exact h0
  cases R with
  | err => exact h0
  | ok u s =>
    obtain ⟨y, hl, hy⟩ := hy k' e u s rfl rfl
    exact stamp_fstep hl hy h0

/-- Dropping the entry at a key of the views `L`. -/
theorem FStepM.erase {L : List (String × String)} (hk : k ∈ vkeys L) :
    FStepM L Ms s { s with views := s.views.erase k } := by
  refine ⟨⟨Nat.le_refl _, fun k' hk' => .inl ?_⟩, fun n K N M _ _ _ _ _ k' e _ he => .inl ?_⟩
  · by_cases ek : k = k'
    · subst ek; exact hk
    · exact (hk' (by simp [Std.HashMap.getElem?_erase, ek])).elim
  · by_cases ek : k = k'
    · subst ek; simp at he
    · simpa [Std.HashMap.getElem?_erase, ek] using he

theorem letEntry_key (h : letEntry p st t (.bind x) r = some (k, e)) : k = x := by
  cases r with
  | call c =>
    simp only [letEntry, Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, h, _⟩ := h; exact h.symm
  | atom a =>
    cases a with
    | var y =>
      simp only [letEntry] at h
      split at h
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, h, _⟩ := h; exact h.symm
      · cases h
    | _ => simp [letEntry] at h
  | tuple as =>
    simp only [letEntry] at h
    split at h
    · exact (holdEntry_some h).1
    · cases h
  | ctor n fs =>
    simp only [letEntry] at h
    split at h
    · exact (holdEntry_some h).1
    · cases h
  | _ => simp [letEntry] at h

theorem callEntry_key (h : callEntry (.bind x) r s = some (k, e)) : k = x := by
  cases r with
  | call c =>
    simp only [callEntry] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨_, _, h, _⟩ := h; exact h.symm
  | _ => simp [callEntry] at h
theorem vlets_assign (h : (pl.path.isEmpty && p.mv pl.root) = true) :
    Stmt.vlets p (.assign pl r) = Stmt.vlets p (.let_ m (.bind pl.root) (tyName "StrView") r) := by
  simp only [Stmt.vlets, h, ↓reduceIte]

theorem vmade_assign (h : (pl.path.isEmpty && p.mv pl.root) = true) :
    Stmt.vmade p (.assign pl r) = Stmt.vmade p (.let_ m (.bind pl.root) (tyName "StrView") r) := by
  simp only [Stmt.vmade, h, ↓reduceIte]

theorem vs_execStmt_assignM (h1 : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmtM p st (.assign pl r) (repoint p st pl r r1) := fun hp => by
  have hcp : Rhs.copyPairs p r ⊆ Stmt.vlets p (.assign pl r) := by
    simp only [Stmt.vlets]; exact List.subset_append_right _ _
  have hcm : Rhs.copyMade p r ⊆ Stmt.vmade p (.assign pl r) := by
    simp only [Stmt.vmade]; exact List.subset_append_right _ _
  unfold repoint
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    obtain ⟨hm, hne⟩ := hc
    have hm' : (pl.path.isEmpty && p.mv pl.root) = true := by simp [hm.1, hm.2]
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    have hk : pl.root ∈ vkeys (Stmt.vlets p (.assign pl r)) := List.mem_map.2 ⟨(pl.root, y), by
      simp only [Stmt.vlets, hm', ↓reduceIte]; exact List.mem_append_left _ (List.mem_map.2 ⟨y, hy, rfl⟩), rfl⟩
    have hlet : Stmt.vlets p (.let_ false (.bind pl.root) (tyName "StrView") r) = Stmt.vlets p (.assign pl r) :=
      (vlets_assign (r := r) (m := false) hm').symm
    have hmlet : Stmt.vmade p (.let_ false (.bind pl.root) (tyName "StrView") r) = Stmt.vmade p (.assign pl r) :=
      (vmade_assign (r := r) (m := false) hm').symm
    cases r1 with
    | err x s1 =>
      exact record_at (fun _ _ _ _ _ h => by cases h) (((ih hp).mono hcp hcm).trans (FStepM.erase (s := s1) hk))
    | ok v t0 =>
      refine record_at (fun k' e _ _ ho _ => ?_) ((((ih hp).mono hcp hcm).trans (FStepM.erase (s := t0) hk)).trans
        (FStepM.of_vk (vk_assignTailT (pl := pl) (v := v) _)))
      replace ho := Option.eq_some_of_filter_eq_some ho
      cases hE : letEntry p st (tyName "StrView") (.bind pl.root) r with
      | some ke =>
        rw [hE, Option.some_or] at ho; cases ho
        obtain ⟨y', hl, hy'⟩ := letEntry_some (m := false) hE
        exact ⟨y', by rw [← hlet]; exact hl, by rw [← hmlet]; exact hy'⟩
      | none =>
        rw [hE, Option.none_or] at ho
        obtain ⟨y', hl, hy'⟩ := callEntry_some (m := false) (t := tyName "StrView") hp h1 ho
        exact ⟨y', by rw [← hlet]; exact hl, by rw [← hmlet]; exact hy'⟩
  · exact ((ih hp).call_r (VStep.of_vk (VK.andThen (fun _ => vk_assignTailT) r1))).mono hcp hcm

/-- After an assignment that re-points `pl.root` and ends normally, an entry at `pl.root` is one
it recorded from a source of the assignment, whatever entry was there before. -/
theorem repoint_root (hp : Good p) (h1 : EvalRhs p st r (.ok v t0))
    (hc : (pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty) = true)
    (he : (repoint p st pl r (.ok v t0)).st.views[pl.root]? = some e) :
    ∃ y, (pl.root, y) ∈ Stmt.vlets p (.assign pl r) ∧
      (e.1 ∈ Stmt.vmade p (.assign pl r) ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1) := by
  have hm : (pl.path.isEmpty && p.mv pl.root) = true := by
    simp only [Bool.and_eq_true] at hc ⊢; exact hc.1
  rw [vlets_assign (r := r) (m := false) hm, vmade_assign (r := r) (m := false) hm]
  have hvk := vk_assignTailT (pl := pl) (v := v) { t0 with views := t0.views.erase pl.root }
  unfold repoint at he; rw [if_pos hc] at he
  simp only [Res.eraseView, Res.andThen] at he
  have hv2 : (assignTailT pl v { t0 with views := t0.views.erase pl.root }).st.views = t0.views.erase pl.root :=
    hvk.1
  cases hA : assignTailT pl v { t0 with views := t0.views.erase pl.root } with
  | err x s2 =>
    rw [hA] at hv2 he; simp only [Res.st] at hv2
    unfold Res.record at he; split at he <;> simp_all
  | ok u s2 =>
    rw [hA] at hv2 he; simp only [Res.st] at hv2
    unfold Res.record at he
    split at he
    · rename_i k e0 _ _ ho _
      replace ho := Option.eq_some_of_filter_eq_some ho
      have hk : k = pl.root ∧ ∃ y, (k, y) ∈ Stmt.vlets p (.let_ false (.bind pl.root) (tyName "StrView") r) ∧
          (e0.1 ∈ Stmt.vmade p (.let_ false (.bind pl.root) (tyName "StrView") r) ∨
            ∃ e', st.views[y]? = some e' ∧ e'.1 = e0.1) := by
        cases hE : letEntry p st (tyName "StrView") (.bind pl.root) r with
        | some ke' =>
          rw [hE, Option.some_or] at ho; cases ho
          exact ⟨letEntry_key hE, letEntry_some (m := false) hE⟩
        | none =>
          rw [hE, Option.none_or] at ho
          exact ⟨callEntry_key ho, callEntry_some (m := false) (t := tyName "StrView") hp h1 ho⟩
      obtain ⟨ek, y, hl, hy⟩ := hk
      subst ek
      simp only [Res.st, stamp, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he
      subst he
      exact ⟨y, hl, hy⟩
    · simp only [Res.st, hv2] at he; simp at he

theorem vs_execStmt_let (h1 : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmt p st (.let_ m pat t r)
      ((r1.andThen (letTailT p pat)).record ((letEntry p st t pat r).or (callEntry pat r r1.st))) :=
  fun hp => (vs_execStmt_letM h1 ih hp).rel

theorem vs_execStmt_assign (h1 : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmt p st (.assign pl r) (repoint p st pl r r1) :=
  fun hp => (vs_execStmt_assignM h1 ih hp).rel

theorem vs_execStmt_ifErr (h : (atomValue p c >>= asBool) st = .err e s) : AStmt p st (.if_ c t el) (.err e s) :=
  fun _ => FStepR.of_call (VStep.of_err h (VK.bind vk_atomValue fun _ => vk_asBool))

theorem vs_execStmt_ifTrue (h : (atomValue p c >>= asBool) st = .ok true s) (_ : ExecBlock p s t r)
    (ih : ABlock p s t r) : AStmt p st (.if_ c t el) r :=
  fun hp => FStepR.call_l (VStep.of_ok h (VK.bind vk_atomValue fun _ => vk_asBool))
    ((ih hp).mono (by simp only [Stmt.vlets]; exact List.subset_append_left _ _)
      (by simp only [Stmt.vsum, Block.vsumB]; exact VSum.le_union_l))

theorem vs_execStmt_ifFalse (h : (atomValue p c >>= asBool) st = .ok false s) (_ : ExecBlock p s el r)
    (ih : ABlock p s el r) : AStmt p st (.if_ c t el) r :=
  fun hp => FStepR.call_l (VStep.of_ok h (VK.bind vk_atomValue fun _ => vk_asBool))
    ((ih hp).mono (by simp only [Stmt.vlets]; exact List.subset_append_right _ _)
      (by simp only [Stmt.vsum, Block.vsumB]; exact VSum.le_union_r))

theorem vs_execStmt_matchErr (h : atomValue p a st = .err e s) : AStmt p st (.match_ a arms) (.err e s) :=
  fun _ => FStepR.of_call (VStep.of_err h vk_atomValue)

theorem selectArmQ_vsum : ∀ {arms : List (Pat × Block)}, selectArmQ p arms v = some (q, bs, b) →
    (Block.vsumB p (p.armB a q b)).Le (Stmt.vsumArms p a arms)
  | [], h => by simp [selectArmQ] at h
  | (q', b') :: arms, h => by
    simp only [selectArmQ, List.findSome?_cons] at h
    rw [vsumArms_cons]
    cases hm : matchPat p q' v with
    | none => rw [hm] at h; exact (selectArmQ_vsum (by simpa using h)).trans VSum.le_union_r
    | some bs' =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h; exact VSum.le_union_l

theorem vs_execStmt_matchArm (h1 : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (h3 : p.armLet a q = none) (_ : ExecBlock p (bindT bs s) b r) (ih : ABlock p (bindT bs s) b r) :
    AStmt p st (.match_ a arms) r :=
  fun hp => FStepR.call_l (VStep.of_ok h1 vk_atomValue) (FStepR.call_l (VStep.of_vk ⟨rfl, rfl⟩)
    ((ih hp).mono (by simpa only [Stmt.vlets, vlets_armB, Prog.armPairs, h3, List.nil_append] using
      selectArmQ_vlets (a := a) h2) (by
        have h := selectArmQ_vsum (a := a) h2
        rw [show p.armB a q b = b by simp [Prog.armB, h3]] at h
        simpa only [Stmt.vsum] using h)))

theorem vs_execStmt_matchLet (h1 : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (_ : p.armLet a q = some xy) (_ : ExecBlock p s (p.armB a q b) r) (ih : ABlock p s (p.armB a q b) r) :
    AStmt p st (.match_ a arms) r :=
  fun hp => FStepR.call_l (VStep.of_ok h1 vk_atomValue)
    ((ih hp).mono (by simp only [Stmt.vlets]; exact selectArmQ_vlets h2)
      (by simp only [Stmt.vsum]; exact selectArmQ_vsum h2))

theorem vs_execStmt_matchNone (h1 : atomValue p a st = .ok v s) (_ : selectArm p arms v = none) :
    AStmt p st (.match_ a arms) (.err (.panic "unreachable") s) :=
  fun _ => FStepR.of_call (VStep.of_ok h1 vk_atomValue)

theorem vs_execStmt_loop (_ : LoopIter p st l body r) (ih : ALoop p st l body r) : AStmt p st (.loop l body) r :=
  fun hp => (ih hp).mono (by simp only [Stmt.vlets]; exact List.Subset.refl _) (VSum.Le.refl _)

theorem vs_execStmt_par (_ : ExecPar p st bs r) (ih : APar p st bs r) : AStmt p st (.par bs) r :=
  fun hp => (ih hp).rel

theorem vs_execStmt_assert (_ : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmt p st (.assert r) (r1.andThen assertTail) :=
  fun hp => ((ih hp).call_r (VStep.of_vk (VK.andThen (fun _ => vk_assertTail) r1))).rel

theorem vs_execStmt_rhs (_ : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmt p st (.rhs r) (r1.andThen fun _ => pure ()) :=
  fun hp => ((ih hp).call_r (VStep.of_vk (VK.andThen (fun _ => VK.pure _) r1))).rel

theorem vs_execStmt_simple (_ : s.compound = false) (_ : RetLive st s) : AStmt p st s ((simpleStmt p s st).retMark s) :=
  fun _ => FStepR.of_vk (by rw [(Res.retMark_vk _ s).1, (Res.retMark_vk _ s).2]; exact vk_simpleStmt st)

theorem loopStep_eq (h : loopStep l r = r') : r'.st.views = r.st.views ∧ r'.st.next = r.st.next := by
  rw [← h]; exact loopStep_st l r

/-- A loop whose body runs once makes its entries as its body does. -/
theorem vsumB_le_loop : (Block.vsumB p body).Le (Stmt.vsum p (.loop l body)) := by
  simp only [Stmt.vsum]; split
  · rename_i hc; simp only [Bool.and_eq_true] at hc; unfold Block.vsumB; rw [if_pos hc.2]; exact VSum.Le.refl _
  · exact vsumB_le body

theorem vs_loopIter_again (hb : ExecBlock p st body r1) (h2 : loopStep l r1 = .ok true s)
    (_ : LoopIter p (dropViews (loopDrops p body) s) l body r) (ih1 : ABlock p st body r1)
    (ih2 : ALoop p (dropViews (loopDrops p body) s) l body r) : ALoop p st l body r := fun hp => by
  have hS : Stmt.vsum p (.loop l body) = VSum.prod (Block.vlets p body) (Block.vmade p body) := by
    simp only [Stmt.vsum]; split
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact (once_again hb hc.1 h2).elim
    · rfl
  have h3 := ih2 hp
  show FStepR (Block.vlets p body) (Stmt.vsum p (.loop l body)) st r.st
  rw [hS] at h3 ⊢
  exact ((((ih1 hp).toM (vsumB_le _)).trans (FStepM.of_vk (loopStep_eq h2))).trans
    (FStepM.drop fun _ hk => (List.mem_filter.1 hk).2 |> of_decide_eq_true)).trans
    (h3.toM (VSum.Le.refl _)) |>.rel

theorem vs_loopIter_exit (_ : ExecBlock p st body r1) (h2 : loopStep l r1 = .ok false s)
    (ih1 : ABlock p st body r1) : ALoop p st l body (.ok () s) :=
  fun hp => ((ih1 hp).mono (List.Subset.refl _) vsumB_le_loop).call_r (VStep.of_vk (loopStep_eq h2))

theorem vs_loopIter_err (_ : ExecBlock p st body r1) (h2 : loopStep l r1 = .err e s)
    (ih1 : ABlock p st body r1) : ALoop p st l body (.err e s) :=
  fun hp => ((ih1 hp).mono (List.Subset.refl _) vsumB_le_loop).call_r (VStep.of_vk (loopStep_eq h2))

theorem vs_execPar_nil : APar p st [] (.ok () st) := fun _ => FStepM.refl

theorem vs_execPar_err (_ : ExecBlock p st b (.err e s)) (ih : ABlock p st b (.err e s)) :
    APar p st (b :: bs) (.err e s) :=
  fun hp => ((ih hp).toM (vsumB_le _)).mono (by simp only [Stmt.vletsBranches]; exact List.subset_append_left _ _)
    (by simp only [Stmt.vmadeBranches]; exact List.subset_append_left _ _)

theorem vs_execPar_ok (_ : ExecBlock p st b (.ok () s)) (_ : ExecPar p s bs r) (ih1 : ABlock p st b (.ok () s))
    (ih2 : APar p s bs r) : APar p st (b :: bs) r :=
  fun hp => (((ih1 hp).toM (vsumB_le _)).mono (by simp only [Stmt.vletsBranches]; exact List.subset_append_left _ _)
      (by simp only [Stmt.vmadeBranches]; exact List.subset_append_left _ _)).trans
    ((ih2 hp).mono (by simp only [Stmt.vletsBranches]; exact List.subset_append_right _ _)
      (by simp only [Stmt.vmadeBranches]; exact List.subset_append_right _ _))

theorem views_invokeLoop (h : InvokeLoop p tgt f args st r) : AInvoke p tgt f args st r :=
  InvokeLoop.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_afterBody (h : AfterBody p tgt f ρ sig st r) : AAfter p tgt f ρ sig st r :=
  AfterBody.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_checkAll (h : CheckAll p st rs r) : ACheck p st rs r :=
  CheckAll.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_callFn (h : CallFn p st c r) : ACall p st c r :=
  CallFn.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_evalRhs (h : EvalRhs p st rhs r) : ARhs p st rhs r :=
  EvalRhs.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_execBlockR (h : ExecBlock p st b r) : ABlock p st b r :=
  ExecBlock.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_execSeq (h : ExecSeq p jps st ss r) : ASeq p jps st ss r :=
  ExecSeq.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_runJp (h : RunJp p jps st k args r) : AJp p jps st k args r :=
  RunJp.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_execStmtR (h : ExecStmt p st s r) : AStmt p st s r :=
  ExecStmt.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_loopIter (h : LoopIter p st l body r) : ALoop p st l body r :=
  LoopIter.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

theorem views_execPar (h : ExecPar p st bs r) : APar p st bs r :=
  ExecPar.rec
    (motive_1 := fun p tgt f args G r _ => AInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => AAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => ACheck p G rs r)
    (motive_4 := fun p G c r _ => ACall p G c r)
    (motive_5 := fun p G rhs r _ => ARhs p G rhs r)
    (motive_6 := fun p G b r _ => ABlock p G b r)
    (motive_7 := fun p jps G ss r _ => ASeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => AJp p jps G k args r)
    (motive_9 := fun p G s r _ => AStmt p G s r)
    (motive_10 := fun p G l body r _ => ALoop p G l body r)
    (motive_11 := fun p G bs r _ => APar p G bs r)
    vs_requiresErr vs_body vs_become vs_becomeUnknown vs_ret vs_abort
    vs_checkAll_nil vs_checkAll_err vs_checkAll_notBool vs_checkAll_false vs_checkAll_true
    vs_callFn_argsErr vs_callFn_builtin vs_callFn_unknown vs_callFn_fn
    vs_callFn_closNone vs_callFn_closUnknown vs_callFn_clos
    vs_evalRhs_call vs_evalRhs_prop vs_evalRhs_try vs_evalRhs_simple
    vs_execBlock_mk
    vs_execSeq_nil vs_execSeq_jp vs_execSeq_ok vs_execSeq_err vs_execSeq_jumpOk vs_execSeq_jumpErr
    vs_runJp_unknown vs_runJp_done vs_runJp_jump
    vs_execStmt_let vs_execStmt_assign vs_execStmt_ifErr vs_execStmt_ifTrue vs_execStmt_ifFalse
    vs_execStmt_matchErr vs_execStmt_matchArm vs_execStmt_matchLet vs_execStmt_matchNone vs_execStmt_loop vs_execStmt_par
    vs_execStmt_assert vs_execStmt_rhs vs_execStmt_simple
    vs_loopIter_again vs_loopIter_exit vs_loopIter_err
    vs_execPar_nil vs_execPar_err vs_execPar_ok
    h

/-- `views_execBlockR`, forgetting the order. -/
theorem views_execBlock (h : ExecBlock p st b r) (hp : Good p) :
    FStepM (Block.vlets p b) (Block.vmade p b) st r.st :=
  (views_execBlockR h hp).toM (vsumB_le _)

/-- `views_execStmtR`, forgetting the order. -/
theorem views_execStmt (h : ExecStmt p st s r) (hp : Good p) :
    FStepM (Stmt.vlets p s) (Stmt.vmade p s) st r.st :=
  (views_execStmtR h hp).toM (vsum_le_stmt _)

/-- A right-hand side that passes nothing by copy changes no entry of its caller's frames. -/
theorem views_evalRhs_noCopy (hp : Good p) {r : Rhs} (hn : Rhs.noCopy p r = true)
    (h : EvalRhs p st (Rhs.ren p ρ r) r') : VCall st r'.st :=
  (views_evalRhs h hp).vcall (noCopy_pairs (by rw [noCopy_ren]; exact hn))

/-- Contracts that pass nothing by copy change no entry of their caller's frames. -/
theorem views_checkAll_vcall (hp : Good p) {rs : List Rhs} (hn : ∀ r ∈ rs, Rhs.noCopy p r = true)
    (h : CheckAll p st (rs.map (Rhs.ren p ρ)) r) : VCall st r.st :=
  (views_checkAll h hp).vcall (contracts_nocopyR hn)

end YanCore.Ref
