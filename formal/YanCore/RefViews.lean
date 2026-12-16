import YanCore.Ref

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

theorem lookup_cons' (k x : String) (b : β) (l : List (String × β)) :
    ((k, b) :: l).lookup x = if x = k then some b else l.lookup x := by
  simp only [List.lookup]
  cases h : x == k <;> simp_all

theorem lookup_none : ∀ {l : List (String × β)} {x : String}, x ∉ l.map Prod.fst → l.lookup x = none
  | [], _, _ => rfl
  | (k, b) :: l, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookup_cons', if_neg h.1, lookup_none h.2]


/-- A signal no rule catches. -/
def _root_.YanCore.Sig.weak : Sig → Bool
  | .panic _ | .unsupported _ | .outOfFuel => true
  | _ => false

/-- Both results come from states that agree on the output, and change nothing else. -/
def ROut (r r' : Res α) (s t : St) : Prop :=
  (∃ a o, r = .ok a { s with out := o } ∧ r' = .ok a { t with out := o }) ∨
    (∃ e o, e.weak = true ∧ r = .err e { s with out := o } ∧ r' = .err e { t with out := o })

/-- An action whose result and output depend on the output alone. -/
def OutOnly (m : M α) : Prop := ∀ s t : St, s.out = t.out → ROut (m s) (m t) s t

theorem OutOnly.pure (a : α) : OutOnly (Pure.pure a : M α) := fun s t h =>
  .inl ⟨a, s.out, by simp, by simp [h]⟩

theorem OutOnly.throw (e : Sig) (he : e.weak = true) : OutOnly (MonadExcept.throw e : M α) :=
  fun s t h => .inr ⟨e, s.out, he, by simp, by simp [h]⟩

theorem OutOnly.ite {c : Prop} [Decidable c] {a b : M α} (ha : OutOnly a) (hb : OutOnly b) :
    OutOnly (if c then a else b) := by split <;> assumption

theorem OutOnly.print (x : String) :
    OutOnly (α := Value) (do
      modify fun st : St => { st with out := st.out.push x }
      return .unit) := fun s t h =>
  .inl ⟨.unit, s.out.push x, by simp, by simp [h]⟩

theorem strOp_outOnly : OutOnly (strOp name vs) := by
  unfold strOp
  repeat' split
  all_goals (try dsimp only)
  all_goals (repeat' (first | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl))

theorem intrinsic_outOnly (h : intrinsic name vs = some act) : OutOnly act := by
  unfold intrinsic at h
  dsimp only at h
  by_cases hs : strName name = true
  · repeat' split at h
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals subst h
    all_goals first | exact strOp_outOnly | (repeat' (first | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl))
  repeat' split at h
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals subst h
  all_goals (try dsimp only)
  all_goals (repeat' (first | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl))

theorem builtin_outOnly (h : builtin c vs = some act) : OutOnly act := by
  unfold builtin at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    split
    · exact OutOnly.print _
    · exact OutOnly.throw _ rfl
  · exact intrinsic_outOnly h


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

/-- The views the bodies of some join points make. -/
def jpsVlets (p : Prog) (jps : List (String × (List String × Block))) : List (String × String) :=
  jps.flatMap fun j => Block.vlets p j.2.2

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
    Block.vlets p (p.armB a q b) = (p.armLet a q).toList ++ Block.vlets p b := by
  cases h : p.armLet a q with
  | none => simp [Prog.armB, h]
  | some xy =>
    obtain ⟨x, y⟩ := xy
    simp [Prog.armB, h, Block.vlets, Stmt.vlets, Rhs.letSrcs, Rhs.viewSrcs, Rhs.viewSrc?, Rhs.copySrcs, Rhs.copyPairs]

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

theorem copySrcs_ren (ty : Ty) (r : Rhs) : Rhs.copySrcs ty (Rhs.ren p ρ r) = (Rhs.copySrcs ty r).map (rn p ρ) := by
  cases r with
  | atom a => cases a <;> simp only [Rhs.ren, Atom.ren, Rhs.copySrcs] <;> (try split) <;> rfl
  | _ => rfl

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

/-- A renamed arm copies a view only where the arm does: a binder or variable the renaming sends
to a nullary variant copies none. -/
theorem armLet_ren (a : Atom) (q : Pat) :
    (p.armLet (Atom.ren p ρ a) (Pat.ren p ρ q)).toList ⊆ (p.armLet a q).toList.map (rn2 p ρ) := by
  cases a <;> cases q <;> simp only [Atom.ren, Pat.ren, Prog.armLet, Option.toList_none] <;>
    try exact List.nil_subset _
  rename_i y x
  by_cases hx : p.nul x <;> by_cases hy : p.nul y <;> simp [rn, hx, hy] <;> split <;> simp [rn, hx, hy]

-- The views a renamed statement makes are among the statement's, renamed.
mutual
theorem vlets_ren_stmt (hρ : ∀ x, p.mv (rn p ρ x) = p.mv x) : ∀ s : Stmt, Stmt.vlets p (Stmt.ren p ρ s) ⊆ (Stmt.vlets p s).map (rn2 p ρ)
  | .let_ m pat t r => by
    simp only [Stmt.ren, Stmt.vlets, copyPairs_ren hρ, List.map_append]
    refine append_sub ?_ (List.Subset.refl _)
    cases pat with
    | bind x =>
      simp only [Pat.ren, letSrcs_ren, List.map_map]
      exact List.Subset.refl _
    | _ => simp only [Pat.ren]; exact List.nil_subset _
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

/-- A name of a view `let`: not a nullary variant, not `out`. -/
def NoOut (p : Prog) (z : String) : Prop := p.nul z = false ∧ z ≠ "out"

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
    have hv := hc.2
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    rotate_left
    · exact copyPairs_noOut hc.1 z hz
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
    | _ => simp [vnames] at hz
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
    have hv := hc.2
    simp only [Stmt.vlets, vnames_append, List.mem_append] at hz
    rcases hz with hz | hz
    rotate_left
    · exact copyPairs_noOut hc.1 z hz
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
      | none => simp [h, vnames] at hz
      | some xz =>
        obtain ⟨x, w⟩ := xz
        simp only [h, vletOk, Rhs.letSrcs, Rhs.viewSrcs, Rhs.viewSrc?, Rhs.copySrcs, Bool.and_eq_true,
          List.all_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hk
        simp [h, vnames] at hz
        have hv := hk.1 w (by simp)
        rcases hz with rfl | rfl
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
      (∀ xy ∈ Block.vlets p f.body, xy.1 ∉ f.params.map (·.name)) ∧ Block.jpsKeep p f.body = true ∧
      (∀ x ∈ vnames (Block.vlets p f.body), f.ensures.all (Rhs.noWrite x) = true) ∧
      "out" ∉ vnames (Block.vlets p f.body) := by
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true, List.all_eq_true] at hf
  have hf := hf.1
  refine ⟨fun z hz => (vlets_nonnul_block _ hf.1.2 z hz).1, fun xy hxy hm => ?_, hf.2.1.1.1.1,
    fun x hx => List.all_eq_true.2 (hf.2.1.1.2 x hx), fun hm => (vlets_nonnul_block _ hf.1.2 _ hm).2 rfl⟩
  obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
  have := hf.2.1.1.1.2 xy hxy q hq
  simp [e] at this

/-- A clean function keeps the parameters a direct call passes as views of its arguments. -/
theorem Fn.clean_borrows {f : Fn} (hf : f.clean p = true) {q : Param} (hq : q ∈ f.params) (hv : f.borrows q = true) :
    f.keeps q.name = true := by
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true, List.all_eq_true] at hf
  simpa [hv] using hf.1.2.1.2 q hq

/-- A clean function's `inout` parameters hold no view (`Prog.mv`). -/
theorem Fn.clean_inout {f : Fn} (hf : f.clean p = true) {q : Param} (hq : q ∈ f.params) (hi : q.conv = .inout) :
    p.mv q.name = false := by
  simp only [Fn.clean, Fn.viewsClean, Bool.and_eq_true, List.all_eq_true] at hf
  have := hf.1.2.2 q hq
  rw [hi, show (Conv.inout != Conv.inout) = false from rfl] at this
  simpa using this

/-- A clean function has no `inout` parameter that a call passes by copy (`Param.viewIn`). -/
theorem Fn.clean_viewIn {f : Fn} (hf : f.clean p = true) {q : Param} (hq : q ∈ f.params) : q.viewIn p = false := by
  cases hc : q.conv with
  | inout => simp [Param.viewIn, Fn.clean_inout hf hq hc]
  | _ => simp only [Param.viewIn, hc]; rfl

/-- A call of a clean function passes nothing by copy. -/
theorem copies_clean {f : Fn} (hf : f.clean p = true) : copies p n c f = [] := by
  unfold copies
  refine List.filterMap_eq_nil_iff.2 fun ⟨q, a⟩ hm => ?_
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> simp [Fn.clean_viewIn hf (List.of_mem_zip hm).1]
  · rfl
  · rfl

/-- In a program of clean functions no call passes anything by copy, so none re-points a view. -/
theorem copyPairs_good (hp : Good p) (r : Rhs) : Rhs.copyPairs p r = [] := by
  have hk : ∀ (c : Call) (f : Fn), p.fns[c.callee]? = some f → c.copyKeys p f = [] := fun c f hf => by
    unfold Call.copyKeys
    refine List.filterMap_eq_nil_iff.2 fun ⟨q, a⟩ hm => ?_
    rcases a with ⟨k, a⟩ | _ | _
    · cases k <;> cases a <;> simp [Fn.clean_viewIn (hp.fns _ _ hf) (List.of_mem_zip hm).1]
    · rfl
    · rfl
  cases r with
  | call c | prop c | try_ c =>
    simp only [Rhs.copyPairs]
    split
    · rfl
    · cases hf : p.fns[c.callee]? with
      | none => rfl
      | some f => simp [hk c f hf]
  | _ => rfl

theorem noWriteC_good (hp : Good p) (x : String) (r : Rhs) : Rhs.noWriteC p x r = Rhs.noWrite x r := by
  simp [Rhs.noWriteC, copyPairs_good hp]

/-- Ending a call that passes nothing by copy changes nothing. -/
theorem copyEnd_nil (srcs : List String) (r : Res Value) : copyEnd srcs [] r = r := by
  unfold copyEnd; split <;> rfl

/-- A clean function's parameters take no entry as an `inout` parameter passed by copy. -/
theorem viewArgEnt_clean {f : Fn} (hf : f.clean p = true) {q : Param} (hq : q ∈ f.params) :
    viewArgEnt p f st q (.val k (.var y)) =
      if q.viewLet then st.views[y]? else if f.strFrom q then viewOf st y else none := by
  simp only [viewArgEnt, Fn.clean_viewIn hf hq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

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
`G`, or is at a name in `N` and points at a name in `N` or where an entry in `G` at a name in `N`
points. -/
def VNew (n : Nat) (K N : List String) (G G' : St) : Prop :=
  ∀ k e, Keyed k n → G'.views[k]? = some e → G.views[k]? = some e ∨
    (k ∈ K ∧ (e.1 ∈ N ∨ ∃ k' ∈ N, ∃ e', G.views[k']? = some e' ∧ e'.1 = e.1))

theorem VNew.of_keep (h : ∀ k, Keyed k n → G'.views[k]? = G.views[k]?) : VNew n K N G G' :=
  fun k e hk he => .inl (by rw [← h k hk]; exact he)

theorem VNew.trans (hN : ∀ z ∈ N, Keyed z n) (h1 : VNew n K N G G') (h2 : VNew n K N G' G'') : VNew n K N G G'' := by
  intro k e hk he
  rcases h2 k e hk he with h | ⟨hkN, h⟩
  · exact h1 k e hk h
  · refine .inr ⟨hkN, ?_⟩
    rcases h with h | ⟨k', hk', e', he', he1⟩
    · exact .inl h
    · rcases h1 k' e' (hN k' hk') he' with h | ⟨-, h⟩
      · exact .inr ⟨k', hk', e', h, he1⟩
      · rw [← he1]; exact h

/-- A run of text that makes the views `L`, within a frame. -/
def FStep (L : List (String × String)) (G G' : St) : Prop :=
  VStep (· ∈ vkeys L) G G' ∧
    ∀ n K N, n ≤ G.next → (∀ z ∈ N, Keyed z n) → (∀ z ∈ vkeys L, z ∈ K) → (∀ z ∈ vsrcs L, z ∈ N) →
      VNew n K N G G'

theorem FStep.refl : FStep L G G := ⟨VStep.refl, fun _ _ _ _ _ _ _ => VNew.of_keep fun _ _ => rfl⟩

theorem FStep.of_call (h : VStep (fun _ => False) G G') : FStep L G G' :=
  ⟨h.mono fun _ e => e.elim, fun _ _ _ hn _ _ _ => VNew.of_keep fun _ hk => h.keep (hk.mono hn)⟩

theorem FStep.of_vk (h : G'.views = G.views ∧ G'.next = G.next) : FStep L G G' := FStep.of_call (VStep.of_vk h)

theorem FStep.mono (h : FStep L G G') (hl : L ⊆ L') : FStep L' G G' :=
  ⟨h.1.mono fun _ hk => vkeys_mono hl hk, fun n K N hn hN hK hL =>
    h.2 n K N hn hN (fun z hz => hK z (vkeys_mono hl hz)) fun z hz => hL z (vsrcs_mono hl hz)⟩

theorem FStep.trans (h1 : FStep L G G') (h2 : FStep L G' G'') : FStep L G G'' :=
  ⟨h1.1.trans h2.1, fun n K N hn hN hK hL =>
    (h1.2 n K N hn hN hK hL).trans hN (h2.2 n K N (Nat.le_trans hn h1.1.1) hN hK hL)⟩

theorem FStep.call_l (h1 : VStep (fun _ => False) G G') (h2 : FStep L G' G'') : FStep L G G'' :=
  (FStep.of_call h1).trans h2

theorem FStep.call_r (h1 : FStep L G G') (h2 : VStep (fun _ => False) G' G'') : FStep L G G'' :=
  h1.trans (FStep.of_call h2)

/-! ### A view `let` -/

theorem Res.record_none (r : Res Unit) : r.record none = r := by cases r <;> rfl

theorem viewOf_src (h : viewOf st y = some e) : e.1 = y ∨ st.views[y]? = some e := by
  unfold viewOf at h
  split at h
  · cases h; exact .inr (by assumption)
  · split at h
    · cases h; exact .inl rfl
    · cases h

theorem letEntry_some (h : letEntry p st t pat r = some (k, e)) :
    ∃ y, (k, y) ∈ Stmt.vlets p (.let_ m pat t r) ∧ (e.1 = y ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1) := by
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
        refine ⟨y, by simp [Stmt.vlets, letSrcs_call, viewSrcs_some hy], ?_⟩
        split at h
        · rcases viewOf_src h with h | h
          · exact .inl h
          · exact .inr ⟨_, h, rfl⟩
        · repeat' split at h
          all_goals (try cases h)
          rename_i hv
          rcases viewOf_src hv with h | h
          · exact .inl h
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
    | _ => simp [letEntry] at h
  | _ => simp [letEntry] at h

theorem record_step {R R' : Res Unit} {L : List (String × String)} (hl : (k, y) ∈ L)
    (hy : e.1 = y ∨ ∃ e', G.views[y]? = some e' ∧ e'.1 = e.1) (h0 : VStep (fun _ => False) G R.st)
    (hrec : R' = R.record (some (k, e))) : FStep L G R'.st := by
  subst hrec
  cases R with
  | err => exact FStep.of_call h0
  | ok u s =>
    show FStep L G (stamp k e s)
    refine ⟨⟨h0.1, fun k' hk' => ?_⟩, fun n K N hn hN hK hL => ?_⟩
    · by_cases e' : k = k'
      · subst e'; exact .inl (List.mem_map.2 ⟨_, hl, rfl⟩)
      · have : (stamp k e s).views[k']? = s.views[k']? := by
          simp [stamp, Std.HashMap.getElem?_insert, e']
        rw [this] at hk'
        exact (h0.2 k' hk').elim False.elim .inr
    · intro k' e' hk' he'
      by_cases ek : k = k'
      · subst ek
        simp only [stamp, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he'
        subst he'
        have hkN : k ∈ K := hK k (List.mem_map.2 ⟨_, hl, rfl⟩)
        have hyN : y ∈ N := hL y (List.mem_map.2 ⟨_, hl, rfl⟩)
        refine .inr ⟨hkN, ?_⟩
        rcases hy with h | ⟨e'', h, h'⟩
        · exact .inl (by rw [h]; exact hyN)
        · exact .inr ⟨y, hyN, e'', h, h'⟩
      · simp only [stamp, Std.HashMap.getElem?_insert, beq_iff_eq, ek, ↓reduceIte] at he'
        exact .inl (by rw [← h0.keep (hk'.mono hn)]; exact he')

theorem builtin_str {c : Call} (hn : strName c.callee = true) : builtin c vs = some (strOp c.callee vs) := by
  simp only [strName, Bool.or_eq_true, beq_iff_eq] at hn
  rcases hn with ((h | h) | h) | h <;> simp [builtin, intrinsic, strName, h]

/-- A view `let` of a std function on views calls a built-in. -/
theorem viewSrc_builtin {c : Call} (h : (Rhs.call c).viewSrc? = some z) : builtin c vs ≠ none := by
  obtain ⟨-, hname, -⟩ := viewSrc_call h
  have hstr : strName c.callee = true := by rcases hname with h | h <;> simp [strName, h]
  rw [builtin_str hstr]; exact fun h => by cases h

/-- A source of the entries a call records at its callee's `from` parameters: a variable passed
in a `from` position, or where that variable's entry points. -/
theorem fromSrcs_mem (hf : f.clean p = true) (h : z ∈ fromSrcs p f args st) :
    ∃ y ∈ f.fromVars args, z = y ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = z := by
  unfold fromSrcs at h
  obtain ⟨⟨q, a⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · rename_i hq
    rcases a with ⟨k, a⟩ | n | ⟨g, caps⟩
    · cases a with
      | var y =>
        refine ⟨y, List.mem_filterMap.2 ⟨(q, .val k (.var y)), hm, by simp only [hq, ↓reduceIte]⟩, ?_⟩
        simp only [viewArgEnt_clean hf (List.of_mem_zip hm).1, Option.map_eq_some_iff] at he
        obtain ⟨e', he', rfl⟩ := he
        split at he'
        · exact .inr ⟨e', he', rfl⟩
        · split at he'
          · rcases viewOf_src he' with h | h
            · exact .inl h
            · exact .inr ⟨e', h, rfl⟩
          · cases he'
      | _ => simp [viewArgEnt] at he
    · simp [viewArgEnt] at he
    · simp [viewArgEnt] at he
  · cases he

theorem retEntry_src (hf : f.clean p = true) (h : retEntry p f args st e0 = some e) :
    f.ret = tyName "StrView" ∧ e0 = some e ∧ ∃ y ∈ f.fromVars args, e.1 = y ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1 := by
  unfold retEntry at h
  split at h
  · rename_i hr
    rw [Option.filter_eq_some_iff] at h
    obtain ⟨y, hy, hs⟩ := fromSrcs_mem hf (List.contains_iff_mem.1 h.2)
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

/-- A direct call hands back only an entry at a variable it passes in a `from` position of a
function of the module that returns a view, or where that variable's entry points. -/
theorem callFn_rsrc (hp : Good p) (h : CallFn p st c r) (hv : c.viaVar = false) (hr : r = .ok v t) (he : t.rview = some e) :
    ∃ y ∈ Rhs.viewSrcs p (.call c), e.1 = y ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1 := by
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
    have hfc := hp.fns _ _ h3
    have ht : t.rview = retEntry p f c.args s r'.st.rview := by
      have := congrArg (fun r => r.st.rview) hr
      simp only [copies_clean hfc, copyEnd_nil, Res.setRview_st] at this
      exact this.symm
    rw [he] at ht
    obtain ⟨hret, -, y, hy, hs⟩ := retEntry_src hfc ht.symm
    have hns : (Rhs.call c).viewSrc? = none := by
      cases hz : (Rhs.call c).viewSrc? with
      | none => rfl
      | some z => exact absurd h2 (viewSrc_builtin hz)
    refine ⟨y, ?_, ?_⟩
    · unfold Rhs.viewSrcs; rw [hns]; simp [hv, h3, hret, hy]
    · rcases hs with hs | ⟨e', h', h''⟩
      · exact .inl hs
      · exact .inr ⟨e', by rw [← hvk.1]; exact h', h''⟩
  | closNone _ hv' _ => rw [hv] at hv'; cases hv'
  | closUnknown _ hv' _ _ => rw [hv] at hv'; cases hv'
  | clos _ hv' _ _ _ => rw [hv] at hv'; cases hv'

theorem evalRhs_rsrc (hp : Good p) (h : EvalRhs p st (.call c) r) (hv : c.viaVar = false) (hr : r = .ok v t) (he : t.rview = some e) :
    ∃ y ∈ Rhs.viewSrcs p (.call c), e.1 = y ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1 := by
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

def AInvoke (p : Prog) (_ : List (Option String)) (f : Fn) (_ : List Value) (G : St) (r : Res Value) : Prop :=
  Good p → f.clean p = true → VCall G r.st ∧ G.next < r.st.next
def AAfter (p : Prog) (_ : List (Option String)) (_ : Fn) (_ : String → String) (_ : Option Sig) (G : St)
    (r : Res Value) : Prop := Good p → VCall G r.st
def ACheck (p : Prog) (G : St) (_ : List Rhs) (r : Res Unit) : Prop := Good p → VCall G r.st
def ACall (p : Prog) (G : St) (_ : Call) (r : Res Value) : Prop := Good p → VCall G r.st
def ARhs (p : Prog) (G : St) (_ : Rhs) (r : Res Value) : Prop := Good p → VCall G r.st
def ABlock (p : Prog) (G : St) (b : Block) (r : Res Unit) : Prop := Good p → FStep (Block.vlets p b) G r.st
def ASeq (p : Prog) (jps : List (String × (List String × Block))) (G : St) (ss : List Stmt) (r : Res Unit) : Prop :=
  Good p → FStep (Block.vlets p ss ++ jpsVlets p jps) G r.st
def AJp (p : Prog) (jps : List (String × (List String × Block))) (G : St) (_ : String) (_ : List Value)
    (r : Res Unit) : Prop := Good p → FStep (jpsVlets p jps) G r.st
def AStmt (p : Prog) (G : St) (s : Stmt) (r : Res Unit) : Prop := Good p → FStep (Stmt.vlets p s) G r.st
def ALoop (p : Prog) (G : St) (_ : String) (body : Block) (r : Res Unit) : Prop :=
  Good p → FStep (Block.vlets p body) G r.st
def APar (p : Prog) (G : St) (bs : List Block) (r : Res Unit) : Prop := Good p → FStep (Stmt.vletsBranches p bs) G r.st

theorem vs_requiresErr (_ : CheckAll p (enter f tgt args st) rs (.err e s))
    (ih : ACheck p (enter f tgt args st) rs (.err e s)) : AInvoke p tgt f args st (.err e.escape s) :=
  fun hp _ => ⟨(VStep.of_eq (G := st) (G' := enter f tgt args st) rfl (Nat.le_succ _)).trans (ih hp),
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (ih hp).1⟩

theorem vs_body (ht : TgtFree p f tgt) (_ : CheckAll p (enter f tgt args st) rs (.ok () s))
    (_ : ExecBlock p s (Block.ren p (frameRen f tgt st.next) f.body) r)
    (_ : AfterBody p tgt f (frameRen f tgt st.next) r.sig r.st r')
    (ih1 : ACheck p (enter f tgt args st) rs (.ok () s))
    (ih2 : ABlock p s (Block.ren p (frameRen f tgt st.next) f.body) r)
    (ih3 : AAfter p tgt f (frameRen f tgt st.next) r.sig r.st r') : AInvoke p tgt f args st r' := fun hp hf => by
  have h1 : st.next + 1 ≤ s.next := (ih1 hp).1
  have h2 := (ih2 hp).1
  have h3 := ih3 hp
  have hlt : st.next + 1 ≤ r'.st.next := Nat.le_trans h1 (Nat.le_trans h2.1 h3.1)
  refine ⟨?_, hlt⟩
  refine ((((VStep.of_eq (G := st) (G' := enter f tgt args st) rfl (Nat.le_succ _)).trans ((ih1 hp).mono fun _ e => e.elim)).trans h2).trans
    (h3.mono fun _ e => e.elim)).drop fun k hk => ?_
  simp only [vkeys] at hk
  obtain ⟨xy', hxy', rfl⟩ := List.mem_map.1 hk
  obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 (vlets_ren_block (frameRen_mv ht) _ hxy')
  simp only [rn2]
  obtain ⟨hn, hpar, -, -, -⟩ := Fn.clean_views hf
  rw [rn_of (hn _ (mem_vnames.2 ⟨xy, hxy, .inl rfl⟩)), frameRen_local (hpar xy hxy)]
  exact ⟨fun hk => hk.ne_key rfl, ⟨st.next, _, rfl, by omega⟩⟩

theorem vs_become (h1 : p.fns[g]? = some g') (_ : InvokeLoop p tgt g' gargs st r)
    (ih : AInvoke p tgt g' gargs st r) : AAfter p tgt f ρ (some (.become g gargs)) st r :=
  fun hp => (ih hp (hp.fns _ _ h1)).1

theorem vs_becomeUnknown (_ : p.fns[g]? = none) :
    AAfter p tgt f ρ (some (.become g gargs)) st (.err (.unsupported w) st) := fun _ => VStep.refl

theorem vs_ret (_ : sig = none ∨ ∃ v, sig = some (.ret v)) (_ : CheckAll p { st with env := E } rs r)
    (ih : ACheck p { st with env := E } rs r) :
    AAfter p tgt f ρ sig st ((r.elim (fun e => throw e.escape) fun _ => pure (retValue sig)).setRview x) := fun hp => by
  have h := (VStep.of_eq (G' := { st with env := E }) rfl (Nat.le_refl _)).trans (ih hp)
  rw [Res.setRview_st]
  cases r <;> exact h

theorem vs_abort (_ : s.plain) : AAfter p tgt f ρ (some s) st (.err s.escape st) := fun _ => VStep.refl

theorem vs_checkAll_nil : ACheck p st [] (.ok () st) := fun _ => VStep.refl

theorem vs_checkAll_err (_ : EvalRhs p st r (.err e s)) (ih : ARhs p st r (.err e s)) :
    ACheck p st (r :: rs) (.err e s) := ih

theorem vs_checkAll_notBool (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .err e s')
    (ih : ARhs p st r (.ok v s)) : ACheck p st (r :: rs) (.err e s') :=
  fun hp => (ih hp).trans (VStep.of_err (m := asBool v) h vk_asBool)

theorem vs_checkAll_false (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .ok false s')
    (ih : ARhs p st r (.ok v s)) : ACheck p st (r :: rs) (.err (.panic "contract") s') :=
  fun hp => (ih hp).trans (VStep.of_ok (m := asBool v) h vk_asBool)

theorem vs_checkAll_true (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .ok true s')
    (_ : CheckAll p s' rs r') (ih1 : ARhs p st r (.ok v s)) (ih2 : ACheck p s' rs r') :
    ACheck p st (r :: rs) r' :=
  fun hp => ((ih1 hp).trans (VStep.of_ok (m := asBool v) h vk_asBool)).trans (ih2 hp)

theorem vs_callFn_argsErr (h : evalArgs p c.args st = .err e s) : ACall p st c (.err e s) :=
  fun _ => VStep.of_err (m := evalArgs p c.args) h vk_evalArgs

theorem vs_callFn_builtin (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : strName c.callee → LiveArgs s c.args) (h3 : builtin c (viewArgs s c vs) = some act) : ACall p st c (act { s with rview := none }) :=
  fun _ => ((VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs).trans (VStep.of_vk (G' := { s with rview := none }) ⟨rfl, rfl⟩)).trans
    (VStep.of_vk (VK.ofOutOnly (builtin_outOnly h3) _))

theorem vs_callFn_unknown (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : builtin c vs = none) (_ : p.fns[c.callee]? = none) : ACall p st c (.err (.unsupported w) s) :=
  fun _ => VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs

theorem vs_callFn_fn (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false) (_ : builtin c vs = none)
    (hf : p.fns[c.callee]? = some f) (_ : LiveArgs s c.args)
    (_ : InvokeLoop p tgt f vs (addViews (viewBinds p s.next f c.args s) (addPtrs bs s)) r)
    (ih : AInvoke p tgt f vs (addViews (viewBinds p s.next f c.args s) (addPtrs bs s)) r) :
    ACall p st c (copyEnd srcs (copies p s.next c f) (r.setRview x)) :=
  fun hp => by
  obtain ⟨h2, hlt⟩ := ih hp (hp.fns _ _ hf)
  rw [copies_clean (hp.fns _ _ hf), copyEnd_nil, Res.setRview_st]
  refine (VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs).trans
    ((((VStep.of_eq (S := fun k => ∃ y, k = key s.next y) (G := s) (G' := addPtrs bs s) rfl (Nat.le_refl _)).trans
      (addViews_step (fun k hk => viewBinds_key hk))).trans (h2.mono fun _ e => e.elim)).drop ?_)
  rintro k ⟨y, rfl⟩
  exact ⟨fun hk => hk.ne_key rfl, ⟨s.next, y, rfl, hlt⟩⟩

theorem vs_callFn_closNone (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = none) : ACall p st c (.err (.unsupported w) s) :=
  fun _ => VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs

theorem vs_callFn_closUnknown (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (_ : closFn p g cv.length c.args = none) :
    ACall p st c (.err (.unsupported w) s) :=
  fun _ => VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs

theorem vs_callFn_clos (h1 : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (hf : closFn p g cv.length c.args = some f)
    (_ : InvokeLoop p tgt f (cv ++ vs) (capAlloc f cv ls s) r)
    (ih : AInvoke p tgt f (cv ++ vs) (capAlloc f cv ls s) r) : ACall p st c (closEnd c.callee g tc r) :=
  fun hp => (((VStep.of_ok (m := evalArgs p c.args) h1 vk_evalArgs).trans
    (VStep.of_eq (G := s) (G' := capAlloc f cv ls s) rfl (Nat.le_succ _))).trans
    (ih hp (hp.fns _ _ (closFn_some hf).1)).1).trans (VStep.of_vk (closEnd_st _ _ _ r))

theorem vs_evalRhs_call (_ : CallFn p st c r) (ih : ACall p st c r) : ARhs p st (.call c) r := ih

theorem vs_evalRhs_prop (_ : CallFn p st c r) (ih : ACall p st c r) : ARhs p st (.prop c) r := ih

theorem vs_evalRhs_try (_ : CallFn p st c r) (ih : ACall p st c r) :
    ARhs p st (.try_ c) ((r.map tryOk).catch tryHandler) := fun hp => (ih hp).trans (VStep.of_vk (try_st r))

theorem vs_evalRhs_simple (_ : rhs.calls = false) : ARhs p st rhs (simpleRhs p rhs st) :=
  fun _ => VStep.of_vk (vk_simpleRhs st)

theorem vs_execBlock_mk (_ : ExecSeq p (blockJps b) st b r) (ih : ASeq p (blockJps b) st b r) : ABlock p st b r :=
  fun hp => (ih hp).mono (List.append_subset.2 ⟨List.Subset.refl _, jpsVlets_block b⟩)

theorem seq_head : Stmt.vlets p s ⊆ Block.vlets p (s :: ss) ++ J := by
  simp only [Block.vlets]; exact (List.subset_append_left _ _).trans (List.subset_append_left _ _)

theorem seq_tail : Block.vlets p ss ++ J ⊆ Block.vlets p (s :: ss) ++ J := by
  simp only [Block.vlets]; intro x hx; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]

theorem seq_jps : J ⊆ Block.vlets p ss ++ J := List.subset_append_right _ _

theorem vs_execSeq_nil : ASeq p jps st [] (.ok () st) := fun _ => FStep.refl

theorem vs_execSeq_jp (_ : s.isJp = true) (_ : ExecSeq p jps st ss r) (ih : ASeq p jps st ss r) :
    ASeq p jps st (s :: ss) r := fun hp => (ih hp).mono seq_tail

theorem vs_execSeq_ok (_ : s.isJp = false) (_ : ExecStmt p st s (.ok () s1)) (_ : ExecSeq p jps s1 ss r)
    (ih1 : AStmt p st s (.ok () s1)) (ih2 : ASeq p jps s1 ss r) : ASeq p jps st (s :: ss) r :=
  fun hp => ((ih1 hp).mono seq_head).trans ((ih2 hp).mono seq_tail)

theorem vs_execSeq_err (_ : s.isJp = false) (_ : ExecStmt p st s (.err e s1)) (_ : ∀ k a, e ≠ .jump k a)
    (ih : AStmt p st s (.err e s1)) : ASeq p jps st (s :: ss) (.err e s1) := fun hp => (ih hp).mono seq_head

theorem vs_execSeq_jumpOk (_ : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.ok () s2)) (_ : ExecSeq p jps s2 ss r)
    (ih1 : AStmt p st s (.err (.jump k args) s1)) (ih2 : AJp p jps s1 k args (.ok () s2))
    (ih3 : ASeq p jps s2 ss r) : ASeq p jps st (s :: ss) r :=
  fun hp => (((ih1 hp).mono seq_head).trans ((ih2 hp).mono seq_jps)).trans ((ih3 hp).mono seq_tail)

theorem vs_execSeq_jumpErr (_ : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.err e s2)) (ih1 : AStmt p st s (.err (.jump k args) s1))
    (ih2 : AJp p jps s1 k args (.err e s2)) : ASeq p jps st (s :: ss) (.err e s2) :=
  fun hp => ((ih1 hp).mono seq_head).trans ((ih2 hp).mono seq_jps)

theorem vs_runJp_unknown (_ : jps.lookup k = none) : AJp p jps st k args (.err (.jump k args) st) :=
  fun _ => FStep.refl

theorem vs_runJp_done (h1 : jps.lookup k = some (ps, body)) (_ : ExecBlock p (bindT (ps.zip args) st) body r)
    (_ : r.jump? = none) (ih : ABlock p (bindT (ps.zip args) st) body r) : AJp p jps st k args r :=
  fun hp => (FStep.of_vk ⟨rfl, rfl⟩).trans ((ih hp).mono (jpsVlets_lookup h1))

theorem vs_runJp_jump (h1 : jps.lookup k = some (ps, body))
    (_ : ExecBlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s)) (_ : RunJp p jps s k' a' r)
    (ih1 : ABlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s)) (ih2 : AJp p jps s k' a' r) :
    AJp p jps st k args r :=
  fun hp => ((FStep.of_vk ⟨rfl, rfl⟩).trans ((ih1 hp).mono (jpsVlets_lookup h1))).trans (ih2 hp)

/-- The entry a `let` of a direct call records: at the variable it binds, pointing at a variable
of a `from` position or where that variable's entry points. -/
theorem callEntry_some (hp : Good p) (h1 : EvalRhs p st r (.ok v t0)) (h : callEntry pat r t0 = some (k, e)) :
    ∃ y, (k, y) ∈ Stmt.vlets p (.let_ m pat t r) ∧ (e.1 = y ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1) := by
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
        exact ⟨y, by simp [Stmt.vlets, letSrcs_call, hy, copyPairs_good hp], hs⟩
    | _ => simp [callEntry] at h
  | _ => simp [callEntry] at h

theorem vs_execStmt_let (h1 : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmt p st (.let_ m pat t r)
      ((r1.andThen (letTailT p pat)).record ((letEntry p st t pat r).or (callEntry pat r r1.st))) := fun hp => by
  have h0 : VCall st (r1.andThen (letTailT p pat)).st :=
    (ih hp).trans (VStep.of_vk (VK.andThen (fun _ => vk_letTailT) r1))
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
      rw [this]; exact FStep.of_call h0
    | ok v t0 =>
      rw [show (Res.ok v t0 : Res Value).st = t0 from rfl]
      cases hC : callEntry pat r t0 with
      | none => rw [Res.record_none]; exact FStep.of_call h0
      | some ke =>
        obtain ⟨k, e⟩ := ke
        obtain ⟨y, hl, hy⟩ := callEntry_some (m := m) (t := t) hp h1 hC
        exact record_step hl hy h0 rfl

/-- A step that may change the entry at `k` only by dropping it, then a record at `k`. -/
theorem record_at {R : Res Unit} {L : List (String × String)} (hk : k ∈ vkeys L)
    (hy : ∀ k' e u s, o = some (k', e) → R = .ok u s →
      k' = k ∧ ∃ y, (k, y) ∈ L ∧ (e.1 = y ∨ ∃ e', G.views[y]? = some e' ∧ e'.1 = e.1))
    (h0 : VStep (· = k) G R.st) (hn : ∀ e, Keyed k G.next → R.st.views[k]? = some e → G.views[k]? = some e) :
    FStep L G (R.record o).st := by
  have hkeep : ∀ k', k' ≠ k → Keyed k' G.next → R.st.views[k']? = G.views[k']? := fun k' ek hk' =>
    Classical.byContradiction fun ne => by
      rcases h0.2 k' ne with h | ⟨h, -⟩
      · exact ek h
      · exact h hk'
  have base : FStep L G R.st := by
    refine ⟨h0.mono fun _ e => by subst e; exact hk, fun n K N hn' _ _ _ k' e' hk' he' => .inl ?_⟩
    by_cases ek : k' = k
    · subst ek; exact hn e' (hk'.mono hn') he'
    · rw [← hkeep k' ek (hk'.mono hn')]; exact he'
  rcases o with _ | ⟨k', e⟩
  · rw [Res.record_none]; exact base
  cases R with
  | err => exact base
  | ok u s =>
    obtain ⟨rfl, y, hl, hy⟩ := hy k' e u s rfl rfl
    show FStep L G (stamp k' e s)
    have hs : ∀ k'', k' ≠ k'' → (stamp k' e s).views[k'']? = s.views[k'']? := fun k'' ek => by
      simp [stamp, Std.HashMap.getElem?_insert, ek]
    refine ⟨⟨h0.1, fun k'' hk'' => ?_⟩, fun n K N hn' hN hK hL => ?_⟩
    · by_cases ek : k' = k''
      · subst ek; exact .inl hk
      · rw [hs k'' ek] at hk''; exact base.1.2 k'' hk''
    · intro k'' e' hk'' he'
      by_cases ek : k' = k''
      · subst ek
        simp only [stamp, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he'
        subst he'
        have hkN : k' ∈ K := hK k' (List.mem_map.2 ⟨_, hl, rfl⟩)
        have hyN : y ∈ N := hL y (List.mem_map.2 ⟨_, hl, rfl⟩)
        refine .inr ⟨hkN, ?_⟩
        rcases hy with h | ⟨e'', h, h'⟩
        · exact .inl (by rw [h]; exact hyN)
        · exact .inr ⟨y, hyN, e'', h, h'⟩
      · rw [hs k'' ek] at he'; exact base.2 n K N hn' hN hK hL k'' e' hk'' he'

theorem vlets_assign (h : (pl.path.isEmpty && p.mv pl.root) = true) :
    Stmt.vlets p (.assign pl r) = Stmt.vlets p (.let_ m (.bind pl.root) (tyName "StrView") r) := by
  simp only [Stmt.vlets, h, ↓reduceIte]

theorem vs_execStmt_assign (h1 : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmt p st (.assign pl r) (repoint p st pl r r1) := fun hp => by
  unfold repoint
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    obtain ⟨hm, hne⟩ := hc
    show FStep (Stmt.vlets p (.assign pl r)) st _
    rw [vlets_assign (r := r) (m := false) (by simp [hm.1, hm.2])]
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    have hk : pl.root ∈ vkeys (Stmt.vlets p (.let_ false (.bind pl.root) (tyName "StrView") r)) :=
      List.mem_map.2 ⟨(pl.root, y), by simpa [Stmt.vlets, copyPairs_good hp] using hy, rfl⟩
    have hroot : ∀ k y', (k, y') ∈ Stmt.vlets p (.let_ false (.bind pl.root) (tyName "StrView") r) → k = pl.root := by
      intro k y' h; simp only [Stmt.vlets, copyPairs_good hp, List.append_nil, List.mem_map] at h
      obtain ⟨_, _, h⟩ := h; exact (Prod.mk.inj h).1.symm
    cases r1 with
    | err x s1 =>
      refine record_at hk (fun _ _ _ _ _ h => by cases h)
        (((ih hp).mono fun _ e => e.elim).trans ⟨Nat.le_refl _, fun k hk => Classical.byContradiction fun ne => by
          have : pl.root ≠ k := fun h => ne (.inl h.symm)
          exact hk (by simp [Res.eraseView, Res.andThen, Std.HashMap.getElem?_erase, this, Res.st])⟩)
        fun e _ he => ?_
      simp [Res.eraseView, Res.andThen, Res.st] at he
    | ok v t0 =>
      have hvk := vk_assignTailT (pl := pl) (v := v) { t0 with views := t0.views.erase pl.root }
      have h0 : VStep (· = pl.root) st (assignTailT pl v { t0 with views := t0.views.erase pl.root }).st :=
        ((ih hp).mono fun _ e => e.elim).trans
          ((VStep.trans (G' := { t0 with views := t0.views.erase pl.root })
            ⟨Nat.le_refl _, fun k hk => Classical.byContradiction fun ne => by
              have : pl.root ≠ k := fun h => ne (.inl h.symm)
              exact hk (by simp [Std.HashMap.getElem?_erase, this, Res.st])⟩
            (VStep.of_vk hvk)))
      refine record_at hk ?_ h0 fun e _ he => ?_
      · intro k' e _ _ ho _
        replace ho := Option.eq_some_of_filter_eq_some ho
        cases hE : letEntry p st (tyName "StrView") (.bind pl.root) r with
        | some ke =>
          rw [hE, Option.some_or] at ho; cases ho
          obtain ⟨y', hl, hy'⟩ := letEntry_some (m := false) hE
          exact ⟨hroot _ _ hl, y', by have e := hroot _ _ hl; rw [e] at hl; exact hl, hy'⟩
        | none =>
          rw [hE, Option.none_or] at ho
          obtain ⟨y', hl, hy'⟩ := callEntry_some (m := false) (t := tyName "StrView") hp h1 ho
          exact ⟨hroot _ _ hl, y', by have e := hroot _ _ hl; rw [e] at hl; exact hl, hy'⟩
      · simp only [Res.eraseView, Res.andThen] at he
        rw [hvk.1] at he; simp at he
  · exact FStep.of_call ((ih hp).trans (VStep.of_vk (VK.andThen (fun _ => vk_assignTailT) r1)))

/-- After an assignment that re-points `pl.root` and ends normally, an entry at `pl.root` is one
it recorded from a source of the assignment, whatever entry was there before. -/
theorem repoint_root (hp : Good p) (h1 : EvalRhs p st r (.ok v t0))
    (hc : (pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty) = true)
    (he : (repoint p st pl r (.ok v t0)).st.views[pl.root]? = some e) :
    ∃ y, (pl.root, y) ∈ Stmt.vlets p (.assign pl r) ∧ (e.1 = y ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e.1) := by
  have hm : (pl.path.isEmpty && p.mv pl.root) = true := by
    simp only [Bool.and_eq_true] at hc ⊢; exact hc.1
  rw [vlets_assign (r := r) (m := false) hm]
  have hroot : ∀ k y', (k, y') ∈ Stmt.vlets p (.let_ false (.bind pl.root) (tyName "StrView") r) → k = pl.root := by
    intro k y' h; simp only [Stmt.vlets, copyPairs_good hp, List.append_nil, List.mem_map] at h
    obtain ⟨_, _, h⟩ := h; exact (Prod.mk.inj h).1.symm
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
      have hk : ∃ y, (k, y) ∈ Stmt.vlets p (.let_ false (.bind pl.root) (tyName "StrView") r) ∧
          (e0.1 = y ∨ ∃ e', st.views[y]? = some e' ∧ e'.1 = e0.1) := by
        cases hE : letEntry p st (tyName "StrView") (.bind pl.root) r with
        | some ke' =>
          rw [hE, Option.some_or] at ho; cases ho
          exact letEntry_some (m := false) hE
        | none =>
          rw [hE, Option.none_or] at ho
          exact callEntry_some (m := false) (t := tyName "StrView") hp h1 ho
      obtain ⟨y, hl, hy⟩ := hk
      have ek := hroot _ _ hl; subst ek
      simp only [Res.st, stamp, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he
      subst he
      exact ⟨y, hl, hy⟩
    · simp only [Res.st, hv2] at he; simp at he

theorem vs_execStmt_ifErr (h : (atomValue p c >>= asBool) st = .err e s) : AStmt p st (.if_ c t el) (.err e s) :=
  fun _ => FStep.of_call (VStep.of_err h (VK.bind vk_atomValue fun _ => vk_asBool))

theorem vs_execStmt_ifTrue (h : (atomValue p c >>= asBool) st = .ok true s) (_ : ExecBlock p s t r)
    (ih : ABlock p s t r) : AStmt p st (.if_ c t el) r :=
  fun hp => (FStep.of_call (VStep.of_ok h (VK.bind vk_atomValue fun _ => vk_asBool))).trans
    ((ih hp).mono (by simp only [Stmt.vlets]; exact List.subset_append_left _ _))

theorem vs_execStmt_ifFalse (h : (atomValue p c >>= asBool) st = .ok false s) (_ : ExecBlock p s el r)
    (ih : ABlock p s el r) : AStmt p st (.if_ c t el) r :=
  fun hp => (FStep.of_call (VStep.of_ok h (VK.bind vk_atomValue fun _ => vk_asBool))).trans
    ((ih hp).mono (by simp only [Stmt.vlets]; exact List.subset_append_right _ _))

theorem vs_execStmt_matchErr (h : atomValue p a st = .err e s) : AStmt p st (.match_ a arms) (.err e s) :=
  fun _ => FStep.of_call (VStep.of_err h vk_atomValue)

theorem vs_execStmt_matchArm (h1 : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (h3 : p.armLet a q = none) (_ : ExecBlock p (bindT bs s) b r) (ih : ABlock p (bindT bs s) b r) :
    AStmt p st (.match_ a arms) r :=
  fun hp => (FStep.of_call (VStep.of_ok h1 vk_atomValue)).trans ((FStep.of_vk ⟨rfl, rfl⟩).trans
    ((ih hp).mono (by simpa only [Stmt.vlets, vlets_armB, h3, Option.toList_none, List.nil_append] using
      selectArmQ_vlets (a := a) h2)))

theorem vs_execStmt_matchLet (h1 : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (_ : p.armLet a q = some xy) (_ : ExecBlock p s (p.armB a q b) r) (ih : ABlock p s (p.armB a q b) r) :
    AStmt p st (.match_ a arms) r :=
  fun hp => (FStep.of_call (VStep.of_ok h1 vk_atomValue)).trans
    ((ih hp).mono (by simp only [Stmt.vlets]; exact selectArmQ_vlets h2))

theorem vs_execStmt_matchNone (h1 : atomValue p a st = .ok v s) (_ : selectArm p arms v = none) :
    AStmt p st (.match_ a arms) (.err (.panic "unreachable") s) :=
  fun _ => FStep.of_call (VStep.of_ok h1 vk_atomValue)

theorem vs_execStmt_loop (_ : LoopIter p st l body r) (ih : ALoop p st l body r) : AStmt p st (.loop l body) r :=
  fun hp => (ih hp).mono (by simp only [Stmt.vlets]; exact List.Subset.refl _)

theorem vs_execStmt_par (_ : ExecPar p st bs r) (ih : APar p st bs r) : AStmt p st (.par bs) r :=
  fun hp => (ih hp).mono (by simp only [Stmt.vlets]; exact List.Subset.refl _)

theorem vs_execStmt_assert (_ : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmt p st (.assert r) (r1.andThen assertTail) :=
  fun hp => FStep.of_call ((ih hp).trans (VStep.of_vk (VK.andThen (fun _ => vk_assertTail) r1)))

theorem vs_execStmt_rhs (_ : EvalRhs p st r r1) (ih : ARhs p st r r1) :
    AStmt p st (.rhs r) (r1.andThen fun _ => pure ()) :=
  fun hp => FStep.of_call ((ih hp).trans (VStep.of_vk (VK.andThen (fun _ => VK.pure _) r1)))

theorem vs_execStmt_simple (_ : s.compound = false) (_ : RetLive st s) : AStmt p st s ((simpleStmt p s st).retMark s) :=
  fun _ => FStep.of_vk (by rw [(Res.retMark_vk _ s).1, (Res.retMark_vk _ s).2]; exact vk_simpleStmt st)

theorem loopStep_eq (h : loopStep l r = r') : r'.st.views = r.st.views ∧ r'.st.next = r.st.next := by
  rw [← h]; exact loopStep_st l r

/-- Dropping entries at views of `L` is a step that makes the views `L`. -/
theorem FStep.drop (hk : ∀ k ∈ ks, k ∈ vkeys L) : FStep L G (dropViews ks G) := by
  refine ⟨⟨Nat.le_refl _, fun k h => .inl ?_⟩, fun _ _ _ _ _ _ _ k e _ he => .inl ?_⟩
  · simp only [dropViews, eraseAll_get] at h
    split at h
    · exact hk k (by assumption)
    · exact (h rfl).elim
  · simp only [dropViews, eraseAll_get] at he
    split at he
    · cases he
    · exact he

theorem vs_loopIter_again (_ : ExecBlock p st body r1) (h2 : loopStep l r1 = .ok true s)
    (_ : LoopIter p (dropViews (loopDrops p body) s) l body r) (ih1 : ABlock p st body r1)
    (ih2 : ALoop p (dropViews (loopDrops p body) s) l body r) : ALoop p st l body r :=
  fun hp => (((ih1 hp).trans (FStep.of_vk (loopStep_eq h2))).trans
    (FStep.drop fun _ hk => (List.mem_filter.1 hk).2 |> of_decide_eq_true)).trans (ih2 hp)

theorem vs_loopIter_exit (_ : ExecBlock p st body r1) (h2 : loopStep l r1 = .ok false s)
    (ih1 : ABlock p st body r1) : ALoop p st l body (.ok () s) :=
  fun hp => (ih1 hp).trans (FStep.of_vk (loopStep_eq h2))

theorem vs_loopIter_err (_ : ExecBlock p st body r1) (h2 : loopStep l r1 = .err e s)
    (ih1 : ABlock p st body r1) : ALoop p st l body (.err e s) :=
  fun hp => (ih1 hp).trans (FStep.of_vk (loopStep_eq h2))

theorem vs_execPar_nil : APar p st [] (.ok () st) := fun _ => FStep.refl

theorem vs_execPar_err (_ : ExecBlock p st b (.err e s)) (ih : ABlock p st b (.err e s)) :
    APar p st (b :: bs) (.err e s) :=
  fun hp => (ih hp).mono (by simp only [Stmt.vletsBranches]; exact List.subset_append_left _ _)

theorem vs_execPar_ok (_ : ExecBlock p st b (.ok () s)) (_ : ExecPar p s bs r) (ih1 : ABlock p st b (.ok () s))
    (ih2 : APar p s bs r) : APar p st (b :: bs) r :=
  fun hp => ((ih1 hp).mono (by simp only [Stmt.vletsBranches]; exact List.subset_append_left _ _)).trans
    ((ih2 hp).mono (by simp only [Stmt.vletsBranches]; exact List.subset_append_right _ _))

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

theorem views_execBlock (h : ExecBlock p st b r) : ABlock p st b r :=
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

theorem views_execStmt (h : ExecStmt p st s r) : AStmt p st s r :=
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

end YanCore.Ref
