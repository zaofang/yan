import YanCore.Ref

/-! Results that end with a `continue` in the reference semantics (formal core, phase 2, T2, 4.5).

What `YanCore.RefViews` needs to know that a loop whose body runs once (`Block.once`) runs it once:
a run of some text that ends with a `continue` of a label continues a label some `continue` of the
text names outside a loop of that label (`Block.exits`), a run of a right-hand side, a contract
clause or a call never ends with one (`NoCont`), and a run of a block whose last statement leaves
(`Block.endsLeaving`) never ends normally (`seq_endsLeaving`). It also holds the actions whose
result depends on the output alone (`OutOnly`), which `YanCore.RefViews` uses too. -/

namespace YanCore.Ref

open M

variable {p : Prog}

theorem lookup_cons' (k x : String) (b : β) (l : List (String × β)) :
    ((k, b) :: l).lookup x = if x = k then some b else l.lookup x := by
  simp only [List.lookup]
  cases h : x == k <;> simp_all

/-! ## Actions that touch the output alone -/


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

theorem listFn_outOnly (h : listFn op vs = some act) : OutOnly act := by
  unfold listFn at h
  by_cases h1 : (op == "new") = true
  · simp only [h1, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h1, if_false, Bool.false_eq_true] at h
  by_cases h2 : (op == "append") = true
  · simp only [h2, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h2, if_false, Bool.false_eq_true] at h
  by_cases h3 : (op == "at") = true
  · simp only [h3, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h3, if_false, Bool.false_eq_true] at h
  by_cases h4 : (op == "len") = true
  · simp only [h4, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h4, if_false, Bool.false_eq_true] at h
  by_cases h5 : (op == "view") = true
  · simp only [h5, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h5, if_false, Bool.false_eq_true] at h
  by_cases h6 : (op == "v_len") = true
  · simp only [h6, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h6, if_false, Bool.false_eq_true] at h
  by_cases h7 : (op == "v_at") = true
  · simp only [h7, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h7, if_false, Bool.false_eq_true] at h
  by_cases h8 : (op == "v_slice") = true
  · simp only [h8, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h8, if_false, Bool.false_eq_true] at h
  by_cases h9 : (op == "mut_view") = true
  · simp only [h9, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h9, if_false, Bool.false_eq_true] at h
  by_cases h10 : (op == "mv_len") = true
  · simp only [h10, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h10, if_false, Bool.false_eq_true] at h
  by_cases h11 : (op == "mv_slice") = true
  · simp only [h11, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h11, if_false, Bool.false_eq_true] at h
  by_cases h12 : (op == "mv_at") = true
  · simp only [h12, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h12, if_false, Bool.false_eq_true] at h
  by_cases h13 : (op == "mv_set") = true
  · simp only [h13, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h13, if_false, Bool.false_eq_true] at h
  by_cases h14 : (op == "mv_view") = true
  · simp only [h14, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h14, if_false, Bool.false_eq_true] at h
  by_cases h15 : (op == "v_exact") = true
  · simp only [h15, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h15, if_false, Bool.false_eq_true] at h
  by_cases h16 : (op == "v_bisl") = true
  · simp only [h16, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h16, if_false, Bool.false_eq_true] at h
  by_cases h17 : (op == "v_bisr") = true
  · simp only [h17, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h17, if_false, Bool.false_eq_true] at h
  by_cases h18 : (op == "v_count") = true
  · simp only [h18, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h18, if_false, Bool.false_eq_true] at h
  by_cases h19 : (op == "v_has") = true
  · simp only [h19, if_true, Option.some.injEq] at h; subst h
    repeat' (first | split | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)
  simp only [h19, if_false, Bool.false_eq_true] at h
  cases h

theorem intrinsic_outOnly (h : intrinsic name vs = some act) : OutOnly act := by
  unfold intrinsic at h
  dsimp only at h
  by_cases hs : strName name = true
  · repeat' split at h
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
    all_goals first
      | exact listFn_outOnly h
      | (subst h
         first | exact strOp_outOnly | (repeat' (first | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl)))
  repeat' split at h
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals first
    | exact listFn_outOnly h
    | (subst h
       try dsimp only
       repeat' (first | apply OutOnly.ite | exact OutOnly.pure _ | exact OutOnly.throw _ rfl))

theorem builtin_outOnly (h : builtin c vs = some act) : OutOnly act := by
  unfold builtin at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    split
    · exact OutOnly.print _
    · exact OutOnly.throw _ rfl
  · exact intrinsic_outOnly h



/-! ## Results that are no `continue` -/

def _root_.YanCore.Sig.isCont : Sig → Bool
  | .cont _ => true
  | _ => false

def _root_.YanCore.Res.isCont : Res α → Bool
  | .ok .. => false
  | .err e _ => e.isCont

/-- A result that is not a `continue`. -/
def NoCont (r : Res α) : Prop := r.isCont = false

/-- An action that never ends with a `continue`. -/
def NC (m : M α) : Prop := ∀ s, NoCont (m s)

theorem NC.pure (a : α) : NC (pure a : M α) := fun _ => rfl

theorem NC.throw {e : Sig} (h : ∀ l, e ≠ .cont l) : NC (throw e : M α) := fun _ => by
  cases e <;> first | rfl | exact absurd rfl (h _)

theorem NC.unsupported (w : String) : NC (unsupported w : M α) := fun _ => rfl

theorem NC.panic (w : String) : NC (panic w : M α) := fun _ => rfl

theorem NC.get : NC (get : M St) := fun _ => rfl

theorem NC.modify (f : St → St) : NC (modify f : M Unit) := fun _ => rfl

theorem NC.bind {m : M α} {k : α → M β} (hm : NC m) (hk : ∀ a, NC (k a)) : NC (m >>= k) := by
  intro s
  simp only [bind_apply]
  have h1 := hm s
  cases h : m s with
  | ok a s' => exact hk a s'
  | err e s' => rw [h] at h1; exact h1

theorem NC.ite {c : Prop} [Decidable c] {a b : M α} (ha : NC a) (hb : NC b) : NC (if c then a else b) := by
  split <;> assumption

theorem NC.mapM_loop {f : α → M β} (hf : ∀ a, NC (f a)) :
    ∀ (as : List α) (acc : List β), NC (List.mapM.loop f as acc)
  | [], acc => by simp only [List.mapM.loop]; exact NC.pure _
  | a :: as, acc => by
    show NC (f a >>= fun b => List.mapM.loop f as (b :: acc))
    exact NC.bind (hf a) fun b => NC.mapM_loop hf as _

theorem NC.mapM {f : α → M β} (hf : ∀ a, NC (f a)) (as : List α) : NC (as.mapM f) := NC.mapM_loop hf as []

theorem NoCont.andThen {k : α → M β} (hk : ∀ a, NC (k a)) {r : Res α} (h : NoCont r) : NoCont (r.andThen k) := by
  cases r with
  | ok a s => exact hk a s
  | err e s => exact h

theorem NoCont.record {r : Res Unit} (h : NoCont r) (o : Option (String × (String × Nat × Nat))) :
    NoCont (r.record o) := by
  rcases o with _ | ⟨k, e⟩ <;> cases r <;> exact h

theorem NoCont.eraseView {r : Res α} (h : NoCont r) (k : String) : NoCont (r.eraseView k) := by
  cases r <;> exact h

theorem NoCont.setRview {r : Res α} (h : NoCont r) (e : Option (String × Nat × Nat)) : NoCont (r.setRview e) := by
  cases r <;> exact h

/-- Copying out a call's `inout` views keeps a result that is no `continue` (`copyEnd`). -/
theorem NoCont.copyOut {r : Res Value} (h : NoCont r) (srcs : List String) (cs : List (String × String)) :
    NoCont (copyEnd srcs cs r) := by
  unfold copyEnd; split <;> first | rfl | exact h

/-- The copies a call through a closure makes keep a result that is no `continue` (`copyBackEnd`). -/
theorem NoCont.copyBack {r : Res Value} (h : NoCont r) (cs : List (String × String)) :
    NoCont (copyBackEnd cs r) := by
  unfold copyBackEnd; split <;> first | rfl | exact h

theorem NoCont.err {r : Res α} (h : NoCont r) (hr : r = .err (.cont l) t) : False := by
  subst hr; cases h

theorem nc_getVar : NC (getVar x) := by
  unfold getVar
  exact NC.bind NC.get fun s => by split <;> first | exact NC.pure _ | exact NC.unsupported _

theorem nc_atomValue : NC (atomValue p a) := by
  cases a with
  | lit => exact NC.pure _
  | var x =>
    unfold atomValue
    exact NC.bind NC.get fun s => by
      split
      · exact NC.pure _
      · exact NC.ite (NC.pure _) (NC.unsupported _)

theorem nc_asBool : NC (asBool v) := by
  unfold asBool; split
  · exact NC.pure _
  · exact NC.unsupported _

theorem nc_readPath (v : Value) (path : List Step) : NC (readPath v path) := by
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

theorem nc_writePath (v : Value) (path : List Step) (new : Value) : NC (writePath v path new) := by
  induction path generalizing v with
  | nil => intro s; cases v <;> rfl
  | cons stp rest ih =>
    cases stp with
    | field f =>
      cases v
      case data n fs =>
        simp only [writePath]
        exact NC.bind NC.get fun s => by
          split
          · exact NC.bind (ih _) fun _ => NC.pure _
          · exact NC.unsupported _
      all_goals exact fun s => rfl
    | index a => cases v <;> exact fun s => rfl

theorem nc_setVar : NC (setVar x v) := NC.modify _

theorem nc_closValue : NC (closValue f caps) := by
  unfold closValue
  exact NC.bind (NC.mapM (fun _ => nc_getVar) _) fun _ => NC.pure _

theorem nc_evalArgs : NC (evalArgs p args) := by
  unfold evalArgs
  exact NC.mapM (fun a => by split <;> first | exact nc_atomValue | exact nc_getVar | exact nc_closValue) _

theorem nc_letTail : NC (letTail p pat v) := by
  unfold letTail; split
  · exact NC.modify _
  · exact NC.panic _

theorem nc_assignTail : NC (assignTail pl v) := by
  unfold assignTail
  exact NC.bind nc_getVar fun _ => NC.bind (nc_writePath _ _ _) fun _ => nc_setVar

theorem nc_letTailT : NC (letTailT p pat v) := fun s => by
  unfold letTailT; split
  · rfl
  · exact NC.panic _ s

theorem nc_assignTailT : NC (assignTailT pl v) := fun s => by
  have := nc_assignTail (pl := pl) (v := v) s
  unfold assignTailT; cases h : assignTail pl v s <;> rw [h] at this <;> exact this

theorem NoCont.assign {r1 : Res Value} (h : NoCont r1) : NoCont (YanCore.Ref.repoint p st pl rhs r1) := by
  unfold YanCore.Ref.repoint; split
  · exact ((h.eraseView _).andThen fun _ => nc_assignTailT).record _
  · exact h.andThen fun _ => nc_assignTailT

theorem nc_assertTail : NC (assertTail v) := by
  unfold assertTail
  exact NC.bind nc_asBool fun b => NC.ite (NC.pure _) (NC.panic _)

theorem nc_simpleRhs : NC (simpleRhs p rhs) := by
  cases rhs with
  | atom => exact nc_atomValue
  | ctor n fs =>
    unfold simpleRhs
    exact NC.bind (NC.mapM (fun _ => NC.bind nc_atomValue fun _ => NC.pure _) _) fun _ => NC.pure _
  | tuple xs => unfold simpleRhs; exact NC.bind (NC.mapM (fun _ => nc_atomValue) _) fun _ => NC.pure _
  | proj pl | copy pl | move pl => unfold simpleRhs; exact NC.bind nc_getVar fun _ => nc_readPath _ _
  | closure => exact nc_closValue
  | call | prop | try_ => exact NC.unsupported _

theorem nc_updateCaps : NC (updateCaps x g outs) := by
  unfold updateCaps
  exact NC.bind NC.get fun s => by
    split
    · exact NC.ite nc_setVar (NC.pure _)
    · exact NC.pure _

theorem NC.ofOutOnly {m : M α} (h : OutOnly m) : NC m := fun s => by
  rcases h s s rfl with ⟨a, o, h1, -⟩ | ⟨e, o, he, h1, -⟩ <;> rw [h1]
  · rfl
  · cases e <;> first | rfl | cases he

theorem escape_noCont (e : Sig) (s : St) : NoCont ((throw e.escape : M α) s) := by
  cases e <;> rfl

/-- A simple statement other than `continue` never ends with one. -/
theorem nc_simpleStmt (hs : ∀ l, s ≠ .continue_ l) : NC (simpleStmt p s) := by
  cases s with
  | break_ => exact NC.throw fun _ => nofun
  | continue_ l => exact absurd rfl (hs l)
  | jump => unfold simpleStmt; exact NC.bind (NC.mapM (fun _ => nc_atomValue) _) fun _ => NC.throw fun _ => nofun
  | ret | fail => unfold simpleStmt; exact NC.bind nc_atomValue fun _ => NC.throw fun _ => nofun
  | become c =>
    unfold simpleStmt
    exact NC.ite (NC.bind nc_evalArgs fun _ => NC.throw fun _ => nofun) (NC.unsupported _)
  | unreachable => exact NC.panic _
  | _ => exact NC.pure _

theorem NoCont.retMark {r : Res Unit} (h : NoCont r) (s : Stmt) : NoCont (r.retMark s) := by
  unfold Res.retMark; split <;> exact h

theorem closEnd_noCont {r : Res Value} (h : NoCont r) : NoCont (closEnd x g tc r) := by
  unfold closEnd
  split
  · exact NoCont.andThen (fun _ => NC.pure _) (nc_updateCaps _)
  · exact NoCont.andThen (fun _ => NC.throw fun _ h => by cases h) (nc_updateCaps _)
  · exact h


/-! ## The labels a text continues -/

/-- Some join point's body continues `l` outside a loop of that label. -/
def jpsExits (l : String) (jps : List (String × (List String × Block))) : Prop :=
  ∃ j ∈ jps, Block.exits l true j.2.2 = true

theorem exits_mem : ∀ {b : Block} {s : Stmt}, s ∈ b → Stmt.exits l c s = true → Block.exits l c b = true
  | _ :: _, _, h, he => by
    simp only [Block.exits, Bool.or_eq_true]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl he
    · exact .inr (exits_mem h he)

theorem jpsExits_block (b : Block) (h : jpsExits l (blockJps b)) : Block.exits l true b = true := by
  obtain ⟨j, hj, hx⟩ := h
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 hj
  cases s with
  | jp n ps body =>
    simp only [Option.some.injEq] at e; subst e
    exact exits_mem hs (by simpa [Stmt.exits] using hx)
  | _ => cases e

theorem jpsExits_lookup : ∀ {jps : List (String × (List String × Block))},
    jps.lookup k = some (ps, body) → Block.exits l true body = true → jpsExits l jps
  | [], h, _ => by cases h
  | (k', j) :: jps, h, he => by
    rw [lookup_cons'] at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self .., he⟩
    · obtain ⟨j', hj, hx⟩ := jpsExits_lookup h he; exact ⟨j', List.mem_cons_of_mem _ hj, hx⟩

theorem someBind_some (h : someBind? n fs = some x) : n = "Some" ∧ fs = [("value", .bind x)] := by
  unfold someBind? at h
  split at h
  · split at h
    · rename_i hc; simp only [someField, Bool.and_eq_true, beq_iff_eq] at hc
      cases h; obtain ⟨rfl, rfl⟩ := hc; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem someVar_some (h : someVar? n fs = some y) : n = "Some" ∧ fs = [("value", .var y)] := by
  unfold someVar? at h
  split at h
  · split at h
    · rename_i hc; simp only [someField, Bool.and_eq_true, beq_iff_eq] at hc
      cases h; obtain ⟨rfl, rfl⟩ := hc; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem bindsTy_mem : ∀ {ps : List Pat} {ts : List Ty}, x ∈ bindsTy ps ts → x ∈ Pat.namesItems ps
  | [], _, h => by simp [bindsTy] at h
  | _ :: _, [], h => by cases ‹Pat› <;> simp [bindsTy] at h
  | q :: ps, t :: ts, h => by
    simp only [Pat.namesItems, List.mem_append]
    cases q with
    | bind x' =>
      simp only [bindsTy, List.mem_append] at h
      rcases h with h | h
      · split at h
        · simp only [List.mem_singleton] at h; subst h; exact .inl (by simp [Pat.names])
        · cases h
      · exact .inr (bindsTy_mem h)
    | ctor n fs r =>
      simp only [bindsTy, List.mem_append] at h
      rcases h with h | h
      · split at h
        · cases e : someBind? n fs with
          | none => rw [e] at h; cases h
          | some x'' =>
            rw [e] at h; simp only [Option.toList_some, List.mem_singleton] at h; subst h
            obtain ⟨rfl, rfl⟩ := someBind_some e
            exact .inl (by simp [Pat.names, Pat.namesFields])
        · cases h
      · exact .inr (bindsTy_mem h)
    | _ => simp only [bindsTy] at h; exact .inr (bindsTy_mem h)

/-- The views a pattern takes out (`Pat.unpackPairs`): a name a tuple pattern binds at an item of
type `StrView`, or the binder of `Some { value: x }` of type `Option[StrView]`; each of the variable
the right-hand side reads. -/
theorem unpackPairs_mem (h : (x, y) ∈ Pat.unpackPairs ty q r) :
    r = .atom (.var y) ∧
      ((∃ ps, q = .tuple ps ∧ x ∈ ty.bindsAt ps) ∨
        (∃ rest, q = .ctor "Some" [("value", .bind x)] rest ∧ ty = Ty.optView)) := by
  unfold Pat.unpackPairs at h
  split at h
  · obtain ⟨x', hx, he⟩ := List.mem_map.1 h
    cases he
    exact ⟨rfl, .inl ⟨_, rfl, hx⟩⟩
  · split at h
    · rename_i hty
      obtain ⟨x', hx, he⟩ := List.mem_map.1 h
      cases he
      cases e : someBind? _ _ with
      | none => rw [e] at hx; cases hx
      | some x'' =>
        rw [e] at hx; simp only [Option.toList_some, List.mem_singleton] at hx; subst hx
        obtain ⟨rfl, rfl⟩ := someBind_some e
        exact ⟨rfl, .inr ⟨_, rfl, beq_iff_eq.1 hty⟩⟩
    · cases h
  · cases h

/-- The variable a view is taken out of is the right-hand side. -/
theorem unpackPair_rhs (h : (x, y) ∈ Pat.unpackPairs ty q (.atom (.var y'))) : y = y' := by
  have := (unpackPairs_mem h).1; simp only [Rhs.atom.injEq, Atom.var.injEq] at this; exact this.symm

@[simp] theorem unpackPairs_bind : Pat.unpackPairs ty (.bind x) r = [] := by
  cases r <;> rfl

/-- The views a pattern takes out of `y` are its names there, each paired with `y`. -/
theorem unpackPairs_fst (ty : Ty) (q : Pat) (y : String) :
    Pat.unpackPairs ty q (.atom (.var y)) = ((Pat.unpackPairs ty q (.atom (.var y))).map (·.1)).map (·, y) := by
  cases q with
  | tuple ps => simp [Pat.unpackPairs, List.map_map, Function.comp_def]
  | ctor n fs r =>
    simp only [Pat.unpackPairs]; split
    · simp [List.map_map, Function.comp_def]
    · rfl
  | _ => rfl

/-- The names a tuple pattern of binders and items that bind nothing binds at the items its arm's
type reads as views (`Pat.armTy`): all of them. -/
theorem bindsTy_arm : ∀ ps : List Pat, ps.all Pat.armItem = true →
    bindsTy ps (ps.map Pat.armItemTy) = Pat.namesItems ps
  | [], _ => rfl
  | q :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := bindsTy_arm ps h.2
    cases q with
    | bind x => simp [bindsTy, Pat.namesItems, Pat.names, Pat.armItemTy, ih]
    | ctor n fs r =>
      simp only [List.map_cons, bindsTy, Pat.namesItems, ih, Pat.armItemTy]
      cases e : someBind? n fs with
      | some x =>
        obtain ⟨rfl, rfl⟩ := someBind_some e
        simp [Pat.names, Pat.namesFields]
      | none =>
        simp only [Pat.armItem, e, Option.isSome_none, Bool.false_or, List.isEmpty_iff] at h
        simp [h.1]
    | _ =>
      simp only [Pat.armItem, List.isEmpty_iff] at h
      simp only [List.map_cons, bindsTy, Pat.namesItems, h.1, List.nil_append, ih]

/-- An arm that copies a view (`Prog.armLet`) binds names, the whole of the matched variable or
items of it (a tuple's, or `Some`'s), and its `let` (`armStmt`) pairs each name with the
variable. -/
theorem armLet_some (h : p.armLet a q = some y) :
    a = .var y ∧ p.nul y = false ∧ (∀ x ∈ Pat.names q, p.nul x = false) ∧ Pat.names q ≠ [] ∧
      ((∃ x, q = .bind x) ∨ Pat.unpackPairs q.armTy q (.atom (.var y)) = (Pat.names q).map (·, y)) := by
  cases a with
  | lit => simp [Prog.armLet] at h
  | var y' =>
    simp only [Prog.armLet] at h
    split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc
      obtain ⟨⟨hs, hall⟩, hy⟩ := hc
      have hall' : ∀ x ∈ Pat.names q, p.nul x = false := fun x hx => by simpa using hall x hx
      cases q with
      | bind x' => exact ⟨rfl, hy, hall', by simp [Pat.names], .inl ⟨_, rfl⟩⟩
      | tuple ps =>
        simp only [Pat.armShape, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hs
        obtain ⟨hi, hne⟩ := hs
        refine ⟨rfl, hy, hall', by simpa [Pat.names] using hne, .inr ?_⟩
        simp only [Pat.unpackPairs, Pat.armTy, Ty.bindsAt, Pat.names, bindsTy_arm ps hi]
      | ctor n fs r =>
        simp only [Pat.armShape, Option.isSome_iff_exists] at hs
        obtain ⟨x, hx⟩ := hs
        obtain ⟨rfl, rfl⟩ := someBind_some hx
        refine ⟨rfl, hy, hall', by simp [Pat.names, Pat.namesFields], .inr ?_⟩
        simp [Pat.unpackPairs, Pat.armTy, Pat.names, Pat.namesFields, hx]
      | _ => simp [Pat.armShape] at hs
    · cases h

/-- The views the `let` of an arm takes out are its names, of the matched variable. -/
theorem armLet_pairs (h : p.armLet a q = some y) : Stmt.vlets p (armStmt q y) = (Pat.names q).map (·, y) := by
  obtain ⟨-, -, -, hne, ⟨x, rfl⟩ | hu⟩ := armLet_some h
  · simp [armStmt, Pat.armTy, Pat.names, Stmt.vlets, Rhs.letSrcs, Rhs.viewSrcs, Rhs.viewSrc?, Rhs.copySrcs, Rhs.copyPairs]
  · cases q with
    | bind x' => simp [Pat.names] at hu
    | _ => simp only [armStmt, Stmt.vlets, hu, Rhs.copyPairs, List.append_nil]

theorem armStmt_vlets (h : p.armLet a q = some y) : Stmt.vlets p (armStmt q y) = (Pat.names q).map (·, y) :=
  armLet_pairs h

theorem armPairs_some (h : p.armLet a q = some y) : p.armPairs a q = (Pat.names q).map (·, y) := by
  simp [Prog.armPairs, h]

theorem armStmt_vmade (h : p.armLet a q = some y) : Stmt.vmade p (armStmt q y) = [] := by
  obtain ⟨-, -, -, -, ⟨x, rfl⟩ | -⟩ := armLet_some h
  · simp [armStmt, Stmt.vmade, Rhs.madeSrcs, Rhs.viewSrc?, Rhs.copyMade]
  · cases q with
    | bind x' => simp [armStmt, Stmt.vmade, Rhs.madeSrcs, Rhs.viewSrc?, Rhs.copyMade]
    | _ => simp [armStmt, Stmt.vmade, Rhs.copyMade]

theorem armStmt_names (q : Pat) (y : String) : Stmt.names (armStmt q y) = Pat.names q ++ [y] := by
  simp [armStmt, Stmt.names, Rhs.names, Atom.names]

theorem armStmt_vletOk (h : p.armLet a q = some y) :
    vletOk p q q.armTy (.atom (.var y)) =
      (Pat.names q).all (fun x => x != y && x != "out" && y != "out" && !p.nul x && !p.nul y) := by
  obtain ⟨-, -, -, hne, ⟨x, rfl⟩ | hu⟩ := armLet_some h
  · simp [vletOk, Pat.armTy, Pat.names, Rhs.letSrcs, Rhs.viewSrcs, Rhs.viewSrc?, Rhs.copySrcs]
  · cases q with
    | bind x' => simp [Pat.names] at hu
    | _ => simp only [vletOk, hu, List.all_map, Function.comp_def]

theorem armStmt_clean (h : p.armLet a q = some y) :
    Stmt.clean p io (armStmt q y) = vletOk p q q.armTy (.atom (.var y)) := by
  simp [armStmt, Stmt.clean, Rhs.clean, Rhs.copyFresh, Rhs.copyPairs]

theorem armStmt_cleanStrict (h : p.armLet a q = some y) :
    Stmt.cleanStrict p io (armStmt q y) = vletOk p q q.armTy (.atom (.var y)) := by
  simp [armStmt, Stmt.cleanStrict, Rhs.clean, Rhs.copyFresh, Rhs.copyPairs]

theorem armStmt_jp (q : Pat) (y : String) : (armStmt q y).isJp = false := rfl

theorem exits_armB (a : Atom) (q : Pat) (b : Block) : Block.exits l c (p.armB a q b) = Block.exits l c b := by
  unfold Prog.armB; split <;> simp [Block.exits, Stmt.exits, armStmt]

theorem selectArmQ_exits : ∀ {arms : List (Pat × Block)}, selectArmQ p arms v = some (q, bs, b) →
    Block.exits l c b = true → Stmt.exitsArms l c arms = true
  | [], h, _ => by simp [selectArmQ] at h
  | (q', b') :: arms, h, he => by
    simp only [selectArmQ, List.findSome?_cons] at h
    simp only [Stmt.exitsArms, Bool.or_eq_true]
    cases hm : matchPat p q' v with
    | none => rw [hm] at h; exact .inr (selectArmQ_exits (by simpa using h) he)
    | some bs' =>
      rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h; exact .inl he

/-! ## Every judgment -/

/-- A run that ended with a `continue` continues a label `E` holds of. -/
def ContIn (E : String → Prop) (r : Res Unit) : Prop := ∀ l t, r = .err (.cont l) t → E l

theorem ContIn.mono {E E' : String → Prop} (h : ContIn E r) (hE : ∀ l, E l → E' l) : ContIn E' r :=
  fun l t hr => hE l (h l t hr)

theorem ContIn.of_noCont {r : Res Unit} (h : NoCont r) : ContIn E r := fun _ _ hr => (h.err hr).elim

def CInvoke (_ : Prog) (_ : List (Option String)) (_ : Fn) (_ : List Value) (_ : St) (r : Res Value) : Prop := NoCont r
def CAfter (_ : Prog) (_ : List (Option String)) (_ : Fn) (_ : String → String) (_ : Option Sig) (_ : St)
    (r : Res Value) : Prop := NoCont r
def CCheck (_ : Prog) (_ : St) (_ : List Rhs) (r : Res Unit) : Prop := NoCont r
def CCall (_ : Prog) (_ : St) (_ : Call) (r : Res Value) : Prop := NoCont r
def CRhs (_ : Prog) (_ : St) (_ : Rhs) (r : Res Value) : Prop := NoCont r
def CBlock (_ : Prog) (_ : St) (b : Block) (r : Res Unit) : Prop := ContIn (fun l => Block.exits l true b = true) r
def CSeq (_ : Prog) (jps : List (String × (List String × Block))) (_ : St) (ss : List Stmt) (r : Res Unit) : Prop :=
  ContIn (fun l => Block.exits l true ss = true ∨ jpsExits l jps) r
def CJp (_ : Prog) (jps : List (String × (List String × Block))) (_ : St) (_ : String) (_ : List Value)
    (r : Res Unit) : Prop := ContIn (jpsExits · jps) r
def CStmt (_ : Prog) (_ : St) (s : Stmt) (r : Res Unit) : Prop := ContIn (fun l => Stmt.exits l true s = true) r
def CLoop (_ : Prog) (_ : St) (k : String) (body : Block) (r : Res Unit) : Prop :=
  ContIn (fun l => (k != l) = true ∧ Block.exits l true body = true) r
def CPar (_ : Prog) (_ : St) (bs : List Block) (r : Res Unit) : Prop :=
  ContIn (fun l => Stmt.exitsBranches l true bs = true) r

variable {st : St}

theorem nc_requiresErr (_ : CheckAll p (enter f tgt args st) rs (.err e s))
    (_ : CCheck p (enter f tgt args st) rs (.err e s)) : CInvoke p tgt f args st (.err e.escape s) :=
  escape_noCont e s

theorem nc_body (_ : TgtFree p f tgt) (_ : CheckAll p (enter f tgt args st) rs (.ok () s))
    (_ : ExecBlock p s b r) (_ : AfterBody p tgt f ρ r.sig r.st r')
    (_ : CCheck p (enter f tgt args st) rs (.ok () s)) (_ : CBlock p s b r)
    (ih : CAfter p tgt f ρ r.sig r.st r') : CInvoke p tgt f args st r' := ih

theorem nc_become (_ : p.fns[g]? = some g') (_ : InvokeLoop p tgt g' gargs st r)
    (ih : CInvoke p tgt g' gargs st r) :
    CAfter p tgt f ρ (some (.become g gargs)) st (passEnd (becomeCopies f tgt ρ g' st.next) r) := by
  unfold passEnd; split <;> first | rfl | exact ih

theorem nc_becomeUnknown (_ : p.fns[g]? = none) :
    CAfter p tgt f ρ (some (.become g gargs)) st (.err (.unsupported w) st) := rfl

theorem nc_ret (_ : sig = none ∨ ∃ v, sig = some (.ret v)) (_ : CheckAll p st' rs r) (_ : CCheck p st' rs r) :
    CAfter p tgt f ρ sig st ((r.elim (fun e => throw e.escape) fun _ => pure (retValue sig)).setRview x) := by
  apply NoCont.setRview
  cases r with
  | ok => rfl
  | err e s => exact escape_noCont e s

theorem nc_abort (_ : s.plain) : CAfter p tgt f ρ (some s) st (.err s.escape st) := escape_noCont s st

theorem nc_checkAll_nil : CCheck p st [] (.ok () st) := rfl

theorem nc_checkAll_err (_ : EvalRhs p st r (.err e s)) (ih : CRhs p st r (.err e s)) :
    CCheck p st (r :: rs) (.err e s) := ih

theorem nc_checkAll_notBool (_ : EvalRhs p st r (.ok v s)) (h : asBool v s = .err e s')
    (_ : CRhs p st r (.ok v s)) : CCheck p st (r :: rs) (.err e s') := by
  have := nc_asBool (v := v) s; rw [h] at this; exact this

theorem nc_checkAll_false (_ : EvalRhs p st r (.ok v s)) (_ : asBool v s = .ok false s')
    (_ : CRhs p st r (.ok v s)) : CCheck p st (r :: rs) (.err (.panic "contract") s') := rfl

theorem nc_checkAll_true (_ : EvalRhs p st r (.ok v s)) (_ : asBool v s = .ok true s')
    (_ : CheckAll p s' rs r') (_ : CRhs p st r (.ok v s)) (ih2 : CCheck p s' rs r') :
    CCheck p st (r :: rs) r' := ih2

theorem nc_callFn_argsErr (h : evalArgs p c.args st = .err e s) : CCall p st c (.err e s) := by
  have := nc_evalArgs (p := p) (args := c.args) st; rw [h] at this; exact this

theorem nc_callFn_builtin (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : strName c.callee → LiveArgs s c.args) (h3 : builtin c (viewArgs s c vs) = some act) :
    CCall p st c (act { s with rview := none }) :=
  NC.ofOutOnly (builtin_outOnly h3) _

theorem nc_callFn_unknown (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false)
    (_ : builtin c vs = none) (_ : p.fns[c.callee]? = none) : CCall p st c (.err (.unsupported w) s) := rfl

theorem nc_callFn_fn (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = false) (_ : builtin c vs = none)
    (_ : p.fns[c.callee]? = some f) (_ : LiveArgs s c.args) (_ : InvokeLoop p tgt f vs G r)
    (ih : CInvoke p tgt f vs G r) : CCall p st c (copyEnd srcs cs (r.setRview x)) :=
  (NoCont.setRview ih _).copyOut _ _

theorem nc_callFn_closNone (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = none) : CCall p st c (.err (.unsupported w) s) := rfl

theorem nc_callFn_closUnknown (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (_ : closFn p g cv.length c.args = none) :
    CCall p st c (.err (.unsupported w) s) := rfl

theorem nc_callFn_clos (_ : evalArgs p c.args st = .ok vs s) (_ : c.viaVar = true)
    (_ : closAt s c.callee = some (g, cv)) (_ : closFn p g cv.length c.args = some f)
    (_ : InvokeLoop p tgt f (cv ++ vs) G r)
    (ih : CInvoke p tgt f (cv ++ vs) G r) : CCall p st c (closEnd c.callee g tc (copyBackEnd cs r)) :=
  closEnd_noCont (ih.copyBack cs)

theorem nc_evalRhs_call (_ : CallFn p st c r) (ih : CCall p st c r) : CRhs p st (.call c) r := ih

theorem nc_evalRhs_prop (_ : CallFn p st c r) (ih : CCall p st c r) : CRhs p st (.prop c) r := ih

theorem nc_evalRhs_try (_ : CallFn p st c r) (ih : CCall p st c r) :
    CRhs p st (.try_ c) ((r.map tryOk).catch tryHandler) := by
  cases r with
  | ok => rfl
  | err e s =>
    show NoCont (tryHandler e s)
    unfold tryHandler; split
    · rfl
    · exact ih

theorem nc_evalRhs_simple (_ : rhs.calls = false) : CRhs p st rhs (simpleRhs p rhs st) := nc_simpleRhs st

theorem nc_execBlock_mk (_ : ExecSeq p (blockJps b) st b r) (ih : CSeq p (blockJps b) st b r) : CBlock p st b r :=
  ih.mono fun _ h => h.elim id (jpsExits_block b)

theorem cseq_head (h : Stmt.exits l true s = true) : Block.exits l true (s :: ss) = true ∨ J := by
  simp [Block.exits, h]

theorem cseq_tail (h : Block.exits l true ss = true ∨ J) : Block.exits l true (s :: ss) = true ∨ J := by
  rcases h with h | h
  · simp [Block.exits, h]
  · exact .inr h

theorem nc_execSeq_nil : CSeq p jps st [] (.ok () st) := ContIn.of_noCont rfl

theorem nc_execSeq_jp (_ : s.isJp = true) (_ : ExecSeq p jps st ss r) (ih : CSeq p jps st ss r) :
    CSeq p jps st (s :: ss) r := ih.mono fun _ => cseq_tail

theorem nc_execSeq_ok (_ : s.isJp = false) (_ : ExecStmt p st s (.ok () s1)) (_ : ExecSeq p jps s1 ss r)
    (_ : CStmt p st s (.ok () s1)) (ih2 : CSeq p jps s1 ss r) : CSeq p jps st (s :: ss) r :=
  ih2.mono fun _ => cseq_tail

theorem nc_execSeq_err (_ : s.isJp = false) (_ : ExecStmt p st s (.err e s1)) (_ : ∀ k a, e ≠ .jump k a)
    (ih : CStmt p st s (.err e s1)) : CSeq p jps st (s :: ss) (.err e s1) := ih.mono fun _ => cseq_head

theorem nc_execSeq_jumpOk (_ : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.ok () s2)) (_ : ExecSeq p jps s2 ss r)
    (_ : CStmt p st s (.err (.jump k args) s1)) (_ : CJp p jps s1 k args (.ok () s2))
    (ih3 : CSeq p jps s2 ss r) : CSeq p jps st (s :: ss) r := ih3.mono fun _ => cseq_tail

theorem nc_execSeq_jumpErr (_ : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.err e s2)) (_ : CStmt p st s (.err (.jump k args) s1))
    (ih2 : CJp p jps s1 k args (.err e s2)) : CSeq p jps st (s :: ss) (.err e s2) := ih2.mono fun _ => .inr

theorem nc_runJp_unknown (_ : jps.lookup k = none) : CJp p jps st k args (.err (.jump k args) st) :=
  ContIn.of_noCont rfl

theorem ContIn.dropOk {r : Res Unit} (h : ContIn E r) : ContIn E (r.dropOk ks) := fun l t hr => by
  cases r with
  | ok => cases hr
  | err e s => exact h l t hr

theorem nc_runJp_done (h1 : jps.lookup k = some (ps, body)) (_ : ExecBlock p (bindT (ps.zip args) st) body r)
    (_ : r.jump? = none) (ih : CBlock p (bindT (ps.zip args) st) body r) :
    CJp p jps st k args (r.dropOk (loopDrops p body)) :=
  (ih.mono fun _ => jpsExits_lookup h1).dropOk

theorem nc_runJp_jump (_ : jps.lookup k = some (ps, body))
    (_ : ExecBlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s))
    (_ : RunJp p jps (dropViews (loopDrops p body) s) k' a' r)
    (_ : CBlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s))
    (ih2 : CJp p jps (dropViews (loopDrops p body) s) k' a' r) : CJp p jps st k args r := ih2

theorem nc_execStmt_let (_ : EvalRhs p st r r1) (ih : CRhs p st r r1) :
    CStmt p st (.let_ m pat t r)
      ((r1.andThen (letTailT p pat)).record ((letEntry p st t pat r).or (callEntry pat r r1.st))) :=
  ContIn.of_noCont ((NoCont.andThen (fun _ => nc_letTailT) ih).record _)

theorem nc_execStmt_assign (_ : EvalRhs p st r r1) (ih : CRhs p st r r1) :
    CStmt p st (.assign pl r) (repoint p st pl r r1) :=
  ContIn.of_noCont ih.assign

theorem nc_execStmt_ifErr (h : (atomValue p c >>= asBool) st = .err e s) : CStmt p st (.if_ c t el) (.err e s) :=
  ContIn.of_noCont (by
    have := NC.bind (m := atomValue p c) (k := asBool) nc_atomValue (fun _ => nc_asBool) st
    rw [h] at this; exact this)

theorem nc_execStmt_ifTrue (_ : (atomValue p c >>= asBool) st = .ok true s) (_ : ExecBlock p s t r)
    (ih : CBlock p s t r) : CStmt p st (.if_ c t el) r :=
  ih.mono fun _ h => by simp [Stmt.exits, h]

theorem nc_execStmt_ifFalse (_ : (atomValue p c >>= asBool) st = .ok false s) (_ : ExecBlock p s el r)
    (ih : CBlock p s el r) : CStmt p st (.if_ c t el) r :=
  ih.mono fun _ h => by simp [Stmt.exits, h]

theorem nc_execStmt_matchErr (h : atomValue p a st = .err e s) : CStmt p st (.match_ a arms) (.err e s) :=
  ContIn.of_noCont (by have := nc_atomValue (p := p) (a := a) st; rw [h] at this; exact this)

theorem nc_execStmt_matchArm (_ : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (_ : p.armLet a q = none) (_ : ExecBlock p (bindT bs s) b r) (ih : CBlock p (bindT bs s) b r) :
    CStmt p st (.match_ a arms) r :=
  ih.mono fun _ h => by simp only [Stmt.exits]; exact selectArmQ_exits h2 h

theorem nc_execStmt_matchLet (_ : atomValue p a st = .ok v s) (h2 : selectArmQ p arms v = some (q, bs, b))
    (_ : p.armLet a q = some xy) (_ : ExecBlock p s (p.armB a q b) r) (ih : CBlock p s (p.armB a q b) r) :
    CStmt p st (.match_ a arms) r :=
  ih.mono fun _ h => by
    simp only [Stmt.exits]; rw [exits_armB] at h; exact selectArmQ_exits h2 h

theorem nc_execStmt_matchNone (_ : atomValue p a st = .ok v s) (_ : selectArm p arms v = none) :
    CStmt p st (.match_ a arms) (.err (.panic "unreachable") s) := ContIn.of_noCont rfl

theorem nc_execStmt_loop (_ : LoopIter p st l body r) (ih : CLoop p st l body r) : CStmt p st (.loop l body) r :=
  ih.mono fun _ h => by simp [Stmt.exits, h.1, h.2]

theorem nc_execStmt_par (_ : ExecPar p st bs r) (ih : CPar p st bs r) : CStmt p st (.par bs) r :=
  ih.mono fun _ h => by simpa [Stmt.exits] using h

theorem nc_execStmt_assert (_ : EvalRhs p st r r1) (ih : CRhs p st r r1) :
    CStmt p st (.assert r) (r1.andThen assertTail) :=
  ContIn.of_noCont (NoCont.andThen (fun _ => nc_assertTail) ih)

theorem nc_execStmt_rhs (_ : EvalRhs p st r r1) (ih : CRhs p st r r1) :
    CStmt p st (.rhs r) (r1.andThen fun _ => pure ()) :=
  ContIn.of_noCont (NoCont.andThen (fun _ => NC.pure _) ih)

theorem nc_execStmt_simple (_ : s.compound = false) (_ : RetLive st s) :
    CStmt p st s ((simpleStmt p s st).retMark s) := by
  by_cases hs : ∃ k, s = .continue_ k
  · obtain ⟨k, rfl⟩ := hs
    intro l t hr
    change (Res.err (.cont k) st : Res Unit) = _ at hr
    cases hr; simp [Stmt.exits]
  · exact ContIn.of_noCont ((nc_simpleStmt (fun l e => hs ⟨l, e⟩) st).retMark s)

theorem nc_loopIter_again (_ : ExecBlock p st body r1) (_ : loopStep l r1 = .ok true s)
    (_ : LoopIter p (dropViews (loopDrops p body) s) l body r) (_ : CBlock p st body r1)
    (ih2 : CLoop p (dropViews (loopDrops p body) s) l body r) : CLoop p st l body r := ih2

theorem nc_loopIter_exit (_ : ExecBlock p st body r1) (_ : loopStep l r1 = .ok false s) (_ : CBlock p st body r1) :
    CLoop p st l body (.ok () s) := ContIn.of_noCont rfl

theorem nc_loopIter_err (_ : ExecBlock p st body r1) (h2 : loopStep l r1 = .err e s)
    (ih : CBlock p st body r1) : CLoop p st l body (.err e s) := by
  intro l' t hr
  cases hr
  cases r1 with
  | ok => cases h2
  | err e1 s1 =>
    cases e1 <;> simp only [loopStep, loopHandler, throw_apply] at h2
    all_goals first
      | (split at h2 <;> cases h2)
      | cases h2
    rename_i hk _
    refine ⟨bne_iff_ne.2 fun e => hk (by simp [e]), ih _ _ rfl⟩

theorem nc_execPar_nil : CPar p st [] (.ok () st) := ContIn.of_noCont rfl

theorem nc_execPar_err (_ : ExecBlock p st b (.err e s)) (ih : CBlock p st b (.err e s)) :
    CPar p st (b :: bs) (.err e s) :=
  ih.mono fun _ h => by simp [Stmt.exitsBranches, h]

theorem nc_execPar_ok (_ : ExecBlock p st b (.ok () s)) (_ : ExecPar p s bs r) (_ : CBlock p st b (.ok () s))
    (ih2 : CPar p s bs r) : CPar p st (b :: bs) r :=
  ih2.mono fun _ h => by simp [Stmt.exitsBranches, h]

/-- A body that ended with a `continue` continues a label one of its `continue`s names outside a
loop of that label. -/
theorem cont_execBlock (h : ExecBlock p st b r) : CBlock p st b r :=
  ExecBlock.rec
    (motive_1 := fun p tgt f args G r _ => CInvoke p tgt f args G r)
    (motive_2 := fun p tgt f ρ sig G r _ => CAfter p tgt f ρ sig G r)
    (motive_3 := fun p G rs r _ => CCheck p G rs r)
    (motive_4 := fun p G c r _ => CCall p G c r)
    (motive_5 := fun p G rhs r _ => CRhs p G rhs r)
    (motive_6 := fun p G b r _ => CBlock p G b r)
    (motive_7 := fun p jps G ss r _ => CSeq p jps G ss r)
    (motive_8 := fun p jps G k args r _ => CJp p jps G k args r)
    (motive_9 := fun p G s r _ => CStmt p G s r)
    (motive_10 := fun p G l body r _ => CLoop p G l body r)
    (motive_11 := fun p G bs r _ => CPar p G bs r)
    nc_requiresErr nc_body nc_become nc_becomeUnknown nc_ret nc_abort
    nc_checkAll_nil nc_checkAll_err nc_checkAll_notBool nc_checkAll_false nc_checkAll_true
    nc_callFn_argsErr nc_callFn_builtin nc_callFn_unknown nc_callFn_fn
    nc_callFn_closNone nc_callFn_closUnknown nc_callFn_clos
    nc_evalRhs_call nc_evalRhs_prop nc_evalRhs_try nc_evalRhs_simple
    nc_execBlock_mk
    nc_execSeq_nil nc_execSeq_jp nc_execSeq_ok nc_execSeq_err nc_execSeq_jumpOk nc_execSeq_jumpErr
    nc_runJp_unknown nc_runJp_done nc_runJp_jump
    nc_execStmt_let nc_execStmt_assign nc_execStmt_ifErr nc_execStmt_ifTrue nc_execStmt_ifFalse
    nc_execStmt_matchErr nc_execStmt_matchArm nc_execStmt_matchLet nc_execStmt_matchNone nc_execStmt_loop
    nc_execStmt_par nc_execStmt_assert nc_execStmt_rhs nc_execStmt_simple
    nc_loopIter_again nc_loopIter_exit nc_loopIter_err
    nc_execPar_nil nc_execPar_err nc_execPar_ok
    h

/-! ## A block whose last statement leaves -/

theorem atomValue_cases (p : Prog) (a : Atom) (st : St) :
    (∃ v, atomValue p a st = .ok v st) ∨ ∃ w, atomValue p a st = .err (.unsupported w) st := by
  cases a with
  | lit => exact .inl ⟨_, rfl⟩
  | var x =>
    simp only [atomValue, bind_apply]
    cases st.env[x]? with
    | some v => exact .inl ⟨v, rfl⟩
    | none =>
      simp only
      split
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩

theorem atomValue_noJump (h : atomValue p a st = .err e t) : ∀ k xs, e ≠ .jump k xs := by
  rcases atomValue_cases p a st with ⟨v, hv⟩ | ⟨w, hw⟩
  · rw [hv] at h; cases h
  · rw [hw] at h; cases h; exact fun _ _ => nofun

/-- A statement that leaves ends with a signal other than a `jump`. -/
theorem leaves_execStmt (hl : Stmt.leaves s = true) (h : ExecStmt p st s r) :
    ∃ e t, r = .err e t ∧ ∀ k a, e ≠ .jump k a := by
  cases s with
  | break_ => cases h; exact ⟨_, _, rfl, fun _ _ => nofun⟩
  | unreachable => cases h; exact ⟨_, _, rfl, fun _ _ => nofun⟩
  | ret a =>
    cases h
    cases ha : atomValue p a st with
    | ok v t => exact ⟨.ret v, _, by simp [simpleStmt, bind_apply, ha, Res.retMark, throw_apply]; rfl, fun _ _ => nofun⟩
    | err e t => exact ⟨e, _, by simp [simpleStmt, bind_apply, ha, Res.retMark]; rfl, atomValue_noJump ha⟩
  | fail a =>
    cases h
    cases ha : atomValue p a st with
    | ok v t => exact ⟨.fail v, _, by simp [simpleStmt, bind_apply, ha, Res.retMark, throw_apply]; rfl, fun _ _ => nofun⟩
    | err e t => exact ⟨e, _, by simp [simpleStmt, bind_apply, ha, Res.retMark]; rfl, atomValue_noJump ha⟩
  | _ => simp [Stmt.leaves] at hl

/-- A block whose last statement leaves never ends normally. -/
theorem seq_endsLeaving : ∀ {ss : List Stmt} {st t : St}, ExecSeq p jps st ss (.ok () t) →
    Block.endsLeaving ss = true → False
  | [], _, _, _, he => by simp [Block.endsLeaving] at he
  | [s], _, _, h, he => by
    simp only [Block.endsLeaving] at he
    cases h with
    | jp hj _ => cases s <;> simp_all [Stmt.leaves, Stmt.isJp]
    | ok _ hs _ => obtain ⟨e, t, hr, -⟩ := leaves_execStmt he hs; cases hr
    | jumpOk _ hs _ _ => obtain ⟨e, t, hr, hj⟩ := leaves_execStmt he hs; cases hr; exact hj _ _ rfl
  | _ :: _ :: _, _, _, h, he => by
    simp only [Block.endsLeaving] at he
    cases h with
    | jp _ h' => exact seq_endsLeaving h' he
    | ok _ _ h' => exact seq_endsLeaving h' he
    | jumpOk _ _ _ h' => exact seq_endsLeaving h' he

theorem loopStep_again (h : loopStep l r1 = .ok true s) : r1 = .ok () s ∨ r1 = .err (.cont l) s := by
  cases r1 with
  | ok _ t => cases h; exact .inl rfl
  | err e t =>
    cases e <;> simp only [loopStep, loopHandler, throw_apply] at h
    all_goals first | (split at h <;> cases h) | cases h
    rename_i k hk
    simp only [beq_iff_eq] at hk; subst hk; exact .inr rfl

/-- A loop whose body runs once (`Block.once`) never runs it again. -/
theorem once_again (hb : ExecBlock p st body r1) (ho : Block.once l body = true)
    (h : loopStep l r1 = .ok true s) : False := by
  simp only [Block.once, Bool.and_eq_true, Bool.not_eq_true'] at ho
  rcases loopStep_again h with rfl | rfl
  · cases hb with | mk hs => exact seq_endsLeaving hs ho.2
  · have := cont_execBlock hb l s rfl; simp [ho.1] at this

end YanCore.Ref
