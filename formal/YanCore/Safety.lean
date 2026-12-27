import YanCore.Typing
import YanCore.Equiv

/-! T1, type safety (formal core, phase 1): a run of a well-typed module ends normally, fails or
panics. It never gets stuck (`unsupported`) and no `break`, `continue` or jump escapes.

The proof is by induction on the derivation of the inductive semantics (`YanCore.Sem`), one
motive per judgment; `YanCore.Equiv` carries the result to the interpreter at any fuel. -/

namespace YanCore

/-! ## Invariants -/

def All2 (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ All2 R as bs
  | _, _ => False

abbrev VTys (S : Shapes) : List Value → List Ty → Prop := All2 (VTy S)

/-- Every variable has a value of its declared type and is not a nullary shape. -/
def EnvOk (c : Ctx) (env : Env) : Prop :=
  ∀ (x : String) (v : Value), env[x]? = some v → ∃ t, c.Γ.lookup x = some t ∧ VTy c.S v t ∧ nullary c.S x = false

def InScope (sc : List String) (env : Env) : Prop := ∀ x : String, x ∈ sc → (env[x]?).isSome

/-- No variable is lost. -/
def Grows (a b : Env) : Prop := ∀ x : String, (a[x]?).isSome → (b[x]?).isSome

/-- A jump to `k` reaches a declared join point with arguments of its parameter types, in a
state that has the variables the join point's body may use. -/
def JumpOk (S : Shapes) (k : String) (args : List Value) (env : Env) : List Frame → Prop
  | [] => False
  | fr :: rest =>
    if (fr.rt.lookup k).isSome then
      ∃ dk ts, fr.decl.lookup k = some (dk, ts) ∧ VTys S args ts ∧ InScope dk env
    else JumpOk S k args env rest

def BecomeOk (c : Ctx) (g : String) (args : List Value) : Prop :=
  ∃ g', c.p.fns[g]? = some g' ∧ g'.params.map (fun q => (q.conv, q.ty)) = c.sig ∧ g'.ret = c.ret ∧
    (∀ t ∈ g'.fails, t ∈ c.fails) ∧ VTys c.S args (g'.params.map (·.ty))

/-- An abrupt completion that can happen in context `c`, started from `st0`. -/
def SigOk (c : Ctx) (st0 : St) : Sig → St → Prop
  | .ret v, s => VTy c.S v c.ret ∧ EnvOk c s.env ∧ Grows st0.env s.env
  | .fail v, s => (∃ t ∈ c.fails, VTy c.S v t) ∧ EnvOk c s.env ∧ Grows st0.env s.env
  | .become g args, _ => BecomeOk c g args
  | .brk l, s | .cont l, s => l ∈ c.labels ∧ EnvOk c s.env ∧ Grows st0.env s.env
  | .jump k args, s => JumpOk c.S k args s.env c.jps ∧ EnvOk c s.env ∧ Grows st0.env s.env
  | .panic _, _ => True
  | .unsupported _, _ | .outOfFuel, _ => False

/-- The result of a block or statement in context `c`, started from `st0`, with scope `sc` after
it ends normally. -/
def UOk (c : Ctx) (st0 : St) (sc : List String) : Res Unit → Prop
  | .ok _ s => EnvOk c s.env ∧ InScope sc s.env ∧ Grows st0.env s.env
  | .err e s => SigOk c st0 e s

/-- A statement's result: a jump out of it leaves the scope after it bound, since the join point
continues after the statement. -/
def StmtRes (c : Ctx) (st0 : St) (sc : List String) (r : Res Unit) : Prop :=
  UOk c st0 sc r ∧ ∀ k a s, r = .err (.jump k a) s → InScope sc s.env

/-- The result of a right-hand side of type `t` that can fail with `fs`. -/
def VOk (c : Ctx) (st0 : St) (t : Ty) (fs : List Ty) : Res Value → Prop
  | .ok v s => VTy c.S v t ∧ EnvOk c s.env ∧ Grows st0.env s.env
  | .err (.panic _) _ => True
  | .err (.fail v) s => (∃ t ∈ fs, VTy c.S v t) ∧ EnvOk c s.env ∧ Grows st0.env s.env
  | .err _ _ => False

/-- The final values of the `inout` parameters, by position. -/
def OutsOk (S : Shapes) : List Param → List (Option Value) → Prop
  | [], [] => True
  | q :: qs, o :: os =>
    (if q.conv == .inout then ∃ w, o = some w ∧ VTy S w q.ty else o = none) ∧ OutsOk S qs os
  | _, _ => False

/-- The result of calling `f` from a caller whose frame is `saved`. -/
def CallRes (S : Shapes) (f : Fn) (saved : Env) : Res (Value × List (Option Value)) → Prop
  | .ok (v, outs) s => VTy S v f.ret ∧ OutsOk S f.params outs ∧ s.env = saved
  | .err (.panic _) _ => True
  | .err (.fail w) s => ∃ v outs, w = .data "__fail" [("value", v), ("outs", .tuple (outs.map (·.getD .unit)))] ∧
      (∃ t ∈ f.fails, VTy S v t) ∧ OutsOk S f.params outs ∧ s.env = saved
  | .err _ _ => False

/-- The program's tables agree with the shapes, and every function checks. -/
structure ProgOk (p : Prog) (S : Shapes) : Prop where
  shapes : ∀ x : String, p.shapes[x]? = S[x]?.map (fun sh => sh.fields.map (·.1))
  sums : ∀ (x : String) (sh : Shape) (t : String), S[x]? = some sh → sh.sum = some t → S[t]? = none
  nodup : ∀ (x : String) (sh : Shape), S[x]? = some sh → (sh.fields.map (·.1)).Nodup
  fns : ∀ (g : String) (f : Fn), p.fns[g]? = some f → ∃ Γ, fnOk p S Γ f
  /-- the functions that type closures are the program's -/
  fnsEq : S.fns = p.fns

/-! ## Monad and list helpers -/

theorem mapM_loop_ok {f : α → M β} {Q : α → γ → Prop} {R : β → γ → Prop} {st : St}
    (h : ∀ a t, Q a t → ∃ b, f a st = .ok b st ∧ R b t) :
    ∀ (as : List α) (ts : List γ) (acc : List β), All2 Q as ts →
      ∃ bs, List.mapM.loop f as acc st = .ok (acc.reverse ++ bs) st ∧ All2 R bs ts
  | [], [], acc, _ => ⟨[], by simp [List.mapM.loop, All2]⟩
  | a :: as, t :: ts, acc, ⟨hq, hs⟩ => by
    obtain ⟨b, hb, hr⟩ := h a t hq
    obtain ⟨bs, e, ha⟩ := mapM_loop_ok h as ts (b :: acc) hs
    refine ⟨b :: bs, ?_, hr, ha⟩
    show (M.bind (f a) fun b => List.mapM.loop f as (b :: acc)) st = _
    simp only [M.bind, hb, e, List.reverse_cons, List.append_assoc, List.singleton_append]
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem mapM_ok {f : α → M β} {Q : α → γ → Prop} {R : β → γ → Prop} {st : St} {as : List α}
    {ts : List γ} (hq : All2 Q as ts) (h : ∀ a t, Q a t → ∃ b, f a st = .ok b st ∧ R b t) :
    ∃ bs, as.mapM f st = .ok bs st ∧ All2 R bs ts := by
  obtain ⟨bs, e, ha⟩ := mapM_loop_ok h as ts [] hq
  exact ⟨bs, by simpa [List.mapM] using e, ha⟩

theorem lty_of_vtys : ∀ {vs : List Value} {ts : List Ty}, VTys S vs ts → LTy S vs ts
  | [], [], _ => .nil
  | _ :: _, _ :: _, ⟨h1, h2⟩ => .cons h1 (lty_of_vtys h2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem vtys_of_lty : ∀ {vs : List Value} {ts : List Ty}, LTy S vs ts → VTys S vs ts
  | [], [], _ => trivial
  | _ :: _, _ :: _, .cons h1 h2 => ⟨h1, vtys_of_lty h2⟩

theorem All2.length : ∀ {as : List α} {bs : List β}, All2 R as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [All2.length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem All2.of_bool {f : α → β → Bool} {g : List α → List β → Bool}
    (hn : g [] [] = true) (hc : ∀ a as b bs, g (a :: as) (b :: bs) = (f a b && g as bs))
    (h1 : ∀ b bs, g [] (b :: bs) = false) (h2 : ∀ a as, g (a :: as) [] = false) :
    ∀ as bs, g as bs = true → All2 (fun a b => f a b = true) as bs
  | [], [], _ => trivial
  | a :: as, b :: bs, h => by
    rw [hc, Bool.and_eq_true] at h; exact ⟨h.1, All2.of_bool hn hc h1 h2 as bs h.2⟩
  | [], b :: bs, h => by rw [h1] at h; contradiction
  | a :: as, [], h => by rw [h2] at h; contradiction

/-! ## Environments -/

theorem getElem?_insert_env (e : Env) (k a : String) (v : Value) :
    (e.insert k v)[a]? = if k = a then some v else e[a]? := by
  rw [Std.HashMap.getElem?_insert]; simp [beq_iff_eq]

theorem Grows.refl (e : Env) : Grows e e := fun _ h => h

theorem Grows.trans (h1 : Grows a b) (h2 : Grows b c) : Grows a c := fun x h => h2 x (h1 x h)

theorem InScope.grow (h : InScope sc a) (g : Grows a b) : InScope sc b := fun x hx => g x (h x hx)

theorem InScope.append (h1 : InScope a e) (h2 : InScope b e) : InScope (a ++ b) e := fun x hx => by
  rcases List.mem_append.1 hx with h | h
  · exact h1 x h
  · exact h2 x h

theorem InScope.sub (h : InScope sc e) (hs : ∀ x ∈ sc', x ∈ sc) : InScope sc' e := fun x hx => h x (hs x hx)

theorem InScope.nil : InScope [] e := fun _ h => nomatch h

theorem grows_insert (e : Env) (k : String) (v : Value) : Grows e (e.insert k v) := fun x h => by
  rw [getElem?_insert_env]; split <;> simp_all

theorem EnvOk.insert (h : EnvOk c e) (ht : c.Γ.lookup x = some t) (hv : VTy c.S v t)
    (hn : nullary c.S x = false) : EnvOk c (e.insert x v) := fun y w hy => by
  rw [getElem?_insert_env] at hy
  split at hy
  · subst x; cases hy; exact ⟨t, ht, hv, hn⟩
  · exact h y w hy

/-- Each binding is of the variable's type. -/
def BindsOk (c : Ctx) (bs : List (String × Value)) : Prop :=
  ∀ x v, (x, v) ∈ bs → ∃ t, c.Γ.lookup x = some t ∧ VTy c.S v t ∧ nullary c.S x = false

theorem EnvOk.bindEnv : ∀ {bs : List (String × Value)} {e : Env}, EnvOk c e → BindsOk c bs →
    EnvOk c (bindEnv bs e)
  | [], _, h, _ => h
  | (x, v) :: bs, e, h, hb => by
    obtain ⟨t, ht, hv, hn⟩ := hb x v (by simp)
    exact EnvOk.bindEnv (bs := bs) (h.insert ht hv hn) fun y w hy => hb y w (by simp [hy])

theorem grows_bindEnv : ∀ (bs : List (String × Value)) (e : Env), Grows e (bindEnv bs e)
  | [], _ => Grows.refl _
  | (x, v) :: bs, e => (grows_insert e x v).trans (grows_bindEnv bs _)

theorem inScope_bindEnv : ∀ (bs : List (String × Value)) (e : Env), InScope (bs.map (·.1)) (bindEnv bs e)
  | [], _ => InScope.nil
  | (x, v) :: bs, e => fun y hy => by
    rcases List.mem_cons.1 hy with h | h
    · subst h
      exact grows_bindEnv bs _ y (by rw [getElem?_insert_env]; simp)
    · exact inScope_bindEnv bs _ y h

theorem map_fst_zip : ∀ (xs : List α) (ys : List β), xs.length ≤ ys.length → (xs.zip ys).map (·.1) = xs
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, _ :: ys, h => by simp [map_fst_zip xs ys (by simpa using h)]

/-! ## Values -/

theorem vty_named_inv (h : VTy S v (.named t [])) :
    (∃ n, v = .int n ∧ (intRange t).isSome) ∨ (∃ x, v = .float x ∧ t = "f64") ∨
    (∃ b, v = .bool b ∧ t = "bool") ∨ (∃ s, v = .str s ∧ (t = "Str" ∨ t = "StrView")) ∨ (v = .unit ∧ t = "Unit") ∨
    (∃ k, v = .cap k ∧ isCapTy t) ∨
    (∃ n fs sh, v = .data n fs ∧ S[n]? = some sh ∧ t = sh.sum.getD n ∧ builtinTy t = false ∧ FTy S fs sh.fields) := by
  cases h with
  | int h => exact .inl ⟨_, rfl, h⟩
  | float => exact .inr (.inl ⟨_, rfl, rfl⟩)
  | bool => exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
  | str => exact .inr (.inr (.inr (.inl ⟨_, rfl, .inl rfl⟩)))
  | strView => exact .inr (.inr (.inr (.inl ⟨_, rfl, .inr rfl⟩)))
  | unit => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  | cap h => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, h⟩)))))
  | data h1 h2 h3 => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl, h1, rfl, h2, h3⟩)))))

theorem vty_builtin_inv (h : VTy S v (tyName t)) (hb : builtinTy t = true) :
    (∃ n, v = .int n ∧ (intRange t).isSome) ∨ (∃ x, v = .float x ∧ t = "f64") ∨
    (∃ b, v = .bool b ∧ t = "bool") ∨ (∃ s, v = .str s ∧ (t = "Str" ∨ t = "StrView")) ∨ (v = .unit ∧ t = "Unit") ∨
    (∃ k, v = .cap k ∧ isCapTy t) := by
  rcases vty_named_inv h with h | h | h | h | h | h | ⟨_, _, _, _, _, ht, hb', _⟩
  all_goals first
    | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h))
    | exact .inr (.inr (.inr (.inl h))) | exact .inr (.inr (.inr (.inr (.inl h))))
    | exact .inr (.inr (.inr (.inr (.inr h))))
    | (subst ht; simp_all)

theorem vty_bool (h : VTy S v (tyName "bool")) : ∃ b, v = .bool b := by
  rcases vty_builtin_inv h (by decide) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨b, rfl, _⟩ | ⟨_, _, h | h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  all_goals first | exact ⟨b, rfl⟩ | exact absurd h (by decide) | (simp [isCapTy] at h)

/-! ## Atoms and arguments -/

variable {c : Ctx} {st : St}

theorem shapes_nullary (hp : ProgOk c.p c.S) (x : String) : (c.p.shapes[x]? == some []) = nullary c.S x := by
  rw [hp.shapes x, nullary]
  cases c.S[x]? with
  | none => rfl
  | some sh => cases sh.fields <;> simp

theorem atomValue_var (h : st.env[x]? = some v) : atomValue p (.var x) st = .ok v st := by
  simp [atomValue, h]

theorem atomTy_ok (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (h : c.atomTy sc a = some t) : ∃ v, atomValue c.p a st = .ok v st ∧ VTy c.S v t := by
  cases a with
  | var x =>
    simp only [Ctx.atomTy] at h
    split at h
    · rename_i hx
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs x hx)
      obtain ⟨t', ht', hvt, _⟩ := he x v hv
      rw [ht'] at h; cases h
      exact ⟨v, atomValue_var hv, hvt⟩
    · split at h
      · rename_i sh hsh
        split at h
        · rename_i hc
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          have hnul : nullary c.S x = true := by simp [nullary, hsh, hc.1]
          have hnone : st.env[x]? = none := by
            cases hv : st.env[x]? with
            | none => rfl
            | some v => obtain ⟨_, _, _, hn⟩ := he x v hv; rw [hnul] at hn; cases hn
          have hfs : sh.fields = [] := List.isEmpty_iff.1 hc.1
          refine ⟨.data x [], ?_, .data hsh hc.2 (by rw [hfs]; exact .nil)⟩
          have := shapes_nullary hp x
          rw [hnul] at this
          simp [atomValue, hnone, this]
        · cases h
      · cases h
  | lit l =>
    cases l <;> (simp only [Ctx.atomTy] at h; cases h) <;>
      exact ⟨_, rfl, by first | exact .int (by decide) | exact .float | exact .bool | exact .str | exact .unit⟩

theorem atomOk_ok (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (h : c.atomOk sc a t = true) : ∃ v, atomValue c.p a st = .ok v st ∧ VTy c.S v t := by
  unfold Ctx.atomOk at h
  split at h
  · cases t with
    | named n args =>
      cases args with
      | nil => exact ⟨_, rfl, .int (by simpa [isIntTy] using h)⟩
      | cons => simp [isIntTy] at h
  · rename_i x
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨rfl, _⟩, hnul⟩, ht⟩
    · exact atomTy_ok hp he hs h
    · obtain ⟨u, rfl⟩ : ∃ u, t = .named "Option" [u] := by
        unfold Ty.isOption at ht; split at ht
        · exact ⟨_, rfl⟩
        · cases ht
      have hnone : st.env["None"]? = none := by
        cases hv : st.env["None"]? with
        | none => rfl
        | some v => obtain ⟨_, _, _, hn⟩ := he "None" v hv; rw [hnul] at hn; cases hn
      refine ⟨.data "None" [], ?_, .none⟩
      have := shapes_nullary hp "None"
      rw [hnul] at this
      simp [atomValue, hnone, this]
  · exact atomTy_ok hp he hs (by simpa using h)

theorem atomOk_of_atomTy (h : c.atomTy sc a = some t) : c.atomOk sc a t = true := by
  unfold Ctx.atomOk
  split
  · simp [Ctx.atomTy] at h; subst h; rfl
  · simp [h]
  · simp [h]

theorem getVar_ok (h : st.env[x]? = some v) : getVar x st = .ok v st := by simp [getVar, h]

theorem var_ok (he : EnvOk c st.env) (hs : InScope sc st.env) (hx : x ∈ sc) (ht : c.Γ.lookup x = some t) :
    ∃ v, st.env[x]? = some v ∧ VTy c.S v t := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs x hx)
  obtain ⟨t', ht', hvt, _⟩ := he x v hv
  rw [ht] at ht'; cases ht'
  exact ⟨v, hv, hvt⟩

theorem atomsOk_all2 : ∀ (as : List Atom) (ts : List Ty), c.atomsOk sc as ts = true →
    All2 (fun a t => c.atomOk sc a t = true) as ts :=
  All2.of_bool (g := c.atomsOk sc) (by simp [Ctx.atomsOk]) (fun _ _ _ _ => by simp [Ctx.atomsOk])
    (fun _ _ => by simp [Ctx.atomsOk]) (fun _ _ => by simp [Ctx.atomsOk])

theorem argsOk_all2 : ∀ (as : List Arg) (ts : List Ty), c.argsOk sc as ts = true →
    All2 (fun a t => c.argOk sc a t = true) as ts :=
  All2.of_bool (g := c.argsOk sc) (by simp [Ctx.argsOk]) (fun _ _ _ _ => by simp [Ctx.argsOk])
    (fun _ _ => by simp [Ctx.argsOk]) (fun _ _ => by simp [Ctx.argsOk])

theorem atoms_ok (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (h : c.atomsOk sc as ts = true) : ∃ vs, as.mapM (atomValue c.p) st = .ok vs st ∧ VTys c.S vs ts :=
  mapM_ok (atomsOk_all2 as ts h) fun _ _ h => atomOk_ok hp he hs h

theorem capsOk_all2 : ∀ (cs : List (Conv × String)) (qs : List Param), c.capsOk sc cs qs = true →
    All2 (fun (a : Conv × String) (q : Param) => (a.1 == q.conv && decide (a.2 ∈ sc) && c.Γ.lookup a.2 == some q.ty) = true) cs qs :=
  All2.of_bool (g := c.capsOk sc) (by simp [Ctx.capsOk]) (fun _ _ _ _ => by simp [Ctx.capsOk, Bool.and_assoc])
    (fun _ _ => by simp [Ctx.capsOk]) (fun _ _ => by simp [Ctx.capsOk])

theorem closTy_ok (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (h : c.closTy sc g caps = some t) : ∃ v, closValue g caps st = .ok v st ∧ VTy c.S v t := by
  unfold Ctx.closTy at h
  split at h
  · rename_i f hf
    split at h
    · rename_i hc
      cases h
      obtain ⟨vs, e, hv⟩ := mapM_ok (st := st) (f := fun (a : Conv × String) => getVar a.2)
        (R := fun (v : Value) (q : Param) => VTy c.S v q.ty) (capsOk_all2 _ _ hc) fun a q h => by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨v, hv, hvt⟩ := var_ok he hs h.1.2 h.2
          exact ⟨v, getVar_ok hv, hvt⟩
      have hlen : vs.length = caps.length := by
        rw [All2.length hv, List.length_take]
        have := All2.length (capsOk_all2 _ _ hc)
        rw [List.length_take] at this; omega
      refine ⟨.clos g vs, by simp only [closValue, M.bind_apply, e, M.pure_apply], ?_⟩
      have hvt := VTy.clos (cv := vs) (by rw [hp.fnsEq]; exact hf) (lty_of_vtys (by
        rw [hlen]; clear hlen e; induction vs generalizing f with
        | _ => exact (by
            have : ∀ (vs : List Value) (qs : List Param), All2 (fun v q => VTy c.S v q.ty) vs qs →
                VTys c.S vs (qs.map (·.ty)) := fun vs qs h => by
              induction vs generalizing qs with
              | nil => cases qs <;> first | trivial | exact h.elim
              | cons v vs ih => cases qs with
                | nil => exact h.elim
                | cons q qs => exact ⟨h.1, ih qs h.2⟩
            exact this _ _ hv)))
      rw [hlen] at hvt
      exact hvt
    · cases h
  · cases h

theorem evalArgs_ok (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (h : c.argsOk sc as ts = true) : ∃ vs, evalArgs c.p as st = .ok vs st ∧ VTys c.S vs ts := by
  unfold evalArgs
  refine mapM_ok (argsOk_all2 as ts h) fun a t h => ?_
  unfold Ctx.argOk at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨v, hv, hvt⟩ := var_ok he hs h.1 h.2
    exact ⟨v, atomValue_var hv, hvt⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨v, hv, hvt⟩ := var_ok he hs h.1 h.2
    exact ⟨v, getVar_ok hv, hvt⟩
  · exact atomOk_ok hp he hs h
  · exact closTy_ok hp he hs (by simpa using h)

/-! ## Records and paths -/

theorem fty_all2 : ∀ {fs : List (String × Value)} {fts : List (String × Ty)},
    All2 (fun (a : String × Value) (b : String × Ty) => a.1 = b.1 ∧ VTy S a.2 b.2) fs fts → FTy S fs fts
  | [], [], _ => .nil
  | (f, v) :: fs, (g, t) :: ts, ⟨⟨h1, h2⟩, h⟩ => by
    simp only at h1 h2; subst h1; exact .cons h2 (fty_all2 h)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem fieldsOk_all2 : ∀ (fs : List (String × Atom)) (fts : List (String × Ty)), c.fieldsOk sc fs fts = true →
    All2 (fun (a : String × Atom) (b : String × Ty) => a.1 = b.1 ∧ c.atomOk sc a.2 b.2 = true) fs fts
  | [], [], _ => trivial
  | (f, a) :: fs, (g, t) :: ts, h => by
    simp only [Ctx.fieldsOk, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨⟨h.1.1, h.1.2⟩, fieldsOk_all2 fs ts h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Ctx.fieldsOk] at h

theorem fields_ok (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (h : c.fieldsOk sc fs fts = true) :
    ∃ vs, (fs.mapM (fun (f, a) => (do return (f, ← atomValue c.p a) : M (String × Value))) : M _) st = .ok vs st ∧
      FTy c.S vs fts := by
  obtain ⟨vs, e, ha⟩ := mapM_ok (R := fun (a : String × Value) (b : String × Ty) => a.1 = b.1 ∧ VTy c.S a.2 b.2)
    (f := fun (f, a) => (do return (f, ← atomValue c.p a) : M (String × Value)))
    (fieldsOk_all2 fs fts h) fun ⟨f, a⟩ ⟨g, t⟩ ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hvt⟩ := atomOk_ok hp he hs h2
      exact ⟨(f, v), by dsimp only; show M.bind _ _ st = _; simp [M.bind, hv], h1, hvt⟩
  exact ⟨vs, e, fty_all2 ha⟩

theorem fty_lookup : ∀ {fs : List (String × Value)} {fts : List (String × Ty)}, FTy S fs fts →
    fts.lookup f = some t → ∃ v, fs.lookup f = some v ∧ VTy S v t
  | [], [], _, h => by simp at h
  | (g, v) :: fs, (g', t') :: ts, h, hl => by
    cases h with
    | cons hv hr =>
      simp only [List.lookup_cons] at hl ⊢
      cases hfg : f == g with
      | true => rw [hfg] at hl; cases hl; exact ⟨v, rfl, hv⟩
      | false => rw [hfg] at hl; exact fty_lookup hr hl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h

theorem fty_map {v' : Value} : ∀ {fs : List (String × Value)} {fts : List (String × Ty)}, FTy S fs fts →
    (∀ t, (f, t) ∈ fts → VTy S v' t) →
    FTy S (fs.map fun (g, w) => if g == f then (g, v') else (g, w)) fts
  | [], [], _, _ => .nil
  | (g, v) :: fs, (g', t') :: ts, h, hf => by
    cases h with
    | cons hv hr =>
      simp only [List.map_cons]
      refine ?_
      have ih := fty_map (f := f) hr fun t ht => hf t (List.mem_cons_of_mem _ ht)
      split
      · rename_i hgf; simp only [beq_iff_eq] at hgf; subst hgf
        exact .cons (hf t' (by simp)) ih
      · exact .cons hv ih
  | [], _ :: _, h, _ | _ :: _, [], h, _ => nomatch h

theorem lookup_of_nodup : ∀ {l : List (String × β)}, (l.map (·.1)).Nodup → (f, t) ∈ l → l.lookup f = some t
  | [], _, h => nomatch h
  | (g, u) :: l, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.lookup_cons]
    rcases List.mem_cons.1 hm with h | h
    · cases h; simp
    · have hfg : (f == g) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact hn.1 (List.mem_map.2 ⟨_, h, rfl⟩)
      rw [hfg]; exact lookup_of_nodup hn.2 h

/-- A value of a record type is that record. -/
theorem vty_record (hp : ProgOk c.p c.S) (h : VTy c.S v (.named n [])) (hsh : c.S[n]? = some sh)
    (hb : builtinTy n = false) : ∃ fs, v = .data n fs ∧ FTy c.S fs sh.fields := by
  rcases vty_named_inv h with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩ |
    ⟨m, fs, shm, rfl, hm, hn, _, hf⟩
  · simp [builtinTy, h1] at hb
  · subst h1; exact absurd hb (by decide)
  · subst h1; exact absurd hb (by decide)
  · subst h1; exact absurd hb (by decide)
  · subst h1; exact absurd hb (by decide)
  · subst h1; exact absurd hb (by decide)
  · simp [builtinTy, h1] at hb
  · cases hs : shm.sum with
    | none =>
      rw [hs] at hn; simp at hn; subst hn; rw [hm] at hsh; cases hsh; exact ⟨fs, rfl, hf⟩
    | some t =>
      rw [hs] at hn; simp at hn; subst hn
      rw [hp.sums m shm _ hm hs] at hsh; cases hsh

theorem stepTy_some (h : c.stepTy t s = some tf) : ∃ n f sh, t = .named n [] ∧ s = .field f ∧
    c.S[n]? = some sh ∧ sh.sum = none ∧ builtinTy n = false ∧ sh.fields.lookup f = some tf := by
  unfold Ctx.stepTy at h
  split at h
  · rename_i n f
    split at h
    · rename_i sh hsh
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
        exact ⟨n, f, sh, rfl, rfl, hsh, hc.1, hc.2, h⟩
      · cases h
    · cases h
  · cases h

theorem readPath_ok (hp : ProgOk c.p c.S) : ∀ (path : List Step) (v : Value) (t t' : Ty),
    VTy c.S v t → c.pathTy t path = some t' → ∃ w, readPath v path st = .ok w st ∧ VTy c.S w t'
  | [], v, t, t', hv, h => by simp [Ctx.pathTy] at h; subst h; exact ⟨v, by simp [readPath], hv⟩
  | s :: rest, v, t, t', hv, h => by
    simp only [Ctx.pathTy, Option.bind_eq_some_iff] at h
    obtain ⟨tf, hs, hr⟩ := h
    obtain ⟨n, f, sh, rfl, rfl, hsh, _, hb, hl⟩ := stepTy_some hs
    obtain ⟨fs, rfl, hf⟩ := vty_record hp hv hsh hb
    obtain ⟨vf, hvf, hvt⟩ := fty_lookup hf hl
    obtain ⟨w, hw, hwt⟩ := readPath_ok hp rest vf tf t' hvt hr
    exact ⟨w, by simp [readPath, hvf, hw], hwt⟩

theorem writePath_ok (hp : ProgOk c.p c.S) : ∀ (path : List Step) (old new : Value) (t t' : Ty),
    VTy c.S old t → c.pathTy t path = some t' → VTy c.S new t' →
    ∃ w, writePath old path new st = .ok w st ∧ VTy c.S w t
  | [], old, new, t, t', _, h, hn => by simp [Ctx.pathTy] at h; subst h; exact ⟨new, by simp [writePath], hn⟩
  | s :: rest, old, new, t, t', hv, h, hn => by
    simp only [Ctx.pathTy, Option.bind_eq_some_iff] at h
    obtain ⟨tf, hs, hr⟩ := h
    obtain ⟨n, f, sh, rfl, rfl, hsh, hsum, hb, hl⟩ := stepTy_some hs
    obtain ⟨fs, rfl, hf⟩ := vty_record hp hv hsh hb
    obtain ⟨vf, hvf, _⟩ := fty_lookup hf hl
    obtain ⟨w, hw, hwt⟩ := writePath_ok hp rest vf new tf t' (by obtain ⟨_, h1, h2⟩ := fty_lookup hf hl; rw [hvf] at h1; cases h1; exact h2) hr hn
    refine ⟨_, by simp [writePath, hvf, hw]; rfl, ?_⟩
    have hd := VTy.data (fs := fs.map fun (g, x) => if g == f then (g, w) else (g, x)) hsh
      (by rw [hsum]; exact hb) (fty_map hf fun t ht => by
        have := lookup_of_nodup (hp.nodup n sh hsh) ht
        rw [hl] at this; cases this; exact hwt)
    simpa [hsum, tyName] using hd

/-! ## Patterns -/

theorem vty_data_inv (h : VTy S (.data n vs) t) :
    (∃ sh, S[n]? = some sh ∧ t = tyName (sh.sum.getD n) ∧ builtinTy (sh.sum.getD n) = false ∧ FTy S vs sh.fields) ∨
    (∃ v a e, n = "Ok" ∧ vs = [("value", v)] ∧ t = .named "Result" [a, e] ∧ VTy S v a) ∨
    (∃ v a e, n = "Err" ∧ vs = [("error", v)] ∧ t = .named "Result" [a, e] ∧ VTy S v e) ∨
    (∃ v a, n = "Some" ∧ vs = [("value", v)] ∧ t = .named "Option" [a] ∧ VTy S v a) ∨
    (∃ a, n = "None" ∧ vs = [] ∧ t = .named "Option" [a]) ∨
    (∃ a b u, n = "std.MutView" ∧ vs = [("lo", .int a), ("len", .int b)] ∧ t = .named "std.MutView" [u]) := by
  cases h with
  | data h1 h2 h3 => exact .inl ⟨_, h1, rfl, h2, h3⟩
  | ok h => exact .inr (.inl ⟨_, _, _, rfl, rfl, rfl, h⟩)
  | err h => exact .inr (.inr (.inl ⟨_, _, _, rfl, rfl, rfl, h⟩))
  | some h => exact .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, rfl, h⟩)))
  | none => exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl, rfl⟩))))
  | mutView => exact .inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩))))

theorem ctorFields_fty (h : c.ctorFields t n = some fts) (hv : VTy c.S (.data n vs) t) : FTy c.S vs fts := by
  rcases vty_data_inv hv with ⟨sh, hsh, rfl, hb, hf⟩ | ⟨v, a, e, rfl, rfl, rfl, hva⟩ | ⟨v, a, e, rfl, rfl, rfl, hve⟩ |
    ⟨v, a, rfl, rfl, rfl, hva⟩ | ⟨a, rfl, rfl, rfl⟩ | ⟨a, b, u, rfl, rfl, rfl⟩
  · simp only [Ctx.ctorFields, tyName, hsh] at h
    split at h
    · cases h; exact hf
    · cases h
  · simp [Ctx.ctorFields] at h; subst h; exact .cons hva .nil
  · simp [Ctx.ctorFields] at h; subst h; exact .cons hve .nil
  · simp [Ctx.ctorFields] at h; subst h; exact .cons hva .nil
  · simp [Ctx.ctorFields] at h; subst h; exact .nil
  · simp [Ctx.ctorFields] at h

mutual
theorem matchPat_ok (hp : ProgOk c.p c.S) : ∀ (q : Pat) (t : Ty) (v : Value) (xs : List String)
    (bs : List (String × Value)), c.patOk q t = some xs → VTy c.S v t → matchPat c.p q v = some bs →
    BindsOk c bs ∧ ∀ x ∈ xs, x ∈ bs.map (·.1)
  | .wild, t, v, xs, bs, hq, _, hm => by
    simp [Ctx.patOk] at hq; simp [matchPat] at hm; subst hq hm; exact ⟨(fun _ _ h => nomatch h), by simp⟩
  | .lit l, t, v, xs, bs, hq, _, hm => by
    simp [Ctx.patOk] at hq; subst hq; simp [matchPat] at hm
    obtain ⟨_, rfl⟩ := hm; exact ⟨(fun _ _ h => nomatch h), by simp⟩
  | .bind x, t, v, xs, bs, hq, hv, hm => by
    simp only [Ctx.patOk] at hq
    simp only [matchPat, shapes_nullary hp] at hm
    split at hq
    · rename_i hn; cases hq; rw [hn] at hm; simp at hm
      split at hm <;> (try split at hm) <;> cases hm <;> exact ⟨(fun _ _ h => nomatch h), by simp⟩
    · rename_i hn
      split at hq
      · rename_i hb; cases hq
        simp only [Bool.not_eq_true] at hn; rw [hn] at hm; simp at hm; subst hm
        simp only [Ctx.binder, Bool.and_eq_true, beq_iff_eq] at hb
        refine ⟨fun y w hy => ?_, by simp⟩
        simp at hy; obtain ⟨rfl, rfl⟩ := hy; exact ⟨t, hb.1, hv, hn⟩
      · cases hq
  | .ctor n fs r, t, v, xs, bs, hq, hv, hm => by
    simp only [Ctx.patOk, Option.bind_eq_some_iff] at hq
    obtain ⟨fts, hc, hf⟩ := hq
    cases v with
    | data m vs =>
      simp only [matchPat] at hm
      split at hm
      · cases hm
      · rename_i hnm; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnm; subst hnm
        exact matchFields_ok hp fs fts vs xs bs hf (ctorFields_fty hc hv) hm
    | _ => simp [matchPat] at hm
  | .tuple qs, t, v, xs, bs, hq, hv, hm => by
    cases hv with
    | tuple hl =>
      simp only [Ctx.patOk] at hq
      simp only [matchPat] at hm
      split at hm
      · cases hm
      · exact matchItems_ok hp qs _ _ xs bs hq hl hm
    | _ => simp [Ctx.patOk, tyName, Ty.fn] at hq
  | .alt a b, t, v, xs, bs, hq, hv, hm => by
    simp only [Ctx.patOk] at hq
    split at hq
    · rename_i xa xb ha hb
      split at hq
      · rename_i hsub; cases hq
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsub
        simp only [matchPat] at hm
        rcases hma : matchPat c.p a v with _ | ba
        · rw [hma] at hm; simp at hm
          obtain ⟨h1, h2⟩ := matchPat_ok hp b t v _ bs hb hv hm
          exact ⟨h1, fun x hx => h2 x (hsub.1 x hx)⟩
        · rw [hma] at hm; cases hm
          exact matchPat_ok hp a t v _ _ ha hv hma
      · cases hq
    · cases hq

theorem matchFields_ok (hp : ProgOk c.p c.S) : ∀ (fs : List (String × Pat)) (fts : List (String × Ty))
    (vs : List (String × Value)) (xs : List String) (bs : List (String × Value)),
    c.patFields fs fts = some xs → FTy c.S vs fts → matchFields c.p fs vs = some bs →
    BindsOk c bs ∧ ∀ x ∈ xs, x ∈ bs.map (·.1)
  | [], fts, vs, xs, bs, hq, _, hm => by
    simp [Ctx.patFields] at hq; simp [matchFields] at hm; subst hq hm; exact ⟨(fun _ _ h => nomatch h), by simp⟩
  | (f, q) :: rest, fts, vs, xs, bs, hq, hv, hm => by
    simp only [Ctx.patFields] at hq
    split at hq
    · rename_i tf htf
      split at hq
      · rename_i x1 x2 h1 h2
        cases hq
        obtain ⟨v, hlv, hvt⟩ := fty_lookup hv htf
        simp only [matchFields, hlv, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hm
        obtain ⟨b1, hb1, b2, hb2, hb⟩ := hm
        simp only [pure, Option.some.injEq] at hb; subst hb
        obtain ⟨o1, s1⟩ := matchPat_ok hp q tf v x1 b1 h1 hvt hb1
        obtain ⟨o2, s2⟩ := matchFields_ok hp rest fts vs x2 b2 h2 hv hb2
        refine ⟨fun y w hy => ?_, fun y hy => ?_⟩
        · rcases List.mem_append.1 hy with h | h
          · exact o1 y w h
          · exact o2 y w h
        · rcases List.mem_append.1 hy with h | h
          · simp [s1 y h]
          · simp [s2 y h]
      · cases hq
    · cases hq

theorem matchItems_ok (hp : ProgOk c.p c.S) : ∀ (qs : List Pat) (ts : List Ty) (vs : List Value)
    (xs : List String) (bs : List (String × Value)),
    c.patItems qs ts = some xs → LTy c.S vs ts → matchItems c.p qs vs = some bs →
    BindsOk c bs ∧ ∀ x ∈ xs, x ∈ bs.map (·.1)
  | [], ts, vs, xs, bs, hq, _, hm => by
    cases ts with
    | nil =>
      simp [Ctx.patItems] at hq; subst hq
      cases vs <;> simp [matchItems] at hm <;> subst hm <;> exact ⟨(fun _ _ h => nomatch h), by simp⟩
    | cons _ _ => simp [Ctx.patItems] at hq
  | q :: qs, [], vs, xs, bs, hq, _, _ => by simp [Ctx.patItems] at hq
  | q :: qs, t :: ts, vs, xs, bs, hq, hv, hm => by
    cases hv with
    | cons hvt hvs =>
      simp only [Ctx.patItems] at hq
      split at hq
      · rename_i x1 x2 h1 h2
        cases hq
        simp only [matchItems, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
        obtain ⟨b1, hb1, b2, hb2, hb⟩ := hm
        simp only [pure, Option.some.injEq] at hb; subst hb
        obtain ⟨o1, s1⟩ := matchPat_ok hp q t _ x1 b1 h1 hvt hb1
        obtain ⟨o2, s2⟩ := matchItems_ok hp qs ts _ x2 b2 h2 hvs hb2
        refine ⟨fun y w hy => ?_, fun y hy => ?_⟩
        · rcases List.mem_append.1 hy with h | h
          · exact o1 y w h
          · exact o2 y w h
        · rcases List.mem_append.1 hy with h | h
          · simp [s1 y h]
          · simp [s2 y h]
      · cases hq
end

/-! ## Built-ins -/

def IntrOk (S : Shapes) (act : M Value) (r : Ty) : Prop :=
  ∀ st, (∃ v, act st = .ok v st ∧ VTy S v r) ∨ (∃ k, act st = .err (.panic k) st)

theorem intrOk_pure (h : VTy S v r) : IntrOk S (pure v) r := fun _ => .inl ⟨v, rfl, h⟩
theorem intrOk_panic : IntrOk S (panic k) r := fun _ => .inr ⟨k, rfl⟩
theorem intrOk_ite {c : Prop} [Decidable c] (ha : IntrOk S a r) (hb : IntrOk S b r) :
    IntrOk S (if c then a else b) r := by split <;> assumption

theorem vty_int (h : VTy S v (tyName t)) (ht : (intRange t).isSome = true) : ∃ a, v = .int a := by
  rcases vty_builtin_inv h (by simp [builtinTy, ht]) with ⟨a, rfl, _⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩
  · exact ⟨a, rfl⟩
  all_goals first | (subst h1; exact absurd ht (by decide)) | (simp only [isCapTy, beq_iff_eq] at h1; subst h1; exact absurd ht (by decide))

theorem vty_float (h : VTy S v (tyName "f64")) : ∃ a, v = .float a := by
  rcases vty_builtin_inv h (by decide) with ⟨_, _, h1⟩ | ⟨a, rfl, _⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩
  · exact absurd h1 (by decide)
  · exact ⟨a, rfl⟩
  all_goals first | exact absurd h1 (by decide) | simp [isCapTy] at h1

theorem vty_str (h : VTy S v (tyName "Str")) : ∃ x, v = .str x := by
  rcases vty_builtin_inv h (by decide) with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨x, rfl, _⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact ⟨x, rfl⟩
  · exact absurd h1 (by decide)
  · simp [isCapTy] at h1

theorem vty_strView (h : VTy S v (tyName "StrView")) : ∃ x, v = .str x := by
  rcases vty_builtin_inv h (by decide) with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨x, rfl, _⟩ | ⟨_, h1⟩ | ⟨_, _, h1⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact ⟨x, rfl⟩
  · exact absurd h1 (by decide)
  · simp [isCapTy] at h1

theorem vtys_two (h : VTys S vs [t1, t2]) : ∃ v1 v2, vs = [v1, v2] ∧ VTy S v1 t1 ∧ VTy S v2 t2 := by
  match vs, h with
  | [v1, v2], ⟨h1, h2, _⟩ => exact ⟨v1, v2, rfl, h1, h2⟩

theorem vtys_one (h : VTys S vs [t1]) : ∃ v1, vs = [v1] ∧ VTy S v1 t1 := by
  match vs, h with
  | [v1], ⟨h1, _⟩ => exact ⟨v1, rfl, h1⟩

theorem vtys_three (h : VTys S vs [t1, t2, t3]) :
    ∃ v1 v2 v3, vs = [v1, v2, v3] ∧ VTy S v1 t1 ∧ VTy S v2 t2 ∧ VTy S v3 t3 := by
  match vs, h with
  | [v1, v2, v3], ⟨h1, h2, h3, _⟩ => exact ⟨v1, v2, v3, rfl, h1, h2, h3⟩

/-- A value of type `Option[i64]` is a slice bound. -/
theorem vty_optInt (h : VTy S v (.named "Option" [tyName "i64"])) : ∃ o, optInt? v = some o := by
  generalize hT : Ty.named "Option" [tyName "i64"] = T at h
  cases h
  case some hv =>
    simp only [Ty.named.injEq, List.cons.injEq, and_true, true_and] at hT; subst hT
    obtain ⟨i, rfl⟩ := vty_int hv (by decide)
    exact ⟨_, rfl⟩
  case none => exact ⟨_, rfl⟩
  all_goals simp_all [tyName, Ty.fn]

/-- A std function on string views, given values of its argument types, returns a value of its
result type. -/
theorem strOp_ok (hv : VTys S vs (strSig name).1) : IntrOk S (strOp name vs) (strSig name).2 := by
  unfold strSig at hv ⊢
  unfold strOp
  by_cases h1 : (name == "std.str_slices.char_count") = true
  · simp only [h1, if_true] at hv ⊢
    obtain ⟨v1, rfl, hv1⟩ := vtys_one hv
    obtain ⟨x, rfl⟩ := vty_strView hv1
    exact intrOk_pure (.int (by decide))
  simp only [h1, if_false, Bool.false_eq_true] at hv ⊢
  by_cases h2 : (name == "std.str_slices.slice_clamped") = true
  · simp only [h2, if_true] at hv ⊢
    obtain ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩ := vtys_three hv
    obtain ⟨x, rfl⟩ := vty_strView hv1
    obtain ⟨o2, e2⟩ := vty_optInt hv2
    obtain ⟨o3, e3⟩ := vty_optInt hv3
    simp only [e2, e3]
    exact intrOk_pure .strView
  simp only [h2, if_false, Bool.false_eq_true] at hv ⊢
  by_cases h3 : (name == "std.text.view") = true
  · simp only [h3, if_true] at hv ⊢
    obtain ⟨v1, rfl, hv1⟩ := vtys_one hv
    obtain ⟨x, rfl⟩ := vty_str hv1
    exact intrOk_pure .strView
  · simp only [h3, if_false, Bool.false_eq_true] at hv ⊢
    obtain ⟨v1, rfl, hv1⟩ := vtys_one hv
    obtain ⟨x, rfl⟩ := vty_strView hv1
    exact intrOk_pure .str

/-- A value of a list type is a list of values of its element type. -/
theorem vty_list (h : VTy S v (.named "List" [t])) : ∃ xs, v = .list xs ∧ ETy S xs t := by
  generalize hT : Ty.named "List" [t] = T at h
  cases h
  case list hl =>
    simp only [Ty.named.injEq, List.cons.injEq, and_true, true_and] at hT; subst hT
    exact ⟨_, rfl, hl⟩
  all_goals simp_all [tyName, Ty.fn]

theorem ety_append : ETy S xs t → VTy S v t → ETy S (xs ++ [v]) t
  | .nil, h => .cons h .nil
  | .cons h1 h2, h => .cons h1 (ety_append h2 h)

theorem ety_get : ∀ {xs : List Value} {i : Nat}, ETy S xs t → xs[i]? = some v → VTy S v t
  | [], _, _, h => by simp at h
  | _ :: _, 0, .cons h1 _, h => by simp at h; subst h; exact h1
  | _ :: _, _ + 1, .cons _ h2, h => ety_get h2 (by simpa using h)

theorem vty_view (h : VTy S v (.named "std.View" [t])) : ∃ xs, v = .list xs ∧ ETy S xs t := by
  generalize hT : Ty.named "std.View" [t] = T at h
  cases h
  case view hl =>
    simp only [Ty.named.injEq, List.cons.injEq, and_true, true_and] at hT; subst hT
    exact ⟨_, rfl, hl⟩
  all_goals simp_all [tyName, Ty.fn]

theorem vty_mutView (h : VTy S v (.named "std.MutView" [t])) :
    ∃ a b, v = .data "std.MutView" [("lo", .int a), ("len", .int b)] := by
  generalize hT : Ty.named "std.MutView" [t] = T at h
  cases h
  case mutView => exact ⟨_, _, rfl⟩
  all_goals simp_all [tyName, Ty.fn]

theorem ety_drop : ∀ {xs : List Value} {n : Nat}, ETy S xs t → ETy S (xs.drop n) t
  | [], _, h => by simpa using h
  | _ :: _, 0, h => by simpa using h
  | _ :: _, _ + 1, .cons _ h2 => by simpa using ety_drop h2

theorem ety_take : ∀ {xs : List Value} {n : Nat}, ETy S xs t → ETy S (xs.take n) t
  | [], _, _ => by simpa using ETy.nil
  | _ :: _, 0, _ => by simpa using ETy.nil
  | _ :: _, _ + 1, .cons h1 h2 => by simpa using ETy.cons h1 (ety_take h2)

theorem ety_set : ∀ {xs : List Value} {i : Nat}, ETy S xs t → VTy S v t → ETy S (xs.set i v) t
  | [], _, h, _ => by simpa using h
  | _ :: _, 0, .cons _ h2, h => by simpa using ETy.cons h h2
  | _ :: _, _ + 1, .cons h1 h2, h => by simpa using ETy.cons h1 (ety_set h2 h)

theorem vtys_four (h : VTys S vs [t1, t2, t3, t4]) :
    ∃ v1 v2 v3 v4, vs = [v1, v2, v3, v4] ∧ VTy S v1 t1 ∧ VTy S v2 t2 ∧ VTy S v3 t3 ∧ VTy S v4 t4 := by
  match vs, h with
  | [v1, v2, v3, v4], ⟨h1, h2, h3, h4, _⟩ => exact ⟨v1, v2, v3, v4, rfl, h1, h2, h3, h4⟩

/-- A std function on lists, given values of its argument types, returns a value of its result
type or panics. -/
theorem listFn_ok (h : listSig op t = some (ts, r)) (hv : VTys S vs ts) :
    ∃ act, listFn op vs = some act ∧ IntrOk S act r := by
  unfold listSig at h
  unfold listFn
  by_cases h1 : (op == "new") = true
  · simp only [h1, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    match vs, hv with
    | [], _ => exact ⟨_, rfl, intrOk_pure (.list .nil)⟩
  simp only [h1, if_false, Bool.false_eq_true] at h ⊢
  by_cases h2 : (op == "append") = true
  · simp only [h2, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := vtys_two hv
    obtain ⟨xs, rfl, hxs⟩ := vty_list hv1
    exact ⟨_, rfl, intrOk_pure (.list (ety_append hxs hv2))⟩
  simp only [h2, if_false, Bool.false_eq_true] at h ⊢
  by_cases h3 : (op == "at") = true
  · simp only [h3, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := vtys_two hv
    obtain ⟨xs, rfl, hxs⟩ := vty_list hv1
    obtain ⟨i, rfl⟩ := vty_int hv2 (by decide)
    refine ⟨_, rfl, ?_⟩
    dsimp only
    refine intrOk_ite intrOk_panic ?_
    split
    · rename_i w hw; exact intrOk_pure (ety_get hxs hw)
    · exact intrOk_panic
  simp only [h3, if_false, Bool.false_eq_true] at h ⊢
  by_cases h4 : (op == "len") = true
  · simp only [h4, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, rfl, hv1⟩ := vtys_one hv
    obtain ⟨xs, rfl, _⟩ := vty_list hv1
    exact ⟨_, rfl, intrOk_pure (.int (by decide))⟩
  simp only [h4, if_false, Bool.false_eq_true] at h ⊢
  by_cases h5 : (op == "view") = true
  · simp only [h5, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, rfl, hv1⟩ := vtys_one hv
    obtain ⟨xs, rfl, hxs⟩ := vty_list hv1
    exact ⟨_, rfl, intrOk_pure (.view hxs)⟩
  simp only [h5, if_false, Bool.false_eq_true] at h ⊢
  by_cases h6 : (op == "v_len") = true
  · simp only [h6, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, rfl, hv1⟩ := vtys_one hv
    obtain ⟨xs, rfl, _⟩ := vty_view hv1
    exact ⟨_, rfl, intrOk_pure (.int (by decide))⟩
  simp only [h6, if_false, Bool.false_eq_true] at h ⊢
  by_cases h7 : (op == "v_at") = true
  · simp only [h7, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := vtys_two hv
    obtain ⟨xs, rfl, hxs⟩ := vty_view hv1
    obtain ⟨i, rfl⟩ := vty_int hv2 (by decide)
    refine ⟨_, rfl, ?_⟩
    dsimp only
    refine intrOk_ite intrOk_panic ?_
    split
    · rename_i w hw; exact intrOk_pure (ety_get hxs hw)
    · exact intrOk_panic
  simp only [h7, if_false, Bool.false_eq_true] at h ⊢
  by_cases h8 : (op == "v_slice") = true
  · simp only [h8, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩ := vtys_three hv
    obtain ⟨xs, rfl, hxs⟩ := vty_view hv1
    obtain ⟨o2, e2⟩ := vty_optInt hv2
    obtain ⟨o3, e3⟩ := vty_optInt hv3
    refine ⟨_, rfl, ?_⟩
    simp only [e2, e3]
    exact intrOk_pure (.view (ety_take (ety_drop hxs)))
  simp only [h8, if_false, Bool.false_eq_true] at h ⊢
  by_cases h9 : (op == "mut_view") = true
  · simp only [h9, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, rfl, hv1⟩ := vtys_one hv
    obtain ⟨xs, rfl, _⟩ := vty_list hv1
    exact ⟨_, rfl, intrOk_pure .mutView⟩
  simp only [h9, if_false, Bool.false_eq_true] at h ⊢
  by_cases h10 : (op == "mv_len") = true
  · simp only [h10, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, rfl, hv1⟩ := vtys_one hv
    obtain ⟨a, b, rfl⟩ := vty_mutView hv1
    exact ⟨_, rfl, intrOk_pure (.int (by decide))⟩
  simp only [h10, if_false, Bool.false_eq_true] at h ⊢
  by_cases h11 : (op == "mv_slice") = true
  · simp only [h11, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩ := vtys_three hv
    obtain ⟨a, b, rfl⟩ := vty_mutView hv1
    obtain ⟨o2, e2⟩ := vty_optInt hv2
    obtain ⟨o3, e3⟩ := vty_optInt hv3
    refine ⟨_, rfl, ?_⟩
    simp only [e2, e3]
    exact intrOk_pure .mutView
  simp only [h11, if_false, Bool.false_eq_true] at h ⊢
  by_cases h12 : (op == "mv_at") = true
  · simp only [h12, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩ := vtys_three hv
    obtain ⟨xs, rfl, hxs⟩ := vty_list hv1
    obtain ⟨a, b, rfl⟩ := vty_mutView hv2
    obtain ⟨i, rfl⟩ := vty_int hv3 (by decide)
    refine ⟨_, rfl, ?_⟩
    dsimp only
    refine intrOk_ite intrOk_panic ?_
    split
    · rename_i w hw; exact intrOk_pure (ety_get hxs hw)
    · exact intrOk_panic
  simp only [h12, if_false, Bool.false_eq_true] at h ⊢
  by_cases h13 : (op == "mv_set") = true
  · simp only [h13, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, v3, v4, rfl, hv1, hv2, hv3, hv4⟩ := vtys_four hv
    obtain ⟨xs, rfl, hxs⟩ := vty_list hv1
    obtain ⟨a, b, rfl⟩ := vty_mutView hv2
    obtain ⟨i, rfl⟩ := vty_int hv3 (by decide)
    exact ⟨_, rfl, intrOk_ite intrOk_panic (intrOk_pure (.list (ety_set hxs hv4)))⟩
  simp only [h13, if_false, Bool.false_eq_true] at h ⊢
  by_cases h14 : (op == "mv_view") = true
  · simp only [h14, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := vtys_two hv
    obtain ⟨xs, rfl, hxs⟩ := vty_list hv1
    obtain ⟨a, b, rfl⟩ := vty_mutView hv2
    exact ⟨_, rfl, intrOk_pure (.view (ety_take (ety_drop hxs)))⟩
  simp only [h14, if_false, Bool.false_eq_true] at h ⊢
  by_cases h15 : (op == "v_exact") = true
  · simp only [h15, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, v3, rfl, hv1, hv2, hv3⟩ := vtys_three hv
    obtain ⟨xs, rfl, hxs⟩ := vty_view hv1
    obtain ⟨a, rfl⟩ := vty_int hv2 (by decide)
    obtain ⟨b, rfl⟩ := vty_int hv3 (by decide)
    exact ⟨_, rfl, intrOk_ite intrOk_panic (intrOk_pure (.view (ety_take (ety_drop hxs))))⟩
  simp only [h15, if_false, Bool.false_eq_true] at h ⊢
  by_cases h16 : (op == "v_bisl") = true
  · simp only [h16, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := vtys_two hv
    obtain ⟨xs, rfl, _⟩ := vty_view hv1
    obtain ⟨a, rfl⟩ := vty_int hv2 (by decide)
    exact ⟨_, rfl, intrOk_pure (.int (by decide))⟩
  simp only [h16, if_false, Bool.false_eq_true] at h ⊢
  by_cases h17 : (op == "v_bisr") = true
  · simp only [h17, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := vtys_two hv
    obtain ⟨xs, rfl, _⟩ := vty_view hv1
    obtain ⟨a, rfl⟩ := vty_int hv2 (by decide)
    exact ⟨_, rfl, intrOk_pure (.int (by decide))⟩
  simp only [h17, if_false, Bool.false_eq_true] at h ⊢
  by_cases h18 : (op == "v_count") = true
  · simp only [h18, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := vtys_two hv
    obtain ⟨xs, rfl, _⟩ := vty_view hv1
    obtain ⟨a, rfl⟩ := vty_int hv2 (by decide)
    exact ⟨_, rfl, intrOk_pure (.int (by decide))⟩
  simp only [h18, if_false, Bool.false_eq_true] at h ⊢
  by_cases h19 : (op == "v_has") = true
  · simp only [h19, if_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨v1, v2, rfl, hv1, hv2⟩ := vtys_two hv
    obtain ⟨xs, rfl, _⟩ := vty_view hv1
    obtain ⟨a, rfl⟩ := vty_int hv2 (by decide)
    exact ⟨_, rfl, intrOk_pure .bool⟩
  simp only [h19, if_false, Bool.false_eq_true] at h
  cases h

theorem listFn_none (h : listSig op t = none) : listFn op vs = none := by
  unfold listSig at h
  unfold listFn
  by_cases h1 : (op == "new") = true
  · simp only [h1, if_true] at h; cases h
  simp only [h1, if_false, Bool.false_eq_true] at h ⊢
  by_cases h2 : (op == "append") = true
  · simp only [h2, if_true] at h; cases h
  simp only [h2, if_false, Bool.false_eq_true] at h ⊢
  by_cases h3 : (op == "at") = true
  · simp only [h3, if_true] at h; cases h
  simp only [h3, if_false, Bool.false_eq_true] at h ⊢
  by_cases h4 : (op == "len") = true
  · simp only [h4, if_true] at h; cases h
  simp only [h4, if_false, Bool.false_eq_true] at h ⊢
  by_cases h5 : (op == "view") = true
  · simp only [h5, if_true] at h; cases h
  simp only [h5, if_false, Bool.false_eq_true] at h ⊢
  by_cases h6 : (op == "v_len") = true
  · simp only [h6, if_true] at h; cases h
  simp only [h6, if_false, Bool.false_eq_true] at h ⊢
  by_cases h7 : (op == "v_at") = true
  · simp only [h7, if_true] at h; cases h
  simp only [h7, if_false, Bool.false_eq_true] at h ⊢
  by_cases h8 : (op == "v_slice") = true
  · simp only [h8, if_true] at h; cases h
  simp only [h8, if_false, Bool.false_eq_true] at h ⊢
  by_cases h9 : (op == "mut_view") = true
  · simp only [h9, if_true] at h; cases h
  simp only [h9, if_false, Bool.false_eq_true] at h ⊢
  by_cases h10 : (op == "mv_len") = true
  · simp only [h10, if_true] at h; cases h
  simp only [h10, if_false, Bool.false_eq_true] at h ⊢
  by_cases h11 : (op == "mv_slice") = true
  · simp only [h11, if_true] at h; cases h
  simp only [h11, if_false, Bool.false_eq_true] at h ⊢
  by_cases h12 : (op == "mv_at") = true
  · simp only [h12, if_true] at h; cases h
  simp only [h12, if_false, Bool.false_eq_true] at h ⊢
  by_cases h13 : (op == "mv_set") = true
  · simp only [h13, if_true] at h; cases h
  simp only [h13, if_false, Bool.false_eq_true] at h ⊢
  by_cases h14 : (op == "mv_view") = true
  · simp only [h14, if_true] at h; cases h
  simp only [h14, if_false, Bool.false_eq_true] at h ⊢
  by_cases h15 : (op == "v_exact") = true
  · simp only [h15, if_true] at h; cases h
  simp only [h15, if_false, Bool.false_eq_true] at h ⊢
  by_cases h16 : (op == "v_bisl") = true
  · simp only [h16, if_true] at h; cases h
  simp only [h16, if_false, Bool.false_eq_true] at h ⊢
  by_cases h17 : (op == "v_bisr") = true
  · simp only [h17, if_true] at h; cases h
  simp only [h17, if_false, Bool.false_eq_true] at h ⊢
  by_cases h18 : (op == "v_count") = true
  · simp only [h18, if_true] at h; cases h
  simp only [h18, if_false, Bool.false_eq_true] at h ⊢
  by_cases h19 : (op == "v_has") = true
  · simp only [h19, if_true] at h; cases h
  simp only [h19, if_false, Bool.false_eq_true] at h ⊢
  try rfl

theorem intrinsic_ok (h : intrinsicSig name = some (ts, r)) (hv : VTys S vs ts) :
    ∃ act, intrinsic name vs = some act ∧ IntrOk S act r := by
  unfold intrinsicSig at h
  split at h
  · cases h
  rename_i hx
  unfold intrinsic
  rw [if_neg hx]
  split at h
  · rename_i hn; cases h
    obtain ⟨v1, rfl, h1⟩ := vtys_one hv
    obtain ⟨a, rfl⟩ := vty_bool h1
    rw [if_pos hn]; exact ⟨_, rfl, intrOk_pure .bool⟩
  rename_i hn
  rw [if_neg hn]
  split at h
  · rename_i hs
    have h' : strSig name = (ts, r) := Option.some.inj h
    have hok := strOp_ok (S := S) (name := name) (vs := vs) (by rw [h']; exact hv)
    rw [h'] at hok
    rw [if_pos hs]; exact ⟨_, rfl, hok⟩
  rename_i hs
  rw [if_neg hs]
  cases hl : listOp? name with
  | some ol =>
    obtain ⟨op, e⟩ := ol
    simp only [hl] at h ⊢
    exact listFn_ok h hv
  | none =>
  simp only [hl] at h ⊢
  generalize (name.splitOn "_").reverse = L at h ⊢
  cases L with
  | nil => cases h
  | cons ty rest =>
    simp only at h ⊢
    generalize "_".intercalate rest.reverse = op at h ⊢
    cases hr : intRange ty with
    | some lh =>
      obtain ⟨lo, hi⟩ := lh
      rw [hr] at h; simp only [Option.isSome_some, if_true] at h
      have hi' : (intRange ty).isSome = true := by rw [hr]; rfl
      split at h <;> (try split at h) <;> (try split at h) <;> (try cases h) <;> rename_i hop
      all_goals
        obtain ⟨v1, v2, rfl, h1, h2⟩ := vtys_two hv
        obtain ⟨a, rfl⟩ := vty_int h1 hi'
        obtain ⟨b, rfl⟩ := vty_int h2 hi'
        simp only [List.mem_cons, List.mem_nil_iff, or_false, beq_iff_eq] at hop
      · rcases hop with rfl | rfl | rfl | rfl | rfl <;> refine ⟨_, rfl, ?_⟩ <;>
          repeat' (first | apply intrOk_ite | apply intrOk_panic | apply intrOk_pure)
        all_goals exact .int hi'
      · subst hop; refine ⟨_, rfl, ?_⟩
        repeat' (first | apply intrOk_ite | apply intrOk_panic | apply intrOk_pure)
        exact .float
      · rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨_, rfl, intrOk_pure .bool⟩
    | none =>
      rw [hr] at h; try simp only [Option.isSome_none, Bool.false_eq_true, if_false] at h
      split at h
      · rename_i hty; simp only [beq_iff_eq] at hty; subst hty
        split at h <;> (try split at h) <;> (try cases h) <;> rename_i hop
        all_goals
          obtain ⟨v1, v2, rfl, h1, h2⟩ := vtys_two hv
          obtain ⟨a, rfl⟩ := vty_float h1
          obtain ⟨b, rfl⟩ := vty_float h2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
        · rcases hop with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, intrOk_pure .float⟩
        · rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, intrOk_pure .bool⟩
      · split at h
        · rename_i hty; simp only [beq_iff_eq] at hty; subst hty
          split at h <;> (try cases h) <;> rename_i hop
          obtain ⟨v1, v2, rfl, h1, h2⟩ := vtys_two hv
          obtain ⟨a, rfl⟩ := vty_bool h1
          obtain ⟨b, rfl⟩ := vty_bool h2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hop
          rcases hop with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, intrOk_pure .bool⟩
        · cases h

theorem intrinsic_none (hx : ¬(name == "exclusive_check") = true) (h : intrinsicSig name = none) :
    intrinsic name vs = none := by
  unfold intrinsicSig at h
  rw [if_neg hx] at h
  split at h
  · cases h
  rename_i hn
  split at h
  · cases h
  rename_i hs
  unfold intrinsic
  rw [if_neg hx, if_neg hn, if_neg hs]
  cases hl : listOp? name with
  | some ol =>
    obtain ⟨op, e⟩ := ol
    simp only [hl] at h ⊢
    exact listFn_none h
  | none =>
  simp only [hl] at h ⊢
  generalize (name.splitOn "_").reverse = L at h ⊢
  cases L with
  | nil => rfl
  | cons ty rest =>
    simp only at h ⊢
    generalize "_".intercalate rest.reverse = op at h ⊢
    cases hr : intRange ty with
    | some lh =>
      rw [hr] at h
      simp only [Option.isSome_some, if_true] at h
      split
      · split at h <;> (try split at h) <;> (try split at h) <;> (try cases h)
        rename_i h1 h2 h3
        simp only [List.mem_cons, List.mem_nil_iff, or_false, beq_iff_eq, not_or] at h1 h2 h3
        split <;> simp_all
      all_goals first | rfl | simp_all
    | none =>
      rw [hr] at h
      simp only [Option.isSome_none, Bool.false_eq_true, if_false] at h
      split
      · simp_all
      all_goals first | rfl | skip
      all_goals
        split
        · rfl
        rename_i hf; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hf; subst hf
        repeat' (split at h)
        all_goals first | (cases h; done) | skip
        all_goals (split <;> simp_all)

/-! ## Calls -/

theorem all2_self (l : List α) (P : α → Prop) (h : ∀ a ∈ l, P a) : All2 (fun a b => a = b ∧ P a) l l := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨⟨rfl, h a (by simp)⟩, ih fun b hb => h b (by simp [hb])⟩

theorem outsOk_of_all2 : ∀ {outs : List (Option Value)} {ps : List Param},
    All2 (fun (o : Option Value) (q : Param) => if q.conv == .inout then ∃ w, o = some w ∧ VTy S w q.ty else o = none) outs ps →
    OutsOk S ps outs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, outsOk_of_all2 h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem inoutVals_ok (f : Fn) (he : EnvOk c st.env) (hs : InScope (f.params.map (·.name)) st.env)
    (hb : ∀ q ∈ f.params, c.Γ.lookup q.name = some q.ty) :
    ∃ outs, inoutVals f st = .ok outs st ∧ OutsOk c.S f.params outs := by
  unfold inoutVals
  obtain ⟨outs, e, ha⟩ := mapM_ok (st := st)
    (f := fun q => if q.conv == .inout then some <$> getVar q.name else pure none)
    (R := fun (o : Option Value) (q : Param) => if q.conv == .inout then ∃ w, o = some w ∧ VTy c.S w q.ty else o = none)
    (all2_self f.params (· ∈ f.params) fun _ h => h) fun q q' ⟨hq, hm⟩ => by
      subst hq
      by_cases hi : (q.conv == .inout) = true
      · obtain ⟨v, hv, hvt⟩ := var_ok he hs (List.mem_map.2 ⟨q, hm, rfl⟩) (hb q hm)
        exact ⟨some v, by simp [hi, getVar_ok hv], by simp [hi, hvt]⟩
      · exact ⟨none, by simp [hi], by simp [hi]⟩
  exact ⟨outs, e, outsOk_of_all2 ha⟩

/-- A closure's by-reference captures written back: each variable with a value of its type. -/
def CapsWb (c : Ctx) (caps : List (Conv × String)) (vs : List Value) : Prop :=
  ∀ x v, ((Conv.inout, x), v) ∈ caps.zip vs → ∃ t, c.Γ.lookup x = some t ∧ VTy c.S v t ∧ nullary c.S x = false

/-- A write-back writes each `inout` variable, and each by-reference capture of a closure handed
back, with a value of its type. -/
def WbOk (c : Ctx) (L : List (Arg × Option Value)) : Prop :=
  (∀ x v, (Arg.val .inout (.var x), some v) ∈ L → ∃ t, c.Γ.lookup x = some t ∧ VTy c.S v t ∧ nullary c.S x = false) ∧
  ∀ g caps vs, (Arg.clos g caps, some (.clos g vs)) ∈ L → CapsWb c caps vs

theorem writeCaps_ok (he : EnvOk c st.env) (h : CapsWb c caps vs) :
    ∃ s, writeCaps caps vs st = .ok () s ∧ EnvOk c s.env ∧ Grows st.env s.env := by
  unfold writeCaps
  unfold CapsWb at h
  generalize caps.zip vs = L at h
  induction L generalizing st with
  | nil => exact ⟨st, rfl, he, Grows.refl _⟩
  | cons a L ih =>
    have hL : ∀ x v, ((Conv.inout, x), v) ∈ L → ∃ t, c.Γ.lookup x = some t ∧ VTy c.S v t ∧ nullary c.S x = false :=
      fun x v hx => h x v (by simp [hx])
    simp only [List.forM]
    split
    · rename_i x v
      obtain ⟨t, ht, hvt, hn⟩ := h x v (by simp)
      obtain ⟨s, e, hs, hg⟩ := ih (st := { st with env := st.env.insert x v }) (he.insert ht hvt hn) hL
      exact ⟨s, by simp only [setVar, M.bind_apply, M.modify_apply, Res.andThen]; exact e, hs,
        (grows_insert _ _ _).trans hg⟩
    · obtain ⟨s, e, hs, hg⟩ := ih he hL
      exact ⟨s, by simp only [M.bind_apply, M.pure_apply, Res.andThen]; exact e, hs, hg⟩

theorem writeBack_ok (he : EnvOk c st.env) (h : WbOk c (args.zip outs)) :
    ∃ s, writeBack args outs st = .ok () s ∧ EnvOk c s.env ∧ Grows st.env s.env := by
  unfold writeBack
  generalize args.zip outs = L at h
  induction L generalizing st with
  | nil => exact ⟨st, rfl, he, Grows.refl _⟩
  | cons a L ih =>
    obtain ⟨arg, o⟩ := a
    have hL : WbOk c L := ⟨fun x v hx => h.1 x v (by simp [hx]), fun g caps vs hx => h.2 g caps vs (by simp [hx])⟩
    simp only [List.forM]
    split
    · rename_i _ x v heq
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨t, ht, hvt, hn⟩ := h.1 x v (by simp)
      obtain ⟨s, e, hs, hg⟩ := ih (st := { st with env := st.env.insert x v }) (he.insert ht hvt hn) hL
      exact ⟨s, by simp only [setVar, M.bind_apply, M.modify_apply, Res.andThen]; exact e, hs,
        (grows_insert _ _ _).trans hg⟩
    · rename_i _ g caps g' vs heq
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      split
      · rename_i hgg
        have hgg : g' = g := by simpa using hgg
        subst hgg
        obtain ⟨s1, e1, he1, hg1⟩ := writeCaps_ok he (h.2 g' caps vs (by simp))
        obtain ⟨s, e, hs, hg⟩ := ih he1 hL
        exact ⟨s, by simp only [M.bind_apply, e1, Res.andThen]; exact e, hs, hg1.trans hg⟩
      · obtain ⟨s, e, hs, hg⟩ := ih he hL
        exact ⟨s, by simp only [M.bind_apply, M.pure_apply, Res.andThen]; exact e, hs, hg⟩
    · obtain ⟨s, e, hs, hg⟩ := ih he hL
      exact ⟨s, by simp only [M.bind_apply, M.pure_apply, Res.andThen]; exact e, hs, hg⟩

theorem vty_fn_inv (h : VTy S w (.fn ps r fs)) : ∃ g f cv, w = .clos g cv ∧ S.fns[g]? = some f ∧
    LTy S cv ((f.params.take cv.length).map (·.ty)) ∧
    (f.params.drop cv.length).map (fun q => (q.conv, q.ty)) = ps ∧ f.ret = r ∧ f.fails = fs := by
  generalize ht : Ty.fn ps r fs = T at h
  cases h with
  | clos hf hc =>
    have := congrArg Ty.fnSig? ht
    simp only [fnSig_fn, Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨h1, h2, h3⟩ := this
    exact ⟨_, _, _, rfl, hf, hc, h1.symm, h2.symm, h3.symm⟩
  | _ => simp [Ty.fn, tyName] at ht

/-- The captures named in `caps` have the types of the first parameters, as the values do. -/
theorem caps_zip_ok {sc : List String} : ∀ (ps : List Param) (n m : Nat) (caps : List (Conv × String)) (vs : List Value),
    All2 (fun (a : Conv × String) (q : Param) => (a.1 == q.conv && decide (a.2 ∈ sc) && c.Γ.lookup a.2 == some q.ty) = true)
      caps (ps.take n) → LTy S vs ((ps.take m).map (·.ty)) →
    ∀ k x v, ((k, x), v) ∈ caps.zip vs → x ∈ sc ∧ ∃ t, c.Γ.lookup x = some t ∧ VTy S v t
  | [], _, _, caps, vs, hc, _ => by
    cases caps with
    | nil => simp
    | cons => simp at hc; exact hc.elim
  | q :: ps, n, m, caps, vs, hc, hv => by
    cases n with
    | zero => cases caps with
      | nil => simp
      | cons => exact hc.elim
    | succ n =>
      cases m with
      | zero => cases hv; simp
      | succ m =>
        cases caps with
        | nil => simp
        | cons a caps =>
          cases hv with
          | cons hv1 hv2 =>
            simp only [List.take_succ_cons] at hc
            intro k x v hm
            rw [List.zip_cons_cons] at hm
            rcases List.mem_cons.1 hm with h | h
            · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              have h1 := hc.1
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
              exact ⟨h1.1.2, q.ty, h1.2, hv1⟩
            · exact caps_zip_ok ps n m caps _ hc.2 hv2 k x v h

theorem wbOk_of_args (hp : ProgOk c.p c.S) (he : EnvOk c env) (hs : InScope sc env) :
    ∀ (args : List Arg) (ps : List Param) (outs : List (Option Value)),
    c.argsOk sc args (ps.map (·.ty)) = true → OutsOk c.S ps outs → WbOk c (args.zip outs)
  | [], _, _, _, _ => ⟨fun _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  | a :: as, q :: qs, o :: os, ha, ho => by
    simp only [List.map_cons, Ctx.argsOk, Bool.and_eq_true] at ha
    have ih := wbOk_of_args hp he hs as qs os ha.2 ho.2
    refine ⟨fun x v hx => ?_, fun g caps vs hx => ?_⟩
    case refine_2 =>
      rw [List.zip_cons_cons] at hx
      rcases List.mem_cons.1 hx with h | h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have h1 := ha.1
        simp only [Ctx.argOk, beq_iff_eq] at h1
        unfold Ctx.closTy at h1
        split at h1
        · rename_i f hf
          split at h1
          · rename_i hc
            have hq := (Option.some.inj h1).symm
            have h2 := ho.1
            split at h2
            · obtain ⟨w, hw, hwt⟩ := h2; cases hw
              rw [hq] at hwt
              obtain ⟨g', f', cv, he', hf', hcv, -⟩ := vty_fn_inv hwt
              simp only [Value.clos.injEq] at he'; obtain ⟨rfl, rfl⟩ := he'
              rw [hp.fnsEq, hf] at hf'; cases hf'
              intro x v hm
              obtain ⟨hx, t, ht, hvt⟩ := caps_zip_ok f.params caps.length _ caps _
                (capsOk_all2 _ _ hc) hcv .inout x v hm
              obtain ⟨u, hu, _⟩ := var_ok (st := { env := env }) he hs hx ht
              obtain ⟨_, _, _, hn⟩ := he x u hu
              exact ⟨t, ht, hvt, hn⟩
            · cases h2
          · cases h1
        · cases h1
      · exact ih.2 g caps vs h
    rw [List.zip_cons_cons] at hx
    rcases List.mem_cons.1 hx with h | h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have h1 := ha.1
      simp only [Ctx.argOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      have h2 := ho.1
      split at h2
      · obtain ⟨w, hw, hwt⟩ := h2; cases hw
        obtain ⟨u, hu, _⟩ := var_ok (st := { env := env }) he hs h1.1 h1.2
        obtain ⟨_, _, _, hn⟩ := he x u hu
        exact ⟨q.ty, h1.2, hwt, hn⟩
      · cases h2
    · exact ih.1 x v h
  | _ :: _, [], _, ha, _ => by simp [Ctx.argsOk] at ha
  | _ :: _, _ :: _, [], _, ho => ho.elim

theorem outs_roundtrip : ∀ {ps : List Param} {outs : List (Option Value)}, OutsOk S ps outs →
    ((ps.zip (outs.map (·.getD .unit))).map fun (q, o) => if q.conv == .inout then some o else none) = outs
  | [], [], _ => rfl
  | q :: qs, o :: os, ⟨h1, h2⟩ => by
    simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
    refine ⟨?_, outs_roundtrip h2⟩
    split at h1
    · rename_i hi; obtain ⟨w, rfl, _⟩ := h1; simp [hi]
    · rename_i hi; subst h1; simp [hi]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-! ## Join points -/

theorem resolve_jumpOk : ∀ (jps : List Frame), resolve k jps = some (dk, ts) → VTys S args ts →
    InScope dk env → JumpOk S k args env jps
  | [], h, _, _ => nomatch h
  | fr :: rest, h, hv, hs => by
    unfold resolve at h; unfold JumpOk
    split at h
    · rename_i hk; rw [if_pos hk]; exact ⟨dk, ts, h, hv, hs⟩
    · rename_i hk; rw [if_neg hk]; exact resolve_jumpOk rest h hv hs

theorem lookup_of_countP : ∀ {l : List (String × β)}, (k, v) ∈ l → l.countP (·.1 == k) = 1 → l.lookup k = some v
  | [], hm, _ => nomatch hm
  | (k', v') :: l, hm, hc => by
    rw [List.countP_cons] at hc
    simp only [List.lookup_cons]
    by_cases hk : k = k'
    · subst hk
      simp only [beq_self_eq_true, if_true] at hc ⊢
      rcases List.mem_cons.1 hm with h | h
      · cases h; rfl
      · have : 0 < l.countP (·.1 == k) := List.countP_pos_iff.2 ⟨_, h, by simp⟩
        omega
    · have hb : (k == k') = false := by simpa using hk
      have hb' : (k' == k) = false := by rw [beq_eq_false_iff_ne]; exact fun h => hk h.symm
      simp only [hb', Bool.false_eq_true, if_false, Nat.add_zero] at hc
      rw [hb]
      rcases List.mem_cons.1 hm with h | h
      · cases h; exact absurd rfl hk
      · exact lookup_of_countP h hc

theorem blockJps_mem (h : Stmt.jp k ps body ∈ b) : (k, (ps.map (·.1), body)) ∈ blockJps b :=
  List.mem_filterMap.2 ⟨_, h, rfl⟩

/-! ## Match arms -/

theorem selectArm_ok : ∀ (arms : List (Pat × Block)), armsOk c sc t arms = true →
    selectArm c.p arms v = some (bs, b) →
    ∃ q xs, c.patOk q t = some xs ∧ matchPat c.p q v = some bs ∧ (seqOk (c.push b) (sc ++ xs) b).isSome
  | [], _, h => by simp [selectArm] at h
  | (q, b') :: arms, ha, h => by
    simp only [armsOk] at ha
    split at ha
    · rename_i xs hq
      simp only [Bool.and_eq_true] at ha
      simp only [selectArm, List.findSome?_cons] at h
      cases hm : matchPat c.p q v with
      | some bs' =>
        rw [hm] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨q, xs, hq, hm, ha.1⟩
      | none =>
        rw [hm] at h; simp only [Option.map_none] at h
        exact selectArm_ok arms ha.2 h
    · cases ha

/-! ## Callees -/

theorem userFn_spec (h : c.userFn name = some g) :
    name ≠ "std.io.print" ∧ ¬(name == "exclusive_check") = true ∧ intrinsicSig name = none ∧ c.p.fns[name]? = some g := by
  unfold Ctx.userFn at h
  split at h
  · cases h
  · rename_i hn
    simp only [Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_ne_none, not_or, ne_eq, Decidable.not_not] at hn
    exact ⟨hn.1.1, by simpa using hn.1.2, hn.2, h⟩

theorem builtin_user (h : c.userFn cl.callee = some g) : builtin cl vs = none := by
  obtain ⟨h1, h2, h3, _⟩ := userFn_spec h
  simp only [builtin, beq_iff_eq, h1, if_false]
  exact intrinsic_none h2 h3

theorem callSig_cases (hv : cl.viaVar = false) (h : c.callSig sc cl = some (t, fs)) :
    (cl.callee = "std.io.print" ∧ c.argsOk sc cl.args [tyName "Io", tyName "Str"] = true ∧ t = tyName "Unit" ∧ fs = []) ∨
    (cl.callee ≠ "std.io.print" ∧ ∃ ts, intrinsicSig cl.callee = some (ts, t) ∧ c.argsOk sc cl.args ts = true ∧ fs = []) ∨
    (∃ g, c.userFn cl.callee = some g ∧ c.argsOk sc cl.args (g.params.map (·.ty)) = true ∧ t = g.ret ∧ fs = g.fails) := by
  unfold Ctx.callSig at h
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hp
    split at h
    · rename_i ha; cases h; exact .inl ⟨by simpa using hp, ha, rfl, rfl⟩
    · cases h
  · rename_i hp
    split at h
    · rename_i ts r hi
      split at h
      · rename_i ha; cases h; exact .inr (.inl ⟨by simpa using hp, ts, hi, ha, rfl⟩)
      · cases h
    · split at h
      · rename_i g hg
        split at h
        · rename_i ha; cases h
          simp only [Bool.and_eq_true] at ha
          exact .inr (.inr ⟨g, hg, ha.1.1, rfl, rfl⟩)
        · cases h
      · cases h

theorem callSig_via (hv : cl.viaVar = true) (h : c.callSig sc cl = some (t, fs)) :
    ∃ ps, cl.callee ∈ sc ∧ (c.Γ.lookup cl.callee).bind Ty.fnSig? = some (ps, t, fs) ∧
      c.argsOk sc cl.args (ps.map (·.2)) = true := by
  unfold Ctx.callSig at h
  simp only [hv, ↓reduceIte] at h
  split at h
  · rename_i ps r fs' hsig
    split at h
    · rename_i ha
      cases h
      simp only [Bool.and_eq_true] at ha
      by_cases hc : cl.callee ∈ sc
      · simp only [hc, ↓reduceIte] at hsig
        exact ⟨ps, hc, hsig, ha.1.1.1⟩
      · simp [hc] at hsig
    · cases h
  · cases h

/-! ## Well-typed modules -/

theorem foldl_insert_mem {key : α → String} {val : α → β} {x : String} {v : β} : ∀ (l : List α) (init : Std.HashMap String β),
    (l.foldl (fun h a => h.insert (key a) (val a)) init)[x]? = some v →
    (∃ a ∈ l, key a = x ∧ val a = v) ∨ init[x]? = some v
  | [], _, h => .inr h
  | a :: l, init, h => by
    rcases foldl_insert_mem l _ h with ⟨b, hb, h1⟩ | h
    · exact .inl ⟨b, by simp [hb], h1⟩
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i hk; cases h; exact .inl ⟨a, by simp, by simpa using hk, rfl⟩
      · exact .inr h

theorem foldl_insert_map {key : α → String} {f : α → β} {g : α → γ} : ∀ (l : List α)
    (h1 : Std.HashMap String β) (h2 : Std.HashMap String γ) (gf : γ → β),
    (∀ a, f a = gf (g a)) → (∀ x : String, h1[x]? = h2[x]?.map gf) →
    ∀ x : String, (l.foldl (fun h a => h.insert (key a) (f a)) h1)[x]? = (l.foldl (fun h a => h.insert (key a) (g a)) h2)[x]?.map gf
  | [], _, _, _, _, h, x => h x
  | a :: l, h1, h2, gf, hf, h, x => by
    refine foldl_insert_map l _ _ gf hf (fun y => ?_) x
    simp only [Std.HashMap.getElem?_insert]
    split
    · simp [hf]
    · exact h y

theorem progOk_of_typeOk (h : m.typeOk = true) : ProgOk (Prog.ofModule m) (Shapes.ofModule m) := by
  simp only [Module.typeOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hsh, hfn⟩, _⟩ := h
  have mem_sh : ∀ x sh, (Shapes.ofModule m)[x]? = some sh → sh ∈ m.shapes := fun x sh hx => by
    rcases foldl_insert_mem (key := Shape.name) (val := id) m.shapes {} (by simpa [Shapes.ofModule] using (show (Shapes.ofModule m).map[x]? = some sh from hx)) with
      ⟨a, ha, _, rfl⟩ | h
    · exact ha
    · simp at h
  refine ⟨fun x => ?_, fun x sh t hx ht => ?_, fun x sh hx => ?_, fun g f hg => ?_, rfl⟩
  · simp only [Shapes.getElem?_map, Shapes.ofModule]
    exact foldl_insert_map (key := Shape.name) (g := id) m.shapes {} {} (fun sh => sh.fields.map (·.1))
      (fun _ => rfl) (fun _ => by simp) x
  · have := (hsh sh (mem_sh x sh hx)).1.1
    rw [ht] at this; simpa using this
  · simpa using (hsh sh (mem_sh x sh hx)).1.2
  · rcases foldl_insert_mem (key := Fn.name) (val := id) m.fns {} hg with ⟨a, ha, _, rfl⟩ | h
    · exact ⟨_, (hfn a ha).1⟩
    · simp at h

theorem mainArgs_ok (h : m.typeOk = true) (hf : (Prog.ofModule m).fns["main"]? = some f) :
    VTys S (mainArgs f) (f.params.map (·.ty)) := by
  simp only [Module.typeOk, Bool.and_eq_true] at h
  have h2 := h.2
  rw [hf] at h2
  simp only [List.all_eq_true] at h2
  unfold mainArgs
  generalize f.params = ps at h2
  induction ps with
  | nil => trivial
  | cons q qs ih =>
    refine ⟨?_, ih fun q' hq' => h2 q' (by simp [hq'])⟩
    have hq := h2 q (by simp)
    split at hq <;> rename_i hc <;> simp only [beq_iff_eq] at hq <;> simp only [hc, if_true] <;>
      rw [hq]
    · exact .cap rfl
    · exact .unit

/-! ## Context lemmas -/

instance : LawfulBEq Conv where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

theorem jumpOk_skip (h : fr.rt.lookup k = none) : JumpOk S k a env (fr :: rest) = JumpOk S k a env rest := by
  simp [JumpOk, h]

theorem sigOk_jps {js : List Frame} (h : SigOk { c with jps := js } st0 e s)
    (hj : ∀ k a, e = .jump k a → JumpOk c.S k a s.env js → JumpOk c.S k a s.env c.jps) : SigOk c st0 e s := by
  cases e with
  | jump k a => exact ⟨hj k a rfl h.1, h.2⟩
  | _ => exact h

theorem uOk_jps {js : List Frame} (h : UOk { c with jps := js } st0 sc r)
    (hj : ∀ k a s, r = .err (.jump k a) s → JumpOk c.S k a s.env js → JumpOk c.S k a s.env c.jps) : UOk c st0 sc r := by
  cases r with
  | ok _ s => exact h
  | err e s => exact sigOk_jps h fun k a he => hj k a s (by rw [he])

theorem sigOk_grow (g : Grows st0.env st1.env) (h : SigOk c st1 e s) : SigOk c st0 e s := by
  cases e with
  | ret _ | fail _ | brk _ | cont _ | jump _ _ => exact ⟨h.1, h.2.1, g.trans h.2.2⟩
  | become _ _ | panic _ => exact h
  | unsupported _ | outOfFuel => exact h.elim

theorem uOk_grow (g : Grows st0.env st1.env) (h : UOk c st1 sc r) : UOk c st0 sc r := by
  cases r with
  | ok _ s => exact ⟨h.1, h.2.1, g.trans h.2.2⟩
  | err e s => exact sigOk_grow g h

theorem stmtRes_of_uOk (h : UOk c st sc0 r) (hs : InScope sc st.env) : StmtRes c st sc r := by
  cases r with
  | ok _ s => exact ⟨⟨h.1, hs.grow h.2.2, h.2.2⟩, fun _ _ _ e => nomatch e⟩
  | err e s =>
    refine ⟨h, fun k a s' he => ?_⟩
    cases he; exact hs.grow h.2.2

def NonTerm (s : Stmt) (r : Res Unit) : Prop :=
  (∀ u s', r = .ok u s' → terminal s = false) ∧ (∀ k a s', r = .err (.jump k a) s' → terminal s = false)

theorem nonTerm_of (h : terminal s = false) : NonTerm s r := ⟨fun _ _ _ => h, fun _ _ _ _ => h⟩

theorem vOk_mono (h : VOk c st t fs r) (hf : ∀ x ∈ fs, x ∈ fs') : VOk c st t fs' r := by
  cases r with
  | ok v s => exact h
  | err e s =>
    cases e with
    | fail v => obtain ⟨⟨t, ht, hv⟩, h2⟩ := h; exact ⟨⟨t, hf t ht, hv⟩, h2⟩
    | panic _ => trivial
    | _ => exact h.elim

theorem vOk_err (h : VOk c st t c.fails (.err e s)) : SigOk c st e s ∧ ∀ k a, e ≠ .jump k a := by
  cases e with
  | fail v => exact ⟨h, fun _ _ h => nomatch h⟩
  | panic _ => exact ⟨trivial, fun _ _ h => nomatch h⟩
  | _ => exact h.elim

theorem binder_spec (h : c.binder x t = true) : c.Γ.lookup x = some t ∧ nullary c.S x = false := by
  simp only [Ctx.binder, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h; exact h

theorem bindsOk_zip {nm : α → String} {ty : α → Ty} : ∀ (ps : List α) (args : List Value),
    (∀ q ∈ ps, c.binder (nm q) (ty q) = true) → VTys c.S args (ps.map ty) → BindsOk c ((ps.map nm).zip args)
  | [], _, _, _ => fun _ _ h => nomatch h
  | q :: qs, a :: as, hb, ⟨hv, hvs⟩ => fun x v hx => by
    rcases List.mem_cons.1 hx with h | h
    · cases h; obtain ⟨h1, h2⟩ := binder_spec (hb q (by simp)); exact ⟨_, h1, hv, h2⟩
    · exact bindsOk_zip qs as (fun q' h' => hb q' (by simp [h'])) hvs x v h
  | _ :: _, [], _, h => h.elim

theorem someOk_inv (h : c.someOk sc n fs t = true) :
    ∃ a u, n = "Some" ∧ fs = [("value", a)] ∧ t = .named "Option" [u] ∧ c.atomOk sc a u = true := by
  unfold Ctx.someOk at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, ha⟩ := h
    exact ⟨_, _, rfl, rfl, rfl, ha⟩
  · cases h

theorem rhsOk_of_rhsTy (h : c.rhsTy sc r = some t) : c.rhsOk sc r t = true := by
  cases r with
  | atom a => exact atomOk_of_atomTy h
  | tuple _ => simp [Ctx.rhsTy] at h
  | _ => simp [Ctx.rhsOk, h]

theorem simpleRhs_ok (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (hc : r.calls = false) (h : c.rhsOk sc r t = true) : ∃ v, simpleRhs c.p r st = .ok v st ∧ VTy c.S v t := by
  cases r with
  | atom a => exact atomOk_ok hp he hs h
  | call _ | prop _ | try_ _ => cases hc
  | tuple xs =>
    simp only [Ctx.rhsOk] at h
    split at h
    · rename_i u us
      obtain ⟨vs, e, hv⟩ := atoms_ok hp he hs h
      exact ⟨_, by simp only [simpleRhs, M.bind_apply, e, M.pure_apply], .tuple (lty_of_vtys hv)⟩
    · cases h
  | ctor n fs =>
    simp only [Ctx.rhsOk, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · simp only [Ctx.rhsTy] at h
      split at h
      · rename_i sh hsh
        split at h
        · rename_i hc'
          cases h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc'
          obtain ⟨vs, e, hf⟩ := fields_ok hp he hs hc'.2
          exact ⟨_, by simp only [simpleRhs, M.bind_apply, e, M.pure_apply], .data hsh hc'.1 hf⟩
        · cases h
      · cases h
    · obtain ⟨a, u, rfl, rfl, rfl, ha⟩ := someOk_inv h
      obtain ⟨vs, e, hf⟩ := fields_ok (fs := [("value", a)]) (fts := [("value", u)]) hp he hs (by simp [Ctx.fieldsOk, ha])
      cases hf with
      | cons hv hn =>
        cases hn
        exact ⟨_, by simp only [simpleRhs, M.bind_apply, e, M.pure_apply], .some hv⟩
  | proj pl | copy pl | move pl =>
    simp only [Ctx.rhsOk, Ctx.rhsTy, Ctx.placeTy, beq_iff_eq] at h
    split at h
    · rename_i hr
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨tr, htr, hpt⟩ := h
      obtain ⟨v, hv, hvt⟩ := var_ok he hs hr htr
      obtain ⟨w, hw, hwt⟩ := readPath_ok (st := st) hp pl.path v tr t hvt hpt
      exact ⟨w, by simp only [simpleRhs, M.bind_apply, getVar_ok hv, hw], hwt⟩
    · cases h
  | closure g caps =>
    simp only [Ctx.rhsOk, Ctx.rhsTy, beq_iff_eq] at h
    exact closTy_ok hp he hs h


theorem vty_io (h : VTy S v (tyName "Io")) : ∃ k, v = .cap k := by
  rcases vty_builtin_inv h (by decide) with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, h1⟩ | ⟨k, rfl, _⟩
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact ⟨k, rfl⟩

theorem callSig_args (h : c.callSig sc cl = some (t, fs)) : ∃ ts, c.argsOk sc cl.args ts = true := by
  cases hv : cl.viaVar
  · rcases callSig_cases hv h with ⟨_, ha, _⟩ | ⟨_, _, _, ha, _⟩ | ⟨_, _, ha, _⟩
    · exact ⟨_, ha⟩
    · exact ⟨_, ha⟩
    · exact ⟨_, ha⟩
  · obtain ⟨_, _, _, ha⟩ := callSig_via hv h
    exact ⟨_, ha⟩

/-! ## The motives, one per judgment -/

def MInvoke (p : Prog) (saved : Env) (f : Fn) (args : List Value) (r : Res (Value × List (Option Value))) : Prop :=
  ∀ S, ProgOk p S → (∃ Γ, fnOk p S Γ f = true) → VTys S args (f.params.map (·.ty)) → CallRes S f saved r

def CheckRes (c : Ctx) (st0 : St) (sc : List String) : Res Unit → Prop
  | .ok _ s => EnvOk c s.env ∧ InScope sc s.env ∧ Grows st0.env s.env
  | .err (.panic _) _ => True
  | .err _ _ => False

def MCheck (p : Prog) (st : St) (rs : List Rhs) (r : Res Unit) : Prop :=
  ∀ (c : Ctx) sc, c.p = p → ProgOk p c.S → c.fails = [] → (∀ x ∈ rs, c.rhsOk sc x (tyName "bool") = true) →
    EnvOk c st.env → InScope sc st.env → CheckRes c st sc r

def MCall (p : Prog) (st : St) (cl : Call) (r : Res Value) : Prop :=
  ∀ (c : Ctx) sc t fs, c.p = p → ProgOk p c.S → c.callSig sc cl = some (t, fs) → EnvOk c st.env →
    InScope sc st.env → VOk c st t fs r

def MRhs (p : Prog) (st : St) (rhs : Rhs) (r : Res Value) : Prop :=
  ∀ (c : Ctx) sc t, c.p = p → ProgOk p c.S → c.rhsOk sc rhs t = true → EnvOk c st.env →
    InScope sc st.env → VOk c st t c.fails r

/-! ## Contract clauses -/

theorem t1_checkAll_nil : MCheck p st [] (.ok () st) := fun _ _ _ _ _ _ he hs => ⟨he, hs, Grows.refl _⟩

theorem t1_checkAll_err (_ : EvalRhs p st r (.err e s)) (ih : MRhs p st r (.err e s)) :
    MCheck p st (r :: rs) (.err e s) := by
  intro c sc hcp hp hf hr he hs
  have h := ih c sc _ hcp hp (hr r (by simp)) he hs
  rw [hf] at h
  cases e with
  | panic _ => trivial
  | fail v => obtain ⟨⟨t, ht, _⟩, _⟩ := h; nomatch ht
  | _ => exact h.elim

theorem t1_checkAll_notBool (_ : EvalRhs p st r (.ok v s)) (hb : asBool v s = .err e s')
    (ih : MRhs p st r (.ok v s)) : MCheck p st (r :: rs) (.err e s') := by
  intro c sc hcp hp _ hr he hs
  obtain ⟨hv, _⟩ := ih c sc _ hcp hp (hr r (by simp)) he hs
  obtain ⟨b, rfl⟩ := vty_bool hv
  simp [asBool] at hb

theorem t1_checkAll_false (_ : EvalRhs p st r (.ok v s)) (_ : asBool v s = .ok false s')
    (_ : MRhs p st r (.ok v s)) : MCheck p st (r :: rs) (.err (.panic "contract") s') :=
  fun _ _ _ _ _ _ _ _ => trivial

theorem t1_checkAll_true (_ : EvalRhs p st r (.ok v s)) (hb : asBool v s = .ok true s')
    (_ : CheckAll p s' rs r') (ih1 : MRhs p st r (.ok v s)) (ih2 : MCheck p s' rs r') :
    MCheck p st (r :: rs) r' := by
  intro c sc hcp hp hf hr he hs
  obtain ⟨hv, he1, hg1⟩ := ih1 c sc _ hcp hp (hr r (by simp)) he hs
  obtain ⟨b, rfl⟩ := vty_bool hv
  simp only [asBool, M.pure_apply, Res.ok.injEq] at hb
  obtain ⟨-, rfl⟩ := hb
  have h := ih2 c sc hcp hp hf (fun x hx => hr x (by simp [hx])) he1 (hs.grow hg1)
  cases r' with
  | ok _ s2 => exact ⟨h.1, h.2.1, hg1.trans h.2.2⟩
  | err e s2 => cases e <;> exact h

/-! ## Calls -/

theorem t1_callFn_argsErr (ha : evalArgs p cl.args st = .err e s) : MCall p st cl (.err e s) := by
  intro c sc t fs hcp hp hc he hs; subst hcp
  obtain ⟨ts, hts⟩ := callSig_args hc
  obtain ⟨vs, e', _⟩ := evalArgs_ok hp he hs hts
  rw [ha] at e'; cases e'

theorem t1_callFn_builtin (ha : evalArgs p cl.args st = .ok vs s) (hv : cl.viaVar = false)
    (hb : builtin cl vs = some act) :
    MCall p st cl (act s) := by
  intro c sc t fs hcp hp hc he hs; subst hcp
  rcases callSig_cases hv hc with ⟨hpr, hargs, rfl, rfl⟩ | ⟨hpr, ts, hi, hargs, rfl⟩ | ⟨g, hg, _, _, _⟩
  · obtain ⟨vs', e', hv⟩ := evalArgs_ok hp he hs hargs
    rw [ha] at e'; cases e'
    obtain ⟨v1, v2, rfl, h1, h2⟩ := vtys_two hv
    obtain ⟨k, rfl⟩ := vty_io h1
    obtain ⟨x, rfl⟩ := vty_str h2
    simp only [builtin, hpr, beq_self_eq_true, if_true, Option.some.injEq] at hb
    subst hb
    simp only [M.bind_apply, M.modify_apply, M.pure_apply]
    exact ⟨.unit, he, Grows.refl _⟩
  · obtain ⟨vs', e', hv⟩ := evalArgs_ok hp he hs hargs
    rw [ha] at e'; cases e'
    obtain ⟨act', ha', hio⟩ := intrinsic_ok hi hv
    simp only [builtin, beq_iff_eq, hpr, if_false, ha', Option.some.injEq] at hb
    subst hb
    rcases hio st with ⟨v, hv', hvt⟩ | ⟨k, hk⟩
    · rw [hv']; exact ⟨hvt, he, Grows.refl _⟩
    · rw [hk]; trivial
  · rw [builtin_user hg] at hb; cases hb

theorem t1_callFn_unknown (ha : evalArgs p cl.args st = .ok vs s) (hv : cl.viaVar = false) (hb : builtin cl vs = none)
    (hf : p.fns[cl.callee]? = none) : MCall p st cl (.err (.unsupported s!"call to `{cl.callee}`") s) := by
  intro c sc t fs hcp hp hc he hs; subst hcp
  rcases callSig_cases hv hc with ⟨hpr, _, _, _⟩ | ⟨hpr, ts, hi, hargs, _⟩ | ⟨g, hg, _, _, _⟩
  · simp [builtin, hpr] at hb
  · obtain ⟨vs', e', hv⟩ := evalArgs_ok hp he hs hargs
    rw [ha] at e'; cases e'
    obtain ⟨act', ha', _⟩ := intrinsic_ok hi hv
    simp only [builtin, beq_iff_eq, hpr, if_false, ha'] at hb; cases hb
  · rw [(userFn_spec hg).2.2.2] at hf; cases hf

theorem All2.append : ∀ {a c : List α} {b d : List β}, All2 R a b → All2 R c d → All2 R (a ++ c) (b ++ d)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, All2.append h2 h⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

theorem outsOk_take : ∀ (k : Nat) {ps : List Param} {outs : List (Option Value)}, OutsOk S ps outs →
    OutsOk S (ps.take k) (outs.take k)
  | 0, _, _, _ => by simp [OutsOk]
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, outsOk_take k h2⟩
  | _ + 1, [], _ :: _, h | _ + 1, _ :: _, [], h => h.elim

theorem outsOk_drop : ∀ (k : Nat) {ps : List Param} {outs : List (Option Value)}, OutsOk S ps outs →
    OutsOk S (ps.drop k) (outs.drop k)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, ⟨_, h2⟩ => outsOk_drop k h2
  | _ + 1, [], _ :: _, h | _ + 1, _ :: _, [], h => h.elim

theorem mergeOuts_length : ∀ (vs : List Value) (outs : List (Option Value)), (mergeOuts vs outs).length = vs.length
  | _ :: vs, _ :: os => by simp [mergeOuts, mergeOuts_length vs os]
  | [], _ => by simp [mergeOuts]
  | _ :: _, [] => by simp [mergeOuts]

/-- A closure's captures, replaced by the final values of the by-reference ones, keep their types. -/
theorem mergeOuts_ok : ∀ (ps : List Param) (n m : Nat) (vs : List Value) (outs : List (Option Value)),
    LTy S vs ((ps.take n).map (·.ty)) → OutsOk S (ps.take m) outs → LTy S (mergeOuts vs outs) ((ps.take n).map (·.ty))
  | [], _, _, vs, outs, hv, _ => by
    simp only [List.take_nil, List.map_nil] at hv ⊢
    cases hv; cases outs <;> exact .nil
  | q :: ps, 0, _, vs, outs, hv, _ => by
    simp only [List.take_zero, List.map_nil] at hv ⊢
    cases hv; cases outs <;> exact .nil
  | q :: ps, n + 1, 0, vs, outs, hv, ho => by
    cases outs with
    | nil => cases vs <;> simpa [mergeOuts] using hv
    | cons => exact ho.elim
  | q :: ps, n + 1, m + 1, vs, outs, hv, ho => by
    simp only [List.take_succ_cons, List.map_cons] at hv ho
    cases hv with
    | cons hv1 hv2 =>
      cases outs with
      | nil => simpa [mergeOuts] using LTy.cons hv1 hv2
      | cons o os =>
        obtain ⟨h1, h2⟩ := ho
        simp only [mergeOuts, List.take_succ_cons, List.map_cons]
        refine .cons ?_ (mergeOuts_ok ps n m _ os hv2 h2)
        split at h1
        · obtain ⟨w, rfl, hw⟩ := h1; exact hw
        · subst h1; exact hv1

theorem vty_clos_inv (h : VTy S (.clos g cv) t) : ∃ f, S.fns[g]? = some f ∧
    LTy S cv ((f.params.take cv.length).map (·.ty)) ∧
    t = .fn ((f.params.drop cv.length).map fun q => (q.conv, q.ty)) f.ret f.fails := by
  cases h with
  | clos hf hc => exact ⟨_, hf, hc, rfl⟩

theorem vty_fnSig (h : VTy S v T) (hs : Ty.fnSig? T = some (ps, r, fs)) : ∃ g f cv, v = .clos g cv ∧
    S.fns[g]? = some f ∧ LTy S cv ((f.params.take cv.length).map (·.ty)) ∧
    (f.params.drop cv.length).map (fun q => (q.conv, q.ty)) = ps ∧ f.ret = r ∧ f.fails = fs := by
  cases h with
  | clos hf hc =>
    rw [fnSig_fn] at hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    exact ⟨_, _, _, rfl, hf, hc, hs.1, hs.2.1, hs.2.2⟩
  | _ => simp [Ty.fnSig?, tyName] at hs

theorem updateCaps_ok (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hf : c.p.fns[g]? = some f)
    (ho : OutsOk c.S (f.params.take k) outs) :
    ∃ s, updateCaps x g outs st = .ok () s ∧ EnvOk c s.env ∧ Grows st.env s.env := by
  unfold updateCaps
  simp only [M.bind_apply, M.get_apply]
  cases hx : st.env[x]? with
  | none => exact ⟨st, rfl, he, Grows.refl _⟩
  | some v =>
    cases v
    case clos f' vs =>
      simp only
      split
      · rename_i hfg
        have hfg : f' = g := by simpa using hfg
        subst hfg
        obtain ⟨t, ht, hvt, hn⟩ := he x _ hx
        obtain ⟨f'', hf'', hvs, rfl⟩ := vty_clos_inv hvt
        rw [hp.fnsEq, hf] at hf''; cases hf''
        have hnew := VTy.clos (cv := mergeOuts vs outs) (by rw [hp.fnsEq]; exact hf)
          (by rw [mergeOuts_length]; exact mergeOuts_ok f.params vs.length k vs outs hvs ho)
        rw [mergeOuts_length] at hnew
        exact ⟨_, rfl, he.insert ht hnew hn, grows_insert _ _ _⟩
      · exact ⟨st, rfl, he, Grows.refl _⟩
    all_goals exact ⟨st, rfl, he, Grows.refl _⟩

theorem inoutOuts_eq : ∀ {ps : List Param} {outs : List (Option Value)}, OutsOk S ps outs →
    (ps.zip outs).map (fun (q, o) => if q.conv == .inout then o else none) = outs
  | [], [], _ => rfl
  | q :: qs, o :: os, ⟨h1, h2⟩ => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
    refine ⟨?_, inoutOuts_eq h2⟩
    split at h1
    · rename_i h; simp [h]
    · rename_i h; simp [h, h1]

/-- A typed call through a closure passes as many arguments as the lifted function has
parameters after the captures. -/
theorem closFn_typed (hf : p.fns[g]? = some f) (hcv : LTy S cv ((f.params.take cv.length).map (·.ty)))
    (hargs : c.argsOk sc args ((f.params.drop cv.length).map (·.ty)) = true) :
    closFn p g cv.length args = some f := by
  have h1 := (argsOk_all2 _ _ hargs).length
  have h2 := (vtys_of_lty hcv).length
  simp only [List.length_map, List.length_drop, List.length_take] at h1 h2
  simp only [closFn, hf, Option.filter, beq_iff_eq]
  rw [if_pos (by omega)]

/-- A call through a variable: it holds a closure of the type the checker read. -/
theorem via_setup (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (hv : cl.viaVar = true) (hc : c.callSig sc cl = some (t, fs)) :
    ∃ ps g f cv, st.env[cl.callee]? = some (.clos g cv) ∧ c.p.fns[g]? = some f ∧
      LTy c.S cv ((f.params.take cv.length).map (·.ty)) ∧
      (f.params.drop cv.length).map (fun q => (q.conv, q.ty)) = ps ∧ f.ret = t ∧ f.fails = fs ∧
      c.argsOk sc cl.args (ps.map (·.2)) = true := by
  obtain ⟨ps, hin, hsig, hargs⟩ := callSig_via hv hc
  simp only [Option.bind_eq_some_iff] at hsig
  obtain ⟨T, hT, hsig⟩ := hsig
  obtain ⟨v, hv', hvt⟩ := var_ok he hs hin hT
  obtain ⟨g, f, cv, rfl, hf, hcv, hps, hr, hfs⟩ := vty_fnSig hvt hsig
  exact ⟨ps, g, f, cv, hv', by rw [← hp.fnsEq]; exact hf, hcv, hps, hr, hfs, hargs⟩

theorem t1_callFn_closNone (ha : evalArgs p cl.args st = .ok vs s) (hv : cl.viaVar = true)
    (hn : closAt s cl.callee = none) : MCall p st cl (.err (.unsupported s!"`{cl.callee}` is not a closure") s) := by
  intro c sc t fs hcp hp hc he hs; subst hcp
  obtain ⟨ps, g, f, cv, henv, -, -, -, -, -, hargs⟩ := via_setup hp he hs hv hc
  obtain ⟨vs', e', -⟩ := evalArgs_ok hp he hs hargs
  rw [ha] at e'; cases e'
  simp [closAt, henv] at hn

theorem t1_callFn_closUnknown (ha : evalArgs p cl.args st = .ok vs s) (hv : cl.viaVar = true)
    (hcl : closAt s cl.callee = some (g, cv)) (hf : closFn p g cv.length cl.args = none) :
    MCall p st cl (.err (.unsupported s!"closure of `{g}`") s) := by
  intro c sc t fs hcp hp hc he hs; subst hcp
  obtain ⟨ps, g', f, cv', henv, hf', hcv, rfl, -, -, hargs⟩ := via_setup hp he hs hv hc
  obtain ⟨vs', e', -⟩ := evalArgs_ok hp he hs hargs
  rw [ha] at e'; cases e'
  simp only [closAt, henv, Option.some.injEq, Prod.mk.injEq] at hcl
  obtain ⟨rfl, rfl⟩ := hcl
  simp only [List.map_map] at hargs
  rw [closFn_typed hf' hcv hargs] at hf; cases hf

theorem t1_callFn_clos (ha : evalArgs p cl.args st = .ok vs s) (hv : cl.viaVar = true)
    (hcl : closAt s cl.callee = some (g, cv)) (hf : closFn p g cv.length cl.args = some f)
    (_ : InvokeLoop p s.env f (cv ++ vs) s r) (ih : MInvoke p s.env f (cv ++ vs) r) :
    MCall p st cl (r.catchThen (closFailHandler cl g f cv.length) (closRet cl g f cv.length)) := by
  intro c sc t fs hcp hp hc he hs; subst hcp
  obtain ⟨ps, g', f', cv', henv, hf', hcv, rfl, rfl, rfl, hargs⟩ := via_setup hp he hs hv hc
  obtain ⟨vs', e', hvs⟩ := evalArgs_ok hp he hs hargs
  rw [ha] at e'; cases e'
  simp only [closAt, henv, Option.some.injEq, Prod.mk.injEq] at hcl
  obtain ⟨rfl, rfl⟩ := hcl
  simp only [List.map_map] at hargs hvs
  rw [closFn_typed hf' hcv hargs] at hf; cases hf
  have hsplit : f.params.map (·.ty) = (f.params.take cv'.length).map (·.ty) ++ (f.params.drop cv'.length).map (·.ty) := by
    rw [← List.map_append, List.take_append_drop]
  have hr := ih c.S hp (hp.fns _ _ hf') (by rw [hsplit]; exact All2.append (vtys_of_lty hcv) hvs)
  have hargs' : c.argsOk sc cl.args ((f.params.drop cv'.length).map (·.ty)) = true := hargs
  rcases r with ⟨⟨v, outs⟩, s'⟩ | ⟨e, s'⟩
  · obtain ⟨hvt, ho, hse⟩ := hr
    obtain ⟨s2, e2, he2, hg2⟩ := writeBack_ok (st := s') (by rw [hse]; exact he)
      (wbOk_of_args hp he hs cl.args _ _ hargs' (outsOk_drop cv'.length ho))
    obtain ⟨s3, e3, he3, hg3⟩ := updateCaps_ok (x := cl.callee) hp he2 hf' (outsOk_take cv'.length ho)
    simp only [Res.catchThen, closRet, inoutOuts, inoutOuts_eq ho, M.bind_apply, e2, e3, M.pure_apply]
    rw [hse] at hg2
    exact ⟨hvt, he3, hg2.trans hg3⟩
  · cases e with
    | fail w =>
      obtain ⟨v, outs, rfl, hft, ho, hse⟩ := hr
      obtain ⟨s2, e2, he2, hg2⟩ := writeBack_ok (st := s') (by rw [hse]; exact he)
        (wbOk_of_args hp he hs cl.args _ _ hargs' (outsOk_drop cv'.length ho))
      obtain ⟨s3, e3, he3, hg3⟩ := updateCaps_ok (x := cl.callee) hp he2 hf' (outsOk_take cv'.length ho)
      simp only [Res.catchThen, closFailHandler, outs_roundtrip ho, M.bind_apply, e2, e3, M.throw_apply]
      rw [hse] at hg2
      exact ⟨hft, he3, hg2.trans hg3⟩
    | panic k => simp only [Res.catchThen, closFailHandler, M.throw_apply]; trivial
    | _ => exact hr.elim

theorem t1_callFn_fn (ha : evalArgs p cl.args st = .ok vs s) (hv : cl.viaVar = false) (hb : builtin cl vs = none)
    (hf : p.fns[cl.callee]? = some f) (_ : InvokeLoop p s.env f vs s r) (ih : MInvoke p s.env f vs r) :
    MCall p st cl (r.catchThen (failHandler cl f) (callRet cl)) := by
  intro c sc t fs hcp hp hc he hs; subst hcp
  rcases callSig_cases hv hc with ⟨hpr, _, _, _⟩ | ⟨hpr, ts, hi, hargs, _⟩ | ⟨g, hg, hargs, rfl, rfl⟩
  · simp [builtin, hpr] at hb
  · obtain ⟨vs', e', hv⟩ := evalArgs_ok hp he hs hargs
    rw [ha] at e'; cases e'
    obtain ⟨act', ha', _⟩ := intrinsic_ok hi hv
    simp only [builtin, beq_iff_eq, hpr, if_false, ha'] at hb; cases hb
  · rw [(userFn_spec hg).2.2.2] at hf; cases hf
    obtain ⟨vs', e', hv⟩ := evalArgs_ok hp he hs hargs
    rw [ha] at e'; cases e'
    have hr := ih c.S hp (hp.fns _ _ (userFn_spec hg).2.2.2) hv
    rcases r with ⟨⟨v, outs⟩, s'⟩ | ⟨e, s'⟩
    · obtain ⟨hvt, ho, hse⟩ := hr
      obtain ⟨s2, e2, he2, hg2⟩ := writeBack_ok (st := s') (by rw [hse]; exact he)
        (wbOk_of_args hp he hs cl.args f.params outs hargs ho)
      simp only [Res.catchThen, callRet, M.bind_apply, e2, M.pure_apply]
      rw [hse] at hg2
      exact ⟨hvt, he2, hg2⟩
    · cases e with
      | fail w =>
        obtain ⟨v, outs, rfl, hft, ho, hse⟩ := hr
        obtain ⟨s2, e2, he2, hg2⟩ := writeBack_ok (st := s') (by rw [hse]; exact he)
          (wbOk_of_args hp he hs cl.args f.params outs hargs ho)
        simp only [Res.catchThen, failHandler, outs_roundtrip ho, M.bind_apply, e2, M.throw_apply, Res.andThen]
        rw [hse] at hg2
        exact ⟨hft, he2, hg2⟩
      | panic k => simp only [Res.catchThen, failHandler, M.throw_apply, Res.andThen]; trivial
      | _ => exact hr.elim

/-! ## Right-hand sides -/

theorem t1_evalRhs_call (_ : CallFn p st cl r) (ih : MCall p st cl r) : MRhs p st (.call cl) r := by
  intro c sc t hcp hp hr he hs
  simp only [Ctx.rhsOk, Ctx.rhsTy, beq_iff_eq] at hr
  split at hr
  · rename_i t' fs hc
    split at hr
    · rename_i hfs; cases hr
      exact vOk_mono (ih c sc _ fs hcp hp hc he hs) (by simpa using hfs)
    · cases hr
  · cases hr

theorem t1_evalRhs_prop (_ : CallFn p st cl r) (ih : MCall p st cl r) : MRhs p st (.prop cl) r := by
  intro c sc t hcp hp hr he hs
  simp only [Ctx.rhsOk, Ctx.rhsTy, beq_iff_eq] at hr
  split at hr
  · rename_i t' fs hc
    split at hr
    · rename_i hfs; cases hr
      exact vOk_mono (ih c sc _ fs hcp hp hc he hs) (by simpa using hfs)
    · cases hr
  · cases hr

theorem t1_evalRhs_try (_ : CallFn p st cl r) (ih : MCall p st cl r) :
    MRhs p st (.try_ cl) ((r.map tryOk).catch tryHandler) := by
  intro c sc t hcp hp hr he hs
  simp only [Ctx.rhsOk, Ctx.rhsTy, beq_iff_eq] at hr
  split at hr
  · rename_i t' er hc
    cases hr
    have h := ih c sc _ _ hcp hp hc he hs
    rcases r with ⟨v, s⟩ | ⟨e, s⟩
    · obtain ⟨hv, he1, hg⟩ := h
      exact ⟨.ok hv, he1, hg⟩
    · cases e with
      | fail w =>
        obtain ⟨⟨t1, ht1, hw⟩, he1, hg⟩ := h
        simp only [List.mem_singleton] at ht1; subst ht1
        exact ⟨.err hw, he1, hg⟩
      | panic k => trivial
      | _ => exact h.elim
  · cases hr

theorem t1_evalRhs_simple (hc : rhs.calls = false) : MRhs p st rhs (simpleRhs p rhs st) := by
  intro c sc t hcp hp hr he hs; subst hcp
  obtain ⟨v, e, hv⟩ := simpleRhs_ok hp he hs hc hr
  rw [e]; exact ⟨hv, he, Grows.refl _⟩

/-! ## Blocks, statements, loops -/

/-- The join points of the first frame declared so far: each is in the block's table, and its
body checks with the frame's declarations cleared. -/
def FrameOk (c : Ctx) (fr : Frame) (rest : List Frame) : Prop :=
  ∀ k dk ts, fr.decl.lookup k = some (dk, ts) → ∃ (ps : List (String × Ty)) (body : Block),
    fr.rt.lookup k = some (ps.map (·.1), body) ∧ ps.map (·.2) = ts ∧ (∀ q ∈ ps, c.binder q.1 q.2 = true) ∧
    (seqOk ({ c with jps := { fr with decl := [] } :: rest }.push body) (dk ++ ps.map (·.1)) body).isSome

def MBlock (p : Prog) (st : St) (b : Block) (r : Res Unit) : Prop :=
  ∀ (c : Ctx) sc sc', c.p = p → ProgOk p c.S → seqOk (c.push b) sc b = some sc' → EnvOk c st.env →
    InScope sc st.env → UOk c st sc' r ∧ ∀ u s, r = .ok u s → ∀ x ∈ b, terminal x = false

def MSeq (p : Prog) (jps : List (String × (List String × Block))) (st : St) (ss : List Stmt) (r : Res Unit) : Prop :=
  ∀ (c : Ctx) fr rest sc sc', c.p = p → ProgOk p c.S → c.jps = fr :: rest → fr.rt = jps → FrameOk c fr rest →
    (∀ k ps body, Stmt.jp k ps body ∈ ss → (k, (ps.map (·.1), body)) ∈ jps) →
    seqOk c sc ss = some sc' → EnvOk c st.env → InScope sc st.env →
    UOk c st sc' r ∧ (∀ k a s, r = .err (.jump k a) s → jps.lookup k = none) ∧
    ∀ u s, r = .ok u s → ∀ x ∈ ss, terminal x = false

def MJp (p : Prog) (jps : List (String × (List String × Block))) (st : St) (k : String) (args : List Value)
    (r : Res Unit) : Prop :=
  ∀ (c : Ctx) fr rest, c.p = p → ProgOk p c.S → c.jps = fr :: rest → fr.rt = jps → FrameOk c fr rest →
    JumpOk c.S k args st.env c.jps → EnvOk c st.env →
    UOk c st [] r ∧ ∀ k a s, r = .err (.jump k a) s → jps.lookup k = none

def MStmt (p : Prog) (st : St) (s : Stmt) (r : Res Unit) : Prop :=
  ∀ (c : Ctx) sc sc', c.p = p → ProgOk p c.S → stmtOk c sc s = some sc' → EnvOk c st.env →
    InScope sc st.env → StmtRes c st sc' r ∧ NonTerm s r

def MLoop (p : Prog) (st : St) (l : String) (body : Block) (r : Res Unit) : Prop :=
  ∀ (c : Ctx) sc, c.p = p → ProgOk p c.S → (seqOk ({ c with labels := l :: c.labels }.push body) sc body).isSome →
    EnvOk c st.env → InScope sc st.env → UOk c st sc r

def MPar (p : Prog) (st : St) (bs : List Block) (r : Res Unit) : Prop :=
  ∀ (c : Ctx) sc xs, c.p = p → ProgOk p c.S → parOk c sc bs = some xs → EnvOk c st.env →
    InScope sc st.env → UOk c st xs r

theorem t1_execBlock (_ : ExecSeq p (blockJps b) st b r) (ih : MSeq p (blockJps b) st b r) : MBlock p st b r := by
  intro c sc sc' hcp hp hb he hs
  obtain ⟨h1, h2, h3⟩ := ih (c.push b) { rt := blockJps b } c.jps sc sc' hcp hp rfl rfl
    (fun k dk ts h => by simp at h) (fun k ps body h => blockJps_mem h) hb he hs
  refine ⟨uOk_jps h1 fun k a s hr hj => ?_, h3⟩
  rwa [jumpOk_skip (h2 k a s hr)] at hj

theorem seqOk_cons (hj : s.isJp = false) : seqOk c sc (s :: ss) = (stmtOk c sc s).bind (seqOk c · ss) := by
  cases s <;> (try cases hj) <;> (simp only [seqOk]; split <;> rename_i h <;> simp [h])

theorem t1_execSeq_nil : MSeq p jps st [] (.ok () st) := by
  intro c fr rest sc sc' _ _ _ _ _ _ hss he hs
  simp only [seqOk, Option.some.injEq] at hss; subst hss
  exact ⟨⟨he, hs, Grows.refl _⟩, (fun _ _ _ h => by cases h), (fun _ _ _ x hx => by cases hx)⟩

theorem t1_execSeq_jp (hj : s.isJp) (_ : ExecSeq p jps st ss r) (ih : MSeq p jps st ss r) :
    MSeq p jps st (s :: ss) r := by
  intro c fr rest sc sc' hcp hp hc hrt hf hm hss he hs
  cases s with
  | jp k ps body =>
    simp only [seqOk, hc] at hss
    split at hss
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
      obtain ⟨⟨hcnt, hbind⟩, hbody⟩ := hcond
      have hf' : FrameOk { c with jps := { fr with decl := (k, (sc, ps.map (·.2))) :: fr.decl } :: rest }
          { fr with decl := (k, (sc, ps.map (·.2))) :: fr.decl } rest := by
        intro k' dk ts hl
        simp only [List.lookup_cons] at hl
        split at hl
        · rename_i hk; simp only [beq_iff_eq] at hk; subst hk; cases hl
          refine ⟨ps, body, ?_, rfl, fun q hq => by obtain ⟨x, t⟩ := q; exact hbind (x, t) hq, hbody⟩
          rw [hrt]; exact lookup_of_countP (hm _ ps body (by simp)) (by rw [← hrt]; exact hcnt)
        · exact hf k' dk ts hl
      obtain ⟨h1, h2, h3⟩ := ih { c with jps := { fr with decl := (k, (sc, ps.map (·.2))) :: fr.decl } :: rest }
        _ rest sc sc' hcp hp rfl hrt hf'
        (fun k ps body h => hm k ps body (by simp [h])) hss he hs
      refine ⟨uOk_jps h1 fun k a s hr hj' => ?_, h2, fun u s hr x hx => ?_⟩
      · have hn : fr.rt.lookup k = none := by rw [hrt]; exact h2 k a s hr
        rw [hc, jumpOk_skip hn]
        rwa [jumpOk_skip (fr := { fr with decl := (_, (sc, ps.map (·.2))) :: fr.decl }) hn] at hj'
      · rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact h3 u s hr x hx
    · cases hss
  | _ => cases hj

theorem t1_execSeq_ok (hj : s.isJp = false) (_ : ExecStmt p st s (.ok () s1)) (_ : ExecSeq p jps s1 ss r)
    (ih1 : MStmt p st s (.ok () s1)) (ih2 : MSeq p jps s1 ss r) : MSeq p jps st (s :: ss) r := by
  intro c fr rest sc sc' hcp hp hc hrt hf hm hss he hs
  rw [seqOk_cons hj, Option.bind_eq_some_iff] at hss
  obtain ⟨sc1, h1, h2⟩ := hss
  obtain ⟨⟨⟨he1, hs1, hg1⟩, -⟩, ⟨hnt, -⟩⟩ := ih1 c sc sc1 hcp hp h1 he hs
  obtain ⟨r1, r2, r3⟩ := ih2 c fr rest sc1 sc' hcp hp hc hrt hf
    (fun k ps body h => hm k ps body (by simp [h])) h2 he1 hs1
  refine ⟨uOk_grow hg1 r1, r2, fun u s' hr x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hnt () s1 rfl
  · exact r3 u s' hr x hx

theorem t1_execSeq_err (hj : s.isJp = false) (_ : ExecStmt p st s (.err e s1)) (hne : ∀ k a, e ≠ .jump k a)
    (ih : MStmt p st s (.err e s1)) : MSeq p jps st (s :: ss) (.err e s1) := by
  intro c fr rest sc sc' hcp hp hc hrt hf hm hss he hs
  rw [seqOk_cons hj, Option.bind_eq_some_iff] at hss
  obtain ⟨sc1, h1, -⟩ := hss
  obtain ⟨⟨hu, -⟩, -⟩ := ih c sc sc1 hcp hp h1 he hs
  exact ⟨hu, fun k a s h => by cases h; exact absurd rfl (hne k a), fun _ _ h => nomatch h⟩

theorem t1_execSeq_jumpOk (hj : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.ok () s2)) (_ : ExecSeq p jps s2 ss r)
    (ih1 : MStmt p st s (.err (.jump k args) s1)) (ih2 : MJp p jps s1 k args (.ok () s2))
    (ih3 : MSeq p jps s2 ss r) : MSeq p jps st (s :: ss) r := by
  intro c fr rest sc sc' hcp hp hc hrt hf hm hss he hs
  rw [seqOk_cons hj, Option.bind_eq_some_iff] at hss
  obtain ⟨sc1, h1, h2⟩ := hss
  obtain ⟨⟨⟨hj1, he1, hg1⟩, hsc⟩, ⟨-, hnt⟩⟩ := ih1 c sc sc1 hcp hp h1 he hs
  obtain ⟨⟨he2, -, hg2⟩, -⟩ := ih2 c fr rest hcp hp hc hrt hf hj1 he1
  obtain ⟨r1, r2, r3⟩ := ih3 c fr rest sc1 sc' hcp hp hc hrt hf
    (fun k ps body h => hm k ps body (by simp [h])) h2 he2 ((hsc k args s1 rfl).grow hg2)
  refine ⟨uOk_grow (hg1.trans hg2) r1, r2, fun u s' hr x hx => ?_⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hnt k args s1 rfl
  · exact r3 u s' hr x hx

theorem t1_execSeq_jumpErr (hj : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.err e s2)) (ih1 : MStmt p st s (.err (.jump k args) s1))
    (ih2 : MJp p jps s1 k args (.err e s2)) : MSeq p jps st (s :: ss) (.err e s2) := by
  intro c fr rest sc sc' hcp hp hc hrt hf hm hss he hs
  rw [seqOk_cons hj, Option.bind_eq_some_iff] at hss
  obtain ⟨sc1, h1, -⟩ := hss
  obtain ⟨⟨⟨hj1, he1, hg1⟩, -⟩, -⟩ := ih1 c sc sc1 hcp hp h1 he hs
  obtain ⟨r1, r2⟩ := ih2 c fr rest hcp hp hc hrt hf hj1 he1
  exact ⟨sigOk_grow hg1 r1, r2, fun _ _ h => nomatch h⟩

/-! ## Join points -/

theorem jp_entry (hc : c.jps = fr :: rest) (hrt : fr.rt = jps) (hf : FrameOk c fr rest)
    (hj : JumpOk c.S k args env c.jps) (hl : jps.lookup k = some (ps, body)) :
    ∃ (dk : List String) (qs : List (String × Ty)), ps = qs.map (·.1) ∧ VTys c.S args (qs.map (·.2)) ∧ InScope dk env ∧
      (∀ q ∈ qs, c.binder q.1 q.2 = true) ∧
      (seqOk ({ c with jps := { fr with decl := [] } :: rest }.push body) (dk ++ ps) body).isSome := by
  rw [hc] at hj
  simp only [JumpOk, hrt, hl, Option.isSome_some, if_true] at hj
  obtain ⟨dk, ts, hd, hv, hs⟩ := hj
  obtain ⟨qs, body', h1, h2, h3, h4⟩ := hf k dk ts hd
  rw [hrt, hl] at h1; cases h1
  subst h2
  exact ⟨dk, qs, rfl, hv, hs, h3, h4⟩

theorem bindSt_ok {qs : List (String × Ty)} (he : EnvOk c st.env) (hb : ∀ q ∈ qs, c.binder q.1 q.2 = true)
    (hv : VTys c.S args (qs.map (·.2))) :
    EnvOk c (bindSt ((qs.map (·.1)).zip args) st).env ∧
      InScope (qs.map (·.1)) (bindSt ((qs.map (·.1)).zip args) st).env ∧
      Grows st.env (bindSt ((qs.map (·.1)).zip args) st).env := by
  refine ⟨he.bindEnv (bindsOk_zip (nm := (·.1)) (ty := (·.2)) qs args hb hv), ?_, grows_bindEnv _ _⟩
  have := inScope_bindEnv ((qs.map (·.1)).zip args) st.env
  rwa [map_fst_zip _ _ (by simp [All2.length hv])] at this

theorem t1_runJp_unknown (hl : jps.lookup k = none) : MJp p jps st k args (.err (.jump k args) st) :=
  fun _ _ _ _ _ _ _ _ hj he => ⟨⟨hj, he, Grows.refl _⟩, fun _ _ _ h => by cases h; exact hl⟩

theorem t1_runJp_done (hl : jps.lookup k = some (ps, body)) (_ : ExecBlock p (bindSt (ps.zip args) st) body r)
    (hj : r.jump? = none) (ih : MBlock p (bindSt (ps.zip args) st) body r) : MJp p jps st k args r := by
  intro c fr rest hcp hp hc hrt hf hjk he
  obtain ⟨dk, qs, rfl, hv, hs, hb, hbody⟩ := jp_entry hc hrt hf hjk hl
  obtain ⟨sc', hsc'⟩ := Option.isSome_iff_exists.1 hbody
  obtain ⟨he1, hs1, hg1⟩ := bindSt_ok he hb hv
  obtain ⟨h1, -⟩ := ih { c with jps := { fr with decl := [] } :: rest } _ sc' hcp hp hsc' he1
    ((hs.grow hg1).append hs1)
  refine ⟨?_, fun k a s h => by subst h; simp [Res.jump?] at hj⟩
  cases r with
  | ok _ s => exact ⟨h1.1, InScope.nil, hg1.trans h1.2.2⟩
  | err e s =>
    refine sigOk_grow hg1 (sigOk_jps h1 fun k a he _ => ?_)
    subst he; simp [Res.jump?] at hj

theorem t1_runJp_jump (hl : jps.lookup k = some (ps, body))
    (_ : ExecBlock p (bindSt (ps.zip args) st) body (.err (.jump k' a') s)) (_ : RunJp p jps s k' a' r)
    (ih1 : MBlock p (bindSt (ps.zip args) st) body (.err (.jump k' a') s)) (ih2 : MJp p jps s k' a' r) :
    MJp p jps st k args r := by
  intro c fr rest hcp hp hc hrt hf hjk he
  obtain ⟨dk, qs, rfl, hv, hs, hb, hbody⟩ := jp_entry hc hrt hf hjk hl
  obtain ⟨sc', hsc'⟩ := Option.isSome_iff_exists.1 hbody
  obtain ⟨he1, hs1, hg1⟩ := bindSt_ok he hb hv
  obtain ⟨⟨hj', he2, hg2⟩, -⟩ := ih1 { c with jps := { fr with decl := [] } :: rest } _ sc' hcp hp hsc' he1
    ((hs.grow hg1).append hs1)
  have hn : fr.rt.lookup k' = none := by
    cases h : fr.rt.lookup k' with
    | none => rfl
    | some _ => simp [JumpOk, h] at hj'
  have hj2 : JumpOk c.S k' a' s.env c.jps := by
    rw [hc, jumpOk_skip hn]; rwa [jumpOk_skip (fr := { fr with decl := [] }) hn] at hj'
  obtain ⟨r1, r2⟩ := ih2 c fr rest hcp hp hc hrt hf hj2 he2
  exact ⟨uOk_grow (hg1.trans hg2) r1, r2⟩

/-! ## Statements -/

theorem stmtRes_vErr (h : VOk c st t c.fails (.err e s)) : StmtRes c st sc (.err e s) := by
  obtain ⟨h1, h2⟩ := vOk_err h
  exact ⟨h1, fun k a s' he => by cases he; exact absurd rfl (h2 k a)⟩

theorem stmtRes_ok (he : EnvOk c s.env) (hs : InScope sc s.env) (hg : Grows st.env s.env) :
    StmtRes c st sc (.ok () s) := ⟨⟨he, hs, hg⟩, fun _ _ _ h => by cases h⟩

theorem stmtRes_panic : StmtRes c st sc (.err (.panic k) s) := ⟨trivial, fun _ _ _ h => by cases h⟩

theorem nonTerm_err (h : ∀ k a, e ≠ .jump k a) : NonTerm s (.err e s') :=
  ⟨(fun _ _ h => by cases h), fun k a _ he => by cases he; exact absurd rfl (h k a)⟩

theorem t1_let (_ : EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.let_ m pat t r) (r1.andThen (letTail p pat)) := by
  intro c sc sc' hcp hp hst he hs
  simp only [stmtOk] at hst
  split at hst
  · rename_i hr
    obtain ⟨xs, hxs, rfl⟩ := Option.map_eq_some_iff.1 hst
    refine ⟨?_, nonTerm_of rfl⟩
    have hv := ih c sc t hcp hp hr he hs
    cases r1 with
    | ok v s =>
      obtain ⟨hvt, he1, hg1⟩ := hv
      simp only [Res.andThen, letTail]
      subst hcp
      cases hm : matchPat c.p pat v with
      | none => exact stmtRes_panic
      | some bs =>
        obtain ⟨hb, hx⟩ := matchPat_ok hp pat t v xs bs hxs hvt hm
        simp only [bindAll, M.modify_apply]
        exact stmtRes_ok (he1.bindEnv hb)
          (((hs.grow hg1).grow (grows_bindEnv _ _)).append ((inScope_bindEnv bs _).sub hx))
          (hg1.trans (grows_bindEnv _ _))
    | err e s => exact stmtRes_vErr hv
  · cases hst

theorem t1_assign (_ : EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.assign pl r) (r1.andThen (assignTail pl)) := by
  intro c sc sc' hcp hp hst he hs
  simp only [stmtOk] at hst
  split at hst
  · rename_i t hpl
    split at hst
    · rename_i hr
      cases hst
      refine ⟨?_, nonTerm_of rfl⟩
      have hv := ih c sc t hcp hp hr he hs
      cases r1 with
      | ok v s =>
        obtain ⟨hvt, he1, hg1⟩ := hv
        simp only [Ctx.placeTy] at hpl
        split at hpl
        · rename_i hroot
          simp only [Option.bind_eq_some_iff] at hpl
          obtain ⟨tr, htr, hpt⟩ := hpl
          obtain ⟨old, hold, holdt⟩ := var_ok he1 (hs.grow hg1) hroot htr
          subst hcp
          obtain ⟨w, hw, hwt⟩ := writePath_ok (st := s) hp pl.path old v tr t holdt hpt hvt
          obtain ⟨_, _, _, hn⟩ := he1 _ _ hold
          simp only [Res.andThen, assignTail, M.bind_apply, getVar_ok hold, hw, setVar, M.modify_apply]
          exact stmtRes_ok (he1.insert htr hwt hn) ((hs.grow hg1).grow (grows_insert _ _ _))
            (hg1.trans (grows_insert _ _ _))
        · cases hpl
      | err e s => exact stmtRes_vErr hv
    · cases hst
  · cases hst

theorem if_cond (hp : ProgOk c.p c.S) (he : EnvOk c st.env) (hs : InScope sc st.env)
    (h : c.atomOk sc a (tyName "bool") = true) : ∃ b, (atomValue c.p a >>= asBool) st = .ok b st := by
  obtain ⟨v, hv, hvt⟩ := atomOk_ok hp he hs h
  obtain ⟨b, rfl⟩ := vty_bool hvt
  exact ⟨b, by simp [hv, asBool]⟩

theorem stmtOk_if (h : stmtOk c sc (.if_ a t el) = some sc') : sc' = sc ∧ c.atomOk sc a (tyName "bool") = true ∧
    (seqOk (c.push t) sc t).isSome ∧ (seqOk (c.push el) sc el).isSome := by
  simp only [stmtOk] at h
  split at h
  · rename_i hc; cases h; simp only [Bool.and_eq_true] at hc; exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩
  · cases h

theorem t1_ifErr (hc : (atomValue p a >>= asBool) st = .err e s) : MStmt p st (.if_ a t el) (.err e s) := by
  intro c sc sc' hcp hp hst he hs
  obtain ⟨-, ha, -⟩ := stmtOk_if hst
  subst hcp
  obtain ⟨b, hb⟩ := if_cond hp he hs ha
  rw [hb] at hc; cases hc

theorem t1_ifBranch (hc : (atomValue p a >>= asBool) st = .ok bv s) (_ : ExecBlock p s b r) (ih : MBlock p s b r)
    (hb : b = t ∨ b = el) : MStmt p st (.if_ a t el) r := by
  intro c sc sc' hcp hp hst he hs
  obtain ⟨h0, ha, ht, hel⟩ := stmtOk_if hst
  subst sc' hcp
  obtain ⟨b', hb'⟩ := if_cond hp he hs ha
  rw [hb'] at hc; cases hc
  have hbs : (seqOk (c.push b) sc b).isSome := by rcases hb with rfl | rfl <;> assumption
  obtain ⟨sc'', hsc⟩ := Option.isSome_iff_exists.1 hbs
  exact ⟨stmtRes_of_uOk (ih c sc sc'' rfl hp hsc he hs).1 hs, nonTerm_of rfl⟩

theorem t1_ifTrue (hc : (atomValue p a >>= asBool) st = .ok true s) (h : ExecBlock p s t r) (ih : MBlock p s t r) :
    MStmt p st (.if_ a t el) r := t1_ifBranch hc h ih (.inl rfl)

theorem t1_ifFalse (hc : (atomValue p a >>= asBool) st = .ok false s) (h : ExecBlock p s el r) (ih : MBlock p s el r) :
    MStmt p st (.if_ a t el) r := t1_ifBranch hc h ih (.inr rfl)

theorem stmtOk_match (h : stmtOk c sc (.match_ a arms) = some sc') :
    sc' = sc ∧ ∃ t, c.atomTy sc a = some t ∧ armsOk c sc t arms = true := by
  simp only [stmtOk] at h
  split at h
  · rename_i t ht
    split at h
    · rename_i ha; cases h; exact ⟨rfl, t, ht, ha⟩
    · cases h
  · cases h

theorem t1_matchErr (hv : atomValue p a st = .err e s) : MStmt p st (.match_ a arms) (.err e s) := by
  intro c sc sc' hcp hp hst he hs
  obtain ⟨-, t, ht, -⟩ := stmtOk_match hst
  subst hcp
  obtain ⟨v, hv', -⟩ := atomTy_ok hp he hs ht
  rw [hv'] at hv; cases hv

theorem t1_matchArm (hv : atomValue p a st = .ok v s) (hsel : selectArm p arms v = some (bs, b))
    (_ : ExecBlock p (bindSt bs s) b r) (ih : MBlock p (bindSt bs s) b r) : MStmt p st (.match_ a arms) r := by
  intro c sc sc' hcp hp hst he hs
  obtain ⟨h0, t, ht, ha⟩ := stmtOk_match hst
  subst sc' hcp
  obtain ⟨v', hv', hvt⟩ := atomTy_ok hp he hs ht
  rw [hv'] at hv; cases hv
  obtain ⟨q, xs, hq, hm, hbs⟩ := selectArm_ok arms ha hsel
  obtain ⟨hb, hx⟩ := matchPat_ok hp q t v xs bs hq hvt hm
  obtain ⟨sc'', hsc⟩ := Option.isSome_iff_exists.1 hbs
  have hu := (ih c (sc ++ xs) sc'' rfl hp hsc (he.bindEnv hb)
    ((hs.grow (grows_bindEnv _ _)).append ((inScope_bindEnv bs _).sub hx))).1
  exact ⟨stmtRes_of_uOk (uOk_grow (grows_bindEnv bs st.env) hu) hs, nonTerm_of rfl⟩

theorem t1_matchNone (_ : atomValue p a st = .ok v s) (_ : selectArm p arms v = none) :
    MStmt p st (.match_ a arms) (.err (.panic "unreachable") s) :=
  fun _ _ _ _ _ _ _ _ => ⟨stmtRes_panic, nonTerm_of rfl⟩

theorem t1_loop (_ : LoopIter p st l body r) (ih : MLoop p st l body r) : MStmt p st (.loop l body) r := by
  intro c sc sc' hcp hp hst he hs
  simp only [stmtOk] at hst
  split at hst
  · rename_i hb; cases hst; exact ⟨stmtRes_of_uOk (ih c sc hcp hp hb he hs) hs, nonTerm_of rfl⟩
  · cases hst

theorem t1_par (_ : ExecPar p st bs r) (ih : MPar p st bs r) : MStmt p st (.par bs) r := by
  intro c sc sc' hcp hp hst he hs
  refine ⟨?_, nonTerm_of rfl⟩
  simp only [stmtOk] at hst
  split at hst
  · rename_i xs hx
    cases hst
    have h0 := ih { c with jps := [] } sc xs hcp hp hx he hs
    cases r with
    | ok _ s => exact stmtRes_ok h0.1 ((hs.grow h0.2.2).append h0.2.1) h0.2.2
    | err e s =>
      refine ⟨uOk_jps h0 fun _ _ _ _ h => by simp [JumpOk] at h, fun k a s' he' => ?_⟩
      cases he'; exact absurd h0.1 (by simp [JumpOk])
  · rename_i hx
    split at hst
    · rename_i hb
      cases hst
      obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 hb
      exact stmtRes_of_uOk (ih c sc xs hcp hp hxs he hs) hs
    · cases hst

theorem t1_assert (_ : EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.assert r) (r1.andThen assertTail) := by
  intro c sc sc' hcp hp hst he hs
  simp only [stmtOk] at hst
  split at hst
  · rename_i hr
    cases hst
    refine ⟨?_, nonTerm_of rfl⟩
    have hv := ih c sc _ hcp hp hr he hs
    cases r1 with
    | ok v s =>
      obtain ⟨hvt, he1, hg1⟩ := hv
      obtain ⟨b, rfl⟩ := vty_bool hvt
      simp only [Res.andThen, assertTail, M.bind_apply, asBool, M.pure_apply]
      cases b
      · exact stmtRes_panic
      · exact stmtRes_ok he1 (hs.grow hg1) hg1
    | err e s => exact stmtRes_vErr hv
  · cases hst

theorem t1_rhs (_ : EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.rhs r) (r1.andThen fun _ => pure ()) := by
  intro c sc sc' hcp hp hst he hs
  simp only [stmtOk] at hst
  split at hst
  · rename_i hr
    cases hst
    refine ⟨?_, nonTerm_of rfl⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hr
    have hv := ih c sc t hcp hp (rhsOk_of_rhsTy ht) he hs
    cases r1 with
    | ok v s => exact stmtRes_ok hv.2.1 (hs.grow hv.2.2) hv.2.2
    | err e s => exact stmtRes_vErr hv
  · cases hst

theorem t1_simple (hcomp : s.compound = false) : MStmt p st s (simpleStmt p s st) := by
  intro c sc sc' hcp hp hst he hs
  subst hcp
  cases s with
  | let_ | assign | if_ | match_ | loop | par | assert | rhs => cases hcomp
  | jp => simp [stmtOk] at hst
  | break_ l _ =>
    simp only [stmtOk] at hst; split at hst
    · rename_i hl; cases hst
      exact ⟨⟨⟨hl, he, Grows.refl _⟩, fun _ _ _ h => by cases h⟩, nonTerm_err fun _ _ h => by cases h⟩
    · cases hst
  | continue_ l =>
    simp only [stmtOk] at hst; split at hst
    · rename_i hl; cases hst
      exact ⟨⟨⟨hl, he, Grows.refl _⟩, fun _ _ _ h => by cases h⟩, nonTerm_err fun _ _ h => by cases h⟩
    · cases hst
  | jump k as =>
    simp only [stmtOk] at hst; split at hst
    · rename_i dk ts hres
      split at hst
      · rename_i hc; cases hst
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
        obtain ⟨vs, hvs, hvt⟩ := atoms_ok hp he hs hc.2
        simp only [simpleStmt, M.bind_apply, hvs, M.throw_apply]
        exact ⟨⟨⟨resolve_jumpOk _ hres hvt (hs.sub hc.1), he, Grows.refl _⟩,
          fun _ _ _ h => by cases h; exact hs⟩, nonTerm_of rfl⟩
      · cases hst
    · cases hst
  | ret a =>
    simp only [stmtOk] at hst; split at hst
    · rename_i ha; cases hst
      obtain ⟨v, hv, hvt⟩ := atomOk_ok hp he hs ha
      simp only [simpleStmt, M.bind_apply, hv, M.throw_apply]
      exact ⟨⟨⟨hvt, he, Grows.refl _⟩, fun _ _ _ h => by cases h⟩, nonTerm_err fun _ _ h => by cases h⟩
    · cases hst
  | fail a =>
    simp only [stmtOk] at hst; split at hst
    · rename_i ha; cases hst
      obtain ⟨t, ht, hat⟩ := List.any_eq_true.1 ha
      obtain ⟨v, hv, hvt⟩ := atomOk_ok hp he hs hat
      simp only [simpleStmt, M.bind_apply, hv, M.throw_apply]
      exact ⟨⟨⟨⟨t, ht, hvt⟩, he, Grows.refl _⟩, fun _ _ _ h => by cases h⟩, nonTerm_err fun _ _ h => by cases h⟩
    · cases hst
  | become cl =>
    simp only [stmtOk] at hst; split at hst
    · rename_i g hg
      split at hst
      · rename_i hc; cases hst
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨⟨hvv, hsig⟩, hret⟩, hfails⟩, hargs⟩, -⟩, -⟩ := hc
        obtain ⟨_, hx, hi, hfn⟩ := userFn_spec hg
        have hb : becomeOk c.p cl = true := by
          simp [becomeOk, hvv, intrinsic_none (vs := []) hx hi, Std.HashMap.contains_iff_mem,
            Std.HashMap.mem_iff_isSome_getElem?, hfn]
        obtain ⟨vs, hvs, hvt⟩ := evalArgs_ok hp he hs hargs
        simp only [simpleStmt, hb, if_true, M.bind_apply, hvs, M.throw_apply]
        exact ⟨⟨⟨g, hfn, hsig, hret, hfails, hvt⟩, fun _ _ _ h => by cases h⟩,
          nonTerm_err fun _ _ h => by cases h⟩
      · cases hst
    · cases hst
  | unreachable =>
    simp only [simpleStmt, panic, M.throw_apply]
    exact ⟨stmtRes_panic, nonTerm_err fun _ _ h => by cases h⟩

/-! ## Loops and `par` -/

theorem sigOk_labels (h : SigOk { c with labels := l :: c.labels } st0 e s)
    (hb : ∀ l', e = .brk l' → l' ≠ l) (hc : ∀ l', e = .cont l' → l' ≠ l) : SigOk c st0 e s := by
  cases e with
  | brk l' =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨(List.mem_cons.1 h1).resolve_left (hb l' rfl), h2⟩
  | cont l' =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨(List.mem_cons.1 h1).resolve_left (hc l' rfl), h2⟩
  | _ => exact h

theorem loopStep_ok (h : UOk { c with labels := l :: c.labels } st sc r1) (hs : loopStep l r1 = .ok b s) :
    EnvOk c s.env ∧ Grows st.env s.env := by
  cases r1 with
  | ok _ s' => simp only [loopStep] at hs; cases hs; exact ⟨h.1, h.2.2⟩
  | err e s' =>
    simp only [loopStep] at hs
    cases e with
    | brk l' =>
      simp only [loopHandler] at hs; split at hs
      · cases hs; exact h.2
      · cases hs
    | cont l' =>
      simp only [loopHandler] at hs; split at hs
      · cases hs; exact h.2
      · cases hs
    | _ => simp [loopHandler] at hs

theorem loopStep_err (h : UOk { c with labels := l :: c.labels } st sc r1) (hs : loopStep l r1 = .err e s) :
    SigOk c st e s := by
  cases r1 with
  | ok _ s' => simp [loopStep] at hs
  | err e' s' =>
    simp only [loopStep] at hs
    cases e' with
    | brk l' =>
      simp only [loopHandler] at hs; split at hs
      · cases hs
      · rename_i hne; cases hs
        exact sigOk_labels h (fun _ h' => by cases h'; simpa using hne) (fun _ h' => by cases h')
    | cont l' =>
      simp only [loopHandler] at hs; split at hs
      · cases hs
      · rename_i hne; cases hs
        exact sigOk_labels h (fun _ h' => by cases h') (fun _ h' => by cases h'; simpa using hne)
    | _ =>
      simp only [loopHandler, M.throw_apply] at hs; cases hs
      exact sigOk_labels (l := l) h (fun _ h' => by cases h') (fun _ h' => by cases h')

theorem t1_loopAgain (_ : ExecBlock p st body r1) (hs : loopStep l r1 = .ok true s) (_ : LoopIter p s l body r)
    (ih1 : MBlock p st body r1) (ih2 : MLoop p s l body r) : MLoop p st l body r := by
  intro c sc hcp hp hb he hsc
  obtain ⟨sc'', hsc''⟩ := Option.isSome_iff_exists.1 hb
  obtain ⟨he1, hg1⟩ := loopStep_ok (ih1 { c with labels := l :: c.labels } sc sc'' hcp hp hsc'' he hsc).1 hs
  exact uOk_grow hg1 (ih2 c sc hcp hp hb he1 (hsc.grow hg1))

theorem t1_loopExit (_ : ExecBlock p st body r1) (hs : loopStep l r1 = .ok false s) (ih : MBlock p st body r1) :
    MLoop p st l body (.ok () s) := by
  intro c sc hcp hp hb he hsc
  obtain ⟨sc'', hsc''⟩ := Option.isSome_iff_exists.1 hb
  obtain ⟨he1, hg1⟩ := loopStep_ok (ih { c with labels := l :: c.labels } sc sc'' hcp hp hsc'' he hsc).1 hs
  exact ⟨he1, hsc.grow hg1, hg1⟩

theorem t1_loopErr (_ : ExecBlock p st body r1) (hs : loopStep l r1 = .err e s) (ih : MBlock p st body r1) :
    MLoop p st l body (.err e s) := by
  intro c sc hcp hp hb he hsc
  obtain ⟨sc'', hsc''⟩ := Option.isSome_iff_exists.1 hb
  exact loopStep_err (ih { c with labels := l :: c.labels } sc sc'' hcp hp hsc'' he hsc).1 hs

theorem parOk_cons (h : parOk c sc (b :: bs) = some xs) :
    ∃ x1 ys, seqOk (c.push b) sc b = some x1 ∧ parOk c sc bs = some ys ∧ xs = x1 ++ ys := by
  simp only [parOk] at h
  split at h
  · rename_i x1 ys h1 h2; cases h; exact ⟨x1, ys, h1, h2, rfl⟩
  · cases h

theorem t1_parNil : MPar p st [] (.ok () st) := by
  intro c sc xs _ _ h he _
  simp only [parOk, Option.some.injEq] at h; subst h
  exact ⟨he, InScope.nil, Grows.refl _⟩

theorem t1_parErr (_ : ExecBlock p st b (.err e s)) (ih : MBlock p st b (.err e s)) :
    MPar p st (b :: bs) (.err e s) := by
  intro c sc xs hcp hp h he hs
  obtain ⟨x1, ys, h1, -, -⟩ := parOk_cons h
  exact (ih c sc x1 hcp hp h1 he hs).1

theorem t1_parOk (_ : ExecBlock p st b (.ok () s)) (_ : ExecPar p s bs r) (ih1 : MBlock p st b (.ok () s))
    (ih2 : MPar p s bs r) : MPar p st (b :: bs) r := by
  intro c sc xs hcp hp h he hs
  obtain ⟨x1, ys, h1, h2, rfl⟩ := parOk_cons h
  obtain ⟨⟨he1, hx1, hg1⟩, -⟩ := ih1 c sc x1 hcp hp h1 he hs
  have hu := ih2 c sc ys hcp hp h2 he1 (hs.grow hg1)
  cases r with
  | ok _ s' => exact ⟨hu.1, (hx1.grow hu.2.2).append hu.2.1, hg1.trans hu.2.2⟩
  | err e s' => exact sigOk_grow hg1 hu

/-! ## Function bodies -/

theorem fnOk_spec (h : fnOk p S Γ f = true) :
    (∀ q ∈ f.params, (Fn.ctx p S Γ f).binder q.name q.ty = true) ∧ (Fn.ctx p S Γ f).binder "out" f.ret = true ∧
    (∀ r ∈ f.requires, { Fn.ctx p S Γ f with fails := [] }.rhsOk (f.params.map (fun q : Param => q.name)) r
      (tyName "bool") = true) ∧
    (∀ r ∈ f.ensures, { Fn.ctx p S Γ f with fails := [] }.rhsOk (f.params.map (fun q : Param => q.name) ++ ["out"]) r
      (tyName "bool") = true) ∧
    (seqOk ((Fn.ctx p S Γ f).push f.body) (f.params.map (·.name)) f.body).isSome ∧
    (f.ret = tyName "Unit" ∨ ∃ x ∈ f.body, terminal x = true) := by
  simp only [fnOk, blockOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem frame_ok (hb : ∀ q ∈ f.params, c.binder q.name q.ty = true) (hv : VTys c.S args (f.params.map (·.ty))) :
    EnvOk c (frame f args st).env ∧ InScope (f.params.map (·.name)) (frame f args st).env := by
  have h0 : EnvOk c ({} : Env) := fun x v h => by simp at h
  refine ⟨h0.bindEnv (bindsOk_zip (nm := (·.name)) (ty := (·.ty)) f.params args hb hv), ?_⟩
  have := inScope_bindEnv ((f.params.map (·.name)).zip args) {}
  rwa [map_fst_zip _ _ (by simp [All2.length hv])] at this

theorem outsOk_transfer : ∀ (ps qs : List Param) (outs : List (Option Value)),
    ps.map (fun q => (q.conv, q.ty)) = qs.map (fun q => (q.conv, q.ty)) → OutsOk S ps outs → OutsOk S qs outs
  | [], [], [], _, h => h
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, he, _ => by simp at he
  | _ :: _, [], _, he, _ => by simp at he
  | _ :: _, _ :: _, [], _, h => h.elim
  | p :: ps, q :: qs, o :: os, he, ⟨h1, h2⟩ => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hc, ht⟩, hr⟩ := he
    exact ⟨by rw [← hc, ← ht]; exact h1, outsOk_transfer ps qs os hr h2⟩

theorem callRes_become (hc : g.params.map (fun q => (q.conv, q.ty)) = f.params.map (fun q => (q.conv, q.ty)))
    (hr : g.ret = f.ret) (hf : ∀ t ∈ g.fails, t ∈ f.fails) (h : CallRes S g saved r) : CallRes S f saved r := by
  cases r with
  | ok a s =>
    obtain ⟨v, outs⟩ := a
    exact ⟨hr ▸ h.1, outsOk_transfer _ _ _ hc h.2.1, h.2.2⟩
  | err e s =>
    cases e with
    | fail w =>
      obtain ⟨v, outs, h1, ⟨t, ht, hv⟩, h2, h3⟩ := h
      exact ⟨v, outs, h1, ⟨t, hf t ht, hv⟩, outsOk_transfer _ _ _ hc h2, h3⟩
    | panic _ => trivial
    | _ => exact h.elim

/-- What a body's end gives the code after it: the parameters were in scope at the start
`st0`, and the end is a normal end of a `Unit` function or a signal allowed in the body. -/
def AfterHyp (c : Ctx) (f : Fn) (sig : Option Sig) (st : St) : Prop :=
  ∃ st0 : St, InScope (f.params.map (·.name)) st0.env ∧ match sig with
    | none => EnvOk c st.env ∧ Grows st0.env st.env ∧ f.ret = tyName "Unit"
    | some s => SigOk c st0 s st

def MAfter (p : Prog) (saved : Env) (f : Fn) (sig : Option Sig) (st : St)
    (r : Res (Value × List (Option Value))) : Prop :=
  ∀ S Γ, ProgOk p S → fnOk p S Γ f = true → AfterHyp (Fn.ctx p S Γ f) f sig st → CallRes S f saved r

theorem t1_afterBecome (hg : p.fns[g]? = some g') (_ : InvokeLoop p saved g' gargs st r)
    (ih : MInvoke p saved g' gargs r) : MAfter p saved f (some (.become g gargs)) st r := by
  intro S Γ hp hf ⟨st0, _, hh⟩
  obtain ⟨g'', h1, h2, h3, h4, h5⟩ := hh
  change p.fns[g]? = some g'' at h1
  rw [hg] at h1; cases h1
  exact callRes_become h2 h3 h4 (ih S hp (hp.fns g g' hg) h5)

theorem t1_afterBecomeUnknown (hg : p.fns[g]? = none) :
    MAfter p saved f (some (.become g gargs)) st (.err (.unsupported s!"become to `{g}`") (withEnv saved st)) := by
  intro S Γ hp hf ⟨st0, _, hh⟩
  obtain ⟨g'', h1, -⟩ := hh
  change p.fns[g]? = some g'' at h1
  rw [hg] at h1; cases h1

theorem t1_afterRet (hsig : sig = none ∨ ∃ v, sig = some (.ret v)) (_ : CheckAll p (setOut (retValue sig) st) f.ensures r)
    (ih : MCheck p (setOut (retValue sig) st) f.ensures r) :
    MAfter p saved f sig st (r.elim (abort f saved) fun _ => leave f saved (retValue sig)) := by
  intro S Γ hp hf ⟨st0, hps, hh⟩
  obtain ⟨hb, hout, -, hens, -, -⟩ := fnOk_spec hf
  have key : EnvOk (Fn.ctx p S Γ f) st.env ∧ Grows st0.env st.env ∧ VTy S (retValue sig) f.ret := by
    rcases hsig with rfl | ⟨v, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hh; exact ⟨h1, h2, by rw [h3]; exact .unit⟩
    · obtain ⟨h1, h2, h3⟩ := hh; exact ⟨h2, h3, h1⟩
  obtain ⟨he, hg, hv⟩ := key
  obtain ⟨hon, hnn⟩ := binder_spec hout
  have he' : EnvOk (Fn.ctx p S Γ f) (setOut (retValue sig) st).env := he.insert hon hv hnn
  have hs' : InScope (f.params.map (·.name) ++ ["out"]) (setOut (retValue sig) st).env :=
    ((hps.grow hg).grow (grows_insert _ _ _)).append fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; simp
  have hc := ih { Fn.ctx p S Γ f with fails := [] } _ rfl hp rfl hens he' hs'
  cases r with
  | ok _ s =>
    obtain ⟨he1, hs1, -⟩ := hc
    obtain ⟨outs, ho, hoo⟩ := inoutVals_ok (c := Fn.ctx p S Γ f) f he1
      (hs1.sub fun x hx => List.mem_append_left _ hx) fun q hq => (binder_spec (hb q hq)).1
    simp only [Res.elim, leave, M.bind_apply, ho, restoreEnv, M.modify_apply, M.pure_apply]
    exact ⟨hv, hoo, rfl⟩
  | err e s =>
    cases e with
    | panic _ => simp only [Res.elim, abort, restoreEnv, M.bind_apply, M.modify_apply, M.throw_apply]; trivial
    | _ => exact hc.elim

theorem t1_afterAbort (hpl : s.plain) : MAfter p saved f (some s) st (abort f saved s st) := by
  intro S Γ hp hf ⟨st0, hps, hh⟩
  obtain ⟨hb, -⟩ := fnOk_spec hf
  cases s with
  | fail v =>
    obtain ⟨hv, he, hg⟩ := hh
    obtain ⟨outs, ho, hoo⟩ := inoutVals_ok (c := Fn.ctx p S Γ f) f he (hps.grow hg)
      fun q hq => (binder_spec (hb q hq)).1
    simp only [abort, M.bind_apply, ho, restoreEnv, M.modify_apply, M.throw_apply]
    exact ⟨v, outs, rfl, hv, hoo, rfl⟩
  | panic k => simp only [abort, restoreEnv, M.bind_apply, M.modify_apply, M.throw_apply]; trivial
  | ret _ | become _ _ | outOfFuel => cases hpl
  | brk l | cont l => exact absurd hh.1 (by simp [Fn.ctx])
  | jump k a => exact absurd hh.1 (by simp [JumpOk, Fn.ctx])
  | unsupported _ => exact hh.elim

theorem t1_requiresErr (_ : CheckAll p (frame f args st) f.requires (.err e s))
    (ih : MCheck p (frame f args st) f.requires (.err e s)) : MInvoke p saved f args (abort f saved e s) := by
  intro S hp ⟨Γ, hf⟩ hv
  obtain ⟨hb, -, hreq, -⟩ := fnOk_spec hf
  obtain ⟨he, hs⟩ := frame_ok (c := Fn.ctx p S Γ f) (st := st) hb hv
  have hc := ih { Fn.ctx p S Γ f with fails := [] } _ rfl hp rfl hreq he hs
  cases e with
  | panic _ => simp only [abort, restoreEnv, M.bind_apply, M.modify_apply, M.throw_apply]; trivial
  | _ => exact hc.elim

theorem t1_invokeBody (_ : CheckAll p (frame f args st) f.requires (.ok () s)) (_ : ExecBlock p s f.body r)
    (_ : AfterBody p saved f r.sig r.st r') (ih1 : MCheck p (frame f args st) f.requires (.ok () s))
    (ih2 : MBlock p s f.body r) (ih3 : MAfter p saved f r.sig r.st r') : MInvoke p saved f args r' := by
  intro S hp ⟨Γ, hf⟩ hv
  obtain ⟨hb, -, hreq, -, hbody, hret⟩ := fnOk_spec hf
  obtain ⟨he, hs⟩ := frame_ok (c := Fn.ctx p S Γ f) (st := st) hb hv
  obtain ⟨he1, hs1, -⟩ := ih1 { Fn.ctx p S Γ f with fails := [] } _ rfl hp rfl hreq he hs
  obtain ⟨sc', hsc'⟩ := Option.isSome_iff_exists.1 hbody
  obtain ⟨hu, hnt⟩ := ih2 (Fn.ctx p S Γ f) _ sc' rfl hp hsc' he1 hs1
  refine ih3 S Γ hp hf ⟨s, hs1, ?_⟩
  cases r with
  | ok u s' =>
    refine ⟨hu.1, hu.2.2, ?_⟩
    rcases hret with h | ⟨x, hx, ht⟩
    · exact h
    · rw [hnt u s' rfl x hx] at ht; cases ht
  | err e s' => exact hu

/-! ## T1 -/

theorem invoke_safe (h : InvokeLoop p saved f args st r) : MInvoke p saved f args r :=
  InvokeLoop.rec
    (motive_1 := fun p saved f args _ r _ => MInvoke p saved f args r)
    (motive_2 := fun p saved f sig st r _ => MAfter p saved f sig st r)
    (motive_3 := fun p st rs r _ => MCheck p st rs r)
    (motive_4 := fun p st c r _ => MCall p st c r)
    (motive_5 := fun p st rhs r _ => MRhs p st rhs r)
    (motive_6 := fun p st b r _ => MBlock p st b r)
    (motive_7 := fun p jps st ss r _ => MSeq p jps st ss r)
    (motive_8 := fun p jps st k args r _ => MJp p jps st k args r)
    (motive_9 := fun p st s r _ => MStmt p st s r)
    (motive_10 := fun p st l body r _ => MLoop p st l body r)
    (motive_11 := fun p st bs r _ => MPar p st bs r)
    t1_requiresErr t1_invokeBody
    t1_afterBecome t1_afterBecomeUnknown t1_afterRet t1_afterAbort
    t1_checkAll_nil t1_checkAll_err t1_checkAll_notBool t1_checkAll_false t1_checkAll_true
    t1_callFn_argsErr t1_callFn_builtin t1_callFn_unknown t1_callFn_fn
    t1_callFn_closNone t1_callFn_closUnknown t1_callFn_clos
    t1_evalRhs_call t1_evalRhs_prop t1_evalRhs_try t1_evalRhs_simple
    t1_execBlock
    t1_execSeq_nil t1_execSeq_jp t1_execSeq_ok t1_execSeq_err t1_execSeq_jumpOk t1_execSeq_jumpErr
    t1_runJp_unknown t1_runJp_done t1_runJp_jump
    t1_let t1_assign t1_ifErr t1_ifTrue t1_ifFalse
    t1_matchErr t1_matchArm t1_matchNone t1_loop t1_par
    t1_assert t1_rhs t1_simple
    t1_loopAgain t1_loopExit t1_loopErr
    t1_parNil t1_parErr t1_parOk
    h

/-- T1: a run of a well-typed module ends normally, fails or panics. It never reaches an
unsupported construct, a value of the wrong shape, or a signal that escapes its target. -/
theorem t1 (h : m.typeOk = true) (hr : RunsTo m o) : o.1 = .ok ∨ o.1 = .failed ∨ ∃ k, o.1 = .panicked k := by
  cases hr with
  | noMain hm => simp [Module.typeOk, hm] at h
  | main hm hi =>
    rename_i f r
    have hp := progOk_of_typeOk h
    have hc := invoke_safe hi _ hp (hp.fns _ _ hm) (mainArgs_ok h hm)
    cases r with
    | ok _ _ => exact .inl rfl
    | err e s =>
      cases e with
      | fail _ => exact .inr (.inl rfl)
      | panic k => exact .inr (.inr ⟨k, rfl⟩)
      | _ => exact hc.elim

/-- T1 for the interpreter: with any fuel, a well-typed module ends normally, fails, panics or
runs out of fuel. -/
theorem t1_fuel (h : m.typeOk = true) (n : Nat) :
    (runMainN n m).1 = .ok ∨ (runMainN n m).1 = .failed ∨ (∃ k, (runMainN n m).1 = .panicked k) ∨
      (runMainN n m).1 = .unsupported "out of fuel" := by
  by_cases hno : ∀ f, (Prog.ofModule m).fns["main"]? = some f →
      (invokeLoop n (Prog.ofModule m) {} f (mainArgs f) {}).oof = false
  · rcases t1 h (runsTo_of_runMainN hno) with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h1))
  · simp only [Classical.not_forall] at hno
    obtain ⟨f, hf, ho⟩ := hno
    refine .inr (.inr (.inr ?_))
    simp only [runMainN, hf]
    cases e : invokeLoop n (Prog.ofModule m) {} f (mainArgs f) {} with
    | ok _ _ => rw [e] at ho; simp [Res.oof] at ho
    | err e' s => rw [e] at ho; cases e' <;> simp [Res.oof, Sig.isOof] at ho; rfl

end YanCore
