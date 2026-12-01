import YanCore.Ref
import YanCore.Safety

/-! T2, no observable aliasing (formal core, phase 2).

`YanCore.Sem` passes `inout` by copy-in, copy-out; `YanCore.Ref` passes a pointer into one store.
For a program whose calls obey the law of exclusivity, whose `become`s pass `inout` in place and
whose closures passed on capture by copy (`Fn.clean`), every run of the first is a run of the second with the same outcome and output:
no program can tell the two apart (`t2`). With T1, a well-typed module runs the same way under
both (`t2_typed`).

The proof is a simulation by rule induction over `YanCore.Sem`. A frame of the copy semantics
and the store of the reference semantics agree through the frame's renaming `ρ` (`Rel`): each
variable's value is the value at its location. A callee changes only its own frame's locations,
the caller's locations it was passed, and fresh ones (`Mono`, `CallRel`). -/

namespace YanCore.Ref

open M

set_option maxHeartbeats 400000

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

theorem Keyed.nul (hp : Good p) (h : Keyed z n) : p.nul z = false := by
  obtain ⟨m, y, rfl, -⟩ := h; exact nul_key hp

theorem rn_nul (h : p.nul x = true) : rn p ρ x = x := by simp [rn, h]
theorem rn_of (h : p.nul x = false) : rn p ρ x = ρ x := by simp [rn, h]

/-! ## Frames and the store -/

/-- Every location in the store belongs to a frame started before the next one. -/
def Clean (G : St) : Prop := ∀ z, (G.env[z]?).isSome → Keyed z G.next

theorem Clean.fresh (h : Clean G) (hm : G.next ≤ m) : G.env[key m y]? = none := by
  cases e : G.env[key m y]? with
  | none => rfl
  | some v =>
    obtain ⟨m', y', e', hm'⟩ := h (key m y) (by rw [e]; rfl)
    have := (key_inj e').1; omega

theorem Clean.nul (hp : Good p) (h : Clean G) (hz : p.nul z = true) : G.env[z]? = none := by
  cases e : G.env[z]? with
  | none => rfl
  | some v => have := (h z (by rw [e]; rfl)).nul hp; rw [hz] at this; cases this

/-- The renaming of a live frame: every variable to a location of a frame started before the
store's next one, distinct variables to distinct locations; no location of a later frame used. -/
structure Inv (p : Prog) (ρ : String → String) (G : St) : Prop where
  range : ∀ x, p.nul x = false → Keyed (ρ x) G.next
  inj : ∀ x y, p.nul x = false → p.nul y = false → ρ x = ρ y → x = y
  clean : Clean G

/-- A frame `st` of the copy semantics and the store `G`, seen through `ρ`. -/
structure Rel (p : Prog) (ρ : String → String) (st G : St) : Prop where
  out : st.out = G.out
  env : ∀ x, st.env[x]? = G.env[rn p ρ x]?
  nonul : ∀ x, p.nul x = true → st.env[x]? = none
  inv : Inv p ρ G

/-- The signals no rule catches. -/
def _root_.YanCore.Sig.weak : Sig → Bool
  | .panic _ | .unsupported _ | .outOfFuel => true
  | _ => false

/-- The same signal; what an unsupported construct says may differ, since it names variables. -/
def SigRel : Sig → Sig → Prop
  | .unsupported _, e' => ∃ w, e' = .unsupported w
  | e, e' => e' = e

/-- Results that agree: a value or signal and the state; after a panic or an unsupported
construct, which no rule catches, only the output. -/
def RRel (p : Prog) (ρ : String → String) : Res α → Res α → Prop
  | .ok a s, .ok b t => a = b ∧ Rel p ρ s t
  | .err e s, .err e' t => SigRel e e' ∧ (if e.weak then s.out = t.out else Rel p ρ s t)
  | _, _ => False

/-- The store only grows, and keeps every location of an older frame that `ρ` does not name. -/
structure Mono (p : Prog) (ρ : String → String) (G G' : St) : Prop where
  next : G.next ≤ G'.next
  grow : ∀ z : String, (G.env[z]?).isSome → (G'.env[z]?).isSome
  keep : ∀ z : String, Keyed z G.next → (∀ x, p.nul x = false → z ≠ ρ x) → G'.env[z]? = G.env[z]?

def _root_.YanCore.Res.strong : Res α → Prop
  | .ok .. => True
  | .err e _ => e.weak = false

/-- `r'`, from store `G`, simulates `r`. -/
def Sim (p : Prog) (ρ : String → String) (G : St) (r r' : Res α) : Prop :=
  RRel p ρ r r' ∧ (r.strong → Mono p ρ G r'.st)

theorem Mono.refl : Mono p ρ G G := ⟨Nat.le_refl _, fun _ h => h, fun _ _ _ => rfl⟩

theorem Mono.trans (h1 : Mono p ρ G G') (h2 : Mono p ρ G' G'') : Mono p ρ G G'' :=
  ⟨Nat.le_trans h1.next h2.next, fun z h => h2.grow z (h1.grow z h),
   fun z hz hr => by rw [h2.keep z (hz.mono h1.next) hr, h1.keep z hz hr]⟩

theorem Mono.of_env (he : G'.env = G.env) (hn : G'.next = G.next) : Mono p ρ G G' :=
  ⟨by rw [hn]; exact Nat.le_refl _, fun z h => by rw [he]; exact h, fun z _ _ => by rw [he]⟩

theorem Mono.insert (h : Inv p ρ G) (hx : p.nul x = false) :
    Mono p ρ G { G with env := G.env.insert (ρ x) v } :=
  ⟨Nat.le_refl _, fun z hz => by rw [getElem?_insert_env]; split <;> simp_all,
   fun z _ hr => by rw [getElem?_insert_env, if_neg (fun e => hr x hx e.symm)]⟩

theorem Inv.ne_nul (hp : Good p) (h : Inv p ρ G) (hx : p.nul x = false) (hz : p.nul z = true) :
    ρ x ≠ z := fun e => by
  have := (h.range x hx).nul hp; rw [e, hz] at this; cases this

theorem Inv.ne_fresh (h : Inv p ρ G) (hx : p.nul x = false) (hm : G.next ≤ m) : ρ x ≠ key m y :=
  fun e => by
    obtain ⟨m', y', e', hm'⟩ := h.range x hx
    rw [e] at e'; have := (key_inj e').1; omega

theorem Inv.fresh (h : Inv p ρ G) (hm : G.next ≤ m) : G.env[key m y]? = none := h.clean.fresh hm

theorem Inv.nnul (hp : Good p) (h : Inv p ρ G) (hx : p.nul x = false) : p.nul (ρ x) = false :=
  (h.range x hx).nul hp

theorem Clean.insert (h : Clean G) (hz : Keyed z G.next) : Clean { G with env := G.env.insert z v } :=
  fun y hy => by
    rw [getElem?_insert_env] at hy
    by_cases e : z = y
    · subst e; exact hz
    · rw [if_neg e] at hy; exact h y hy

theorem Inv.insert (h : Inv p ρ G) (hx : p.nul x = false) :
    Inv p ρ { G with env := G.env.insert (ρ x) v } :=
  ⟨h.range, h.inj, h.clean.insert (h.range x hx)⟩

theorem Rel.insert (hp : Good p) (h : Rel p ρ st G) (hx : p.nul x = false) (v : Value) :
    Rel p ρ { st with env := st.env.insert x v } { G with env := G.env.insert (ρ x) v } where
  out := h.out
  env z := by
    simp only [getElem?_insert_env]
    by_cases hxz : x = z
    · subst hxz; simp [rn_of hx]
    · rw [if_neg hxz]
      cases hz : p.nul z
      · have := h.env z
        rw [rn_of hz] at this ⊢
        rw [if_neg (fun e => hxz (h.inv.inj x z hx hz e))]; exact this
      · have := h.env z
        rw [rn_nul hz] at this ⊢
        rw [if_neg (h.inv.ne_nul hp hx hz)]; exact this
  nonul z hz := by
    rw [getElem?_insert_env, if_neg (fun e => by rw [e, hz] at hx; cases hx)]
    exact h.nonul z hz
  inv := h.inv.insert hx

def renB (p : Prog) (ρ : String → String) (bs : List (String × Value)) : List (String × Value) :=
  bs.map fun b => (rn p ρ b.1, b.2)

theorem Rel.bindEnv (hp : Good p) : ∀ (bs : List (String × Value)) {s t : St}, (∀ b ∈ bs, p.nul b.1 = false) →
    Rel p ρ s t → Rel p ρ (bindSt bs s) (bindSt (renB p ρ bs) t)
  | [], _, _, _, h => h
  | (x, v) :: bs, st, G, hb, h => by
    have hx : p.nul x = false := hb (x, v) (by simp)
    have h1 := h.insert hp hx v
    have := Rel.bindEnv hp bs (fun b hb' => hb b (by simp [hb'])) h1
    simpa [bindSt, YanCore.bindEnv, renB, rn_of hx] using this

theorem Mono.bindEnv : ∀ (bs : List (String × Value)) {t : St}, Inv p ρ t → (∀ b ∈ bs, p.nul b.1 = false) →
    Mono p ρ t (bindSt (renB p ρ bs) t)
  | [], _, _, _ => Mono.refl
  | (x, v) :: bs, G, h, hb => by
    have hx : p.nul x = false := hb (x, v) (by simp)
    have h1 : Mono p ρ G { G with env := G.env.insert (ρ x) v } := Mono.insert h hx
    have hi : Inv p ρ { G with env := G.env.insert (ρ x) v } := h.insert hx
    have h2 := Mono.bindEnv bs hi (fun b hb' => hb b (by simp [hb']))
    have := h1.trans h2
    simpa [bindSt, YanCore.bindEnv, renB, rn_of hx] using this

/-! ## Steps that only read the state -/

/-- Both sides read the state and leave it as it was: the same value, or an unsupported
construct. -/
def RO (r r' : Res α) (st G : St) : Prop :=
  (∃ v, r = .ok v st ∧ r' = .ok v G) ∨
    (∃ w w', r = .err (.unsupported w) st ∧ r' = .err (.unsupported w') G)

theorem RO.sim (h : RO r r' st G) (hr : Rel p ρ st G) : Sim p ρ G r r' := by
  rcases h with ⟨v, rfl, rfl⟩ | ⟨w, w', rfl, rfl⟩
  · exact ⟨⟨rfl, hr⟩, fun _ => Mono.refl⟩
  · exact ⟨⟨⟨w', rfl⟩, by simp [Sig.weak, hr.out]⟩, fun h => by simp [Res.strong, Sig.weak] at h⟩

theorem RO.bind {m m' : M α} {k k' : α → M β}
    (h : RO (m st) (m' G) st G) (hk : ∀ v, RO (k v st) (k' v G) st G) :
    RO ((m >>= k) st) ((m' >>= k') G) st G := by
  rcases h with ⟨v, h1, h2⟩ | ⟨w, w', h1, h2⟩
  · simp only [bind_apply, h1, h2]; exact hk v
  · simp only [bind_apply, h1, h2]; exact .inr ⟨w, w', rfl, rfl⟩

theorem RO.pure (a : α) : RO ((pure a : M α) st) ((pure a : M α) G) st G := .inl ⟨a, rfl, rfl⟩

theorem RO.unsupported : RO ((unsupported w : M α) st) ((unsupported w' : M α) G) st G :=
  .inr ⟨w, w', rfl, rfl⟩

theorem atomValue_ren (hp : Good p) (h : Rel p ρ st G) (a : Atom) :
    RO (atomValue p a st) (atomValue p (Atom.ren p ρ a) G) st G := by
  cases a with
  | lit l => exact .inl ⟨_, rfl, rfl⟩
  | var x =>
    simp only [Atom.ren, atomValue, bind_apply]
    rw [h.env x]
    cases hg : G.env[rn p ρ x]? with
    | some v => exact .inl ⟨v, rfl, rfl⟩
    | none =>
      simp only
      cases hx : p.nul x
      · have hn : (p.shapes[x]? == some []) = false := hx
        have hn' : (p.shapes[rn p ρ x]? == some []) = false := by
          rw [rn_of hx]; exact (h.inv.range x hx).nul hp
        rw [hn, hn']; exact .inr ⟨_, _, rfl, rfl⟩
      · have hn : (p.shapes[x]? == some []) = true := hx
        rw [rn_nul hx, hn]; exact .inl ⟨_, rfl, rfl⟩

theorem getVar_ren (h : Rel p ρ st G) (x : String) :
    RO (getVar x st) (getVar (rn p ρ x) G) st G := by
  simp only [getVar, bind_apply]
  rw [h.env x]
  cases G.env[rn p ρ x]? with
  | some v => exact .inl ⟨v, rfl, rfl⟩
  | none => exact .inr ⟨_, _, rfl, rfl⟩

theorem mapM_loop_ro {as : List α} {f f' : α → M β} (hf : ∀ a ∈ as, RO (f a st) (f' a G) st G) :
    ∀ (acc : List β), RO (List.mapM.loop f as acc st) (List.mapM.loop f' as acc G) st G := by
  induction as with
  | nil => intro acc; exact .inl ⟨_, rfl, rfl⟩
  | cons a as ih =>
    intro acc
    show RO ((f a >>= fun b => List.mapM.loop f as (b :: acc)) st)
      ((f' a >>= fun b => List.mapM.loop f' as (b :: acc)) G) st G
    exact RO.bind (hf a (by simp)) fun v => ih (fun b hb => hf b (by simp [hb])) _

theorem mapM_ro {as : List α} {f f' : α → M β} (hf : ∀ a ∈ as, RO (f a st) (f' a G) st G) :
    RO (as.mapM f st) (as.mapM f' G) st G := mapM_loop_ro hf []

theorem mapM_loop_map {g : β → M γ} {h : α → β} : ∀ (as : List α) (acc : List γ),
    List.mapM.loop g (as.map h) acc = List.mapM.loop (g ∘ h) as acc
  | [], _ => rfl
  | a :: as, acc => by
    simp only [List.map, List.mapM.loop, Function.comp]
    congr; funext b; exact mapM_loop_map as _

theorem mapM_map {g : β → M γ} {h : α → β} (as : List α) : (as.map h).mapM g = as.mapM (g ∘ h) :=
  mapM_loop_map as []

theorem closValue_ren (h : Rel p ρ st G) (f : String) (caps : List (Conv × String)) :
    RO (closValue f caps st) (closValue f (caps.map fun (k, x) => (k, rn p ρ x)) G) st G := by
  simp only [closValue, mapM_map]
  exact RO.bind (mapM_ro fun c _ => by obtain ⟨k, x⟩ := c; exact getVar_ren h x) fun _ => RO.pure _

theorem evalArgs_ren (hp : Good p) (h : Rel p ρ st G) (args : List Arg) :
    RO (evalArgs p args st) (evalArgs p (args.map (Arg.ren p ρ)) G) st G := by
  simp only [evalArgs, mapM_map]
  refine mapM_ro fun a _ => ?_
  cases a with
  | val k a => exact atomValue_ren hp h a
  | cap n => exact getVar_ren h n
  | clos f caps => exact closValue_ren h f caps

theorem readPath_ren : ∀ (path : List Step) (v : Value), readPath v (path.map (Step.ren p ρ)) = readPath v path
  | [], _ => rfl
  | .field f :: rest, v => by
    cases v <;> simp only [List.map, Step.ren, readPath]
    rename_i n fs
    cases fs.lookup f <;> simp only [readPath_ren rest]
  | .index a :: rest, v => by cases v <;> rfl

theorem writePath_ren : ∀ (path : List Step) (old new : Value),
    writePath old (path.map (Step.ren p ρ)) new = writePath old path new
  | [], _, _ => rfl
  | .field f :: rest, old, new => by
    cases old <;> simp only [List.map, Step.ren, writePath]
    rename_i n fs
    cases fs.lookup f <;> simp only [writePath_ren rest]
  | .index a :: rest, old, new => by cases old <;> rfl

theorem readPath_ro : ∀ (path : List Step) (v : Value), RO (readPath v path st) (readPath v path G) st G
  | [], v => .inl ⟨v, by simp [readPath], by simp [readPath]⟩
  | .field f :: rest, v => by
    cases v <;> try exact .inr ⟨_, _, rfl, rfl⟩
    rename_i n fs
    simp only [readPath]
    cases fs.lookup f
    · exact .inr ⟨_, _, rfl, rfl⟩
    · exact readPath_ro rest _
  | .index a :: rest, v => by cases v <;> exact .inr ⟨_, _, rfl, rfl⟩

theorem asBool_ro (v : Value) : RO (asBool v st) (asBool v G) st G := by
  cases v <;> first | exact .inl ⟨_, rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl⟩

theorem simpleRhs_ren (hp : Good p) (h : Rel p ρ st G) (rhs : Rhs) (hc : rhs.calls = false) :
    RO (simpleRhs p rhs st) (simpleRhs p (Rhs.ren p ρ rhs) G) st G := by
  cases rhs with
  | atom a => exact atomValue_ren hp h a
  | call _ | prop _ | try_ _ => cases hc
  | ctor n fs =>
    simp only [simpleRhs, Rhs.ren, mapM_map]
    refine RO.bind (mapM_ro fun a _ => ?_) fun _ => RO.pure _
    exact RO.bind (atomValue_ren hp h a.2) fun _ => RO.pure _
  | tuple xs =>
    simp only [simpleRhs, Rhs.ren, mapM_map]
    exact RO.bind (mapM_ro fun a _ => atomValue_ren hp h a) fun _ => RO.pure _
  | proj pl | copy pl | move pl =>
    simp only [simpleRhs, Rhs.ren, Place.ren, readPath_ren]
    exact RO.bind (getVar_ren h pl.root) fun v => readPath_ro pl.path v
  | closure f caps => exact closValue_ren h f caps

theorem writePath_ro : ∀ (path : List Step) (old new : Value),
    RO (writePath old path new st) (writePath old path new G) st G
  | [], _, new => .inl ⟨new, by simp [writePath], by simp [writePath]⟩
  | .field f :: rest, old, new => by
    cases old <;> try exact .inr ⟨_, _, rfl, rfl⟩
    rename_i n fs
    simp only [writePath]
    cases fs.lookup f
    · exact .inr ⟨_, _, rfl, rfl⟩
    · exact RO.bind (writePath_ro rest _ _) fun _ => RO.pure _
  | .index a :: rest, old, new => by cases old <;> exact .inr ⟨_, _, rfl, rfl⟩

theorem getVar_some (h : getVar x st = .ok v s) : st.env[x]? = some v ∧ s = st := by
  unfold getVar at h
  simp only [bind_apply, get_apply] at h
  revert h; cases st.env[x]? <;> simp [pure_apply, throw_apply]
  intro h1 h2; exact ⟨h1, h2.symm⟩

/-! ## Simulation of results -/

theorem SigRel.eq (h : SigRel e e') (hu : ∀ w, e ≠ .unsupported w) : e' = e := by
  cases e <;> simp_all [SigRel]

theorem Sim.weakErr (he : e.weak = true) (hs : SigRel e e') (ho : s.out = t.out) :
    Sim p ρ G (.err e s : Res α) (.err e' t) :=
  ⟨⟨hs, by simp [he, ho]⟩, fun h => by simp [Res.strong, he] at h⟩

theorem Sim.panic (ho : s.out = t.out) : Sim p ρ G (.err (.panic k) s : Res α) (.err (.panic k) t) :=
  Sim.weakErr rfl rfl ho

theorem Sim.ok (h : Rel p ρ s t) (hm : Mono p ρ G t) : Sim p ρ G (.ok a s : Res α) (.ok a t) :=
  ⟨⟨rfl, h⟩, fun _ => hm⟩

theorem Sim.strongErr (h : Rel p ρ s t) (hm : Mono p ρ G t) (hw : e.weak = false) :
    Sim p ρ G (.err e s : Res α) (.err e t) :=
  ⟨⟨by cases e <;> simp_all [SigRel, Sig.weak], by simp [hw, h]⟩, fun _ => hm⟩

/-- Same signal, same state shape: one lemma for both kinds of error. -/
theorem Sim.err (h : Rel p ρ s t) (hm : Mono p ρ G t) : Sim p ρ G (.err e s : Res α) (.err e t) := by
  cases hw : e.weak
  · exact Sim.strongErr h hm hw
  · exact Sim.weakErr hw (by cases e <;> simp_all [SigRel, Sig.weak]) h.out

theorem RRel.out (h : RRel p ρ r r') : r.st.out = r'.st.out := by
  cases r <;> cases r' <;> simp only [RRel] at h
  · exact h.2.out
  · rename_i e s e' t
    by_cases he : e.weak = true
    · rw [if_pos he] at h; exact h.2
    · rw [if_neg he] at h; exact h.2.out

/-- The simulation after `r` and `r'` continues with `k` and `k'`. -/
theorem Sim.andThen {r : Res α} {r' : Res α} {k k' : α → M β} (h : Sim p ρ G r r')
    (hk : ∀ a s t, Rel p ρ s t → Mono p ρ G t → Sim p ρ t (k a s) (k' a t)) :
    Sim p ρ G (r.andThen k) (r'.andThen k') := by
  obtain ⟨h1, h2⟩ := h
  cases r <;> cases r' <;> simp only [RRel] at h1
  · rename_i a s b t
    obtain ⟨rfl, hr⟩ := h1
    have hm := h2 trivial
    obtain ⟨g1, g2⟩ := hk a s t hr hm
    exact ⟨g1, fun hs => hm.trans (g2 hs)⟩
  · exact ⟨h1, h2⟩

theorem Sim.bindRO {m m' : M α} {k k' : α → M β} (hr : Rel p ρ st G) (h : RO (m st) (m' G) st G)
    (hk : ∀ v, m st = .ok v st → Sim p ρ G (k v st) (k' v G)) :
    Sim p ρ G ((m >>= k) st) ((m' >>= k') G) := by
  rcases h with ⟨v, h1, h2⟩ | ⟨w, w', h1, h2⟩
  · simp only [bind_apply, h1, h2]; exact hk v h1
  · simp only [bind_apply, h1, h2]; exact Sim.weakErr rfl ⟨w', rfl⟩ hr.out

theorem Sim.mono (h : Sim p ρ G r r') (hm : Mono p ρ G0 G) : Sim p ρ G0 r r' :=
  ⟨h.1, fun hs => hm.trans (h.2 hs)⟩

/-! ## Patterns -/

theorem renB_append (a b : List (String × Value)) : renB p ρ (a ++ b) = renB p ρ a ++ renB p ρ b :=
  List.map_append

theorem renItems_length : ∀ (qs : List Pat), (Pat.renItems p ρ qs).length = qs.length
  | [] => rfl
  | _ :: qs => by simp [Pat.renItems, renItems_length qs]

section
variable (hρ : ∀ x, p.nul x = false → p.nul (ρ x) = false)
include hρ

mutual
theorem matchPat_ren : ∀ (q : Pat) (v : Value), matchPat p (Pat.ren p ρ q) v = (matchPat p q v).map (renB p ρ)
  | .wild, _ => rfl
  | .lit l, v => by simp only [Pat.ren, matchPat]; split <;> rfl
  | .bind x, v => by
    cases hx : p.nul x
    · have h1 : (p.shapes[x]? == some []) = false := hx
      have h2 : (p.shapes[rn p ρ x]? == some []) = false := by rw [rn_of hx]; exact hρ x hx
      simp only [Pat.ren, matchPat, h1, h2]; simp [renB, rn_of hx]
    · have h1 : (p.shapes[x]? == some []) = true := hx
      simp only [Pat.ren, rn_nul hx, matchPat, h1, ↓reduceIte]
      cases v <;> (try split) <;> simp [renB]
  | .ctor n fs r, v => by
    cases v <;> simp only [Pat.ren, matchPat, Option.map]
    split
    · rfl
    · exact matchFields_ren fs _
  | .tuple qs, v => by
    cases v <;> simp only [Pat.ren, matchPat, Option.map]
    rename_i vs
    have hl : (Pat.renItems p ρ qs).length = qs.length := renItems_length qs
    rw [hl]
    split
    · rfl
    · exact matchItems_ren qs vs
  | .alt a b, v => by
    simp only [Pat.ren, matchPat]
    rw [matchPat_ren a v, matchPat_ren b v]
    cases matchPat p a v <;> rfl

theorem matchFields_ren : ∀ (fs : List (String × Pat)) (vs : List (String × Value)),
    matchFields p (Pat.renFields p ρ fs) vs = (matchFields p fs vs).map (renB p ρ)
  | [], _ => rfl
  | (f, q) :: rest, vs => by
    simp only [Pat.renFields, matchFields]
    rw [matchFields_ren rest vs]
    cases vs.lookup f with
    | none => rfl
    | some v =>
      have e := matchPat_ren q v
      cases h1 : matchPat p q v <;> cases h2 : matchFields p rest vs <;>
        simp [e, h1, h2, renB_append]

theorem matchItems_ren : ∀ (qs : List Pat) (vs : List Value),
    matchItems p (Pat.renItems p ρ qs) vs = (matchItems p qs vs).map (renB p ρ)
  | [], vs => by cases vs <;> rfl
  | q :: qs, [] => rfl
  | q :: qs, v :: vs => by
    simp only [Pat.renItems, matchItems]
    rw [matchPat_ren q v, matchItems_ren qs vs]
    cases matchPat p q v <;> cases matchItems p qs vs <;> simp [renB_append]
end

end

mutual
theorem matchPat_nonul : ∀ (q : Pat) (v : Value) (bs : List (String × Value)),
    matchPat p q v = some bs → ∀ b ∈ bs, p.nul b.1 = false
  | .wild, _, _, h => by simp [matchPat] at h; subst h; simp
  | .lit l, v, _, h => by simp only [matchPat] at h; split at h <;> simp_all
  | .bind x, v, bs, h => by
    simp only [matchPat] at h
    cases hx : p.nul x
    · have h1 : (p.shapes[x]? == some []) = false := hx
      rw [h1] at h; simp at h; subst h; simpa using hx
    · have h1 : (p.shapes[x]? == some []) = true := hx
      rw [h1] at h
      cases v <;> simp at h
      obtain ⟨_, rfl⟩ := h; simp
  | .ctor n fs r, v, bs, h => by
    cases v with
    | data m vs =>
      simp only [matchPat] at h; revert h; split <;> intro h
      · cases h
      · exact matchFields_nonul fs _ bs h
    | _ => simp [matchPat] at h
  | .tuple qs, v, bs, h => by
    cases v with
    | tuple vs =>
      simp only [matchPat] at h; revert h; split <;> intro h
      · cases h
      · exact matchItems_nonul qs _ bs h
    | _ => simp [matchPat] at h
  | .alt a b, v, bs, h => by
    simp only [matchPat] at h
    cases ha : matchPat p a v with
    | some x => rw [ha] at h; cases h; exact matchPat_nonul a v _ ha
    | none => rw [ha] at h; exact matchPat_nonul b v bs h

theorem matchFields_nonul : ∀ (fs : List (String × Pat)) (vs : List (String × Value)) (bs : List (String × Value)),
    matchFields p fs vs = some bs → ∀ b ∈ bs, p.nul b.1 = false
  | [], _, _, h => by simp [matchFields] at h; subst h; simp
  | (f, q) :: rest, vs, bs, h => by
    simp only [matchFields] at h
    cases hl : vs.lookup f with
    | none => rw [hl] at h; cases h
    | some v =>
      cases h1 : matchPat p q v with
      | none => simp [hl, h1] at h
      | some a =>
        cases h2 : matchFields p rest vs with
        | none => simp [hl, h2] at h
        | some c =>
          simp [hl, h1, h2] at h; subst h
          intro b hb
          rcases List.mem_append.1 hb with hb | hb
          · exact matchPat_nonul q v a h1 b hb
          · exact matchFields_nonul rest vs c h2 b hb

theorem matchItems_nonul : ∀ (qs : List Pat) (vs : List Value) (bs : List (String × Value)),
    matchItems p qs vs = some bs → ∀ b ∈ bs, p.nul b.1 = false
  | [], vs, bs, h => by cases vs <;> (simp [matchItems] at h; subst h; simp)
  | q :: qs, [], bs, h => by simp [matchItems] at h; subst h; simp
  | q :: qs, v :: vs, bs, h => by
    simp only [matchItems] at h
    cases h1 : matchPat p q v with
    | none => simp [h1] at h
    | some a =>
      cases h2 : matchItems p qs vs with
      | none => simp [h1, h2] at h
      | some c =>
        simp [h1, h2] at h; subst h
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact matchPat_nonul q v a h1 b hb
        · exact matchItems_nonul qs vs c h2 b hb
end

/-! ## Built-ins: they touch only the output -/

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

theorem intrinsic_outOnly (h : intrinsic name vs = some act) : OutOnly act := by
  unfold intrinsic at h
  dsimp only at h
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

theorem Rel.withOut (h : Rel p ρ st G) (o : Array String) :
    Rel p ρ { st with out := o } { G with out := o } :=
  ⟨rfl, h.env, h.nonul, ⟨h.inv.range, h.inv.inj, h.inv.clean⟩⟩

theorem OutOnly.sim {m : M α} (hm : OutOnly m) (h : Rel p ρ st G) : Sim p ρ G (m st) (m G) := by
  rcases hm st G h.out with ⟨a, o, h1, h2⟩ | ⟨e, o, he, h1, h2⟩ <;> rw [h1, h2]
  · exact Sim.ok (h.withOut o) (Mono.of_env rfl rfl)
  · exact Sim.err (h.withOut o) (Mono.of_env rfl rfl)

theorem OutOnly.noBec {m : M α} (hm : OutOnly m) (st : St) : ∀ g a s, m st ≠ .err (.become g a) s := by
  intro g a s e
  rcases hm st st rfl with ⟨a, o, h1, -⟩ | ⟨e', o, he, h1, -⟩ <;> rw [h1] at e <;> cases e
  simp [Sig.weak] at he

/-! ## Plain statements -/

theorem letTail_sim (hp : Good p) (h : Rel p ρ st G) (pat : Pat) (v : Value) :
    Sim p ρ G (letTail p pat v st) (letTail p (Pat.ren p ρ pat) v G) := by
  unfold letTail
  rw [matchPat_ren (fun x hx => h.inv.nnul hp hx) pat v]
  cases hm : matchPat p pat v with
  | none => exact Sim.panic h.out
  | some bs =>
    have hb := matchPat_nonul pat v bs hm
    show Sim p ρ G (.ok () (bindSt bs st)) (.ok () (bindSt (renB p ρ bs) G))
    exact Sim.ok (h.bindEnv hp bs hb) (Mono.bindEnv bs h.inv hb)

theorem assignTail_sim (hp : Good p) (h : Rel p ρ st G) (pl : Place) (v : Value) :
    Sim p ρ G (assignTail pl v st) (assignTail (Place.ren p ρ pl) v G) := by
  unfold assignTail
  simp only [Place.ren, writePath_ren]
  refine Sim.bindRO h (getVar_ren h pl.root) fun old hold => ?_
  refine Sim.bindRO h (writePath_ro pl.path old v) fun v' _ => ?_
  cases hx : p.nul pl.root
  · rw [rn_of hx]
    exact Sim.ok (h.insert hp hx v') (Mono.insert h.inv hx)
  · have := (getVar_some hold).1; rw [h.nonul _ hx] at this; cases this

theorem assertTail_sim (h : Rel p ρ st G) (v : Value) :
    Sim p ρ G (assertTail v st) (assertTail v G) := by
  unfold assertTail
  refine Sim.bindRO h (asBool_ro v) fun b _ => ?_
  cases b
  · exact Sim.panic h.out
  · exact Sim.ok h Mono.refl

theorem unit_sim (h : Rel p ρ st G) : Sim p ρ G ((fun _ => (pure () : M Unit)) a st) ((fun _ => (pure () : M Unit)) a G) :=
  Sim.ok h Mono.refl

theorem SigRel.refl_of (hu : ∀ w, e ≠ .unsupported w) : SigRel e e := by
  cases e <;> simp_all [SigRel]

theorem loopStep_sim (h : Sim p ρ G r r') (l : String) : Sim p ρ G (loopStep l r) (loopStep l r') := by
  obtain ⟨h1, h2⟩ := h
  cases r with
  | ok a s =>
    cases r' with
    | ok b t => exact Sim.ok h1.2 (h2 trivial)
    | err => simp [RRel] at h1
  | err e s =>
    cases r' with
    | ok => simp [RRel] at h1
    | err e' t =>
      obtain ⟨hs, hr⟩ := h1
      simp only [loopStep]
      cases e with
      | brk l' =>
        cases hs; simp only [Sig.weak, if_neg (by simp : ¬(false = true))] at hr
        have hm := h2 rfl
        simp only [loopHandler]; split
        · exact Sim.ok hr hm
        · exact Sim.err hr hm
      | cont l' =>
        cases hs; simp only [Sig.weak, if_neg (by simp : ¬(false = true))] at hr
        have hm := h2 rfl
        simp only [loopHandler]; split
        · exact Sim.ok hr hm
        · exact Sim.err hr hm
      | unsupported w =>
        obtain ⟨w', rfl⟩ := hs
        exact ⟨⟨⟨w', rfl⟩, by simpa [Sig.weak] using hr⟩, fun h => by simp [Res.strong, Sig.weak, loopHandler] at h⟩
      | _ =>
        cases hs
        exact ⟨⟨SigRel.refl_of (by simp), hr⟩, h2⟩

theorem try_sim (h : Sim p ρ G r r') :
    Sim p ρ G ((r.map tryOk).catch tryHandler) ((r'.map tryOk).catch tryHandler) := by
  obtain ⟨h1, h2⟩ := h
  cases r with
  | ok a s =>
    cases r' with
    | ok b t => obtain ⟨rfl, hr⟩ := h1; exact Sim.ok hr (h2 trivial)
    | err => simp [RRel] at h1
  | err e s =>
    cases r' with
    | ok => simp [RRel] at h1
    | err e' t =>
      obtain ⟨hs, hr⟩ := h1
      simp only [Res.map, Res.catch]
      cases e with
      | fail v =>
        cases hs; simp only [Sig.weak, if_neg (by simp : ¬(false = true))] at hr
        exact Sim.ok hr (h2 rfl)
      | unsupported w =>
        obtain ⟨w', rfl⟩ := hs
        exact ⟨⟨⟨w', rfl⟩, by simpa [Sig.weak] using hr⟩, fun h => by simp [Res.strong, Sig.weak, tryHandler] at h⟩
      | _ =>
        cases hs
        exact ⟨⟨SigRel.refl_of (by simp), hr⟩, h2⟩

theorem Call.ren_callee {c : Call} (hv : c.viaVar = false) : (Call.ren p ρ c).callee = c.callee := by
  simp [Call.ren, hv]

theorem builtin_ren {c : Call} (hv : c.viaVar = false) : builtin (Call.ren p ρ c) vs = builtin c vs := by
  unfold builtin; rw [Call.ren_callee hv]

theorem simpleStmt_sim (hp : Good p) (h : Rel p ρ st G) (s : Stmt) (hc : s.compound = false) :
    Sim p ρ G (simpleStmt p s st) (simpleStmt p (Stmt.ren p ρ s) G) := by
  cases s with
  | let_ | assign | if_ | match_ | loop | par | assert | rhs => cases hc
  | break_ l v => exact Sim.err h Mono.refl
  | continue_ l => exact Sim.err h Mono.refl
  | jp k ps b => exact Sim.ok h Mono.refl
  | unreachable => exact Sim.panic h.out
  | jump k args =>
    simp only [simpleStmt, Stmt.ren, mapM_map]
    exact Sim.bindRO h (mapM_ro fun a _ => atomValue_ren hp h a) fun _ _ => Sim.err h Mono.refl
  | ret a =>
    simp only [simpleStmt, Stmt.ren]
    exact Sim.bindRO h (atomValue_ren hp h a) fun _ _ => Sim.err h Mono.refl
  | fail a =>
    simp only [simpleStmt, Stmt.ren]
    exact Sim.bindRO h (atomValue_ren hp h a) fun _ _ => Sim.err h Mono.refl
  | become c =>
    simp only [simpleStmt, Stmt.ren]
    have hb : becomeOk p (Call.ren p ρ c) = becomeOk p c := by
      cases hv : c.viaVar <;> simp [becomeOk, Call.ren, hv]
    rw [hb]
    split
    · rename_i hok
      have hv : c.viaVar = false := by simp only [becomeOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at hok; simpa using hok.1.1
      rw [Call.ren_callee hv]
      exact Sim.bindRO h (evalArgs_ren hp h c.args) fun _ _ => Sim.err h Mono.refl
    · exact Sim.weakErr rfl ⟨_, rfl⟩ h.out

/-! ## `become` in place -/

theorem mapM_loop_inv {f : α → M β} (hf : ∀ a b s, f a st = .ok b s → s = st) :
    ∀ (as : List α) (acc bs : List β) (s : St), List.mapM.loop f as acc st = .ok bs s →
      s = st ∧ ∃ cs, bs = acc.reverse ++ cs ∧ All2 (fun a b => f a st = .ok b st) as cs
  | [], acc, bs, s, h => by
    simp only [List.mapM.loop, pure_apply, Res.ok.injEq] at h
    exact ⟨h.2.symm, [], by simp [h.1], trivial⟩
  | a :: as, acc, bs, s, h => by
    change (f a >>= fun b => List.mapM.loop f as (b :: acc)) st = _ at h
    simp only [bind_apply] at h
    cases hb : f a st with
    | err e s' => rw [hb] at h; cases h
    | ok b s' =>
      rw [hb] at h
      have e := hf a b s' hb
      rw [e] at h hb
      obtain ⟨h1, cs, h2, h3⟩ := mapM_loop_inv hf as _ bs s h
      exact ⟨h1, b :: cs, by simp [h2], hb, h3⟩

theorem mapM_inv {f : α → M β} (hf : ∀ a b s, f a st = .ok b s → s = st) {as : List α}
    (h : as.mapM f st = .ok bs s) : s = st ∧ All2 (fun a b => f a st = .ok b st) as bs := by
  obtain ⟨h1, cs, h2, h3⟩ := mapM_loop_inv hf as [] bs s h
  simp at h2; subst h2; exact ⟨h1, h3⟩

/-- Every error of the action is an unsupported construct. -/
def UErr (m : M α) : Prop := ∀ st e s, m st = .err e s → ∃ w, e = .unsupported w

theorem mapM_loop_uerr {f : α → M β} (hf : ∀ a, UErr (f a)) :
    ∀ (as : List α) (acc : List β), UErr (List.mapM.loop f as acc)
  | [], acc, st, e, s, h => by simp [List.mapM.loop] at h
  | a :: as, acc, st, e, s, h => by
    change (f a >>= fun b => List.mapM.loop f as (b :: acc)) st = _ at h
    simp only [bind_apply] at h
    cases hb : f a st with
    | err e' s' => rw [hb] at h; cases h; exact hf a _ _ _ hb
    | ok b s' => rw [hb] at h; exact mapM_loop_uerr hf as _ _ _ _ h

theorem atomValue_cases (p : Prog) (a : Atom) (st : St) :
    (∃ v, atomValue p a st = .ok v st) ∨ ∃ w, atomValue p a st = .err (.unsupported w) st := by
  cases a with
  | lit => exact .inl ⟨_, rfl⟩
  | var x =>
    simp only [atomValue, bind_apply, get_apply]
    cases st.env[x]? with
    | some v => exact .inl ⟨v, rfl⟩
    | none =>
      simp only
      split
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩

theorem atomValue_st (h : atomValue p a st = .ok v s) : s = st := by
  rcases atomValue_cases p a st with ⟨w, e⟩ | ⟨w, e⟩ <;> rw [e] at h <;> cases h
  all_goals rfl

theorem atomValue_uerr : UErr (atomValue p a) := fun st e s h => by
  rcases atomValue_cases p a st with ⟨w, e'⟩ | ⟨w, e'⟩ <;> rw [e'] at h <;> cases h; exact ⟨w, rfl⟩

theorem getVar_uerr : UErr (getVar x) := fun st e s h => by
  unfold getVar at h; simp only [bind_apply, get_apply] at h
  revert h; cases st.env[x]? <;> simp
  intro h _; exact ⟨_, h.symm⟩

/-- The function `evalArgs` maps over the arguments. -/
def evArg (p : Prog) : Arg → M Value
  | .val _ a => atomValue p a
  | .cap n => getVar n
  | .clos f caps => closValue f caps

theorem closValue_st (h : closValue f caps st = .ok v s) : s = st := by
  unfold closValue at h
  simp only [bind_apply] at h
  cases hm : List.mapM (fun (c : Conv × String) => getVar c.2) caps st with
  | err => simp only [hm, Res.andThen] at h; cases h
  | ok vs s1 =>
    simp only [hm, Res.andThen, pure_apply, Res.ok.injEq] at h
    rw [← h.2]
    exact (mapM_inv (fun _ _ _ h => (getVar_some h).2) hm).1

theorem closValue_uerr : UErr (closValue f caps) := fun st e s h => by
  unfold closValue at h
  simp only [bind_apply] at h
  cases hm : List.mapM (fun (c : Conv × String) => getVar c.2) caps st with
  | ok => simp only [hm, Res.andThen, pure_apply] at h; cases h
  | err e' s' =>
    simp only [hm, Res.andThen, Res.err.injEq] at h
    rw [← h.1]
    exact mapM_loop_uerr (fun _ => getVar_uerr) caps [] _ _ _ hm

theorem evalArgs_eq (p : Prog) (args : List Arg) : evalArgs p args = args.mapM (evArg p) := by
  unfold evalArgs; congr

theorem evArg_st (h : evArg p a st = .ok v s) : s = st := by
  cases a with
  | val k a => exact atomValue_st h
  | cap n => exact (getVar_some h).2
  | clos f caps => exact closValue_st h

theorem evalArgs_inv (h : evalArgs p args st = .ok vs s) :
    s = st ∧ All2 (fun a v => evArg p a st = .ok v st) args vs := by
  rw [evalArgs_eq] at h
  exact mapM_inv (fun _ _ _ => evArg_st) h

theorem evalArgs_uerr : UErr (evalArgs p args) := by
  rw [evalArgs_eq]
  exact mapM_loop_uerr (fun a => by cases a with
    | val k a => exact atomValue_uerr
    | cap n => exact getVar_uerr
    | clos f caps => exact closValue_uerr) args []

theorem atoms_uerr : UErr (List.mapM (atomValue p) as) := mapM_loop_uerr (fun _ => atomValue_uerr) as []

/-- A `become` signal passes the frame's `inout` parameters `io` in place: each to an `inout`
parameter of the callee, with the parameter's current value. -/
def BecOk (p : Prog) (io : List (Option String)) (r : Res α) : Prop :=
  ∀ g gargs s, r = .err (.become g gargs) s → ∀ g', p.fns[g]? = some g' →
    io.length = gargs.length ∧
    All2 (fun (xa : Option String × Value) (q : Param) => ∀ y, xa.1 = some y →
      q.conv = .inout ∧ s.env[y]? = some xa.2) (io.zip gargs) g'.params

theorem BecOk.of_err {r : Res α} (h : ∀ g gargs s, r ≠ .err (.become g gargs) s) : BecOk p io r :=
  fun g gargs s e => (h g gargs s e).elim

theorem BecOk.uerr {m : M α} (hm : UErr m) {k : α → M β} (hk : ∀ a s, m st = .ok a s → BecOk p io (k a s)) :
    BecOk p io ((m >>= k) st) := by
  intro g gargs s e
  simp only [bind_apply] at e
  cases hr : m st with
  | ok a s' => rw [hr] at e; exact hk a s' hr g gargs s e
  | err e' s' => rw [hr] at e; cases e; obtain ⟨w, h⟩ := hm _ _ _ hr; cases h

theorem All2.imp {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {as : List α} {bs : List β}, All2 R as bs → All2 S as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h _ _ h1, All2.imp h h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem All2.of_zip {f : α → β → Bool} : ∀ {as : List α} {bs : List β}, as.length = bs.length →
    (as.zip bs).all (fun ab => f ab.1 ab.2) = true → All2 (fun a b => f a b = true) as bs
  | [], [], _, _ => trivial
  | a :: as, b :: bs, hl, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    exact ⟨h.1, All2.of_zip (by simpa using hl) h.2⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem Call.clean_fn {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) :
    c.args.all (Arg.clean p) = true ∧ exclusiveArgs c.args = true ∧ c.args.length = f.params.length ∧
      ((c.args.zip f.params).all fun (a, q) => a.convOk q) = true := by
  simp only [Call.clean, hv, hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2.1, hc.2.2⟩

theorem bec_all2 : ∀ (args : List Arg) (vs : List Value) (ps : List Param),
    All2 (fun a v => evArg p a st = .ok v st) args vs → args.all (Arg.clean p) = true →
    All2 (fun a q => a.convOk q = true) args ps →
    All2 (fun (xa : Option String × Value) (q : Param) => ∀ y, xa.1 = some y →
      q.conv = .inout ∧ st.env[y]? = some xa.2) ((args.map Arg.inoutVar?).zip vs) ps
  | [], [], [], _, _, _ => trivial
  | a :: args, v :: vs, q :: ps, ⟨ha, hs⟩, hc, ⟨hq, hqs⟩ => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    refine ⟨fun y hy => ?_, bec_all2 args vs ps hs hc.2 hqs⟩
    cases a with
    | cap n => cases hy
    | clos => cases hy
    | val k b =>
      have hy' : k = .inout ∧ b = .var y := by
        cases k <;> cases b <;> simp_all [Arg.inoutVar?]
      obtain ⟨rfl, rfl⟩ := hy'
      simp only [Arg.convOk, beq_iff_eq] at hq
      refine ⟨hq.symm, ?_⟩
      have hn : p.nul y = false := by simpa [Arg.clean] using hc.1
      simp only [evArg, atomValue, bind_apply, get_apply] at ha
      revert ha
      cases st.env[y]? with
      | some w => simp
      | none =>
        have : (p.shapes[y]? == some []) = false := hn
        simp only [this]; simp [unsupported]
  | [], [], _ :: _, _, _, h | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h => h.elim

theorem simpleStmt_bec (s : Stmt) (hc : Stmt.clean p io s = true) :
    BecOk p io (simpleStmt p s st) := by
  cases s with
  | become c =>
    simp only [simpleStmt]
    split
    · refine BecOk.uerr evalArgs_uerr fun vs s' he => ?_
      intro g gargs s e g' hg
      simp only [throw_apply, Res.err.injEq, Sig.become.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      obtain ⟨rfl, hall⟩ := evalArgs_inv he
      simp only [Stmt.clean, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      obtain ⟨⟨hv, hcl⟩, rfl⟩ := hc
      obtain ⟨hargs, -, hlen, hconv⟩ := Call.clean_fn hcl hv hg
      exact ⟨by simp [All2.length hall], bec_all2 _ _ _ hall hargs (All2.of_zip (f := Arg.convOk) hlen hconv)⟩
    · exact BecOk.of_err fun _ _ _ e => by cases e
  | break_ | continue_ | unreachable => exact BecOk.of_err fun _ _ _ e => by cases e
  | ret | fail => exact BecOk.uerr atomValue_uerr fun _ _ _ => BecOk.of_err fun _ _ _ e => by cases e
  | jump => exact BecOk.uerr atoms_uerr fun _ _ _ => BecOk.of_err fun _ _ _ e => by cases e
  | _ => exact BecOk.of_err fun _ _ _ e => by cases e

/-! ## Calls: the caller's side -/

/-- The callee's `inout` locations, by position: only for `inout` parameters, in older frames,
holding the arguments, and distinct. -/
structure TgtOk (f : Fn) (args : List Value) (tgt : List (Option String)) (G : St) : Prop where
  conv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt
  val : All2 (fun (a : Value) (t : Option String) => ∀ k, t = some k → Keyed k G.next ∧ G.env[k]? = some a)
    args tgt
  nodup : (tgt.filterMap id).Nodup

def OutsOk (outs : List (Option Value)) (tgt : List (Option String)) (G : St) : Prop :=
  All2 (fun o (t : Option String) => ∀ k, t = some k → ∃ w, o = some w ∧ G.env[k]? = some w) outs tgt

def FailOutsOk (outs : List Value) (tgt : List (Option String)) (G : St) : Prop :=
  All2 (fun o (t : Option String) => ∀ k, t = some k → G.env[k]? = some o) outs tgt

/-- What a call does to the store: it grows, and keeps every location of the caller's frames
but the targets. -/
structure Step (tgt : List (Option String)) (G G' : St) : Prop where
  next : G.next ≤ G'.next
  grow : ∀ z : String, (G.env[z]?).isSome → (G'.env[z]?).isSome
  keep : ∀ z : String, Keyed z G.next → some z ∉ tgt → G'.env[z]? = G.env[z]?
  clean : Clean G'

def failV (v : Value) (outs : List Value) : Value :=
  .data "__fail" [("value", v), ("outs", .tuple outs)]

/-- A call of the copy semantics (caller frame `saved`) and of the reference semantics (from
store `G`, `inout` locations `tgt`) end the same way. -/
def CallRel (saved : Env) (tgt : List (Option String)) (G : St) :
    Res (Value × List (Option Value)) → Res Value → Prop
  | .ok (v, outs) s, .ok v' G' =>
      v' = v ∧ s.env = saved ∧ s.out = G'.out ∧ OutsOk outs tgt G' ∧ Step tgt G G'
  | .err e s, .err e' G' => s.out = G'.out ∧
      if e.weak then SigRel e e' else
        ∃ v outs, e = .fail (failV v outs) ∧ e' = .fail v ∧ s.env = saved ∧
          FailOutsOk outs tgt G' ∧ Step tgt G G'
  | _, _ => False

theorem targets_ren (hp : Good p) : ∀ (ps : List Param) (args : List Arg),
    All2 (fun a q => a.convOk q = true) args ps → args.all (Arg.clean p) = true →
    (ps.zip (args.map (Arg.ren p ρ))).map (fun
      | ({ conv := .inout, .. }, .val _ (.var k)) => some k
      | _ => none) = args.map fun a => a.inoutVar?.map ρ
  | [], [], _, _ => rfl
  | q :: ps, a :: args, ⟨hq, hs⟩, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    simp only [List.map_cons, List.zip_cons_cons, targets_ren hp ps args hs hc.2, List.cons.injEq, and_true]
    obtain ⟨cv, nm, ty, cap⟩ := q
    cases a with
    | cap n => cases cv <;> rfl
    | clos => cases cv <;> rfl
    | val k b =>
      simp only [Arg.convOk, beq_iff_eq] at hq
      subst hq
      cases k <;> cases b <;> simp [Arg.ren, Atom.ren, Arg.inoutVar?]
      rename_i x
      have hn : p.nul x = false := by simpa [Arg.clean] using hc.1
      exact rn_of hn
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem targets_eq (hp : Good p) (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) :
    targets (Call.ren p ρ c) f = c.args.map fun a => a.inoutVar?.map ρ := by
  obtain ⟨hargs, -, hlen, hconv⟩ := Call.clean_fn hc hv hf
  exact targets_ren hp _ _ (All2.of_zip (f := Arg.convOk) hlen hconv) hargs

theorem All2.zip_map {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs →
    ∀ (g : α → γ), All2 (fun c b => ∃ a, c = g a ∧ R a b) (as.map g) bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩, g => ⟨⟨_, rfl, h1⟩, All2.zip_map h2 g⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem nodup_map_on {f : α → β} : ∀ {l : List α}, l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hf => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_on h.2 fun x hx y hy => hf x (by simp [hx]) y (by simp [hy])⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h.1 (by rw [← hf b (by simp [hb]) a (by simp) e]; exact hb)

theorem filterMap_inout (args : List Arg) :
    (args.map fun a => a.inoutVar?.map ρ).filterMap id = (args.filterMap Arg.inoutVar?).map ρ := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.filterMap_cons, ih]
    cases a.inoutVar? <;> rfl

theorem inoutVar_clean {args : List Arg} (hc : args.all (Arg.clean p) = true) (hx : x ∈ args.filterMap Arg.inoutVar?) :
    p.nul x = false := by
  obtain ⟨a, ha, hx⟩ := List.mem_filterMap.1 hx
  have := List.all_eq_true.1 hc a ha
  cases a with
  | cap => cases hx
  | clos => cases hx
  | val k b => cases k <;> cases b <;> simp_all [Arg.inoutVar?, Arg.clean]

theorem nodup_filterMap_map (hi : Inv p ρ G) (args : List Arg)
    (hc : args.all (Arg.clean p) = true) (hn : (args.filterMap Arg.inoutVar?).Nodup) :
    ((args.map fun a => a.inoutVar?.map ρ).filterMap id).Nodup := by
  rw [filterMap_inout]
  exact nodup_map_on hn fun x hx y hy e => hi.inj x y (inoutVar_clean hc hx) (inoutVar_clean hc hy) e

theorem inoutVar_eq {a : Arg} (h : a.inoutVar? = some x) : a = .val .inout (.var x) := by
  cases a with
  | cap => cases h
  | clos => cases h
  | val k b => cases k <;> cases b <;> simp_all [Arg.inoutVar?]

theorem evArg_var (hn : p.nul x = false) (h : evArg p (.val k (.var x)) st = .ok v st) :
    st.env[x]? = some v := by
  simp only [evArg, atomValue, bind_apply, get_apply] at h
  revert h
  cases st.env[x]? with
  | some w => simp
  | none =>
    have : (p.shapes[x]? == some []) = false := hn
    simp only [this]; simp [unsupported]

theorem tgt_conv : ∀ {args : List Arg} {ps : List Param}, All2 (fun a q => a.convOk q = true) args ps →
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) ps
      (args.map fun a => a.inoutVar?.map ρ)
  | [], [], _ => trivial
  | a :: args, q :: ps, ⟨h1, h2⟩ => by
    refine ⟨fun ht => ?_, tgt_conv h2⟩
    cases e : a.inoutVar? with
    | none => simp [e] at ht
    | some x =>
      rw [inoutVar_eq e] at h1
      simp only [Arg.convOk, beq_iff_eq] at h1
      exact h1.symm
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem tgt_val (hp : Good p) (h : Rel p ρ st G) : ∀ {args : List Arg} {vs : List Value},
    All2 (fun a v => evArg p a st = .ok v st) args vs → args.all (Arg.clean p) = true →
    All2 (fun (v : Value) (t : Option String) => ∀ k, t = some k → Keyed k G.next ∧ G.env[k]? = some v)
      vs (args.map fun a => a.inoutVar?.map ρ)
  | [], [], _, _ => trivial
  | a :: args, v :: vs, ⟨h1, h2⟩, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    refine ⟨fun k hk => ?_, tgt_val hp h h2 hc.2⟩
    cases e : a.inoutVar? with
    | none => simp [e] at hk
    | some x =>
      simp only [e, Option.map_some, Option.some.injEq] at hk
      subst hk
      have ha := inoutVar_eq e
      subst ha
      have hn : p.nul x = false := by simpa [Arg.clean] using hc.1
      refine ⟨h.inv.range x hn, ?_⟩
      rw [← rn_of (ρ := ρ) hn, ← h.env x]
      exact evArg_var hn h1
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem tgtOk_call {c : Call} {f : Fn} (hp : Good p) (h : Rel p ρ st G) (hc : c.clean p = true)
    (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) (he : evalArgs p c.args st = .ok vs st) :
    TgtOk f vs (c.args.map fun a => a.inoutVar?.map ρ) G := by
  obtain ⟨-, hall⟩ := evalArgs_inv he
  obtain ⟨hargs, hex, hlen, hconv⟩ := Call.clean_fn hc hv hf
  have hcv := All2.of_zip (f := Arg.convOk) hlen hconv
  refine ⟨?_, ?_, nodup_filterMap_map h.inv _ hargs ?_⟩
  · exact tgt_conv hcv
  · exact tgt_val hp h hall hargs
  · simp only [exclusiveArgs, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1

/-! ## Calls: writing back -/

def wbStep (e : Env) (ao : Arg × Option Value) : Env :=
  match ao.1.inoutVar?, ao.2 with
  | some x, some v => e.insert x v
  | _, _ => e

/-- A closure that captures by copy writes nothing back. -/
theorem writeCaps_copy : ∀ {caps : List (Conv × String)}, caps.all (·.1 != .inout) = true →
    ∀ (vs : List Value) (s : St), writeCaps caps vs s = .ok () s
  | [], _, _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | (k, x) :: caps, hc, v :: vs, s => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    have ih := writeCaps_copy hc.2 vs s
    unfold writeCaps at ih ⊢
    cases k with
    | inout => exact absurd rfl hc.1
    | _ => simpa [List.forM] using ih

theorem writeBack_eq : ∀ (args : List Arg) (outs : List (Option Value)) (s : St),
    args.all (Arg.clean p) = true →
    writeBack args outs s = .ok () { s with env := (args.zip outs).foldl wbStep s.env }
  | [], _, s, _ => rfl
  | _ :: _, [], s, _ => rfl
  | a :: args, o :: outs, s, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    unfold writeBack
    simp only [List.zip_cons_cons, List.forM_cons, bind_apply, List.foldl_cons]
    have ih := writeBack_eq args outs
    unfold writeBack at ih
    cases a with
    | cap n => exact ih s hc.2
    | clos g caps =>
      have hcap := writeCaps_copy (caps := caps) (by simpa [Arg.clean] using hc.1)
      cases o with
      | none => exact ih s hc.2
      | some v =>
        cases v <;> try exact ih s hc.2
        rename_i g' vs
        by_cases hg : g' = g
        · subst hg
          simp only [List.forM, beq_self_eq_true, ↓reduceIte, bind_apply, hcap, Res.andThen]
          exact ih s hc.2
        · have hg' : (g' == g) = false := by simpa using hg
          simp only [List.forM, hg', Bool.false_eq_true, ↓reduceIte, bind_apply, pure_apply]
          exact ih s hc.2
    | val k b =>
      cases k <;> cases b <;> try exact ih s hc.2
      cases o with
      | none => exact ih s hc.2
      | some v => exact ih _ hc.2

theorem writeCaps_st (caps : List (Conv × String)) (vs : List Value) (s : St) :
    ∃ s', writeCaps caps vs s = .ok () s' := by
  unfold writeCaps
  generalize caps.zip vs = L
  induction L generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons a L ih =>
    simp only [List.forM]
    split
    · simp [setVar]; exact ih _
    · simp; exact ih _

/-- A write-back always ends normally. -/
theorem writeBack_st : ∀ (args : List Arg) (outs : List (Option Value)) (s : St),
    ∃ s', writeBack args outs s = .ok () s'
  | [], _, s => ⟨s, rfl⟩
  | _ :: _, [], s => ⟨s, rfl⟩
  | a :: args, o :: outs, s => by
    have ih := writeBack_st args outs
    unfold writeBack at ih ⊢
    simp only [List.zip_cons_cons, List.forM]
    split
    · simp [setVar]; simpa using ih _
    · rename_i caps _ vs _
      split
      · obtain ⟨s1, e1⟩ := writeCaps_st caps vs s
        simp only [bind_apply, e1, Res.andThen]; simpa using ih _
      · simpa using ih _
    · simpa using ih _

theorem wb_get (V : String → Option Value) : ∀ (args : List Arg) (outs : List (Option Value)) (e : Env),
    All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ V x = some w) args outs →
    (args.filterMap Arg.inoutVar?).Nodup → ∀ y,
      ((args.zip outs).foldl wbStep e)[y]? = if y ∈ args.filterMap Arg.inoutVar? then V y else e[y]?
  | [], [], e, _, _, y => by simp
  | a :: args, o :: outs, e, ⟨h1, h2⟩, hn, y => by
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [wb_get V args outs _ h2 (by cases e : a.inoutVar? <;> simp_all [List.filterMap_cons]) y]
    cases e1 : a.inoutVar? with
    | none =>
      simp only [List.filterMap_cons, e1]
      split <;> simp [wbStep, e1]
    | some x =>
      obtain ⟨w, rfl, hw⟩ := h1 x e1
      simp only [List.filterMap_cons, e1, List.nodup_cons] at hn ⊢
      simp only [wbStep, e1, getElem?_insert_env, List.mem_cons]
      by_cases hy : y ∈ args.filterMap Arg.inoutVar?
      · simp [hy]
      · by_cases hxy : x = y
        · subst hxy; simp [hw]
        · simp [hy, hxy, Ne.symm hxy]
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

theorem mem_tgt {args : List Arg} (h : some z ∈ args.map fun a => a.inoutVar?.map ρ) :
    ∃ x ∈ args.filterMap Arg.inoutVar?, ρ x = z := by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 h
  cases e1 : a.inoutVar? with
  | none => simp [e1] at e
  | some x => simp [e1] at e; exact ⟨x, List.mem_filterMap.2 ⟨a, ha, e1⟩, e⟩

theorem wb_rel (hp : Good p) (h : Rel p ρ st G) {args : List Arg} (hargs : args.all (Arg.clean p) = true)
    (hnd : (args.filterMap Arg.inoutVar?).Nodup) (hstep : Step (args.map fun a => a.inoutVar?.map ρ) G G')
    (hw : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w) args outs)
    (s : St) (hs : s.env = st.env) (ho : s.out = G'.out) :
    Rel p ρ { s with env := (args.zip outs).foldl wbStep s.env } G' ∧ Mono p ρ G G' := by
  have hget := wb_get (fun x => G'.env[ρ x]?) args outs s.env hw hnd
  have hnt : ∀ y, p.nul y = false → y ∉ args.filterMap Arg.inoutVar? →
      some (ρ y) ∉ args.map fun a => a.inoutVar?.map ρ := fun y hy hn hm => by
    obtain ⟨x, hx, e⟩ := mem_tgt hm
    exact hn (by rw [h.inv.inj y x hy (inoutVar_clean hargs hx) e.symm]; exact hx)
  refine ⟨⟨ho, fun y => ?_, fun y hy => ?_, ⟨fun x hx => (h.inv.range x hx).mono hstep.next, h.inv.inj,
    hstep.clean⟩⟩, ⟨hstep.next, hstep.grow, fun z hz hr => hstep.keep z hz fun hm => ?_⟩⟩
  · rw [hget y]
    split
    · rename_i hy; rw [rn_of (inoutVar_clean hargs hy)]
    · rename_i hy
      rw [hs, h.env y]
      cases hn : p.nul y
      · rw [rn_of hn]; exact (hstep.keep _ (h.inv.range y hn) (hnt y hn hy)).symm
      · rw [rn_nul hn, hstep.clean.nul hp hn, ← rn_nul (ρ := ρ) hn, ← h.env y, h.nonul y hn]
  · have : y ∉ args.filterMap Arg.inoutVar? := fun hm => by rw [inoutVar_clean hargs hm] at hy; cases hy
    rw [hget y, if_neg this, hs]; exact h.nonul y hy
  · obtain ⟨x, hx, e⟩ := mem_tgt hm
    exact hr x (inoutVar_clean hargs hx) e.symm

theorem outs_wb {g : Arg → Option String} : ∀ {args : List Arg} {outs : List (Option Value)},
    All2 (fun o (t : Option String) => ∀ k, t = some k → ∃ w, o = some w ∧ G.env[k]? = some w) outs
      (args.map g) →
    All2 (fun a o => ∀ k, g a = some k → ∃ w, o = some w ∧ G.env[k]? = some w) args outs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1, outs_wb h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem failOuts_wb : ∀ {args : List Arg} {ps : List Param} {outs : List Value},
    All2 (fun a q => a.convOk q = true) args ps →
    All2 (fun o (t : Option String) => ∀ k, t = some k → G.env[k]? = some o) outs
      (args.map fun a => a.inoutVar?.map ρ) →
    All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G.env[ρ x]? = some w) args
      ((ps.zip outs).map fun (q, o) => if q.conv == .inout then some o else none)
  | [], [], [], _, _ => trivial
  | a :: args, q :: ps, o :: outs, ⟨c1, c2⟩, ⟨h1, h2⟩ => by
    refine ⟨fun x hx => ?_, failOuts_wb c2 h2⟩
    rw [inoutVar_eq hx] at c1
    simp only [Arg.convOk, beq_iff_eq] at c1
    simp only [← c1, beq_self_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
    exact h1 _ (by simp [hx])
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim

/-- The caller's side of a call to a function of the program: given callee runs that end the
same way, the write-back keeps the caller's frame related. -/
theorem call_sim (hp : Good p) (h : Rel p ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f)
    (hr : CallRel st.env (c.args.map fun a => a.inoutVar?.map ρ) G r r') :
    Sim p ρ G (r.catchThen (failHandler c f) (callRet c)) r' := by
  obtain ⟨hargs, hex, hlen, hconv⟩ := Call.clean_fn hc hv hf
  have hnd : (c.args.filterMap Arg.inoutVar?).Nodup := by
    simp only [exclusiveArgs, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1
  cases r with
  | ok a s =>
    obtain ⟨v, outs⟩ := a
    cases r' with
    | err => exact hr.elim
    | ok v' G' =>
      obtain ⟨rfl, hs, ho, hout, hstep⟩ := hr
      have hw : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w)
          c.args outs := All2.imp (fun a o hh x hx => hh (ρ x) (by simp [hx])) (outs_wb hout)
      obtain ⟨hrel, hm⟩ := wb_rel hp h hargs hnd hstep hw s hs ho
      simp only [Res.catchThen, callRet, bind_apply, writeBack_eq _ _ _ hargs, pure_apply]
      exact Sim.ok hrel hm
  | err e s =>
    cases r' with
    | ok => exact hr.elim
    | err e' G' =>
      obtain ⟨ho, hr⟩ := hr
      cases hw : e.weak
      · rw [if_neg (by simp [hw])] at hr
        obtain ⟨v, outs, rfl, rfl, hs, hout, hstep⟩ := hr
        have hw := failOuts_wb (All2.of_zip (f := Arg.convOk) hlen hconv) hout
        obtain ⟨hrel, hm⟩ := wb_rel hp h hargs hnd hstep hw s hs ho
        simp only [Res.catchThen, failV, failHandler, bind_apply, writeBack_eq _ _ _ hargs, throw_apply,
          Res.andThen]
        exact Sim.strongErr hrel hm rfl
      · rw [if_pos hw] at hr
        have : failHandler c f e s = .err e s := by
          cases e <;> simp_all [Sig.weak, failHandler]
        simp only [Res.catchThen, this, Res.andThen]
        exact Sim.weakErr hw hr ho

/-! ## Calls: entering the callee -/

theorem lookup_cons' (k x : String) (b : β) (l : List (String × β)) :
    ((k, b) :: l).lookup x = if x = k then some b else l.lookup x := by
  simp only [List.lookup]
  cases h : x == k <;> simp_all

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

theorem bindEnv_get : ∀ (bs : List (String × Value)) (e : Env), (bs.map Prod.fst).Nodup → ∀ x,
    (YanCore.bindEnv bs e)[x]? = (bs.lookup x).or e[x]?
  | [], e, _, x => by simp [YanCore.bindEnv, List.lookup]
  | (y, v) :: bs, e, hn, x => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := bindEnv_get bs (e.insert y v) hn.2 x
    simp only [YanCore.bindEnv, List.foldl_cons] at ih ⊢
    rw [ih, getElem?_insert_env, lookup_cons']
    by_cases hxy : x = y
    · subst hxy; simp [lookup_none hn.1]
    · simp [hxy, Ne.symm hxy]

def entryBinds (n : Nat) (ps : List Param) (args : List Value) (tgt : List (Option String)) :
    List (String × Value) :=
  ((ps.zip args).zip tgt).filterMap fun
    | ((q, v), none) => some (key n q.name, v)
    | _ => none

theorem enter_env : (enter f tgt args st).env =
    YanCore.bindEnv (entryBinds st.next f.params args tgt) st.env := rfl

theorem entryBinds_cons : entryBinds n (q :: ps) (a :: as) (t :: ts) =
    (match t with | none => [(key n q.name, a)] | some _ => []) ++ entryBinds n ps as ts := by
  cases t <;> rfl

theorem entryBinds_keys : ∀ {ps : List Param} {as : List Value} {ts : List (Option String)} {z : String},
    z ∈ (entryBinds n ps as ts).map Prod.fst → ∃ y ∈ ps.map (·.name), z = key n y
  | [], _, _, _, h => by simp [entryBinds] at h
  | _ :: _, [], _, _, h => by simp [entryBinds] at h
  | _ :: _, _ :: _, [], _, h => by simp [entryBinds] at h
  | q :: ps, a :: as, t :: ts, z, h => by
    rw [entryBinds_cons] at h
    cases t with
    | none =>
      simp only [List.singleton_append, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨q.name, by simp, rfl⟩
      · obtain ⟨y, hy, e⟩ := entryBinds_keys h; exact ⟨y, by simp [hy], e⟩
    | some _ =>
      simp only [List.nil_append] at h
      obtain ⟨y, hy, e⟩ := entryBinds_keys h; exact ⟨y, by simp [hy], e⟩

theorem entryBinds_nodup : ∀ {ps : List Param} {as : List Value} {ts : List (Option String)},
    (ps.map (·.name)).Nodup → ((entryBinds n ps as ts).map Prod.fst).Nodup
  | [], _, _, _ => by simp [entryBinds]
  | _ :: _, [], _, _ => by simp [entryBinds]
  | _ :: _, _ :: _, [], _ => by simp [entryBinds]
  | q :: ps, a :: as, t :: ts, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    rw [entryBinds_cons]
    cases t with
    | none =>
      simp only [List.singleton_append, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, entryBinds_nodup h.2⟩
      obtain ⟨y, hy, e⟩ := entryBinds_keys hm
      exact h.1 (by rw [(key_inj e).2]; exact hy)
    | some _ => exact entryBinds_nodup h.2

/-- The location of `x` in frame `n` whose `inout` names `ns` stand for `ts`. -/
def fr (n : Nat) (ns : List String) (ts : List (Option String)) (x : String) : String :=
  ((ns.zip ts).lookup x).join.getD (key n x)

theorem frameRen_eq : frameRen f tgt n = fr n (f.params.map (·.name)) tgt := rfl

theorem fr_cons : fr n (y :: ns) (t :: ts) x = if x = y then t.getD (key n x) else fr n ns ts x := by
  unfold fr; rw [List.zip_cons_cons, lookup_cons']; split <;> (try cases t) <;> rfl

theorem fr_cases (n : Nat) (ns : List String) (ts : List (Option String)) (x : String) :
    (∃ k, some k ∈ ts ∧ fr n ns ts x = k ∧ (ns.zip ts).lookup x = some (some k)) ∨ fr n ns ts x = key n x := by
  unfold fr
  cases h : (ns.zip ts).lookup x with
  | none => right; rfl
  | some t =>
    cases t with
    | none => right; rfl
    | some k => exact .inl ⟨k, (List.of_mem_zip (lookup_mem h)).2, rfl, rfl⟩

theorem lookup_inj : ∀ (ns : List String) (ts : List (Option String)), (ts.filterMap id).Nodup →
    (ns.zip ts).lookup x = some (some k) → (ns.zip ts).lookup y = some (some k) → x = y
  | [], _, _, hx, _ => by cases hx
  | _ :: _, [], _, hx, _ => by cases hx
  | n0 :: ns, t :: ts, hn, hx, hy => by
    rw [List.zip_cons_cons, lookup_cons'] at hx hy
    have hmem : ∀ z, (ns.zip ts).lookup z = some (some k) → k ∈ ts.filterMap id := fun z hz =>
      List.mem_filterMap.2 ⟨some k, (List.of_mem_zip (lookup_mem hz)).2, rfl⟩
    by_cases h1 : x = n0 <;> by_cases h2 : y = n0
    · rw [h1, h2]
    · rw [if_pos h1] at hx; rw [if_neg h2] at hy
      cases hx; simp only [List.filterMap_cons, id, List.nodup_cons] at hn; exact (hn.1 (hmem y hy)).elim
    · rw [if_neg h1] at hx; rw [if_pos h2] at hy
      cases hy; simp only [List.filterMap_cons, id, List.nodup_cons] at hn; exact (hn.1 (hmem x hx)).elim
    · rw [if_neg h1] at hx; rw [if_neg h2] at hy
      refine lookup_inj ns ts ?_ hx hy
      cases t with
      | none => simpa using hn
      | some _ => simp only [List.filterMap_cons, id, List.nodup_cons] at hn; exact hn.2

theorem fr_inj (hn : (ts.filterMap id).Nodup) (hk : ∀ k, some k ∈ ts → ∀ y, k ≠ key n y)
    (h : fr n ns ts x = fr n ns ts y) : x = y := by
  rcases fr_cases n ns ts x with ⟨k, hm, e1, l1⟩ | e1 <;> rcases fr_cases n ns ts y with ⟨k', hm', e2, l2⟩ | e2
  · rw [e1, e2] at h; subst h; exact lookup_inj ns ts hn l1 l2
  · rw [e1, e2] at h; exact (hk k hm y h).elim
  · rw [e1, e2] at h; exact (hk k' hm' x h.symm).elim
  · rw [e1, e2] at h; exact (key_inj h).2

theorem enter_get {E : Env} : ∀ (ps : List Param) (as : List Value) (ts : List (Option String)),
    ps.length = ts.length → All2 (fun (a : Value) (t : Option String) => ∀ k, t = some k → E[k]? = some a) as ts →
    (∀ k, some k ∈ ts → ∀ y, k ≠ key n y) → (∀ y, E[key n y]? = none) → ∀ x,
    ((ps.map (·.name)).zip as).lookup x =
      ((entryBinds n ps as ts).lookup (fr n (ps.map (·.name)) ts x)).or E[fr n (ps.map (·.name)) ts x]?
  | [], [], [], _, _, _, hf, x => by simp [entryBinds, fr, hf]
  | q :: ps, a :: as, t :: ts, hl, ⟨h1, h2⟩, hk, hf, x => by
    have ih := enter_get ps as ts (by simpa using hl) h2 (fun k hm => hk k (by simp [hm])) hf x
    simp only [List.map_cons, List.zip_cons_cons, lookup_cons', fr_cons, entryBinds_cons]
    have hkt : ∀ k, t = some k → (entryBinds n ps as ts).lookup k = none := fun k e =>
      lookup_none fun hm => by
        obtain ⟨y, -, e'⟩ := entryBinds_keys hm
        exact hk k (by simp [e]) y e'
    by_cases hx : x = q.name
    · rw [if_pos hx, if_pos hx]
      cases t with
      | none => simp [hx]
      | some k => simp [hkt k rfl, h1 k rfl]
    · rw [if_neg hx, if_neg hx, ih]
      cases t with
      | some k => simp
      | none =>
        simp only [List.singleton_append, lookup_cons']
        rw [if_neg]
        rcases fr_cases n (ps.map (·.name)) ts x with ⟨k, hm, e1, -⟩ | e1 <;> rw [e1]
        · exact hk k (by simp [hm]) q.name
        · exact fun e => hx (key_inj e).2
  | [], _, _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, _, [], hl, _, _, _, _ => by simp at hl
  | _, [], _ :: _, _, hv, _, _, _ => hv.elim
  | _, _ :: _, [], _, hv, _, _, _ => hv.elim

theorem All2.mem_right {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs → b ∈ bs →
    ∃ a ∈ as, R a b
  | [], [], _, h => by cases h
  | a :: _, _ :: _, ⟨h1, h2⟩, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨a, by simp, h1⟩
    · obtain ⟨a', ha, hr⟩ := All2.mem_right h2 hm; exact ⟨a', by simp [ha], hr⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- Entering a function: the copy semantics' fresh frame and the store with the new frame agree
through the frame's renaming. -/
theorem enter_rel (hp : Good p) (hf : f.clean p = true) (ht : TgtOk f args tgt G) (hc : Clean G)
    (ho : st.out = G.out) :
    Rel p (frameRen f tgt G.next) (frame f args st) (enter f tgt args G) := by
  simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨hpn, hnd⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hlp : f.params.length = tgt.length := ht.conv.length
  have hla : args.length = tgt.length := ht.val.length
  have hk : ∀ k, some k ∈ tgt → Keyed k G.next := fun k hm => by
    obtain ⟨a, -, hr⟩ := All2.mem_right ht.val hm; exact (hr k rfl).1
  have hk' : ∀ k, some k ∈ tgt → ∀ y, k ≠ key G.next y := fun k hm y e => by
    obtain ⟨m, z, e', hm'⟩ := hk k hm
    rw [e] at e'; have := (key_inj e').1; omega
  have hpos : ∀ x, x ∈ f.params.map (·.name) → p.nul x = false := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    simpa using List.all_eq_true.1 hpn q hq
  have hframe : ∀ x, (frame f args st).env[x]? = ((f.params.map (·.name)).zip args).lookup x := fun x => by
    simp only [frame]
    rw [bindEnv_get _ _ (by rw [List.map_fst_zip (by simp; omega)]; exact hnd)]
    simp
  have hnul : ∀ x, p.nul x = true → (frame f args st).env[x]? = none := fun x hx => by
    rw [hframe]
    exact lookup_none fun hm => by
      rw [List.map_fst_zip (by simp; omega)] at hm
      rw [hpos x hm] at hx; cases hx
  have henter : ∀ z, (enter f tgt args G).env[z]? =
      ((entryBinds G.next f.params args tgt).lookup z).or G.env[z]? := fun z => by
    rw [enter_env, bindEnv_get _ _ (entryBinds_nodup (by simpa using hnd))]
  refine ⟨ho, fun x => ?_, hnul, ⟨fun x _ => ?_, fun x y _ _ e => ?_, fun z hz => ?_⟩⟩
  · cases hx : p.nul x
    · rw [rn_of hx, hframe, henter, frameRen_eq]
      exact enter_get _ _ _ hlp (All2.imp (fun a t h k e => (h k e).2) ht.val) hk' (fun y => hc.fresh (Nat.le_refl _)) x
    · rw [rn_nul hx, hnul x hx, henter, Clean.nul hp hc hx]
      rw [lookup_none fun hm => by
        obtain ⟨y, -, e⟩ := entryBinds_keys hm
        rw [e, nul_key hp] at hx; cases hx]
      rfl
  · rw [frameRen_eq]
    show Keyed _ (G.next + 1)
    rcases fr_cases G.next (f.params.map (·.name)) tgt x with ⟨k, hm, e1, -⟩ | e1 <;> rw [e1]
    · exact (hk k hm).mono (Nat.le_succ _)
    · exact ⟨G.next, x, rfl, Nat.lt_succ_self _⟩
  · rw [frameRen_eq] at e
    exact fr_inj ht.nodup hk' e
  · show Keyed z (G.next + 1)
    rw [henter] at hz
    cases e : (entryBinds G.next f.params args tgt).lookup z with
    | some b =>
      obtain ⟨y, -, e'⟩ := entryBinds_keys (List.mem_map.2 ⟨_, lookup_mem e, rfl⟩)
      exact ⟨G.next, y, e', Nat.lt_succ_self _⟩
    | none =>
      rw [e] at hz
      exact (hc z (by simpa using hz)).mono (Nat.le_succ _)

/-! ## Calls: leaving the callee -/

/-- The store while frame `G0.next` of `f` runs: it grows, keeps the caller's locations but the
targets, and every parameter of the frame has a location. -/
structure Frame (f : Fn) (tgt : List (Option String)) (G0 G : St) : Prop where
  next : G0.next < G.next
  grow : ∀ z : String, (G0.env[z]?).isSome → (G.env[z]?).isSome
  keep : ∀ z : String, Keyed z G0.next → some z ∉ tgt → G.env[z]? = G0.env[z]?
  bound : ∀ q ∈ f.params, (G.env[frameRen f tgt G0.next q.name]?).isSome
  keyed : ∀ k, some k ∈ tgt → Keyed k G0.next
  clean : Clean G

theorem Frame.step (h : Frame f tgt G0 G) : Step tgt G0 G :=
  ⟨Nat.le_of_lt h.next, h.grow, h.keep, h.clean⟩

theorem Frame.mono (h : Frame f tgt G0 G) (hm : Mono p (frameRen f tgt G0.next) G G') (hc : Clean G') :
    Frame f tgt G0 G' := by
  refine ⟨Nat.lt_of_lt_of_le h.next hm.next, fun z hz => hm.grow z (h.grow z hz), fun z hz ht => ?_,
    fun q hq => hm.grow _ (h.bound q hq), h.keyed, hc⟩
  rw [← h.keep z hz ht]
  refine hm.keep z (hz.mono (Nat.le_of_lt h.next)) fun x _ e => ?_
  rw [frameRen_eq] at e
  rcases fr_cases G0.next (f.params.map (·.name)) tgt x with ⟨k, hm', e1, -⟩ | e1 <;> rw [e1] at e
  · exact ht (e ▸ hm')
  · obtain ⟨m, y, e', hlt⟩ := hz
    rw [e] at e'; have := (key_inj e').1; omega

theorem frame_lookup : ∀ {ps : List Param} {as : List Value}, as.length = ps.length → q ∈ ps →
    (((ps.map (·.name)).zip as).lookup q.name).isSome
  | [], _, _, hq => by cases hq
  | q' :: ps, a :: as, hl, hq => by
    simp only [List.map_cons, List.zip_cons_cons, lookup_cons']
    split
    · rfl
    · rcases List.mem_cons.1 hq with rfl | hq
      · contradiction
      · exact frame_lookup (by simpa using hl) hq
  | _ :: _, [], hl, _ => by simp at hl

theorem enter_frame (hp : Good p) (hf : f.clean p = true) (ht : TgtOk f args tgt G) (hc : Clean G)
    (hl : args.length = f.params.length) (ho : st.out = G.out) :
    Frame f tgt G (enter f tgt args G) := by
  have hr := enter_rel (st := st) hp hf ht hc ho
  simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨hpn, hnd⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hk : ∀ k, some k ∈ tgt → Keyed k G.next := fun k hm => by
    obtain ⟨a, -, hr⟩ := All2.mem_right ht.val hm; exact (hr k rfl).1
  have henter : ∀ z, (enter f tgt args G).env[z]? =
      ((entryBinds G.next f.params args tgt).lookup z).or G.env[z]? := fun z => by
    rw [enter_env, bindEnv_get _ _ (entryBinds_nodup (by simpa using hnd))]
  have hnone : ∀ z, Keyed z G.next → (entryBinds G.next f.params args tgt).lookup z = none := fun z hz =>
    lookup_none fun hm => by
      obtain ⟨y, -, e⟩ := entryBinds_keys hm
      obtain ⟨m, w, e', hlt⟩ := hz
      rw [e] at e'; have := (key_inj e').1; omega
  refine ⟨Nat.lt_succ_self _, fun z hz => ?_, fun z hz _ => ?_, fun q hq => ?_, hk, hr.inv.clean⟩
  · rw [henter]; cases (entryBinds G.next f.params args tgt).lookup z <;> simpa using hz
  · rw [henter, hnone z hz]; rfl
  · have hn : p.nul q.name = false := by simpa using List.all_eq_true.1 hpn q hq
    rw [← rn_of (p := p) (ρ := frameRen f tgt G.next) hn, ← hr.env]
    simp only [frame]
    rw [bindEnv_get _ _ (by rw [List.map_fst_zip (by simp; omega)]; exact hnd)]
    simpa using frame_lookup hl hq

theorem getVar_of (h : s.env[x]? = some v) : getVar x s = .ok v s := by
  simp [getVar, h]

theorem All2.refl {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → All2 R l l
  | [], _ => trivial
  | a :: l, h => ⟨h a (by simp), All2.refl fun b hb => h b (by simp [hb])⟩

theorem All2.eq_map {g : β → α} : ∀ {as : List α} {bs : List β}, All2 (fun a b => a = g b) as bs → as = bs.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h1, h2⟩ => by rw [h1, All2.eq_map h2]; rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim

def outsOf (f : Fn) (s : St) : List (Option Value) :=
  f.params.map fun q => if q.conv == .inout then s.env[q.name]? else none

theorem inoutVals_eq (h : ∀ q ∈ f.params, (s.env[q.name]?).isSome) : inoutVals f s = .ok (outsOf f s) s := by
  unfold inoutVals
  obtain ⟨bs, e, ha⟩ := mapM_ok (st := s) (Q := fun a t => a = t ∧ a ∈ f.params)
    (f := fun q => if q.conv == .inout then some <$> getVar q.name else pure none)
    (R := fun b (q : Param) => b = if q.conv == .inout then s.env[q.name]? else none)
    (All2.refl fun a ha => ⟨rfl, ha⟩) (fun a t ⟨e, hm⟩ => by
      subst e
      by_cases hc : (a.conv == .inout) = true
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (h a hm)
        exact ⟨some v, by simp [hc, getVar_of hv], by simp [hc, hv]⟩
      · exact ⟨none, by simp [hc], by simp [hc]⟩)
  rw [e, All2.eq_map ha]; rfl

theorem outs_of {V W : String → Option Value} : ∀ (ps : List Param) (ts : List (Option String)),
    (ps.map (·.name)).Nodup → All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) ps ts →
    (∀ x ∈ ps.map (·.name), V x = W (fr n (ps.map (·.name)) ts x)) →
    (∀ x ∈ ps.map (·.name), (V x).isSome) →
    All2 (fun o (t : Option String) => ∀ k, t = some k → ∃ w, o = some w ∧ W k = some w)
      (ps.map fun q => if q.conv == .inout then V q.name else none) ts
  | [], [], _, _, _, _ => trivial
  | q :: ps, t :: ts, hn, ⟨h1, h2⟩, hv, hs => by
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨fun k e => ?_, outs_of (n := n) ps ts hn.2 h2 (fun x hx => ?_) (fun x hx => hs x (by simp [hx]))⟩
    · subst e
      have hq := h1 rfl
      simp only [hq, beq_self_eq_true, ↓reduceIte]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hs q.name (by simp))
      refine ⟨w, hw, ?_⟩
      rw [← hw, hv q.name (by simp), List.map_cons, fr_cons, if_pos rfl]; rfl
    · rw [hv x (by simp [hx]), List.map_cons, fr_cons, if_neg]
      rintro rfl; exact hn.1 hx
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

theorem failOuts_of : ∀ {outs : List (Option Value)} {tgt : List (Option String)}, OutsOk outs tgt G →
    FailOutsOk (outs.map (·.getD .unit)) tgt G
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨fun k e => by obtain ⟨w, rfl, hw⟩ := h1 k e; exact hw, failOuts_of h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The `inout` values a frame leaves with are the values at its targets. -/
theorem outsOk_frame (hf : f.clean p = true)
    (hconv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt)
    (h : Rel p (frameRen f tgt G0.next) s G) (hF : Frame f tgt G0 G) :
    (∀ q ∈ f.params, (s.env[q.name]?).isSome) ∧ OutsOk (outsOf f s) tgt G := by
  simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨hpn, hnd⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hn : ∀ q ∈ f.params, p.nul q.name = false := fun q hq => by
    simpa using List.all_eq_true.1 hpn q hq
  have hb : ∀ q ∈ f.params, (s.env[q.name]?).isSome := fun q hq => by
    rw [h.env, rn_of (hn q hq)]; exact hF.bound q hq
  refine ⟨hb, outs_of (n := G0.next) f.params tgt hnd hconv (fun x hx => ?_) (fun x hx => ?_)⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    rw [h.env, rn_of (hn q hq)]; rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact hb q hq

/-- A frame that ends with a signal other than `ret` or `become`. -/
theorem abort_call (hf : f.clean p = true)
    (hconv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt)
    (ho : s.out = G.out) (hs : SigRel e e')
    (hst : e.weak = false → Rel p (frameRen f tgt G0.next) s G ∧ Frame f tgt G0 G) :
    CallRel saved tgt G0 (abort f saved e s) (.err e'.escape G) := by
  cases e with
  | fail v =>
    obtain ⟨hr, hF⟩ := hst rfl
    obtain ⟨hb, hout⟩ := outsOk_frame hf hconv hr hF
    cases hs
    simp only [abort, bind_apply, inoutVals_eq hb, restoreEnv, modify_apply, throw_apply, CallRel,
      Sig.weak, Sig.escape]
    exact ⟨ho, v, _, by simp [failV], rfl, by simp, failOuts_of hout, hF.step⟩
  | unsupported w =>
    obtain ⟨w', rfl⟩ := hs
    simp [abort, restoreEnv, CallRel, Sig.weak, Sig.escape, SigRel, ho]
  | _ =>
    cases hs
    simp [abort, restoreEnv, CallRel, Sig.weak, Sig.escape, SigRel, ho]

theorem out_nnul {f : Fn} (hf : f.clean p = true) : p.nul "out" = false := by
  simp only [Fn.clean, Bool.and_eq_true, Bool.not_eq_true'] at hf
  exact hf.1.1.1.2

/-- A frame that returns: its `ensures` clauses run with `out` bound, then it leaves. -/
theorem ret_call {r r' : Res Unit} (hf : f.clean p = true)
    (hconv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt)
    (h : Rel p (frameRen f tgt G0.next) st G) (hF : Frame f tgt G0 G) (v : Value)
    (hs : Sim p (frameRen f tgt G0.next)
      { G with env := G.env.insert (frameRen f tgt G0.next "out") v } r r') :
    CallRel saved tgt G0 (r.elim (abort f saved) fun _ => leave f saved v)
      (r'.elim (fun e => throw e.escape) fun _ => pure v) := by
  have hx := out_nnul hf
  have hF1 : Frame f tgt G0 { G with env := G.env.insert (frameRen f tgt G0.next "out") v } :=
    hF.mono (Mono.insert h.inv hx) (h.inv.insert hx).clean
  obtain ⟨h1, h2⟩ := hs
  cases r with
  | ok a s =>
    cases r' with
    | err => exact h1.elim
    | ok a' G' =>
      obtain ⟨-, hrel⟩ := h1
      have hF' := hF1.mono (h2 trivial) hrel.inv.clean
      obtain ⟨hb, hout⟩ := outsOk_frame hf hconv hrel hF'
      simp only [Res.elim, leave, bind_apply, inoutVals_eq hb, restoreEnv, modify_apply, pure_apply, CallRel]
      exact ⟨by simp, by simp, hrel.out, hout, hF'.step⟩
  | err e s =>
    cases r' with
    | ok => exact h1.elim
    | err e' G' =>
      obtain ⟨hse, hr⟩ := h1
      simp only [Res.elim, throw_apply]
      refine abort_call hf hconv ?_ hse fun hw => ?_
      · by_cases hw : e.weak = true
        · rw [if_pos hw] at hr; exact hr
        · rw [if_neg hw] at hr; exact hr.out
      · rw [if_neg (by simp [hw])] at hr
        exact ⟨hr, hF1.mono (h2 hw) hr.inv.clean⟩

/-! ## Renamed text -/

theorem isJp_ren (s : Stmt) : (Stmt.ren p ρ s).isJp = s.isJp := by cases s <;> rfl
theorem compound_ren (s : Stmt) : (Stmt.ren p ρ s).compound = s.compound := by cases s <;> rfl
theorem calls_ren (r : Rhs) : (Rhs.ren p ρ r).calls = r.calls := by cases r <;> rfl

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

theorem lookup_jpsRen : ∀ (jps : List (String × (List String × Block))) (k : String),
    (jpsRen p ρ jps).lookup k = (jps.lookup k).map fun j => (j.1.map (rn p ρ), Block.ren p ρ j.2)
  | [], _ => rfl
  | (k', j) :: jps, k => by
    simp only [jpsRen, List.map_cons, lookup_cons'] at *
    split
    · rfl
    · exact lookup_jpsRen jps k

theorem renB_zip : ∀ (ps : List String) (args : List Value),
    renB p ρ (ps.zip args) = (ps.map (rn p ρ)).zip args
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: ps, a :: args => by simp [renB, List.zip_cons_cons] at *; exact renB_zip ps args

/-- Join points a block may run: parameters with locations, clean bodies. -/
def JpsOk (p : Prog) (io : List (Option String)) (jps : List (String × (List String × Block))) : Prop :=
  ∀ k ps b, jps.lookup k = some (ps, b) → (∀ x ∈ ps, p.nul x = false) ∧ Block.clean p io b = true

theorem jpsOk_block : ∀ b : Block, Block.clean p io b = true → JpsOk p io (blockJps b)
  | [], _ => fun k ps b h => by simp [blockJps, List.lookup] at h
  | s :: ss, hc => fun k ps b h => by
    simp only [Block.clean, Bool.and_eq_true] at hc
    have ih := jpsOk_block ss hc.2
    simp only [blockJps, List.filterMap_cons] at h
    cases s with
    | jp n qs body =>
      simp only [lookup_cons'] at h
      split at h
      · cases h
        simp only [Stmt.clean, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
        exact ⟨fun x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact hc.1.1 q hq, hc.1.2⟩
      · exact ih k ps b h
    | _ => exact ih k ps b h

theorem selectArm_ren (hρ : ∀ x, p.nul x = false → p.nul (ρ x) = false) :
    ∀ (arms : List (Pat × Block)) (v : Value), selectArm p (Stmt.renArms p ρ arms) v =
      (selectArm p arms v).map fun a => (renB p ρ a.1, Block.ren p ρ a.2)
  | [], _ => rfl
  | (q, b) :: arms, v => by
    have ih := selectArm_ren hρ arms v
    simp only [selectArm, Stmt.renArms, List.findSome?_cons] at ih ⊢
    rw [matchPat_ren hρ q v]
    cases matchPat p q v with
    | none => simpa using ih
    | some bs => rfl

theorem selectArm_mem : ∀ {arms : List (Pat × Block)} {v : Value},
    selectArm p arms v = some (bs, b) → Stmt.cleanArms p io arms = true →
      Block.clean p io b = true ∧ ∃ q, matchPat p q v = some bs
  | [], _, h, _ => by cases h
  | (q, b') :: arms, v, h, hc => by
    simp only [Stmt.cleanArms, Bool.and_eq_true] at hc
    simp only [selectArm, List.findSome?_cons] at h
    cases hm : matchPat p q v with
    | none => rw [hm] at h; exact selectArm_mem h hc.2
    | some bs' =>
      rw [hm] at h; cases h
      exact ⟨hc.1, q, hm⟩

/-! ## Results that never `become` -/

def NoBec (r : Res α) : Prop := ∀ g a s, r ≠ .err (.become g a) s

theorem RO.noBec (h : RO r r' st G) : NoBec r := fun g a s e => by
  rcases h with ⟨v, rfl, -⟩ | ⟨w, w', rfl, -⟩ <;> cases e

theorem UErr.noBec {m : M α} (hm : UErr m) (st : St) : NoBec (m st) := fun g a s e => by
  obtain ⟨w, h⟩ := hm st _ _ e; cases h

theorem NoBec.bind {m : M α} {k : α → M β} (hm : NoBec (m st)) (hk : ∀ a s, m st = .ok a s → NoBec (k a s)) :
    NoBec ((m >>= k) st) := fun g a s e => by
  simp only [bind_apply] at e
  cases h : m st with
  | ok b s' => rw [h] at e; exact hk b s' h g a s e
  | err e' s' => rw [h] at e; cases e; exact hm g a s h

theorem NoBec.andThen {r : Res α} {k : α → M β} (hr : NoBec r) (hk : ∀ a s, NoBec (k a s)) :
    NoBec (r.andThen k) := fun g a s e => by
  cases r with
  | ok b s' => exact hk b s' g a s e
  | err e' s' => cases e; exact hr g a s rfl

theorem noBec_ok : NoBec (.ok a s : Res α) := fun _ _ _ e => by cases e

theorem letTail_noBec (pat : Pat) (v : Value) (st : St) : NoBec (letTail p pat v st) := by
  unfold letTail
  cases matchPat p pat v <;> intro g a s e <;> cases e

theorem assignTail_noBec (pl : Place) (v : Value) (st : St) : NoBec (assignTail pl v st) := by
  unfold assignTail
  refine NoBec.bind (getVar_uerr.noBec st) fun old s h => ?_
  obtain ⟨-, hs⟩ := getVar_some h
  rw [hs]
  exact NoBec.bind (writePath_ro (G := st) pl.path old v).noBec fun _ _ _ => noBec_ok

theorem assertTail_noBec (v : Value) (st : St) : NoBec (assertTail v st) := by
  unfold assertTail
  refine NoBec.bind (asBool_ro (G := st) v).noBec fun b _ _ => ?_
  cases b <;> intro g a s e <;> cases e

theorem RRel.jump (h : RRel p ρ r r') : r.jump? = r'.jump? := by
  cases r <;> cases r' <;> simp only [RRel] at h
  · rfl
  · rename_i e s e' t
    have hs := h.1
    cases e <;> simp only [SigRel] at hs <;> (try subst hs) <;> try rfl
    obtain ⟨w, rfl⟩ := hs; rfl

theorem loopStep_bec (h : BecOk p io r) (l : String) : BecOk p io (loopStep l r) := by
  intro g gargs s e
  cases r with
  | ok => cases e
  | err e' s' =>
    simp only [loopStep] at e
    cases e' with
    | brk l' => simp only [loopHandler] at e; split at e <;> cases e
    | cont l' => simp only [loopHandler] at e; split at e <;> cases e
    | _ => simp only [loopHandler, throw_apply] at e; cases e <;> exact h _ _ _ rfl

/-! ## The simulation: what each judgment promises -/

def OSigRel : Option Sig → Option Sig → Prop
  | none, none => True
  | some e, some e' => SigRel e e'
  | _, _ => False

def OStrong : Option Sig → Prop
  | none => True
  | some e => e.weak = false

def MInvoke (p : Prog) (saved : Env) (f : Fn) (args : List Value) (st : St)
    (r : Res (Value × List (Option Value))) : Prop :=
  ∀ tgt G, Good p → f.clean p = true → TgtOk f args tgt G → Clean G → st.out = G.out →
    ∃ r', Ref.InvokeLoop p tgt f args G r' ∧ CallRel saved tgt G r r'

def MAfter (p : Prog) (saved : Env) (f : Fn) (sig : Option Sig) (st : St)
    (r : Res (Value × List (Option Value))) : Prop :=
  ∀ tgt G0 G sig', Good p → f.clean p = true →
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt →
    (tgt.filterMap id).Nodup → OSigRel sig sig' → st.out = G.out →
    (OStrong sig → Rel p (frameRen f tgt G0.next) st G ∧ Frame f tgt G0 G) →
    (∀ g ga, sig = some (.become g ga) → BecOk p f.inouts (.err (.become g ga) st : Res Unit)) →
    ∃ r', Ref.AfterBody p tgt f (frameRen f tgt G0.next) sig' G r' ∧ CallRel saved tgt G0 r r'

def MCheck (p : Prog) (st : St) (rs : List Rhs) (r : Res Unit) : Prop :=
  ∀ ρ G, Good p → Rel p ρ st G → rs.all (Rhs.clean p) = true →
    ∃ r', Ref.CheckAll p G (rs.map (Rhs.ren p ρ)) r' ∧ Sim p ρ G r r'

def MCall (p : Prog) (st : St) (c : Call) (r : Res Value) : Prop :=
  ∀ ρ G, Good p → Rel p ρ st G → c.clean p = true →
    ∃ r', Ref.CallFn p G (Call.ren p ρ c) r' ∧ Sim p ρ G r r' ∧ NoBec r

def MRhs (p : Prog) (st : St) (rhs : Rhs) (r : Res Value) : Prop :=
  ∀ ρ G, Good p → Rel p ρ st G → rhs.clean p = true →
    ∃ r', Ref.EvalRhs p G (Rhs.ren p ρ rhs) r' ∧ Sim p ρ G r r' ∧ NoBec r

def MBlock (p : Prog) (st : St) (b : Block) (r : Res Unit) : Prop :=
  ∀ ρ G io, Good p → Rel p ρ st G → Block.clean p io b = true →
    ∃ r', Ref.ExecBlock p G (Block.ren p ρ b) r' ∧ Sim p ρ G r r' ∧ BecOk p io r

def MSeq (p : Prog) (jps : List (String × (List String × Block))) (st : St) (ss : List Stmt)
    (r : Res Unit) : Prop :=
  ∀ ρ G io, Good p → Rel p ρ st G → Block.clean p io ss = true → JpsOk p io jps →
    ∃ r', Ref.ExecSeq p (jpsRen p ρ jps) G (Block.ren p ρ ss) r' ∧ Sim p ρ G r r' ∧ BecOk p io r

def MJp (p : Prog) (jps : List (String × (List String × Block))) (st : St) (k : String)
    (args : List Value) (r : Res Unit) : Prop :=
  ∀ ρ G io, Good p → Rel p ρ st G → JpsOk p io jps →
    ∃ r', Ref.RunJp p (jpsRen p ρ jps) G k args r' ∧ Sim p ρ G r r' ∧ BecOk p io r

def MStmt (p : Prog) (st : St) (s : Stmt) (r : Res Unit) : Prop :=
  ∀ ρ G io, Good p → Rel p ρ st G → Stmt.clean p io s = true →
    ∃ r', Ref.ExecStmt p G (Stmt.ren p ρ s) r' ∧ Sim p ρ G r r' ∧ BecOk p io r

def MLoop (p : Prog) (st : St) (l : String) (body : Block) (r : Res Unit) : Prop :=
  ∀ ρ G io, Good p → Rel p ρ st G → Block.clean p io body = true →
    ∃ r', Ref.LoopIter p G l (Block.ren p ρ body) r' ∧ Sim p ρ G r r' ∧ BecOk p io r

def MPar (p : Prog) (st : St) (bs : List Block) (r : Res Unit) : Prop :=
  ∀ ρ G io, Good p → Rel p ρ st G → Stmt.cleanBranches p io bs = true →
    ∃ r', Ref.ExecPar p G (Stmt.renBranches p ρ bs) r' ∧ Sim p ρ G r r' ∧ BecOk p io r

/-! ## The simulation: contracts -/

theorem sim_checkAll_nil : MCheck p st [] (.ok () st) := fun _ G _ h _ =>
  ⟨_, .nil, Sim.ok h Mono.refl⟩

theorem sim_checkAll_err (_ : YanCore.EvalRhs p st r (.err e s)) (ih : MRhs p st r (.err e s)) :
    MCheck p st (r :: rs) (.err e s) := fun ρ G hp h hc => by
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, -⟩ := ih ρ G hp h hc.1
  cases r' with
  | ok => exact hs.1.elim
  | err => exact ⟨_, .err h1, hs⟩

theorem sim_checkAll_notBool (_ : YanCore.EvalRhs p st r (.ok v s)) (h2 : asBool v s = .err e s')
    (ih : MRhs p st r (.ok v s)) : MCheck p st (r :: rs) (.err e s') := fun ρ G hp h hc => by
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, -⟩ := ih ρ G hp h hc.1
  cases r' with
  | err => exact hs.1.elim
  | ok v' t =>
    obtain ⟨⟨rfl, hr⟩, hm⟩ := hs
    rcases asBool_ro (st := s) (G := t) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h2
    · cases h2
    · cases h2
      exact ⟨_, .notBool h1 e2, Sim.weakErr rfl ⟨w', rfl⟩ hr.out⟩

theorem sim_checkAll_false (_ : YanCore.EvalRhs p st r (.ok v s)) (h2 : asBool v s = .ok false s')
    (ih : MRhs p st r (.ok v s)) : MCheck p st (r :: rs) (.err (.panic "contract") s') := fun ρ G hp h hc => by
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, -⟩ := ih ρ G hp h hc.1
  cases r' with
  | err => exact hs.1.elim
  | ok v' t =>
    obtain ⟨⟨rfl, hr⟩, hm⟩ := hs
    rcases asBool_ro (st := s) (G := t) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h2
    · cases h2
      exact ⟨_, .false_ h1 e2, Sim.panic hr.out⟩
    · cases h2

theorem sim_checkAll_true (_ : YanCore.EvalRhs p st r (.ok v s)) (h2 : asBool v s = .ok true s')
    (_ : YanCore.CheckAll p s' rs r') (ih1 : MRhs p st r (.ok v s)) (ih2 : MCheck p s' rs r') :
    MCheck p st (r :: rs) r' := fun ρ G hp h hc => by
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r1, h1, hs, -⟩ := ih1 ρ G hp h hc.1
  cases r1 with
  | err => exact hs.1.elim
  | ok v' t =>
    obtain ⟨⟨rfl, hr⟩, hm⟩ := hs
    rcases asBool_ro (st := s) (G := t) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h2
    · cases h2
      obtain ⟨r2, h3, hs2⟩ := ih2 ρ t hp hr hc.2
      exact ⟨_, .true_ h1 e2 h3, hs2.mono (hm trivial)⟩
    · cases h2

/-! ## The simulation: right-hand sides and calls -/

theorem sim_evalRhs_call (_ : YanCore.CallFn p st c r) (ih : MCall p st c r) : MRhs p st (.call c) r :=
  fun ρ G hp h hc => let ⟨r', h1, hs, hn⟩ := ih ρ G hp h hc; ⟨r', .call h1, hs, hn⟩

theorem sim_evalRhs_prop (_ : YanCore.CallFn p st c r) (ih : MCall p st c r) : MRhs p st (.prop c) r :=
  fun ρ G hp h hc => let ⟨r', h1, hs, hn⟩ := ih ρ G hp h hc; ⟨r', .prop h1, hs, hn⟩

theorem sim_evalRhs_try (_ : YanCore.CallFn p st c r) (ih : MCall p st c r) :
    MRhs p st (.try_ c) ((r.map tryOk).catch tryHandler) := fun ρ G hp h hc => by
  obtain ⟨r', h1, hs, hn⟩ := ih ρ G hp h hc
  refine ⟨_, .try_ h1, try_sim hs, fun g a s e => ?_⟩
  cases r with
  | ok => cases e
  | err e' s' =>
    simp only [Res.map, Res.catch] at e
    cases e' with
    | fail => cases e
    | become g' a' => exact hn g' a' s' rfl
    | _ => simp only [tryHandler, throw_apply] at e; cases e

theorem sim_evalRhs_simple (hc : rhs.calls = false) : MRhs p st rhs (simpleRhs p rhs st) :=
  fun ρ G hp h _ => by
    have ho := simpleRhs_ren hp h rhs hc
    exact ⟨_, .simple ((calls_ren rhs).trans hc), ho.sim h, ho.noBec⟩

theorem sim_callFn_argsErr (h1 : evalArgs p c.args st = .err e s) : MCall p st c (.err e s) :=
  fun ρ G hp h _ => by
    rcases evalArgs_ren hp h c.args with ⟨v, e1, -⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
    · cases h1
    · cases h1
      exact ⟨_, .argsErr e2, Sim.weakErr rfl ⟨w', rfl⟩ h.out, fun _ _ _ e => by cases e⟩

theorem sim_callFn_builtin (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false)
    (h2 : builtin c vs = some act) :
    MCall p st c (act s) := fun ρ G hp h _ => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    have hm := builtin_outOnly h2
    exact ⟨_, .builtin e2 hv (by rw [builtin_ren hv]; exact h2), hm.sim h, hm.noBec _⟩
  · cases h1

theorem sim_callFn_unknown (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false) (h2 : builtin c vs = none)
    (h3 : p.fns[c.callee]? = none) :
    MCall p st c (.err (.unsupported s!"call to `{c.callee}`") s) := fun ρ G hp h _ => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    exact ⟨_, .unknown e2 hv (by rw [builtin_ren hv]; exact h2) (by rw [Call.ren_callee hv]; exact h3),
      Sim.weakErr rfl ⟨_, rfl⟩ h.out, fun _ _ _ e => by cases e⟩
  · cases h1

theorem CallRel.noBec (h : CallRel saved tgt G r r') : NoBec r := fun g a s e => by
  subst e
  cases r' with
  | ok => exact h.elim
  | err e' G' =>
    obtain ⟨-, h⟩ := h
    simp only [Sig.weak, if_neg (by simp : ¬(false = true))] at h
    obtain ⟨_, _, e, -⟩ := h; cases e

theorem callRes_noBec (h : NoBec r) : NoBec (r.catchThen (failHandler c f) (callRet c)) := by
  intro g a s e
  cases r with
  | ok b s' =>
    obtain ⟨s2, e2⟩ := writeBack_st c.args b.2 s'
    simp only [Res.catchThen, callRet, bind_apply, e2, pure_apply, Res.andThen] at e; cases e
  | err e' s' =>
    simp only [Res.catchThen] at e
    unfold failHandler at e
    split at e
    · rename_i outs
      obtain ⟨s2, e2⟩ := writeBack_st c.args (f.params.zip outs |>.map fun (q, o) =>
        if q.conv == .inout then some o else none) s'
      simp only [bind_apply, e2, throw_apply, Res.andThen] at e; cases e
    · simp only [throw_apply, Res.andThen] at e
      cases e; exact h _ _ _ rfl

/-! ## Calls through a closure -/

theorem zip_drop (as : List α) (bs : List β) (k : Nat) : (as.zip bs).drop k = (as.drop k).zip (bs.drop k) :=
  List.drop_zipWith

theorem zip_take (as : List α) (bs : List β) (k : Nat) : (as.zip bs).take k = (as.take k).zip (bs.take k) :=
  List.take_zipWith

theorem All2.split {R : α → β → Prop} : ∀ {as : List α} {b d : List β}, All2 R as (b ++ d) →
    All2 R (as.take b.length) b ∧ All2 R (as.drop b.length) d
  | _, [], _, h => ⟨by simp [All2], by simpa using h⟩
  | _ :: _, _ :: _, _, ⟨h1, h2⟩ => ⟨⟨h1, (All2.split h2).1⟩, (All2.split h2).2⟩
  | [], _ :: _, _, h => h.elim

theorem closAt_ren (h : Rel p ρ st G) (x : String) : closAt G (rn p ρ x) = closAt st x := by
  simp only [closAt, ← h.env x]

theorem closFn_ren (args : List Arg) : closFn p g k (args.map (Arg.ren p ρ)) = closFn p g k args := by
  simp [closFn]

theorem Call.ren_via {c : Call} (hv : c.viaVar = true) : (Call.ren p ρ c).callee = rn p ρ c.callee := by
  simp [Call.ren, hv]

theorem inoutVar_ren {a : Arg} (h : a.clean p = true) : (Arg.ren p ρ a).inoutVar? = a.inoutVar?.map ρ := by
  cases a with
  | val k b =>
    cases k <;> cases b <;> simp [Arg.ren, Atom.ren, Arg.inoutVar?]
    rename_i x
    exact rn_of (by simpa [Arg.clean] using h)
  | _ => rfl

/-- The final values of the `inout` parameters among `ps`, by position. -/
def ioO (ps : List Param) (outs : List (Option Value)) : List (Option Value) :=
  (ps.zip outs).map fun (q, o) => if q.conv == .inout then o else none

theorem ioO_drop (ps : List Param) (outs : List (Option Value)) (k : Nat) :
    (ioO ps outs).drop k = ioO (ps.drop k) (outs.drop k) := by
  simp only [ioO, ← List.map_drop, zip_drop]

theorem ioO_take (ps : List Param) (outs : List (Option Value)) (k : Nat) :
    (ioO ps outs).take k = ioO (ps.take k) (outs.take k) := by
  simp only [ioO, ← List.map_take, zip_take]

theorem ioO_fail : ∀ (ps : List Param) (outs : List Value),
    ((ps.zip outs).map fun (q, o) => if q.conv == .inout then some o else none) = ioO ps (outs.map some)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: ps, o :: outs => by
    simp only [ioO, List.zip_cons_cons, List.map_cons, List.cons.injEq]
    constructor
    · first | trivial | (split <;> rfl)
    · exact ioO_fail ps outs

/-- An argument as a parameter that is not `inout` takes it: by value. -/
def maskArg (q : Param) (a : Arg) : Arg :=
  if q.conv == .inout then a else match a with | .val _ b => .val .let_ b | a => a

def mask (ps : List Param) (args : List Arg) : List Arg := (ps.zip args).map fun (q, a) => maskArg q a

theorem mask_cons : mask (q :: ps) (a :: args) = maskArg q a :: mask ps args := rfl

theorem maskArg_inoutVar (q : Param) (a : Arg) :
    (maskArg q a).inoutVar? = if q.conv == .inout then a.inoutVar? else none := by
  unfold maskArg; split
  · rfl
  · cases a with
    | val k b => cases b <;> rfl
    | _ => rfl

theorem evArg_mask (q : Param) (a : Arg) : evArg p (maskArg q a) = evArg p a := by
  unfold maskArg; split
  · rfl
  · cases a <;> rfl

theorem mask_clean : ∀ (ps : List Param) (args : List Arg), args.all (Arg.clean p) = true →
    (mask ps args).all (Arg.clean p) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | q :: ps, a :: args, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rw [mask_cons, List.all_cons, mask_clean ps args hc.2, Bool.and_true]
    unfold maskArg; split
    · exact hc.1
    · cases a with
      | val k b => cases b <;> rfl
      | _ => exact hc.1

theorem mask_sub : ∀ (ps : List Param) (args : List Arg),
    ((mask ps args).filterMap Arg.inoutVar?).Sublist (args.filterMap Arg.inoutVar?)
  | [], _ => List.nil_sublist _
  | _ :: _, [] => List.nil_sublist _
  | q :: ps, a :: args => by
    have ih := mask_sub ps args
    rw [mask_cons, List.filterMap_cons, List.filterMap_cons, maskArg_inoutVar]
    cases hq : q.conv == .inout
    · cases a.inoutVar? with
      | none => exact ih
      | some x => exact ih.cons x
    · cases a.inoutVar? with
      | none => exact ih
      | some x => exact ih.cons₂ x

theorem mask_val : ∀ {ps : List Param} {args : List Arg} {vs : List Value},
    All2 (fun a v => evArg p a st = .ok v st) args vs → ps.length = args.length →
    All2 (fun a v => evArg p a st = .ok v st) (mask ps args) vs
  | [], [], [], _, _ => trivial
  | q :: ps, a :: args, v :: vs, ⟨h1, h2⟩, hl => by
    rw [mask_cons]
    refine ⟨?_, mask_val h2 (by simpa using hl)⟩
    show evArg p (maskArg q a) st = _
    rw [evArg_mask]; exact h1
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl
  | _, [], _ :: _, h, _ | _, _ :: _, [], h, _ => h.elim

theorem via_ren : ∀ (ps : List Param) (args : List Arg), args.all (Arg.clean p) = true →
    ((ps.zip (args.map (Arg.ren p ρ))).map fun (q, a) => if q.conv == .inout then a.inoutVar? else none) =
      (mask ps args).map fun a => a.inoutVar?.map ρ
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | q :: ps, a :: args, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rw [mask_cons, List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons, via_ren ps args hc.2,
      maskArg_inoutVar]
    dsimp only
    rw [inoutVar_ren hc.1]
    split <;> rfl

theorem via_conv : ∀ (ps : List Param) (args : List Arg), ps.length = args.length →
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) ps
      ((ps.zip args).map fun (q, a) => if q.conv == .inout then a.inoutVar? else none)
  | [], [], _ => trivial
  | q :: ps, a :: args, hl => ⟨(fun ht => by
      dsimp only at ht
      split at ht
      · rename_i hq; simpa using hq
      · cases ht), via_conv ps args (by simpa using hl)⟩
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl

theorem wbStep_none (e : Env) (a : Arg) : wbStep e (a, none) = e := by
  simp only [wbStep]; cases a.inoutVar? <;> rfl

theorem foldl_mask : ∀ (ps : List Param) (args : List Arg) (outs : List (Option Value)) (e : Env),
    (args.zip (ioO ps outs)).foldl wbStep e = ((mask ps args).zip (ioO ps outs)).foldl wbStep e
  | [], _, _, _ => by simp [mask, ioO]
  | _ :: _, [], _, _ => by simp [mask]
  | _ :: _, _ :: _, [], _ => by simp [ioO]
  | q :: ps, a :: args, o :: outs, e => by
    have ih := foldl_mask ps args outs
    simp only [ioO, mask_cons, List.zip_cons_cons, List.map_cons, List.foldl_cons] at ih ⊢
    cases hq : q.conv == .inout
    · simp only [Bool.false_eq_true, ↓reduceIte, wbStep_none]; exact ih e
    · simp only [↓reduceIte, maskArg, hq]; exact ih _

theorem outs_io : ∀ {ps : List Param} {outs : List (Option Value)} {tgt : List (Option String)},
    OutsOk outs tgt G → All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) ps tgt →
    OutsOk (ioO ps outs) tgt G
  | [], [], [], _, _ => trivial
  | q :: ps, o :: outs, t :: tgt, ⟨h1, h2⟩, ⟨c1, c2⟩ => by
    refine ⟨fun k hk => ?_, outs_io h2 c2⟩
    have hq := c1 (by simp [hk])
    simp only [hq, beq_self_eq_true, ↓reduceIte]
    exact h1 k hk
  | [], [], _ :: _, h, _ | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by
    first | exact h.elim | (cases ‹List (Option String)› <;> first | exact h.elim | trivial)
  | _ :: _, _ :: _, [], h, _ => h.elim

theorem failOuts_some : ∀ {outs : List Value} {tgt : List (Option String)},
    FailOutsOk outs tgt G → OutsOk (outs.map some) tgt G
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨fun k hk => ⟨_, rfl, h1 k hk⟩, failOuts_some h2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem capOuts_eq (n : Nat) : ∀ {ps : List Param} {os : List (Option Value)},
    OutsOk os (ps.map fun q => if q.conv == .inout then some (key n q.name) else none) G →
    capOuts (ps.map fun q => if q.conv == .inout then some (key n q.name) else none) G = ioO ps os
  | [], [], _ => rfl
  | q :: ps, o :: os, ⟨h1, h2⟩ => by
    simp only [capOuts, ioO, List.map_cons, List.zip_cons_cons] at h2 ⊢
    dsimp only at h1
    rw [List.cons.injEq]
    refine ⟨?_, capOuts_eq n h2⟩
    cases hq : q.conv == .inout
    · simp
    · obtain ⟨w, rfl, hw⟩ := h1 (key n q.name) (by simp [hq])
      simp [hw]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem All2.of_right {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, as.length = bs.length →
    (∀ a, ∀ b ∈ bs, R a b) → All2 R as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hl, h => ⟨h _ _ (by simp), All2.of_right (by simpa using hl) fun a b hb => h a b (by simp [hb])⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem All2.and {R S : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs → All2 S as bs →
    All2 (fun a b => R a b ∧ S a b) as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩, ⟨g1, g2⟩ => ⟨⟨h1, g1⟩, All2.and h2 g2⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem mask_conv : ∀ (ps : List Param) (args : List Arg), ps.length = args.length →
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) ps
      ((mask ps args).map fun a => a.inoutVar?.map ρ)
  | [], [], _ => trivial
  | q :: ps, a :: args, hl => ⟨(fun ht => by
      dsimp only at ht
      rw [maskArg_inoutVar] at ht
      split at ht
      · rename_i hq; simpa using hq
      · cases ht), mask_conv ps args (by simpa using hl)⟩
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl

theorem Keyed.ne_key (h : Keyed z n) : z ≠ key n y := fun e => by
  obtain ⟨m, y', rfl, hm⟩ := h
  have := (key_inj e).1; omega

theorem bindEnv_keep : ∀ (bs : List (String × Value)) (e : Env) {x : String}, x ∉ bs.map Prod.fst →
    (YanCore.bindEnv bs e)[x]? = e[x]?
  | [], _, _, _ => rfl
  | (y, v) :: bs, e, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have := bindEnv_keep bs (e.insert y v) h.2
    simp only [YanCore.bindEnv, List.foldl_cons] at this ⊢
    rw [this, getElem?_insert_env, if_neg (Ne.symm h.1)]

theorem bindEnv_isSome : ∀ (bs : List (String × Value)) (e : Env) {x : String}, (e[x]?).isSome →
    ((YanCore.bindEnv bs e)[x]?).isSome
  | [], _, _, h => h
  | (y, v) :: bs, e, x, h => by
    have := bindEnv_isSome bs (e.insert y v) (x := x) (by rw [getElem?_insert_env]; split <;> simp_all)
    simpa [YanCore.bindEnv] using this

theorem bindEnv_cases : ∀ (bs : List (String × Value)) (e : Env) {x : String},
    ((YanCore.bindEnv bs e)[x]?).isSome → x ∈ bs.map Prod.fst ∨ (e[x]?).isSome
  | [], _, _, h => .inr h
  | (y, v) :: bs, e, x, h => by
    rcases bindEnv_cases bs (e.insert y v) (by simpa [YanCore.bindEnv] using h) with h' | h'
    · exact .inl (by simp [h'])
    · rw [getElem?_insert_env] at h'
      split at h'
      · exact .inl (by simp_all)
      · exact .inr h'

/-- The location of a closure call's `inout` capture `q`, in frame `n`. -/
def tcf (n : Nat) (q : Param) : Option String := if q.conv == .inout then some (key n q.name) else none

theorem capTargets_eq : capTargets n f k = (f.params.take k).map (tcf n) := rfl

def capB : List (Option String) → List Value → List (String × Value)
  | some t :: ts, v :: cv => (t, v) :: capB ts cv
  | none :: ts, _ :: cv => capB ts cv
  | _, _ => []

theorem capB_eq : ∀ (ts : List (Option String)) (cv : List Value),
    ((ts.zip cv).filterMap fun (t, v) => t.map (·, v)) = capB ts cv
  | [], _ => rfl
  | some _ :: _, [] => rfl
  | none :: _, [] => rfl
  | some t :: ts, v :: cv => by simp [capB, capB_eq ts cv]
  | none :: ts, v :: cv => by simp [capB, capB_eq ts cv]

theorem capAlloc_env : (capAlloc f cv G).env = YanCore.bindEnv (capB (capTargets G.next f cv.length) cv) G.env := by
  simp only [capAlloc, capB_eq]

theorem tcf_some (h : tcf n q = some z) : z = key n q.name ∧ q.conv = .inout := by
  unfold tcf at h; split at h
  · cases h; rename_i hq; exact ⟨rfl, by simpa using hq⟩
  · cases h

theorem tc_mem {ps : List Param} (h : some z ∈ ps.map (tcf n)) : ∃ q ∈ ps, z = key n q.name := by
  obtain ⟨q, hq, e⟩ := List.mem_map.1 h
  exact ⟨q, hq, (tcf_some e).1⟩

theorem tc_conv (n : Nat) : ∀ (ps : List Param),
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) ps (ps.map (tcf n))
  | [] => trivial
  | q :: ps => ⟨fun ht => by
      cases e : tcf n q with
      | none => rw [e] at ht; cases ht
      | some z => exact (tcf_some e).2, tc_conv n ps⟩

theorem tc_nodup : ∀ {ps : List Param}, (ps.map (·.name)).Nodup → ((ps.map (tcf n)).filterMap id).Nodup
  | [], _ => List.nodup_nil
  | q :: ps, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    have ih := tc_nodup (n := n) h.2
    cases e : tcf n q with
    | none => rw [List.map_cons, List.filterMap_cons_none (by simpa using e)]; exact ih
    | some z =>
      rw [List.map_cons, List.filterMap_cons_some (by simpa using e), List.nodup_cons]
      refine ⟨fun hm => h.1 ?_, ih⟩
      obtain ⟨t, ht, e2⟩ := List.mem_filterMap.1 hm
      simp only [id] at e2; subst e2
      obtain ⟨q', hq', e3⟩ := tc_mem ht
      rw [(tcf_some e).1] at e3
      rw [(key_inj e3).2]; exact List.mem_map_of_mem hq'

theorem capB_keys : ∀ {ts : List (Option String)} {cv : List Value} {z : String},
    z ∈ (capB ts cv).map Prod.fst → some z ∈ ts
  | [], _, _, h => by simp [capB] at h
  | none :: _, [], _, h => by simp [capB] at h
  | some _ :: _, [], _, h => by simp [capB] at h
  | none :: ts, _ :: cv, _, h => List.mem_cons_of_mem _ (capB_keys (ts := ts) (cv := cv) h)
  | some t :: ts, _ :: cv, z, h => by
    simp only [capB, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (capB_keys (ts := ts) (cv := cv) h)

theorem capB_get : ∀ {ts : List (Option String)} {cv : List Value} (e : Env), (ts.filterMap id).Nodup →
    ts.length = cv.length →
    All2 (fun v t => ∀ z, t = some z → (YanCore.bindEnv (capB ts cv) e)[z]? = some v) cv ts
  | [], [], _, _, _ => trivial
  | none :: ts, v :: cv, e, hn, hl => by
    rw [List.filterMap_cons_none (f := id) rfl] at hn
    exact ⟨(fun z h => by cases h), capB_get (ts := ts) (cv := cv) e hn (by simpa using hl)⟩
  | some t :: ts, v :: cv, e, hn, hl => by
    rw [List.filterMap_cons_some (f := id) rfl, List.nodup_cons] at hn
    refine ⟨fun z h => ?_, capB_get (ts := ts) (cv := cv) (e.insert t v) hn.2 (by simpa using hl)⟩
    cases h
    show (YanCore.bindEnv (capB ts cv) (e.insert t v))[t]? = some v
    rw [bindEnv_keep _ _ (fun hm => hn.1 (List.mem_filterMap.2 ⟨_, capB_keys hm, rfl⟩)),
      getElem?_insert_env, if_pos rfl]
  | [], _ :: _, _, _, hl | _ :: _, [], _, _, hl => by simp at hl

theorem capAlloc_keep (hz : Keyed z G.next) : (capAlloc f cv G).env[z]? = G.env[z]? := by
  rw [capAlloc_env, bindEnv_keep]
  intro hm
  have hm' := capB_keys hm
  rw [capTargets_eq] at hm'
  obtain ⟨q, -, e⟩ := tc_mem hm'
  exact hz.ne_key e

theorem Clean.capAlloc (h : Clean G) : Clean (capAlloc f cv G) := fun z hz => by
  rw [capAlloc_env] at hz
  rcases bindEnv_cases _ _ hz with hm | hm
  · have hm' := capB_keys hm
    rw [capTargets_eq] at hm'
    obtain ⟨q, -, rfl⟩ := tc_mem hm'
    exact ⟨_, _, rfl, Nat.lt_succ_self _⟩
  · exact (h z hm).mono (Nat.le_succ _)

theorem step_alloc (h : Step (capTargets G.next f cv.length ++ ta) (capAlloc f cv G) G') :
    Step ta G G' where
  next := Nat.le_trans (Nat.le_succ _) h.next
  grow z hz := h.grow z (by rw [capAlloc_env]; exact bindEnv_isSome _ _ hz)
  keep z hz ht := by
    have hn : some z ∉ capTargets G.next f cv.length ++ ta := fun hm => by
      rcases List.mem_append.1 hm with hm | hm
      · rw [capTargets_eq] at hm
        obtain ⟨q, -, e⟩ := tc_mem hm
        exact hz.ne_key e
      · exact ht hm
    rw [h.keep z (hz.mono (Nat.le_succ _)) hn, capAlloc_keep hz]
  clean := h.clean

theorem Call.clean_via {c : Call} (hc : c.clean p = true) :
    c.args.all (Arg.clean p) = true ∧ (c.args.filterMap Arg.inoutVar?).Nodup := by
  simp only [Call.clean, Bool.and_eq_true, exclusiveArgs, decide_eq_true_eq] at hc
  exact ⟨hc.1.1, hc.1.2.1⟩

/-- The callee's `inout` locations for a call through a closure: the new frame's locations for
the `inout` captures, then the caller's locations of the arguments passed to `inout` parameters. -/
theorem tgtOk_clos (hp : Good p) (h : Rel p ρ st G) {c : Call} (hc : c.clean p = true) (hfc : f.clean p = true)
    (hl : cv.length + c.args.length = f.params.length) (he : evalArgs p c.args st = .ok vs st) :
    TgtOk f (cv ++ vs) (capTargets G.next f cv.length ++
      (mask (f.params.drop cv.length) c.args).map fun a => a.inoutVar?.map ρ) (capAlloc f cv G) := by
  obtain ⟨hargs, hnd⟩ := Call.clean_via hc
  obtain ⟨-, hall⟩ := evalArgs_inv he
  have hdl : (f.params.drop cv.length).length = c.args.length := by simp; omega
  have hml := mask_clean (f.params.drop cv.length) c.args hargs
  have hmn := (mask_sub (f.params.drop cv.length) c.args).nodup hnd
  have hnames : ((f.params.take cv.length).map (·.name)).Nodup := by
    have : (f.params.map (·.name)).Nodup := by
      simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hfc; exact hfc.1.1.1.1.2
    exact ((List.take_sublist _ _).map _).nodup this
  have htl : (capTargets G.next f cv.length).length = cv.length := by
    simp [capTargets]; omega
  refine ⟨?_, ?_, ?_⟩
  · have := All2.append (tc_conv G.next (f.params.take cv.length)) (mask_conv (ρ := ρ) _ _ hdl)
    rwa [List.take_append_drop] at this
  · refine All2.append ?_ ?_
    · have hg := capB_get (ts := capTargets G.next f cv.length) (cv := cv) G.env (tc_nodup hnames) htl
      have hk : All2 (fun (_ : Value) (t : Option String) => ∀ z, t = some z → Keyed z (G.next + 1)) cv
          (capTargets G.next f cv.length) := All2.of_right htl.symm fun _ t ht z hz => by
        subst hz
        rw [capTargets_eq] at ht
        obtain ⟨q, -, rfl⟩ := tc_mem ht
        exact ⟨_, _, rfl, Nat.lt_succ_self _⟩
      refine All2.imp (fun v t ht z hz => ⟨ht.1 z hz, ?_⟩) (All2.and hk hg)
      rw [capAlloc_env]; exact ht.2 z hz
    · refine All2.imp (fun v t ht z hz => ?_) (tgt_val hp h (mask_val hall hdl) hml)
      obtain ⟨hk, hv⟩ := ht z hz
      exact ⟨hk.mono (Nat.le_succ _), by rw [capAlloc_keep hk]; exact hv⟩
  · rw [List.filterMap_append, List.nodup_append]
    refine ⟨tc_nodup hnames, nodup_filterMap_map h.inv _ hml hmn, fun a ha b hb e => ?_⟩
    subst e
    obtain ⟨t, ht, e1⟩ := List.mem_filterMap.1 ha
    simp only [id] at e1; subst e1
    rw [capTargets_eq] at ht
    obtain ⟨q, -, rfl⟩ := tc_mem ht
    obtain ⟨t', ht', e2⟩ := List.mem_filterMap.1 hb
    simp only [id] at e2; subst e2
    obtain ⟨x, hx, e3⟩ := mem_tgt ht'
    exact (h.inv.range x (inoutVar_clean hml hx)).ne_key e3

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

theorem inoutOuts_eq (f : Fn) (outs : List (Option Value)) : inoutOuts f outs = ioO f.params outs := rfl

theorem updateCaps_rel (hp : Good p) (h : Rel p ρ s G) (x g : String) (outs : List (Option Value)) :
    ∃ s' G', updateCaps x g outs s = .ok () s' ∧ updateCaps (rn p ρ x) g outs G = .ok () G' ∧
      Rel p ρ s' G' ∧ Mono p ρ G G' := by
  have he := h.env x
  simp only [updateCaps, bind_apply]
  rw [← he]
  generalize hv : s.env[x]? = o
  cases o with
  | none => exact ⟨s, G, rfl, rfl, h, Mono.refl⟩
  | some v =>
    cases v with
    | clos f' vs =>
      cases hfg : f' == g
      · exact ⟨s, G, by simp [hfg], by simp [hfg], h, Mono.refl⟩
      · cases hn : p.nul x
        · rw [rn_of hn]
          exact ⟨{ s with env := s.env.insert x (.clos f' (mergeOuts vs outs)) },
            { G with env := G.env.insert (ρ x) (.clos f' (mergeOuts vs outs)) },
            by simp [hfg, setVar], by simp [hfg, setVar], h.insert hp hn _, Mono.insert h.inv hn⟩
        · rw [h.nonul x hn] at hv; cases hv
    | _ => exact ⟨s, G, rfl, rfl, h, Mono.refl⟩

/-- After a call through a closure: the write-back of the `inout` arguments and the update of the
closure's captures keep the caller's frame related. -/
theorem clos_end (hp : Good p) (h : Rel p ρ st G) {c : Call} (hc : c.clean p = true)
    (hl : cv.length + c.args.length = f.params.length)
    (hstep : Step (capTargets G.next f cv.length ++
      (mask (f.params.drop cv.length) c.args).map fun a => a.inoutVar?.map ρ) (capAlloc f cv G) G')
    (hout : OutsOk outs (capTargets G.next f cv.length ++
      (mask (f.params.drop cv.length) c.args).map fun a => a.inoutVar?.map ρ) G')
    (s : St) (hs : s.env = st.env) (ho : s.out = G'.out) (g : String) :
    ∃ s1 s' G'', writeBack c.args ((ioO f.params outs).drop cv.length) s = .ok () s1 ∧
      updateCaps c.callee g ((ioO f.params outs).take cv.length) s1 = .ok () s' ∧
      updateCaps (rn p ρ c.callee) g (capOuts (capTargets G.next f cv.length) G') G' = .ok () G'' ∧
      Rel p ρ s' G'' ∧ Mono p ρ G G'' := by
  obtain ⟨hargs, hnd⟩ := Call.clean_via hc
  have hdl : (f.params.drop cv.length).length = c.args.length := by simp; omega
  have htl : (capTargets G.next f cv.length).length = cv.length := by simp [capTargets]; omega
  obtain ⟨ho1, ho2⟩ := All2.split hout
  rw [htl] at ho1 ho2
  have hml := mask_clean (f.params.drop cv.length) c.args hargs
  have hmn := (mask_sub (f.params.drop cv.length) c.args).nodup hnd
  have hw : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w)
      (mask (f.params.drop cv.length) c.args) (ioO (f.params.drop cv.length) (outs.drop cv.length)) :=
    All2.imp (fun a o hh x hx => hh (ρ x) (by simp [hx])) (outs_wb (outs_io ho2 (mask_conv (ρ := ρ) _ _ hdl)))
  obtain ⟨hrel, hm⟩ := wb_rel hp h hml hmn (step_alloc hstep) hw s hs ho
  have hcap : capOuts (capTargets G.next f cv.length) G' = (ioO f.params outs).take cv.length := by
    rw [ioO_take]; exact capOuts_eq _ ho1
  obtain ⟨s', G'', e1, e2, hrel', hm'⟩ := updateCaps_rel hp hrel c.callee g ((ioO f.params outs).take cv.length)
  refine ⟨_, s', G'', ?_, e1, by rw [hcap]; exact e2, hrel', hm.trans hm'⟩
  rw [writeBack_eq _ _ _ hargs, ioO_drop, foldl_mask]

theorem closEnd_weak (hw : e.weak = true) (hs : SigRel e e') :
    closEnd x g tc (.err e' s) = .err e' s := by
  cases e <;> simp [Sig.weak] at hw <;> simp only [SigRel] at hs
  all_goals first | (subst hs; rfl) | (obtain ⟨w, rfl⟩ := hs; rfl)

/-- The caller's side of a call through a closure, given callee runs that end the same way. -/
theorem clos_sim (hp : Good p) (h : Rel p ρ st G) {c : Call} (hc : c.clean p = true)
    (hl : cv.length + c.args.length = f.params.length)
    (hr : CallRel st.env (capTargets G.next f cv.length ++
      (mask (f.params.drop cv.length) c.args).map fun a => a.inoutVar?.map ρ) (capAlloc f cv G) r r') :
    Sim p ρ G (r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length))
        (closEnd (rn p ρ c.callee) g (capTargets G.next f cv.length) r') ∧
      NoBec (r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length)) := by
  cases r with
  | ok a s =>
    obtain ⟨v, outs⟩ := a
    cases r' with
    | err => exact hr.elim
    | ok v' G' =>
      obtain ⟨rfl, hs, ho, hout, hstep⟩ := hr
      obtain ⟨s1, s', G'', e0, e1, e2, hrel, hm⟩ := clos_end hp h hc hl hstep hout s hs ho g
      simp only [Res.catchThen, closRet, inoutOuts_eq, bind_apply, e0, e1, pure_apply, closEnd, e2,
        Res.andThen]
      exact ⟨Sim.ok hrel hm, noBec_ok⟩
  | err e s =>
    cases r' with
    | ok => exact hr.elim
    | err e' G' =>
      obtain ⟨ho, hr⟩ := hr
      cases hw : e.weak
      · rw [if_neg (by simp [hw])] at hr
        obtain ⟨v, outs, rfl, rfl, hs, hout, hstep⟩ := hr
        obtain ⟨s1, s', G'', e0, e1, e2, hrel, hm⟩ :=
          clos_end hp h hc hl hstep (failOuts_some hout) s hs ho g
        simp only [Res.catchThen, failV, closFailHandler, ioO_fail, bind_apply, e0, e1, throw_apply,
          closEnd, e2, Res.andThen]
        exact ⟨Sim.strongErr hrel hm rfl, fun _ _ _ e => by cases e⟩
      · rw [if_pos hw] at hr
        have : closFailHandler c g f cv.length e s = .err e s := by
          cases e <;> simp_all [Sig.weak, closFailHandler]
        simp only [Res.catchThen, this, closEnd_weak hw hr]
        exact ⟨Sim.weakErr hw hr ho, fun _ _ _ e' => by cases e'; simp [Sig.weak] at hw⟩

theorem viaTargets_ren (hargs : args.all (Arg.clean p) = true) :
    viaTargets f k (args.map (Arg.ren p ρ)) =
      (mask (f.params.drop k) args).map fun a => a.inoutVar?.map ρ := via_ren _ _ hargs

theorem sim_callFn_closNone (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = true)
    (h2 : closAt s c.callee = none) : MCall p st c (.err (.unsupported s!"`{c.callee}` is not a closure") s) :=
  fun ρ G hp h _ => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    exact ⟨_, .closNone e2 hv (by rw [Call.ren_via hv, closAt_ren h]; exact h2),
      Sim.weakErr rfl ⟨_, rfl⟩ h.out, fun _ _ _ e => by cases e⟩
  · cases h1

theorem sim_callFn_closUnknown (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = true)
    (h2 : closAt s c.callee = some (g, cv)) (h3 : closFn p g cv.length c.args = none) :
    MCall p st c (.err (.unsupported s!"closure of `{g}`") s) := fun ρ G hp h _ => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    exact ⟨_, .closUnknown e2 hv (by rw [Call.ren_via hv, closAt_ren h]; exact h2)
      ((closFn_ren (p := p) (ρ := ρ) c.args).trans h3), Sim.weakErr rfl ⟨_, rfl⟩ h.out,
      fun _ _ _ e => by cases e⟩
  · cases h1

theorem sim_callFn_clos (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = true)
    (h2 : closAt s c.callee = some (g, cv)) (h3 : closFn p g cv.length c.args = some f)
    (_ : YanCore.InvokeLoop p s.env f (cv ++ vs) s r) (ih : MInvoke p s.env f (cv ++ vs) s r) :
    MCall p st c (r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length)) :=
  fun ρ G hp h hc => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨hf, hl⟩ := closFn_some h3
    obtain ⟨r', h4, hr⟩ := ih _ (capAlloc f cv G) hp (hp.fns _ _ hf)
      (tgtOk_clos hp h hc (hp.fns _ _ hf) hl e1) h.inv.clean.capAlloc h.out
    obtain ⟨hs, hnb⟩ := clos_sim hp h hc hl hr (g := g)
    have h5 := Ref.CallFn.clos (c := Call.ren p ρ c) e2 hv (by rw [Call.ren_via hv, closAt_ren h]; exact h2)
      ((closFn_ren (p := p) (ρ := ρ) c.args).trans h3)
      (by rw [show (Call.ren p ρ c).args = c.args.map (Arg.ren p ρ) from rfl,
        viaTargets_ren (Call.clean_via hc).1]; exact h4)
    rw [Call.ren_via hv] at h5
    exact ⟨_, h5, hs, hnb⟩
  · cases h1

theorem sim_callFn_fn (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false) (h2 : builtin c vs = none)
    (h3 : p.fns[c.callee]? = some f) (_ : YanCore.InvokeLoop p s.env f vs s r)
    (ih : MInvoke p s.env f vs s r) :
    MCall p st c (r.catchThen (failHandler c f) (callRet c)) := fun ρ G hp h hc => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨r', h4, hr⟩ := ih _ G hp (hp.fns _ _ h3) (tgtOk_call hp h hc hv h3 e1) h.inv.clean h.out
    refine ⟨r', .fn e2 hv (by rw [builtin_ren hv]; exact h2) (by rw [Call.ren_callee hv]; exact h3)
      (by rw [targets_eq hp hc hv h3]; exact h4), call_sim hp h hc hv h3 hr,
      callRes_noBec hr.noBec⟩
  · cases h1

/-! ## The simulation: blocks, join points, statements -/

theorem SigRel.noJump (h : SigRel e e') (hj : ∀ k a, e ≠ .jump k a) : ∀ k a, e' ≠ .jump k a := by
  intro k a e2
  subst e2
  cases e <;> simp only [SigRel] at h
  all_goals first | (obtain ⟨w', h⟩ := h; cases h) | (cases h <;> exact hj _ _ rfl)

/-- A strong error of the copy semantics, simulated: the same signal and related states. -/
theorem Sim.strong {r' : Res α} (hs : Sim p ρ G (.err e s) r') (hw : e.weak = false) :
    ∃ t, r' = .err e t ∧ Rel p ρ s t ∧ Mono p ρ G t := by
  obtain ⟨h1, h2⟩ := hs
  cases r' with
  | ok => exact h1.elim
  | err e' t =>
    obtain ⟨he, hr⟩ := h1
    rw [if_neg (by simp [hw])] at hr
    refine ⟨t, ?_, hr, h2 hw⟩
    cases e <;> simp only [SigRel, Sig.weak] at he hw <;> first | (subst he; rfl) | cases hw

theorem Sim.okInv {r' : Res α} (hs : Sim p ρ G (.ok a s) r') : ∃ t, r' = .ok a t ∧ Rel p ρ s t ∧ Mono p ρ G t := by
  obtain ⟨h1, h2⟩ := hs
  cases r' with
  | err => exact h1.elim
  | ok a' t => obtain ⟨rfl, hr⟩ := h1; exact ⟨t, rfl, hr, h2 trivial⟩

theorem sim_execBlock_mk (_ : YanCore.ExecSeq p (blockJps b) st b r) (ih : MSeq p (blockJps b) st b r) :
    MBlock p st b r := fun ρ G io hp h hc => by
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io hp h hc (jpsOk_block b hc)
  exact ⟨r', .mk (by rw [blockJps_ren]; exact h1), hs, hb⟩

theorem sim_execSeq_nil : MSeq p jps st [] (.ok () st) := fun ρ G _ _ h _ _ =>
  ⟨_, by simp only [Block.ren]; exact .nil, Sim.ok h Mono.refl, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem sim_execSeq_jp (h1 : s.isJp = true) (_ : YanCore.ExecSeq p jps st ss r) (ih : MSeq p jps st ss r) :
    MSeq p jps st (s :: ss) r := fun ρ G io hp h hc hj => by
  simp only [Block.clean, Bool.and_eq_true] at hc
  obtain ⟨r', h2, hs, hb⟩ := ih ρ G io hp h hc.2 hj
  exact ⟨r', by simp only [Block.ren]; exact .jp (by rw [isJp_ren]; exact h1) h2, hs, hb⟩

theorem sim_execSeq_ok (h1 : s.isJp = false) (_ : YanCore.ExecStmt p st s (.ok () s1))
    (_ : YanCore.ExecSeq p jps s1 ss r) (ih1 : MStmt p st s (.ok () s1)) (ih2 : MSeq p jps s1 ss r) :
    MSeq p jps st (s :: ss) r := fun ρ G io hp h hc hj => by
  simp only [Block.clean, Bool.and_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ G io hp h hc.1
  obtain ⟨t, rfl, hr, hm⟩ := hs1.okInv
  obtain ⟨r', h3, hs, hb⟩ := ih2 ρ t io hp hr hc.2 hj
  exact ⟨r', by simp only [Block.ren]; exact .ok (by rw [isJp_ren]; exact h1) h2 h3, hs.mono hm, hb⟩

theorem sim_execSeq_err (h1 : s.isJp = false) (_ : YanCore.ExecStmt p st s (.err e s1))
    (h3 : ∀ k a, e ≠ .jump k a) (ih : MStmt p st s (.err e s1)) :
    MSeq p jps st (s :: ss) (.err e s1) := fun ρ G io hp h hc hj => by
  simp only [Block.clean, Bool.and_eq_true] at hc
  obtain ⟨r1, h2, hs, hb⟩ := ih ρ G io hp h hc.1
  cases r1 with
  | ok => exact hs.1.elim
  | err e' t =>
    exact ⟨_, by simp only [Block.ren]; exact .err (by rw [isJp_ren]; exact h1) h2 (SigRel.noJump hs.1.1 h3),
      hs, hb⟩

theorem sim_execSeq_jumpOk (h1 : s.isJp = false) (_ : YanCore.ExecStmt p st s (.err (.jump k args) s1))
    (_ : YanCore.RunJp p jps s1 k args (.ok () s2)) (_ : YanCore.ExecSeq p jps s2 ss r)
    (ih1 : MStmt p st s (.err (.jump k args) s1)) (ih2 : MJp p jps s1 k args (.ok () s2))
    (ih3 : MSeq p jps s2 ss r) : MSeq p jps st (s :: ss) r := fun ρ G io hp h hc hj => by
  simp only [Block.clean, Bool.and_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ G io hp h hc.1
  obtain ⟨t1, rfl, hr1, hm1⟩ := hs1.strong rfl
  obtain ⟨r2, h3, hs2, -⟩ := ih2 ρ t1 io hp hr1 hj
  obtain ⟨t2, rfl, hr2, hm2⟩ := hs2.okInv
  obtain ⟨r', h4, hs, hb⟩ := ih3 ρ t2 io hp hr2 hc.2 hj
  exact ⟨r', by simp only [Block.ren]; exact .jumpOk (by rw [isJp_ren]; exact h1) h2 h3 h4,
    hs.mono (hm1.trans hm2), hb⟩

theorem sim_execSeq_jumpErr (h1 : s.isJp = false) (_ : YanCore.ExecStmt p st s (.err (.jump k args) s1))
    (_ : YanCore.RunJp p jps s1 k args (.err e s2))
    (ih1 : MStmt p st s (.err (.jump k args) s1)) (ih2 : MJp p jps s1 k args (.err e s2)) :
    MSeq p jps st (s :: ss) (.err e s2) := fun ρ G io hp h hc hj => by
  simp only [Block.clean, Bool.and_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ G io hp h hc.1
  obtain ⟨t1, rfl, hr1, hm1⟩ := hs1.strong rfl
  obtain ⟨r2, h3, hs2, hb⟩ := ih2 ρ t1 io hp hr1 hj
  cases r2 with
  | ok => exact hs2.1.elim
  | err =>
    exact ⟨_, by simp only [Block.ren]; exact .jumpErr (by rw [isJp_ren]; exact h1) h2 h3,
      hs2.mono hm1, hb⟩

theorem sim_runJp_unknown (h1 : jps.lookup k = none) : MJp p jps st k args (.err (.jump k args) st) :=
  fun ρ G io _ h _ => ⟨_, .unknown (by rw [lookup_jpsRen, h1]; rfl), Sim.err h Mono.refl,
    BecOk.of_err fun _ _ _ e => by cases e⟩

theorem bind_rel {ps : List String} (hp : Good p) (h : Rel p ρ st G) (hn : ∀ x ∈ ps, p.nul x = false) (args : List Value) :
    Rel p ρ (bindSt (ps.zip args) st) (bindSt ((ps.map (rn p ρ)).zip args) G) ∧
      Mono p ρ G (bindSt ((ps.map (rn p ρ)).zip args) G) := by
  have hb : ∀ b ∈ ps.zip args, p.nul b.1 = false := fun b hb => hn _ (List.of_mem_zip hb).1
  rw [← renB_zip]
  exact ⟨h.bindEnv hp _ hb, Mono.bindEnv _ h.inv hb⟩

theorem sim_runJp_done (h1 : jps.lookup k = some (ps, body))
    (_ : YanCore.ExecBlock p (bindSt (ps.zip args) st) body r) (h3 : r.jump? = none)
    (ih : MBlock p (bindSt (ps.zip args) st) body r) : MJp p jps st k args r := fun ρ G io hp h hj => by
  obtain ⟨hn, hc⟩ := hj k ps body h1
  obtain ⟨hr, hm⟩ := bind_rel hp h hn args
  obtain ⟨r', h2, hs, hb⟩ := ih ρ _ io hp hr hc
  exact ⟨r', .done (by rw [lookup_jpsRen, h1]; rfl) h2 (by rw [← hs.1.jump, h3]), hs.mono hm, hb⟩

theorem sim_runJp_jump (h1 : jps.lookup k = some (ps, body))
    (_ : YanCore.ExecBlock p (bindSt (ps.zip args) st) body (.err (.jump k' a') s))
    (_ : YanCore.RunJp p jps s k' a' r) (ih1 : MBlock p (bindSt (ps.zip args) st) body (.err (.jump k' a') s))
    (ih2 : MJp p jps s k' a' r) : MJp p jps st k args r := fun ρ G io hp h hj => by
  obtain ⟨hn, hc⟩ := hj k ps body h1
  obtain ⟨hr, hm⟩ := bind_rel hp h hn args
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ _ io hp hr hc
  obtain ⟨t, rfl, hr1, hm1⟩ := hs1.strong rfl
  obtain ⟨r', h3, hs, hb⟩ := ih2 ρ t io hp hr1 hj
  exact ⟨r', .jump (by rw [lookup_jpsRen, h1]; rfl) h2 h3, hs.mono (hm.trans hm1), hb⟩

theorem sim_execStmt_let (_ : YanCore.EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.let_ m pat t r) (r1.andThen (letTail p pat)) := fun ρ G io hp h hc => by
  obtain ⟨r', h1, hs, hn⟩ := ih ρ G hp h hc
  exact ⟨_, .let_ h1, hs.andThen fun a _ _ hr _ => letTail_sim hp hr pat a,
    BecOk.of_err (hn.andThen fun a s => letTail_noBec pat a s)⟩

theorem sim_execStmt_assign (_ : YanCore.EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.assign pl r) (r1.andThen (assignTail pl)) := fun ρ G io hp h hc => by
  obtain ⟨r', h1, hs, hn⟩ := ih ρ G hp h hc
  exact ⟨_, .assign h1, hs.andThen fun a _ _ hr _ => assignTail_sim hp hr pl a,
    BecOk.of_err (hn.andThen fun a s => assignTail_noBec pl a s)⟩

theorem sim_execStmt_assert (_ : YanCore.EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.assert r) (r1.andThen assertTail) := fun ρ G io hp h hc => by
  obtain ⟨r', h1, hs, hn⟩ := ih ρ G hp h hc
  exact ⟨_, .assert h1, hs.andThen fun a _ _ hr _ => assertTail_sim hr a,
    BecOk.of_err (hn.andThen fun a s => assertTail_noBec a s)⟩

theorem sim_execStmt_rhs (_ : YanCore.EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.rhs r) (r1.andThen fun _ => pure ()) := fun ρ G io hp h hc => by
  obtain ⟨r', h1, hs, hn⟩ := ih ρ G hp h hc
  exact ⟨_, .rhs h1, hs.andThen fun _ _ _ hr _ => Sim.ok hr Mono.refl,
    BecOk.of_err (hn.andThen fun _ _ => noBec_ok)⟩

theorem cond_ro (hp : Good p) (h : Rel p ρ st G) (c : Atom) :
    RO ((atomValue p c >>= asBool) st) ((atomValue p (Atom.ren p ρ c) >>= asBool) G) st G :=
  RO.bind (atomValue_ren hp h c) fun v => asBool_ro v

theorem sim_execStmt_ifErr (h1 : (atomValue p c >>= asBool) st = .err e s) :
    MStmt p st (.if_ c t el) (.err e s) := fun ρ G io hp h _ => by
  rcases cond_ro hp h c with ⟨v, e1, -⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
  · cases h1
    exact ⟨_, .ifErr e2, Sim.weakErr rfl ⟨w', rfl⟩ h.out, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem sim_execStmt_ifTrue (h1 : (atomValue p c >>= asBool) st = .ok true s)
    (_ : YanCore.ExecBlock p s t r) (ih : MBlock p s t r) :
    MStmt p st (.if_ c t el) r := fun ρ G io hp h hc => by
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  rcases cond_ro hp h c with ⟨v, e1, e2⟩ | ⟨w, w', e1, -⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨r', h2, hs, hb⟩ := ih ρ G io hp h hc.1
    exact ⟨r', .ifTrue e2 h2, hs, hb⟩
  · cases h1

theorem sim_execStmt_ifFalse (h1 : (atomValue p c >>= asBool) st = .ok false s)
    (_ : YanCore.ExecBlock p s el r) (ih : MBlock p s el r) :
    MStmt p st (.if_ c t el) r := fun ρ G io hp h hc => by
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  rcases cond_ro hp h c with ⟨v, e1, e2⟩ | ⟨w, w', e1, -⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨r', h2, hs, hb⟩ := ih ρ G io hp h hc.2
    exact ⟨r', .ifFalse e2 h2, hs, hb⟩
  · cases h1

theorem sim_execStmt_matchErr (h1 : atomValue p a st = .err e s) :
    MStmt p st (.match_ a arms) (.err e s) := fun ρ G io hp h _ => by
  rcases atomValue_ren hp h a with ⟨v, e1, -⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
  · cases h1
    exact ⟨_, .matchErr e2, Sim.weakErr rfl ⟨w', rfl⟩ h.out, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem sim_execStmt_matchArm (h1 : atomValue p a st = .ok v s) (h2 : selectArm p arms v = some (bs, b))
    (_ : YanCore.ExecBlock p (bindSt bs s) b r) (ih : MBlock p (bindSt bs s) b r) :
    MStmt p st (.match_ a arms) r := fun ρ G io hp h hc => by
  rcases atomValue_ren hp h a with ⟨v', e1, e2⟩ | ⟨w, w', e1, -⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨hcb, q, hq⟩ := selectArm_mem h2 hc
    have hb := matchPat_nonul q v bs hq
    obtain ⟨r', h3, hs, hbo⟩ := ih ρ _ io hp (h.bindEnv hp bs hb) hcb
    refine ⟨r', .matchArm e2 ?_ h3, hs.mono (Mono.bindEnv bs h.inv hb), hbo⟩
    rw [selectArm_ren (fun x hx => h.inv.nnul hp hx), h2]; rfl
  · cases h1

theorem sim_execStmt_matchNone (h1 : atomValue p a st = .ok v s) (h2 : selectArm p arms v = none) :
    MStmt p st (.match_ a arms) (.err (.panic "unreachable") s) := fun ρ G io hp h _ => by
  rcases atomValue_ren hp h a with ⟨v', e1, e2⟩ | ⟨w, w', e1, -⟩ <;> rw [e1] at h1
  · cases h1
    refine ⟨_, .matchNone e2 ?_, Sim.panic h.out, BecOk.of_err fun _ _ _ e => by cases e⟩
    rw [selectArm_ren (fun x hx => h.inv.nnul hp hx), h2]; rfl
  · cases h1

theorem sim_execStmt_loop (_ : YanCore.LoopIter p st l body r) (ih : MLoop p st l body r) :
    MStmt p st (.loop l body) r := fun ρ G io hp h hc => by
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io hp h hc
  exact ⟨r', .loop h1, hs, hb⟩

theorem sim_execStmt_par (_ : YanCore.ExecPar p st bs r) (ih : MPar p st bs r) :
    MStmt p st (.par bs) r := fun ρ G io hp h hc => by
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io hp h hc
  exact ⟨r', .par h1, hs, hb⟩

theorem sim_execStmt_simple (hc : s.compound = false) : MStmt p st s (simpleStmt p s st) :=
  fun ρ G io hp h hcl =>
    ⟨_, .simple ((compound_ren s).trans hc), simpleStmt_sim hp h s hc, simpleStmt_bec s hcl⟩

theorem BecOk.cast {α β} {e : Sig} {s : St} (h : BecOk p io (.err e s : Res α)) :
    BecOk p io (.err e s : Res β) := fun g gargs t e' => h g gargs t (by cases e'; rfl)

theorem sim_loopIter_again (_ : YanCore.ExecBlock p st body r1) (h2 : loopStep l r1 = .ok true s)
    (_ : YanCore.LoopIter p s l body r) (ih1 : MBlock p st body r1) (ih2 : MLoop p s l body r) :
    MLoop p st l body r := fun ρ G io hp h hc => by
  obtain ⟨r1', h1, hs1, -⟩ := ih1 ρ G io hp h hc
  have hl := loopStep_sim hs1 l
  rw [h2] at hl
  obtain ⟨t, e, hr, hm⟩ := hl.okInv
  obtain ⟨r', h3, hs, hb⟩ := ih2 ρ t io hp hr hc
  exact ⟨r', .again h1 e h3, hs.mono hm, hb⟩

theorem sim_loopIter_exit (_ : YanCore.ExecBlock p st body r1) (h2 : loopStep l r1 = .ok false s)
    (ih1 : MBlock p st body r1) : MLoop p st l body (.ok () s) := fun ρ G io hp h hc => by
  obtain ⟨r1', h1, hs1, -⟩ := ih1 ρ G io hp h hc
  have hl := loopStep_sim hs1 l
  rw [h2] at hl
  obtain ⟨t, e, hr, hm⟩ := hl.okInv
  exact ⟨_, .exit h1 e, Sim.ok hr hm, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem sim_loopIter_err (_ : YanCore.ExecBlock p st body r1) (h2 : loopStep l r1 = .err e s)
    (ih1 : MBlock p st body r1) : MLoop p st l body (.err e s) := fun ρ G io hp h hc => by
  obtain ⟨r1', h1, hs1, hb1⟩ := ih1 ρ G io hp h hc
  have hl := loopStep_sim hs1 l
  have hb := loopStep_bec hb1 l
  rw [h2] at hl hb
  cases e2 : loopStep l r1' with
  | ok => rw [e2] at hl; exact hl.1.elim
  | err e' t => rw [e2] at hl; exact ⟨_, .err h1 e2, hl, hb.cast⟩

theorem sim_execPar_nil : MPar p st [] (.ok () st) := fun ρ G io _ h _ =>
  ⟨_, by simp only [Stmt.renBranches]; exact .nil, Sim.ok h Mono.refl, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem sim_execPar_err (_ : YanCore.ExecBlock p st b (.err e s)) (ih : MBlock p st b (.err e s)) :
    MPar p st (b :: bs) (.err e s) := fun ρ G io hp h hc => by
  simp only [Stmt.cleanBranches, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io hp h hc.1
  cases r' with
  | ok => exact hs.1.elim
  | err => exact ⟨_, by simp only [Stmt.renBranches]; exact .err h1, hs, hb⟩

theorem sim_execPar_ok (_ : YanCore.ExecBlock p st b (.ok () s)) (_ : YanCore.ExecPar p s bs r)
    (ih1 : MBlock p st b (.ok () s)) (ih2 : MPar p s bs r) : MPar p st (b :: bs) r := fun ρ G io hp h hc => by
  simp only [Stmt.cleanBranches, Bool.and_eq_true] at hc
  obtain ⟨r1, h1, hs1, -⟩ := ih1 ρ G io hp h hc.1
  obtain ⟨t, rfl, hr, hm⟩ := hs1.okInv
  obtain ⟨r', h2, hs, hb⟩ := ih2 ρ t io hp hr hc.2
  exact ⟨r', by simp only [Stmt.renBranches]; exact .ok h1 h2, hs.mono hm, hb⟩

/-! ## Function bodies -/

theorem fnClean_parts {f : Fn} (hf : f.clean p = true) :
    f.requires.all (Rhs.clean p) = true ∧ f.ensures.all (Rhs.clean p) = true ∧
      Block.clean p f.inouts f.body = true := by
  simp only [Fn.clean, Bool.and_eq_true] at hf
  exact ⟨hf.1.1.2, hf.1.2, hf.2⟩

theorem Sim.parts {r r' : Res Unit} (hs : Sim p ρ G r r') :
    OSigRel r.sig r'.sig ∧ r.st.out = r'.st.out ∧ (OStrong r.sig → Rel p ρ r.st r'.st ∧ Mono p ρ G r'.st) := by
  obtain ⟨h1, h2⟩ := hs
  cases r with
  | ok a s =>
    cases r' with
    | err => exact h1.elim
    | ok b t => exact ⟨trivial, h1.2.out, fun _ => ⟨h1.2, h2 trivial⟩⟩
  | err e s =>
    cases r' with
    | ok => exact h1.elim
    | err e' t =>
      obtain ⟨hse, hr⟩ := h1
      refine ⟨hse, ?_, fun hw => ?_⟩
      · by_cases hw : e.weak = true
        · rw [if_pos hw] at hr; exact hr
        · rw [if_neg hw] at hr; exact hr.out
      · have hw' : ¬ e.weak = true := by simp only [OStrong, Res.sig] at hw; simp [hw]
        rw [if_neg hw'] at hr; exact ⟨hr, h2 hw⟩

theorem BecOk.of_sig {r : Res Unit} (h : BecOk p io r) (e : r.sig = some x) : BecOk p io (.err x r.st : Res Unit) := by
  cases r with
  | ok => cases e
  | err e' s => cases e; exact h

theorem SigRel.plain (h : SigRel e e') (hp : e.plain = true) : e'.plain = true := by
  cases e <;> simp only [SigRel] at h <;> first | (obtain ⟨w, rfl⟩ := h; rfl) | (subst h; exact hp)

theorem Step.trans (h1 : Step tgt G0 G) (h2 : Step tgt G G') : Step tgt G0 G' :=
  ⟨Nat.le_trans h1.next h2.next, fun z hz => h2.grow z (h1.grow z hz),
   fun z hz ht => by rw [h2.keep z (hz.mono h1.next) ht, h1.keep z hz ht], h2.clean⟩

theorem CallRel.lift (hs : Step tgt G0 G) (h : CallRel saved tgt G r r') : CallRel saved tgt G0 r r' := by
  cases r with
  | ok a s =>
    obtain ⟨v, outs⟩ := a
    cases r' with
    | ok v' G' => obtain ⟨e1, e2, e3, e4, e5⟩ := h; exact ⟨e1, e2, e3, e4, hs.trans e5⟩
    | err => exact h.elim
  | err e s =>
    cases r' with
    | ok => exact h.elim
    | err e' G' =>
      obtain ⟨ho, h⟩ := h
      refine ⟨ho, ?_⟩
      by_cases hw : e.weak = true
      · rw [if_pos hw] at h ⊢; exact h
      · rw [if_neg hw] at h ⊢
        obtain ⟨v, outs, e1, e2, e3, e4, e5⟩ := h
        exact ⟨v, outs, e1, e2, e3, e4, hs.trans e5⟩

/-- The arguments of a `become` sit at the targets of the call it replaces. -/
theorem bec_tgt {s : St} {m : Nat} : ∀ (ps : List Param) (ts : List (Option String)) (gargs : List Value)
    (gps : List Param),
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) ps ts →
    OutsOk (ps.map fun q => if q.conv == .inout then s.env[q.name]? else none) ts G →
    All2 (fun (xa : Option String × Value) (q : Param) => ∀ y, xa.1 = some y →
      q.conv = .inout ∧ s.env[y]? = some xa.2)
      ((ps.map fun q => if q.conv == .inout then some q.name else none).zip gargs) gps →
    gargs.length = ps.length → (∀ k, some k ∈ ts → Keyed k m) →
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) gps ts ∧
    All2 (fun (a : Value) (t : Option String) => ∀ k, t = some k → Keyed k m ∧ G.env[k]? = some a) gargs ts
  | [], [], [], [], _, _, _, _, _ => ⟨trivial, trivial⟩
  | [], [], [], _ :: _, _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _, _ => h.elim
  | [], _ :: _, _, _, h, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _ => h.elim
  | q :: ps, t :: ts, a :: gargs, g :: gps, ⟨h1, h2⟩, ⟨o1, o2⟩, ⟨b1, b2⟩, hl, hk => by
    obtain ⟨ih1, ih2⟩ := bec_tgt ps ts gargs gps h2 o2 b2 (by simpa using hl)
      fun k hm => hk k (List.mem_cons_of_mem _ hm)
    refine ⟨⟨fun ht => ?_, ih1⟩, ⟨fun k e => ?_, ih2⟩⟩
    · exact (b1 q.name (by simp [h1 ht])).1
    · subst e
      have hq := h1 rfl
      obtain ⟨w, hw, hg⟩ := o1 k rfl
      have hb := (b1 q.name (by simp [hq])).2
      simp only [hq, beq_self_eq_true, ↓reduceIte] at hw
      refine ⟨hk k List.mem_cons_self, ?_⟩
      rw [hg, ← hw, hb]

theorem sim_invokeLoop_requiresErr (_ : YanCore.CheckAll p (frame f args st) f.requires (.err e s))
    (ih : MCheck p (frame f args st) f.requires (.err e s)) : MInvoke p saved f args st (abort f saved e s) :=
  fun tgt G hp hf ht hc ho => by
  obtain ⟨hreq, -, -⟩ := fnClean_parts hf
  have hr := enter_rel hp hf ht hc ho
  have hF := enter_frame hp hf ht hc (ht.val.length.trans ht.conv.length.symm) ho
  obtain ⟨r1, h1, hs1⟩ := ih _ _ hp hr hreq
  obtain ⟨hsig, hout, hstr⟩ := hs1.parts
  cases r1 with
  | ok => exact hsig.elim
  | err e' t =>
    exact ⟨_, .requiresErr h1, abort_call hf ht.conv hout hsig fun hw =>
      let ⟨a, b⟩ := hstr hw; ⟨a, hF.mono b a.inv.clean⟩⟩

theorem sim_invokeLoop_body (_ : YanCore.CheckAll p (frame f args st) f.requires (.ok () s))
    (_ : YanCore.ExecBlock p s f.body r) (_ : YanCore.AfterBody p saved f r.sig r.st r')
    (ih1 : MCheck p (frame f args st) f.requires (.ok () s)) (ih2 : MBlock p s f.body r)
    (ih3 : MAfter p saved f r.sig r.st r') : MInvoke p saved f args st r' := fun tgt G hp hf ht hc ho => by
  obtain ⟨hreq, -, hbody⟩ := fnClean_parts hf
  have hr := enter_rel hp hf ht hc ho
  have hF := enter_frame hp hf ht hc (ht.val.length.trans ht.conv.length.symm) ho
  obtain ⟨r1, h1, hs1⟩ := ih1 _ _ hp hr hreq
  obtain ⟨t, rfl, hrt, hmt⟩ := hs1.okInv
  obtain ⟨rb, h2, hsb, hbec⟩ := ih2 _ _ _ hp hrt hbody
  obtain ⟨hsig, hout, hstr⟩ := hsb.parts
  obtain ⟨r'', h3, hcr⟩ := ih3 tgt G rb.st rb.sig hp hf ht.conv ht.nodup hsig hout
    (fun hs => let ⟨a, b⟩ := hstr hs; ⟨a, (hF.mono hmt hrt.inv.clean).mono b a.inv.clean⟩)
    (fun _ _ e => hbec.of_sig e)
  exact ⟨r'', .body h1 h2 h3, hcr⟩

theorem sim_afterBody_become (h1 : p.fns[g]? = some g') (_ : YanCore.InvokeLoop p saved g' gargs st r)
    (ih : MInvoke p saved g' gargs st r) : MAfter p saved f (some (.become g gargs)) st r :=
  fun tgt G0 G sig' hp hf hconv hnd hsig ho hst hbec => by
  cases sig' with
  | none => exact hsig.elim
  | some e' =>
    simp only [OSigRel, SigRel] at hsig
    subst hsig
    obtain ⟨hr, hF⟩ := hst rfl
    obtain ⟨hl, hb⟩ := hbec g gargs rfl g gargs st rfl g' h1
    obtain ⟨-, hout⟩ := outsOk_frame hf hconv hr hF
    obtain ⟨hc', hv⟩ := bec_tgt f.params tgt gargs g'.params hconv hout hb
      (hl.symm.trans (by simp [Fn.inouts])) fun k hk => (hF.keyed k hk).mono (Nat.le_of_lt hF.next)
    obtain ⟨r', h2, hcr⟩ := ih tgt G hp (hp.fns g g' h1) ⟨hc', hv, hnd⟩ hF.clean ho
    exact ⟨r', .become h1 h2, hcr.lift hF.step⟩

theorem sim_afterBody_becomeUnknown (h1 : p.fns[g]? = none) :
    MAfter p saved f (some (.become g gargs)) st
      (.err (.unsupported s!"become to `{g}`") (withEnv saved st)) :=
  fun tgt G0 G sig' _ _ _ _ hsig ho _ _ => by
  cases sig' with
  | none => exact hsig.elim
  | some e' =>
    simp only [OSigRel, SigRel] at hsig
    subst hsig
    exact ⟨_, .becomeUnknown h1, ho, by simp [Sig.weak, SigRel]⟩

theorem sim_afterBody_ret (h1 : sig = none ∨ ∃ v, sig = some (.ret v))
    (_ : YanCore.CheckAll p (setOut (retValue sig) st) f.ensures r)
    (ih : MCheck p (setOut (retValue sig) st) f.ensures r) :
    MAfter p saved f sig st (r.elim (abort f saved) fun _ => leave f saved (retValue sig)) :=
  fun tgt G0 G sig' hp hf hconv _ hsig _ hst _ => by
  obtain ⟨-, hens, -⟩ := fnClean_parts hf
  have e1 : sig' = sig := by
    rcases h1 with rfl | ⟨v, rfl⟩ <;> cases sig' <;> simp only [OSigRel, SigRel] at hsig <;>
      first | rfl | rw [hsig]
  subst e1
  obtain ⟨hr, hF⟩ := hst (by rcases h1 with rfl | ⟨v, rfl⟩ <;> simp [OStrong, Sig.weak])
  have hx := out_nnul hf
  obtain ⟨r', h2, hs⟩ := ih _ _ hp (hr.insert hp hx _) hens
  exact ⟨_, .ret h1 (by rw [rn_of hx]; exact h2), ret_call hf hconv hr hF _ hs⟩

theorem sim_afterBody_abort (h1 : s.plain = true) : MAfter p saved f (some s) st (abort f saved s st) :=
  fun tgt G0 G sig' _ hf hconv _ hsig ho hst _ => by
  cases sig' with
  | none => exact hsig.elim
  | some e' => exact ⟨_, .abort (hsig.plain h1), abort_call hf hconv ho hsig hst⟩

/-! ## The theorem -/

theorem sim_invokeLoop (h : YanCore.InvokeLoop p saved f args st r) : MInvoke p saved f args st r :=
  YanCore.InvokeLoop.rec
    (motive_1 := fun p saved f args st r _ => MInvoke p saved f args st r)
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
    sim_invokeLoop_requiresErr sim_invokeLoop_body
    sim_afterBody_become sim_afterBody_becomeUnknown sim_afterBody_ret sim_afterBody_abort
    sim_checkAll_nil sim_checkAll_err sim_checkAll_notBool sim_checkAll_false sim_checkAll_true
    sim_callFn_argsErr sim_callFn_builtin sim_callFn_unknown sim_callFn_fn
    sim_callFn_closNone sim_callFn_closUnknown sim_callFn_clos
    sim_evalRhs_call sim_evalRhs_prop sim_evalRhs_try sim_evalRhs_simple
    sim_execBlock_mk
    sim_execSeq_nil sim_execSeq_jp sim_execSeq_ok sim_execSeq_err sim_execSeq_jumpOk sim_execSeq_jumpErr
    sim_runJp_unknown sim_runJp_done sim_runJp_jump
    sim_execStmt_let sim_execStmt_assign sim_execStmt_ifErr sim_execStmt_ifTrue sim_execStmt_ifFalse
    sim_execStmt_matchErr sim_execStmt_matchArm sim_execStmt_matchNone sim_execStmt_loop sim_execStmt_par
    sim_execStmt_assert sim_execStmt_rhs sim_execStmt_simple
    sim_loopIter_again sim_loopIter_exit sim_loopIter_err
    sim_execPar_nil sim_execPar_err sim_execPar_ok
    h

/-- Two runs agree: the same outcome and output, where two `unsupported` outcomes agree whatever
they name. -/
def OutcomeRel : Outcome × Array String → Outcome × Array String → Prop
  | (.unsupported _, out), (.unsupported _, out') => out' = out
  | o, o' => o' = o

theorem OutcomeRel.refl (o : Outcome × Array String) : OutcomeRel o o := by
  obtain ⟨o, out⟩ := o; cases o <;> simp [OutcomeRel]

theorem outcome_rel (h : CallRel saved tgt G r r') : OutcomeRel (outcome r) (outcome r') := by
  cases r with
  | ok a s =>
    obtain ⟨v, outs⟩ := a
    cases r' with
    | ok v' G' => obtain ⟨-, -, ho, -⟩ := h; simp [outcome, OutcomeRel, ho]
    | err => exact h.elim
  | err e s =>
    cases r' with
    | ok => exact h.elim
    | err e' G' =>
      obtain ⟨ho, h⟩ := h
      cases hw : e.weak
      · rw [if_neg (by simp [hw])] at h
        obtain ⟨v, outs, rfl, rfl, -⟩ := h
        simp [outcome, OutcomeRel, ho]
      · rw [if_pos hw] at h
        cases e <;> simp only [Sig.weak, reduceCtorEq] at hw <;> simp only [SigRel] at h <;>
          first | (obtain ⟨w, rfl⟩ := h; simp [outcome, OutcomeRel, ho]) | (subst h; simp [outcome, OutcomeRel, ho])

theorem all2_none {R : α → Option String → Prop} (h : ∀ a, R a none) :
    ∀ (l : List α) (ps : List Param), l.length = ps.length → All2 R l (ps.map fun _ => none)
  | [], [], _ => trivial
  | a :: l, _ :: ps, hl => ⟨h a, all2_none h l ps (by simpa using hl)⟩
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl

theorem tgtOk_main (f : Fn) : TgtOk f (mainArgs f) (f.params.map fun _ => none) {} where
  conv := all2_none (fun _ e => absurd e (by simp)) f.params f.params rfl
  val := all2_none (fun _ _ e => by cases e) (mainArgs f) f.params (by simp [mainArgs])
  nodup := by
    have : (f.params.map fun _ => (none : Option String)).filterMap id = [] :=
      List.filterMap_eq_nil_iff.2 fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha; rfl
    rw [this]; exact List.nodup_nil

theorem clean_empty : Clean ({} : St) := fun z h => by simp at h

/-- T2: a run of a clean module under copy-in, copy-out is a run under the reference semantics
with the same outcome and output. -/
theorem t2 (hp : Good (Prog.ofModule m)) (h : YanCore.RunsTo m o) : ∃ o', RunsTo m o' ∧ OutcomeRel o o' := by
  cases h with
  | noMain hf => exact ⟨_, .noMain hf, OutcomeRel.refl _⟩
  | main hf h =>
    obtain ⟨r', h', hr⟩ := sim_invokeLoop h _ {} hp (hp.fns _ _ hf) (tgtOk_main _) clean_empty rfl
    exact ⟨_, .main hf h', outcome_rel hr⟩

theorem good_of_typeOk (h : m.typeOk = true) (hc : m.clean = true) : Good (Prog.ofModule m) := by
  simp only [Module.typeOk, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Module.clean, List.all_eq_true] at hc
  obtain ⟨⟨hsh, -⟩, _⟩ := h
  refine ⟨fun x hx => ?_, fun g f hg => ?_⟩
  · simp only [Prog.nul, beq_iff_eq] at hx
    rcases foldl_insert_mem (key := Shape.name) (val := fun s => s.fields.map (·.1)) m.shapes {} hx with
      ⟨a, ha, rfl, -⟩ | h
    · simpa using (hsh a ha).2
    · simp at h
  · rcases foldl_insert_mem (key := Fn.name) (val := id) m.fns {} hg with ⟨a, ha, _, rfl⟩ | h
    · exact hc a ha
    · simp at h

/-- T2 for a well-typed clean module, whose closures capture by copy: it runs the same way under
both semantics. -/
theorem t2_typed (hm : m.typeOk = true) (hc : m.clean = true) (h : YanCore.RunsTo m o) :
    ∃ o', RunsTo m o' ∧ OutcomeRel o o' :=
  t2 (good_of_typeOk hm hc) h

end YanCore.Ref
