import YanCore.Ref
import YanCore.Safety

/-! T2, no observable aliasing (formal core, phase 2).

`YanCore.Sem` passes `inout` by copy-in, copy-out; `YanCore.Ref` passes a pointer into one store.
For a program whose calls obey the law of exclusivity and whose `become`s pass `inout` in place
(`Fn.clean`), every run of the first is a run of the second with the same outcome and output:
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

/-- The renaming of a live frame: every variable to a location of a frame started before the
store's next one, distinct variables to distinct locations; no location of a later frame used. -/
structure Inv (p : Prog) (ρ : String → String) (G : St) : Prop where
  range : ∀ x, p.nul x = false → Keyed (ρ x) G.next
  inj : ∀ x y, p.nul x = false → p.nul y = false → ρ x = ρ y → x = y
  fresh : ∀ m y, G.next ≤ m → G.env[key m y]? = none

/-- A frame `st` of the copy semantics and the store `G`, seen through `ρ`. -/
structure Rel (p : Prog) (ρ : String → String) (st G : St) : Prop where
  out : st.out = G.out
  env : ∀ x, st.env[x]? = G.env[rn p ρ x]?
  nonul : ∀ x, p.nul x = true → st.env[x]? = none
  inv : Inv p ρ G

def _root_.YanCore.Sig.weak : Sig → Bool
  | .panic _ | .unsupported _ => true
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

theorem Inv.with_env (h : Inv p ρ G) (hf : ∀ m y, G.next ≤ m → env[key m y]? = none) :
    Inv p ρ { G with env := env } := ⟨h.range, h.inj, hf⟩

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
  inv := h.inv.with_env fun m y hm => by
    rw [getElem?_insert_env, if_neg (h.inv.ne_fresh hx hm)]; exact h.inv.fresh m y hm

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
    have hi : Inv p ρ { G with env := G.env.insert (ρ x) v } := h.with_env fun m y hm => by
      rw [getElem?_insert_env, if_neg (h.ne_fresh hx hm)]; exact h.fresh m y hm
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

theorem evalArgs_ren (hp : Good p) (h : Rel p ρ st G) (args : List Arg) :
    RO (evalArgs p args st) (evalArgs p (args.map (Arg.ren p ρ)) G) st G := by
  simp only [evalArgs, mapM_map]
  refine mapM_ro fun a _ => ?_
  cases a with
  | val k a => exact atomValue_ren hp h a
  | cap n => exact getVar_ren h n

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

end YanCore.Ref
