import YanCore.RefRet
import YanCore.NoJump
import YanCore.VKeep
import YanCore.RefViewsC
import YanCore.Safety

/-! T2, no observable aliasing (formal core, phase 2).

`YanCore.Sem` passes `inout` by copy-in, copy-out; `YanCore.Ref` passes a pointer into one store.
For a program whose calls obey the law of exclusivity, by-reference captures of closure arguments
included, whose `become`s pass `inout` in place, and whose closures passed on capture by copy or
go by reference to a parameter the callee keeps (`Fn.clean`), every run of the first is a run of
the second with the same outcome and output: no program can tell the two apart (`t2`). With T1,
a well-typed module runs the same way under both (`t2_typed`).

The proof is a simulation by rule induction over `YanCore.Sem`. A frame of the copy semantics
and the store of the reference semantics agree through the frame's renaming `ρ` (`Rel`): each
variable's value is the value at its location. A callee changes only its own frame's locations,
the caller's locations it was passed, and fresh ones (`Mono`, `CallRel`).

A closure passed on by reference leaves an entry in the pointer table at the parameter's
location (`St.ptrs`). The invariant keeps the table clean and each entry in sync: the closure at
the parameter holds, at each recorded position, the value at the recorded location, and the
recorded locations are distinct and are no variable of the frame (`Inv`, `SyncAt`, `PClean`). A
callee keeps such a parameter (`Fn.keeps`), so every statement still to run leaves it alone
(`Kept`); the motives carry that, and a call through the parameter, which writes the caller's
locations, resyncs the entry with the closure's write-back. A call records its entries at the callee's
new frame only, each at a parameter the callee keeps (`EntOk`), and the caller's write-back of each closure argument then matches the final
values at the captured locations (`CallRel`, `PtrOuts`).

A view `let` records an entry in the view table (`St.views`): the view's location, its source's
location and a char range. The invariant keeps each entry's location holding the slice of its
source's current value (`Inv.vsync`), with its source a variable of the frame or a location of an
older frame that no variable of the frame names or points at (`Inv.vsrc`, `Foreign`), and no
capture location in the table (`Inv.pview`). A clean block writes neither a view nor its source
once the view is made (`Block.clean`, `Fn.viewsClean`), so the statements still to run keep the
entry (`VMark`, `Kept`). A direct call copies the entry of each view it passes to a `let`
parameter of type `StrView`, and records what a view of each string it passes to a `let`
parameter of type `Str` in the `from` clause covers, at the parameter's new location (`callSt`,
`VEntOk`); the callee keeps such a parameter (`Fn.borrows`), and its source is the caller's,
which the callee cannot reach, so the entry holds for the whole call. As a body ends, no target
of the frame is a view and every view in use is one the body makes (`VFrame`), so the caller's
views are untouched.

A `ret` hands back the returned variable's entry with its value (`St.rview`), which is no part of
`Rel` (`Rel.rview`, `CallRel.setRview`). Where that entry's source is a location of an older
frame and no target, the frame can neither name nor write it, so the `ensures` clauses leave it,
and the call ends with the entry in sync with its value (`RetIn`, `retSync_ret`, `RetSync`). A
direct call keeps only an entry whose source a `from` parameter borrows (`retEntry`), which is
such a location (`VEntOk`), so its value is the chars the entry covers (`retOk_fn`, `RetOk`), and
`let x = g(...)` records the entry at `x` in sync (`callEntry`, `let_call_sim`). -/

namespace YanCore.Ref

open M

set_option maxHeartbeats 400000

variable {p : Prog} {ρ : String → String} {L L' : String → Prop} {st G G' G'' : St}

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

/-- `z` is one of the capture locations recorded at `k`. -/
def PtrAt (G : St) (k z : String) : Prop :=
  ∃ (g : String) (ls : List (Option String)), G.ptrs[k]? = some (g, ls) ∧ some z ∈ ls

/-- The pointer table: entries at locations of frames started before the next one, capture
locations there too, and no entry at a capture location. -/
structure PClean (G : St) (m : Nat) : Prop where
  keys : ∀ k, (G.ptrs[k]?).isSome → Keyed k m
  ptrs : ∀ k z, PtrAt G k z → Keyed z G.next ∧ G.ptrs[z]? = none

/-- The closure at `k`, where `k` has an entry, is of the entry's function and holds at each
recorded position the value at the recorded location. -/
def SyncAt (G : St) (k : String) : Prop :=
  ∀ (g : String) (ls : List (Option String)), G.ptrs[k]? = some (g, ls) → ∃ cv, G.env[k]? = some (.clos g cv) ∧
    ∀ (i : Nat) (l : String), ls[i]? = some (some l) → G.env[l]? = cv[i]?

/-- The variable at `k`, where `k` has a view entry, holds the chars the entry covers of its
source's current value, which is a string: as its only string item (`Value.strItem`), the view
itself or the view item of a one-view tuple (#3806 item 2). -/
def VSyncAt (G : St) (k : String) : Prop :=
  ∀ e : String × Nat × Nat, G.views[k]? = some e → ∃ s, G.env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧
    e.2.2 ≤ s.length ∧ (G.env[k]?).bind Value.strItem = some (sub s e.2.1 e.2.2)

/-- A location the frame can neither name nor write: of a frame started before the store's next
one, and no variable's location or capture location of a variable's entry. The source of a view
a caller passed in is one (4.5). -/
def Foreign (p : Prog) (ρ : String → String) (G : St) (z : String) : Prop :=
  Keyed z G.next ∧ ∀ y, p.nul y = false → z ≠ ρ y ∧ ¬PtrAt G (ρ y) z

/-- The renaming of a live frame: every variable to a location of a frame started before the
store's next one, distinct variables to distinct locations; no location of a later frame used.
A variable whose location has an entry holds a closure in sync with the entry's capture
locations, which are distinct, and no variable's location. A variable whose location has a view
entry holds the chars it covers of its source, which is a variable of the frame or a location the
frame can neither name nor write; no capture location has a view entry. A variable that may
hold a view (`Prog.mv`) keeps that mark at its location, and has no entry, whose capture
locations may hold none either (#3562 step 4b). -/
structure Inv (p : Prog) (L : String → Prop) (ρ : String → String) (G : St) : Prop where
  range : ∀ x, p.nul x = false → Keyed (ρ x) G.next
  inj : ∀ x y, p.nul x = false → p.nul y = false → ρ x = ρ y → x = y
  clean : Clean G
  pclean : PClean G G.next
  sync : ∀ x, p.nul x = false → SyncAt G (ρ x)
  pdisj : ∀ x y z, p.nul x = false → p.nul y = false → PtrAt G (ρ x) z → z ≠ ρ y
  pinj : ∀ x y z, p.nul x = false → p.nul y = false → PtrAt G (ρ x) z → PtrAt G (ρ y) z → x = y
  pnodup : ∀ x g ls, p.nul x = false → G.ptrs[ρ x]? = some (g, ls) → (ls.filterMap id).Nodup
  vclean : ∀ k, (G.views[k]?).isSome → Keyed k G.next
  vstr : ∀ x, p.nul x = false → (G.views[ρ x]?).isSome → ∃ s, (G.env[ρ x]?).bind Value.strItem = some s
  vsync : ∀ x, p.nul x = false → L x → VSyncAt G (ρ x)
  vfor : ∀ x e, p.nul x = false → G.views[ρ x]? = some e → Foreign p ρ G e.1 → VSyncAt G (ρ x)
  vlive : ∀ x e, p.nul x = false → L x → G.views[ρ x]? = some e → Live G (ρ x) e
  vsrc : ∀ x e, p.nul x = false → G.views[ρ x]? = some e → (∃ y, p.nul y = false ∧ e.1 = ρ y) ∨ Foreign p ρ G e.1
  pview : ∀ x z, p.nul x = false → PtrAt G (ρ x) z → G.views[z]? = none
  mvk : ∀ x, p.nul x = false → p.mv (ρ x) = p.mv x
  zmv : ∀ x e, p.nul x = false → G.ptrs[ρ x]? = some e → p.mv x = false ∧ ∀ l, some l ∈ e.2 → p.mv l = false
  vnself : ∀ x e, p.nul x = false → G.views[ρ x]? = some e → e.1 ≠ ρ x

/-- A frame `st` of the copy semantics and the store `G`, seen through `ρ`. -/
structure Rel (p : Prog) (L : String → Prop) (ρ : String → String) (st G : St) : Prop where
  out : st.out = G.out
  env : ∀ x, st.env[x]? = G.env[rn p ρ x]?
  nonul : ∀ x, p.nul x = true → st.env[x]? = none
  inv : Inv p L ρ G

/-- `x` is a view in use or the source of one: its location has a view entry, or a variable's
entry points at it. -/
def VMark (p : Prog) (ρ : String → String) (G : St) (x : String) : Prop :=
  (G.views[ρ x]?).isSome ∨ ∃ y e, p.nul y = false ∧ G.views[ρ y]? = some e ∧ e.1 = ρ x

/-- What a write of `x` needs of the views, where `L` holds the variables still to be read: `x`
is no view, and no view still to be read points at it. -/
def FreeV (p : Prog) (L : String → Prop) (ρ : String → String) (G : St) (x : String) : Prop :=
  G.views[ρ x]? = none ∧ ∀ w e, p.nul w = false → L w → G.views[ρ w]? = some e → e.1 ≠ ρ x

/-- What a write of `x` needs: no entry at its location and no view on it still to be read. -/
def Free (p : Prog) (L : String → Prop) (ρ : String → String) (G : St) (x : String) : Prop :=
  G.ptrs[ρ x]? = none ∧ FreeV p L ρ G x

/-- Every variable whose location has an entry, and every view, satisfies `P`: the code still to
run keeps it. -/
def Kept (p : Prog) (ρ : String → String) (G : St) (P : String → Bool) : Prop :=
  ∀ x, p.nul x = false → ((G.ptrs[ρ x]?).isSome ∨ (G.views[ρ x]?).isSome) → P x = true

theorem Kept.none (hk : Kept p ρ G P) (hx : p.nul x = false) (hP : P x = false) : G.ptrs[ρ x]? = none := by
  cases e : G.ptrs[ρ x]? with
  | none => rfl
  | some _ => have := hk x hx (.inl (by rw [e]; rfl)); rw [hP] at this; cases this

theorem Kept.vnone (hk : Kept p ρ G P) (hx : p.nul x = false) (hP : P x = false) : G.views[ρ x]? = Option.none := by
  cases e : G.views[ρ x]? with
  | none => rfl
  | some _ => have := hk x hx (.inr (by rw [e]; rfl)); rw [hP] at this; cases this

theorem VMark.none (h : ¬VMark p ρ G x) : G.views[ρ x]? = none := by
  cases e : G.views[ρ x]?
  · rfl
  · exact (h (.inl (by rw [e]; rfl))).elim

theorem VMark.freeV (h : ¬VMark p ρ G x) : FreeV p L ρ G x :=
  ⟨VMark.none h, fun w e hw _ he e1 => h (.inr ⟨w, e, hw, he, e1⟩)⟩

theorem FreeV.mono (h : FreeV p L ρ G x) (hL : ∀ w, L' w → L w) : FreeV p L' ρ G x :=
  ⟨h.1, fun w e hw hl he => h.2 w e hw (hL w hl) he⟩

theorem Free.mono (h : Free p L ρ G x) (hL : ∀ w, L' w → L w) : Free p L' ρ G x := ⟨h.1, h.2.mono hL⟩

/-- Every view whose entry points at a variable's location satisfies `Q` with that variable: the
code still to run keeps the source while the view is still to be read (#3074). -/
def VKept (p : Prog) (ρ : String → String) (G : St) (Q : String → String → Prop) : Prop :=
  ∀ w y e, p.nul w = false → p.nul y = false → G.views[ρ w]? = some e → e.1 = ρ y → Q w y

/-- What code that reads `N`, and keeps `y` where `nw y` holds, needs of a view `w` of `y`: while
`w` is still to be read, `y` is kept. -/
def QLive (N : List String) (nw : String → Bool) : String → String → Prop := fun w y => w ∈ N → nw y = true

theorem VKept.imp (hq : VKept p ρ G Q) (h : ∀ w y, p.nul w = false → Q w y → Q' w y) : VKept p ρ G Q' :=
  fun w y e hw hy he e1 => h w y hw (hq w y e hw hy he e1)

/-- As `VKept.imp`, where a view never points at its own location (`Inv.vnself`). -/
theorem VKept.impNe (hq : VKept p ρ G Q) (hi : Inv p L ρ G)
    (h : ∀ w y, p.nul w = false → w ≠ y → Q w y → Q' w y) : VKept p ρ G Q' :=
  fun w y e hw hy he e1 => h w y hw (fun hwy => hi.vnself w e hw he (by rw [e1, hwy])) (hq w y e hw hy he e1)

theorem VKept.live (hq : VKept p ρ G (QLive N nw)) (hN : ∀ w, w ∈ N' → w ∈ N) (h : ∀ y, nw y = true → nw' y = true) :
    VKept p ρ G (QLive N' nw') :=
  hq.imp fun _ y _ hQ hw => h y (hQ (hN _ hw))

/-- While the frame's entries stay. -/
theorem VKept.keep (hq : VKept p ρ G Q) (hv : ∀ w, p.nul w = false → G'.views[ρ w]? = G.views[ρ w]?) : VKept p ρ G' Q :=
  fun w y e hw hy he e1 => hq w y e hw hy (by rw [← hv w hw]; exact he) e1

theorem VKept.call (hq : VKept p ρ G Q) (hi : Inv p L ρ G) (hv : VCall G G') : VKept p ρ G' Q :=
  hq.keep fun w hw => VStep.keep hv (hi.range w hw)


/-- What a write of `x` needs, where the code keeps `x` unless `P x` and each view of `x` still to
be read keeps `x` as `Q` says. -/
theorem Kept.freeQ (hk : Kept p ρ G P) (hq : VKept p ρ G Q) (hx : p.nul x = false) (hP : P x = false)
    (hQ : ∀ w, p.nul w = false → L w → Q w x → False) : Free p L ρ G x :=
  ⟨hk.none hx hP, hk.vnone hx hP, fun w e hw hl he e1 => hQ w hw hl (hq w x e hw hx he e1)⟩

theorem Kept.freeLive (hk : Kept p ρ G P) (hq : VKept p ρ G (QLive N nw)) (hx : p.nul x = false) (hP : P x = false)
    (hn : nw x = false) (hL : ∀ w, L w → w ∈ N) : Free p L ρ G x :=
  hk.freeQ hq hx hP fun w _ hl hQ => by rw [hQ (hL w hl)] at hn; cases hn

theorem Kept.imp (hk : Kept p ρ G P) (h : ∀ x, P x = true → Q x = true) : Kept p ρ G Q :=
  fun x hx he => h x (hk x hx he)

/-- No variable's location has an entry. -/
def NoEnt (p : Prog) (ρ : String → String) (G : St) : Prop := ∀ x, p.nul x = false → G.ptrs[ρ x]? = none

theorem Kept.noEnt (hk : Kept p ρ G fun _ => false) : NoEnt p ρ G := fun x hx => hk.none hx rfl

/-- Code read through `P`, as `Stmt.noWrite` reads it, holds a `become`: it writes every variable.
Only such code ends with a `become` signal, and a function whose body holds one keeps no parameter
(`Fn.keeps`), so its frame has no pointer entry when it becomes another (#3134). -/
def Bec (P : String → Bool) : Prop := ∀ x, P x = false

theorem Bec.imp {P Q : String → Bool} (h : Bec P) (hq : ∀ x, Q x = true → P x = true) : Bec Q := fun x => by
  cases e : Q x
  · rfl
  · have := h x; rw [hq x e] at this; cases this

/-- A variable holding a closure is no view, and no view still to be read points at it. -/
theorem Inv.vnone_clos (h : Inv p L ρ G) (hx : p.nul x = false) (hc : G.env[ρ x]? = some (.clos g cv)) :
    FreeV p L ρ G x := by
  refine ⟨?_, fun w e hw hl he e1 => ?_⟩
  · cases e : G.views[ρ x]? with
    | none => rfl
    | some _ => obtain ⟨s, hs⟩ := h.vstr x hx (by rw [e]; rfl); rw [hc] at hs; cases hs
  · obtain ⟨s, h1, -⟩ := h.vsync w hw hl e he; rw [e1, hc] at h1; cases h1

/-- The same signal; what an unsupported construct says may differ, since it names variables. -/
def SigRel : Sig → Sig → Prop
  | .unsupported _, e' => ∃ w, e' = .unsupported w
  | e, e' => e' = e

/-- Results that agree: a value or signal and the state; after a panic or an unsupported
construct, which no rule catches, only the output. -/
def RRel (p : Prog) (L : String → Prop) (ρ : String → String) : Res α → Res α → Prop
  | .ok a s, .ok b t => a = b ∧ Rel p L ρ s t
  | .err e s, .err e' t => SigRel e e' ∧ (if e.weak then s.out = t.out else Rel p L ρ s t)
  | _, _ => False

/-- The store only grows, and keeps every location of an older frame that `ρ` does not name,
directly or as a capture location of a variable's entry; the pointer table keeps its entries. -/
structure Mono (p : Prog) (ρ : String → String) (G G' : St) : Prop where
  next : G.next ≤ G'.next
  grow : ∀ z : String, (G.env[z]?).isSome → (G'.env[z]?).isSome
  keep : ∀ z : String, Keyed z G.next → (∀ x, p.nul x = false → z ≠ ρ x ∧ ¬PtrAt G (ρ x) z) →
    G'.env[z]? = G.env[z]?
  pkeep : ∀ k, Keyed k G.next → G'.ptrs[k]? = G.ptrs[k]?
  prho : ∀ x, p.nul x = false → G'.ptrs[ρ x]? = G.ptrs[ρ x]?
  wkeep : ∀ z : String, Keyed z G.next → (∀ x, p.nul x = false → z ≠ ρ x ∧ ¬PtrAt G (ρ x) z) →
    G'.ver z = G.ver z

def _root_.YanCore.Res.strong : Res α → Prop
  | .ok .. => True
  | .err e _ => e.weak = false

/-- `r'`, from store `G`, simulates `r`. -/
def Sim (p : Prog) (L : String → Prop) (ρ : String → String) (G : St) (r r' : Res α) : Prop :=
  RRel p L ρ r r' ∧ (r.strong → Mono p ρ G r'.st)

theorem Mono.refl : Mono p ρ G G := ⟨Nat.le_refl _, fun _ h => h, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem PtrAt.of_eq (h : PtrAt G k z) (e : G'.ptrs[k]? = G.ptrs[k]?) : PtrAt G' k z := by
  obtain ⟨g, ls, h1, h2⟩ := h; exact ⟨g, ls, by rw [e, h1], h2⟩

theorem Mono.trans (h1 : Mono p ρ G G') (h2 : Mono p ρ G' G'') : Mono p ρ G G'' :=
  ⟨Nat.le_trans h1.next h2.next, fun z h => h2.grow z (h1.grow z h),
   fun z hz hr => by
    rw [h2.keep z (hz.mono h1.next) fun x hx => ⟨(hr x hx).1, fun hp => (hr x hx).2 (hp.of_eq (h1.prho x hx).symm)⟩,
      h1.keep z hz hr],
   fun k hk => by rw [h2.pkeep k (hk.mono h1.next), h1.pkeep k hk],
   fun x hx => by rw [h2.prho x hx, h1.prho x hx],
   fun z hz hr => by
    rw [h2.wkeep z (hz.mono h1.next) fun x hx => ⟨(hr x hx).1, fun hp => (hr x hx).2 (hp.of_eq (h1.prho x hx).symm)⟩,
      h1.wkeep z hz hr]⟩

/-- A store that only grew and kept the frame's entries keeps what the frame cannot name. -/
theorem Foreign.mono (h : Foreign p ρ G z) (hn : G.next ≤ G'.next)
    (hq : ∀ y, p.nul y = false → G'.ptrs[ρ y]? = G.ptrs[ρ y]?) : Foreign p ρ G' z :=
  ⟨h.1.mono hn, fun y hy => ⟨(h.2 y hy).1, fun hp => (h.2 y hy).2 (hp.of_eq (hq y hy).symm)⟩⟩

theorem Mono.foreign (hm : Mono p ρ G G') (h : Foreign p ρ G z) : Foreign p ρ G' z := h.mono hm.next hm.prho

/-- A view's source, where the frame does not write it: a variable that is not `x`'s location, or
a location the frame cannot name. -/
theorem Foreign.ne (h : Foreign p ρ G z) (hx : p.nul x = false) : z ≠ ρ x := (h.2 x hx).1

/-- After a run within the frame that makes the views `L`, a view in use or a source is one
already, or a name of `L`. -/
theorem VMark.step {Ls : List (String × String)} (hi : Inv p L ρ G) (hf : FStep (Ls.map (rn2 p ρ)) G G')
    (hW : ∀ w ∈ vnames Ls, p.nul w = false) (hx : p.nul x = false) (h : VMark p ρ G' x) :
    VMark p ρ G x ∨ x ∈ vnames Ls := by
  have hN : ∀ z ∈ (vnames Ls).map ρ, Keyed z G.next := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz; exact hi.range w (hW w hw)
  have hsrc : ∀ z ∈ vsrcs (Ls.map (rn2 p ρ)), z ∈ (vnames Ls).map ρ := fun z hz => by
    rw [vsrcs_map] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact List.mem_map.2 ⟨w, vsrcs_vnames hw, (rn_of (hW w (vsrcs_vnames hw))).symm⟩
  have hv : VNew G.next ((vnames Ls).map ρ) ((vnames Ls).map ρ) ((vnames Ls).map ρ) G G' :=
    hf.2 G.next _ _ _ (Nat.le_refl _) hN
      (fun z hz => by
        rw [vkeys_map] at hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        exact List.mem_map.2 ⟨w, vkeys_vnames hw, (rn_of (hW w (vkeys_vnames hw))).symm⟩)
      hsrc hsrc
  have hin : ∀ x, p.nul x = false → ρ x ∈ (vnames Ls).map ρ → x ∈ vnames Ls := fun x hx h => by
    obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    have := hi.inj w x (hW w hw) hx e; subst this; exact hw
  rcases h with h | ⟨y, e, hy, he, he1⟩
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
    rcases hv _ e (hi.range x hx) he with h' | ⟨hxW, -⟩
    · exact .inl (.inl (by rw [h']; rfl))
    · exact .inr (hin x hx hxW)
  · rcases hv _ e (hi.range y hy) he with h' | ⟨-, h' | ⟨k', hk', e', he', he1'⟩⟩
    · exact .inl (.inr ⟨y, e, hy, h', he1⟩)
    · exact .inr (hin x hx (by rw [← he1]; exact h'))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hk'
      exact .inl (.inr ⟨w, e', hW w hw, he', he1'.trans he1⟩)

/-- So `P` holds after the run when it holds of each view of `Ls`. -/
theorem Kept.step {Ls : List (String × String)} (hk : Kept p ρ G P) (hm : Mono p ρ G G') (hi : Inv p L ρ G)
    (hf : FStep (Ls.map (rn2 p ρ)) G G') (hW : ∀ w ∈ vkeys Ls, p.nul w = false ∧ P w = true) : Kept p ρ G' P := by
  intro x hx h
  rcases h with h | h
  · exact hk x hx (.inl (by rwa [← hm.prho x hx]))
  · by_cases e : G'.views[ρ x]? = G.views[ρ x]?
    · exact hk x hx (.inr (by rwa [← e]))
    · rcases hf.1.2 _ e with hS | ⟨hS, -⟩
      · rw [vkeys_map] at hS
        obtain ⟨z, hz, ez⟩ := List.mem_map.1 hS
        rw [rn_of (hW z hz).1] at ez
        rw [← hi.inj z x (hW z hz).1 hx ez]; exact (hW z hz).2
      · exact (hS (hi.range x hx)).elim

/-- After a run that makes the views `Ls`: an entry that is new is at a view of `Ls`, and points
at a name of `Ms`, the sources at which the run may make an entry, or where an entry at a source of
`Ls` pointed (#3134). -/
theorem VKept.stepM {Ls : List (String × String)} {Ms : List String} (hq : VKept p ρ G Q) (hi : Inv p L ρ G)
    (hf : FStepM (Ls.map (rn2 p ρ)) (Ms.map (rn p ρ)) G G') (hMs : ∀ z ∈ Ms, z ∈ vsrcs Ls)
    (hW : ∀ w ∈ vnames Ls, p.nul w = false) :
    VKept p ρ G' fun w y => Q w y ∨ (w ∈ vkeys Ls ∧ (y ∈ Ms ∨ ∃ w' ∈ vsrcs Ls, Q w' y)) := by
  have hN : ∀ z ∈ (vsrcs Ls).map ρ, Keyed z G.next := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz; exact hi.range w (hW w (vsrcs_vnames hw))
  have hv : VNew G.next ((vkeys Ls).map ρ) ((vsrcs Ls).map ρ) (Ms.map ρ) G G' :=
    hf.2 G.next _ _ _ (Nat.le_refl _) hN
      (fun z hz => by
        rw [vkeys_map] at hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        exact List.mem_map.2 ⟨w, hw, (rn_of (hW w (vkeys_vnames hw))).symm⟩)
      (fun z hz => by
        rw [vsrcs_map] at hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        exact List.mem_map.2 ⟨w, hw, (rn_of (hW w (vsrcs_vnames hw))).symm⟩)
      fun z hz => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        exact List.mem_map.2 ⟨w, hw, (rn_of (hW w (vsrcs_vnames (hMs w hw)))).symm⟩
  have hinM : ∀ x, p.nul x = false → ρ x ∈ Ms.map ρ → x ∈ Ms := fun x hx h => by
    obtain ⟨w, hw, e⟩ := List.mem_map.1 h
    have := hi.inj w x (hW w (vsrcs_vnames (hMs w hw))) hx e; subst this; exact hw
  intro w y e hw hy he e1
  by_cases ee : G.views[ρ w]? = some e
  · exact .inl (hq w y e hw hy ee e1)
  · have hk : w ∈ vkeys Ls := by
      have hne : G'.views[ρ w]? ≠ G.views[ρ w]? := fun h' => ee (h' ▸ he)
      rcases hf.1.2 _ hne with hS | ⟨hS, -⟩
      · rw [vkeys_map] at hS
        obtain ⟨z, hz, ez⟩ := List.mem_map.1 hS
        have hzn := hW z (vkeys_vnames hz)
        rw [rn_of hzn] at ez
        rwa [← hi.inj z w hzn hw ez]
      · exact (hS (hi.range w hw)).elim
    refine .inr ⟨hk, ?_⟩
    rcases hv _ e (hi.range w hw) he with h' | ⟨-, h' | ⟨k', hk', e', he', he1'⟩⟩
    · exact (ee h').elim
    · exact .inl (hinM y hy (by rw [← e1]; exact h'))
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hk'
      exact .inr ⟨w', hw', hq w' y e' (hW w' (vsrcs_vnames hw')) hy he' (he1'.trans e1)⟩

/-- After a run that makes the views `Ls`: an entry that is new is at a view of `Ls`, and points
at a name of `Ls` or where an entry at a name of `Ls` pointed. -/
theorem VKept.step {Ls : List (String × String)} (hq : VKept p ρ G Q) (hi : Inv p L ρ G)
    (hf : FStep (Ls.map (rn2 p ρ)) G G') (hW : ∀ w ∈ vnames Ls, p.nul w = false) :
    VKept p ρ G' fun w y => Q w y ∨ (w ∈ vkeys Ls ∧ (y ∈ vsrcs Ls ∨ ∃ w' ∈ vsrcs Ls, Q w' y)) :=
  hq.stepM hi (Ms := vsrcs Ls) (by rw [← vsrcs_map]; exact hf) (fun _ h => h) hW

/-- A renamed run copies only from views of the frame. -/
theorem keyed_ren {Ls : List (String × String)} {Ms : List String} {S S' : VSum} (hi : Inv p L ρ G)
    (hS : S'.Le (S.map (rn2 p ρ))) (hSl : S.Le (VSum.prod Ls Ms)) (hW : ∀ w ∈ vnames Ls, p.nul w = false) :
    ∀ kk ∈ S'.copy, Keyed kk.2 G.next := fun kk hkk => by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 (hS.2 hkk)
  have hbn := hW b (vsrcs_vnames (mem_vprod.1 (hSl.2 hab)).2)
  show Keyed (rn p ρ b) G.next
  rw [rn_of hbn]; exact hi.range b hbn

/-- As `VKept.stepR`, from the views a run changes and the entries it leaves in its own frame. -/
theorem VKept.stepR' {Ls : List (String × String)} {Ms : List String} {S S' : VSum} (hq : VKept p ρ G Q)
    (hi : Inv p L ρ G) (hv : VStep (· ∈ vkeys (Ls.map (rn2 p ρ))) G G') (hn : VNewR G.next S' G G')
    (hS : S'.Le (S.map (rn2 p ρ))) (hSl : S.Le (VSum.prod Ls Ms)) (hMs : ∀ z ∈ Ms, z ∈ vsrcs Ls)
    (hW : ∀ w ∈ vnames Ls, p.nul w = false) :
    VKept p ρ G' fun w y => Q w y ∨ (w ∈ vkeys Ls ∧ ((w, y) ∈ S.made ∨ ∃ w', (w, w') ∈ S.copy ∧ Q w' y)) := by
  intro w y e hw hy he e1
  by_cases ee : G.views[ρ w]? = some e
  · exact .inl (hq w y e hw hy ee e1)
  · have hk : w ∈ vkeys Ls := by
      have hne : G'.views[ρ w]? ≠ G.views[ρ w]? := fun h' => ee (h' ▸ he)
      rcases hv.2 _ hne with hS' | ⟨hS', -⟩
      · rw [vkeys_map] at hS'
        obtain ⟨z, hz, ez⟩ := List.mem_map.1 hS'
        have hzn := hW z (vkeys_vnames hz)
        rw [rn_of hzn] at ez
        rwa [← hi.inj z w hzn hw ez]
      · exact (hS' (hi.range w hw)).elim
    refine .inr ⟨hk, ?_⟩
    rcases hn (ρ w) e (hi.range w hw) he with h' | h' | ⟨k', hk', e', he', he1⟩
    · exact (ee h').elim
    · obtain ⟨⟨a, b⟩, hab, eab⟩ := List.mem_map.1 (hS.1 h')
      simp only [rn2, Prod.mk.injEq] at eab
      have hab' := mem_vprod.1 (hSl.1 hab)
      have han := hW a (vkeys_vnames hab'.1)
      have hbn := hW b (vsrcs_vnames (hMs b hab'.2))
      rw [rn_of han, rn_of hbn] at eab
      obtain rfl := hi.inj a w han hw eab.1
      obtain rfl := hi.inj b y hbn hy (eab.2.trans e1)
      exact .inl hab
    · obtain ⟨⟨a, b⟩, hab, eab⟩ := List.mem_map.1 (hS.2 hk')
      simp only [rn2, Prod.mk.injEq] at eab
      have hab' := mem_vprod.1 (hSl.2 hab)
      have han := hW a (vkeys_vnames hab'.1)
      have hbn := hW b (vsrcs_vnames hab'.2)
      rw [rn_of han, rn_of hbn] at eab
      obtain rfl := hi.inj a w han hw eab.1
      exact .inr ⟨b, hab, hq b y e' hbn hy (by rw [eab.2]; exact he') (he1.trans e1)⟩

/-- After a run that makes the views `Ls` in the order `S` (`VSum`): an entry that is new is at a
view `w` of `Ls`, and either the run may make it at its source `y` (`(w, y) ∈ S.made`), or it points
where the entry of a view `w'` pointed before the run, and the run may copy it (`(w, w') ∈ S.copy`,
#3134). -/
theorem VKept.stepR {Ls : List (String × String)} {Ms : List String} {S S' : VSum} (hq : VKept p ρ G Q)
    (hi : Inv p L ρ G) (hf : FStepR (Ls.map (rn2 p ρ)) S' G G') (hS : S'.Le (S.map (rn2 p ρ)))
    (hSl : S.Le (VSum.prod Ls Ms)) (hMs : ∀ z ∈ Ms, z ∈ vsrcs Ls) (hW : ∀ w ∈ vnames Ls, p.nul w = false) :
    VKept p ρ G' fun w y => Q w y ∨ (w ∈ vkeys Ls ∧ ((w, y) ∈ S.made ∨ ∃ w', (w, w') ∈ S.copy ∧ Q w' y)) :=
  hq.stepR' hi hf.1 (hf.2 G.next (Nat.le_refl _) (keyed_ren hi hS hSl hW)) hS hSl hMs hW

/-- After a call, which leaves the frame's views alone. -/
theorem VKept.callM (hq : VKept p ρ G Q) (_ : Mono p ρ G G') (hi : Inv p L ρ G) (hv : VCall G G') : VKept p ρ G' Q :=
  hq.call hi hv

theorem Kept.call (hk : Kept p ρ G P) (hm : Mono p ρ G G') (hi : Inv p L ρ G) (hv : VCall G G') : Kept p ρ G' P :=
  hk.step (Ls := []) hm hi (FStep.of_call hv) fun _ h => by simp [vkeys] at h

theorem NoEnt.back (hk : NoEnt p ρ G') (hm : Mono p ρ G G') : NoEnt p ρ G :=
  fun x hx => by rw [← hm.prho x hx]; exact hk x hx

theorem Mono.of_env (he : G'.env = G.env) (hn : G'.next = G.next) (hq : G'.ptrs = G.ptrs)
    (hw : G'.ver = G.ver := by rfl) : Mono p ρ G G' :=
  ⟨by rw [hn]; exact Nat.le_refl _, fun z h => by rw [he]; exact h, fun z _ _ => by rw [he],
    fun _ _ => by rw [hq], fun _ _ => by rw [hq], fun _ _ _ => by rw [hw]⟩

theorem Mono.insert (h : Inv p L ρ G) (hx : p.nul x = false) :
    Mono p ρ G { G with env := G.env.insert (ρ x) v } :=
  ⟨Nat.le_refl _, fun z hz => by rw [getElem?_insert_env]; split <;> simp_all,
   fun z _ hr => by rw [getElem?_insert_env, if_neg (fun e => (hr x hx).1 e.symm)], fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ _ => rfl⟩

theorem Inv.ne_nul (hp : Good p) (h : Inv p L ρ G) (hx : p.nul x = false) (hz : p.nul z = true) :
    ρ x ≠ z := fun e => by
  have := (h.range x hx).nul hp; rw [e, hz] at this; cases this

theorem Inv.ne_fresh (h : Inv p L ρ G) (hx : p.nul x = false) (hm : G.next ≤ m) : ρ x ≠ key m y :=
  fun e => by
    obtain ⟨m', y', e', hm'⟩ := h.range x hx
    rw [e] at e'; have := (key_inj e').1; omega

theorem Inv.fresh (h : Inv p L ρ G) (hm : G.next ≤ m) : G.env[key m y]? = none := h.clean.fresh hm

theorem Inv.nnul (hp : Good p) (h : Inv p L ρ G) (hx : p.nul x = false) : p.nul (ρ x) = false :=
  (h.range x hx).nul hp

theorem Inv.mvrn (h : Inv p L ρ G) (x : String) : p.mv (rn p ρ x) = p.mv x := by
  unfold rn; split
  · rfl
  · rename_i hx; exact h.mvk x (by simpa using hx)

theorem Clean.insert (h : Clean G) (hz : Keyed z G.next) : Clean { G with env := G.env.insert z v } :=
  fun y hy => by
    rw [getElem?_insert_env] at hy
    by_cases e : z = y
    · subst e; exact hz
    · rw [if_neg e] at hy; exact h y hy

theorem SyncAt.of_none {k : String} (h : G.ptrs[k]? = none) : SyncAt G k := fun g ls e => by rw [h] at e; cases e

theorem PtrAt.mem {k : String} {ls : List (Option String)} {i : Nat} (h : G.ptrs[k]? = some (g, ls)) (hi : ls[i]? = some (some l)) : PtrAt G k l :=
  ⟨g, ls, h, List.mem_of_getElem? hi⟩

/-- A write of a location that is no view and not the source of `y`'s entry keeps `y` in sync. -/
theorem VSyncAt.insert (hs : VSyncAt G (ρ y)) (hx : G.views[ρ x]? = none)
    (hsrc : ∀ e, G.views[ρ y]? = some e → e.1 ≠ ρ x) :
    VSyncAt { G with env := G.env.insert (ρ x) v } (ρ y) := fun e he => by
  obtain ⟨s, h1, h2, h3, h4⟩ := hs e he
  refine ⟨s, ?_, h2, h3, ?_⟩
  · show (G.env.insert (ρ x) v)[e.1]? = _
    rw [getElem?_insert_env, if_neg (fun e' => hsrc e he e'.symm)]; exact h1
  · show ((G.env.insert (ρ x) v)[ρ y]?).bind Value.strItem = _
    rw [getElem?_insert_env, if_neg (fun e' => by rw [← e', hx] at he; cases he)]; exact h4

theorem Inv.insert (h : Inv p L ρ G) (hx : p.nul x = false) (hv : FreeV p L ρ G x)
    (hs : SyncAt { G with env := G.env.insert (ρ x) v } (ρ x)) :
    Inv p L ρ { G with env := G.env.insert (ρ x) v } where
  range := h.range
  inj := h.inj
  clean := h.clean.insert (h.range x hx)
  pclean := ⟨h.pclean.keys, h.pclean.ptrs⟩
  sync y hy := by
    by_cases e : y = x
    · subst e; exact hs
    · intro g ls hl
      obtain ⟨cv, h1, h2⟩ := h.sync y hy g ls hl
      refine ⟨cv, ?_, fun i l hi => ?_⟩
      · show (G.env.insert (ρ x) v)[ρ y]? = _
        rw [getElem?_insert_env, if_neg (fun e' => e (h.inj _ _ hx hy e').symm)]; exact h1
      · show (G.env.insert (ρ x) v)[l]? = _
        rw [getElem?_insert_env, if_neg (fun e' => h.pdisj y x l hy hx (PtrAt.mem hl hi) e'.symm)]
        exact h2 i l hi
  pdisj := h.pdisj
  pinj := h.pinj
  pnodup := h.pnodup
  vclean := h.vclean
  vstr y hy hv' := by
    show ∃ s, ((G.env.insert (ρ x) v)[ρ y]?).bind Value.strItem = _
    rw [getElem?_insert_env, if_neg (fun e' => by rw [← e', hv.1] at hv'; cases hv')]; exact h.vstr y hy hv'
  vsync y hy hl := VSyncAt.insert (h.vsync y hy hl) hv.1 fun e he => hv.2 y e hy hl he
  vfor y e hy he hF := VSyncAt.insert (h.vfor y e hy he hF) hv.1 fun e' he' => by
    rw [he] at he'; cases he'; exact hF.ne hx
  vlive := h.vlive
  vsrc := h.vsrc
  pview := h.pview
  mvk := h.mvk
  zmv := h.zmv
  vnself := h.vnself

theorem Rel.insert (hp : Good p) (h : Rel p L ρ st G) (hx : p.nul x = false) (v : Value) (hv : FreeV p L ρ G x)
    (hs : SyncAt { G with env := G.env.insert (ρ x) v } (ρ x)) :
    Rel p L ρ { st with env := st.env.insert x v } { G with env := G.env.insert (ρ x) v } where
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
  inv := h.inv.insert hx hv hs

/-- A view entry made at `x`'s location covering the chars `lo` to `hi` of its source's string,
which `x` holds; the source is not `x`, and no view still to be read points at `x`, so the new
entry and the others stay live. -/
theorem Inv.stamp (h : Inv p L ρ G) (hx : p.nul x = false) (hy : (∃ y, p.nul y = false ∧ e.1 = ρ y) ∨ Foreign p ρ G e.1)
    (hs : G.env[e.1]? = some (.str s)) (hlo : e.2.1 ≤ e.2.2) (hhi : e.2.2 ≤ s.length)
    (hv : (G.env[ρ x]?).bind Value.strItem = some (sub s e.2.1 e.2.2)) (hne : e.1 ≠ ρ x)
    (hF : ∀ w e', p.nul w = false → L w → G.views[ρ w]? = some e' → e'.1 ≠ ρ x) :
    Inv p L ρ (Ref.stamp (ρ x) e G) where
  range := h.range
  inj := h.inj
  clean := h.clean
  pclean := ⟨h.pclean.keys, h.pclean.ptrs⟩
  sync := h.sync
  pdisj := h.pdisj
  pinj := h.pinj
  pnodup := h.pnodup
  vclean k hk := by
    by_cases ek : ρ x = k
    · subst ek; exact h.range x hx
    · exact h.vclean k (by simpa [Ref.stamp, Std.HashMap.getElem?_insert, ek] using hk)
  vstr w hw hw' := by
    by_cases ew : ρ x = ρ w
    · rw [← ew]; exact ⟨_, hv⟩
    · exact h.vstr w hw (by simpa [Ref.stamp, Std.HashMap.getElem?_insert, ew] using hw')
  vsync w hw hl e' he' := by
    change (G.views.insert (ρ x) e)[ρ w]? = some e' at he'
    by_cases ew : ρ x = ρ w
    · rw [ew, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he'
      subst he'
      exact ⟨s, hs, hlo, hhi, by rw [← ew]; exact hv⟩
    · rw [Std.HashMap.getElem?_insert, if_neg (by simpa using ew)] at he'
      exact h.vsync w hw hl e' he'
  vfor w e0 hw he0 hF e' he' := by
    change (G.views.insert (ρ x) e)[ρ w]? = some e' at he'
    change (G.views.insert (ρ x) e)[ρ w]? = some e0 at he0
    by_cases ew : ρ x = ρ w
    · rw [ew, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he'
      subst he'
      exact ⟨s, hs, hlo, hhi, by rw [← ew]; exact hv⟩
    · rw [Std.HashMap.getElem?_insert, if_neg (by simpa using ew)] at he' he0
      exact h.vfor w e0 hw he0 hF e' he'
  vlive w e' hw hl he' := by
    change (G.views.insert (ρ x) e)[ρ w]? = some e' at he'
    simp only [Live, Ref.stamp]
    by_cases ew : ρ x = ρ w
    · rw [ew, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he'
      subst he'
      rw [if_neg hne, if_pos ew.symm]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    · rw [Std.HashMap.getElem?_insert, if_neg (by simpa using ew)] at he'
      rw [if_neg (hF w e' hw hl he'), if_neg (Ne.symm ew)]; exact h.vlive w e' hw hl he'
  vsrc w e' hw he' := by
    change (G.views.insert (ρ x) e)[ρ w]? = some e' at he'
    by_cases ew : ρ x = ρ w
    · rw [ew, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he'
      subst he'; exact hy
    · rw [Std.HashMap.getElem?_insert, if_neg (by simpa using ew)] at he'
      exact h.vsrc w e' hw he'
  pview w z hw hz := by
    have ne : ρ x ≠ z := fun e' => h.pdisj w x z hw hx hz e'.symm
    change (G.views.insert (ρ x) e)[z]? = none
    rw [Std.HashMap.getElem?_insert, if_neg (by simpa using ne)]
    exact h.pview w z hw hz
  mvk := h.mvk
  zmv := h.zmv
  vnself w e' hw he' := by
    change (G.views.insert (ρ x) e)[ρ w]? = some e' at he'
    by_cases ew : ρ x = ρ w
    · rw [ew, Std.HashMap.getElem?_insert_self, Option.some.injEq] at he'
      subst he'; rw [← ew]; exact hne
    · rw [Std.HashMap.getElem?_insert, if_neg (by simpa using ew)] at he'
      exact h.vnself w e' hw he'

theorem Rel.stamp (h : Rel p L ρ st G) (hi : Inv p L ρ (Ref.stamp k e G)) : Rel p L ρ st (Ref.stamp k e G) :=
  ⟨h.out, h.env, h.nonul, hi⟩

theorem views_erase {G : St} {k a : String} {e : String × Nat × Nat} (h : (G.views.erase k)[a]? = some e) : G.views[a]? = some e := by
  rw [Std.HashMap.getElem?_erase] at h
  split at h
  · cases h
  · exact h

/-- Dropping an entry keeps the invariant: each property of the view table holds of every entry. -/
theorem Inv.eraseView (h : Inv p L ρ G) (k : String) : Inv p L ρ { G with views := G.views.erase k } :=
  { h with
    pclean := ⟨h.pclean.keys, h.pclean.ptrs⟩
    vclean := fun k' hk => by
      change ((G.views.erase k)[k']?).isSome = true at hk
      cases e : (G.views.erase k)[k']? with
      | none => rw [e] at hk; cases hk
      | some _ => exact h.vclean k' (by rw [views_erase e]; rfl)
    vstr := fun x hx hv => by
      change ((G.views.erase k)[ρ x]?).isSome = true at hv
      cases e : (G.views.erase k)[ρ x]? with
      | none => rw [e] at hv; cases hv
      | some _ => exact h.vstr x hx (by rw [views_erase e]; rfl)
    vsync := fun x hx hl e he => h.vsync x hx hl e (views_erase he)
    vfor := fun x e hx he hF e' he' => h.vfor x e hx (views_erase he) hF e' (views_erase he')
    vlive := fun x e hx hl he => h.vlive x e hx hl (views_erase he)
    vsrc := fun x e hx he => h.vsrc x e hx (views_erase he)
    vnself := fun x e hx he => h.vnself x e hx (views_erase he)
    pview := fun x z hx hz => by
      change (G.views.erase k)[z]? = none
      rw [Std.HashMap.getElem?_erase]
      split
      · rfl
      · exact h.pview x z hx hz }

theorem Rel.eraseView (h : Rel p L ρ st G) (k : String) : Rel p L ρ st { G with views := G.views.erase k } :=
  ⟨h.out, h.env, h.nonul, h.inv.eraseView k⟩

theorem Mono.views (h : Mono p ρ G G') (vs : Std.HashMap String (String × Nat × Nat)) :
    Mono p ρ G { G' with views := vs } :=
  ⟨h.next, h.grow, h.keep, h.pkeep, h.prho, h.wkeep⟩

/-- A write of locations no view still to be read points at: only their versions move. -/
theorem Inv.touch (h : Inv p L ρ G)
    (hk : ∀ k ∈ ks, ∀ w e, p.nul w = false → L w → G.views[ρ w]? = some e → e.1 ≠ k) :
    Inv p L ρ (Ref.touch ks G) :=
  { h with
    pclean := ⟨h.pclean.keys, h.pclean.ptrs⟩
    vlive := fun w e hw hl he => by
      have := h.vlive w e hw hl he
      have h1 := (Ref.touch_ver ks G e.1).2 (fun hm => hk e.1 hm w e hw hl he rfl)
      have h2 := (Ref.touch_ver ks G (ρ w)).1
      simp only [Live] at this ⊢
      omega }

theorem Rel.touch (h : Rel p L ρ st G)
    (hk : ∀ k ∈ ks, ∀ w e, p.nul w = false → L w → G.views[ρ w]? = some e → e.1 ≠ k) :
    Rel p L ρ st (Ref.touch ks G) :=
  ⟨h.out, h.env, h.nonul, h.inv.touch hk⟩

theorem Mono.touch (hk : ∀ k ∈ ks, ∃ x, p.nul x = false ∧ k = ρ x) : Mono p ρ G (Ref.touch ks G) :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun z _ hr => by
    exact (Ref.touch_ver ks G z).2 fun hm => by obtain ⟨x, hx, rfl⟩ := hk z hm; exact (hr x hx).1 rfl⟩

/-- Fewer variables still to be read: the invariant holds of them. -/
theorem Inv.mono (h : Inv p L ρ G) (hL : ∀ x, L' x → L x) : Inv p L' ρ G :=
  { h with vsync := fun x hx hl => h.vsync x hx (hL x hl), vlive := fun x e hx hl => h.vlive x e hx (hL x hl) }

theorem Rel.mono (h : Rel p L ρ st G) (hL : ∀ x, L' x → L x) : Rel p L' ρ st G :=
  ⟨h.out, h.env, h.nonul, h.inv.mono hL⟩

theorem RRel.monoL {r r' : Res α} (h : RRel p L ρ r r') (hL : ∀ x, L' x → L x) : RRel p L' ρ r r' := by
  cases r <;> cases r' <;> simp only [RRel] at h ⊢
  · exact ⟨h.1, h.2.mono hL⟩
  · rename_i e s e' t
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2 <;> simp_all [Rel.mono]
    exact h2.mono hL

theorem Sim.monoL {r r' : Res α} (h : Sim p L ρ G r r') (hL : ∀ x, L' x → L x) : Sim p L' ρ G r r' :=
  ⟨h.1.monoL hL, h.2⟩

theorem Mono.stamp (h : Mono p ρ G0 G) (hk : ∃ x, p.nul x = false ∧ k = ρ x) :
    Mono p ρ G0 (Ref.stamp k e G) :=
  ⟨h.next, h.grow, h.keep, h.pkeep, h.prho, fun z hz hr => by
    show (if z = k then _ else _) = _
    obtain ⟨x, hx, rfl⟩ := hk
    rw [if_neg (hr x hx).1]; exact h.wkeep z hz hr⟩

/-! ### Copying a view out (#3134) -/

/-- What the copy-out of `w` from location `z` needs of the entry at `z`: where it re-points `w`
to it, its source is a variable of the frame or a location the frame cannot name, and `w`'s new
value is the chars the entry covers of its source. -/
def CopySrc (p : Prog) (ρ : String → String) (srcs : List String) (G : St) (k z : String) (v : Value) : Prop :=
  ∀ e, G.views[z]? = some e → srcs.contains e.1 = true → e.1 ≠ k →
    ((∃ y, p.nul y = false ∧ e.1 = ρ y) ∨ Foreign p ρ G e.1) ∧
    ∃ s, G.env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ s.length ∧ v.strItem = some (sub s e.2.1 e.2.2)

theorem copyOut_none {srcs : List String} (h : G.env[z]? = none) : copyOut srcs G (k, z) = G := by
  simp [copyOut, h]

/-- The store between the write and the re-point. -/
abbrev copyMid (G : St) (k : String) (v : Value) : St :=
  touch [k] { G with env := G.env.insert k v, views := G.views.erase k }

theorem copyOut_some {srcs : List String} (h : G.env[z]? = some v) :
    copyOut srcs G (k, z) = match G.views[z]? with
      | some e => if srcs.contains e.1 && e.1 != k then stamp k e (copyMid G k v) else copyMid G k v
      | none => copyMid G k v := by
  simp only [copyOut, h]; rfl

theorem Inv.copyMid (h : Inv p L ρ G) (hw : p.nul w = false) (hmv : p.mv w = true)
    (hF : ∀ y e, p.nul y = false → L y → G.views[ρ y]? = some e → e.1 ≠ ρ w) (v : Value) :
    Inv p L ρ (copyMid G (ρ w) v) := by
  have hpt : G.ptrs[ρ w]? = none := by
    cases e : G.ptrs[ρ w]? with
    | none => rfl
    | some _ => have := (h.zmv w _ hw e).1; rw [hmv] at this; cases this
  have h2 := (h.eraseView (ρ w)).insert (v := v) hw
    ⟨by simp, fun y e hy hl he' e1 => hF y e hy hl (views_erase he') e1⟩ (SyncAt.of_none hpt)
  exact h2.touch (ks := [ρ w]) fun k hk y e hy hl he' => by
    rw [List.mem_singleton] at hk; subst hk; exact hF y e hy hl (views_erase he')

theorem Mono.copyMid (h : Inv p L ρ G) (hw : p.nul w = false) (v : Value) :
    Mono p ρ G (copyMid G (ρ w) v) :=
  ((Mono.insert (v := v) h hw).views _).trans (Mono.touch fun k hk => by
    rw [List.mem_singleton] at hk; exact ⟨w, hw, hk⟩)

theorem copyMid_env (G : St) (k : String) (v : Value) (x : String) :
    (copyMid G k v).env[x]? = if k = x then some v else G.env[x]? := by
  show (G.env.insert k v)[x]? = _
  rw [getElem?_insert_env]

theorem Inv.copyOut {srcs : List String} (h : Inv p L ρ G) (hw : p.nul w = false) (hmv : p.mv w = true)
    (hz : G.env[z]? = some v)
    (hF : ∀ y e, p.nul y = false → L y → G.views[ρ y]? = some e → e.1 ≠ ρ w)
    (he : CopySrc p ρ srcs G (ρ w) z v) :
    Inv p L ρ (Ref.copyOut srcs G (ρ w, z)) ∧ Mono p ρ G (Ref.copyOut srcs G (ρ w, z)) := by
  have h3 := h.copyMid hw hmv hF v
  have hm3 := Mono.copyMid h hw v
  rw [copyOut_some hz]
  split
  · rename_i e hze
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      obtain ⟨hy, s, hs, hlo, hhi, hv⟩ := he e hze hc.1 hc.2
      refine ⟨h3.stamp hw (hy.imp id hm3.foreign) ?_ hlo hhi ?_ hc.2 fun y e' hy hl he' => ?_,
        hm3.stamp ⟨w, hw, rfl⟩⟩
      · rw [copyMid_env, if_neg (Ne.symm hc.2)]; exact hs
      · rw [copyMid_env, if_pos rfl]; exact hv
      · exact hF y e' hy hl (views_erase he')
    · exact ⟨h3, hm3⟩
  · exact ⟨h3, hm3⟩


theorem copyOut_env {srcs : List String} (hz : G.env[z]? = some v) (x : String) :
    (Ref.copyOut srcs G (k, z)).env[x]? = if k = x then some v else G.env[x]? := by
  rw [copyOut_some hz]
  split
  · split
    · exact copyMid_env G k v x
    · exact copyMid_env G k v x
  · exact copyMid_env G k v x

theorem copyOut_views_ne {srcs : List String} (hx : x ≠ k) :
    (Ref.copyOut srcs G (k, z)).views[x]? = G.views[x]? := by
  cases hz : G.env[z]? with
  | none => rw [copyOut_none hz]
  | some v =>
    rw [copyOut_some hz]
    have hm : (copyMid G k v).views[x]? = G.views[x]? := by
      show (G.views.erase k)[x]? = _
      rw [Std.HashMap.getElem?_erase, if_neg (by simpa using Ne.symm hx)]
    split
    · split
      · show ((copyMid G k v).views.insert k _)[x]? = _
        rw [Std.HashMap.getElem?_insert, if_neg (by simpa using Ne.symm hx)]; exact hm
      · exact hm
    · exact hm

theorem copyOut_views_at {srcs : List String} (hz : G.env[z]? = some v) :
    (Ref.copyOut srcs G (k, z)).views[k]? = none ∨ ∃ e, (Ref.copyOut srcs G (k, z)).views[k]? = some e ∧
      G.views[z]? = some e ∧ srcs.contains e.1 = true ∧ e.1 ≠ k := by
  have hm : (copyMid G k v).views[k]? = none := by
    show (G.views.erase k)[k]? = _
    simp
  rw [copyOut_some hz]
  split
  · rename_i e hze
    split
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      refine .inr ⟨e, ?_, hze, hc.1, hc.2⟩
      show ((copyMid G k v).views.insert k e)[k]? = _
      simp
    · exact .inl hm
  · exact .inl hm

theorem copyOut_ptrs {srcs : List String} : (Ref.copyOut srcs G kz).ptrs = G.ptrs := by
  unfold copyOut; split
  · rfl
  · split
    · split <;> rfl
    · rfl

/-- The copy-outs a call ends with keep the invariant: each writes its variable with its
parameter's final value and re-points it as `Inv.copyOut` says, and none touches what a later one
reads. -/
theorem Inv.copyOuts {srcs : List String} : ∀ (cs : List (String × String)) (G : St), Inv p L ρ G →
    (∀ kz ∈ cs, ∃ w, p.nul w = false ∧ p.mv w = true ∧ kz.1 = ρ w) →
    (∀ kz ∈ cs, kz.2 ∉ cs.map (·.1)) → (cs.map (·.1)).Nodup →
    (∀ kz ∈ cs, ∀ e, G.views[kz.2]? = some e → srcs.contains e.1 = true → e.1 ∉ cs.map (·.1)) →
    (∀ kz ∈ cs, ∀ y e, p.nul y = false → L y → G.views[ρ y]? = some e → e.1 ≠ kz.1) →
    (∀ kz ∈ cs, ∃ v, G.env[kz.2]? = some v ∧ CopySrc p ρ srcs G kz.1 kz.2 v) →
    Inv p L ρ (cs.foldl (Ref.copyOut srcs) G) ∧ Mono p ρ G (cs.foldl (Ref.copyOut srcs) G) ∧
      (∀ x, x ∉ cs.map (·.1) → (cs.foldl (Ref.copyOut srcs) G).env[x]? = G.env[x]?) ∧
      (∀ kz ∈ cs, (cs.foldl (Ref.copyOut srcs) G).env[kz.1]? = G.env[kz.2]?)
  | [], G, h, _, _, _, _, _, _ => ⟨h, Mono.refl, fun _ _ => rfl, fun _ h => nomatch h⟩
  | (k, z) :: cs, G, h, hw, hzk, hnd, hsrc, hF, hv => by
    obtain ⟨w, hwn, hmv, rfl⟩ := hw _ List.mem_cons_self
    obtain ⟨v, hzv, hcs⟩ := hv _ List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨h1, hm1⟩ := h.copyOut hwn hmv hzv (hF _ List.mem_cons_self) hcs
    have hke : ∀ kz ∈ cs, kz.1 ≠ ρ w := fun kz hkz e => hnd.1 (e ▸ List.mem_map.2 ⟨kz, hkz, rfl⟩)
    have hzne : ∀ kz ∈ cs, kz.2 ≠ ρ w := fun kz hkz e =>
      hzk kz (List.mem_cons_of_mem _ hkz) (by rw [e]; exact List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩)
    have henv : ∀ x, x ≠ ρ w → (Ref.copyOut srcs G (ρ w, z)).env[x]? = G.env[x]? := fun x hx => by
      rw [copyOut_env hzv, if_neg (Ne.symm hx)]
    have hsrc' : ∀ kz ∈ cs, ∀ e, (Ref.copyOut srcs G (ρ w, z)).views[kz.2]? = some e →
        srcs.contains e.1 = true → e.1 ≠ ρ w ∧ e.1 ∉ cs.map (·.1) := fun kz hkz e he hc => by
      rw [copyOut_views_ne (hzne kz hkz)] at he
      have := hsrc kz (List.mem_cons_of_mem _ hkz) e he hc
      simp only [List.map_cons, List.mem_cons, not_or] at this
      exact this
    obtain ⟨h2, hm2, he2, hk2⟩ := Inv.copyOuts cs _ h1 (fun kz hkz => hw kz (List.mem_cons_of_mem _ hkz))
      (fun kz hkz hm => hzk kz (List.mem_cons_of_mem _ hkz) (List.mem_cons_of_mem _ hm)) hnd.2
      (fun kz hkz e he hc => (hsrc' kz hkz e he hc).2)
      (fun kz hkz y e hy hl he => by
        by_cases ey : ρ y = ρ w
        · rw [ey] at he
          rcases copyOut_views_at (srcs := srcs) hzv with h0 | ⟨e', h0, hze, hc, -⟩
          · rw [h0] at he; cases he
          · rw [h0] at he; cases he
            intro e1
            exact hsrc _ List.mem_cons_self e hze hc (List.mem_cons_of_mem _ (e1 ▸ List.mem_map.2 ⟨kz, hkz, rfl⟩))
        · rw [copyOut_views_ne ey] at he
          exact hF kz (List.mem_cons_of_mem _ hkz) y e hy hl he)
      (fun kz hkz => by
        obtain ⟨v', hv1, hv2⟩ := hv kz (List.mem_cons_of_mem _ hkz)
        refine ⟨v', by rw [henv _ (hzne kz hkz)]; exact hv1, fun e he hc hne => ?_⟩
        obtain ⟨hne', -⟩ := hsrc' kz hkz e he hc
        rw [copyOut_views_ne (hzne kz hkz)] at he
        obtain ⟨hy, s, hs, hlo, hhi, hvv⟩ := hv2 e he hc hne
        exact ⟨hy.imp id hm1.foreign, s, by rw [henv _ hne']; exact hs, hlo, hhi, hvv⟩)
    refine ⟨h2, hm1.trans hm2, fun x hx => ?_, fun kz hkz => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [List.foldl_cons, he2 x hx.2, henv x hx.1]
    · rw [List.foldl_cons]
      rcases List.mem_cons.1 hkz with rfl | hkz
      · rw [he2 _ hnd.1, copyOut_env hzv, if_pos rfl, hzv]
      · rw [hk2 kz hkz, henv _ (hzne kz hkz)]

theorem Kept.env (hk : Kept p ρ G P) (env : Env) : Kept p ρ { G with env := env } P := hk

theorem letTail_bind (hk : p.nul k = false) (v : Value) (G : St) :
    letTail p (.bind k) v G = .ok () { G with env := G.env.insert k v } := by
  simp only [Prog.nul] at hk
  simp only [letTail, matchPat, hk, Bool.false_eq_true, ↓reduceIte]
  rfl

def renB (p : Prog) (ρ : String → String) (bs : List (String × Value)) : List (String × Value) :=
  bs.map fun b => (rn p ρ b.1, b.2)

theorem Rel.bindEnv (hp : Good p) : ∀ (bs : List (String × Value)) {s t : St}, (∀ b ∈ bs, p.nul b.1 = false) →
    (∀ b ∈ bs, Free p L ρ t b.1) →
    Rel p L ρ s t → Rel p L ρ (bindSt bs s) (bindSt (renB p ρ bs) t)
  | [], _, _, _, _, h => h
  | (x, v) :: bs, st, G, hb, he, h => by
    have hx : p.nul x = false := hb (x, v) (by simp)
    have h1 := h.insert hp hx v (he (x, v) (by simp)).2 (SyncAt.of_none (he (x, v) (by simp)).1)
    have := Rel.bindEnv hp bs (t := { G with env := G.env.insert (ρ x) v }) (fun b hb' => hb b (by simp [hb']))
      (fun b hb' => he b (by simp [hb'])) h1
    simpa [bindSt, YanCore.bindEnv, renB, rn_of hx] using this

theorem Mono.bindEnv : ∀ (bs : List (String × Value)) {t : St}, Inv p L ρ t → (∀ b ∈ bs, p.nul b.1 = false) →
    (∀ b ∈ bs, Free p L ρ t b.1) →
    Mono p ρ t (bindSt (renB p ρ bs) t)
  | [], _, _, _, _ => Mono.refl
  | (x, v) :: bs, G, h, hb, he => by
    have hx : p.nul x = false := hb (x, v) (by simp)
    have h1 : Mono p ρ G { G with env := G.env.insert (ρ x) v } := Mono.insert h hx
    have hi : Inv p L ρ { G with env := G.env.insert (ρ x) v } :=
      h.insert hx (he (x, v) (by simp)).2 (SyncAt.of_none (he (x, v) (by simp)).1)
    have h2 := Mono.bindEnv bs hi (fun b hb' => hb b (by simp [hb'])) (fun b hb' => he b (by simp [hb']))
    have := h1.trans h2
    simpa [bindSt, YanCore.bindEnv, renB, rn_of hx] using this

/-- Binding variables no view still to be read points at, moving their versions on. -/
theorem bindT_rel (hp : Good p) (h : Rel p L ρ s G) (bs : List (String × Value)) (hb : ∀ b ∈ bs, p.nul b.1 = false)
    (he : ∀ b ∈ bs, Free p L ρ G b.1) :
    Rel p L ρ (bindSt bs s) (bindT (renB p ρ bs) G) ∧ Mono p ρ G (bindT (renB p ρ bs) G) := by
  have hmem : ∀ k ∈ (renB p ρ bs).map Prod.fst, ∃ b ∈ bs, k = ρ b.1 := fun k hk => by
    simp only [renB, List.map_map, List.mem_map, Function.comp_def] at hk
    obtain ⟨b, hb', rfl⟩ := hk
    exact ⟨b, hb', rn_of (hb b hb')⟩
  refine ⟨(h.bindEnv hp bs hb he).touch fun k hk w e hw hl hv => ?_,
    (Mono.bindEnv bs h.inv hb he).trans (Mono.touch fun k hk => ?_)⟩
  · obtain ⟨b, hb', rfl⟩ := hmem k hk
    exact (he b hb').2.2 w e hw hl hv
  · obtain ⟨b, hb', rfl⟩ := hmem k hk
    exact ⟨b.1, hb b hb', rfl⟩

theorem letTailT_bind (hk : p.nul k = false) (v : Value) (G : St) :
    letTailT p (.bind k) v G = .ok () (Ref.touch [k] { G with env := G.env.insert k v }) := by
  simp only [Prog.nul] at hk
  simp only [letTailT, matchPat, hk, Bool.false_eq_true, ↓reduceIte]
  rfl

/-! ## Steps that only read the state -/

/-- Both sides read the state and leave it as it was: the same value, or an unsupported
construct. -/
def RO (r r' : Res α) (st G : St) : Prop :=
  (∃ v, r = .ok v st ∧ r' = .ok v G) ∨
    (∃ w w', r = .err (.unsupported w) st ∧ r' = .err (.unsupported w') G)

theorem RO.sim (h : RO r r' st G) (hr : Rel p L ρ st G) : Sim p L ρ G r r' := by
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

theorem atomValue_ren (hp : Good p) (h : Rel p L ρ st G) (a : Atom) :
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

theorem getVar_ren (h : Rel p L ρ st G) (x : String) :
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

theorem closValue_ren (h : Rel p L ρ st G) (f : String) (caps : List (Conv × String)) :
    RO (closValue f caps st) (closValue f (caps.map fun (k, x) => (k, rn p ρ x)) G) st G := by
  simp only [closValue, mapM_map]
  exact RO.bind (mapM_ro fun c _ => by obtain ⟨k, x⟩ := c; exact getVar_ren h x) fun _ => RO.pure _

theorem evalArgs_ren (hp : Good p) (h : Rel p L ρ st G) (args : List Arg) :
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

theorem simpleRhs_ren (hp : Good p) (h : Rel p L ρ st G) (rhs : Rhs) (hc : rhs.calls = false) :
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
    Sim p L ρ G (.err e s : Res α) (.err e' t) :=
  ⟨⟨hs, by simp [he, ho]⟩, fun h => by simp [Res.strong, he] at h⟩

theorem Sim.panic (ho : s.out = t.out) : Sim p L ρ G (.err (.panic k) s : Res α) (.err (.panic k) t) :=
  Sim.weakErr rfl rfl ho

theorem Sim.ok (h : Rel p L ρ s t) (hm : Mono p ρ G t) : Sim p L ρ G (.ok a s : Res α) (.ok a t) :=
  ⟨⟨rfl, h⟩, fun _ => hm⟩

theorem Sim.strongErr (h : Rel p L ρ s t) (hm : Mono p ρ G t) (hw : e.weak = false) :
    Sim p L ρ G (.err e s : Res α) (.err e t) :=
  ⟨⟨by cases e <;> simp_all [SigRel, Sig.weak], by simp [hw, h]⟩, fun _ => hm⟩

/-- Same signal, same state shape: one lemma for both kinds of error. -/
theorem Sim.err (h : Rel p L ρ s t) (hm : Mono p ρ G t) : Sim p L ρ G (.err e s : Res α) (.err e t) := by
  cases hw : e.weak
  · exact Sim.strongErr h hm hw
  · exact Sim.weakErr hw (by cases e <;> simp_all [SigRel, Sig.weak]) h.out

theorem RRel.out (h : RRel p L ρ r r') : r.st.out = r'.st.out := by
  cases r <;> cases r' <;> simp only [RRel] at h
  · exact h.2.out
  · rename_i e s e' t
    by_cases he : e.weak = true
    · rw [if_pos he] at h; exact h.2
    · rw [if_neg he] at h; exact h.2.out

/-- The simulation after `r` and `r'` continues with `k` and `k'`. -/
theorem Sim.andThen {r : Res α} {r' : Res α} {k k' : α → M β} (h : Sim p L ρ G r r')
    (hk : ∀ a s t, Rel p L ρ s t → Mono p ρ G t → Sim p L ρ t (k a s) (k' a t)) :
    Sim p L ρ G (r.andThen k) (r'.andThen k') := by
  obtain ⟨h1, h2⟩ := h
  cases r <;> cases r' <;> simp only [RRel] at h1
  · rename_i a s b t
    obtain ⟨rfl, hr⟩ := h1
    have hm := h2 trivial
    obtain ⟨g1, g2⟩ := hk a s t hr hm
    exact ⟨g1, fun hs => hm.trans (g2 hs)⟩
  · exact ⟨h1, h2⟩

/-- As `Sim.andThen`, with the result `r'` the continuation starts from. -/
theorem Sim.andThenOk {r : Res α} {r' : Res α} {k k' : α → M β} (h : Sim p L ρ G r r')
    (hk : ∀ a s t, r' = .ok a t → Rel p L ρ s t → Mono p ρ G t → Sim p L ρ t (k a s) (k' a t)) :
    Sim p L ρ G (r.andThen k) (r'.andThen k') := by
  obtain ⟨h1, h2⟩ := h
  cases r <;> cases r' <;> simp only [RRel] at h1
  · rename_i a s b t
    obtain ⟨rfl, hr⟩ := h1
    have hm := h2 trivial
    obtain ⟨g1, g2⟩ := hk a s t rfl hr hm
    exact ⟨g1, fun hs => hm.trans (g2 hs)⟩
  · exact ⟨h1, h2⟩

theorem Sim.bindRO {m m' : M α} {k k' : α → M β} (hr : Rel p L ρ st G) (h : RO (m st) (m' G) st G)
    (hk : ∀ v, m st = .ok v st → Sim p L ρ G (k v st) (k' v G)) :
    Sim p L ρ G ((m >>= k) st) ((m' >>= k') G) := by
  rcases h with ⟨v, h1, h2⟩ | ⟨w, w', h1, h2⟩
  · simp only [bind_apply, h1, h2]; exact hk v h1
  · simp only [bind_apply, h1, h2]; exact Sim.weakErr rfl ⟨w', rfl⟩ hr.out

theorem Sim.mono (h : Sim p L ρ G r r') (hm : Mono p ρ G0 G) : Sim p L ρ G0 r r' :=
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

mutual
theorem matchPat_names : ∀ (q : Pat) (v : Value) (bs : List (String × Value)),
    matchPat p q v = some bs → ∀ b ∈ bs, b.1 ∈ Pat.names q
  | .wild, _, _, h => by simp [matchPat] at h; subst h; simp
  | .lit l, v, _, h => by simp only [matchPat] at h; split at h <;> simp_all
  | .bind x, v, bs, h => by
    simp only [matchPat] at h
    cases hx : p.nul x
    · have h1 : (p.shapes[x]? == some []) = false := hx
      rw [h1] at h; simp at h; subst h; simp [Pat.names]
    · have h1 : (p.shapes[x]? == some []) = true := hx
      rw [h1] at h
      cases v <;> simp at h
      obtain ⟨_, rfl⟩ := h; simp
  | .ctor n fs r, v, bs, h => by
    cases v with
    | data m vs =>
      simp only [matchPat] at h; revert h; split <;> intro h
      · cases h
      · intro b hb; rw [Pat.names]; exact matchFields_names fs _ bs h b hb
    | _ => simp [matchPat] at h
  | .tuple qs, v, bs, h => by
    cases v with
    | tuple vs =>
      simp only [matchPat] at h; revert h; split <;> intro h
      · cases h
      · intro b hb; rw [Pat.names]; exact matchItems_names qs _ bs h b hb
    | _ => simp [matchPat] at h
  | .alt a b, v, bs, h => by
    simp only [matchPat] at h
    cases ha : matchPat p a v with
    | some x =>
      rw [ha] at h; cases h
      intro c hc; rw [Pat.names]; exact List.mem_append.2 (.inl (matchPat_names a v _ ha c hc))
    | none =>
      rw [ha] at h
      intro c hc; rw [Pat.names]; exact List.mem_append.2 (.inr (matchPat_names b v bs h c hc))

theorem matchFields_names : ∀ (fs : List (String × Pat)) (vs : List (String × Value)) (bs : List (String × Value)),
    matchFields p fs vs = some bs → ∀ b ∈ bs, b.1 ∈ Pat.namesFields fs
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
          rw [Pat.namesFields]
          rcases List.mem_append.1 hb with hb | hb
          · exact List.mem_append.2 (.inl (matchPat_names q v a h1 b hb))
          · exact List.mem_append.2 (.inr (matchFields_names rest vs c h2 b hb))

theorem matchItems_names : ∀ (qs : List Pat) (vs : List Value) (bs : List (String × Value)),
    matchItems p qs vs = some bs → ∀ b ∈ bs, b.1 ∈ Pat.namesItems qs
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
        rw [Pat.namesItems]
        rcases List.mem_append.1 hb with hb | hb
        · exact List.mem_append.2 (.inl (matchPat_names q v a h1 b hb))
        · exact List.mem_append.2 (.inr (matchItems_names qs vs c h2 b hb))
end

/-! ## Built-ins: they touch only the output -/

theorem Rel.withOut (h : Rel p L ρ st G) (o : Array String) :
    Rel p L ρ { st with out := o } { G with out := o } :=
  ⟨rfl, h.env, h.nonul, ⟨h.inv.range, h.inv.inj, h.inv.clean, ⟨h.inv.pclean.keys, h.inv.pclean.ptrs⟩,
    h.inv.sync, h.inv.pdisj, h.inv.pinj, h.inv.pnodup, h.inv.vclean, h.inv.vstr, h.inv.vsync, h.inv.vfor,
    h.inv.vlive, h.inv.vsrc, h.inv.pview, h.inv.mvk, h.inv.zmv, h.inv.vnself⟩⟩

/-! ## The entry handed back: no invariant reads it -/

theorem Inv.rview (h : Inv p L ρ G) (o : Option (String × Nat × Nat)) : Inv p L ρ { G with rview := o } :=
  ⟨h.range, h.inj, h.clean, ⟨h.pclean.keys, h.pclean.ptrs⟩, h.sync, h.pdisj, h.pinj, h.pnodup, h.vclean,
    h.vstr, h.vsync, h.vfor, h.vlive, h.vsrc, h.pview, h.mvk, h.zmv, h.vnself⟩

theorem Rel.rview (h : Rel p L ρ st G) (o : Option (String × Nat × Nat)) : Rel p L ρ st { G with rview := o } :=
  ⟨h.out, h.env, h.nonul, h.inv.rview o⟩

theorem Mono.rview (h : Mono p ρ G G') (o : Option (String × Nat × Nat)) : Mono p ρ G { G' with rview := o } :=
  ⟨h.next, h.grow, h.keep, h.pkeep, h.prho, h.wkeep⟩

theorem Mono.of_rview {o : Option (String × Nat × Nat)} (h : Mono p ρ { G with rview := o } G') : Mono p ρ G G' :=
  ⟨h.next, h.grow, h.keep, h.pkeep, h.prho, h.wkeep⟩

theorem RRel.setRview {r : Res α} (h : RRel p L ρ r r') (o : Option (String × Nat × Nat)) :
    RRel p L ρ r (r'.setRview o) := by
  cases r <;> cases r' <;> simp only [RRel, Res.setRview] at h ⊢
  · exact ⟨h.1, h.2.rview o⟩
  · rename_i e s e' t
    refine ⟨h.1, ?_⟩
    cases hw : e.weak <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at h ⊢
    · exact h.2.rview o
    · exact h.2

theorem Sim.setRview {r : Res α} (h : Sim p L ρ G r r') (o : Option (String × Nat × Nat)) :
    Sim p L ρ G r (r'.setRview o) := by
  refine ⟨h.1.setRview o, fun hs => ?_⟩
  have := h.2 hs
  cases r' <;> exact this.rview o

theorem Sim.retMark {r : Res Unit} (h : Sim p L ρ G r r') (s : Stmt) : Sim p L ρ G r (r'.retMark s) := by
  unfold Res.retMark
  split
  · exact Sim.setRview h _
  · exact h

theorem OutOnly.sim {m : M α} (hm : OutOnly m) (h : Rel p L ρ st G) (o : Option (String × Nat × Nat)) :
    Sim p L ρ G (m st) (m { G with rview := o }) := by
  rcases hm st { G with rview := o } h.out with ⟨a, o', h1, h2⟩ | ⟨e, o', he, h1, h2⟩ <;> rw [h1, h2]
  · exact Sim.ok ((h.withOut o').rview o) (Mono.of_env rfl rfl rfl)
  · exact Sim.err ((h.withOut o').rview o) (Mono.of_env rfl rfl rfl)

theorem OutOnly.noBec {m : M α} (hm : OutOnly m) (st : St) : ∀ g a s, m st ≠ .err (.become g a) s := by
  intro g a s e
  rcases hm st st rfl with ⟨a, o, h1, -⟩ | ⟨e', o, he, h1, -⟩ <;> rw [h1] at e <;> cases e
  simp [Sig.weak] at he

/-! ## Plain statements -/

theorem assignTail_sim (hp : Good p) (h : Rel p L ρ st G) (pl : Place) (v : Value)
    (he : p.nul pl.root = false → Free p L ρ G pl.root) :
    Sim p L ρ G (assignTail pl v st) (assignTail (Place.ren p ρ pl) v G) := by
  unfold assignTail
  simp only [Place.ren, writePath_ren]
  refine Sim.bindRO h (getVar_ren h pl.root) fun old hold => ?_
  refine Sim.bindRO h (writePath_ro pl.path old v) fun v' _ => ?_
  cases hx : p.nul pl.root
  · rw [rn_of hx]
    exact Sim.ok (h.insert hp hx v' (he hx).2 (SyncAt.of_none (he hx).1)) (Mono.insert h.inv hx)
  · have := (getVar_some hold).1; rw [h.nonul _ hx] at this; cases this

theorem letTailT_sim (hp : Good p) (h : Rel p L ρ st G) (pat : Pat) (v : Value)
    (he : ∀ y, p.nul y = false → y ∈ Pat.names pat → Free p L ρ G y) :
    Sim p L ρ G (letTail p pat v st) (letTailT p (Pat.ren p ρ pat) v G) := by
  unfold letTail letTailT
  rw [matchPat_ren (fun x hx => h.inv.nnul hp hx) pat v]
  cases hm : matchPat p pat v with
  | none => exact Sim.panic h.out
  | some bs =>
    have hb := matchPat_nonul pat v bs hm
    show Sim p L ρ G (.ok () (bindSt bs st)) (.ok () (bindT (renB p ρ bs) G))
    have he' : ∀ b ∈ bs, Free p L ρ G b.1 := fun b hb' => he _ (hb b hb') (matchPat_names pat v bs hm b hb')
    obtain ⟨h1, h2⟩ := bindT_rel hp h bs hb he'
    exact Sim.ok h1 h2

/-- Moving on the versions of variables no view still to be read points at keeps a simulation. -/
theorem Sim.touch {r r' : Res α} (h : Sim p L ρ G r r')
    (hk : ∀ a t, r' = .ok a t → (∀ k ∈ ks, ∀ w e, p.nul w = false → L w → t.views[ρ w]? = some e → e.1 ≠ k) ∧
      ∀ k ∈ ks, ∃ x, p.nul x = false ∧ k = ρ x) :
    Sim p L ρ G r (r'.touch ks) := by
  cases r' with
  | err => exact h
  | ok a t =>
    obtain ⟨h1, h2⟩ := h
    cases r with
    | err => simp only [RRel] at h1
    | ok b s => exact ⟨⟨h1.1, h1.2.touch (hk a t rfl).1⟩, fun hs => (h2 hs).trans (Mono.touch (hk a t rfl).2)⟩

theorem assignTail_views (h : assignTail pl v G = .ok a t) : t.views = G.views ∧ (G.env[pl.root]?).isSome := by
  unfold assignTail at h
  simp only [bind_apply] at h
  cases h1 : getVar pl.root G with
  | err => rw [h1] at h; cases h
  | ok old s =>
    obtain ⟨h0, rfl⟩ := getVar_some h1
    rw [h1] at h
    simp only at h
    rcases writePath_ro (st := s) (G := s) pl.path old v with ⟨v', h2, -⟩ | ⟨w, -, h2, -⟩ <;> rw [h2] at h
    · simp only [setVar, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at h
      cases h; exact ⟨rfl, by rw [h0]; rfl⟩
    · cases h

theorem assignTailT_sim (hp : Good p) (h : Rel p L ρ st G) (pl : Place) (v : Value)
    (he : p.nul pl.root = false → Free p L ρ G pl.root) :
    Sim p L ρ G (assignTail pl v st) (assignTailT (Place.ren p ρ pl) v G) := by
  refine (assignTail_sim hp h pl v he).touch fun a t ht => ?_
  obtain ⟨hv, hs⟩ := assignTail_views ht
  have hx : p.nul pl.root = false := by
    cases hx : p.nul pl.root
    · rfl
    · have e := h.env pl.root
      rw [rn_nul hx, h.nonul _ hx] at e
      simp only [Place.ren, rn_nul hx] at hs
      rw [← e] at hs; cases hs
  simp only [Place.ren, rn_of hx, List.mem_singleton, forall_eq]
  exact ⟨fun w e hw hl hv' => (he hx).2.2 w e hw hl (by rw [← hv]; exact hv'), ⟨pl.root, hx, rfl⟩⟩

/-- A write of a whole variable sets it and changes no other variable or entry. -/
theorem assignTailT_nil (h : assignTailT pl v G = .ok a t) (hpl : pl.path = []) :
    t.env[pl.root]? = some v ∧ (∀ z, z ≠ pl.root → t.env[z]? = G.env[z]?) ∧ t.views = G.views := by
  unfold assignTailT at h
  cases h0 : assignTail pl v G with
  | err => rw [h0] at h; cases h
  | ok a' s =>
    rw [h0] at h
    cases h
    have hv := (assignTail_views h0).1
    unfold assignTail at h0
    simp only [bind_apply] at h0
    cases h1 : getVar pl.root G with
    | err => rw [h1] at h0; cases h0
    | ok old s' =>
      obtain ⟨-, rfl⟩ := getVar_some h1
      rw [h1, hpl] at h0
      simp only [writePath, pure, setVar, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at h0
      cases h0
      refine ⟨?_, fun z hz => ?_, hv⟩
      · show (Std.HashMap.insert _ pl.root v)[pl.root]? = _; rw [getElem?_insert_env, if_pos rfl]
      · show (Std.HashMap.insert _ pl.root v)[z]? = _; rw [getElem?_insert_env, if_neg (Ne.symm hz)]

theorem assertTail_sim (h : Rel p L ρ st G) (v : Value) :
    Sim p L ρ G (assertTail v st) (assertTail v G) := by
  unfold assertTail
  refine Sim.bindRO h (asBool_ro v) fun b _ => ?_
  cases b
  · exact Sim.panic h.out
  · exact Sim.ok h Mono.refl

theorem unit_sim (h : Rel p L ρ st G) : Sim p L ρ G ((fun _ => (pure () : M Unit)) a st) ((fun _ => (pure () : M Unit)) a G) :=
  Sim.ok h Mono.refl

theorem SigRel.refl_of (hu : ∀ w, e ≠ .unsupported w) : SigRel e e := by
  cases e <;> simp_all [SigRel]

theorem loopStep_sim (h : Sim p L ρ G r r') (l : String) : Sim p L ρ G (loopStep l r) (loopStep l r') := by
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

theorem try_sim (h : Sim p L ρ G r r') :
    Sim p L ρ G ((r.map tryOk).catch tryHandler) ((r'.map tryOk).catch tryHandler) := by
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

theorem simpleStmt_sim (hp : Good p) (h : Rel p L ρ st G) (s : Stmt) (hc : s.compound = false) :
    Sim p L ρ G (simpleStmt p s st) (simpleStmt p (Stmt.ren p ρ s) G) := by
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

theorem atomValue_var_inv (h : atomValue p (.var z) G = .ok v t) (hz : p.nul z = false) : G.env[z]? = some v := by
  cases e : G.env[z]? with
  | some w => simp [atomValue, e] at h; rw [h.1]
  | none =>
    have : (p.shapes[z]? == some []) = false := hz
    simp [atomValue, e, this, unsupported] at h

/-- Under the invariant a view argument reads through the table as its location's value. -/
theorem viewArg_eq (hp : Good p) (hi : Inv p L ρ G) (a : Arg) (hL : ∀ y ∈ Arg.names a, L y)
    (he : evArg p (Arg.ren p ρ a) G = .ok v G) : viewArg G (Arg.ren p ρ a) v = v := by
  cases a with
  | val k a =>
    cases a with
    | var x =>
      simp only [Arg.ren, Atom.ren]
      cases v with
      | str t =>
        simp only [viewArg]
        cases hv : G.views[rn p ρ x]? with
        | none => rfl
        | some e =>
          obtain ⟨src, lo, hi'⟩ := e
          cases hx : p.nul x
          · rw [rn_of hx] at hv
            simp only [Arg.ren, Atom.ren, evArg, rn_of hx] at he
            obtain ⟨s, h1, -, -, h4⟩ := hi.vsync x hx (hL x (by simp [Arg.names, Arg.var?])) _ hv
            simp only at h1
            simp only [h1]
            have := atomValue_var_inv he (hi.nnul hp hx)
            rw [this] at h4; simp only [Option.bind_some, Value.strItem, Option.some.injEq] at h4; rw [h4]
          · rw [rn_nul hx] at hv
            have := (hi.vclean x (by rw [hv]; rfl)).nul hp; rw [hx] at this; cases this
      | _ => rfl
    | _ => rfl
  | cap n => rfl
  | clos f caps => rfl

theorem viewArgs_map (hp : Good p) (hi : Inv p L ρ G) : ∀ (args : List Arg) (vs : List Value),
    (∀ y ∈ args.flatMap Arg.names, L y) →
    All2 (fun a v => evArg p a G = .ok v G) (args.map (Arg.ren p ρ)) vs →
    ((args.map (Arg.ren p ρ)).zip vs).map (fun av => viewArg G av.1 av.2) = vs
  | [], [], _, _ => rfl
  | a :: args, v :: vs, hL, ⟨h1, h2⟩ => by
    simp only [List.map_cons, List.zip_cons_cons]
    rw [viewArg_eq hp hi a (fun y hy => hL y (by simp only [List.flatMap_cons]; exact List.mem_append.2 (.inl hy))) h1,
      viewArgs_map hp hi args vs
        (fun y hy => hL y (by simp only [List.flatMap_cons]; exact List.mem_append.2 (.inr hy))) h2]
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

/-- So a built-in takes the values the copy semantics passes. -/
theorem viewArgs_eq (hp : Good p) (hi : Inv p L ρ G) {c : Call} (hL : ∀ y ∈ Call.names c, L y)
    (he : evalArgs p (c.args.map (Arg.ren p ρ)) G = .ok vs G) : viewArgs G (Call.ren p ρ c) vs = vs := by
  unfold viewArgs
  split
  · exact viewArgs_map hp hi c.args vs (fun y hy => hL y (List.mem_append.2 (.inr hy))) (evalArgs_inv he).2
  · rfl


/-- The views a call passes are live: every view still to be read is. -/
theorem liveArgs_ren (hp : Good p) (hi : Inv p L ρ G) {args : List Arg} (hL : ∀ y ∈ args.flatMap Arg.names, L y) :
    LiveArgs G (args.map (Arg.ren p ρ)) := fun k y e hm he => by
  obtain ⟨a, ha, ea⟩ := List.mem_map.1 hm
  cases a with
  | val k' b =>
    cases b with
    | var x =>
      simp only [Arg.ren, Atom.ren, Arg.val.injEq, Atom.var.injEq] at ea
      obtain ⟨-, rfl⟩ := ea
      cases hx : p.nul x
      · rw [rn_of hx] at he ⊢
        exact hi.vlive x e hx (hL x (List.mem_flatMap.2 ⟨_, ha, by simp [Arg.names, Arg.var?]⟩)) he
      · rw [rn_nul hx] at he
        have := (hi.vclean x (by rw [he]; rfl)).nul hp; rw [hx] at this; cases this
    | _ => simp [Arg.ren, Atom.ren] at ea
  | _ => simp [Arg.ren] at ea

/-- A call of a std function on views, run by the reference semantics. -/
theorem callFn_str (h : CallFn p G c r) (hv : c.viaVar = false) (hn : strName c.callee = true) :
    (∃ e s, r = .err e s) ∨ ∃ vs, evalArgs p c.args G = .ok vs G ∧
      r = strOp c.callee (viewArgs G c vs) { G with rview := none } := by
  cases h with
  | argsErr _ => exact .inl ⟨_, _, rfl⟩
  | builtin he _ _ hb =>
    obtain ⟨rfl, -⟩ := evalArgs_inv he
    rw [builtin_str hn] at hb; cases hb
    exact .inr ⟨_, he, rfl⟩
  | unknown _ _ hb _ => rw [builtin_str hn] at hb; cases hb
  | fn _ _ hb _ _ _ => rw [builtin_str hn] at hb; cases hb
  | closNone _ hv' _ => rw [hv] at hv'; cases hv'
  | closUnknown _ hv' _ _ => rw [hv] at hv'; cases hv'
  | clos _ hv' _ _ _ => rw [hv] at hv'; cases hv'

/-- What a view of `z` covers, from a store where `z`'s view is in sync. -/
theorem viewOf_sync (hz : VSyncAt G z) (h : viewOf G z = some e) :
    ∃ s, G.env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ s.length ∧
      (G.env[z]?).bind Value.strItem = some (sub s e.2.1 e.2.2) := by
  unfold viewOf at h
  split at h
  · cases h; exact hz _ (by assumption)
  · split at h
    · cases h; rename_i s hs; exact ⟨s, hs, Nat.zero_le _, Nat.le_refl _, by rw [sub_all, hs]; rfl⟩
    · cases h

/-- A view `let`'s right-hand side, run by the reference semantics from a store where its source's
view is in sync: the store does not change, and the value is the chars the entry covers. -/
theorem viewEntry_src {c : Call} (hs : (Rhs.call c).viewSrc? = some z) (h : viewEntry p st c = some e) :
    e.1 = z ∨ ∃ e', st.views[z]? = some e' ∧ e'.1 = e.1 := by
  unfold viewEntry at h
  split at h
  · cases h
  · rename_i y hy
    rw [hs] at hy; cases hy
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

theorem view_val {c : Call} (hs : (Rhs.call c).viewSrc? = some z) (hz : p.nul z = false) (hsync : VSyncAt G z)
    (hva : ∀ vs, evalArgs p c.args G = .ok vs G → viewArgs G c vs = vs)
    (h : Ref.EvalRhs p G (.call c) (.ok v t)) (hE : viewEntry p G c = some e) :
    t = { G with rview := none } ∧ ∃ s, G.env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ s.length ∧
      v = .str (sub s e.2.1 e.2.2) := by
  obtain ⟨hvv, hname, rest, hargs⟩ := viewSrc_call hs
  have hstr : strName c.callee = true := by rcases hname with h | h <;> simp [strName, h]
  generalize hR : Rhs.call c = R at h
  generalize hres : (Res.ok v t : Res Value) = res at h
  cases h with
  | simple hc => subst hR; simp [Rhs.calls] at hc
  | prop _ => cases hR
  | try_ _ => cases hR
  | call hc =>
    cases hR
    rcases callFn_str hc hvv hstr with ⟨e', s', he'⟩ | ⟨vs, hev, hr⟩
    · rw [he'] at hres; cases hres
    rw [← hres] at hr
    rw [hva vs hev] at hr
    have hall := (evalArgs_inv hev).2
    rw [hargs] at hall
    unfold viewEntry at hE
    rw [hs] at hE
    rcases hname with hn | hn
    · rw [hn] at hr hE
      simp only [beq_self_eq_true, ↓reduceIte] at hE
      obtain ⟨s, h1, h2, h3, h4⟩ := viewOf_sync hsync hE
      simp only [strOp, show ("std.text.view" == "std.str_slices.char_count") = false from rfl,
        show ("std.text.view" == "std.str_slices.slice_clamped") = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hr
      rcases vs with _ | ⟨v0, vs⟩ <;> simp only [All2, and_false] at hall
      obtain ⟨h0, -⟩ := hall
      have h0' := atomValue_var_inv h0 hz
      rw [h0'] at h4
      cases v0 with
      | str t =>
        simp only [Option.bind_some, Value.strItem, Option.some.injEq] at h4; subst h4
        cases vs with
        | nil => cases hr; exact ⟨rfl, s, h1, h2, h3, rfl⟩
        | cons => simp [unsupported] at hr
      | _ => simp [unsupported] at hr
    · rw [hn] at hr hE
      simp only [show ("std.str_slices.slice_clamped" == "std.text.view") = false from rfl, Bool.false_eq_true,
        ↓reduceIte] at hE
      simp only [strOp, show ("std.str_slices.slice_clamped" == "std.str_slices.char_count") = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hr
      rw [hargs] at hE
      split at hE
      · rename_i hd conv a conv' b heq
        simp only [List.cons.injEq] at heq
        obtain ⟨-, rfl⟩ := heq
        rcases vs with _ | ⟨v0, _ | ⟨va, _ | ⟨vb, _ | ⟨_, _⟩⟩⟩⟩ <;> simp only [All2, and_false] at hall
        obtain ⟨h0, ha, hb, -⟩ := hall
        simp only [evArg] at ha hb
        rw [ha, hb] at hE
        simp only at hE
        split at hE
        · rename_i a' b' src lo hi hoa hob hvw
          cases hE
          obtain ⟨s, h1, h2, h3, h4⟩ := viewOf_sync hsync hvw
          simp only at h1 h2 h3 h4
          have h0' := atomValue_var_inv h0 hz
          rw [h0'] at h4
          have hv0 : v0 = .str (sub s lo hi) := by
            cases v0 with
            | str t => simp only [Option.bind_some, Value.strItem, Option.some.injEq] at h4; rw [h4]
            | _ => simp [unsupported] at hr
          subst hv0
          simp only [hoa, hob] at hr
          cases hr
          obtain ⟨c1, c2⟩ := clampR_le (hi - lo) a' b'
          have hl : (sub s lo hi).length = hi - lo := sub_length h2 h3
          refine ⟨rfl, s, h1, by simp only; omega, by simp only; omega, ?_⟩
          simp only
          rw [sliceClamped_eq, hl, sub_sub h2 c1 c2]
        · cases hE
      · cases hE

theorem evalArgs_uerr : UErr (evalArgs p args) := by
  rw [evalArgs_eq]
  exact mapM_loop_uerr (fun a => by cases a with
    | val k a => exact atomValue_uerr
    | cap n => exact getVar_uerr
    | clos f caps => exact closValue_uerr) args []

theorem atoms_uerr : UErr (List.mapM (atomValue p) as) := mapM_loop_uerr (fun _ => atomValue_uerr) as []

/-- A `become` signal passes the frame's `inout` parameters `io` in place: each to an `inout`
parameter of the callee, with the parameter's current value, and to a parameter a call passes by
copy (`Param.viewIn`) only one that may hold a view too. -/
def BecOk (p : Prog) (io : List (Option String)) (K : Prop) (r : Res α) : Prop :=
  ∀ g gargs s, r = .err (.become g gargs) s → K ∧ ∀ g', p.fns[g]? = some g' →
    io.length = gargs.length ∧
    All2 (fun (xa : Option String × Value) (q : Param) => ∀ y, xa.1 = some y →
      q.conv = .inout ∧ s.env[y]? = some xa.2) (io.zip gargs) g'.params ∧
    All2 (fun (y : Option String) (q : Param) => q.viewIn p = true → ∃ x, y = some x ∧ p.mv x = true) io g'.params

theorem BecOk.of_err {r : Res α} (h : ∀ g gargs s, r ≠ .err (.become g gargs) s) : BecOk p io K r :=
  fun g gargs s e => (h g gargs s e).elim

theorem BecOk.mono {r : Res α} (h : BecOk p io K r) (hk : K → K') : BecOk p io K' r :=
  fun g gargs s e => ⟨hk (h g gargs s e).1, (h g gargs s e).2⟩

theorem BecOk.uerr {m : M α} (hm : UErr m) {k : α → M β} (hk : ∀ a s, m st = .ok a s → BecOk p io K (k a s)) :
    BecOk p io K ((m >>= k) st) := by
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

theorem All2.mem_zip {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs → (a, b) ∈ as.zip bs → R a b
  | [], [], _, h => by simp at h
  | a' :: as, b' :: bs, h, hm => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · exact h.1
    · exact All2.mem_zip h.2 hm
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- A call's targets hold no view where the parameters passed them are `inout` and a call passes
none of them by copy. -/
theorem TgtFree.of_conv (hf : f.clean p = true)
    (hc : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt)
    (hv : ∀ q k, (q, some k) ∈ f.params.zip tgt → q.viewIn p = false)
    (hk : ∀ k, some k ∈ tgt → p.mv k = false) : TgtFree p f tgt := fun q k hm => by
  refine ⟨hk k (List.of_mem_zip hm).2, ?_⟩
  cases e : p.mv q.name
  · rfl
  · have := hv q k hm
    rw [Fn.clean_inoutMv hf (List.of_mem_zip hm).1 (All2.mem_zip hc hm rfl) e] at this
    cases this

theorem mem_zip_right : ∀ {as : List α} {bs : List β}, as.length = bs.length → b ∈ bs → ∃ a, (a, b) ∈ as.zip bs
  | [], [], _, h => by simp at h
  | a :: as, b' :: bs, hl, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, by simp⟩
    · obtain ⟨a', ha⟩ := mem_zip_right (by simpa using hl) h
      exact ⟨a', by simp [ha]⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem TgtFree.tgts (h : TgtFree p f tgt) (hl : f.params.length = tgt.length) :
    ∀ k, some k ∈ tgt → p.mv k = false := fun k hk =>
  let ⟨q, hq⟩ := mem_zip_right hl hk; (h q k hq).1

theorem Call.clean_fn {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) :
    c.args.all (Arg.cleanRef p) = true ∧ exclusiveArgs c.args = true ∧ exclusiveCaps c.args = true ∧
      c.args.length = f.params.length ∧
      ((c.args.zip f.params).all fun (a, q) => a.convOk q && (a.refCaps.isEmpty || f.keeps q.name)) = true := by
  simp only [Call.clean, hv, hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  refine ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.2.1.2, List.all_eq_true.2 fun aq haq => ?_⟩
  have := List.all_eq_true.1 hc.2.2 aq haq
  simp only [Bool.and_eq_true, Bool.or_eq_true] at this ⊢
  exact ⟨this.1.1, this.1.2.imp id fun h => h.1⟩

/-- A direct call writes a variable that may hold a view only by copy, and passes a closure that
captures by reference only at a parameter that holds no view. -/
theorem Call.clean_mv {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) :
    (∀ x ∈ c.args.flatMap Arg.writes, x ∉ c.copyKeys p f → p.mv x = false) ∧
      ∀ a q, (a, q) ∈ c.args.zip f.params → a.refCaps.isEmpty = false → p.mv q.name = false := by
  simp only [Call.clean, hv, hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  refine ⟨fun x hx hxC => ?_, fun a q haq hr => ?_⟩
  · have := List.all_eq_true.1 hc.2.1.1 x hx
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
    exact this.resolve_right hxC
  · have := List.all_eq_true.1 hc.2.2 (a, q) haq
    simp only [hr, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.2.2

/-- A direct call passes to a parameter that may hold a view only a variable that may too. -/
theorem Call.clean_viewIn {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) :
    ∀ a q, (a, q) ∈ c.args.zip f.params → q.viewIn p = true → ∃ x, a.inoutVar? = some x ∧ p.mv x = true := by
  simp only [Call.clean, hv, hf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  intro a q haq hq
  have := List.all_eq_true.1 hc.2.2 (a, q) haq
  simp only [hq, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  cases e : a.inoutVar? with
  | none => rw [e] at this; simp at this
  | some x => rw [e] at this; exact ⟨x, rfl, by simpa using this.2⟩

theorem Call.clean_conv {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) : All2 (fun a q => a.convOk q = true) c.args f.params := by
  obtain ⟨-, -, -, hlen, hconv⟩ := Call.clean_fn hc hv hf
  exact All2.imp (fun a q h => by simp only [Bool.and_eq_true] at h; exact h.1)
    (All2.of_zip (f := fun a q => a.convOk q && (a.refCaps.isEmpty || f.keeps q.name)) hlen hconv)

theorem All2.map_of_mem {R : β → γ → Prop} (f : α → β) : ∀ {as : List α} {bs : List γ},
    as.length = bs.length → (∀ a b, (a, b) ∈ as.zip bs → R (f a) b) → All2 R (as.map f) bs
  | [], [], _, _ => trivial
  | a :: as, b :: bs, hl, h =>
    ⟨h a b (by simp), All2.map_of_mem f (by simpa using hl) fun a' b' hm => h a' b' (List.mem_cons_of_mem _ hm)⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- A `become` passes to a parameter a call passes by copy only a parameter of the frame that may
hold a view, so not one the frame got a location for: the callee gets no location there. -/
theorem bec_noView : ∀ (ps : List Param) (ts : List (Option String)) (gps : List Param),
    All2 (fun (y : Option String) (q : Param) => q.viewIn p = true → ∃ x, y = some x ∧ p.mv x = true)
      (ps.map fun q => if q.conv == .inout then some q.name else none) gps →
    (∀ q k, (q, some k) ∈ ps.zip ts → p.mv q.name = false) →
    ∀ q k, (q, some k) ∈ gps.zip ts → q.viewIn p = false
  | [], _, [], _, _, _, _, hm => by simp at hm
  | [], _, _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, _, [], h, _, _, _, _ => h.elim
  | _ :: _, [], _ :: _, _, _, _, _, hm => by simp at hm
  | q0 :: ps, t :: ts, g :: gps, ⟨h1, h2⟩, hf, q, k, hm => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm
    · cases e : q.viewIn p
      · rfl
      · obtain ⟨x, hx, hmx⟩ := h1 e
        have h0 := hf q0 k (by simp)
        cases hc : (q0.conv == .inout)
        · simp [hc] at hx
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hx
          subst hx; rw [h0] at hmx; cases hmx
    · exact bec_noView ps ts gps h2 (fun q' k' hm' => hf q' k' (List.mem_cons_of_mem _ hm')) q k hm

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

theorem simpleStmt_bec (s : Stmt) (hc : Stmt.clean p io s = true) (hk : ∀ c, s = .become c → K) :
    BecOk p io K (simpleStmt p s st) := by
  cases s with
  | become c =>
    simp only [simpleStmt]
    split
    · refine BecOk.uerr evalArgs_uerr fun vs s' he => ?_
      intro g gargs s e
      refine ⟨hk c rfl, fun g' hg => ?_⟩
      simp only [throw_apply, Res.err.injEq, Sig.become.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      obtain ⟨rfl, hall⟩ := evalArgs_inv he
      simp only [Stmt.clean, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      obtain ⟨⟨⟨hv, hcl⟩, hargs⟩, rfl⟩ := hc
      exact ⟨by simp [All2.length hall], bec_all2 _ _ _ hall hargs (Call.clean_conv hcl hv hg),
        All2.map_of_mem _ (Call.clean_fn hcl hv hg).2.2.2.1 fun a q haq hq =>
          let ⟨x, hx, hm⟩ := Call.clean_viewIn hcl hv hg a q haq hq; ⟨x, hx, hm⟩⟩
    · exact BecOk.of_err fun _ _ _ e => by cases e
  | break_ | continue_ | unreachable => exact BecOk.of_err fun _ _ _ e => by cases e
  | ret | fail => exact BecOk.uerr atomValue_uerr fun _ _ _ => BecOk.of_err fun _ _ _ e => by cases e
  | jump => exact BecOk.uerr atoms_uerr fun _ _ _ => BecOk.of_err fun _ _ _ e => by cases e
  | _ => exact BecOk.of_err fun _ _ _ e => by cases e

/-! ## Calls: the caller's side -/

/-- The callee's `inout` locations, by position: only for `inout` parameters, in older frames,
holding the arguments, and distinct, with no entry and no view entry. View entries are at older
frames' locations or at the callee's frame (`VEntOk`). -/
structure TgtOk (f : Fn) (args : List Value) (tgt : List (Option String)) (G : St) : Prop where
  conv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt
  val : All2 (fun (a : Value) (t : Option String) => ∀ k, t = some k → Keyed k G.next ∧ G.env[k]? = some a)
    args tgt
  nodup : (tgt.filterMap id).Nodup
  noent : ∀ k, some k ∈ tgt → G.ptrs[k]? = none
  vclean : ∀ k, (G.views[k]?).isSome → Keyed k (G.next + 1)
  vnoent : ∀ k, some k ∈ tgt → G.views[k]? = none

def OutsOk (outs : List (Option Value)) (tgt : List (Option String)) (G : St) : Prop :=
  All2 (fun o (t : Option String) => ∀ k, t = some k → ∃ w, o = some w ∧ G.env[k]? = some w) outs tgt

def FailOutsOk (outs : List Value) (tgt : List (Option String)) (G : St) : Prop :=
  All2 (fun o (t : Option String) => ∀ k, t = some k → G.env[k]? = some o) outs tgt

/-- What a call does to the store: it grows, keeps every location of the caller's frames but
the targets and the capture locations of the new frame's entries, and keeps the pointer table's
entries. -/
structure Step (tgt : List (Option String)) (G G' : St) : Prop where
  next : G.next ≤ G'.next
  grow : ∀ z : String, (G.env[z]?).isSome → (G'.env[z]?).isSome
  keep : ∀ z : String, Keyed z G.next → some z ∉ tgt → (∀ y, ¬PtrAt G (key G.next y) z) →
    G'.env[z]? = G.env[z]?
  clean : Clean G'
  pclean : PClean G' G'.next
  pkeep : ∀ k, Keyed k G.next → G'.ptrs[k]? = G.ptrs[k]?
  wkeep : ∀ z : String, Keyed z G.next → some z ∉ tgt → (∀ y, ¬PtrAt G (key G.next y) z) →
    G'.ver z = G.ver z

/-- The final closures of the parameters (named `ns`) the call's entries are at: each of the
entry's function, holding at each recorded position the value at the recorded location. -/
def PtrOuts (ns : List String) (outs : List (Option Value)) (G G' : St) : Prop :=
  ∀ (j : Nat) y g ls, ns[j]? = some y → G.ptrs[key G.next y]? = some (g, ls) →
    ∃ vs, outs[j]? = some (some (.clos g vs)) ∧
      ∀ (i : Nat) (l : String), ls[i]? = some (some l) → G'.env[l]? = vs[i]?

def PtrOutsF (ns : List String) (outs : List Value) (G G' : St) : Prop :=
  ∀ (j : Nat) y g ls, ns[j]? = some y → G.ptrs[key G.next y]? = some (g, ls) →
    ∃ vs, outs[j]? = some (.clos g vs) ∧
      ∀ (i : Nat) (l : String), ls[i]? = some (some l) → G'.env[l]? = vs[i]?

def failV (v : Value) (outs : List Value) : Value :=
  .data "__fail" [("value", v), ("outs", .tuple outs)]

/-- A call of the copy semantics (caller frame `saved`) and of the reference semantics (from
store `G`, `inout` locations `tgt`) end the same way. -/
def CallRel (saved : Env) (ns : List String) (tgt : List (Option String)) (G : St) :
    Res (Value × List (Option Value)) → Res Value → Prop
  | .ok (v, outs) s, .ok v' G' =>
      v' = v ∧ s.env = saved ∧ s.out = G'.out ∧ OutsOk outs tgt G' ∧ Step tgt G G' ∧ PtrOuts ns outs G G'
  | .err e s, .err e' G' => s.out = G'.out ∧
      if e.weak then SigRel e e' else
        ∃ v outs, e = .fail (failV v outs) ∧ e' = .fail v ∧ s.env = saved ∧
          FailOutsOk outs tgt G' ∧ Step tgt G G' ∧ PtrOutsF ns outs G G'
  | _, _ => False

theorem Step.rview (h : Step tgt G G') (o : Option (String × Nat × Nat)) : Step tgt G { G' with rview := o } :=
  ⟨h.next, h.grow, h.keep, h.clean, ⟨h.pclean.keys, h.pclean.ptrs⟩, h.pkeep, h.wkeep⟩

/-- The entry a call hands back is no part of how its results relate. -/
theorem CallRel.setRview (h : CallRel saved ns tgt G r r') (o : Option (String × Nat × Nat)) :
    CallRel saved ns tgt G r (r'.setRview o) := by
  rcases r with ⟨⟨v, outs⟩, s⟩ | ⟨e, s⟩ <;> rcases r' with ⟨v', G'⟩ | ⟨e', G'⟩ <;>
    simp only [CallRel, Res.setRview] at h ⊢
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.rview o, h.2.2.2.2.2⟩
  · refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2
    · rename_i hw; rw [if_pos hw]; exact h2
    · rename_i hw; rw [if_neg hw]
      obtain ⟨v, outs, h3, h4, h5, h6, h7, h8⟩ := h2
      exact ⟨v, outs, h3, h4, h5, h6, h7.rview o, h8⟩

theorem targets_ren (hp : Good p) : ∀ (ps : List Param) (args : List Arg),
    All2 (fun a q => a.convOk q = true) args ps → args.all (Arg.cleanRef p) = true →
    (∀ q ∈ ps, q.viewIn p = false) →
    (ps.zip (args.map (Arg.ren p ρ))).map (fun
      | (q@{ conv := .inout, .. }, .val _ (.var k)) => if q.viewIn p && p.mv k then none else some k
      | _ => none) = args.map fun a => a.inoutVar?.map ρ
  | [], [], _, _, _ => rfl
  | q :: ps, a :: args, ⟨hq, hs⟩, hc, hvi => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    simp only [List.map_cons, List.zip_cons_cons,
      targets_ren hp ps args hs hc.2 fun q' h => hvi q' (List.mem_cons_of_mem _ h), List.cons.injEq, and_true]
    have hq0 := hvi q (List.mem_cons_self ..)
    obtain ⟨cv, nm, ty, cap⟩ := q
    cases a with
    | cap n => cases cv <;> rfl
    | clos => cases cv <;> rfl
    | val k b =>
      simp only [Arg.convOk, beq_iff_eq] at hq
      subst hq
      cases k <;> cases b <;> simp [Arg.ren, Atom.ren, Arg.inoutVar?, hq0]
      rename_i x
      have hn : p.nul x = false := by simpa [Arg.cleanRef, Arg.clean] using hc.1
      exact rn_of hn
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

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

theorem Arg.cleanRef_of {a : Arg} (h : a.clean p = true) : a.cleanRef p = true := by
  cases a with
  | clos g caps =>
    simp only [Arg.clean, Arg.cleanRef, List.all_eq_true, Bool.or_eq_true] at h ⊢
    exact fun c hc => .inl (h c hc)
  | _ => exact h

theorem all_cleanRef {args : List Arg} (h : args.all (Arg.clean p) = true) : args.all (Arg.cleanRef p) = true :=
  List.all_eq_true.2 fun a ha => Arg.cleanRef_of (List.all_eq_true.1 h a ha)

theorem inoutVar_clean {args : List Arg} (hc : args.all (Arg.cleanRef p) = true) (hx : x ∈ args.filterMap Arg.inoutVar?) :
    p.nul x = false := by
  obtain ⟨a, ha, hx⟩ := List.mem_filterMap.1 hx
  have := List.all_eq_true.1 hc a ha
  cases a with
  | cap => cases hx
  | clos => cases hx
  | val k b => cases k <;> cases b <;> simp_all [Arg.inoutVar?, Arg.cleanRef, Arg.clean]

theorem nodup_filterMap_map (hi : Inv p L ρ G) (args : List Arg)
    (hc : args.all (Arg.cleanRef p) = true) (hn : (args.filterMap Arg.inoutVar?).Nodup) :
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

theorem tgt_val (hp : Good p) (h : Rel p L ρ st G) : ∀ {args : List Arg} {vs : List Value},
    All2 (fun a v => evArg p a st = .ok v st) args vs → args.all (Arg.cleanRef p) = true →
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
      have hn : p.nul x = false := by simpa [Arg.cleanRef, Arg.clean] using hc.1
      refine ⟨h.inv.range x hn, ?_⟩
      rw [← rn_of (ρ := ρ) hn, ← h.env x]
      exact evArg_var hn h1
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem mem_tgt {args : List Arg} (h : some z ∈ args.map fun a => a.inoutVar?.map ρ) :
    ∃ x ∈ args.filterMap Arg.inoutVar?, ρ x = z := by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 h
  cases e1 : a.inoutVar? with
  | none => simp [e1] at e
  | some x => simp [e1] at e; exact ⟨x, List.mem_filterMap.2 ⟨a, ha, e1⟩, e⟩

theorem mem_writes {args : List Arg} (h : x ∈ args.filterMap Arg.inoutVar?) : x ∈ args.flatMap Arg.writes := by
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 h
  exact List.mem_flatMap.2 ⟨a, ha, by simp [Arg.writes, e]⟩

theorem noWrite_inout {c : Call} (h : x ∈ c.args.filterMap Arg.inoutVar?) : c.noWrite x = false := by
  simp only [Call.noWrite, Bool.not_eq_false', List.contains_iff_mem]; exact mem_writes h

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

theorem PClean.nokey (hc : PClean G G.next) : ¬PtrAt G (key G.next y) z := fun ⟨g, ls, e, _⟩ => by
  obtain ⟨m, w, e', hm⟩ := hc.keys _ (by rw [e]; rfl); have := (key_inj e').1; omega

/-- A call's effect on the caller, whose targets `ts` are its variables' locations: monotone. -/
theorem Step.mono (h : Inv p L ρ G) (hs : Step ts G G')
    (hts : ∀ z, some z ∈ ts → ∃ x, p.nul x = false ∧ z = ρ x) : Mono p ρ G G' where
  next := hs.next
  grow := hs.grow
  keep z hz hr := hs.keep z hz (fun hm => by obtain ⟨x, hx, rfl⟩ := hts z hm; exact (hr x hx).1 rfl)
    (fun _ => h.pclean.nokey)
  pkeep k hk := hs.pkeep k hk
  prho x hx := hs.pkeep _ (h.range x hx)
  wkeep z hz hr := hs.wkeep z hz (fun hm => by obtain ⟨x, hx, rfl⟩ := hts z hm; exact (hr x hx).1 rfl)
    (fun _ => h.pclean.nokey)

/-- ... and keeps the caller's invariant, when no target has an entry or is a view or a source,
and the call leaves the caller's views alone. -/
theorem Step.inv (h : Inv p L ρ G) (hs : Step ts G G') (hv : VCall G G')
    (hts : ∀ z, some z ∈ ts → ∃ x, p.nul x = false ∧ z = ρ x ∧ Free p L ρ G x) : Inv p L ρ G' := by
  have hm := hs.mono h fun z hz => let ⟨x, hx, e, _⟩ := hts z hz; ⟨x, hx, e⟩
  have hkeep : ∀ z, Keyed z G.next → (∀ x, p.nul x = false → z = ρ x → Free p L ρ G x → False) →
      G'.env[z]? = G.env[z]? := fun z hz hn =>
    hs.keep z hz (fun hm' => by obtain ⟨x, hx, e, he⟩ := hts z hm'; exact hn x hx e he) (fun _ => h.pclean.nokey)
  have hwk : ∀ z, Keyed z G.next → (∀ x, p.nul x = false → z = ρ x → Free p L ρ G x → False) →
      G'.ver z = G.ver z := fun z hz hn =>
    hs.wkeep z hz (fun hm' => by obtain ⟨x, hx, e, he⟩ := hts z hm'; exact hn x hx e he) (fun _ => h.pclean.nokey)
  have hp : ∀ x z, p.nul x = false → PtrAt G' (ρ x) z → PtrAt G (ρ x) z := fun x z hx hp =>
    hp.of_eq (hm.prho x hx).symm
  refine ⟨fun x hx => (h.range x hx).mono hs.next, h.inj, hs.clean, hs.pclean, fun y hy g ls hl => ?_,
    fun x y z hx hy h1 => h.pdisj x y z hx hy (hp x z hx h1),
    fun x y z hx hy h1 h2 => h.pinj x y z hx hy (hp x z hx h1) (hp y z hy h2),
    fun x g ls hx e => h.pnodup x g ls hx (by rw [← hm.prho x hx]; exact e), fun k hk => ?_,
    fun y hy hy' => ?_, fun y hy hl e he => ?_, fun y e hy he hF => ?_, fun y e hy hl he => ?_,
    fun x e hx he => (h.vsrc x e hx (by rw [← hv.keep (h.range x hx)]; exact he)).imp id hm.foreign,
    fun x z hx hz => by
      have hz' := hp x z hx hz
      rw [hv.keep (h.pclean.ptrs _ _ hz').1]; exact h.pview x z hx hz',
    h.mvk, fun x e hx he => h.zmv x e hx (by rw [← hm.prho x hx]; exact he),
    fun x e hx he => h.vnself x e hx (by rw [← hv.keep (h.range x hx)]; exact he)⟩
  · rw [hm.prho y hy] at hl
    obtain ⟨cv, h1, h2⟩ := h.sync y hy g ls hl
    refine ⟨cv, ?_, fun i l hi => ?_⟩
    · rw [hkeep _ (h.range y hy) fun x hx e he => ?_]
      · exact h1
      · have := h.inj y x hy hx e; subst this; rw [he.1] at hl; cases hl
    · have hpa := PtrAt.mem hl hi
      rw [hkeep _ (h.pclean.ptrs _ _ hpa).1 fun x hx e _ => h.pdisj y x l hy hx hpa e]; exact h2 i l hi
  · by_cases e : G'.views[k]? = G.views[k]?
    · exact (h.vclean k (by rw [← e]; exact hk)).mono hs.next
    · rcases hv.2 k e with h' | h'
      · exact h'.elim
      · exact h'.2
  · rw [hv.keep (h.range y hy)] at hy'
    obtain ⟨s, h1⟩ := h.vstr y hy hy'
    refine ⟨s, ?_⟩
    rw [hkeep _ (h.range y hy) fun x hx ex hf => by rw [ex, hf.2.1] at hy'; cases hy']; exact h1
  · rw [hv.keep (h.range y hy)] at he
    obtain ⟨s, h1, h2, h3, h4⟩ := h.vsync y hy hl e he
    refine ⟨s, ?_, h2, h3, ?_⟩
    · rcases h.vsrc y e hy he with ⟨y', hy', e1⟩ | hF
      · rw [e1, hkeep _ (h.range y' hy') fun x hx ex hf => hf.2.2 y e hy hl he (by rw [e1, ex]), ← e1]
        exact h1
      · rw [hkeep _ hF.1 fun x hx ex _ => hF.ne hx ex]; exact h1
    · rw [hkeep _ (h.range y hy) fun x hx ex hf => by rw [ex, hf.2.1] at he; cases he]; exact h4
  · intro e' he'
    rw [hv.keep (h.range y hy)] at he he'
    rw [he] at he'; cases he'
    rcases h.vsrc y e hy he with ⟨y', hy', e1⟩ | hF0
    · exact absurd e1 (hF.ne hy')
    obtain ⟨s, h1, h2, h3, h4⟩ := h.vfor y e hy he hF0 e he
    refine ⟨s, ?_, h2, h3, ?_⟩
    · rw [hkeep _ hF0.1 fun x hx ex _ => hF0.ne hx ex]; exact h1
    · rw [hkeep _ (h.range y hy) fun x hx ex hf => by rw [ex, hf.2.1] at he; cases he]; exact h4
  · rw [hv.keep (h.range y hy)] at he
    have hl0 := h.vlive y e hy hl he
    simp only [Live] at hl0 ⊢
    rw [hwk _ (h.range y hy) fun x hx ex hf => by rw [ex, hf.2.1] at he; cases he]
    rcases h.vsrc y e hy he with ⟨y', hy', e1⟩ | hF
    · rw [e1, hwk _ (h.range y' hy') fun x hx ex hf => hf.2.2 y e hy hl he (by rw [e1, ex]), ← e1]; exact hl0
    · rw [hwk _ hF.1 fun x hx ex _ => hF.ne hx ex]; exact hl0

theorem wb_rel (hp : Good p) (h : Rel p L ρ st G) {args : List Arg}
    (hnn : ∀ x ∈ args.filterMap Arg.inoutVar?, p.nul x = false)
    (hnd : (args.filterMap Arg.inoutVar?).Nodup) (hstep : Step (args.map fun a => a.inoutVar?.map ρ) G G')
    (hk : ∀ x ∈ args.filterMap Arg.inoutVar?, Free p L ρ G x) (hv : VCall G G')
    (hw : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w) args outs)
    (s : St) (hs : s.env = st.env) (ho : s.out = G'.out) :
    Rel p L ρ { s with env := (args.zip outs).foldl wbStep s.env } G' ∧ Mono p ρ G G' := by
  have hget := wb_get (fun x => G'.env[ρ x]?) args outs s.env hw hnd
  have hnt : ∀ y, p.nul y = false → y ∉ args.filterMap Arg.inoutVar? →
      some (ρ y) ∉ args.map fun a => a.inoutVar?.map ρ := fun y hy hn hm => by
    obtain ⟨x, hx, e⟩ := mem_tgt hm
    exact hn (by rw [h.inv.inj y x hy (hnn x hx) e.symm]; exact hx)
  have hm := hstep.mono h.inv fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_tgt hz; exact ⟨x, hnn x hx, rfl⟩
  have hi := hstep.inv h.inv hv fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_tgt hz; exact ⟨x, hnn x hx, rfl, hk x hx⟩
  refine ⟨⟨ho, fun y => ?_, fun y hy => ?_, hi⟩, hm⟩
  · rw [hget y]
    split
    · rename_i hy; rw [rn_of (hnn y hy)]
    · rename_i hy
      rw [hs, h.env y]
      cases hn : p.nul y
      · rw [rn_of hn]; exact (hstep.keep _ (h.inv.range y hn) (hnt y hn hy) fun _ => h.inv.pclean.nokey).symm
      · rw [rn_nul hn, hstep.clean.nul hp hn, ← rn_nul (ρ := ρ) hn, ← h.env y, h.nonul y hn]
  · have : y ∉ args.filterMap Arg.inoutVar? := fun hm => by rw [hnn y hm] at hy; cases hy
    rw [hget y, if_neg this, hs]; exact h.nonul y hy

/-- The locations a call writes in place: its `inout` arguments but those `C` it passes by copy. -/
def ptrTgts (ρ : String → String) (C : List String) (args : List Arg) : List (Option String) :=
  args.map fun a => (a.inoutVar?.filter fun x => !C.contains x).map ρ

theorem mem_ptrTgts {args : List Arg} (h : some z ∈ ptrTgts ρ C args) :
    ∃ x ∈ args.filterMap Arg.inoutVar?, x ∉ C ∧ ρ x = z := by
  obtain ⟨a, ha, e⟩ := List.mem_map.1 h
  cases e1 : a.inoutVar? with
  | none => simp [e1] at e
  | some x =>
    simp [e1] at e
    obtain ⟨_, ⟨rfl, hxC⟩, rfl⟩ := e
    exact ⟨_, List.mem_filterMap.2 ⟨a, ha, e1⟩, hxC, rfl⟩

theorem All2.imp_mem {R S : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs →
    (∀ a ∈ as, ∀ b, R a b → S a b) → All2 S as bs
  | [], [], _, _ => trivial
  | a :: as, b :: bs, ⟨h1, h2⟩, h => ⟨h a List.mem_cons_self b h1,
      All2.imp_mem h2 fun a' ha' b' hr => h a' (List.mem_cons_of_mem _ ha') b' hr⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem copyOut_out {srcs : List String} : (Ref.copyOut srcs G kz).out = G.out := by
  unfold copyOut; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem copyOuts_out {srcs : List String} : ∀ (cs : List (String × String)) (G : St),
    (cs.foldl (Ref.copyOut srcs) G).out = G.out
  | [], _ => rfl
  | kz :: cs, G => by rw [List.foldl_cons, copyOuts_out cs, copyOut_out]

/-- The caller's side of a call that passes the variables `C` by copy (#3134): the write-back of
the copy semantics and, in the reference semantics, the call's writes in place followed by its
copy-outs `cs` keep the caller's frame related. -/
theorem copyOuts_rel {srcs : List String} (hp : Good p) (h : Rel p L ρ st G) {args : List Arg} {C : List String}
    {cs : List (String × String)}
    (hnn : ∀ x ∈ args.filterMap Arg.inoutVar?, p.nul x = false)
    (hnd : (args.filterMap Arg.inoutVar?).Nodup)
    (hCw : ∀ x ∈ C, x ∈ args.filterMap Arg.inoutVar? ∧ p.mv x = true) (hCn : C.Nodup)
    (hstep : Step (ptrTgts ρ C args) G G') (hv : VCall G G')
    (hk : ∀ x ∈ args.filterMap Arg.inoutVar?, x ∉ C → Free p L ρ G x)
    (hFC : ∀ x ∈ C, ∀ y e, p.nul y = false → L y → G.views[ρ y]? = some e → e.1 ≠ ρ x)
    (hcs : cs.map (·.1) = C.map ρ)
    (hzk : ∀ kz ∈ cs, kz.2 ∉ cs.map (·.1))
    (hsrc : ∀ kz ∈ cs, ∀ e, G'.views[kz.2]? = some e → srcs.contains e.1 = true → e.1 ∉ cs.map (·.1))
    (hval : ∀ kz ∈ cs, ∃ v, G'.env[kz.2]? = some v ∧ CopySrc p ρ srcs G' kz.1 kz.2 v)
    (hw : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧
      (x ∉ C → G'.env[ρ x]? = some w) ∧ (x ∈ C → ∃ z, (ρ x, z) ∈ cs ∧ G'.env[z]? = some w)) args outs)
    (s : St) (hs : s.env = st.env) (ho : s.out = G'.out) :
    Rel p L ρ { s with env := (args.zip outs).foldl wbStep s.env } (cs.foldl (copyOut srcs) G') ∧
      Mono p ρ G (cs.foldl (copyOut srcs) G') := by
  have hCC : ∀ x ∈ C, p.nul x = false := fun x hx => hnn x (hCw x hx).1
  have hm := hstep.mono h.inv fun z hz => by
    obtain ⟨x, hx, -, rfl⟩ := mem_ptrTgts hz; exact ⟨x, hnn x hx, rfl⟩
  have hi := hstep.inv h.inv hv fun z hz => by
    obtain ⟨x, hx, hxC, rfl⟩ := mem_ptrTgts hz; exact ⟨x, hnn x hx, rfl, hk x hx hxC⟩
  have hkC : ∀ y, p.nul y = false → ρ y ∈ cs.map (·.1) → y ∈ C := fun y hy hm' => by
    rw [hcs] at hm'
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hm'
    rw [h.inv.inj x y (hCC x hx) hy e] at hx; exact hx
  obtain ⟨hi2, hm2, he2, hk2⟩ := Inv.copyOuts (srcs := srcs) cs G' hi
    (fun kz hkz => by
      have : kz.1 ∈ C.map ρ := hcs ▸ List.mem_map.2 ⟨kz, hkz, rfl⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 this
      exact ⟨x, hCC x hx, (hCw x hx).2, e.symm⟩)
    hzk (by rw [hcs]; exact nodup_map_on hCn fun x hx y hy e => h.inv.inj x y (hCC x hx) (hCC y hy) e)
    hsrc
    (fun kz hkz y e hy hl he => by
      have : kz.1 ∈ C.map ρ := hcs ▸ List.mem_map.2 ⟨kz, hkz, rfl⟩
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 this
      rw [← ex]
      exact hFC x hx y e hy hl (by rw [← hv.keep (h.inv.range y hy)]; exact he))
    hval
  have hw2 : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧
      (cs.foldl (copyOut srcs) G').env[ρ x]? = some w) args outs :=
    All2.imp_mem hw fun a ha o hh x hx => by
      obtain ⟨w, ho', h1, h2⟩ := hh x hx
      refine ⟨w, ho', ?_⟩
      by_cases hxC : x ∈ C
      · obtain ⟨z, hz, hzw⟩ := h2 hxC
        rw [hk2 _ hz]; exact hzw
      · rw [he2 _ fun hm' => hxC (hkC x (hnn x (List.mem_filterMap.2 ⟨a, ha, hx⟩)) hm')]
        exact h1 hxC
  have hget := wb_get (fun x => (cs.foldl (copyOut srcs) G').env[ρ x]?) args outs s.env hw2 hnd
  refine ⟨⟨by rw [copyOuts_out]; exact ho, fun y => ?_, fun y hy => ?_, hi2⟩, hm.trans hm2⟩
  · rw [hget y]
    split
    · rename_i hy; rw [rn_of (hnn y hy)]
    · rename_i hy
      rw [hs, h.env y]
      cases hn : p.nul y
      · rw [rn_of hn]
        have hyC : y ∉ C := fun hyc => hy (hCw y hyc).1
        rw [he2 _ (fun hm' => hyC (hkC y hn hm'))]
        refine (hstep.keep _ (h.inv.range y hn) (fun hm' => ?_) fun _ => h.inv.pclean.nokey).symm
        obtain ⟨x, hx, -, e⟩ := mem_ptrTgts hm'
        exact hy (by rw [← h.inv.inj x y (hnn x hx) hn e]; exact hx)
      · rw [rn_nul hn, hi2.clean.nul hp hn, ← rn_nul (ρ := ρ) hn, ← h.env y, h.nonul y hn]
  · have : y ∉ args.filterMap Arg.inoutVar? := fun hm' => by rw [hnn y hm'] at hy; cases hy
    rw [hget y, if_neg this, hs]; exact h.nonul y hy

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

/-! ### Write-back of closures that capture by reference -/

/-- The writes of a closure's by-reference captures, as writes of `inout` arguments. -/
def capExp (caps : List (Conv × String)) (vs : List Value) : List (Arg × Option Value) :=
  (caps.zip vs).filterMap fun cv =>
    if cv.1.1 == .inout then some (.val .inout (.var cv.1.2), some cv.2) else none

/-- One argument's write-back, as writes of `inout` arguments. -/
def wbOne : Arg → Option Value → List (Arg × Option Value)
  | .clos g caps, some (.clos g' vs) => if g' == g then capExp caps vs else []
  | a, o => [(a, o)]

def wbExp (args : List Arg) (outs : List (Option Value)) : List (Arg × Option Value) :=
  (args.zip outs).flatMap fun ao => wbOne ao.1 ao.2

theorem wbOne_other {a : Arg} {o : Option Value} (h : ∀ g caps g' vs, a = .clos g caps → o = some (.clos g' vs) → False) :
    wbOne a o = [(a, o)] := by
  unfold wbOne; split
  · rename_i g caps g' vs; exact (h g caps g' vs rfl rfl).elim
  · rfl

theorem wbOne_single {R : Arg → Option Value → Prop} (a : Arg) (o : Option Value) (h : R a o) :
    All2 R ([(a, o)].map Prod.fst) ([(a, o)].map Prod.snd) := ⟨h, trivial⟩

theorem sub_flatMap {f : α → List β} : ∀ {l : List α} {a : α}, a ∈ l → (f a).Sublist (l.flatMap f)
  | b :: l, a, h => by
    simp only [List.flatMap_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (sub_flatMap h).trans (List.sublist_append_right _ _)

theorem writeCaps_exp (caps : List (Conv × String)) (vs : List Value) (s : St) :
    writeCaps caps vs s = .ok () { s with env := (capExp caps vs).foldl wbStep s.env } := by
  unfold writeCaps capExp
  generalize caps.zip vs = L
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨⟨k, x⟩, v⟩ := a
    cases k with
    | inout => exact ih _
    | let_ => exact ih s
    | sink => exact ih s

theorem writeBack_exp : ∀ (args : List Arg) (outs : List (Option Value)) (s : St),
    writeBack args outs s = .ok () { s with env := (wbExp args outs).foldl wbStep s.env }
  | [], _, s => rfl
  | _ :: _, [], s => rfl
  | a :: args, o :: outs, s => by
    have ih := writeBack_exp args outs
    unfold writeBack at ih ⊢
    have hw : wbExp (a :: args) (o :: outs) = wbOne a o ++ wbExp args outs := rfl
    rw [hw, List.foldl_append]
    simp only [List.zip_cons_cons]
    cases a with
    | cap n => exact ih s
    | clos g caps =>
      cases o with
      | none => exact ih s
      | some v =>
        cases v <;> try exact ih s
        rename_i g' vs
        by_cases hg : g' = g
        · subst hg
          simp only [List.forM, wbOne, beq_self_eq_true, ↓reduceIte, bind_apply, writeCaps_exp, Res.andThen]
          exact ih _
        · have hg' : (g' == g) = false := by simpa using hg
          simp only [List.forM, wbOne, hg', Bool.false_eq_true, ↓reduceIte, bind_apply, pure_apply, Res.andThen,
            List.foldl_nil]
          exact ih s
    | val k b =>
      cases k <;> cases b <;> try exact ih s
      cases o with
      | none => exact ih s
      | some v => exact ih _

/-- A position of a call after it returns: an `inout` argument's variable holds its final value,
and a closure that captures by reference came back as a closure of its function whose captures
are the final values of the captured variables. -/
def WbOk (ρ : String → String) (G' : St) (a : Arg) (o : Option Value) : Prop :=
  (∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w) ∧
  (∀ g caps, a = .clos g caps → (Arg.clos g caps).refCaps ≠ [] → ∃ vs, o = some (.clos g vs) ∧
    ∀ (i : Nat) x, caps[i]? = some (.inout, x) → G'.env[ρ x]? = vs[i]? ∧ (G'.env[ρ x]?).isSome)

theorem capExp_facts {g : String} : ∀ (caps : List (Conv × String)) (vs : List Value),
    (∀ (i : Nat) x, caps[i]? = some (.inout, x) → G'.env[ρ x]? = vs[i]? ∧ (G'.env[ρ x]?).isSome) →
    All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w)
      ((capExp caps vs).map Prod.fst) ((capExp caps vs).map Prod.snd) ∧
    ((capExp caps vs).map Prod.fst).filterMap Arg.inoutVar? = (Arg.clos g caps).refCaps
  | [], _, _ => ⟨trivial, rfl⟩
  | (k, x) :: caps, [], h => by
    cases k with
    | inout => have := (h 0 x rfl); simp at this
    | _ =>
      have ih := (capExp_facts (g := g) caps [] fun i y hi => h (i + 1) y hi).2
      refine ⟨trivial, ?_⟩
      simp only [capExp, List.zip_nil_right, List.filterMap_nil, List.map_nil] at ih ⊢
      simp only [Arg.refCaps, List.filterMap_cons] at ih ⊢
      simpa using ih
  | (k, x) :: caps, v :: vs, h => by
    have ih := capExp_facts (g := g) caps vs fun i y hi => h (i + 1) y hi
    cases k with
    | inout =>
      have h0 := (h 0 x rfl).1
      simp only [capExp, List.zip_cons_cons, List.filterMap_cons, beq_self_eq_true, ↓reduceIte,
        List.map_cons] at ih ⊢
      refine ⟨⟨fun y hy => ?_, ih.1⟩, ?_⟩
      · simp only [Arg.inoutVar?, Option.some.injEq] at hy; subst hy
        exact ⟨v, rfl, by simpa using h0⟩
      · simp only [List.filterMap_cons, Arg.inoutVar?, ih.2, Arg.refCaps, beq_self_eq_true, ↓reduceIte]
    | _ =>
      simp only [capExp, List.zip_cons_cons, List.filterMap_cons, List.map_cons] at ih ⊢
      simp only [Arg.refCaps, List.filterMap_cons] at ih ⊢
      simpa using ih

theorem wbExp_facts : ∀ (args : List Arg) (outs : List (Option Value)), args.length = outs.length →
    (∀ (j : Nat) a o, args[j]? = some a → outs[j]? = some o → WbOk ρ G' a o) →
    All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w)
      ((wbExp args outs).map Prod.fst) ((wbExp args outs).map Prod.snd) ∧
    ((wbExp args outs).map Prod.fst).filterMap Arg.inoutVar? = args.flatMap Arg.writes
  | [], [], _, _ => ⟨trivial, rfl⟩
  | a :: args, o :: outs, hl, h => by
    have ih := wbExp_facts args outs (by simpa using hl) fun j a o h1 h2 => h (j + 1) a o h1 h2
    have h0 := h 0 a o rfl rfl
    have hsplit : wbExp (a :: args) (o :: outs) = wbOne a o ++ wbExp args outs := rfl
    rw [hsplit, List.map_append, List.map_append, List.filterMap_append, List.flatMap_cons]
    have hone : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w)
          ((wbOne a o).map Prod.fst) ((wbOne a o).map Prod.snd) ∧
        ((wbOne a o).map Prod.fst).filterMap Arg.inoutVar? = a.writes := by
      cases a with
      | clos g caps =>
        by_cases hr : (Arg.clos g caps).refCaps = []
        · have hw : (Arg.clos g caps).writes = [] := by simp [Arg.writes, Arg.inoutVar?, hr]
          rw [hw]
          have hcopy : ∀ (vs : List Value) (i : Nat) x, caps[i]? = some (.inout, x) →
              G'.env[ρ x]? = vs[i]? ∧ (G'.env[ρ x]?).isSome := fun vs i x hi => by
            exfalso
            have : x ∈ (Arg.clos g caps).refCaps := by
              simp only [Arg.refCaps, List.mem_filterMap]
              exact ⟨(.inout, x), List.mem_of_getElem? hi, by simp⟩
            rw [hr] at this; cases this
          have hcp : ∀ o, (∀ g' vs, o ≠ some (.clos g' vs)) → All2 (fun a o => ∀ x, a.inoutVar? = some x →
              ∃ w, o = some w ∧ G'.env[ρ x]? = some w) ((wbOne (.clos g caps) o).map Prod.fst)
              ((wbOne (.clos g caps) o).map Prod.snd) ∧
              ((wbOne (.clos g caps) o).map Prod.fst).filterMap Arg.inoutVar? = [] := fun o ho => by
            rw [wbOne_other fun _ _ g' vs e e' => by cases e; exact ho g' vs e']
            exact ⟨wbOne_single _ _ (fun x hx => by cases hx), rfl⟩
          cases o with
          | none => exact hcp none fun _ _ e => by cases e
          | some v =>
            cases v with
            | clos g' vs =>
              by_cases hg : g' = g
              · subst hg
                simp only [wbOne, beq_self_eq_true, ↓reduceIte]
                have := capExp_facts (G' := G') (ρ := ρ) (g := g') caps vs (hcopy vs)
                rw [this.2, hr]; exact ⟨this.1, rfl⟩
              · have hg' : (g' == g) = false := by simpa using hg
                simp only [wbOne, hg', Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, rfl⟩
            | _ => exact hcp _ (fun _ _ e => by cases e)
        · obtain ⟨vs, rfl, hv⟩ := h0.2 g caps rfl hr
          simp only [wbOne, beq_self_eq_true, ↓reduceIte]
          have := capExp_facts (G' := G') (ρ := ρ) (g := g) caps vs hv
          refine ⟨this.1, ?_⟩
          rw [this.2]; simp [Arg.writes, Arg.inoutVar?]
      | cap n =>
        rw [wbOne_other fun _ _ _ _ e => by cases e]
        exact ⟨wbOne_single _ _ h0.1, rfl⟩
      | val k b =>
        rw [wbOne_other fun _ _ _ _ e => by cases e]
        exact ⟨wbOne_single _ _ h0.1, by cases k <;> cases b <;> rfl⟩
    refine ⟨All2.append hone.1 ih.1, by rw [hone.2, ih.2]⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

theorem wbExp_zip (l : List (Arg × Option Value)) : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-! ### What a call through a closure argument records -/

theorem foldl_insert_get {β : Type} : ∀ (bs : List (String × β)) (m : Std.HashMap String β),
    (bs.map Prod.fst).Nodup → ∀ k, (bs.foldl (fun m b => m.insert b.1 b.2) m)[k]? = (bs.lookup k).or m[k]?
  | [], m, _, k => by simp [List.lookup]
  | (y, v) :: bs, m, hn, k => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.foldl_cons]
    rw [foldl_insert_get bs _ hn.2 k, Std.HashMap.getElem?_insert, lookup_cons']
    by_cases hky : k = y
    · subst hky; simp [lookup_none hn.1]
    · have : (y == k) = false := by simpa using Ne.symm hky
      simp [hky, this]

theorem ptrBinds_keys : ∀ (ps : List Param) (args : List Arg), (ps.map (·.name)).Nodup →
    (((ps.zip args).filterMap fun (q, a) => (Arg.ptrs? a).map (key n q.name, ·)).map Prod.fst).Nodup ∧
    ∀ k, k ∈ ((ps.zip args).filterMap fun (q, a) => (Arg.ptrs? a).map (key n q.name, ·)).map Prod.fst →
      ∃ q ∈ ps, k = key n q.name
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | q :: ps, a :: args, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := ptrBinds_keys (n := n) ps args hn.2
    simp only [List.zip_cons_cons, List.filterMap_cons]
    cases Arg.ptrs? a with
    | none => exact ⟨ih.1, fun k hk => by obtain ⟨q', hq', e⟩ := ih.2 k hk; exact ⟨q', by simp [hq'], e⟩⟩
    | some e =>
      simp only [Option.map_some, List.map_cons, List.nodup_cons, List.mem_cons]
      refine ⟨⟨fun hm => ?_, ih.1⟩, fun k hk => ?_⟩
      · obtain ⟨q', hq', e'⟩ := ih.2 _ hm
        exact hn.1 (by rw [(key_inj e').2]; exact List.mem_map.2 ⟨q', hq', rfl⟩)
      · rcases hk with rfl | hk
        · exact ⟨q, by simp, rfl⟩
        · obtain ⟨q', hq', e'⟩ := ih.2 k hk; exact ⟨q', by simp [hq'], e'⟩

/-- An entry the call records, at a parameter's location: the parameter, at its position, passed
a closure that captures by reference. -/
theorem ptrBinds_mem : ∀ (ps : List Param) (args : List Arg) {k : String} {e : String × List (Option String)},
    (k, e) ∈ (ps.zip args).filterMap (fun (q, a) => (Arg.ptrs? a).map (key n q.name, ·)) →
    ∃ (j : Nat) (q : Param) (a : Arg), ps[j]? = some q ∧ args[j]? = some a ∧ k = key n q.name ∧ Arg.ptrs? a = some e
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | q :: ps, a :: args, k, e, h => by
    simp only [List.zip_cons_cons, List.filterMap_cons] at h
    have hrest : (k, e) ∈ (ps.zip args).filterMap (fun (q, a) => (Arg.ptrs? a).map (key n q.name, ·)) →
        ∃ (j : Nat) (q' : Param) (a' : Arg), (q :: ps)[j]? = some q' ∧ (a :: args)[j]? = some a' ∧ k = key n q'.name ∧
          Arg.ptrs? a' = some e := fun h => by
      obtain ⟨j, q', a', h1, h2, h3, h4⟩ := ptrBinds_mem ps args h
      exact ⟨j + 1, q', a', h1, h2, h3, h4⟩
    cases hpa : Arg.ptrs? a with
    | none => rw [hpa] at h; exact hrest h
    | some e' =>
      rw [hpa] at h
      simp only [Option.map_some, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨0, q, a, rfl, rfl, rfl, hpa⟩
      · exact hrest h

/-- The argument a parameter named `y` is passed. -/
def argOf (ps : List Param) (args : List Arg) (y : String) : Option Arg :=
  ((ps.map (·.name)).zip args).lookup y

theorem ptrBinds_lookup : ∀ (ps : List Param) (args : List Arg), (ps.map (·.name)).Nodup → ∀ y,
    ((ps.zip args).filterMap fun (q, a) => (Arg.ptrs? a).map (key n q.name, ·)).lookup (key n y) =
      (argOf ps args y).bind Arg.ptrs?
  | [], _, _, y => rfl
  | _ :: _, [], _, y => rfl
  | q :: ps, a :: args, hn, y => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := ptrBinds_lookup (n := n) ps args hn.2 y
    simp only [argOf] at ih ⊢
    simp only [List.map_cons, List.zip_cons_cons, lookup_cons', List.filterMap_cons]
    by_cases hy : y = q.name
    · subst hy
      have hnone : ((ps.map (·.name)).zip args).lookup q.name = none := lookup_none fun hm => by
        obtain ⟨⟨a, b⟩, hm', e⟩ := List.mem_map.1 hm
        simp only at e; subst e; exact hn.1 (List.of_mem_zip hm').1
      rw [hnone] at ih
      cases hpa : Arg.ptrs? a with
      | none => simp only [hpa, Option.map_none, ih]; simp [hpa]
      | some e => simp [lookup_cons', hpa]
    · have hk : key n y ≠ key n q.name := fun e => hy (key_inj e).2
      rw [if_neg hy]
      cases Arg.ptrs? a with
      | none => exact ih
      | some e => simp only [Option.map_some, lookup_cons', if_neg hk]; exact ih

theorem argOf_get : ∀ {ps : List Param} {args : List Arg} {j : Nat} {q : Param}, (ps.map (·.name)).Nodup →
    ps[j]? = some q → argOf ps args q.name = args[j]?
  | q' :: ps, a :: args, 0, q, _, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    simp [argOf, lookup_cons']
  | q' :: ps, a :: args, j + 1, q, hn, hj => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.getElem?_cons_succ] at hj
    have hne : q.name ≠ q'.name := fun e => hn.1 (by rw [← e]; exact List.mem_map.2 ⟨q, List.mem_of_getElem? hj, rfl⟩)
    have := argOf_get (args := args) hn.2 hj
    simp only [argOf] at this ⊢
    simp only [List.map_cons, List.zip_cons_cons, lookup_cons', if_neg hne, List.getElem?_cons_succ]
    exact this
  | q' :: ps, [], j, q, _, hj => by cases j <;> simp [argOf]
  | [], _, j, q, _, hj => by simp at hj

/-! ### Exclusivity of the variables a call writes -/

theorem count_writes (x : String) : ∀ args : List Arg,
    (args.flatMap Arg.writes).count x = (args.filterMap Arg.inoutVar?).count x + (args.flatMap Arg.refCaps).count x
  | [] => rfl
  | a :: args => by
    simp only [List.flatMap_cons, List.count_append, Arg.writes, count_writes x args, List.filterMap_cons]
    cases a.inoutVar? <;> simp [List.count_cons] <;> omega

theorem refCaps_sub : ∀ (caps : List (Conv × String)),
    (caps.filterMap fun c => if c.1 == .inout then some c.2 else none).Sublist (caps.map (·.2))
  | [] => .slnil
  | (k, x) :: caps => by
    have ih := refCaps_sub caps
    cases k
    · exact ih.cons x
    · exact ih.cons₂ x
    · exact ih.cons x

theorem writes_sub : ∀ a : Arg, a.writes.Sublist a.names
  | .clos g caps => by simpa [Arg.writes, Arg.inoutVar?, Arg.refCaps, Arg.names] using refCaps_sub caps
  | .cap n => by simp [Arg.writes, Arg.inoutVar?, Arg.refCaps, Arg.names, Arg.var?]
  | .val k b => by cases k <;> cases b <;> simp [Arg.writes, Arg.inoutVar?, Arg.refCaps, Arg.names, Arg.var?]

theorem refCaps_names (a : Arg) : a.refCaps.Sublist a.names :=
  (List.sublist_append_right _ _).trans (writes_sub a)

theorem flatMap_sub {f g : α → List β} (h : ∀ a, (f a).Sublist (g a)) : ∀ l : List α, (l.flatMap f).Sublist (l.flatMap g)
  | [] => .slnil
  | a :: l => by simp only [List.flatMap_cons]; exact (h a).append (flatMap_sub h l)

theorem writes_nodup {args : List Arg} (hex : exclusiveArgs args = true) (hcap : exclusiveCaps args = true) :
    (args.flatMap Arg.writes).Nodup := by
  have hnd : (args.filterMap Arg.inoutVar?).Nodup := by
    simp only [exclusiveArgs, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1
  rw [List.nodup_iff_count]; intro x
  by_cases hx : x ∈ args.flatMap Arg.refCaps
  · have h1 := List.all_eq_true.1 hcap x hx
    simp only [beq_iff_eq] at h1
    exact h1 ▸ (flatMap_sub writes_sub args).count_le x
  · rw [count_writes, List.count_eq_zero.2 hx]; exact List.nodup_iff_count.1 hnd x

/-- A variable named once among the arguments is named by one argument only. -/
theorem names_once : ∀ (args : List Arg) {j j' : Nat} {a a' : Arg}, (args.flatMap Arg.names).count x = 1 →
    args[j]? = some a → args[j']? = some a' → x ∈ a.names → x ∈ a'.names → j = j'
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | b :: args, j, j', a, a', hc, hj, hj', hx, hx' => by
    simp only [List.flatMap_cons, List.count_append] at hc
    have hpos : ∀ {i : Nat} {c : Arg}, args[i]? = some c → x ∈ c.names → 0 < (args.flatMap Arg.names).count x :=
      fun hi hm => List.count_pos_iff.2 (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hi, hm⟩)
    cases j with
    | zero =>
      cases j' with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        have := List.count_pos_iff.2 hx; have := hpos hj' hx'; omega
    | succ j =>
      cases j' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'; subst hj'
        have := List.count_pos_iff.2 hx'; have := hpos hj hx; omega
      | succ j' =>
        have h0 : (b.names).count x = 0 := by
          have := hpos hj hx; omega
        rw [h0, Nat.zero_add] at hc
        rw [names_once args hc hj hj' hx hx']

theorem refCaps_nodup {args : List Arg} (hcap : exclusiveCaps args = true) (ha : a ∈ args) : a.refCaps.Nodup := by
  rw [List.nodup_iff_count]; intro x
  by_cases hx : x ∈ a.refCaps
  · have h1 := List.all_eq_true.1 hcap x (List.mem_flatMap.2 ⟨a, ha, hx⟩)
    simp only [beq_iff_eq] at h1
    rw [← h1]
    exact ((refCaps_names a).trans (sub_flatMap ha)).count_le x
  · rw [List.count_eq_zero.2 hx]; omega

/-! ### Entries of a call through a closure argument -/

theorem closValue_inv (h : closValue g caps st = .ok v s) :
    ∃ cv, v = .clos g cv ∧ All2 (fun (c : Conv × String) w => st.env[c.2]? = some w) caps cv := by
  unfold closValue at h
  simp only [bind_apply] at h
  cases hm : List.mapM (fun (c : Conv × String) => getVar c.2) caps st with
  | err => simp only [hm, Res.andThen] at h; cases h
  | ok vs s1 =>
    simp only [hm, Res.andThen, pure_apply, Res.ok.injEq] at h
    refine ⟨vs, h.1.symm, ?_⟩
    exact All2.imp (fun c w h => (getVar_some h).1) (mapM_inv (fun _ _ _ h => (getVar_some h).2) hm).2

theorem All2.get {R : α → β → Prop} : ∀ {as : List α} {bs : List β} {i : Nat} {a : α}, All2 R as bs →
    as[i]? = some a → ∃ b, bs[i]? = some b ∧ R a b
  | [], _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, y :: _, 0, _, h, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨y, rfl, h.1⟩
  | _ :: xs, _ :: ys, i + 1, _, h, hi => by
    simp only [List.getElem?_cons_succ] at hi ⊢; exact All2.get (as := xs) (bs := ys) h.2 hi

theorem All2.get_right {R : α → β → Prop} : ∀ {as : List α} {bs : List β} {i : Nat} {b : β}, All2 R as bs →
    bs[i]? = some b → ∃ a, as[i]? = some a ∧ R a b
  | _, [], _, _, _, hi => by simp at hi
  | [], _ :: _, _, _, h, _ => h.elim
  | x :: _, _ :: _, 0, _, h, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨x, rfl, h.1⟩
  | _ :: xs, _ :: ys, i + 1, _, h, hi => by
    simp only [List.getElem?_cons_succ] at hi ⊢; exact All2.get_right (as := xs) (bs := ys) h.2 hi

/-- The capture locations of a closure argument passed on, renamed. -/
def capLocs (ρ : String → String) (caps : List (Conv × String)) : List (Option String) :=
  caps.map fun c => if c.1 == .inout then some (ρ c.2) else none

theorem refCaps_ren (caps : List (Conv × String)) :
    (Arg.clos g (caps.map fun (k, x) => (k, rn p ρ x))).refCaps = (Arg.clos g caps).refCaps.map (rn p ρ) := by
  induction caps with
  | nil => rfl
  | cons c caps ih =>
    obtain ⟨k, x⟩ := c
    simp only [Arg.refCaps, List.map_cons, List.filterMap_cons] at ih ⊢
    cases k <;> simp [ih]

theorem ptrs_ren {caps : List (Conv × String)} (hc : (Arg.clos g caps).cleanRef p = true)
    (hr : (Arg.clos g caps).refCaps ≠ []) :
    Arg.ptrs? (Arg.ren p ρ (.clos g caps)) = some (g, capLocs ρ caps) := by
  simp only [Arg.ren, Arg.ptrs?, refCaps_ren, List.isEmpty_iff, List.map_eq_nil_iff, hr, ↓reduceIte,
    Option.some.injEq, Prod.mk.injEq, true_and, capLocs, List.map_map]
  refine List.map_congr_left fun c hm => ?_
  obtain ⟨k, x⟩ := c
  simp only [Function.comp_apply]
  cases k with
  | inout =>
    have : p.nul x = false := by
      simpa [Arg.cleanRef] using List.all_eq_true.1 hc _ hm
    simp [rn_of this]
  | _ => rfl

theorem ptrs_ren_inv {a : Arg} (h : Arg.ptrs? (Arg.ren p ρ a) = some e) (hc : a.cleanRef p = true) :
    ∃ g caps, a = .clos g caps ∧ (Arg.clos g caps).refCaps ≠ [] ∧ e = (g, capLocs ρ caps) := by
  cases a with
  | clos g caps =>
    have hr : (Arg.clos g caps).refCaps ≠ [] := by
      intro hr
      simp only [Arg.ren, Arg.ptrs?, refCaps_ren, hr, List.map_nil, List.isEmpty_nil, ↓reduceIte] at h
      cases h
    rw [ptrs_ren hc hr] at h
    exact ⟨g, caps, rfl, hr, (Option.some.inj h).symm⟩
  | _ => simp [Arg.ren, Arg.ptrs?] at h

theorem capLocs_mem (h : some z ∈ capLocs ρ caps) : ∃ x ∈ (Arg.clos g caps).refCaps, ρ x = z := by
  obtain ⟨⟨k, x⟩, hm, e⟩ := List.mem_map.1 h
  cases k with
  | inout =>
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at e
    exact ⟨x, List.mem_filterMap.2 ⟨_, hm, rfl⟩, e⟩
  | _ => simp at e

theorem capLocs_get {i : Nat} (h : (capLocs ρ caps)[i]? = some (some l)) : ∃ x, caps[i]? = some (.inout, x) ∧ l = ρ x := by
  simp only [capLocs, List.getElem?_map] at h
  cases hc : caps[i]? with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    obtain ⟨k, x⟩ := c
    cases k <;> simp at h
    exact ⟨x, rfl, h.symm⟩

theorem capLocs_filterMap (caps : List (Conv × String)) :
    (capLocs ρ caps).filterMap id = (Arg.clos g caps).refCaps.map ρ := by
  induction caps with
  | nil => rfl
  | cons c caps ih =>
    obtain ⟨k, x⟩ := c
    simp only [capLocs, Arg.refCaps, List.map_cons, List.filterMap_cons] at ih ⊢
    cases k <;> simp [ih]

/-- The entries a call records at the next frame are at parameters, and record locations, that
hold no view (#3562 step 4b). -/
def EntMv (p : Prog) (G : St) : Prop :=
  ∀ y e, G.ptrs[key G.next y]? = some e → p.mv y = false ∧ ∀ l, some l ∈ e.2 → p.mv l = false

/-- What a store with no entries at the next frame satisfies. -/
theorem EntMv.none (hc : PClean G G.next) : EntMv p G := fun y e he => by
  obtain ⟨m, w, e', hm⟩ := hc.keys _ (by rw [he]; rfl); have := (key_inj e').1; omega

/-- The entries a call records at its callee's frame `G.next`: at a parameter the function
keeps, passed `inout` a closure (not a target), whose capture locations are no target, belong
to one entry each, are distinct, and hold the closure's captures. -/
structure EntOk (f : Fn) (args : List Value) (tgt : List (Option String)) (G : St) : Prop where
  ent : ∀ y g ls, G.ptrs[key G.next y]? = some (g, ls) → ∃ (j : Nat) (q : Param) (cv : List Value), f.params[j]? = some q ∧
    q.name = y ∧ q.conv = .inout ∧ tgt[j]? = some none ∧ f.keeps y = true ∧ args[j]? = some (.clos g cv) ∧
    ∀ (i : Nat) (l : String), ls[i]? = some (some l) → G.env[l]? = cv[i]?
  notgt : ∀ y z, PtrAt G (key G.next y) z → some z ∉ tgt
  inj : ∀ y y' z, PtrAt G (key G.next y) z → PtrAt G (key G.next y') z → y = y'
  nodup : ∀ y g ls, G.ptrs[key G.next y]? = some (g, ls) → (ls.filterMap id).Nodup
  vnone : ∀ y z, PtrAt G (key G.next y) z → G.views[z]? = none

/-- What a store with no entries at the next frame satisfies. -/
theorem EntOk.none (hc : PClean G G.next) : EntOk f args tgt G where
  ent y g ls e := by
    obtain ⟨m, w, e', hm⟩ := hc.keys _ (by rw [e]; rfl); have := (key_inj e').1; omega
  notgt y z hp := (hc.nokey hp).elim
  inj y y' z hp := (hc.nokey hp).elim
  nodup y g ls e := by
    obtain ⟨m, w, e', hm⟩ := hc.keys _ (by rw [e]; rfl); have := (key_inj e').1; omega
  vnone y z hp := (hc.nokey hp).elim

/-- The view entries a call records at its callee's frame `G.next` (4.5): at a `let` parameter of
view type, not a target, passed the chars the entry covers of its source's current value. The
source is a location of an older frame, no target, and no capture location of the frame's
entries, so the callee can neither name nor write it. -/
structure VEntOk (p : Prog) (f : Fn) (args : List Value) (tgt : List (Option String)) (G : St) : Prop where
  ent : ∀ y e, G.views[key G.next y]? = some e → ∃ (j : Nat) (q : Param), f.params[j]? = some q ∧ q.name = y ∧
    (f.borrows q = true ∨ q.viewIn p = true) ∧ tgt[j]? = some none ∧ ∃ s, G.env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧
      e.2.2 ≤ s.length ∧ (args[j]?).bind Value.strItem = some (sub s e.2.1 e.2.2)
  src : ∀ y e, G.views[key G.next y]? = some e → Keyed e.1 G.next ∧ some e.1 ∉ tgt ∧
    ∀ y', ¬PtrAt G (key G.next y') e.1
  live : ∀ y e, G.views[key G.next y]? = some e → Live G (key G.next y) e

/-- What a store with no view entries at the next frame satisfies. -/
theorem VEntOk.none (h : ∀ k, (G.views[k]?).isSome → Keyed k G.next) : VEntOk p f args tgt G where
  ent y e he := ((h _ (by rw [he]; rfl)).ne_key rfl).elim
  src y e he := ((h _ (by rw [he]; rfl)).ne_key rfl).elim
  live y e he := ((h _ (by rw [he]; rfl)).ne_key rfl).elim

/-- The store a direct call starts from: the entries of closures passed on by reference, and of
views passed to `let` parameters of view type. -/
abbrev callSt (p : Prog) (ρ : String → String) (G : St) (f : Fn) (c : Call) : St :=
  addViews (viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G) (addPtrs (ptrBinds G.next f (c.args.map (Arg.ren p ρ))) G)

theorem viewBinds_keys {n : Nat} {f : Fn} {args : List Arg} {G : St} (hn : (f.params.map (·.name)).Nodup) :
    ((viewBinds p n f args G).map Prod.fst).Nodup := by
  unfold viewBinds
  generalize f.params = ps at hn
  induction ps generalizing args with
  | nil => simp
  | cons q ps ih =>
    cases args with
    | nil => simp
    | cons a args =>
      simp only [List.map_cons, List.nodup_cons] at hn
      simp only [List.zip_cons_cons, List.filterMap_cons]
      cases viewArgEnt p f G q a with
      | none => exact ih hn.2
      | some e =>
        simp only [Option.map_some, List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hn.2⟩
        obtain ⟨⟨k, e'⟩, hm', e1⟩ := List.mem_map.1 hm
        simp only at e1; subst e1
        obtain ⟨j, q', a', hq', -, hk, -⟩ := binds_mem (n := n) (viewArgEnt p f G) ps args hm'
        exact hn.1 (by rw [(key_inj hk).2]; exact List.mem_map.2 ⟨q', List.mem_of_getElem? hq', rfl⟩)

theorem callSt_views (hn : (f.params.map (·.name)).Nodup) (k : String) :
    (callSt p ρ G f c).views[k]? = ((viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).lookup k).or G.views[k]? :=
  foldl_insert_get _ _ (viewBinds_keys hn) k

/-- A call from the store it starts from leaves the caller's views alone. -/
theorem callSt_vcall (h : VCall (callSt p ρ G f c) G' ∧ (callSt p ρ G f c).next < G'.next) : VCall G G' := by
  refine (((VStep.of_eq (S := fun k => ∃ y, k = key G.next y) (G := G)
    (G' := addPtrs (ptrBinds G.next f (c.args.map (Arg.ren p ρ))) G) rfl (Nat.le_refl _)).trans
    (addViews_step fun k hk => viewBinds_key hk)).trans (h.1.mono fun _ e => e.elim)).drop ?_
  rintro k ⟨y, rfl⟩
  exact ⟨fun hk => hk.ne_key rfl, ⟨G.next, y, rfl, h.2⟩⟩

theorem callSt_views_old (hn : (f.params.map (·.name)).Nodup) (hk : Keyed k G.next) :
    (callSt p ρ G f c).views[k]? = G.views[k]? := by
  rw [callSt_views hn, lookup_none fun hm => by
    obtain ⟨y, e⟩ := viewBinds_key hm
    exact hk.ne_key e]
  rfl

theorem lookup_of_mem : ∀ {l : List (String × β)} {k : String} {b : β}, (l.map Prod.fst).Nodup → (k, b) ∈ l →
    l.lookup k = some b
  | [], _, _, _, hm => by cases hm
  | (k', b') :: l, k, b, hn, hm => by
    rw [lookup_cons']
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hm with e | hm
    · cases e; simp
    · have : k ≠ k' := fun e => hn.1 (e ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
      rw [if_neg this]; exact lookup_of_mem hn.2 hm

/-- A location that is no key of the entries a call records keeps its version. -/
theorem callSt_ver_old (hk : ∀ y, z ≠ key G.next y) : (callSt p ρ G f c).ver z = G.ver z := by
  simp only [callSt, addViews, addPtrs]
  rw [lookup_none fun hm => by
    rw [List.map_reverse, List.mem_reverse] at hm
    obtain ⟨y, e⟩ := viewBinds_key hm
    exact hk y e]

/-- An entry a call records takes its source's version plus one. -/
theorem callSt_ver_new (hn : (f.params.map (·.name)).Nodup) (he : (callSt p ρ G f c).views[key G.next y]? = some e)
    (hg : G.views[key G.next y]? = none) : (callSt p ρ G f c).ver (key G.next y) = G.ver e.1 + 1 := by
  rw [callSt_views hn, hg, Option.or_none] at he
  have hl := lookup_of_mem (by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.2 (viewBinds_keys hn))
    (List.mem_reverse.2 (lookup_mem he))
  simp only [callSt, addViews, addPtrs]
  rw [hl]

theorem callSt_get (hn : (f.params.map (·.name)).Nodup) (k : String) :
    (callSt p ρ G f c).ptrs[k]? = ((ptrBinds G.next f (c.args.map (Arg.ren p ρ))).lookup k).or G.ptrs[k]? :=
  foldl_insert_get _ _ (ptrBinds_keys f.params _ hn).1 k

theorem callSt_old (hn : (f.params.map (·.name)).Nodup) (hk : Keyed k G.next) :
    (callSt p ρ G f c).ptrs[k]? = G.ptrs[k]? := by
  rw [callSt_get hn, lookup_none fun hm => by
    obtain ⟨q, -, rfl⟩ := (ptrBinds_keys f.params _ hn).2 _ hm
    obtain ⟨m, w, e', hm'⟩ := hk; have := (key_inj e').1; omega]
  rfl

/-- An entry of the call's store at the new frame: one argument, at a parameter's position. -/
theorem callSt_new (hp : Good p) (hn : (f.params.map (·.name)).Nodup) (hcl : G.ptrs[key G.next y]? = none)
    (hargs : c.args.all (Arg.cleanRef p) = true)
    (h : (callSt p ρ G f c).ptrs[key G.next y]? = some e) :
    ∃ (j : Nat) (q : Param) (g : String) (caps : List (Conv × String)), f.params[j]? = some q ∧ c.args[j]? = some (.clos g caps) ∧ q.name = y ∧
      (Arg.clos g caps).refCaps ≠ [] ∧ e = (g, capLocs ρ caps) := by
  rw [callSt_get hn, hcl] at h
  cases hl : (ptrBinds G.next f (c.args.map (Arg.ren p ρ))).lookup (key G.next y) with
  | none => rw [hl] at h; cases h
  | some e' =>
    rw [hl] at h; cases h
    obtain ⟨j, q, a', h1, h2, h3, h4⟩ := ptrBinds_mem f.params _ (lookup_mem hl)
    rw [List.getElem?_map] at h2
    cases ha : c.args[j]? with
    | none => rw [ha] at h2; cases h2
    | some a =>
      rw [ha] at h2; cases h2
      obtain ⟨g, caps, rfl, hr, rfl⟩ := ptrs_ren_inv h4 (List.all_eq_true.1 hargs _ (List.mem_of_getElem? ha))
      exact ⟨j, q, g, caps, h1, ha, (key_inj h3).2.symm, hr, rfl⟩

/-- ... and the other way round. -/
theorem callSt_at {j : Nat} {q : Param} {g : String} {caps : List (Conv × String)} (hn : (f.params.map (·.name)).Nodup) (hcl : G.ptrs[key G.next q.name]? = none)
    (hq : f.params[j]? = some q) (ha : c.args[j]? = some (.clos g caps))
    (hc : (Arg.clos g caps).cleanRef p = true) (hr : (Arg.clos g caps).refCaps ≠ []) :
    (callSt p ρ G f c).ptrs[key G.next q.name]? = some (g, capLocs ρ caps) := by
  rw [callSt_get hn, hcl, ptrBinds, ptrBinds_lookup _ _ hn, argOf_get hn hq, List.getElem?_map, ha]
  simp only [Option.map_some, Option.bind_some, ptrs_ren hc hr]; rfl

/-- A call's effect on the caller, seen from the store before it recorded its entries: the
targets are the variables it writes. -/
theorem Step.expand (hs : Step tgt G1 G') (he : G1.env = G.env) (hn : G1.next = G.next)
    (hq : ∀ k, Keyed k G.next → G1.ptrs[k]? = G.ptrs[k]?)
    (ht : ∀ z, some z ∈ tgt → some z ∈ tgt') (hpt : ∀ y z, PtrAt G1 (key G.next y) z → some z ∈ tgt')
    (hw : ∀ z, Keyed z G.next → G1.ver z = G.ver z) :
    Step tgt' G G' where
  next := by rw [← hn]; exact hs.next
  grow z hz := hs.grow z (by rw [he]; exact hz)
  keep z hz hz' _ := by
    rw [← he]
    exact hs.keep z (by rw [hn]; exact hz) (fun hm => hz' (ht z hm)) (fun y hp => hz' (hpt y z (by rw [hn] at hp; exact hp)))
  clean := hs.clean
  pclean := hs.pclean
  pkeep k hk := by rw [hs.pkeep k (by rw [hn]; exact hk), hq k hk]
  wkeep z hz hz' _ := by
    rw [← hw z hz]
    exact hs.wkeep z (by rw [hn]; exact hz) (fun hm => hz' (ht z hm)) (fun y hp => hz' (hpt y z (by rw [hn] at hp; exact hp)))

theorem mem_tgt_iff {args : List Arg} : some z ∈ (args.map fun a => a.inoutVar?.map ρ) ↔
    ∃ x ∈ args.filterMap Arg.inoutVar?, ρ x = z := by
  refine ⟨mem_tgt, fun ⟨x, hx, e⟩ => ?_⟩
  obtain ⟨a, ha, e'⟩ := List.mem_filterMap.1 hx
  exact List.mem_map.2 ⟨a, ha, by simp [e', e]⟩

theorem noWrite_writes {c : Call} (h : x ∈ c.args.flatMap Arg.writes) : c.noWrite x = false := by
  simp only [Call.noWrite, Bool.not_eq_false', List.contains_iff_mem]; exact h

theorem refCap_writes {args : List Arg} (ha : a ∈ args) (hx : x ∈ a.refCaps) : x ∈ args.flatMap Arg.writes :=
  List.mem_flatMap.2 ⟨a, ha, by simp [Arg.writes, hx]⟩

theorem refCap_nnul {a : Arg} (hc : a.cleanRef p = true) (hx : x ∈ a.refCaps) : p.nul x = false := by
  cases a with
  | clos g caps =>
    obtain ⟨⟨k, y⟩, hm, e⟩ := List.mem_filterMap.1 hx
    cases k <;> simp at e
    subst e
    simpa [Arg.cleanRef] using List.all_eq_true.1 hc _ hm
  | _ => simp [Arg.refCaps] at hx

theorem write_nnul {args : List Arg} (hc : args.all (Arg.cleanRef p) = true) (hx : x ∈ args.flatMap Arg.writes) :
    p.nul x = false := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
  simp only [Arg.writes, List.mem_append] at hx
  rcases hx with hx | hx
  · exact inoutVar_clean hc (List.mem_filterMap.2 ⟨a, ha, by simpa using hx⟩)
  · exact refCap_nnul (List.all_eq_true.1 hc a ha) hx

theorem refCap_names {a : Arg} (hx : x ∈ a.refCaps) : x ∈ a.names := (refCaps_names a).subset hx

theorem Fn.clean_nodup {f : Fn} (hf : f.clean p = true) : (f.params.map (·.name)).Nodup := by
  simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hnd⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact hnd

theorem Fn.clean_nnul {f : Fn} (hf : f.clean p = true) : ∀ q ∈ f.params, p.nul q.name = false := by
  simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hpn, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  exact fun q hq => by simpa using List.all_eq_true.1 hpn q hq

theorem refCaps_eq_nil {caps : List (Conv × String)} (h : caps.all (·.1 != .inout) = true) :
    (Arg.clos g caps).refCaps = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro x hx
  obtain ⟨⟨k, y⟩, hm, e⟩ := List.mem_filterMap.1 hx
  have := List.all_eq_true.1 h _ hm
  cases k <;> simp_all

theorem PClean.none (hc : PClean G G.next) (y : String) : G.ptrs[key G.next y]? = none := by
  cases e : G.ptrs[key G.next y]? with
  | none => rfl
  | some _ => obtain ⟨m, w, e', hm⟩ := hc.keys _ (by rw [e]; rfl); have := (key_inj e').1; omega

/-- A position of a direct call passed a closure that captures by reference: an `inout`
parameter the callee keeps, whose location in the new frame has the closure's entry. -/
theorem call_pos (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) {j : Nat} (ha : c.args[j]? = some (.clos g caps))
    (hr : (Arg.clos g caps).refCaps ≠ []) :
    ∃ q, f.params[j]? = some q ∧ q.conv = .inout ∧ f.keeps q.name = true ∧
      (f.params.map (·.name))[j]? = some q.name ∧
      (callSt p ρ G f c).ptrs[key G.next q.name]? = some (g, capLocs ρ caps) := by
  obtain ⟨hargs, -, -, hlen, hconv⟩ := Call.clean_fn hc hv hf
  obtain ⟨q, hq, hh⟩ := All2.get (All2.of_zip (f := fun a q => a.convOk q && (a.refCaps.isEmpty || f.keeps q.name))
    hlen hconv) ha
  simp only [Arg.convOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hh
  have hio : q.conv = .inout := by
    rcases hh.1 with h1 | h1
    · exact h1
    · exact (hr (refCaps_eq_nil h1)).elim
  have hk : f.keeps q.name = true := by
    rcases hh.2 with h1 | h1
    · exact (hr h1).elim
    · exact h1
  refine ⟨q, hq, hio, hk, by simp [List.getElem?_map, hq], ?_⟩
  exact callSt_at (Fn.clean_nodup (hp.fns _ _ hf)) (h.inv.pclean.none _) hq ha
    (List.all_eq_true.1 hargs _ (List.mem_of_getElem? ha)) hr

theorem mem_getElem? {l : List α} (h : a ∈ l) : ∃ i : Nat, l[i]? = some a := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  exact ⟨i, by rw [List.getElem?_eq_getElem hi, e]⟩

/-- A by-reference capture of an argument is no other argument's variable, and no other
argument's capture. -/
theorem refCap_once {c : Call} (hcap : exclusiveCaps c.args = true) {j j' : Nat}
    (ha : c.args[j]? = some a) (ha' : c.args[j']? = some a') (hx : x ∈ a.refCaps) (hx' : x ∈ a'.names) : j = j' := by
  have h1 := List.all_eq_true.1 hcap x (List.mem_flatMap.2 ⟨a, List.mem_of_getElem? ha, hx⟩)
  simp only [beq_iff_eq] at h1
  exact names_once _ h1 ha ha' (refCap_names hx) hx'

/-- A view entry of the call's store at the new frame: what a view of a variable covers, passed
at a position of a parameter the callee borrows, or the entry of a variable passed by copy (#3134). -/
theorem callSt_vnewC (hn : (f.params.map (·.name)).Nodup) (hcl : G.views[key G.next y]? = none)
    (h : (callSt p ρ G f c).views[key G.next y]? = some e) :
    ∃ (j : Nat) (q : Param) (k : Conv) (w : String), f.params[j]? = some q ∧ c.args[j]? = some (.val k (.var w)) ∧
      q.name = y ∧ ((f.borrows q = true ∧ viewOf G (rn p ρ w) = some e) ∨
        (q.viewIn p = true ∧ p.mv (rn p ρ w) = true ∧ G.views[rn p ρ w]? = some e)) := by
  rw [callSt_views hn, hcl] at h
  cases hl : (viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).lookup (key G.next y) with
  | none => rw [hl] at h; cases h
  | some e' =>
    rw [hl] at h; cases h
    obtain ⟨j, q, a', h1, h2, h3, h4⟩ := binds_mem (viewArgEnt p f G) f.params _ (lookup_mem hl)
    rw [List.getElem?_map] at h2
    cases ha : c.args[j]? with
    | none => rw [ha] at h2; cases h2
    | some a =>
      rw [ha] at h2; cases h2
      cases a with
      | val k b =>
        cases b with
        | var w =>
          simp only [Arg.ren, Atom.ren, viewArgEnt] at h4
          split at h4
          · rename_i hvl
            refine ⟨j, q, k, w, h1, ha, (key_inj h3).2.symm, .inl ⟨by simp [Fn.borrows, hvl], ?_⟩⟩
            simp only [viewOf, h4]
          · split at h4
            · rename_i _ hsf
              exact ⟨j, q, k, w, h1, ha, (key_inj h3).2.symm, .inl ⟨by simp [Fn.borrows, hsf], h4⟩⟩
            · split at h4
              · rename_i _ _ hvi
                simp only [Bool.and_eq_true] at hvi
                exact ⟨j, q, k, w, h1, ha, (key_inj h3).2.symm, .inr ⟨hvi.1, hvi.2, h4⟩⟩
              · cases h4
        | _ => simp [Arg.ren, Atom.ren, viewArgEnt] at h4
      | _ => simp [Arg.ren, viewArgEnt] at h4

/-- A variable passed `inout` to a parameter that may hold a view, where it may hold one too, is
one the call passes by copy. -/
theorem copyKeys_of {c : Call} {f : Fn} {j : Nat} (hq : f.params[j]? = some q)
    (ha : c.args[j]? = some (.val .inout (.var w))) (hvi : q.viewIn p = true) (hw : p.mv w = true) :
    w ∈ c.copyKeys p f := by
  unfold Call.copyKeys
  refine List.mem_filterMap.2 ⟨(q, .val .inout (.var w)), List.mem_iff_getElem?.2 ⟨j, ?_⟩, by simp [hvi, hw]⟩
  simp [List.getElem?_zip_eq_some, hq, ha]

/-- A parameter a call borrows is a `let` parameter. -/
theorem Fn.borrows_let {f : Fn} (h : f.borrows q = true) : q.conv = .let_ := by
  simp only [Fn.borrows, Param.viewLet, Fn.strFrom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact h.1
  · exact h.1.1

/-- A variable a call passes `let` is no variable the call writes (exclusivity). -/
theorem let_ne_write {c : Call} {j : Nat} (hex : exclusiveArgs c.args = true) (hcap : exclusiveCaps c.args = true)
    (ha : c.args[j]? = some (Arg.val .let_ (Atom.var w))) (hx : x ∈ c.args.flatMap Arg.writes) : x ≠ w := by
  rintro rfl
  obtain ⟨a', ha', hx'⟩ := List.mem_flatMap.1 hx
  simp only [Arg.writes, List.mem_append] at hx'
  rcases hx' with hx' | hx'
  · simp only [exclusiveArgs, Bool.and_eq_true, List.all_eq_true] at hex
    have h1 := hex.2 _ (List.mem_of_getElem? ha)
    have hin : x ∈ c.args.filterMap Arg.inoutVar? := List.mem_filterMap.2 ⟨a', ha', by simpa using hx'⟩
    have hni : x ∉ c.args.filterMap Arg.inoutVar? := by simpa [Arg.inoutVar?, Arg.var?] using h1
    exact hni hin
  · obtain ⟨j', hj'⟩ := mem_getElem? ha'
    have := refCap_once hcap hj' ha hx' (by simp [Arg.names, Arg.var?])
    subst this
    rw [ha] at hj'; cases hj'
    simp [Arg.refCaps] at hx'

/-- A view's source is no variable the frame may write. -/
theorem Inv.src_ne (hw : p.nul w = false) (he : G.views[ρ w]? = some e) (hv : ¬VMark p ρ G x) : e.1 ≠ ρ x :=
  fun ex => hv (.inr ⟨w, e, hw, he, ex⟩)

/-! ### The entry a call hands back (4.5) -/

/-- The entry handed back with value `v` in store `G`, where its source is a location of a frame
started before frame `n` and no target: its source holds a string, and `v` is the chars the entry
covers of it. -/
def RSync (n : Nat) (tgt : List (Option String)) (v : Value) (G : St) : Prop :=
  ∀ e : String × Nat × Nat, G.rview = some e → Keyed e.1 n → some e.1 ∉ tgt →
    ∃ s, G.env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ s.length ∧ v.strItem = some (sub s e.2.1 e.2.2)

/-- A call of frame `n` with targets `tgt` that ends normally hands back an entry in sync (`RSync`). -/
def RetSync (n : Nat) (tgt : List (Option String)) (r : Res Value) : Prop :=
  ∀ v G', r = .ok v G' → RSync n tgt v G'

/-- A direct call that ends normally hands back an entry whose source holds a string, and its value
is the chars the entry covers of it. -/
def RetOk (r : Res Value) : Prop :=
  ∀ v G' (e : String × Nat × Nat), r = .ok v G' → G'.rview = some e →
    ∃ s, G'.env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ s.length ∧ v.strItem = some (sub s e.2.1 e.2.2)

/-- A body that ends with `ret v` in store `G` hands back the entry of a variable that holds `v`. -/
def RetIn (p : Prog) (ρ : String → String) (sig : Option Sig) (G : St) : Prop :=
  ∀ v e, sig = some (.ret v) → G.rview = some e →
    ∃ y, atomValue p (.var (rn p ρ y)) G = .ok v G ∧ G.views[rn p ρ y]? = some e

theorem RetSync.err : RetSync n tgt (.err e s) := fun _ _ h => by cases h

theorem RetSync.mono (h : RetSync n tgt r) (hn : m ≤ n) : RetSync m tgt r :=
  fun v G' hr e he hk ht => h v G' hr e he (hk.mono hn) ht

theorem RetOk.err : RetOk (.err e s : Res Value) := fun _ _ _ h => by cases h

/-- What a body hands back: the entry of a variable one of its `ret`s returns (`rets_execBlock`). -/
theorem retIn_body (h : Ref.ExecBlock p s (Block.ren p ρ b) r) : RetIn p ρ r.sig r.st := by
  intro v e hs he
  cases r with
  | ok => cases hs
  | err e0 t =>
    simp only [Res.sig, Option.some.injEq] at hs
    subst hs
    obtain ⟨x, hx, h1, h2⟩ := rets_execBlock h v t e rfl he
    rw [rets_ren_block] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, h1, h2⟩

/-- A source a `from` parameter borrows is the source of the entry the call records at it. -/
theorem fromSrcs_callSt (hn : (f.params.map (·.name)).Nodup)
    (h : z ∈ fromSrcs p f (c.args.map (Arg.ren p ρ)) G) :
    ∃ y e, (callSt p ρ G f c).views[key G.next y]? = some e ∧ e.1 = z := by
  unfold fromSrcs at h
  obtain ⟨⟨q, a⟩, hm, he⟩ := List.mem_filterMap.1 h
  simp only at he
  split at he
  · obtain ⟨e, he1, rfl⟩ := Option.map_eq_some_iff.1 he
    refine ⟨q.name, e, ?_, rfl⟩
    rw [callSt_views hn]
    have hb : (key G.next q.name, e) ∈ viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G :=
      List.mem_filterMap.2 ⟨(q, a), hm, by simp [he1]⟩
    rw [lookup_of_mem (viewBinds_keys hn) hb]; rfl
  · cases he

/-- A direct call hands back only an entry whose source a `from` parameter borrows: a location of
the caller's that is no target (`VEntOk`), so the callee handed it back in sync. -/
theorem retOk_fn (hn : (f.params.map (·.name)).Nodup) (hve : VEntOk p f vs tgt (callSt p ρ G f c))
    (hr : RetSync G.next tgt r) : RetOk (r.setRview (retEntry p f (c.args.map (Arg.ren p ρ)) G r.st.rview)) := by
  intro v G' e he1 he2
  cases r with
  | err => cases he1
  | ok v0 t =>
    simp only [Res.setRview, Res.ok.injEq] at he1
    obtain ⟨rfl, rfl⟩ := he1
    simp only [Res.st] at he2
    unfold retEntry at he2
    split at he2
    · rw [Option.filter_eq_some_iff] at he2
      obtain ⟨y, e', hy, he'⟩ := fromSrcs_callSt hn (List.contains_iff_mem.1 he2.2)
      obtain ⟨hk, ht, -⟩ := hve.src y e' hy
      rw [he'] at hk ht
      exact hr v0 t rfl e he2.1 hk ht
    · cases he2

/-- A built-in hands back no entry. -/
theorem retOk_builtin (h : builtin c vs = some act) (s : St) : RetOk (act { s with rview := none }) :=
  fun v G' e he1 he2 => by
    have := builtin_rview h s
    rw [he1] at this
    have h' : G'.rview = none := this
    rw [h'] at he2; cases he2

/-- The variables a call passes by copy, over a parameter list. -/
abbrev ckOf (p : Prog) (ps : List Param) (args : List Arg) : List String :=
  (ps.zip args).filterMap fun
    | (q, .val .inout (.var w)) => if q.viewIn p && p.mv w then some w else none
    | _ => none

theorem ckOf_mem {ps : List Param} {args : List Arg} (h : w ∈ ckOf p ps args) : w ∈ args.filterMap Arg.inoutVar? := by
  obtain ⟨⟨q, a⟩, hm, e⟩ := List.mem_filterMap.1 h
  have ha := (List.of_mem_zip hm).2
  refine List.mem_filterMap.2 ⟨a, ha, ?_⟩
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq] at e
    · obtain ⟨-, e⟩ := e; cases e; rfl
  · simp at e
  · simp at e

theorem ptrTgts_congr {args : List Arg} (h : ∀ x ∈ args.filterMap Arg.inoutVar?, C.contains x = C'.contains x) :
    ptrTgts ρ C args = ptrTgts ρ C' args := by
  unfold ptrTgts
  refine List.map_congr_left fun a ha => ?_
  cases e : a.inoutVar? with
  | none => rfl
  | some x =>
    have hx0 := h x (List.mem_filterMap.2 ⟨a, ha, e⟩)
    have hx : x ∈ C ↔ x ∈ C' := by rw [← List.contains_iff_mem, ← List.contains_iff_mem, hx0]
    simp only [Option.filter_some, hx0]

theorem targets_ptr_aux (hmv : ∀ x, p.nul x = false → p.mv (ρ x) = p.mv x) : ∀ (ps : List Param) (args : List Arg),
    All2 (fun a q => a.convOk q = true) args ps → args.all (Arg.cleanRef p) = true →
    (args.filterMap Arg.inoutVar?).Nodup →
    (ps.zip (args.map (Arg.ren p ρ))).map (fun
      | (q@{ conv := .inout, .. }, .val _ (.var k)) => if q.viewIn p && p.mv k then none else some k
      | _ => none) = ptrTgts ρ (ckOf p ps args) args
  | [], [], _, _, _ => rfl
  | q :: ps, a :: args, ⟨hq, hs⟩, hc, hnd => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    have hnd' : (args.filterMap Arg.inoutVar?).Nodup := by
      cases e : a.inoutVar? <;> simp only [List.filterMap_cons, e, List.nodup_cons] at hnd
      · exact hnd
      · exact hnd.2
    have ih := targets_ptr_aux hmv ps args hs hc.2 hnd'
    obtain ⟨cv, nm, ty, cap⟩ := q
    rcases a with ⟨k, b⟩ | n | ⟨g, caps⟩
    · simp only [Arg.convOk, beq_iff_eq] at hq
      subst hq
      cases b with
      | lit l =>
        simp only [List.map_cons, List.zip_cons_cons, Arg.ren, Atom.ren, ckOf, List.filterMap_cons, ptrTgts] at ih ⊢
        cases k <;> simp only [ih] <;> rfl
      | var x =>
        cases k with
        | inout =>
          have hn : p.nul x = false := by simpa [Arg.cleanRef, Arg.clean] using hc.1
          simp only [List.nodup_cons, List.filterMap_cons, Arg.inoutVar?] at hnd
          have hC : ckOf p ({ conv := .inout, name := nm, ty := ty, isCap := cap } :: ps) (.val .inout (.var x) :: args) =
              (if (Param.viewIn p { conv := .inout, name := nm, ty := ty, isCap := cap } && p.mv x) = true then [x] else []) ++
                ckOf p ps args := by
            by_cases hb : (Param.viewIn p { conv := .inout, name := nm, ty := ty, isCap := cap } && p.mv x) = true
            · rw [if_pos hb]; simp only [ckOf, List.zip_cons_cons, List.filterMap_cons, hb, ↓reduceIte]; rfl
            · rw [if_neg hb]; simp only [ckOf, List.zip_cons_cons, List.filterMap_cons, hb, Bool.false_eq_true, ↓reduceIte]; rfl
          have ht : ptrTgts ρ ((if (Param.viewIn p { conv := .inout, name := nm, ty := ty, isCap := cap } && p.mv x) = true
              then [x] else []) ++ ckOf p ps args) args = ptrTgts ρ (ckOf p ps args) args :=
            ptrTgts_congr fun y hy => by
              have : y ≠ x := fun e => hnd.1 (e ▸ hy)
              split <;> simp [this]
          rw [hC, show ∀ C, ptrTgts ρ C (.val .inout (.var x) :: args) =
            ((if !C.contains x then some x else none).map ρ) :: ptrTgts ρ C args from fun _ => rfl, ht, ← ih]
          simp only [List.map_cons, List.zip_cons_cons, Arg.ren, Atom.ren, rn_of hn, hmv x hn, List.cons.injEq, and_true]
          have hx : x ∉ ckOf p ps args := fun hm => hnd.1 (ckOf_mem hm)
          split <;> simp_all
        | let_ =>
          simp only [List.map_cons, List.zip_cons_cons, Arg.ren, Atom.ren, ckOf, List.filterMap_cons] at ih ⊢
          simp only [ptrTgts, List.map_cons, Arg.inoutVar?, Option.filter_none, Option.map_none, List.cons.injEq, true_and]
          exact ih
        | sink =>
          simp only [List.map_cons, List.zip_cons_cons, Arg.ren, Atom.ren, ckOf, List.filterMap_cons] at ih ⊢
          simp only [ptrTgts, List.map_cons, Arg.inoutVar?, Option.filter_none, Option.map_none, List.cons.injEq, true_and]
          exact ih
    · simp only [List.map_cons, List.zip_cons_cons, Arg.ren, ckOf, List.filterMap_cons, ptrTgts, Arg.inoutVar?] at ih ⊢
      cases cv <;> simp only [ih] <;> rfl
    · simp only [List.map_cons, List.zip_cons_cons, Arg.ren, ckOf, List.filterMap_cons, ptrTgts, Arg.inoutVar?] at ih ⊢
      cases cv <;> simp only [ih] <;> rfl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- A direct call's targets: its `inout` arguments, but those it passes by copy (#3134). -/
theorem targets_ptr (h : Inv p L ρ G) (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) :
    targets p (Call.ren p ρ c) f = ptrTgts ρ (c.copyKeys p f) c.args := by
  obtain ⟨hargs, hex, -⟩ := Call.clean_fn hc hv hf
  have hnd : (c.args.filterMap Arg.inoutVar?).Nodup := by
    simp only [exclusiveArgs, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1
  exact targets_ptr_aux (fun x hx => h.mvk x hx) _ _ (Call.clean_conv hc hv hf) hargs hnd
theorem ptrTgts_cons : ptrTgts ρ C (a :: args) = (a.inoutVar?.filter fun x => !C.contains x).map ρ :: ptrTgts ρ C args := rfl

theorem tgt_convP : ∀ {args : List Arg} {ps : List Param}, All2 (fun a q => a.convOk q = true) args ps →
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) ps (ptrTgts ρ C args)
  | [], [], _ => trivial
  | a :: args, q :: ps, ⟨h1, h2⟩ => by
    rw [ptrTgts_cons]
    refine ⟨fun ht => ?_, tgt_convP h2⟩
    cases e : a.inoutVar? with
    | none => simp [e] at ht
    | some x =>
      rw [inoutVar_eq e] at h1
      simp only [Arg.convOk, beq_iff_eq] at h1
      exact h1.symm
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem tgt_valP (hp : Good p) (h : Rel p L ρ st G) : ∀ {args : List Arg} {vs : List Value},
    All2 (fun a v => evArg p a st = .ok v st) args vs → args.all (Arg.cleanRef p) = true →
    All2 (fun (v : Value) (t : Option String) => ∀ k, t = some k → Keyed k G.next ∧ G.env[k]? = some v)
      vs (ptrTgts ρ C args)
  | [], [], _, _ => trivial
  | a :: args, v :: vs, ⟨h1, h2⟩, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    rw [ptrTgts_cons]
    refine ⟨fun k hk => ?_, tgt_valP hp h h2 hc.2⟩
    cases e : a.inoutVar? with
    | none => simp [e] at hk
    | some x =>
      have hk' : ρ x = k := by
        simp only [e, Option.filter_some] at hk; split at hk <;> simp_all
      subst hk'
      have ha := inoutVar_eq e
      subst ha
      have hn : p.nul x = false := by simpa [Arg.cleanRef, Arg.clean] using hc.1
      refine ⟨h.inv.range x hn, ?_⟩
      rw [← rn_of (ρ := ρ) hn, ← h.env x]
      exact evArg_var hn h1
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem filterMap_ptr : ∀ (args : List Arg),
    (ptrTgts ρ C args).filterMap id = ((args.filterMap Arg.inoutVar?).filter fun x => !C.contains x).map ρ
  | [] => rfl
  | a :: as => by
    have ih : (ptrTgts ρ C as).filterMap id = ((as.filterMap Arg.inoutVar?).filter fun x => !C.contains x).map ρ :=
      filterMap_ptr as
    cases e : a.inoutVar? with
    | none => simp [ptrTgts_cons, e, ih]
    | some x =>
      by_cases hx : x ∈ C
      · simp [ptrTgts_cons, e, ih, hx, Option.filter]
      · simp [ptrTgts_cons, e, ih, hx, Option.filter]

theorem nodup_ptr (hi : Inv p L ρ G) (args : List Arg)
    (hc : args.all (Arg.cleanRef p) = true) (hn : (args.filterMap Arg.inoutVar?).Nodup) :
    ((ptrTgts ρ C args).filterMap id).Nodup := by
  rw [filterMap_ptr]
  exact nodup_map_on (hn.filter _) fun x hx y hy e =>
    hi.inj x y (inoutVar_clean hc ((List.mem_filter.1 hx).1)) (inoutVar_clean hc ((List.mem_filter.1 hy).1)) e

/-- A variable a direct call writes but does not pass by copy is written by the call. -/
theorem noWriteC_call {c : Call} {f : Fn} (hv : c.viaVar = false) (hf : p.fns[c.callee]? = some f)
    (hx : x ∈ c.args.flatMap Arg.writes) (hxC : x ∉ c.copyKeys p f) : Rhs.noWriteC p x (.call c) = false := by
  simp only [Rhs.noWriteC, Rhs.noWrite, noWrite_writes hx, Bool.false_or, Rhs.copyPairs, hv, hf,
    Bool.false_eq_true, ↓reduceIte, List.any_eq_false, beq_iff_eq]
  intro wz hwz e
  obtain ⟨w, hw, hm⟩ := List.mem_flatMap.1 hwz
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hm
  exact hxC (e ▸ hw)

theorem tgtOk_callC {c : Call} {f : Fn} (hp : Good p) (h : Rel p L ρ st G) (hc : c.clean p = true)
    (hv : c.viaVar = false) (hk : Kept p ρ G (fun x => Rhs.noWriteC p x (.call c)))
    (hf : p.fns[c.callee]? = some f) (he : evalArgs p c.args st = .ok vs st) :
    TgtOk f vs (ptrTgts ρ (c.copyKeys p f) c.args) G := by
  obtain ⟨-, hall⟩ := evalArgs_inv he
  obtain ⟨hargs, hex, -⟩ := Call.clean_fn hc hv hf
  have hcv := Call.clean_conv hc hv hf
  refine ⟨tgt_convP hcv, tgt_valP hp h hall hargs, nodup_ptr h.inv _ hargs ?_, fun k hm => ?_,
    fun k hk => (h.inv.vclean k hk).mono (Nat.le_succ _), fun k hm => ?_⟩
  · simp only [exclusiveArgs, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1
  · obtain ⟨x, hx, hxC, rfl⟩ := mem_ptrTgts hm
    exact hk.none (inoutVar_clean hargs hx) (noWriteC_call hv hf (mem_writes hx) hxC)
  · obtain ⟨x, hx, hxC, rfl⟩ := mem_ptrTgts hm
    exact hk.vnone (inoutVar_clean hargs hx) (noWriteC_call hv hf (mem_writes hx) hxC)

/-- A by-reference capture of an argument is no variable the call passes by copy. -/
theorem refCap_notC {c : Call} {f : Fn} (hcap : exclusiveCaps c.args = true) (ha : a ∈ c.args) (hx : x ∈ a.refCaps) :
    x ∉ c.copyKeys p f := fun hm => by
  obtain ⟨j, hj⟩ := mem_getElem? ha
  obtain ⟨j', hj'⟩ := mem_getElem? (copyKeys_mem hm)
  have := refCap_once hcap hj hj' hx (by simp [Arg.names, Arg.var?])
  subst this; rw [hj] at hj'; cases hj'; simp [Arg.refCaps] at hx

theorem zip_ptrTgts {ps : List Param} {args : List Arg} (h : (q, some z) ∈ ps.zip (ptrTgts ρ C args)) :
    ∃ a x, (q, a) ∈ ps.zip args ∧ a.inoutVar? = some x ∧ x ∉ C := by
  unfold ptrTgts at h
  rw [List.zip_map_right] at h
  obtain ⟨⟨q', a⟩, ha, e⟩ := List.mem_map.1 h
  simp only [Prod.map, id, Prod.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  cases ea : a.inoutVar? with
  | none => simp [ea] at e
  | some x =>
    refine ⟨a, x, ha, ea, fun hxC => ?_⟩
    simp [ea, Option.filter, hxC] at e

theorem mem_zip_swap : ∀ {as : List α} {bs : List β}, (a, b) ∈ as.zip bs → (b, a) ∈ bs.zip as
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a' :: as, b' :: bs, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (mem_zip_swap h)

theorem Arg.inoutVar?_some {a : Arg} (h : a.inoutVar? = some x) : a = .val .inout (.var x) := by
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> simp [Arg.inoutVar?] at h ⊢; exact h
  · simp [Arg.inoutVar?] at h
  · simp [Arg.inoutVar?] at h

theorem copyKeys_of_zip {c : Call} {f : Fn} (ha : (q, a) ∈ f.params.zip c.args) (hq : q.viewIn p = true)
    (hx : a.inoutVar? = some x) (hm : p.mv x = true) : x ∈ c.copyKeys p f := by
  unfold Call.copyKeys
  refine List.mem_filterMap.2 ⟨(q, a), ha, ?_⟩
  rw [Arg.inoutVar?_some hx]
  simp [hq, hm]

/-- A direct call's targets, and the entries it records, are at locations that hold no view. -/
theorem call_mv (hp : Good p) (h : Inv p L ρ G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f)
    (hconv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params
      (ptrTgts ρ (c.copyKeys p f) c.args)) :
    TgtFree p f (ptrTgts ρ (c.copyKeys p f) c.args) ∧ EntMv p (callSt p ρ G f c) := by
  obtain ⟨hargs, -, -, -, -⟩ := Call.clean_fn hc hv hf
  obtain ⟨hw, hq⟩ := Call.clean_mv hc hv hf
  have hn := Fn.clean_nodup (hp.fns _ _ hf)
  refine ⟨TgtFree.of_conv (hp.fns _ _ hf) hconv (fun q k hm => ?_) fun k hm => ?_, fun y e he => ?_⟩
  · obtain ⟨a, x, ha, hx, hxC⟩ := zip_ptrTgts hm
    cases e : q.viewIn p
    · rfl
    · obtain ⟨x', hx', hm'⟩ := Call.clean_viewIn hc hv hf a q (mem_zip_swap ha) e
      rw [hx] at hx'; cases hx'
      exact absurd (copyKeys_of_zip ha e hx hm') hxC
  · obtain ⟨x, hx, hxC, rfl⟩ := mem_ptrTgts hm
    obtain ⟨a, ha, hx'⟩ := List.mem_filterMap.1 hx
    rw [h.mvk x (inoutVar_clean hargs hx)]
    exact hw x (List.mem_flatMap.2 ⟨a, ha, by simp [Arg.writes, hx']⟩) hxC
  · obtain ⟨j, q, g, caps, hjq, ha, hy, hr, rfl⟩ := callSt_new hp hn (h.pclean.none y) hargs he
    refine ⟨hy ▸ hq (.clos g caps) q (List.mem_iff_getElem?.2 ⟨j, by simp [List.getElem?_zip_eq_some, ha, hjq]⟩) (by simpa using hr), fun l hl => ?_⟩
    obtain ⟨x, hx, rfl⟩ := capLocs_mem hl
    have ha' := List.mem_of_getElem? ha
    rw [h.mvk x (refCap_nnul (List.all_eq_true.1 hargs _ ha') hx)]
    exact hw x (refCap_writes ha' hx) (refCap_notC (Call.clean_fn hc hv hf).2.2.1 ha' hx)

/-- What a direct call's store holds before the callee is entered. -/
theorem call_pre (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) (hk : Kept p ρ G (fun x => Rhs.noWriteC p x (.call c)))
    (hq : VKept p ρ G (QLive N fun y => c.noWrite y)) (hN : ∀ y ∈ Call.names c, y ∈ N)
    (he : evalArgs p c.args st = .ok vs st) (hL : ∀ y ∈ Call.names c, L y) :
    TgtOk f vs (ptrTgts ρ (c.copyKeys p f) c.args) (callSt p ρ G f c) ∧
      PClean (callSt p ρ G f c) (G.next + 1) ∧
      EntOk f vs (ptrTgts ρ (c.copyKeys p f) c.args) (callSt p ρ G f c) ∧
      VEntOk p f vs (ptrTgts ρ (c.copyKeys p f) c.args) (callSt p ρ G f c) ∧
      ∀ y e, (callSt p ρ G f c).views[key G.next y]? = some e →
        (∃ w, p.nul w = false ∧ viewOf G (ρ w) = some e) ∧ ∀ x ∈ c.args.flatMap Arg.writes, e.1 ≠ ρ x := by
  obtain ⟨hargs, hex, hcap, -, -⟩ := Call.clean_fn hc hv hf
  have hall := (evalArgs_inv he).2
  have hn := Fn.clean_nodup (hp.fns _ _ hf)
  have ht := tgtOk_callC hp h hc hv hk hf he
  have hcl := h.inv.pclean
  have hold : ∀ k, Keyed k G.next → (callSt p ρ G f c).ptrs[k]? = G.ptrs[k]? := fun k hk => callSt_old hn hk
  have hrc : ∀ a ∈ c.args, ∀ x ∈ a.refCaps, p.nul x = false ∧ G.ptrs[ρ x]? = none := fun a ha x hx =>
    have hx' := refCap_nnul (List.all_eq_true.1 hargs a ha) hx
    ⟨hx', hk.none hx' (noWriteC_call hv hf (refCap_writes ha hx) (refCap_notC hcap ha hx))⟩
  -- the capture locations of a new entry
  have hpt : ∀ y z, PtrAt (callSt p ρ G f c) (key G.next y) z → ∃ (j : Nat) (q : Param) (g : String) (caps : List (Conv × String)) (x : String),
      f.params[j]? = some q ∧ q.name = y ∧ c.args[j]? = some (.clos g caps) ∧
      x ∈ (Arg.clos g caps).refCaps ∧ z = ρ x := fun y z ⟨g, ls, e, hm⟩ => by
    obtain ⟨j, q, g', caps, hq, ha, hy, -, he'⟩ := callSt_new hp hn (hcl.none y) hargs e
    cases he'
    obtain ⟨x, hx, rfl⟩ := capLocs_mem hm
    exact ⟨j, q, _, caps, x, hq, hy, ha, hx, rfl⟩
  have hvold : ∀ k, Keyed k G.next → (callSt p ρ G f c).views[k]? = G.views[k]? := fun k hk => callSt_views_old hn hk
  have hvcl : ∀ y, G.views[key G.next y]? = none := fun y => by
    cases e : G.views[key G.next y]?
    · rfl
    · exact ((h.inv.vclean _ (by rw [e]; rfl)).ne_key rfl).elim
  -- a view entry of the new frame: a variable's entry, not a nullary variant
  have hLa : ∀ j w k, c.args[j]? = some (Arg.val k (.var w)) → L w := fun j w k ha =>
    hL w (List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? ha, by simp [Arg.names, Arg.var?]⟩)))
  have hvn : ∀ y e, (callSt p ρ G f c).views[key G.next y]? = some e →
      ∃ (j : Nat) (q : Param) (k : Conv) (w : String), f.params[j]? = some q ∧ c.args[j]? = some (.val k (.var w)) ∧
        q.name = y ∧ p.nul w = false ∧ ((k = .let_ ∧ f.borrows q = true ∧ viewOf G (ρ w) = some e) ∨
          (k = .inout ∧ q.viewIn p = true ∧ w ∈ c.copyKeys p f ∧ G.views[ρ w]? = some e)) := fun y e he => by
    obtain ⟨j, q, k, w, hq, ha, hy, hcase⟩ := callSt_vnewC hn (hvcl y) he
    cases hwn : p.nul w
    · rw [rn_of hwn] at hcase
      refine ⟨j, q, k, w, hq, ha, hy, hwn, ?_⟩
      obtain ⟨q', hq', hh⟩ := All2.get (Call.clean_conv hc hv hf) ha
      rw [hq] at hq'; cases hq'
      rcases hcase with ⟨hvl, hw⟩ | ⟨hvi, hmv, hw⟩
      · have hkq : k = .let_ := by rw [← Fn.borrows_let hvl]; simpa [Arg.convOk] using hh
        exact .inl ⟨hkq, hvl, hw⟩
      · have hkq : k = .inout := by
          simp only [Param.viewIn, Bool.and_eq_true, beq_iff_eq] at hvi
          rw [← hvi.1.1]; simpa [Arg.convOk] using hh
        subst hkq
        exact .inr ⟨rfl, hvi, copyKeys_of hq ha hvi (by rw [← h.inv.mvk w hwn]; exact hmv), hw⟩
    · rw [rn_nul hwn] at hcase
      rcases hcase with ⟨-, hw⟩ | ⟨-, -, hw⟩
      · rcases viewOf_src hw with h1 | h1
        · unfold viewOf at hw
          split at hw
          · rename_i e' he'
            have := (h.inv.vclean w (by rw [he']; rfl)).nul hp; rw [hwn] at this; cases this
          · split at hw
            · rename_i s' hs'
              have := (h.inv.clean w (by rw [hs']; rfl)).nul hp; rw [hwn] at this; cases this
            · cases hw
        · have := (h.inv.vclean w (by rw [h1]; rfl)).nul hp; rw [hwn] at this; cases this
      · have := (h.inv.vclean w (by rw [hw]; rfl)).nul hp; rw [hwn] at this; cases this
  have hvo : ∀ y e, (callSt p ρ G f c).views[key G.next y]? = some e →
      ∃ (j : Nat) (q : Param) (k : Conv) (w : String), f.params[j]? = some q ∧ c.args[j]? = some (.val k (.var w)) ∧
        q.name = y ∧ p.nul w = false ∧ viewOf G (ρ w) = some e := fun y e he => by
    obtain ⟨j, q, k, w, hq, ha, hy, hw, hcase⟩ := hvn y e he
    refine ⟨j, q, k, w, hq, ha, hy, hw, ?_⟩
    rcases hcase with ⟨-, -, h1⟩ | ⟨-, -, -, h1⟩
    · exact h1
    · simp only [viewOf, h1]
  -- so its source is no variable the call writes
  have hvw : ∀ y e, (callSt p ρ G f c).views[key G.next y]? = some e → ∀ x ∈ c.args.flatMap Arg.writes,
      e.1 ≠ ρ x := fun y e he x hx => by
    obtain ⟨j, q, k, w, -, ha, -, hw, hcase⟩ := hvn y e he
    have hxn := write_nnul hargs hx
    have hent : G.views[ρ w]? = some e → e.1 ≠ ρ x := fun h1 ex => by
      have := hq w x _ hw hxn h1 ex (hN w (List.mem_append.2 (.inr (List.mem_flatMap.2
        ⟨_, List.mem_of_getElem? ha, by simp [Arg.names, Arg.var?]⟩))))
      exact Bool.false_ne_true ((noWrite_writes hx).symm.trans this)
    rcases hcase with ⟨rfl, -, hwe⟩ | ⟨-, -, -, hwe⟩
    · rcases viewOf_src hwe with h1 | h1
      · rw [h1]; intro e'
        exact let_ne_write hex hcap ha hx (h.inv.inj x w hxn hw e'.symm)
      · exact hent h1
    · exact hent hwe
  refine ⟨⟨ht.conv, ht.val, ht.nodup, fun k hm => ?_, fun k hk' => ?_, fun k hm => ?_⟩, ⟨fun k hk' => ?_, fun k z hpz => ?_⟩,
    ⟨fun y g ls e => ?_, fun y z hpz hm => ?_, fun y y' z h1 h2 => ?_, fun y g ls e => ?_, fun y z hpz => ?_⟩,
    ⟨fun y e he => ?_, fun y e he => ?_, fun y e he => ?_⟩, fun y e he => ?_⟩
  · obtain ⟨x, hx, -, rfl⟩ := mem_ptrTgts hm
    rw [hold _ (h.inv.range x (inoutVar_clean hargs hx))]; exact ht.noent _ hm
  · rw [callSt_views hn] at hk'
    cases hl : (viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).lookup k with
    | some e =>
      obtain ⟨y, rfl⟩ := viewBinds_key (List.mem_map.2 ⟨_, lookup_mem hl, rfl⟩)
      exact ⟨G.next, y, rfl, Nat.lt_succ_self _⟩
    | none => rw [hl] at hk'; exact ht.vclean k (by simpa using hk')
  · obtain ⟨x, hx, -, rfl⟩ := mem_ptrTgts hm
    rw [hvold _ (h.inv.range x (inoutVar_clean hargs hx))]; exact ht.vnoent _ hm
  · rw [callSt_get hn] at hk'
    cases hl : (ptrBinds G.next f (c.args.map (Arg.ren p ρ))).lookup k with
    | some e =>
      obtain ⟨j, q, a, -, -, rfl, -⟩ := ptrBinds_mem f.params _ (lookup_mem hl)
      exact ⟨G.next, q.name, rfl, Nat.lt_succ_self _⟩
    | none =>
      rw [hl] at hk'
      exact (hcl.keys k (by simpa using hk')).mono (Nat.le_succ _)
  · obtain ⟨g, ls, e, hm⟩ := hpz
    have e' := e
    rw [callSt_get hn] at e'
    cases hl : (ptrBinds G.next f (c.args.map (Arg.ren p ρ))).lookup k with
    | some b =>
      obtain ⟨j, q, a, -, -, rfl, -⟩ := ptrBinds_mem f.params _ (lookup_mem hl)
      obtain ⟨j, q, g', x, w, -, -, ha, hx, rfl⟩ := hpt q.name z ⟨g, ls, e, hm⟩
      obtain ⟨hxn, hxe⟩ := hrc _ (List.mem_of_getElem? ha) w hx
      exact ⟨h.inv.range w hxn, by rw [hold _ (h.inv.range w hxn)]; exact hxe⟩
    | none =>
      rw [hl] at e'
      have e'' : G.ptrs[k]? = some (g, ls) := by simpa using e'
      obtain ⟨h1, h2⟩ := hcl.ptrs k z ⟨g, ls, e'', hm⟩
      exact ⟨h1, by rw [hold z h1]; exact h2⟩
  · obtain ⟨j, q, g', caps, hq, ha, hy, hr, he'⟩ := callSt_new hp hn (hcl.none y) hargs e
    cases he'
    obtain ⟨q', hq', hio, hkp, -, -⟩ := call_pos hp h hc hv hf ha hr
    rw [hq] at hq'; cases hq'
    obtain ⟨v, hv1, hv2⟩ := All2.get hall ha
    obtain ⟨cv, rfl, hcv⟩ := closValue_inv hv2
    refine ⟨j, q, cv, hq, hy, hio, by simp [ptrTgts, List.getElem?_map, ha, Arg.inoutVar?], hy ▸ hkp, hv1,
      fun i l hi => ?_⟩
    obtain ⟨x, hxi, rfl⟩ := capLocs_get hi
    obtain ⟨w, hw, hxw⟩ := All2.get hcv hxi
    have hxn : p.nul x = false :=
      refCap_nnul (List.all_eq_true.1 hargs _ (List.mem_of_getElem? ha)) (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hxi, by simp⟩)
    show G.env[ρ x]? = _
    rw [hw, ← rn_of (ρ := ρ) hxn, ← h.env x]; exact hxw
  · obtain ⟨j, q, g, caps, x, -, -, ha, hx, rfl⟩ := hpt y z hpz
    obtain ⟨d, hd, -, e⟩ := mem_ptrTgts hm
    obtain ⟨a', ha', hd'⟩ := List.mem_filterMap.1 hd
    obtain ⟨j', hj'⟩ := mem_getElem? ha'
    have hxn := (hrc _ (List.mem_of_getElem? ha) x hx).1
    have := h.inv.inj d x (inoutVar_clean hargs hd) hxn e
    subst this
    have hjj := refCap_once hcap ha hj' hx (by rw [inoutVar_eq hd']; simp [Arg.names, Arg.var?])
    subst hjj
    rw [ha] at hj'; cases hj'; cases hd'
  · obtain ⟨j, q, g, caps, x, hq, hy, ha, hx, rfl⟩ := hpt y z h1
    obtain ⟨j', q', g', caps', x', hq', hy', ha', hx', e⟩ := hpt y' (ρ x) h2
    have := h.inv.inj x' x (hrc _ (List.mem_of_getElem? ha') x' hx').1 (hrc _ (List.mem_of_getElem? ha) x hx).1 e.symm
    subst this
    have hjj := refCap_once hcap ha ha' hx (refCap_names hx')
    subst hjj
    rw [hq] at hq'; cases hq'
    rw [← hy, ← hy']
  · obtain ⟨j, q, g', caps, -, ha, -, -, he'⟩ := callSt_new hp hn (hcl.none y) hargs e
    cases he'
    rw [capLocs_filterMap (g := g)]
    exact nodup_map_on (refCaps_nodup hcap (List.mem_of_getElem? ha)) fun x hx y hy e =>
      h.inv.inj x y (hrc _ (List.mem_of_getElem? ha) x hx).1 (hrc _ (List.mem_of_getElem? ha) y hy).1 e
  · obtain ⟨j, q, g, caps, x, -, -, ha, hx, rfl⟩ := hpt y z hpz
    have hxn := (hrc _ (List.mem_of_getElem? ha) x hx).1
    rw [hvold _ (h.inv.range x hxn)]
    exact hk.vnone hxn (noWriteC_call hv hf (refCap_writes (List.mem_of_getElem? ha) hx)
      (refCap_notC hcap (List.mem_of_getElem? ha) hx))
  · obtain ⟨j, q, k, w, hq, ha, hy, hw, hcase⟩ := hvn y e he
    obtain ⟨s, h1, h2, h3, h4⟩ := viewOf_sync (h.inv.vsync w hw (hLa _ _ _ ha)) (by
      rcases hcase with ⟨-, -, h5⟩ | ⟨-, -, -, h5⟩
      · exact h5
      · simp only [viewOf, h5])
    obtain ⟨v, hv1, hv2⟩ := All2.get hall ha
    refine ⟨j, q, hq, hy, ?_, ?_, s, h1, h2, h3, ?_⟩
    · rcases hcase with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
      · exact .inl hb
      · exact .inr hb
    · rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, hwC, -⟩
      · simp [ptrTgts, List.getElem?_map, ha, Arg.inoutVar?]
      · simp [ptrTgts, List.getElem?_map, ha, Arg.inoutVar?, hwC]
    rw [hv1]
    have := atomValue_var_inv (show atomValue p (.var w) st = .ok v st from hv2) hw
    rw [h.env w, rn_of hw] at this
    rw [this] at h4; exact h4
  · obtain ⟨j, q, k, w, -, ha, -, hw, hwe⟩ := hvo y e he
    obtain ⟨s, h1, -⟩ := viewOf_sync (h.inv.vsync w hw (hLa _ _ _ ha)) hwe
    refine ⟨h.inv.clean _ (by rw [h1]; rfl), fun hm => ?_, fun y' hpz => ?_⟩
    · obtain ⟨x, hx, -, ex⟩ := mem_ptrTgts hm
      exact hvw y e he x (mem_writes hx) ex.symm
    · obtain ⟨j, q, g, caps, x, -, -, ha, hx, ex⟩ := hpt y' e.1 hpz
      exact hvw y e he x (refCap_writes (List.mem_of_getElem? ha) hx) ex
  · obtain ⟨j, q, k, w, -, ha, -, hw, hwe⟩ := hvo y e he
    obtain ⟨s, h1, -⟩ := viewOf_sync (h.inv.vsync w hw (hLa _ _ _ ha)) hwe
    have hg : G.views[key G.next y]? = none := by
      cases e' : G.views[key G.next y]? with
      | none => rfl
      | some _ => exact ((h.inv.vclean _ (by rw [e']; rfl)).ne_key rfl).elim
    show (callSt p ρ G f c).ver e.1 < (callSt p ρ G f c).ver (key G.next y)
    rw [callSt_ver_new hn he hg, callSt_ver_old fun _ => (h.inv.clean _ (by rw [h1]; rfl)).ne_key]
    exact Nat.lt_succ_self _
  · obtain ⟨j, q, k, w, -, -, -, hw, hwe⟩ := hvo y e he
    exact ⟨⟨w, hw, hwe⟩, hvw y e he⟩

/-! ## Calls: entering the callee -/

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

theorem zip_lookup_get {β : Type} : ∀ {ns : List String} {vs : List β} {j : Nat} {y : String}, ns.Nodup →
    ns[j]? = some y → (ns.zip vs).lookup y = vs[j]?
  | n :: ns, v :: vs, 0, y, _, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    simp [lookup_cons']
  | n :: ns, v :: vs, j + 1, y, hn, hj => by
    simp only [List.nodup_cons] at hn
    simp only [List.getElem?_cons_succ] at hj
    have hne : y ≠ n := fun e => hn.1 (e ▸ List.mem_of_getElem? hj)
    rw [List.zip_cons_cons, lookup_cons', if_neg hne, List.getElem?_cons_succ]
    exact zip_lookup_get hn.2 hj
  | _ :: _, [], j, y, _, hj => by cases j <;> simp [List.lookup]
  | [], _, j, y, _, hj => by simp at hj

theorem nodup_get_inj : ∀ {l : List α} {i j : Nat} {a : α}, l.Nodup → l[i]? = some a → l[j]? = some a → i = j
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: _, 0, j + 1, _, hn, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    simp only [List.getElem?_cons_succ] at hj
    exact ((List.nodup_cons.1 hn).1 (List.mem_of_getElem? hj)).elim
  | _ :: _, i + 1, 0, _, hn, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    simp only [List.getElem?_cons_succ] at hi
    exact ((List.nodup_cons.1 hn).1 (List.mem_of_getElem? hi)).elim
  | _ :: _, i + 1, j + 1, _, hn, hi, hj => by
    simp only [List.getElem?_cons_succ] at hi hj
    rw [nodup_get_inj (List.nodup_cons.1 hn).2 hi hj]
  | [], _, _, _, _, hi, _ => by simp at hi

/-- A parameter that is not a target has a location of the frame's own. -/
theorem fr_none {ns : List String} {ts : List (Option String)} {j n : Nat} {y : String} (hn : ns.Nodup) (hj : ns[j]? = some y) (ht : ts[j]? = some none) : fr n ns ts y = key n y := by
  unfold fr; rw [zip_lookup_get hn hj, ht]; rfl

/-- A variable of a frame just entered with a view entry is a parameter the function borrows, at a
location of the frame's own: the entry is one the call recorded (4.5). -/
theorem enter_view (ht : TgtOk f args tgt G) (hv : VEntOk p f args tgt G)
    (h : G.views[frameRen f tgt G.next x]? = some e) :
    frameRen f tgt G.next x = key G.next x ∧ ∃ (j : Nat) (q : Param), f.params[j]? = some q ∧ q.name = x ∧
      (f.borrows q = true ∨ q.viewIn p = true) := by
  rw [frameRen_eq] at h ⊢
  rcases fr_cases G.next (f.params.map (·.name)) tgt x with ⟨k, hm, e1, -⟩ | e1 <;> rw [e1] at h ⊢
  · rw [ht.vnoent k hm] at h; cases h
  · obtain ⟨j, q, hq, hy, hvl, -⟩ := hv.ent x e h
    exact ⟨rfl, j, q, hq, hy, hvl⟩

/-- Its source is no variable of the frame. -/
theorem enter_src (ht : TgtOk f args tgt G) (hv : VEntOk p f args tgt G)
    (h : G.views[frameRen f tgt G.next x]? = some e) (y : String) : e.1 ≠ frameRen f tgt G.next y := by
  obtain ⟨e1, -⟩ := enter_view ht hv h
  rw [e1] at h
  obtain ⟨hk, ht', -⟩ := hv.src x e h
  rw [frameRen_eq]
  rcases fr_cases G.next (f.params.map (·.name)) tgt y with ⟨k, hm, e2, -⟩ | e2 <;> rw [e2]
  · exact fun e => ht' (e ▸ hm)
  · exact hk.ne_key

/-- The source of an entry the call recorded is a location the frame just entered cannot name. -/
theorem enter_foreign (ht : TgtOk f args tgt G) (hv : VEntOk p f args tgt G)
    (h : G.views[key G.next y]? = some e) : Foreign p (frameRen f tgt G.next) (enter f tgt args G) e.1 := by
  obtain ⟨hk, ht', hpz⟩ := hv.src y e h
  refine ⟨hk.mono (Nat.le_succ _), fun y' _ => ⟨?_, fun ⟨g, ls, e', hm⟩ => ?_⟩⟩
  · rw [frameRen_eq]
    rcases fr_cases G.next (f.params.map (·.name)) tgt y' with ⟨k, hm, e2, -⟩ | e2 <;> rw [e2]
    · exact fun e => ht' (e ▸ hm)
    · exact hk.ne_key
  · change G.ptrs[frameRen f tgt G.next y']? = some (g, ls) at e'
    rw [frameRen_eq] at e'
    rcases fr_cases G.next (f.params.map (·.name)) tgt y' with ⟨k, hm', e2, -⟩ | e2 <;> rw [e2] at e'
    · rw [ht.noent k hm'] at e'; cases e'
    · exact hpz y' ⟨g, ls, e', hm⟩

theorem Fn.keepsV_of_keeps {f : Fn} (h : f.keeps x = true) : f.keepsV p x = true := by
  simp only [Fn.keeps, Fn.keepsV, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, noWriteK_of_block _ h.2⟩

theorem Fn.keepsV_req {f : Fn} (h : f.keepsV p x = true) : f.requires.all (Rhs.noWrite x) = true := by
  simp only [Fn.keepsV, Bool.and_eq_true] at h; exact h.1.1.2

theorem Fn.keepsV_ens {f : Fn} (h : f.keepsV p x = true) : f.ensures.all (Rhs.noWrite x) = true := by
  simp only [Fn.keepsV, Bool.and_eq_true] at h; exact h.1.2

theorem Fn.keepsV_body {f : Fn} (h : f.keepsV p x = true) : Block.noWriteK p x f.body = true := by
  simp only [Fn.keepsV, Bool.and_eq_true] at h; exact h.2

/-- So a variable of a frame just entered that is a view in use or a source is a parameter the
function borrows, which a clean function keeps, or one a call passes by copy, which a clean
function keeps but for re-pointing it (`Fn.keepsV`, #3134); this holds while the frame's entries
stay. -/
theorem enter_mark (hf : f.clean p = true) (ht : TgtOk f args tgt G) (hv : VEntOk p f args tgt G)
    (hG : ∀ y, p.nul y = false → G'.views[frameRen f tgt G.next y]? = G.views[frameRen f tgt G.next y]?)
    (hx : p.nul x = false) (hm : VMark p (frameRen f tgt G.next) G' x) : f.keepsV p x = true := by
  rcases hm with h | ⟨y, e, hy, he, e1⟩
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
    rw [hG x hx] at he
    obtain ⟨-, j, q, hq, rfl, hvl⟩ := enter_view ht hv he
    rcases hvl with hb | hi
    · exact (Fn.clean_borrows hf (List.mem_of_getElem? hq) hb).elim Fn.keepsV_of_keeps id
    · exact Fn.clean_keepsV hf (List.mem_of_getElem? hq) hi
  · rw [hG y hy] at he
    exact (enter_src ht hv he x e1).elim

/-- Entering a function: the copy semantics' fresh frame and the store with the new frame agree
through the frame's renaming. -/
theorem enter_rel (hp : Good p) (hf : f.clean p = true) (ht : TgtOk f args tgt G) (hc : Clean G)
    (hpc : PClean G (G.next + 1)) (hen : EntOk f args tgt G) (hve : VEntOk p f args tgt G) (ho : st.out = G.out)
    (hmv : TgtFree p f tgt) (hem : EntMv p G) :
    Rel p L (frameRen f tgt G.next) (frame f args st) (enter f tgt args G) := by
  have hnd := Fn.clean_nodup hf
  have hpos : ∀ x, x ∈ f.params.map (·.name) → p.nul x = false := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact Fn.clean_nnul hf q hq
  have hlp : f.params.length = tgt.length := ht.conv.length
  have hla : args.length = tgt.length := ht.val.length
  have hk : ∀ k, some k ∈ tgt → Keyed k G.next := fun k hm => by
    obtain ⟨a, -, hr⟩ := All2.mem_right ht.val hm; exact (hr k rfl).1
  have hk' : ∀ k, some k ∈ tgt → ∀ y, k ≠ key G.next y := fun k hm y => (hk k hm).ne_key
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
  have hold : ∀ z, Keyed z G.next → (enter f tgt args G).env[z]? = G.env[z]? := fun z hz => by
    rw [henter, lookup_none fun hm => by
      obtain ⟨y, -, e⟩ := entryBinds_keys hm
      exact hz.ne_key e]
    rfl
  have henv : ∀ x, (frame f args st).env[x]? = (enter f tgt args G).env[rn p (frameRen f tgt G.next) x]? := by
    intro x
    cases hx : p.nul x
    · rw [rn_of hx, hframe, henter, frameRen_eq]
      exact enter_get _ _ _ hlp (All2.imp (fun a t h k e => (h k e).2) ht.val) hk' (fun y => hc.fresh (Nat.le_refl _)) x
    · rw [rn_nul hx, hnul x hx, henter, Clean.nul hp hc hx]
      rw [lookup_none fun hm => by
        obtain ⟨y, -, e⟩ := entryBinds_keys hm
        rw [e, nul_key hp] at hx; cases hx]
      rfl
  -- a variable whose location has an entry is a parameter with a location of the frame's own
  have hkey : ∀ x e, G.ptrs[frameRen f tgt G.next x]? = some e → frameRen f tgt G.next x = key G.next x :=
    fun x e he => by
    rw [frameRen_eq] at he ⊢
    rcases fr_cases G.next (f.params.map (·.name)) tgt x with ⟨k, hm, e1, -⟩ | e1
    · rw [e1, ht.noent k hm] at he; cases he
    · exact e1
  have hpt : ∀ x z, PtrAt (enter f tgt args G) (frameRen f tgt G.next x) z → PtrAt G (key G.next x) z :=
    fun x z ⟨g, ls, e, hm⟩ => by
    have e' : G.ptrs[frameRen f tgt G.next x]? = some (g, ls) := e
    rw [hkey x _ e'] at e'; exact ⟨g, ls, e', hm⟩
  have hsync : ∀ x e, p.nul x = false → (enter f tgt args G).views[frameRen f tgt G.next x]? = some e →
      ∃ s, (enter f tgt args G).env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ s.length ∧
        ((enter f tgt args G).env[frameRen f tgt G.next x]?).bind Value.strItem = some (sub s e.2.1 e.2.2) :=
    fun x e hx he => by
    have he' : G.views[frameRen f tgt G.next x]? = some e := he
    obtain ⟨e1, -⟩ := enter_view ht hve he'
    rw [e1] at he'
    obtain ⟨j, q, hq, hy, -, -, s, h1, h2, h3, h4⟩ := hve.ent x e he'
    refine ⟨s, by rw [hold _ (hve.src x e he').1]; exact h1, h2, h3, ?_⟩
    rw [← rn_of (p := p) (ρ := frameRen f tgt G.next) hx, ← henv x, hframe, ← hy,
      zip_lookup_get (j := j) hnd (by simp [List.getElem?_map, hq]), h4]
  have hlive : ∀ x e, (enter f tgt args G).views[frameRen f tgt G.next x]? = some e →
      Live (enter f tgt args G) (frameRen f tgt G.next x) e := fun x e he => by
    have he' : G.views[frameRen f tgt G.next x]? = some e := he
    obtain ⟨e1, -⟩ := enter_view ht hve he'
    rw [e1] at he' ⊢
    exact hve.live x e he'
  refine ⟨ho, henv, hnul, ⟨fun x _ => ?_, fun x y _ _ e => ?_, fun z hz => ?_,
    ⟨fun k hk => hpc.keys k hk, fun k z hz => ?_⟩, fun x hx => ?_, fun x y z hx hy h1 => ?_,
    fun x y z hx hy h1 h2 => ?_, fun x g ls hx e => ?_, ht.vclean,
    fun x hx hv => ?_, fun x hx _ e he => hsync x e hx he, fun x e hx _ _ e' he' => hsync x e' hx he',
    fun x e _ _ he => hlive x e he, fun x e _ he => ?_, fun x z _ hz => hen.vnone x z (hpt x z hz),
    fun x hx => by have := frameRen_mv (n := G.next) hmv x; rwa [rn_of hx] at this,
    fun x e _ he => by
      have e' : G.ptrs[frameRen f tgt G.next x]? = some e := he
      rw [hkey x _ e'] at e'; exact hem x e e',
    fun x e _ he => by
      have he' : G.views[frameRen f tgt G.next x]? = some e := he
      obtain ⟨e1, -⟩ := enter_view ht hve he'
      rw [e1] at he' ⊢
      exact (hve.src x e he').1.ne_key⟩⟩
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
  · obtain ⟨h1, h2⟩ := hpc.ptrs k z hz
    exact ⟨h1.mono (Nat.le_succ _), h2⟩
  · intro g ls he
    have he' : G.ptrs[frameRen f tgt G.next x]? = some (g, ls) := he
    have hkx := hkey x _ he'
    rw [hkx] at he'
    obtain ⟨j, q, cv, hq, hy, -, htj, -, haj, hcv⟩ := hen.ent x g ls he'
    refine ⟨cv, ?_, fun i l hi => ?_⟩
    · rw [← rn_of (p := p) (ρ := frameRen f tgt G.next) hx, ← henv x, hframe, ← hy,
        zip_lookup_get (j := j) hnd (by simp [List.getElem?_map, hq]), haj]
    · rw [hold l (hpc.ptrs _ _ (PtrAt.mem he' hi)).1]; exact hcv i l hi
  · have h1' := hpt x z h1
    rw [frameRen_eq]
    rcases fr_cases G.next (f.params.map (·.name)) tgt y with ⟨k, hm, e1, -⟩ | e1 <;> rw [e1]
    · exact fun e => hen.notgt x z h1' (e ▸ hm)
    · exact (hpc.ptrs _ _ h1').1.ne_key
  · exact hen.inj x y z (hpt x z h1) (hpt y z h2)
  · have e' : G.ptrs[frameRen f tgt G.next x]? = some (g, ls) := e
    rw [hkey x _ e'] at e'
    exact hen.nodup x g ls e'
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨s, -, -, -, h4⟩ := hsync x e hx he
    exact ⟨_, h4⟩
  · have he' : G.views[frameRen f tgt G.next x]? = some e := he
    refine .inr ⟨?_, fun y _ => ⟨enter_src ht hve he' y, fun hpz => ?_⟩⟩
    · obtain ⟨e1, -⟩ := enter_view ht hve he'
      rw [e1] at he'
      exact (hve.src x e he').1.mono (Nat.le_succ _)
    · have := hpt y _ hpz
      obtain ⟨e1, -⟩ := enter_view ht hve he'
      rw [e1] at he'
      exact (hve.src x e he').2.2 y this

/-! ## Calls: leaving the callee -/

/-- The store while frame `G0.next` of `f` runs: it grows, keeps the caller's locations but the
targets and the capture locations of the frame's entries, keeps the entries of this frame and
older ones, and every parameter of the frame has a location. An entry of the frame is at a
parameter `f` keeps, passed `inout`, that is not a target. -/
structure Frame (f : Fn) (tgt : List (Option String)) (G0 G : St) : Prop where
  next : G0.next < G.next
  grow : ∀ z : String, (G0.env[z]?).isSome → (G.env[z]?).isSome
  keep : ∀ z : String, Keyed z G0.next → some z ∉ tgt → (∀ y, ¬PtrAt G0 (key G0.next y) z) →
    G.env[z]? = G0.env[z]?
  bound : ∀ q ∈ f.params, (G.env[frameRen f tgt G0.next q.name]?).isSome
  keyed : ∀ k, some k ∈ tgt → Keyed k G0.next
  clean : Clean G
  pclean : PClean G G.next
  pkeep : ∀ k, Keyed k (G0.next + 1) → G.ptrs[k]? = G0.ptrs[k]?
  noent : ∀ k, some k ∈ tgt → G0.ptrs[k]? = none
  ent : ∀ y g ls, G0.ptrs[key G0.next y]? = some (g, ls) → ∃ (j : Nat) (q : Param), f.params[j]? = some q ∧
    q.name = y ∧ q.conv = .inout ∧ tgt[j]? = some none ∧ f.keeps y = true
  wkeep : ∀ z : String, Keyed z G0.next → some z ∉ tgt → (∀ y, ¬PtrAt G0 (key G0.next y) z) →
    G.ver z = G0.ver z

/-- What the frame's views are as its body ends: no target is a view, and every variable that is
a view in use or a source is a name of the views the body makes or a parameter the function keeps
(a `let` parameter of view type passed a view, 4.5). -/
structure VFrame (p : Prog) (f : Fn) (tgt : List (Option String)) (G0 G : St) : Prop where
  tnone : ∀ k, some k ∈ tgt → G.views[k]? = none
  mark : ∀ x, p.nul x = false → VMark p (frameRen f tgt G0.next) G x →
    x ∈ vnames (Block.vlets p f.body) ∨ f.keepsV p x = true
  vfor : ∀ y e, G0.views[key G0.next y]? = some e → Foreign p (frameRen f tgt G0.next) G e.1

theorem Frame.step (h : Frame f tgt G0 G) : Step tgt G0 G :=
  ⟨Nat.le_of_lt h.next, h.grow, h.keep, h.clean, h.pclean, fun k hk => h.pkeep k (hk.mono (Nat.le_succ _)), h.wkeep⟩

theorem Frame.mono (h : Frame f tgt G0 G) (hm : Mono p (frameRen f tgt G0.next) G G')
    (hi : Inv p L (frameRen f tgt G0.next) G') : Frame f tgt G0 G' := by
  have hr : ∀ z, Keyed z G0.next → some z ∉ tgt → (∀ y, ¬PtrAt G0 (key G0.next y) z) →
      ∀ x, p.nul x = false → z ≠ frameRen f tgt G0.next x ∧ ¬PtrAt G (frameRen f tgt G0.next x) z :=
    fun z hz ht hpz x _ => ⟨fun e => ?_, fun hp => ?_⟩
  · refine ⟨Nat.lt_of_lt_of_le h.next hm.next, fun z hz => hm.grow z (h.grow z hz), fun z hz ht hpz => ?_,
      fun q hq => hm.grow _ (h.bound q hq), h.keyed, hi.clean, hi.pclean,
      fun k hk => by rw [hm.pkeep k (hk.mono h.next), h.pkeep k hk], h.noent, h.ent, fun z hz ht hpz => ?_⟩
    · rw [← h.keep z hz ht hpz]; exact hm.keep z (hz.mono (Nat.le_of_lt h.next)) (hr z hz ht hpz)
    · rw [← h.wkeep z hz ht hpz]; exact hm.wkeep z (hz.mono (Nat.le_of_lt h.next)) (hr z hz ht hpz)
  · rw [frameRen_eq] at e
    rcases fr_cases G0.next (f.params.map (·.name)) tgt x with ⟨k, hm', e1, -⟩ | e1 <;> rw [e1] at e
    · exact ht (e ▸ hm')
    · exact hz.ne_key e
  · rw [frameRen_eq] at hp
    rcases fr_cases G0.next (f.params.map (·.name)) tgt x with ⟨k, hm', e1, -⟩ | e1 <;> rw [e1] at hp
    · obtain ⟨g, ls, e, -⟩ := hp
      rw [h.pkeep k ((h.keyed k hm').mono (Nat.le_succ _)), h.noent k hm'] at e; cases e
    · exact hpz x (hp.of_eq (h.pkeep _ ⟨G0.next, x, rfl, Nat.lt_succ_self _⟩).symm)

/-- Only the parameters the function keeps have entries. -/
theorem Frame.keeps (h : Frame f tgt G0 G) (he : (G.ptrs[frameRen f tgt G0.next x]?).isSome) : f.keeps x = true := by
  rw [frameRen_eq] at he
  rcases fr_cases G0.next (f.params.map (·.name)) tgt x with ⟨k, hm, e1, -⟩ | e1 <;> rw [e1] at he
  · rw [h.pkeep k ((h.keyed k hm).mono (Nat.le_succ _)), h.noent k hm] at he; cases he
  · rw [h.pkeep _ ⟨G0.next, x, rfl, Nat.lt_succ_self _⟩] at he
    obtain ⟨⟨g, ls⟩, e⟩ := Option.isSome_iff_exists.1 he
    obtain ⟨j, q, -, rfl, -, -, hk⟩ := h.ent _ _ _ e
    exact hk

/-- Where every view in use or source is a parameter the function keeps, but for re-pointing it,
the frame's entries and views are kept by what so keeps the parameters. -/
theorem Frame.kept (h : Frame f tgt G0 G)
    (hv : ∀ x, p.nul x = false → VMark p (frameRen f tgt G0.next) G x → f.keepsV p x = true) :
    Kept p (frameRen f tgt G0.next) G (fun x => f.keepsV p x) :=
  fun x hx he => he.elim (fun he => Fn.keepsV_of_keeps (h.keeps he)) fun h' => hv x hx (.inl h')

/-- With no variable's location holding an entry, the frame has no entries. -/
theorem Frame.noEnt (hf : f.clean p = true) (h : Frame f tgt G0 G) (hn : NoEnt p (frameRen f tgt G0.next) G) :
    ∀ y, G0.ptrs[key G0.next y]? = none := fun y => by
  cases e : G0.ptrs[key G0.next y]? with
  | none => rfl
  | some b =>
    obtain ⟨g, ls⟩ := b
    obtain ⟨j, q, hq, rfl, -, htj, -⟩ := h.ent y g ls e
    have hx := Fn.clean_nnul hf q (List.mem_of_getElem? hq)
    have := hn q.name hx
    rw [frameRen_eq, fr_none (Fn.clean_nodup hf) (by simp [List.getElem?_map, hq]) htj,
      h.pkeep _ ⟨G0.next, q.name, rfl, Nat.lt_succ_self _⟩, e] at this
    cases this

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
    (hpc : PClean G (G.next + 1)) (hen : EntOk f args tgt G) (hve : VEntOk p f args tgt G)
    (hl : args.length = f.params.length) (ho : st.out = G.out) (hmv : TgtFree p f tgt) (hem : EntMv p G) :
    Frame f tgt G (enter f tgt args G) := by
  have hr := enter_rel (st := st) (L := fun _ => True) hp hf ht hc hpc hen hve ho hmv hem
  have hnd := Fn.clean_nodup hf
  have hk : ∀ k, some k ∈ tgt → Keyed k G.next := fun k hm => by
    obtain ⟨a, -, hr⟩ := All2.mem_right ht.val hm; exact (hr k rfl).1
  have henter : ∀ z, (enter f tgt args G).env[z]? =
      ((entryBinds G.next f.params args tgt).lookup z).or G.env[z]? := fun z => by
    rw [enter_env, bindEnv_get _ _ (entryBinds_nodup (by simpa using hnd))]
  have hnone : ∀ z, Keyed z G.next → (entryBinds G.next f.params args tgt).lookup z = none := fun z hz =>
    lookup_none fun hm => by
      obtain ⟨y, -, e⟩ := entryBinds_keys hm
      exact hz.ne_key e
  refine ⟨Nat.lt_succ_self _, fun z hz => ?_, fun z hz _ _ => ?_, fun q hq => ?_, hk, hr.inv.clean,
    hr.inv.pclean, fun _ _ => rfl, ht.noent, fun y g ls e => ?_, fun _ _ _ _ => rfl⟩
  · rw [henter]; cases (entryBinds G.next f.params args tgt).lookup z <;> simpa using hz
  · rw [henter, hnone z hz]; rfl
  · have hn : p.nul q.name = false := Fn.clean_nnul hf q hq
    rw [← rn_of (p := p) (ρ := frameRen f tgt G.next) hn, ← hr.env]
    simp only [frame]
    rw [bindEnv_get _ _ (by rw [List.map_fst_zip (by simp; omega)]; exact hnd)]
    simpa using frame_lookup hl hq
  · obtain ⟨j, q, cv, hq, hy, hio, htj, hkp, -, -⟩ := hen.ent y g ls e
    exact ⟨j, q, hq, hy, hio, htj, hkp⟩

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
    (h : Rel p L (frameRen f tgt G0.next) s G) (hF : Frame f tgt G0 G) :
    (∀ q ∈ f.params, (s.env[q.name]?).isSome) ∧ OutsOk (outsOf f s) tgt G := by
  simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨hpn, hnd⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hf
  have hn : ∀ q ∈ f.params, p.nul q.name = false := fun q hq => by
    simpa using List.all_eq_true.1 hpn q hq
  have hb : ∀ q ∈ f.params, (s.env[q.name]?).isSome := fun q hq => by
    rw [h.env, rn_of (hn q hq)]; exact hF.bound q hq
  refine ⟨hb, outs_of (n := G0.next) f.params tgt hnd hconv (fun x hx => ?_) (fun x hx => ?_)⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    rw [h.env, rn_of (hn q hq)]; rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact hb q hq

theorem PtrOuts.fail (h : PtrOuts ns outs G0 G) : PtrOutsF ns (outs.map (·.getD .unit)) G0 G :=
  fun j y g ls hj he => by
  obtain ⟨vs, h1, h2⟩ := h j y g ls hj he
  exact ⟨vs, by simp [List.getElem?_map, h1], h2⟩

/-- The closures a frame leaves with in the parameters its entries are at: in sync with the
entries' capture locations. -/
theorem ptrOuts_frame (hf : f.clean p = true) (h : Rel p L (frameRen f tgt G0.next) s G) (hF : Frame f tgt G0 G) :
    PtrOuts (f.params.map (·.name)) (outsOf f s) G0 G := by
  intro j y g ls hj he
  obtain ⟨j', q, hq, rfl, hio, htj, -⟩ := hF.ent _ g ls he
  have hnd := Fn.clean_nodup hf
  have hj' : (f.params.map (·.name))[j']? = some q.name := by simp [List.getElem?_map, hq]
  have := nodup_get_inj hnd hj hj'
  subst this
  have hn : p.nul q.name = false := Fn.clean_nnul hf q (List.mem_of_getElem? hq)
  have hρ : frameRen f tgt G0.next q.name = key G0.next q.name := fr_none hnd hj' htj
  obtain ⟨cv, h1, h2⟩ := h.inv.sync q.name hn g ls (by
    rw [hρ, hF.pkeep _ ⟨_, _, rfl, Nat.lt_succ_self _⟩]; exact he)
  refine ⟨cv, ?_, h2⟩
  simp only [outsOf, List.getElem?_map, hq, Option.map_some, hio, beq_self_eq_true, ↓reduceIte]
  rw [h.env, rn_of hn, h1]

/-- What a call hands back at each `inout` parameter it passes no location for, such as one it
passes by copy (`Param.viewIn`, #3134): the parameter's final value, at its location of the frame; where its final entry points
at the source of an entry the call recorded, the value is the chars the entry covers. -/
def COuts (p : Prog) (f : Fn) (tgt : List (Option String)) (G0 : St) (outs : List (Option Value)) (G : St) : Prop :=
  ∀ (j : Nat) (q : Param), f.params[j]? = some q → q.conv = .inout → tgt[j]? = some none →
    ∃ w, outs[j]? = some (some w) ∧ G.env[key G0.next q.name]? = some w ∧
      ∀ e y e0, G.views[key G0.next q.name]? = some e → G0.views[key G0.next y]? = some e0 → e0.1 = e.1 →
        ∃ s, G.env[e.1]? = some (.str s) ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ s.length ∧ w.strItem = some (sub s e.2.1 e.2.2)

/-- `COuts` for how a call ends: what it returns, or what a failure carries. -/
def CopyOuts (p : Prog) (f : Fn) (tgt : List (Option String)) (G0 : St) :
    Res (Value × List (Option Value)) → Res Value → Prop
  | .ok (_, outs) _, .ok _ G => COuts p f tgt G0 outs G
  | .err e _, .err _ G => ∀ v outs, e = .fail (failV v outs) → COuts p f tgt G0 (outs.map some) G
  | _, _ => True

theorem viewIn_inout {q : Param} (h : q.viewIn p = true) : q.conv = .inout := by
  simp only [Param.viewIn, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

/-- A frame that ends hands back, at each `inout` parameter it got no location for (each one
passed by copy among them), its final value; where the parameter's entry points at the source of an entry the call recorded, that source is still one
the frame cannot name, so the entry is in sync. -/
theorem copyOuts_frame (hnd : (f.params.map (·.name)).Nodup) (hnn : ∀ q ∈ f.params, p.nul q.name = false)
    (h : Rel p L (frameRen f tgt G0.next) s G) (hF : Frame f tgt G0 G)
    (hfor : ∀ y e0, G0.views[key G0.next y]? = some e0 → Foreign p (frameRen f tgt G0.next) G e0.1) :
    COuts p f tgt G0 (outsOf f s) G := by
  intro j q hq hv ht
  have hn : p.nul q.name = false := hnn q (List.mem_of_getElem? hq)
  have hj : (f.params.map (·.name))[j]? = some q.name := by simp [List.getElem?_map, hq]
  have hρ : frameRen f tgt G0.next q.name = key G0.next q.name := fr_none hnd hj ht
  have hio := hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hF.bound q (List.mem_of_getElem? hq))
  rw [hρ] at hw
  have hsw : s.env[q.name]? = some w := by rw [h.env, rn_of hn, hρ]; exact hw
  refine ⟨w, by simp [outsOf, List.getElem?_map, hq, hio, hsw], hw, fun e y e0 he he0 e1 => ?_⟩
  have he' : G.views[frameRen f tgt G0.next q.name]? = some e := by rw [hρ]; exact he
  obtain ⟨s', h1, h2, h3, h4⟩ := h.inv.vfor q.name e hn he' (e1 ▸ hfor y e0 he0) e he'
  rw [hρ, hw] at h4
  exact ⟨s', h1, h2, h3, h4⟩

theorem COuts.fail (h : COuts p f tgt G0 outs G) : COuts p f tgt G0 ((outs.map (·.getD .unit)).map some) G :=
  fun j q hq hv ht => by
  obtain ⟨w, h1, h2⟩ := h j q hq hv ht
  exact ⟨w, by simp [List.getElem?_map, h1], h2⟩

theorem CopyOuts.setRview (h : CopyOuts p f tgt G0 r r') (o : Option (String × Nat × Nat)) :
    CopyOuts p f tgt G0 r (r'.setRview o) := by
  rcases r with ⟨⟨v, outs⟩, s⟩ | ⟨e, s⟩ <;> rcases r' with ⟨v', G'⟩ | ⟨e', G'⟩ <;>
    simp only [CopyOuts, Res.setRview] at h ⊢ <;> exact h

/-- A frame that ends with a signal other than `ret` or `become`. -/
theorem abort_call (hf : f.clean p = true)
    (hconv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt)
    (ho : s.out = G.out) (hs : SigRel e e')
    (hst : e.weak = false → Rel p L (frameRen f tgt G0.next) s G ∧ Frame f tgt G0 G) :
    CallRel saved (f.params.map (·.name)) tgt G0 (abort f saved e s) (.err e'.escape G) := by
  cases e with
  | fail v =>
    obtain ⟨hr, hF⟩ := hst rfl
    obtain ⟨hb, hout⟩ := outsOk_frame hf hconv hr hF
    cases hs
    simp only [abort, bind_apply, inoutVals_eq hb, restoreEnv, modify_apply, throw_apply, CallRel,
      Sig.weak, Sig.escape]
    exact ⟨ho, v, _, by simp [failV], rfl, by simp, failOuts_of hout, hF.step, (ptrOuts_frame hf hr hF).fail⟩
  | unsupported w =>
    obtain ⟨w', rfl⟩ := hs
    simp [abort, restoreEnv, CallRel, Sig.weak, Sig.escape, SigRel, ho]
  | _ =>
    cases hs
    simp [abort, restoreEnv, CallRel, Sig.weak, Sig.escape, SigRel, ho]

theorem abort_copy {e' : Sig} (hf : f.clean p = true)
    (hconv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt)
    (hst : e.weak = false → Rel p L (frameRen f tgt G0.next) s G ∧ Frame f tgt G0 G ∧
      ∀ y e0, G0.views[key G0.next y]? = some e0 → Foreign p (frameRen f tgt G0.next) G e0.1) :
    CopyOuts p f tgt G0 (abort f saved e s) (.err e'.escape G) := by
  cases e with
  | fail v =>
    obtain ⟨hr, hF, hfor⟩ := hst rfl
    obtain ⟨hb, -⟩ := outsOk_frame hf hconv hr hF
    simp only [abort, bind_apply, inoutVals_eq hb, restoreEnv, modify_apply, throw_apply, CopyOuts]
    intro v' outs' e
    simp only [failV, Sig.fail.injEq, Value.data.injEq, List.cons.injEq, Prod.mk.injEq, Value.tuple.injEq,
      true_and, and_true] at e
    obtain ⟨-, rfl⟩ := e
    exact (copyOuts_frame (Fn.clean_nodup hf) (Fn.clean_nnul hf) hr hF hfor).fail
  | _ => simp [abort, restoreEnv, CopyOuts, Sig.escape, failV]

theorem out_nnul {f : Fn} (hf : f.clean p = true) : p.nul "out" = false := by
  simp only [Fn.clean, Bool.and_eq_true, Bool.not_eq_true'] at hf
  exact hf.1.1.1.1.1.2

/-- A frame that returns: its `ensures` clauses run with `out` bound, then it leaves. -/
theorem ret_call {r r' : Res Unit} (hf : f.clean p = true)
    (hconv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt)
    (h : Rel p L (frameRen f tgt G0.next) st G) (hF : Frame f tgt G0 G)
    (hv : ¬VMark p (frameRen f tgt G0.next) G "out") (hn : G.ptrs[frameRen f tgt G0.next "out"]? = none) (v : Value)
    (hs : Sim p L (frameRen f tgt G0.next)
      { G with env := G.env.insert (frameRen f tgt G0.next "out") v } r r') :
    CallRel saved (f.params.map (·.name)) tgt G0 (r.elim (abort f saved) fun _ => leave f saved v)
      (r'.elim (fun e => throw e.escape) fun _ => pure v) := by
  have hx := out_nnul hf
  have hF1 : Frame f tgt G0 { G with env := G.env.insert (frameRen f tgt G0.next "out") v } :=
    hF.mono (Mono.insert h.inv hx) (h.inv.insert hx (VMark.freeV hv) (SyncAt.of_none hn))
  obtain ⟨h1, h2⟩ := hs
  cases r with
  | ok a s =>
    cases r' with
    | err => exact h1.elim
    | ok a' G' =>
      obtain ⟨-, hrel⟩ := h1
      have hF' := hF1.mono (h2 trivial) hrel.inv
      obtain ⟨hb, hout⟩ := outsOk_frame hf hconv hrel hF'
      simp only [Res.elim, leave, bind_apply, inoutVals_eq hb, restoreEnv, modify_apply, pure_apply, CallRel]
      exact ⟨by simp, by simp, hrel.out, hout, hF'.step, ptrOuts_frame hf hrel hF'⟩
  | err e s =>
    cases r' with
    | ok => exact h1.elim
    | err e' G' =>
      obtain ⟨hse, hr⟩ := h1
      simp only [Res.elim, throw_apply]
      refine abort_call (L := L) hf hconv ?_ hse fun hw => ?_
      · by_cases hw : e.weak = true
        · rw [if_pos hw] at hr; exact hr
        · rw [if_neg hw] at hr; exact hr.out
      · rw [if_neg (by simp [hw])] at hr
        exact ⟨hr, hF1.mono (h2 hw) hr.inv⟩

/-- ... and hands back, at each parameter passed by copy, its final value. -/
theorem ret_copy {r r' : Res Unit} (hf : f.clean p = true)
    (hconv : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt)
    (h : Rel p L (frameRen f tgt G0.next) st G) (hF : Frame f tgt G0 G)
    (hfor : ∀ y e0, G0.views[key G0.next y]? = some e0 → Foreign p (frameRen f tgt G0.next) G e0.1)
    (hv : ¬VMark p (frameRen f tgt G0.next) G "out") (hn : G.ptrs[frameRen f tgt G0.next "out"]? = none) (v : Value)
    (hs : Sim p L (frameRen f tgt G0.next)
      { G with env := G.env.insert (frameRen f tgt G0.next "out") v } r r') :
    CopyOuts p f tgt G0 (r.elim (abort f saved) fun _ => leave f saved v)
      (r'.elim (fun e => throw e.escape) fun _ => pure v) := by
  have hx := out_nnul hf
  have hm1 : Mono p (frameRen f tgt G0.next) G { G with env := G.env.insert (frameRen f tgt G0.next "out") v } :=
    Mono.insert h.inv hx
  have hF1 : Frame f tgt G0 { G with env := G.env.insert (frameRen f tgt G0.next "out") v } :=
    hF.mono hm1 (h.inv.insert hx (VMark.freeV hv) (SyncAt.of_none hn))
  obtain ⟨h1, h2⟩ := hs
  cases r with
  | ok a s =>
    cases r' with
    | err => exact h1.elim
    | ok a' G' =>
      obtain ⟨-, hrel⟩ := h1
      have hF' := hF1.mono (h2 trivial) hrel.inv
      obtain ⟨hb, -⟩ := outsOk_frame hf hconv hrel hF'
      simp only [Res.elim, leave, bind_apply, inoutVals_eq hb, restoreEnv, modify_apply, pure_apply, CopyOuts]
      exact copyOuts_frame (Fn.clean_nodup hf) (Fn.clean_nnul hf) hrel hF' fun y e0 he => (hm1.trans (h2 trivial)).foreign (hfor y e0 he)
  | err e s =>
    cases r' with
    | ok => exact h1.elim
    | err e' G' =>
      obtain ⟨hse, hr⟩ := h1
      simp only [Res.elim, throw_apply]
      refine abort_copy (L := L) hf hconv fun hw => ?_
      rw [if_neg (by simp [hw])] at hr
      exact ⟨hr, hF1.mono (h2 hw) hr.inv, fun y e0 he => (hm1.trans (h2 hw)).foreign (hfor y e0 he)⟩

/-! ## Renamed text -/

theorem isJp_ren (s : Stmt) : (Stmt.ren p ρ s).isJp = s.isJp := by cases s <;> rfl
theorem compound_ren (s : Stmt) : (Stmt.ren p ρ s).compound = s.compound := by cases s <;> rfl
theorem calls_ren (r : Rhs) : (Rhs.ren p ρ r).calls = r.calls := by cases r <;> rfl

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

/-- Join points a block may run: parameters with locations, clean bodies that make only views
they bind and keep their sources to their end (`Block.jpOk`, #3806 item 6). -/
def JpsOk (p : Prog) (io : List (Option String)) (jps : List (String × (List String × Block))) : Prop :=
  ∀ k ps b, jps.lookup k = some (ps, b) →
    (∀ x ∈ ps, p.nul x = false) ∧ Block.clean p io b = true ∧ Block.jpOk p b = true

theorem jpsOk_block : ∀ b : Block, Block.clean p io b = true → JpsOk p io (blockJps b)
  | [], _ => fun k ps b h => by simp [blockJps] at h
  | s :: ss, hc => by
    simp only [Block.clean, Bool.and_eq_true] at hc
    have ih := jpsOk_block ss hc.1.2
    cases s with
    | jp n qs body =>
      simp only [Stmt.clean, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hc
      intro k ps b h
      simp only [blockJps, List.filterMap_cons, lookup_cons'] at h
      split at h
      · cases h
        exact ⟨fun x hx => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact hc.1.1.1.1 q hq, hc.1.1.1.2, hc.1.1.2⟩
      · exact ih k ps b h
    | _ => exact ih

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

theorem selectArmQ_ren (hρ : ∀ x, p.nul x = false → p.nul (ρ x) = false) :
    ∀ (arms : List (Pat × Block)) (v : Value), selectArmQ p (Stmt.renArms p ρ arms) v =
      (selectArmQ p arms v).map fun t => (Pat.ren p ρ t.1, renB p ρ t.2.1, Block.ren p ρ t.2.2)
  | [], _ => rfl
  | (q, b) :: arms, v => by
    have ih := selectArmQ_ren hρ arms v
    simp only [selectArmQ, Stmt.renArms, List.findSome?_cons] at ih ⊢
    rw [matchPat_ren hρ q v]
    cases matchPat p q v with
    | none => simpa using ih
    | some bs => rfl

theorem armB_ren (hρ : ∀ x, p.nul x = false → p.nul (ρ x) = false) (a : Atom) (q : Pat) (b : Block) :
    p.armB (Atom.ren p ρ a) (Pat.ren p ρ q) (Block.ren p ρ b) = Block.ren p ρ (p.armB a q b) := by
  unfold Prog.armB; rw [armLet_ren_eq hρ]
  cases p.armLet a q with
  | none => rfl
  | some xy => simp [rn2, Block.ren, armStmt_ren]

theorem selectArmQ_mem : ∀ {arms : List (Pat × Block)} {v : Value},
    selectArmQ p arms v = some (q, bs, b) → Stmt.cleanArms p io a arms = true →
      (q, b) ∈ arms ∧ matchPat p q v = some bs ∧ Block.clean p io (p.armB a q b) = true ∧
        Block.jpsKeep p (p.armB a q b) = true
  | [], _, h, _ => by cases h
  | (q', b') :: arms, v, h, hc => by
    simp only [Stmt.cleanArms, Bool.and_eq_true] at hc
    simp only [selectArmQ, List.findSome?_cons] at h
    cases hm : matchPat p q' v with
    | none =>
      rw [hm] at h
      obtain ⟨h1, h2, h3⟩ := selectArmQ_mem h hc.2
      exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
    | some bs' =>
      rw [hm] at h; cases h
      refine ⟨List.mem_cons_self .., hm, ?_, hc.1.2⟩
      rw [clean_armB, hc.1.1.1, hc.1.1.2]; rfl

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

theorem RRel.jump (h : RRel p L ρ r r') : r.jump? = r'.jump? := by
  cases r <;> cases r' <;> simp only [RRel] at h
  · rfl
  · rename_i e s e' t
    have hs := h.1
    cases e <;> simp only [SigRel] at hs <;> (try subst hs) <;> try rfl
    obtain ⟨w, rfl⟩ := hs; rfl

theorem loopStep_bec (h : BecOk p io K r) (l : String) : BecOk p io K (loopStep l r) := by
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

/-- Membership in a smaller set of names, from a hypothesis `h` of membership. -/
macro "mmem " h:ident : tactic =>
  `(tactic| (simp only [List.mem_append, List.append_assoc, List.flatMap_cons, List.flatMap_nil, Block.names,
    Stmt.names, Stmt.namesArms, Stmt.namesBranches, List.nil_append, List.append_nil] at $h:ident ⊢; grind))

/-- A smaller set of names: what `Rel.mono` and `Sim.monoL` ask. -/
macro "msub" : term =>
  `(fun _ hx => by simp only [List.mem_append, List.append_assoc, List.flatMap_cons, List.flatMap_nil, Block.names,
    Stmt.names, Stmt.namesArms, Stmt.namesBranches, List.nil_append, List.append_nil] at hx ⊢; grind)

def MInvoke (p : Prog) (saved : Env) (f : Fn) (args : List Value) (st : St)
    (r : Res (Value × List (Option Value))) : Prop :=
  ∀ tgt G, Good p → f.clean p = true → TgtOk f args tgt G → Clean G → PClean G (G.next + 1) →
    EntOk f args tgt G → VEntOk p f args tgt G → st.out = G.out → TgtFree p f tgt → EntMv p G →
    ∃ r', Ref.InvokeLoop p tgt f args G r' ∧ CallRel saved (f.params.map (·.name)) tgt G r r' ∧
      RetSync G.next tgt r' ∧ CopyOuts p f tgt G r r'

def MAfter (p : Prog) (saved : Env) (f : Fn) (sig : Option Sig) (st : St)
    (r : Res (Value × List (Option Value))) : Prop :=
  ∀ tgt G0 G sig', Good p → f.clean p = true → TgtFree p f tgt →
    All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) f.params tgt →
    (tgt.filterMap id).Nodup → OSigRel sig sig' → st.out = G.out →
    (OStrong sig → Rel p (· ∈ f.ensNames) (frameRen f tgt G0.next) st G ∧ Frame f tgt G0 G ∧ VFrame p f tgt G0 G) →
    (∀ g ga, sig = some (.become g ga) →
      BecOk p f.inouts (Bec (Block.noWrite · f.body)) (.err (.become g ga) st : Res Unit)) →
    RetIn p (frameRen f tgt G0.next) sig' G →
    ∃ r', Ref.AfterBody p tgt f (frameRen f tgt G0.next) sig' G r' ∧
      CallRel saved (f.params.map (·.name)) tgt G0 r r' ∧ RetSync G0.next tgt r' ∧ CopyOuts p f tgt G0 r r'

def MCheck (p : Prog) (st : St) (rs : List Rhs) (r : Res Unit) : Prop :=
  ∀ ρ G later, Good p → Rel p (· ∈ rs.flatMap Rhs.names ++ later) ρ st G →
    Kept p ρ G (fun x => rs.all (Rhs.noWrite x)) →
    VKept p ρ G (QLive (rs.flatMap Rhs.names ++ later) fun y => rs.all (Rhs.noWrite y)) →
    rs.all (fun r => r.clean p && Rhs.noCopy p r) = true →
    ∃ r', Ref.CheckAll p G (rs.map (Rhs.ren p ρ)) r' ∧ Sim p (· ∈ later) ρ G r r'

def MCall (p : Prog) (st : St) (c : Call) (r : Res Value) : Prop :=
  ∀ ρ G later, Good p → Rel p (· ∈ c.names ++ later) ρ st G → Kept p ρ G (fun x => Rhs.noWriteC p x (.call c)) →
    VKept p ρ G (QLive (c.names ++ later) fun y => c.noWrite y) → c.clean p = true →
    ∃ r', Ref.CallFn p G (Call.ren p ρ c) r' ∧ Sim p (· ∈ later) ρ G r r' ∧ NoBec r ∧ (c.viaVar = false → RetOk r')

def MRhs (p : Prog) (st : St) (rhs : Rhs) (r : Res Value) : Prop :=
  ∀ ρ G later, Good p → Rel p (· ∈ rhs.names ++ later) ρ st G → Kept p ρ G (fun x => Rhs.noWriteC p x rhs) →
    VKept p ρ G (QLive (rhs.names ++ later) fun y => Rhs.noWrite y rhs) → rhs.clean p = true →
    ∃ r', Ref.EvalRhs p G (Rhs.ren p ρ rhs) r' ∧ Sim p (· ∈ later) ρ G r r' ∧ NoBec r ∧
      ∀ c, rhs = .call c → c.viaVar = false → RetOk r'

theorem jpsNoWrite_lookup : ∀ {jps : List (String × (List String × Block))},
    jps.lookup k = some (ps, b) → jpsNoWrite x jps = true → ps.all (· != x) = true ∧ Block.noWrite x b = true
  | [], h, _ => by simp [List.lookup] at h
  | (k', j) :: jps, h, hn => by
    simp only [jpsNoWrite, List.all_cons, Bool.and_eq_true] at hn
    rw [lookup_cons'] at h
    split at h
    · cases h; exact hn.1
    · exact jpsNoWrite_lookup h hn.2

theorem jpsNoWriteK_lookup : ∀ {jps : List (String × (List String × Block))},
    jps.lookup k = some (ps, b) → jpsNoWriteK p x jps = true → ps.all (· != x) = true ∧ Block.noWriteK p x b = true
  | [], h, _ => by simp [List.lookup] at h
  | (k', j) :: jps, h, hn => by
    simp only [jpsNoWriteK, List.all_cons, Bool.and_eq_true] at hn
    rw [lookup_cons'] at h
    split at h
    · cases h; exact hn.1
    · exact jpsNoWriteK_lookup h hn.2

theorem jpsKeepSrc_lookup : ∀ {jps : List (String × (List String × Block))},
    jps.lookup k = some (ps, b) → jpsKeepSrc x jps = true → (Block.noWrite x b && Block.noMove x b) = true
  | [], h, _ => by simp [List.lookup] at h
  | (k', j) :: jps, h, hn => by
    simp only [jpsKeepSrc, List.all_cons, Bool.and_eq_true] at hn
    rw [lookup_cons'] at h
    split at h
    · cases h; simp only [hn.1.1.2, hn.1.2, Bool.and_self]
    · exact jpsKeepSrc_lookup h (by simpa only [jpsKeepSrc] using hn.2)

/-! What a `become` signal says of the code it came from (`Bec`). -/

theorem Bec.seqHead (h : Bec (Stmt.noWrite · s)) : Bec fun x => Block.noWrite x (s :: ss) && jpsNoWrite x jps :=
  h.imp fun x hx => by simp only [Block.noWrite, Bool.and_eq_true] at hx; exact hx.1.1

theorem Bec.seqTail (h : Bec fun x => Block.noWrite x ss && jpsNoWrite x jps) :
    Bec fun x => Block.noWrite x (s :: ss) && jpsNoWrite x jps :=
  h.imp fun x hx => by simp only [Block.noWrite, Bool.and_eq_true] at hx ⊢; exact ⟨hx.1.2, hx.2⟩

theorem Bec.seqJps (h : Bec (jpsNoWrite · jps)) : Bec fun x => Block.noWrite x ss && jpsNoWrite x jps :=
  h.imp fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2

theorem Bec.block (h : Bec fun x => Block.noWrite x b && jpsNoWrite x (blockJps b)) : Bec (Block.noWrite · b) :=
  h.imp fun x hx => by rw [hx, jpsNoWrite_block b hx]; rfl

theorem Bec.unblock (h : Bec (Block.noWrite · b)) : Bec fun x => Block.noWrite x b && jpsNoWrite x jps :=
  h.imp fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.1

theorem Bec.jp (h1 : jps.lookup k = some (ps, body)) (h : Bec (Block.noWrite · body)) : Bec (jpsNoWrite · jps) :=
  h.imp fun _ hx => (jpsNoWrite_lookup h1 hx).2

theorem Bec.ifThen (h : Bec (Block.noWrite · t)) : Bec (Stmt.noWrite · (.if_ c t e)) :=
  h.imp fun x hx => by simp only [Stmt.noWrite, Bool.and_eq_true] at hx; exact hx.1

theorem Bec.ifElse (h : Bec (Block.noWrite · e)) : Bec (Stmt.noWrite · (.if_ c t e)) :=
  h.imp fun x hx => by simp only [Stmt.noWrite, Bool.and_eq_true] at hx; exact hx.2

theorem Bec.loop (h : Bec (Block.noWrite · body)) : Bec (Stmt.noWrite · (.loop l body)) :=
  h.imp fun x hx => by simpa only [Stmt.noWrite] using hx

theorem Bec.par (h : Bec (Stmt.noWriteBranches · bs)) : Bec (Stmt.noWrite · (.par bs)) :=
  h.imp fun x hx => by simpa only [Stmt.noWrite] using hx

theorem Bec.parHead (h : Bec (Block.noWrite · b)) : Bec (Stmt.noWriteBranches · (b :: bs)) :=
  h.imp fun x hx => by simp only [Stmt.noWriteBranches, Bool.and_eq_true] at hx; exact hx.1

theorem Bec.parTail (h : Bec (Stmt.noWriteBranches · bs)) : Bec (Stmt.noWriteBranches · (b :: bs)) :=
  h.imp fun x hx => by simp only [Stmt.noWriteBranches, Bool.and_eq_true] at hx; exact hx.2

def MBlock (p : Prog) (st : St) (b : Block) (r : Res Unit) : Prop :=
  ∀ ρ G io later, Good p → Rel p (· ∈ Block.names b ++ later) ρ st G → Kept p ρ G (fun x => Block.noWriteK p x b) →
    VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Block.vkeepsB p later C y b = true) →
    Block.clean p io b = true → Block.jpsKeep p b = true → Block.vsrcOk p later (blockJps b) b = true →
    ∃ r', Ref.ExecBlock p G (Block.ren p ρ b) r' ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec (Block.noWrite · b)) r

/-- What a run of `ss`, with join points `jps` and then `later` still to run, needs of a view `w`
of `y`: the check from a group `C` of views that holds `w`, and the join points keep `y` where the
run may jump while a view of `C` is still to be read (`Block.jkeeps`). -/
def QSeq (p : Prog) (jps : List (String × (List String × Block))) (later : List String) (ss : List Stmt) :
    String → String → Prop := fun w y => ∃ C, w ∈ C ∧ Block.vkeeps p (jpsNames jps ++ later) C y ss = true ∧
      Block.jkeeps p jps later C y ss = true

def MSeq (p : Prog) (jps : List (String × (List String × Block))) (st : St) (ss : List Stmt)
    (r : Res Unit) : Prop :=
  ∀ ρ G io later, Good p → Rel p (· ∈ Block.names ss ++ jpsNames jps ++ later) ρ st G →
    Kept p ρ G (fun x => Block.noWriteK p x ss && jpsNoWriteK p x jps) → VKept p ρ G (QSeq p jps later ss) →
    Block.clean p io ss = true → (∀ x ∈ vkeys (Block.vletsOut p ss), jpsNoWriteK p x jps = true) → JpsOk p io jps →
    Block.vsrcOk p later jps ss = true →
    ∃ r', Ref.ExecSeq p (jpsRen p ρ jps) G (Block.ren p ρ ss) r' ∧ Sim p (· ∈ later) ρ G r r' ∧
      BecOk p io (Bec fun x => Block.noWrite x ss && jpsNoWrite x jps) r

/-- Where a join point run ends normally, each variable's view entry is the one it had before, or
none: a join point body makes views only of the variables it binds, and they lose their entries
when the body ends (`Ref.RunJp`, #3806 item 6). -/
def DropsOnly (p : Prog) (ρ : String → String) (G : St) (r : Res Unit) : Prop :=
  ∀ t, r = .ok () t → ∀ x, p.nul x = false → t.views[ρ x]? = none ∨ t.views[ρ x]? = G.views[ρ x]?

def MJp (p : Prog) (jps : List (String × (List String × Block))) (st : St) (k : String)
    (args : List Value) (r : Res Unit) : Prop :=
  ∀ ρ G io later, Good p → Rel p (· ∈ jpsNames jps ++ later) ρ st G → Kept p ρ G (fun x => jpsNoWriteK p x jps) →
    VKept p ρ G (QLive (jpsNames jps ++ later) fun y => jpsKeepSrc y jps) → JpsOk p io jps →
    ∃ r', Ref.RunJp p (jpsRen p ρ jps) G k args r' ∧ Sim p (· ∈ jpsNames jps ++ later) ρ G r r' ∧
      BecOk p io (Bec (jpsNoWrite · jps)) r ∧ DropsOnly p ρ G r'

def MStmt (p : Prog) (st : St) (s : Stmt) (r : Res Unit) : Prop :=
  ∀ ρ G io later, Good p → Rel p (· ∈ Stmt.names s ++ later) ρ st G → Kept p ρ G (fun x => Stmt.noWriteK p x s) →
    VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Stmt.vkeep p later C y s = true) →
    Stmt.clean p io s = true → Stmt.vsrcOk p later s = true →
    ∃ r', Ref.ExecStmt p G (Stmt.ren p ρ s) r' ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec (Stmt.noWrite · s)) r

def MLoop (p : Prog) (st : St) (l : String) (body : Block) (r : Res Unit) : Prop :=
  ∀ ρ G io later, Good p → Rel p (· ∈ Block.names body ++ later) ρ st G → Kept p ρ G (fun x => Block.noWriteK p x body) →
    VKept p ρ G (QLive (Block.names body ++ later) fun y => Block.noWrite y body && Block.noMove y body) →
    Block.clean p io body = true → Block.loopOkL p l body = true →
    Block.vsrcOk p (Block.loopNames body ++ later) (blockJps body) body = true →
    ∃ r', Ref.LoopIter p G l (Block.ren p ρ body) r' ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec (Block.noWrite · body)) r

def MPar (p : Prog) (st : St) (bs : List Block) (r : Res Unit) : Prop :=
  ∀ ρ G io later, Good p → Rel p (· ∈ Stmt.namesBranches bs ++ later) ρ st G →
    Kept p ρ G (fun x => Stmt.noWriteKBranches p x bs) →
    VKept p ρ G (QLive (Stmt.namesBranches bs ++ later) fun y => Stmt.noWriteBranches y bs && Stmt.noMoveBranches y bs) →
    Stmt.cleanBranches p io bs = true → Stmt.parKeys p bs = true → Stmt.vsrcOkBranches p later bs = true →
    ∃ r', Ref.ExecPar p G (Stmt.renBranches p ρ bs) r' ∧ Sim p (· ∈ later) ρ G r r' ∧ BecOk p io (Bec (Stmt.noWriteBranches · bs)) r

/-! ## The simulation: contracts -/

theorem Kept.head (hk : Kept p ρ G (fun x => (r :: rs).all (Rhs.noWrite x))) : Kept p ρ G (fun x => Rhs.noWrite x r) :=
  hk.imp fun x hx => by simp only [List.all_cons, Bool.and_eq_true] at hx; exact hx.1

theorem Kept.tail (hk : Kept p ρ G (fun x => (r :: rs).all (Rhs.noWrite x))) : Kept p ρ G (fun x => rs.all (Rhs.noWrite x)) :=
  hk.imp fun x hx => by simp only [List.all_cons, Bool.and_eq_true] at hx; exact hx.2

theorem VKept.head (hq : VKept p ρ G (QLive ((r :: rs).flatMap Rhs.names ++ later) fun y => (r :: rs).all (Rhs.noWrite y))) :
    VKept p ρ G (QLive (Rhs.names r ++ (rs.flatMap Rhs.names ++ later)) fun y => Rhs.noWrite y r) :=
  hq.live (fun w hw => by simpa only [List.flatMap_cons, List.append_assoc] using hw)
    fun y hy => by simp only [List.all_cons, Bool.and_eq_true] at hy; exact hy.1

theorem VKept.tail (hq : VKept p ρ G (QLive ((r :: rs).flatMap Rhs.names ++ later) fun y => (r :: rs).all (Rhs.noWrite y))) :
    VKept p ρ G (QLive (rs.flatMap Rhs.names ++ later) fun y => rs.all (Rhs.noWrite y)) :=
  hq.live (fun w hw => by
      simp only [List.flatMap_cons, List.mem_append] at hw ⊢
      rcases hw with hw | hw
      · exact .inl (.inr hw)
      · exact .inr hw)
    fun y hy => by simp only [List.all_cons, Bool.and_eq_true] at hy; exact hy.2

theorem sim_checkAll_nil : MCheck p st [] (.ok () st) := fun _ G _ _ h _ _ _ =>
  ⟨_, .nil, Sim.ok (h.mono msub) Mono.refl⟩

theorem sim_checkAll_err (_ : YanCore.EvalRhs p st r (.err e s)) (ih : MRhs p st r (.err e s)) :
    MCheck p st (r :: rs) (.err e s) := fun ρ G later hp h hk hq hc => by
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, -⟩ := ih ρ G (rs.flatMap Rhs.names ++ later) hp (h.mono msub)
    (hk.head.imp fun _ hx => by simp [Rhs.noWriteC, hx]) hq.head hc.1.1
  cases r' with
  | ok => exact hs.1.elim
  | err => exact ⟨_, .err h1, hs.monoL msub⟩

theorem sim_checkAll_notBool (_ : YanCore.EvalRhs p st r (.ok v s)) (h2 : asBool v s = .err e s')
    (ih : MRhs p st r (.ok v s)) : MCheck p st (r :: rs) (.err e s') := fun ρ G later hp h hk hq hc => by
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, -⟩ := ih ρ G (rs.flatMap Rhs.names ++ later) hp (h.mono msub)
    (hk.head.imp fun _ hx => by simp [Rhs.noWriteC, hx]) hq.head hc.1.1
  cases r' with
  | err => exact hs.1.elim
  | ok v' t =>
    obtain ⟨⟨rfl, hr⟩, hm⟩ := hs
    rcases asBool_ro (st := s) (G := t) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h2
    · cases h2
    · cases h2
      exact ⟨_, .notBool h1 e2, Sim.weakErr (L := (· ∈ later)) rfl ⟨w', rfl⟩ hr.out⟩

theorem sim_checkAll_false (_ : YanCore.EvalRhs p st r (.ok v s)) (h2 : asBool v s = .ok false s')
    (ih : MRhs p st r (.ok v s)) : MCheck p st (r :: rs) (.err (.panic "contract") s') := fun ρ G later hp h hk hq hc => by
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, -⟩ := ih ρ G (rs.flatMap Rhs.names ++ later) hp (h.mono msub)
    (hk.head.imp fun _ hx => by simp [Rhs.noWriteC, hx]) hq.head hc.1.1
  cases r' with
  | err => exact hs.1.elim
  | ok v' t =>
    obtain ⟨⟨rfl, hr⟩, hm⟩ := hs
    rcases asBool_ro (st := s) (G := t) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h2
    · cases h2
      exact ⟨_, .false_ h1 e2, Sim.panic (L := (· ∈ later)) hr.out⟩
    · cases h2

theorem sim_checkAll_true (_ : YanCore.EvalRhs p st r (.ok v s)) (h2 : asBool v s = .ok true s')
    (_ : YanCore.CheckAll p s' rs r') (ih1 : MRhs p st r (.ok v s)) (ih2 : MCheck p s' rs r') :
    MCheck p st (r :: rs) r' := fun ρ G later hp h hk hq hc => by
  simp only [List.all_cons, Bool.and_eq_true] at hc
  obtain ⟨r1, h1, hs, -⟩ := ih1 ρ G (rs.flatMap Rhs.names ++ later) hp (h.mono msub)
    (hk.head.imp fun _ hx => by simp [Rhs.noWriteC, hx]) hq.head hc.1.1
  cases r1 with
  | err => exact hs.1.elim
  | ok v' t =>
    obtain ⟨⟨rfl, hr⟩, hm⟩ := hs
    rcases asBool_ro (st := s) (G := t) v with ⟨b, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h2
    · cases h2
      have hv := views_evalRhs_noCopy hp hc.1.2 h1
      obtain ⟨r2, h3, hs2⟩ := ih2 ρ t later hp hr (hk.tail.call (hm trivial) h.inv hv) (hq.tail.call h.inv hv) hc.2
      exact ⟨_, .true_ h1 e2 h3, hs2.mono (hm trivial)⟩
    · cases h2

/-! ## The simulation: right-hand sides and calls -/

theorem sim_evalRhs_call (_ : YanCore.CallFn p st c r) (ih : MCall p st c r) : MRhs p st (.call c) r :=
  fun ρ G later hp h hk hq hc => by
    obtain ⟨r', h1, hs, hn, hro⟩ := ih ρ G later hp h hk hq hc
    exact ⟨r', .call h1, hs, hn, fun c' e hv => by cases e; exact hro hv⟩

theorem noWriteC_prop : Rhs.noWriteC p x (.prop c) = Rhs.noWriteC p x (.call c) := by
  simp [Rhs.noWriteC, Rhs.copyPairs, Rhs.noWrite]

theorem noWriteC_try : Rhs.noWriteC p x (.try_ c) = Rhs.noWriteC p x (.call c) := by
  simp [Rhs.noWriteC, Rhs.copyPairs, Rhs.noWrite]

theorem sim_evalRhs_prop (_ : YanCore.CallFn p st c r) (ih : MCall p st c r) : MRhs p st (.prop c) r :=
  fun ρ G later hp h hk hq hc => by
    obtain ⟨r', h1, hs, hn, -⟩ := ih ρ G later hp h (hk.imp fun _ hx => by rwa [noWriteC_prop] at hx) hq hc
    exact ⟨r', .prop h1, hs, hn, fun _ e => by cases e⟩

theorem sim_evalRhs_try (_ : YanCore.CallFn p st c r) (ih : MCall p st c r) :
    MRhs p st (.try_ c) ((r.map tryOk).catch tryHandler) := fun ρ G later hp h hk hq hc => by
  obtain ⟨r', h1, hs, hn, -⟩ := ih ρ G later hp h (hk.imp fun _ hx => by rwa [noWriteC_try] at hx) hq hc
  refine ⟨_, .try_ h1, try_sim hs, fun g a s e => ?_, fun _ e => by cases e⟩
  cases r with
  | ok => cases e
  | err e' s' =>
    simp only [Res.map, Res.catch] at e
    cases e' with
    | fail => cases e
    | become g' a' => exact hn g' a' s' rfl
    | _ => simp only [tryHandler, throw_apply] at e; cases e

theorem sim_evalRhs_simple (hc : rhs.calls = false) : MRhs p st rhs (simpleRhs p rhs st) :=
  fun ρ G later hp h _ _ _ => by
    have ho := simpleRhs_ren hp h rhs hc
    refine ⟨_, .simple ((calls_ren rhs).trans hc), (ho.sim h).monoL msub, ho.noBec, fun c e => ?_⟩
    subst e; simp [Rhs.calls] at hc

theorem sim_callFn_argsErr (h1 : evalArgs p c.args st = .err e s) : MCall p st c (.err e s) :=
  fun ρ G later hp h _ _ _ => by
    rcases evalArgs_ren hp h c.args with ⟨v, e1, -⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
    · cases h1
    · cases h1
      exact ⟨_, .argsErr e2, Sim.weakErr rfl ⟨w', rfl⟩ h.out, (fun _ _ _ e => by cases e), fun _ => RetOk.err⟩

theorem sim_callFn_builtin (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false)
    (h2 : builtin c vs = some act) :
    MCall p st c (act s) := fun ρ G later hp h _ _ _ => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    have hm := builtin_outOnly h2
    have hb : builtin (Call.ren p ρ c) (viewArgs G (Call.ren p ρ c) vs) = some act := by
      rw [viewArgs_eq hp h.inv (fun y hy => List.mem_append_left _ hy) e2, builtin_ren hv]; exact h2
    exact ⟨_, .builtin e2 hv (fun _ => liveArgs_ren hp h.inv fun y hy => List.mem_append_left _ (List.mem_append.2 (.inr hy))) hb,
      (hm.sim h none).monoL msub, hm.noBec _, fun _ => retOk_builtin hb _⟩
  · cases h1

theorem sim_callFn_unknown (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false) (h2 : builtin c vs = none)
    (h3 : p.fns[c.callee]? = none) :
    MCall p st c (.err (.unsupported s!"call to `{c.callee}`") s) := fun ρ G later hp h _ _ _ => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    exact ⟨_, .unknown e2 hv (by rw [builtin_ren hv]; exact h2) (by rw [Call.ren_callee hv]; exact h3),
      Sim.weakErr rfl ⟨_, rfl⟩ h.out, (fun _ _ _ e => by cases e), fun _ => RetOk.err⟩
  · cases h1

theorem CallRel.noBec (h : CallRel saved ns tgt G r r') : NoBec r := fun g a s e => by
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

theorem closAt_ren (h : Rel p L ρ st G) (x : String) : closAt G (rn p ρ x) = closAt st x := by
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

theorem capWith_length (g : Param → Option String → Option String) :
    ∀ (ps : List Param) (ls : List (Option String)), (capWith g ps ls).length = ps.length
  | [], _ => rfl
  | _ :: ps, ls => by simp [capWith, capWith_length g ps ls.tail]

theorem capWith_get (g : Param → Option String → Option String) :
    ∀ (ps : List Param) (ls : List (Option String)) (j : Nat),
      (capWith g ps ls)[j]? = ps[j]?.map fun q => g q (ls[j]?.join)
  | [], _, _ => rfl
  | q :: ps, ls, 0 => by cases ls <;> simp [capWith]
  | q :: ps, ls, j + 1 => by
    rw [show capWith g (q :: ps) ls = _ :: capWith g ps ls.tail from rfl, List.getElem?_cons_succ,
      capWith_get g ps ls.tail j, List.getElem?_cons_succ]
    cases ls <;> simp

theorem capWith_mem {g : Param → Option String → Option String} {ps : List Param} {ls : List (Option String)} {z : String}
    (h : some z ∈ capWith g ps ls) : ∃ (j : Nat) (q : Param), ps[j]? = some q ∧ g q (ls[j]?.join) = some z := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  rw [capWith_get] at hj
  cases e : ps[j]? with
  | none => rw [e] at hj; cases hj
  | some q => rw [e] at hj; exact ⟨j, q, e, Option.some.inj hj⟩

theorem join_some {o : Option (Option α)} {a : α} (h : o.join = some a) : o = some (some a) := by
  cases o <;> simp_all

theorem capWith_get_some {g : Param → Option String → Option String} {ps : List Param}
    {ls : List (Option String)} {j : Nat} {t : Option String} (h : (capWith g ps ls)[j]? = some t) :
    ∃ q, ps[j]? = some q ∧ g q (ls[j]?.join) = t := by
  rw [capWith_get] at h
  cases e : ps[j]? with
  | none => rw [e] at h; cases h
  | some q => rw [e] at h; exact ⟨q, rfl, Option.some.inj h⟩

theorem capLoc_some {n : Nat} {q : Param} {l : Option String} {z : String} (h : capLoc n q l = some z) :
    q.conv = .inout ∧ (l = some z ∨ (l = none ∧ z = key n q.name)) := by
  unfold capLoc at h
  split at h
  · rename_i hq; cases h
    refine ⟨by simpa using hq, ?_⟩
    cases l <;> simp
  · cases h

theorem capNew_some {n : Nat} {q : Param} {l : Option String} {z : String} (h : capNew n q l = some z) : q.conv = .inout ∧ l = none ∧ z = key n q.name := by
  unfold capNew at h
  split at h
  · rename_i hq; cases h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hq
    exact ⟨hq.1, hq.2, rfl⟩
  · cases h

/-- Of a closure call's `inout` captures, those at the caller's locations. -/
def capOld (q : Param) (l : Option String) : Option String := if q.conv == .inout then l else none

theorem optNodup_inj : ∀ {l : List (Option α)} {i j : Nat} {a : α}, (l.filterMap id).Nodup →
    l[i]? = some (some a) → l[j]? = some (some a) → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | none :: l, 0, _, _, _, hi, _ => by simp at hi
  | none :: l, _ + 1, 0, _, _, _, hj => by simp at hj
  | none :: l, i + 1, j + 1, a, hn, hi, hj => by
    rw [List.filterMap_cons_none (f := id) rfl] at hn
    simp only [List.getElem?_cons_succ] at hi hj
    rw [optNodup_inj hn hi hj]
  | some b :: l, 0, 0, _, _, _, _ => rfl
  | some b :: l, 0, j + 1, a, hn, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    rw [List.filterMap_cons_some (f := id) rfl, List.nodup_cons] at hn
    simp only [List.getElem?_cons_succ] at hj
    exact (hn.1 (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hj, rfl⟩)).elim
  | some b :: l, i + 1, 0, a, hn, hi, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    rw [List.filterMap_cons_some (f := id) rfl, List.nodup_cons] at hn
    simp only [List.getElem?_cons_succ] at hi
    exact (hn.1 (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hi, rfl⟩)).elim
  | some b :: l, i + 1, j + 1, a, hn, hi, hj => by
    rw [List.filterMap_cons_some (f := id) rfl, List.nodup_cons] at hn
    simp only [List.getElem?_cons_succ] at hi hj
    rw [optNodup_inj hn.2 hi hj]

theorem optNodup_of : ∀ {l : List (Option α)},
    (∀ (i j : Nat) (a : α), l[i]? = some (some a) → l[j]? = some (some a) → i = j) → (l.filterMap id).Nodup
  | [], _ => List.nodup_nil
  | none :: l, h => by
    rw [List.filterMap_cons_none (f := id) rfl]
    exact optNodup_of fun i j a hi hj => by
      have := h (i + 1) (j + 1) a (by simpa using hi) (by simpa using hj); omega
  | some b :: l, h => by
    rw [List.filterMap_cons_some (f := id) rfl, List.nodup_cons]
    refine ⟨fun hm => ?_, optNodup_of fun i j a hi hj => by
      have := h (i + 1) (j + 1) a (by simpa using hi) (by simpa using hj); omega⟩
    obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 hm
    simp only [id] at e; subst e
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ho
    have := h 0 (j + 1) b (by simp) (by simpa using hj); omega

theorem All2.of_get {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, as.length = bs.length →
    (∀ (i : Nat) (a : α) (b : β), as[i]? = some a → bs[i]? = some b → R a b) → All2 R as bs
  | [], [], _, _ => trivial
  | a :: as, b :: bs, hl, h => ⟨h 0 a b (by simp) (by simp), All2.of_get (by simpa using hl)
      fun i a' b' h1 h2 => h (i + 1) a' b' (by simpa using h1) (by simpa using h2)⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- The capture locations `ls` recorded for a closure with captures `cv`: older locations, holding
the captures, distinct, with no entry and no variable's location. -/
structure LocsOk (p : Prog) (ρ : String → String) (G : St) (cv : List Value) (ls : List (Option String)) : Prop where
  loc : ∀ (j : Nat) (l : String), ls[j]? = some (some l) →
    Keyed l G.next ∧ G.ptrs[l]? = none ∧ G.env[l]? = cv[j]? ∧ ∀ y, p.nul y = false → l ≠ ρ y
  nodup : (ls.filterMap id).Nodup
  view : ∀ (j : Nat) (l : String), ls[j]? = some (some l) → G.views[l]? = none

theorem rel_clos {x g g' : String} {cv : List Value} {ls : List (Option String)} (h : Rel p L ρ st G) (hx : p.nul x = false) (hc : st.env[x]? = some (.clos g cv))
    (e : G.ptrs[ρ x]? = some (g', ls)) :
    g' = g ∧ ∀ (i : Nat) (l : String), ls[i]? = some (some l) → G.env[l]? = cv[i]? := by
  obtain ⟨cv', h1, h2⟩ := h.inv.sync x hx g' ls e
  rw [← rn_of (ρ := ρ) hx, ← h.env x, hc] at h1
  cases h1
  exact ⟨rfl, h2⟩

theorem locsOk {x g : String} {cv : List Value} (h : Rel p L ρ st G) (hx : p.nul x = false) (hc : st.env[x]? = some (.clos g cv)) :
    LocsOk p ρ G cv (ptrsAt G (ρ x)) := by
  unfold ptrsAt
  cases e : G.ptrs[ρ x]? with
  | none => exact ⟨fun j l hj => by simp at hj, List.nodup_nil, fun j l hj => by simp at hj⟩
  | some gl =>
    obtain ⟨g', ls⟩ := gl
    show LocsOk p ρ G cv ls
    have h2 := (rel_clos h hx hc e).2
    refine ⟨fun j l hj => ?_, h.inv.pnodup x g' ls hx e, fun j l hj => h.inv.pview x l hx (PtrAt.mem e hj)⟩
    have hpa := PtrAt.mem e hj
    obtain ⟨hk, hn⟩ := h.inv.pclean.ptrs _ _ hpa
    exact ⟨hk, hn, h2 j l hj, fun y hy => h.inv.pdisj x y l hx hy hpa⟩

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

theorem capAlloc_env {f : Fn} {cv : List Value} {ls : List (Option String)} :
    (capAlloc f cv ls G).env = YanCore.bindEnv (capB (capFresh G.next f cv.length ls) cv) G.env := by
  simp only [capAlloc, capB_eq]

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

theorem capFresh_mem {z : String} {n k : Nat} {f : Fn} {ls : List (Option String)} (h : some z ∈ capFresh n f k ls) : ∃ q ∈ f.params, z = key n q.name := by
  obtain ⟨j, q, hj, e⟩ := capWith_mem h
  exact ⟨q, List.mem_of_mem_take (List.mem_of_getElem? hj), (capNew_some e).2.2⟩

theorem capAlloc_keep {z : String} {f : Fn} {cv : List Value} {ls : List (Option String)} (hz : Keyed z G.next) : (capAlloc f cv ls G).env[z]? = G.env[z]? := by
  rw [capAlloc_env, bindEnv_keep]
  intro hm
  obtain ⟨q, -, e⟩ := capFresh_mem (capB_keys hm)
  exact hz.ne_key e

theorem Clean.capAlloc {f : Fn} {cv : List Value} {ls : List (Option String)} (h : Clean G) : Clean (capAlloc f cv ls G) := fun z hz => by
  rw [capAlloc_env] at hz
  rcases bindEnv_cases _ _ hz with hm | hm
  · obtain ⟨q, -, rfl⟩ := capFresh_mem (capB_keys hm)
    exact ⟨_, _, rfl, Nat.lt_succ_self _⟩
  · exact (h z hm).mono (Nat.le_succ _)

theorem PClean.capAlloc {f : Fn} {cv : List Value} {ls : List (Option String)} {m : Nat} (hc : PClean G G.next) (hm : G.next ≤ m) : PClean (capAlloc f cv ls G) m :=
  ⟨fun k hk => (hc.keys k hk).mono hm,
   fun k z hp => ⟨(hc.ptrs k z hp).1.mono (Nat.le_succ _), (hc.ptrs k z hp).2⟩⟩

theorem PClean.nokey' {n m : Nat} {y z : String} (hc : PClean G n) (hm : n ≤ m) : ¬PtrAt G (key m y) z := fun ⟨g, ls, e, _⟩ => by
  obtain ⟨m', w, e', hm'⟩ := hc.keys _ (by rw [e]; rfl); have := (key_inj e').1; omega

/-- A capture target of a closure call: an `inout` capture at the caller's location, or at one of
frame `n`. -/
theorem capTargets_some {n k j : Nat} {f : Fn} {ls : List (Option String)} {z : String} (h : (capTargets n f k ls)[j]? = some (some z)) :
    ∃ q, (f.params.take k)[j]? = some q ∧ q.conv = .inout ∧
      (ls[j]? = some (some z) ∨ (ls[j]?.join = none ∧ z = key n q.name)) := by
  unfold capTargets at h
  rw [capWith_get] at h
  cases e : (f.params.take k)[j]? with
  | none => rw [e] at h; cases h
  | some q =>
    rw [e] at h
    obtain ⟨hq, hl⟩ := capLoc_some (Option.some.inj h)
    refine ⟨q, rfl, hq, ?_⟩
    rcases hl with hl | hl
    · left; generalize ls[j]? = o at hl ⊢; cases o <;> simp_all
    · exact .inr hl

theorem capFresh_get {n k j : Nat} {f : Fn} {q : Param} {ls : List (Option String)} (h : (f.params.take k)[j]? = some q) (hq : q.conv = .inout) (hl : ls[j]?.join = none) :
    (capFresh n f k ls)[j]? = some (some (key n q.name)) := by
  unfold capFresh
  rw [capWith_get, h]
  simp [capNew, hq, hl]

theorem take_names {f : Fn} {k : Nat} (hfc : f.clean p = true) {i j : Nat} {q q' : Param} (hi : (f.params.take k)[i]? = some q)
    (hj : (f.params.take k)[j]? = some q') (e : q.name = q'.name) : i = j := by
  have hn : (f.params.map (·.name)).Nodup := by
    simp only [Fn.clean, Bool.and_eq_true, decide_eq_true_eq] at hfc; exact hfc.1.1.1.1.1.1.2
  rw [List.getElem?_take] at hi hj
  split at hi <;> split at hj <;> try cases hi
  all_goals try cases hj
  exact nodup_get_inj hn (a := q.name) (by simp [List.getElem?_map, hi]) (by simp [List.getElem?_map, hj, e])

theorem Call.clean_via {c : Call} (hc : c.clean p = true) (hv : c.viaVar = true) :
    c.args.all (Arg.clean p) = true ∧ (c.args.filterMap Arg.inoutVar?).Nodup ∧
      c.callee ∉ c.args.filterMap Arg.inoutVar? := by
  simp only [Call.clean, hv, ↓reduceIte, Bool.and_eq_true, exclusiveArgs, decide_eq_true_eq] at hc
  refine ⟨hc.1.1.1, hc.1.1.2.1, fun hm => ?_⟩
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 hm
  have := List.all_eq_true.1 hc.1.2 a ha
  simp [e] at this

theorem Call.clean_via_mv {c : Call} (hc : c.clean p = true) (hv : c.viaVar = true) :
    ∀ x ∈ c.args.flatMap Arg.writes, p.mv x = false := by
  simp only [Call.clean, hv, ↓reduceIte, Bool.and_eq_true] at hc
  exact fun x hx => by simpa using List.all_eq_true.1 hc.2 x hx

theorem clean_cleanRef : ∀ {args : List Arg}, args.all (Arg.clean p) = true → args.all (Arg.cleanRef p) = true
  | [], _ => rfl
  | a :: args, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    refine ⟨?_, clean_cleanRef h.2⟩
    cases a with
    | clos g caps =>
      simp only [Arg.clean, Arg.cleanRef, List.all_eq_true] at h ⊢
      intro c hc; simp [h.1 c hc]
    | _ => exact h.1

theorem mask_inout {x : String} {ps : List Param} {args : List Arg} (h : x ∈ (mask ps args).filterMap Arg.inoutVar?) :
    x ∈ args.filterMap Arg.inoutVar? := (mask_sub ps args).subset h

/-! ### Parameters a call through a closure passes by copy (#3134) -/

theorem viewMask_length : ∀ (ps : List Param) (ts : List (Option String)), (viewMask p ps ts).length = ts.length
  | [], ts => by cases ts <;> rfl
  | _ :: _, [] => rfl
  | _ :: ps, _ :: ts => by simp [viewMask, viewMask_length ps ts]

theorem viewMask_some : ∀ {ps : List Param} {ts : List (Option String)} {j : Nat} {k : String},
    (viewMask p ps ts)[j]? = some (some k) → ts[j]? = some (some k) ∧ ∀ q, ps[j]? = some q → q.viewIn p = false
  | [], ts, _, _, h => ⟨by cases ts <;> simpa [viewMask] using h, by simp⟩
  | _ :: _, [], _, _, h => by simp [viewMask] at h
  | q :: ps, t :: ts, 0, k, h => by
    simp only [viewMask, List.getElem?_cons_zero, Option.some.injEq] at h
    split at h
    · cases h
    · rename_i hv
      refine ⟨by simp [h], fun q' hq' => ?_⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq'
      subst hq'; simpa using hv
  | q :: ps, t :: ts, j + 1, k, h => by
    simp only [viewMask, List.getElem?_cons_succ] at h ⊢
    exact viewMask_some h

theorem viewMask_none : ∀ {ps : List Param} {ts : List (Option String)} {j : Nat} {q : Param},
    ps[j]? = some q → q.viewIn p = true → j < ts.length → (viewMask p ps ts)[j]? = some none
  | [], _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, hj => by simp at hj
  | q :: ps, t :: ts, 0, q', h, hv, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [viewMask, hv]
  | q :: ps, t :: ts, j + 1, q', h, hv, hj => by
    simp only [viewMask, List.getElem?_cons_succ] at h ⊢
    exact viewMask_none h hv (by simpa using hj)

theorem viewMask_keep : ∀ {ps : List Param} {ts : List (Option String)} {j : Nat},
    (∀ q, ps[j]? = some q → q.viewIn p = false) → (viewMask p ps ts)[j]? = ts[j]?
  | [], ts, _, _ => by cases ts <;> rfl
  | _ :: _, [], _, _ => rfl
  | q :: ps, t :: ts, 0, h => by simp [viewMask, h q rfl]
  | q :: ps, t :: ts, j + 1, h => by
    simp only [viewMask, List.getElem?_cons_succ]
    exact viewMask_keep fun q' hq' => h q' (by simpa using hq')

theorem viewMask_mem {ps : List Param} {ts : List (Option String)} {k : String} (h : some k ∈ viewMask p ps ts) :
    some k ∈ ts := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  exact List.mem_of_getElem? (viewMask_some hj).1

/-- A call through a closure passes a location only for a parameter it does not pass by copy. -/
theorem viewMask_zip {ps : List Param} {ts : List (Option String)} {q : Param} {k : String}
    (h : (q, some k) ∈ ps.zip (viewMask p ps ts)) : q.viewIn p = false := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_zip_eq_some] at hj
  exact (viewMask_some hj.2).2 q hj.1

theorem TgtOk.viewMask {f : Fn} {args : List Value} {T : List (Option String)} (h : TgtOk f args T G) :
    TgtOk f args (Ref.viewMask p f.params T) G := by
  have hl := (viewMask_length (p := p) f.params T)
  refine ⟨All2.of_get (by rw [hl]; exact h.conv.length) fun j q t hq ht hs => ?_,
    All2.of_get (by rw [hl]; exact h.val.length) fun j a t ha ht k hk => ?_,
    optNodup_of fun i j a hi hj => optNodup_inj h.nodup (viewMask_some hi).1 (viewMask_some hj).1,
    fun k hk => h.noent k (viewMask_mem hk), h.vclean, fun k hk => h.vnoent k (viewMask_mem hk)⟩
  · obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨t', ht', hr⟩ := All2.get h.conv hq
    rw [(viewMask_some ht).1] at ht'; cases ht'
    exact hr rfl
  · subst hk
    obtain ⟨t', ht', hr⟩ := All2.get h.val ha
    rw [(viewMask_some ht).1] at ht'; cases ht'
    exact hr k rfl

/-- A call through a closure: its targets are at locations that hold no view. -/
theorem tgtMv_clos (h : Inv p L ρ G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = true) {f : Fn}
    (hfc : f.clean p = true) (hx : p.nul c.callee = false) {cv : List Value} :
    ∀ k, some k ∈ viewMask p f.params (capTargets G.next f cv.length (ptrsAt G (ρ c.callee)) ++
      (mask (f.params.drop cv.length) c.args).map (fun a => a.inoutVar?.map ρ)) → p.mv k = false := by
  intro k hk
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hk
  obtain ⟨hj, hnv⟩ := viewMask_some hj
  by_cases hjl : j < (capTargets G.next f cv.length (ptrsAt G (ρ c.callee))).length
  · rw [List.getElem?_append_left hjl] at hj
    obtain ⟨q, hq, hio, hl | ⟨-, rfl⟩⟩ := capTargets_some hj
    · unfold ptrsAt at hl
      cases e : G.ptrs[ρ c.callee]? with
      | none => rw [e] at hl; simp at hl
      | some en => rw [e] at hl; exact (h.zmv _ en hx e).2 k (List.mem_of_getElem? (by simpa using hl))
    · rw [mv_key]
      have hq' : f.params[j]? = some q := by
        rw [List.getElem?_take] at hq; split at hq
        · exact hq
        · cases hq
      cases hm : p.mv q.name
      · rfl
      · have := Fn.clean_inoutMv hfc (List.mem_of_getElem? hq') hio hm
        rw [hnv q hq'] at this; cases this
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hjl)] at hj
    obtain ⟨a', ha', e⟩ := List.mem_map.1 (List.mem_of_getElem? hj)
    obtain ⟨⟨q, a⟩, hqa, rfl⟩ := List.mem_map.1 ha'
    rw [maskArg_inoutVar] at e
    split at e
    · obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 e
      have hxw : x ∈ c.args.flatMap Arg.writes :=
        List.mem_flatMap.2 ⟨a, (List.of_mem_zip hqa).2, by simp [Arg.writes, hx']⟩
      rw [h.mvk x (write_nnul (clean_cleanRef (Call.clean_via hc hv).1) hxw)]
      exact Call.clean_via_mv hc hv x hxw
    · simp at e

/-- The callee's `inout` locations for a call through a closure: the locations of the `inout`
captures, the caller's where the closure was passed on by reference, else the new frame's, then
the caller's locations of the arguments passed to `inout` parameters. -/
theorem tgtOk_clos {f : Fn} {cv vs : List Value} {ls : List (Option String)} (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = true)
    (hk : Kept p ρ G (fun x => c.noWrite x)) (hfc : f.clean p = true) (hL : LocsOk p ρ G cv ls)
    (hl : cv.length + c.args.length = f.params.length) (he : evalArgs p c.args st = .ok vs st) :
    TgtOk f (cv ++ vs) (capTargets G.next f cv.length ls ++
      (mask (f.params.drop cv.length) c.args).map fun a => a.inoutVar?.map ρ) (capAlloc f cv ls G) := by
  obtain ⟨hargs, hnd, -⟩ := Call.clean_via hc hv
  obtain ⟨-, hall⟩ := evalArgs_inv he
  have hdl : (f.params.drop cv.length).length = c.args.length := by simp; omega
  have hml := clean_cleanRef (mask_clean (f.params.drop cv.length) c.args hargs)
  have hmn := (mask_sub (f.params.drop cv.length) c.args).nodup hnd
  have htk : (f.params.take cv.length).length = cv.length := by simp; omega
  have htl : (capTargets G.next f cv.length ls).length = cv.length := by
    simp only [capTargets, capWith_length]; exact htk
  have hfl : (capFresh G.next f cv.length ls).length = cv.length := by
    simp only [capFresh, capWith_length]; exact htk
  have hfn : ((capFresh G.next f cv.length ls).filterMap id).Nodup := optNodup_of fun i j a hi hj => by
    unfold capFresh at hi hj
    obtain ⟨q, ei, hi'⟩ := capWith_get_some hi
    obtain ⟨q', ej, hj'⟩ := capWith_get_some hj
    exact take_names hfc ei ej (key_inj (((capNew_some hi').2.2).symm.trans (capNew_some hj').2.2)).2
  have hcn : ((capTargets G.next f cv.length ls).filterMap id).Nodup := optNodup_of fun i j a hi hj => by
    obtain ⟨q, hq, -, hi'⟩ := capTargets_some hi
    obtain ⟨q', hq', -, hj'⟩ := capTargets_some hj
    rcases hi' with hi' | ⟨-, rfl⟩ <;> rcases hj' with hj' | ⟨-, hj'⟩
    · exact optNodup_inj hL.nodup hi' hj'
    · exact ((hL.loc i _ hi').1.ne_key hj').elim
    · exact ((hL.loc j _ hj').1.ne_key rfl).elim
    · exact take_names hfc hq hq' (key_inj hj').2
  refine ⟨?_, ?_, ?_, ?_, fun k hk => (h.inv.vclean k hk).mono (by show G.next ≤ G.next + 1 + 1; omega), ?_⟩
  · have hc1 : All2 (fun (q : Param) (t : Option String) => t.isSome → q.conv = .inout) (f.params.take cv.length)
        (capTargets G.next f cv.length ls) := All2.of_get (htk.trans htl.symm) fun i q t hq ht hs => by
      cases t with
      | none => cases hs
      | some z =>
        obtain ⟨q', hq', hio, -⟩ := capTargets_some ht
        rw [hq] at hq'; cases hq'; exact hio
    have := All2.append hc1 (mask_conv (ρ := ρ) _ _ hdl)
    rwa [List.take_append_drop] at this
  · refine All2.append (All2.of_get htl.symm fun i a t hi ht z hz => ?_) ?_
    · subst hz
      obtain ⟨q, hq, hio, hi' | ⟨hn, rfl⟩⟩ := capTargets_some ht
      · obtain ⟨hk, -, hv, -⟩ := hL.loc i z hi'
        exact ⟨hk.mono (Nat.le_succ _), by rw [capAlloc_keep hk, hv, hi]⟩
      · refine ⟨⟨_, _, rfl, Nat.lt_succ_self _⟩, ?_⟩
        obtain ⟨t, ht', hg⟩ := All2.get (capB_get (ts := capFresh G.next f cv.length ls) (cv := cv) G.env hfn hfl) hi
        rw [capFresh_get hq hio hn] at ht'; cases ht'
        rw [capAlloc_env]; exact hg _ rfl
    · refine All2.imp (fun v t ht z hz => ?_) (tgt_val hp h (mask_val hall hdl) hml)
      obtain ⟨hk, hv⟩ := ht z hz
      exact ⟨hk.mono (Nat.le_succ _), by rw [capAlloc_keep hk]; exact hv⟩
  · rw [List.filterMap_append, List.nodup_append]
    refine ⟨hcn, nodup_filterMap_map h.inv _ hml hmn, fun a ha b hb e => ?_⟩
    subst e
    obtain ⟨t, ht, e1⟩ := List.mem_filterMap.1 ha
    simp only [id] at e1; subst e1
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
    obtain ⟨t', ht', e2⟩ := List.mem_filterMap.1 hb
    simp only [id] at e2; subst e2
    obtain ⟨x, hx, e3⟩ := mem_tgt ht'
    have hxn := inoutVar_clean hml hx
    obtain ⟨q, -, -, hi' | ⟨-, e4⟩⟩ := capTargets_some hi
    · exact (hL.loc i _ hi').2.2.2 x hxn e3.symm
    · exact (h.inv.range x hxn).ne_key (e3.trans e4)
  · intro z hz
    show G.ptrs[z]? = none
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      obtain ⟨q, -, -, hi' | ⟨-, rfl⟩⟩ := capTargets_some hi
      · exact (hL.loc i z hi').2.1
      · exact h.inv.pclean.none _
    · obtain ⟨x, hx, rfl⟩ := mem_tgt hz
      exact hk.none (inoutVar_clean hml hx) (noWrite_inout (mask_inout hx))
  · intro z hz
    show G.views[z]? = none
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      obtain ⟨q, -, -, hi' | ⟨-, rfl⟩⟩ := capTargets_some hi
      · exact hL.view i z hi'
      · cases e : G.views[key G.next q.name]?
        · rfl
        · exact ((h.inv.vclean _ (by rw [e]; rfl)).ne_key rfl).elim
    · obtain ⟨x, hx, rfl⟩ := mem_tgt hz
      exact hk.vnone (inoutVar_clean hml hx) (noWrite_inout (mask_inout hx))

theorem Step.weaken {t t' : List (Option String)} (hs : Step t G G') (ht : ∀ z, some z ∈ t → some z ∈ t') : Step t' G G' :=
  { hs with keep := fun z hz hn hp => hs.keep z hz (fun hm => hn (ht z hm)) hp,
             wkeep := fun z hz hn hp => hs.wkeep z hz (fun hm => hn (ht z hm)) hp }

/-- A caller's location the closure call may not change is no target of the frame it allocates. -/
theorem capTargets_nmem {f : Fn} {ls ta : List (Option String)} (hz : Keyed z G.next)
    (ht : some z ∉ capWith capOld (f.params.take n) ls ++ ta) : some z ∉ capTargets G.next f n ls ++ ta :=
  fun hm => by
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
      obtain ⟨q, hq, hio, hl | ⟨-, rfl⟩⟩ := capTargets_some hj
      · refine ht (List.mem_append_left _ (List.mem_iff_getElem?.2 ⟨j, ?_⟩))
        rw [capWith_get, hq]; simp [capOld, hio, hl]
      · exact hz.ne_key rfl
    · exact ht (List.mem_append_right _ hm)

/-- A call through a closure, from the caller's store: it may change the `inout` captures at the
caller's locations and the `inout` arguments. -/
theorem step_alloc {f : Fn} {cv : List Value} {ls ta : List (Option String)} (hc : PClean G G.next)
    (h : Step (capTargets G.next f cv.length ls ++ ta) (capAlloc f cv ls G) G') :
    Step (capWith capOld (f.params.take cv.length) ls ++ ta) G G' where
  next := Nat.le_trans (Nat.le_succ _) h.next
  grow z hz := h.grow z (by rw [capAlloc_env]; exact bindEnv_isSome _ _ hz)
  keep z hz ht _ := by
    rw [h.keep z (hz.mono (Nat.le_succ _)) (capTargets_nmem hz ht) fun y => PClean.nokey' (G := G) hc (Nat.le_succ _),
      capAlloc_keep hz]
  clean := h.clean
  pclean := h.pclean
  pkeep k hk := h.pkeep k (hk.mono (Nat.le_succ _))
  wkeep z hz ht _ :=
    h.wkeep z (hz.mono (Nat.le_succ _)) (capTargets_nmem hz ht) fun y => PClean.nokey' (G := G) hc (Nat.le_succ _)

theorem inoutOuts_eq (f : Fn) (outs : List (Option Value)) : inoutOuts f outs = ioO f.params outs := rfl

theorem capOuts_eq (n : Nat) : ∀ {ps : List Param} {ls : List (Option String)} {os : List (Option Value)},
    OutsOk os (capWith (capLoc n) ps ls) G → capOuts (capWith (capLoc n) ps ls) G = ioO ps os
  | [], _, [], _ => rfl
  | q :: ps, ls, o :: os, ⟨h1, h2⟩ => by
    simp only [capWith, capOuts, ioO, List.map_cons, List.zip_cons_cons] at h2 ⊢
    rw [List.cons.injEq]
    refine ⟨?_, capOuts_eq n h2⟩
    unfold capLoc at h1 ⊢
    cases hq : q.conv == .inout
    · simp [hq]
    · simp only [hq, ↓reduceIte] at h1 ⊢
      obtain ⟨w, rfl, hw⟩ := h1 _ rfl
      simp [hw]
  | [], _, _ :: _, h | _ :: _, _, [], h => h.elim

theorem capOuts_get (tc : List (Option String)) (G : St) (i : Nat) :
    (capOuts tc G)[i]? = tc[i]?.map (·.bind fun t => G.env[t]?) := by simp [capOuts]

theorem mergeOuts_get : ∀ (vs : List Value) (os : List (Option Value)) (i : Nat),
    (mergeOuts vs os)[i]? = vs[i]?.map fun v => ((os[i]?).join).getD v
  | [], _, _ => by simp [mergeOuts]
  | v :: vs, [], i => by cases i <;> simp [mergeOuts]
  | v :: vs, o :: os, 0 => by simp [mergeOuts]
  | v :: vs, o :: os, i + 1 => by simp [mergeOuts, mergeOuts_get vs os i]

theorem updateCaps_clos {x g : String} {vs : List Value} {outs : List (Option Value)} (h : st.env[x]? = some (.clos g vs)) :
    updateCaps x g outs st = .ok () { st with env := st.env.insert x (.clos g (mergeOuts vs outs)) } := by
  simp [updateCaps, h, setVar]

theorem updateCaps_rel (hp : Good p) (h : Rel p L ρ s G) (x g : String) (outs : List (Option Value))
    (hn : p.nul x = false → G.ptrs[ρ x]? = none) :
    ∃ s' G', updateCaps x g outs s = .ok () s' ∧ updateCaps (rn p ρ x) g outs G = .ok () G' ∧
      Rel p L ρ s' G' ∧ Mono p ρ G G' := by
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
      · cases hx : p.nul x
        · rw [rn_of hx]
          exact ⟨{ s with env := s.env.insert x (.clos f' (mergeOuts vs outs)) },
            { G with env := G.env.insert (ρ x) (.clos f' (mergeOuts vs outs)) },
            by simp [hfg, setVar], by simp [hfg, setVar],
            h.insert hp hx _ (h.inv.vnone_clos hx (by rw [← rn_of (ρ := ρ) hx, ← h.env x, hv]))
              (SyncAt.of_none (hn hx)),
            Mono.insert h.inv hx⟩
        · rw [h.nonul x hx] at hv; cases hv
    | _ => exact ⟨s, G, rfl, rfl, h, Mono.refl⟩

theorem Step.monoEx {ex ts : List (Option String)} {x : String} {v : Value} (h : Inv p L ρ G) (hs : Step (ex ++ ts) G G') (hx : p.nul x = false)
    (hex : ∀ z, some z ∈ ex → PtrAt G (ρ x) z)
    (hts : ∀ z, some z ∈ ts → ∃ y, p.nul y = false ∧ z = ρ y) :
    Mono p ρ G { G' with env := G'.env.insert (ρ x) v } where
  next := hs.next
  grow z hz := by
    have := hs.grow z hz
    show ((G'.env.insert (ρ x) v)[z]?).isSome
    rw [getElem?_insert_env]; split <;> simp_all
  keep z hz hr := by
    show (G'.env.insert (ρ x) v)[z]? = _
    rw [getElem?_insert_env, if_neg (fun e => (hr x hx).1 e.symm)]
    exact hs.keep z hz (fun hm => by
      rcases List.mem_append.1 hm with hm | hm
      · exact (hr x hx).2 (hex z hm)
      · obtain ⟨y, hy, rfl⟩ := hts z hm; exact (hr y hy).1 rfl) (fun _ => h.pclean.nokey)
  pkeep k hk := hs.pkeep k hk
  prho y hy := hs.pkeep _ (h.range y hy)
  wkeep z hz hr := hs.wkeep z hz (fun hm => by
      rcases List.mem_append.1 hm with hm | hm
      · exact (hr x hx).2 (hex z hm)
      · obtain ⟨y, hy, rfl⟩ := hts z hm; exact (hr y hy).1 rfl) (fun _ => h.pclean.nokey)

theorem Step.invEx {ex ts : List (Option String)} {x : String} {v : Value} (h : Inv p L ρ G) (hs : Step (ex ++ ts) G G') (hx : p.nul x = false)
    (hv : VCall G G') (hxv : FreeV p L ρ G x)
    (hex : ∀ z, some z ∈ ex → PtrAt G (ρ x) z)
    (hts : ∀ z, some z ∈ ts → ∃ y, p.nul y = false ∧ z = ρ y ∧ Free p L ρ G y)
    (hsx : SyncAt { G' with env := G'.env.insert (ρ x) v } (ρ x)) :
    Inv p L ρ { G' with env := G'.env.insert (ρ x) v } := by
  have hm := hs.monoEx (v := v) h hx hex fun z hz => let ⟨y, hy, e, _⟩ := hts z hz; ⟨y, hy, e⟩
  have hkeep : ∀ z, Keyed z G.next → ¬PtrAt G (ρ x) z →
      (∀ y, p.nul y = false → z = ρ y → Free p L ρ G y → False) → G'.env[z]? = G.env[z]? :=
    fun z hz hn1 hn2 => hs.keep z hz (fun hm' => by
      rcases List.mem_append.1 hm' with hm' | hm'
      · exact hn1 (hex z hm')
      · obtain ⟨y, hy, e, he⟩ := hts z hm'; exact hn2 y hy e he) (fun _ => h.pclean.nokey)
  have hwk : ∀ z, Keyed z G.next → ¬PtrAt G (ρ x) z →
      (∀ y, p.nul y = false → z = ρ y → Free p L ρ G y → False) → G'.ver z = G.ver z :=
    fun z hz hn1 hn2 => hs.wkeep z hz (fun hm' => by
      rcases List.mem_append.1 hm' with hm' | hm'
      · exact hn1 (hex z hm')
      · obtain ⟨y, hy, e, he⟩ := hts z hm'; exact hn2 y hy e he) (fun _ => h.pclean.nokey)
  have hp : ∀ y z, p.nul y = false → PtrAt { G' with env := G'.env.insert (ρ x) v } (ρ y) z →
      PtrAt G (ρ y) z := fun y z hy hp => hp.of_eq (hm.prho y hy).symm
  refine ⟨fun y hy => (h.range y hy).mono hs.next, h.inj, hs.clean.insert ((h.range x hx).mono hs.next),
    ⟨hs.pclean.keys, hs.pclean.ptrs⟩, fun y hy g ls hl => ?_,
    fun y y' z hy hy' h1 => h.pdisj y y' z hy hy' (hp y z hy h1),
    fun y y' z hy hy' h1 h2 => h.pinj y y' z hy hy' (hp y z hy h1) (hp y' z hy' h2),
    fun y g ls hy e => h.pnodup y g ls hy (by rw [← hm.prho y hy]; exact e),
    fun k hk => ?_, fun y hy hy' => ?_, fun y hy hl e he => ?_, fun y e hy he hF => ?_, fun y e hy hl he => ?_,
    fun y e hy he => (h.vsrc y e hy (by rw [← hv.keep (h.range y hy)]; exact he)).imp id hm.foreign,
    fun y z hy hz => by
      have hz' := hp y z hy hz
      show G'.views[z]? = none
      rw [hv.keep (h.pclean.ptrs _ _ hz').1]; exact h.pview y z hy hz',
    h.mvk, fun y e hy he => h.zmv y e hy (by rw [← hm.prho y hy]; exact he),
    fun y e hy he => h.vnself y e hy (by rw [← hv.keep (h.range y hy)]; exact he)⟩
  · by_cases e : y = x
    · subst e; exact hsx g ls hl
    rw [hm.prho y hy] at hl
    obtain ⟨cv, h1, h2⟩ := h.sync y hy g ls hl
    refine ⟨cv, ?_, fun i l hi => ?_⟩
    · show (G'.env.insert (ρ x) v)[ρ y]? = _
      rw [getElem?_insert_env, if_neg (fun e' => e (h.inj y x hy hx e'.symm)),
        hkeep _ (h.range y hy) (fun hpx => h.pdisj x y (ρ y) hx hy hpx rfl) fun y' hy' e' he => by
          have := h.inj y y' hy hy' e'; subst this; rw [he.1] at hl; cases hl]
      exact h1
    · have hpa := PtrAt.mem hl hi
      show (G'.env.insert (ρ x) v)[l]? = _
      rw [getElem?_insert_env, if_neg (fun e' => h.pdisj y x l hy hx hpa e'.symm),
        hkeep _ (h.pclean.ptrs _ _ hpa).1 (fun hpx => e (h.pinj y x l hy hx hpa hpx))
          fun y' hy' e' _ => h.pdisj y y' l hy hy' hpa e']
      exact h2 i l hi
  · change (G'.views[k]?).isSome = true at hk
    by_cases e : G'.views[k]? = G.views[k]?
    · exact (h.vclean k (by rw [← e]; exact hk)).mono hs.next
    · rcases hv.2 k e with h' | h'
      · exact h'.elim
      · exact h'.2
  · change (G'.views[ρ y]?).isSome = true at hy'
    rw [hv.keep (h.range y hy)] at hy'
    obtain ⟨s, h1⟩ := h.vstr y hy hy'
    refine ⟨s, ?_⟩
    show ((G'.env.insert (ρ x) v)[ρ y]?).bind Value.strItem = _
    rw [getElem?_insert_env, if_neg (fun e' => by rw [← e', hxv.1] at hy'; cases hy'),
      hkeep _ (h.range y hy) (fun hpx => h.pdisj x y (ρ y) hx hy hpx rfl)
        fun x' hx' ex hf => by rw [ex, hf.2.1] at hy'; cases hy']
    exact h1
  · change G'.views[ρ y]? = some e at he
    rw [hv.keep (h.range y hy)] at he
    obtain ⟨s, h1, h2, h3, h4⟩ := h.vsync y hy hl e he
    refine ⟨s, ?_, h2, h3, ?_⟩
    · show (G'.env.insert (ρ x) v)[e.1]? = _
      rw [getElem?_insert_env, if_neg (fun e' => hxv.2 y e hy hl he e'.symm)]
      rcases h.vsrc y e hy he with ⟨y', hy', e1⟩ | hF
      · rw [e1, hkeep _ (h.range y' hy') (fun hpx => h.pdisj x y' (ρ y') hx hy' hpx rfl)
          fun x' hx' ex hf => hf.2.2 y e hy hl he (by rw [e1, ex]), ← e1]
        exact h1
      · rw [hkeep _ hF.1 (hF.2 x hx).2 fun x' hx' ex _ => hF.ne hx' ex]; exact h1
    · show ((G'.env.insert (ρ x) v)[ρ y]?).bind Value.strItem = _
      rw [getElem?_insert_env, if_neg (fun e' => by rw [← e', hxv.1] at he; cases he),
        hkeep _ (h.range y hy) (fun hpx => h.pdisj x y (ρ y) hx hy hpx rfl)
          fun x' hx' ex hf => by rw [ex, hf.2.1] at he; cases he]
      exact h4
  · intro e' he'
    change G'.views[ρ y]? = some e at he
    change G'.views[ρ y]? = some e' at he'
    rw [hv.keep (h.range y hy)] at he he'
    rw [he] at he'; cases he'
    rcases h.vsrc y e hy he with ⟨y', hy', e1⟩ | hF0
    · exact absurd e1 (hF.ne hy')
    obtain ⟨s, h1, h2, h3, h4⟩ := h.vfor y e hy he hF0 e he
    refine ⟨s, ?_, h2, h3, ?_⟩
    · show (G'.env.insert (ρ x) v)[e.1]? = _
      rw [getElem?_insert_env, if_neg (fun e' => hF0.ne hx e'.symm),
        hkeep _ hF0.1 (hF0.2 x hx).2 fun x' hx' ex _ => hF0.ne hx' ex]; exact h1
    · show ((G'.env.insert (ρ x) v)[ρ y]?).bind Value.strItem = _
      rw [getElem?_insert_env, if_neg (fun e' => by rw [← e', hxv.1] at he; cases he),
        hkeep _ (h.range y hy) (fun hpx => h.pdisj x y (ρ y) hx hy hpx rfl)
          fun x' hx' ex hf => by rw [ex, hf.2.1] at he; cases he]
      exact h4
  · change G'.views[ρ y]? = some e at he
    rw [hv.keep (h.range y hy)] at he
    have hl0 := h.vlive y e hy hl he
    show G'.ver e.1 < G'.ver (ρ y)
    rw [hwk _ (h.range y hy) (fun hpx => h.pdisj x y (ρ y) hx hy hpx rfl)
      fun x' hx' ex hf => by rw [ex, hf.2.1] at he; cases he]
    rcases h.vsrc y e hy he with ⟨y', hy', e1⟩ | hF
    · rw [e1, hwk _ (h.range y' hy') (fun hpx => h.pdisj x y' (ρ y') hx hy' hpx rfl)
        fun x' hx' ex hf => hf.2.2 y e hy hl he (by rw [e1, ex]), ← e1]
      exact hl0
    · rw [hwk _ hF.1 (hF.2 x hx).2 fun x' hx' ex _ => hF.ne hx' ex]; exact hl0

/-- The write-back of a call through the closure in `x`, whose capture locations `ex` it may
change, and the update of the closure in `x`. -/
theorem wb_upd {x : String} {ex : List (Option String)} {outs : List (Option Value)} (hp : Good p) (h : Rel p L ρ st G) {args : List Arg}
    (hnn : ∀ x ∈ args.filterMap Arg.inoutVar?, p.nul x = false)
    (hnd : (args.filterMap Arg.inoutVar?).Nodup) (hx : p.nul x = false) (hxa : x ∉ args.filterMap Arg.inoutVar?)
    (hstep : Step (ex ++ args.map fun a => a.inoutVar?.map ρ) G G')
    (hex : ∀ z, some z ∈ ex → PtrAt G (ρ x) z)
    (hk : ∀ x ∈ args.filterMap Arg.inoutVar?, Free p L ρ G x) (hv : VCall G G') (hxv : FreeV p L ρ G x)
    (hw : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w) args outs)
    (s : St) (hs : s.env = st.env) (ho : s.out = G'.out) (v : Value)
    (hsx : SyncAt { G' with env := G'.env.insert (ρ x) v } (ρ x)) :
    Rel p L ρ { s with env := ((args.zip outs).foldl wbStep s.env).insert x v }
      { G' with env := G'.env.insert (ρ x) v } ∧ Mono p ρ G { G' with env := G'.env.insert (ρ x) v } := by
  have hget := wb_get (fun x => G'.env[ρ x]?) args outs s.env hw hnd
  have hnt : ∀ y, p.nul y = false → y ∉ args.filterMap Arg.inoutVar? →
      some (ρ y) ∉ args.map fun a => a.inoutVar?.map ρ := fun y hy hn hm => by
    obtain ⟨x, hx, e⟩ := mem_tgt hm
    exact hn (by rw [h.inv.inj y x hy (hnn x hx) e.symm]; exact hx)
  have hm := hstep.monoEx (v := v) h.inv hx hex fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_tgt hz; exact ⟨x, hnn x hx, rfl⟩
  have hi := hstep.invEx h.inv hx hv hxv hex (fun z hz => by
    obtain ⟨x, hx, rfl⟩ := mem_tgt hz; exact ⟨x, hnn x hx, rfl, hk x hx⟩) hsx
  refine ⟨⟨ho, fun y => ?_, fun y hy => ?_, hi⟩, hm⟩
  · show ((((args.zip outs).foldl wbStep s.env).insert x v))[y]? = (G'.env.insert (ρ x) v)[rn p ρ y]?
    rw [getElem?_insert_env]
    by_cases e : x = y
    · subst e; rw [if_pos rfl, rn_of hx, getElem?_insert_env, if_pos rfl]
    rw [if_neg e, hget y]
    cases hn : p.nul y
    · rw [rn_of hn, getElem?_insert_env, if_neg (fun e' => e (h.inv.inj x y hx hn e'))]
      split
      · rfl
      · rename_i hy
        rw [hs, h.env y, rn_of hn]
        refine (hstep.keep _ (h.inv.range y hn) (fun hm' => ?_) fun _ => h.inv.pclean.nokey).symm
        rcases List.mem_append.1 hm' with hm' | hm'
        · exact h.inv.pdisj x y (ρ y) hx hn (hex _ hm') rfl
        · exact hnt y hn hy hm'
    · have hy : y ∉ args.filterMap Arg.inoutVar? := fun hm' => by rw [hnn y hm'] at hn; cases hn
      rw [if_neg hy, rn_nul hn, getElem?_insert_env, if_neg (h.inv.ne_nul hp hx hn), hstep.clean.nul hp hn,
        hs, h.nonul y hn]
  · show ((((args.zip outs).foldl wbStep s.env).insert x v))[y]? = none
    have hxy : x ≠ y := fun e => by subst e; rw [hx] at hy; cases hy
    have : y ∉ args.filterMap Arg.inoutVar? := fun hm => by rw [hnn y hm] at hy; cases hy
    rw [getElem?_insert_env, if_neg hxy, hget y, if_neg this, hs]; exact h.nonul y hy

/-- After a call through a closure: the write-back of the `inout` arguments and the update of the
closure's captures keep the caller's frame related. -/
theorem clos_end {f : Fn} {g : String} {cv : List Value} {outs : List (Option Value)} (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = true)
    (hk : Kept p ρ G (fun x => c.noWrite x)) (hq : VKept p ρ G (QLive N fun y => c.noWrite y))
    (hLN : ∀ w, L w → w ∈ N) (hx : p.nul c.callee = false)
    (hcl : st.env[c.callee]? = some (.clos g cv))
    (hl : cv.length + c.args.length = f.params.length)
    (hstep : Step (capTargets G.next f cv.length (ptrsAt G (ρ c.callee)) ++
      (mask (f.params.drop cv.length) c.args).map fun a => a.inoutVar?.map ρ)
      (capAlloc f cv (ptrsAt G (ρ c.callee)) G) G')
    (hout : OutsOk outs (capTargets G.next f cv.length (ptrsAt G (ρ c.callee)) ++
      (mask (f.params.drop cv.length) c.args).map fun a => a.inoutVar?.map ρ) G')
    (hvc : VCall G G') (s : St) (hs : s.env = st.env) (ho : s.out = G'.out) :
    ∃ s1 s' G'', writeBack c.args ((ioO f.params outs).drop cv.length) s = .ok () s1 ∧
      updateCaps c.callee g ((ioO f.params outs).take cv.length) s1 = .ok () s' ∧
      updateCaps (ρ c.callee) g (capOuts (capTargets G.next f cv.length (ptrsAt G (ρ c.callee))) G') G' =
        .ok () G'' ∧ Rel p L ρ s' G'' ∧ Mono p ρ G G'' := by
  obtain ⟨hargs, hnd, hxa⟩ := Call.clean_via hc hv
  have hdl : (f.params.drop cv.length).length = c.args.length := by simp; omega
  have htk : (f.params.take cv.length).length = cv.length := by simp; omega
  have htl : (capTargets G.next f cv.length (ptrsAt G (ρ c.callee))).length = cv.length := by
    simp only [capTargets, capWith_length]; exact htk
  obtain ⟨ho1, ho2⟩ := All2.split hout
  rw [htl] at ho1 ho2
  have hml := mask_clean (f.params.drop cv.length) c.args hargs
  have hmlR := clean_cleanRef hml
  have hmn := (mask_sub (f.params.drop cv.length) c.args).nodup hnd
  have hnn : ∀ y ∈ (mask (f.params.drop cv.length) c.args).filterMap Arg.inoutVar?, p.nul y = false :=
    fun y hy => inoutVar_clean hmlR hy
  have hk' : ∀ y ∈ (mask (f.params.drop cv.length) c.args).filterMap Arg.inoutVar?, Free p L ρ G y :=
    fun y hy => hk.freeLive hq (hnn y hy) (noWrite_inout (mask_inout hy)) (noWrite_inout (mask_inout hy)) hLN
  have hxm : c.callee ∉ (mask (f.params.drop cv.length) c.args).filterMap Arg.inoutVar? :=
    fun hm => hxa (mask_inout hm)
  have hw : All2 (fun a o => ∀ x, a.inoutVar? = some x → ∃ w, o = some w ∧ G'.env[ρ x]? = some w)
      (mask (f.params.drop cv.length) c.args) (ioO (f.params.drop cv.length) (outs.drop cv.length)) :=
    All2.imp (fun a o hh x hx => hh (ρ x) (by simp [hx])) (outs_wb (outs_io ho2 (mask_conv (ρ := ρ) _ _ hdl)))
  have hcap : capOuts (capTargets G.next f cv.length (ptrsAt G (ρ c.callee))) G' =
      (ioO f.params outs).take cv.length := by
    rw [ioO_take]; exact capOuts_eq _ ho1
  have hwb : writeBack c.args ((ioO f.params outs).drop cv.length) s =
      .ok () { s with env := ((mask (f.params.drop cv.length) c.args).zip
        (ioO (f.params.drop cv.length) (outs.drop cv.length))).foldl wbStep s.env } := by
    rw [writeBack_eq _ _ _ hargs, ioO_drop, foldl_mask]
  have hstep' := step_alloc h.inv.pclean hstep
  have hL := locsOk h hx hcl
  cases e : G.ptrs[ρ c.callee]? with
  | none =>
    have hls : ptrsAt G (ρ c.callee) = [] := by simp [ptrsAt, e]
    rw [hls] at hstep'
    have hst := hstep'.weaken fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨j, q, -, e'⟩ := capWith_mem hz; simp [capOld] at e'
      · exact hz
    obtain ⟨hrel, hm⟩ := wb_rel hp h hnn hmn hst hk' hvc hw s hs ho
    obtain ⟨s', G'', e1, e2, hrel', hm'⟩ := updateCaps_rel hp hrel c.callee g ((ioO f.params outs).take cv.length)
      fun _ => by rw [hm.prho _ hx]; exact e
    rw [rn_of hx] at e2
    exact ⟨_, s', G'', hwb, e1, by rw [hcap]; exact e2, hrel', hm.trans hm'⟩
  | some gl =>
    obtain ⟨g0, ls⟩ := gl
    have hls : ptrsAt G (ρ c.callee) = ls := by simp [ptrsAt, e]
    rw [hls] at hstep' hL hcap ho1 ⊢
    obtain ⟨rfl, -⟩ := rel_clos h hx hcl e
    have hex : ∀ z, some z ∈ capWith capOld (f.params.take cv.length) ls → PtrAt G (ρ c.callee) z := fun z hz => by
      obtain ⟨j, q, -, e'⟩ := capWith_mem hz
      unfold capOld at e'; split at e' <;> try cases e'
      exact PtrAt.mem e (join_some e')
    have hG1 : G.env[ρ c.callee]? = some (.clos g0 cv) := by rw [← rn_of (ρ := ρ) hx, ← h.env, hcl]
    have hG' : G'.env[ρ c.callee]? = some (.clos g0 cv) := by
      rw [hstep'.keep _ (h.inv.range _ hx) (fun hm => ?_) fun _ => h.inv.pclean.nokey, hG1]
      rcases List.mem_append.1 hm with hm | hm
      · exact h.inv.pdisj _ _ _ hx hx (hex _ hm) rfl
      · obtain ⟨y, hy, e'⟩ := mem_tgt hm
        exact hxm (by rw [← h.inv.inj y c.callee (hnn y hy) hx e']; exact hy)
    have hs1 : ((((mask (f.params.drop cv.length) c.args).zip
        (ioO (f.params.drop cv.length) (outs.drop cv.length))).foldl wbStep s.env))[c.callee]? =
          some (.clos g0 cv) := by
      rw [wb_get (fun x => G'.env[ρ x]?) _ _ s.env hw hmn, if_neg hxm, hs, hcl]
    have hsx : SyncAt { G' with env := G'.env.insert (ρ c.callee) (.clos g0 (mergeOuts cv (capOuts (capTargets G.next f cv.length ls) G'))) } (ρ c.callee) := by
      intro g' ls' hg
      have hg' : G.ptrs[ρ c.callee]? = some (g', ls') := by
        rw [← hstep'.pkeep _ (h.inv.range _ hx)]; exact hg
      rw [e] at hg'; cases hg'
      refine ⟨_, by show (G'.env.insert _ _)[_]? = _; rw [getElem?_insert_env, if_pos rfl], fun i l hi => ?_⟩
      obtain ⟨hlk, -, hlv, hlr⟩ := hL.loc i l hi
      show (G'.env.insert _ _)[l]? = _
      rw [getElem?_insert_env, if_neg (fun e' => hlr _ hx e'.symm), mergeOuts_get, capOuts_get]
      by_cases hik : ∃ q, (f.params.take cv.length)[i]? = some q ∧ q.conv = .inout
      · obtain ⟨q, hq, hio⟩ := hik
        have ht : (capTargets G.next f cv.length ls)[i]? = some (some l) := by
          unfold capTargets; rw [capWith_get, hq]; simp [capLoc, hio, hi]
        obtain ⟨o, -, ho⟩ := All2.get_right ho1 ht
        obtain ⟨w, rfl, hw⟩ := ho l rfl
        have hi' : i < cv.length := by
          have := (List.getElem?_eq_some_iff.1 hq).1; omega
        obtain ⟨v, hv⟩ : ∃ v, cv[i]? = some v := ⟨_, List.getElem?_eq_getElem hi'⟩
        rw [ht, hv, hw]; simp [hw]
      · have hkeep : G'.env[l]? = G.env[l]? := by
          refine hstep'.keep l hlk (fun hm => ?_) fun _ => h.inv.pclean.nokey
          rcases List.mem_append.1 hm with hm | hm
          · obtain ⟨j, q, hq, e'⟩ := capWith_mem hm
            unfold capOld at e'
            split at e'
            · rename_i hio
              have hj : ls[j]? = some (some l) := join_some e'
              rw [optNodup_inj hL.nodup hj hi] at hq
              exact hik ⟨q, hq, by simpa using hio⟩
            · cases e'
          · obtain ⟨y, hy, e'⟩ := mem_tgt hm
            exact hlr y (hnn y hy) e'.symm
        rw [hkeep, hlv]
        cases hci : cv[i]? with
        | none => rfl
        | some v =>
          have hi' : i < cv.length := (List.getElem?_eq_some_iff.1 hci).1
          have hq : ∃ q, (f.params.take cv.length)[i]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨q, hq⟩ := hq
          have hio : (q.conv == .inout) = false := by
            cases h' : q.conv == .inout
            · rfl
            · exact (hik ⟨q, hq, by simpa using h'⟩).elim
          have ht : (capTargets G.next f cv.length ls)[i]? = some none := by
            unfold capTargets; rw [capWith_get, hq]; simp [capLoc, hio]
          rw [ht]; rfl
    obtain ⟨hrel, hm⟩ := wb_upd hp h hnn hmn hx hxm hstep' hex hk' hvc (h.inv.vnone_clos hx hG1) hw s hs ho _ hsx
    refine ⟨_, _, _, hwb, updateCaps_clos hs1, updateCaps_clos hG', ?_, hm⟩
    rw [← hcap]; exact hrel

theorem closEnd_weak (hw : e.weak = true) (hs : SigRel e e') :
    closEnd x g tc (.err e' s) = .err e' s := by
  cases e <;> simp [Sig.weak] at hw <;> simp only [SigRel] at hs
  all_goals first | (subst hs; rfl) | (obtain ⟨w, rfl⟩ := hs; rfl)

/-- The caller's side of a call through a closure, given callee runs that end the same way. -/
theorem clos_sim {f : Fn} {g : String} {cv : List Value} {ns : List String} (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = true)
    (hk : Kept p ρ G (fun x => c.noWrite x)) (hq : VKept p ρ G (QLive N fun y => c.noWrite y))
    (hLN : ∀ w, L w → w ∈ N) (hx : p.nul c.callee = false)
    (hcl : st.env[c.callee]? = some (.clos g cv))
    (hl : cv.length + c.args.length = f.params.length)
    (hr : CallRel st.env ns (capTargets G.next f cv.length (ptrsAt G (ρ c.callee)) ++
      (mask (f.params.drop cv.length) c.args).map fun a => a.inoutVar?.map ρ)
      (capAlloc f cv (ptrsAt G (ρ c.callee)) G) r r') (hvc : VCall G r'.st) :
    Sim p L ρ G (r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length))
        (closEnd (ρ c.callee) g (capTargets G.next f cv.length (ptrsAt G (ρ c.callee))) r') ∧
      NoBec (r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length)) := by
  cases r with
  | ok a s =>
    obtain ⟨v, outs⟩ := a
    cases r' with
    | err => exact hr.elim
    | ok v' G' =>
      obtain ⟨rfl, hs, ho, hout, hstep, -⟩ := hr
      obtain ⟨s1, s', G'', e0, e1, e2, hrel, hm⟩ := clos_end hp h hc hv hk hq hLN hx hcl hl hstep hout hvc s hs ho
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
        obtain ⟨v, outs, rfl, rfl, hs, hout, hstep, -⟩ := hr
        obtain ⟨s1, s', G'', e0, e1, e2, hrel, hm⟩ :=
          clos_end hp h hc hv hk hq hLN hx hcl hl hstep (failOuts_some hout) hvc s hs ho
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
  fun ρ G later hp h _ _ _ => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    exact ⟨_, .closNone e2 hv (by rw [Call.ren_via hv, closAt_ren h]; exact h2),
      Sim.weakErr rfl ⟨_, rfl⟩ h.out, (fun _ _ _ e => by cases e), fun _ => RetOk.err⟩
  · cases h1

theorem sim_callFn_closUnknown (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = true)
    (h2 : closAt s c.callee = some (g, cv)) (h3 : closFn p g cv.length c.args = none) :
    MCall p st c (.err (.unsupported s!"closure of `{g}`") s) := fun ρ G later hp h _ _ _ => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    exact ⟨_, .closUnknown e2 hv (by rw [Call.ren_via hv, closAt_ren h]; exact h2)
      ((closFn_ren (p := p) (ρ := ρ) c.args).trans h3), Sim.weakErr rfl ⟨_, rfl⟩ h.out,
      (fun _ _ _ e => by cases e), fun _ => RetOk.err⟩
  · cases h1

theorem closAt_some {x g : String} {cv : List Value} (h : closAt st x = some (g, cv)) : st.env[x]? = some (.clos g cv) := by
  unfold closAt at h
  split at h
  · cases h; assumption
  · cases h

/-! ### The copies a call through a closure makes when it ends (#3134) -/

theorem mem_viewCopies {ps : List Param} {ts : List (Option String)} {d k : String}
    (h : (d, k) ∈ viewCopies p m ps ts) :
    ∃ j : Nat, ∃ q : Param, ps[j]? = some q ∧ q.viewIn p = true ∧ ts[j]? = some (some d) ∧ k = key m q.name := by
  obtain ⟨⟨q, t⟩, hm, e⟩ := List.mem_filterMap.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
  rw [List.getElem?_zip_eq_some] at hj
  simp only at e
  split at e
  · rename_i hv
    obtain ⟨d', rfl, e'⟩ := Option.map_eq_some_iff.1 e
    cases e'
    exact ⟨j, q, hj.1, hv, hj.2, rfl⟩
  · cases e

theorem viewCopies_mem {ps : List Param} {ts : List (Option String)} {j : Nat} {q : Param} {d : String}
    (hq : ps[j]? = some q) (hv : q.viewIn p = true) (ht : ts[j]? = some (some d)) :
    (d, key m q.name) ∈ viewCopies p m ps ts :=
  List.mem_filterMap.2 ⟨(q, some d), List.mem_iff_getElem?.2 ⟨j, List.getElem?_zip_eq_some.2 ⟨hq, ht⟩⟩,
    by simp [hv]⟩

theorem viewCopies_sub {p : Prog} {m : Nat} : ∀ (ps : List Param) (ts : List (Option String)),
    ((viewCopies p m ps ts).map Prod.fst).Sublist (ts.filterMap id)
  | [], ts => by simp [viewCopies]
  | _ :: _, [] => by simp [viewCopies]
  | q :: ps, t :: ts => by
    have ih := viewCopies_sub (p := p) (m := m) ps ts
    unfold viewCopies at ih ⊢
    rw [List.zip_cons_cons, List.filterMap_cons]
    cases t with
    | none =>
      simp only [Option.map_none, ite_self, List.filterMap_cons] at ih ⊢
      exact ih
    | some d =>
      simp only [List.filterMap_cons, id]
      split
      all_goals
        rename_i e
        split at e
        all_goals (cases e <;> first | exact ih.cons _ | exact ih.cons₂ _)

theorem copyBack_same (st : St) (kz : String × String) :
    ∃ E V, copyBack st kz = { st with env := E, ver := V } := by
  unfold copyBack; split
  · exact ⟨st.env, st.ver, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem copyBacks_same : ∀ (cs : List (String × String)) (st : St),
    ∃ E V, cs.foldl copyBack st = { st with env := E, ver := V }
  | [], st => ⟨st.env, st.ver, rfl⟩
  | kz :: cs, st => by
    obtain ⟨E, V, e⟩ := copyBack_same st kz
    obtain ⟨E', V', e'⟩ := copyBacks_same cs (copyBack st kz)
    refine ⟨E', V', ?_⟩
    rw [List.foldl_cons, e', e]

theorem copyBack_other {st : St} {kz : String × String} {z : String} (h : kz.1 ≠ z) :
    (copyBack st kz).env[z]? = st.env[z]? ∧ (copyBack st kz).ver z = st.ver z := by
  unfold copyBack; split
  · exact ⟨rfl, rfl⟩
  · refine ⟨by show ((st.env.insert _ _))[z]? = _; rw [getElem?_insert_env, if_neg h], ?_⟩
    show (if z ∈ [kz.1] then _ else _) = _
    rw [if_neg (by simpa using Ne.symm h)]

theorem copyBacks_other : ∀ {cs : List (String × String)} {st : St} {z : String}, (∀ kz ∈ cs, kz.1 ≠ z) →
    (cs.foldl copyBack st).env[z]? = st.env[z]? ∧ (cs.foldl copyBack st).ver z = st.ver z
  | [], _, _, _ => ⟨rfl, rfl⟩
  | kz :: cs, st, z, h => by
    obtain ⟨h1, h2⟩ := copyBacks_other (cs := cs) (st := copyBack st kz) fun kz' hm => h kz' (List.mem_cons_of_mem _ hm)
    obtain ⟨g1, g2⟩ := copyBack_other (st := st) (h kz List.mem_cons_self)
    exact ⟨h1.trans g1, h2.trans g2⟩

theorem copyBacks_grow : ∀ {cs : List (String × String)} {st : St} {z : String}, (st.env[z]?).isSome →
    ((cs.foldl copyBack st).env[z]?).isSome
  | [], _, _, h => h
  | kz :: cs, st, z, h => copyBacks_grow (cs := cs) (by
      unfold copyBack; split
      · exact h
      · show ((st.env.insert _ _))[z]?.isSome
        rw [getElem?_insert_env]; split
        · rfl
        · exact h)

theorem copyBacks_get : ∀ {cs : List (String × String)} {st : St} {d k : String} {w : Value},
    (cs.map Prod.fst).Nodup → (∀ kz ∈ cs, ∀ kz' ∈ cs, kz.1 ≠ kz'.2) → (d, k) ∈ cs → st.env[k]? = some w →
    (cs.foldl copyBack st).env[d]? = some w
  | [], _, _, _, _, _, _, hm, _ => by cases hm
  | kz :: cs, st, d, k, w, hn, hs, hm, hw => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · rw [(copyBacks_other fun kz' hm' e => hn.1 (List.mem_map.2 ⟨kz', hm', e⟩)).1]
      unfold copyBack; simp only [hw]
      show ((st.env.insert _ _))[d]? = _
      rw [getElem?_insert_env, if_pos rfl]
    · refine copyBacks_get hn.2 (fun a ha b hb => hs a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hm ?_
      rw [(copyBack_other (hs kz List.mem_cons_self _ (List.mem_cons_of_mem _ hm))).1, hw]

theorem copyBacks_dest {cs : List (String × String)} {st : St} {z : String} :
    (∀ k, (z, k) ∉ cs) → (cs.foldl copyBack st).env[z]? = st.env[z]? ∧ (cs.foldl copyBack st).ver z = st.ver z :=
  fun h => copyBacks_other fun ⟨a, b⟩ hm e => h b (by simp only at e; subst e; exact hm)

theorem copyBackEnd_weak (hw : e.weak = true) (hs : SigRel e e') :
    copyBackEnd cs (.err e' s) = .err e' s := by
  cases e <;> simp [Sig.weak] at hw <;> simp only [SigRel] at hs
  all_goals first | (subst hs; rfl) | (obtain ⟨w, rfl⟩ := hs; rfl)

/-- Where a call through a closure passes by copy, the location it would have passed takes the
parameter's final value: the run then ends as one that passed every location. -/
theorem copyBack_env {f : Fn} {T : List (Option String)} {m : Nat} {G' : St}
    (hnd : (T.filterMap id).Nodup) (hkd : ∀ d, some d ∈ T → Keyed d m) {j : Nat} {k : String}
    (ht : T[j]? = some (some k)) :
    (∃ q, f.params[j]? = some q ∧ q.viewIn p = true ∧ (viewMask p f.params T)[j]? = some none ∧
      ∀ w, G'.env[key m q.name]? = some w → ((viewCopies p m f.params T).foldl copyBack G').env[k]? = some w) ∨
    ((viewMask p f.params T)[j]? = some (some k) ∧
      ((viewCopies p m f.params T).foldl copyBack G').env[k]? = G'.env[k]?) := by
  have hn : ((viewCopies p m f.params T).map Prod.fst).Nodup := (viewCopies_sub f.params T).nodup hnd
  have hs : ∀ kz ∈ viewCopies p m f.params T, ∀ kz' ∈ viewCopies p m f.params T, kz.1 ≠ kz'.2 := by
    rintro ⟨d, k1⟩ h1 ⟨d', k2⟩ h2 e
    obtain ⟨j1, q1, -, -, ht1, -⟩ := mem_viewCopies h1
    obtain ⟨j2, q2, -, -, -, rfl⟩ := mem_viewCopies h2
    exact (hkd d (List.mem_of_getElem? ht1)).ne_key e
  have hjl : j < T.length := (List.getElem?_eq_some_iff.1 ht).1
  by_cases hv : ∃ q, f.params[j]? = some q ∧ q.viewIn p = true
  · obtain ⟨q, hq, hv⟩ := hv
    exact .inl ⟨q, hq, hv, viewMask_none hq hv hjl, fun w hw => copyBacks_get hn hs (viewCopies_mem hq hv ht) hw⟩
  · refine .inr ⟨?_, (copyBacks_dest fun k' hm => ?_).1⟩
    · rw [viewMask_keep fun q hq => by
        cases e : q.viewIn p
        · rfl
        · exact (hv ⟨q, hq, e⟩).elim]
      exact ht
    · obtain ⟨j', q', hq', hv', ht', -⟩ := mem_viewCopies hm
      have := optNodup_inj hnd ht ht'
      subst this
      exact hv ⟨q', hq', hv'⟩

/-- A call through a closure that passes parameters by copy, with its copies made, ends as one
that passed every location (`capTargets`, `viaTargets`). -/
theorem copyBack_rel {f : Fn} {T : List (Option String)} {G0 : St} {ns : List String}
    {r : Res (Value × List (Option Value))} {r' : Res Value}
    (hnd : (T.filterMap id).Nodup) (hkd : ∀ d, some d ∈ T → Keyed d G0.next)
    (hpn : ∀ y, G0.ptrs[key G0.next y]? = none)
    (hr : CallRel saved ns (viewMask p f.params T) G0 r r') (hco : CopyOuts p f (viewMask p f.params T) G0 r r') :
    CallRel saved ns T G0 r (copyBackEnd (viewCopies p G0.next f.params T) r') := by
  have hstep : ∀ {G'}, Step (viewMask p f.params T) G0 G' →
      Step T G0 ((viewCopies p G0.next f.params T).foldl copyBack G') := fun {G'} hst => by
    obtain ⟨E, V, e⟩ := copyBacks_same (viewCopies p G0.next f.params T) G'
    have hdest : ∀ z, (∀ k, (z, k) ∉ viewCopies p G0.next f.params T) ∨ some z ∈ T := fun z => by
      by_cases hz : ∃ k, (z, k) ∈ viewCopies p G0.next f.params T
      · obtain ⟨k, hk⟩ := hz
        obtain ⟨j, -, -, -, ht, -⟩ := mem_viewCopies hk
        exact .inr (List.mem_of_getElem? ht)
      · exact .inl fun k hk => hz ⟨k, hk⟩
    refine ⟨?_, fun z hz => copyBacks_grow (hst.grow z hz), fun z hz hT hpt => ?_, fun z hz => ?_, ?_,
      fun k hk => ?_, fun z hz hT hpt => ?_⟩
    · rw [e]; exact hst.next
    · rcases hdest z with hd | hd
      · rw [(copyBacks_dest hd).1]; exact hst.keep z hz (fun hm => hT (viewMask_mem hm)) hpt
      · exact (hT hd).elim
    · rcases hdest z with hd | hd
      · rw [(copyBacks_dest hd).1] at hz; rw [e]; exact hst.clean z hz
      · rw [e]; exact (hkd z hd).mono hst.next
    · rw [e]; exact ⟨hst.pclean.keys, hst.pclean.ptrs⟩
    · rw [e]; exact hst.pkeep k hk
    · rcases hdest z with hd | hd
      · rw [(copyBacks_dest hd).2]; exact hst.wkeep z hz (fun hm => hT (viewMask_mem hm)) hpt
      · exact (hT hd).elim
  have hout : ∀ {G'}, ((viewCopies p G0.next f.params T).foldl copyBack G').out = G'.out := fun {G'} => by
    obtain ⟨E, V, e⟩ := copyBacks_same (viewCopies p G0.next f.params T) G'
    rw [e]
  have hP : ∀ {outs G'}, PtrOuts ns outs G0 G' := fun _ _ _ _ _ he => by rw [hpn] at he; cases he
  have hPF : ∀ {outs G'}, PtrOutsF ns outs G0 G' := fun _ _ _ _ _ he => by rw [hpn] at he; cases he
  rcases r with ⟨⟨v, outs⟩, s⟩ | ⟨e, s⟩ <;> rcases r' with ⟨v', G'⟩ | ⟨e', G'⟩
  · obtain ⟨h1, h2, h3, ho, hst, -⟩ := hr
    refine ⟨h1, h2, h3.trans hout.symm, ?_, hstep hst, hP⟩
    refine All2.of_get (by rw [ho.length, viewMask_length]) fun j o t hj ht k hk => ?_
    subst hk
    rcases copyBack_env (f := f) (G' := G') hnd hkd ht with ⟨q, hq, hv, hm, hw⟩ | ⟨hm, he⟩
    · obtain ⟨w, e1, e2, -⟩ := hco j q hq (viewIn_inout hv) hm
      rw [hj] at e1; cases e1
      exact ⟨w, rfl, hw w e2⟩
    · obtain ⟨t', ht', hr⟩ := All2.get ho hj
      rw [hm] at ht'; cases ht'
      obtain ⟨w, e1, e2⟩ := hr k rfl
      exact ⟨w, e1, by rw [he]; exact e2⟩
  · exact hr.elim
  · exact hr.elim
  · obtain ⟨h1, h2⟩ := hr
    by_cases hw : e.weak = true
    · rw [if_pos hw] at h2
      rw [copyBackEnd_weak hw h2]
      exact ⟨h1, by rw [if_pos hw]; exact h2⟩
    · rw [if_neg hw] at h2
      obtain ⟨v, outs, rfl, rfl, h3, hfo, hst, -⟩ := h2
      have hc := hco v outs rfl
      refine ⟨h1.trans hout.symm, ?_⟩
      rw [if_neg hw]
      refine ⟨v, outs, rfl, rfl, h3, ?_, hstep hst, hPF⟩
      refine All2.of_get (by rw [hfo.length, viewMask_length]) fun j o t hj ht k hk => ?_
      subst hk
      rcases copyBack_env (f := f) (G' := G') hnd hkd ht with ⟨q, hq, hv, hm, hw'⟩ | ⟨hm, he⟩
      · obtain ⟨w, e1, e2, -⟩ := hc j q hq (viewIn_inout hv) hm
        rw [List.getElem?_map, hj] at e1; cases e1
        exact hw' _ e2
      · obtain ⟨t', ht', hr⟩ := All2.get hfo hj
        rw [hm] at ht'; cases ht'
        rw [he]; exact hr k rfl

theorem VCall.copyBack {r' : Res Value} (h : VCall G r'.st) (cs : List (String × String)) :
    VCall G (copyBackEnd cs r').st := by
  obtain ⟨e1, e2⟩ := copyBackEnd_st cs r'
  refine ⟨by rw [e2]; exact h.1, fun k hk => ?_⟩
  rw [e2]; exact h.2 k (by rwa [e1] at hk)

/-- What a call through a closure needs of the store it starts from: its locations are of frames
before it, and no entry is at a location of its new frame. -/
theorem clos_keyed {f : Fn} {args : List Value} {T : List (Option String)} {G0 : St} (h : TgtOk f args T G0) :
    ∀ d, some d ∈ T → Keyed d G0.next := fun d hd => by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hd
  obtain ⟨a, -, ha⟩ := All2.get_right h.val hj
  exact (ha d rfl).1

theorem clos_noPtr (h : PClean G G.next) {f : Fn} {cv : List Value} {ls : List (Option String)} (y : String) :
    (capAlloc f cv ls G).ptrs[key (capAlloc f cv ls G).next y]? = none := by
  cases e : (capAlloc f cv ls G).ptrs[key (capAlloc f cv ls G).next y]? with
  | none => rfl
  | some _ =>
    obtain ⟨m, w, e', hm⟩ := h.keys _ (by
      show (G.ptrs[key (G.next + 1) y]?).isSome
      rw [show G.ptrs[key (G.next + 1) y]? = _ from e]; rfl)
    have := (key_inj e').1; omega

theorem sim_callFn_clos (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = true)
    (h2 : closAt s c.callee = some (g, cv)) (h3 : closFn p g cv.length c.args = some f)
    (_ : YanCore.InvokeLoop p s.env f (cv ++ vs) s r) (ih : MInvoke p s.env f (cv ++ vs) s r) :
    MCall p st c (r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length)) :=
  fun ρ G later hp h hk hq hc => by
  replace hk : Kept p ρ G (fun x => c.noWrite x) := hk.imp fun x hx => by
    simpa [Rhs.noWriteC, Rhs.copyPairs, hv, Rhs.noWrite] using hx
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨hf, hl⟩ := closFn_some h3
    have hcl := closAt_some h2
    have hx : p.nul c.callee = false := by
      cases e : p.nul c.callee
      · rfl
      · rw [h.nonul _ e] at hcl; cases hcl
    have hL := locsOk h hx hcl
    have hfc := hp.fns _ _ hf
    have hT := tgtOk_clos hp h hc hv hk hfc hL hl e1
    have hT' := hT.viewMask (p := p)
    obtain ⟨r', h4, hr, -, hco⟩ := ih _ (capAlloc f cv (ptrsAt G (ρ c.callee)) G) hp hfc hT'
      h.inv.clean.capAlloc (h.inv.pclean.capAlloc (by show G.next ≤ G.next + 1 + 1; omega))
      (EntOk.none (h.inv.pclean.capAlloc (Nat.le_succ _)))
      (VEntOk.none fun k hk => (h.inv.vclean k hk).mono (Nat.le_succ _)) h.out
      (TgtFree.of_conv hfc hT'.conv (fun _ _ hm => viewMask_zip hm) (tgtMv_clos h.inv hc hv hfc hx))
      (EntMv.none (h.inv.pclean.capAlloc (Nat.le_succ _)))
    have hr2 := copyBack_rel hT.nodup (clos_keyed hT) (clos_noPtr h.inv.pclean) hr hco
    obtain ⟨hs, hnb⟩ := clos_sim hp h hc hv hk hq (fun _ hw => hw) hx hcl hl hr2 (g := g)
      (VCall.copyBack (VStep.trans (VStep.of_eq (G := G) (G' := capAlloc f cv (ptrsAt G (ρ c.callee)) G) rfl
        (Nat.le_succ _)) (views_invokeLoop h4 hp hfc).1) _)
    have h5 := Ref.CallFn.clos (c := Call.ren p ρ c) e2 hv (by rw [Call.ren_via hv, closAt_ren h]; exact h2)
      ((closFn_ren (p := p) (ρ := ρ) c.args).trans h3)
      (by rw [show (Call.ren p ρ c).args = c.args.map (Arg.ren p ρ) from rfl,
        viaTargets_ren (Call.clean_via hc hv).1, Call.ren_via hv, rn_of hx]; exact h4)
    rw [show (Call.ren p ρ c).args = c.args.map (Arg.ren p ρ) from rfl,
      viaTargets_ren (Call.clean_via hc hv).1, Call.ren_via hv, rn_of hx] at h5
    exact ⟨_, h5, hs.monoL msub, hnb, fun e => by rw [hv] at e; cases e⟩
  · cases h1

/-! ## Calls that pass by copy: the caller's side (#3134) -/

theorem ckOf_sub : ∀ (ps : List Param) (args : List Arg), (ckOf p ps args).Sublist (args.filterMap Arg.inoutVar?)
  | [], _ => by simp [ckOf]
  | _ :: _, [] => by simp [ckOf]
  | q :: ps, a :: args => by
    have ih := ckOf_sub ps args
    rcases a with ⟨k, b⟩ | n | ⟨g, caps⟩
    · rcases b with x | l
      · cases k
        · simpa [ckOf, Arg.inoutVar?] using ih
        · simp only [ckOf, List.zip_cons_cons, List.filterMap_cons, Arg.inoutVar?]
          by_cases hb : (Param.viewIn p q && p.mv x) = true
          · simp only [hb, ↓reduceIte]; exact ih.cons₂ _
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact ih.cons _
        · simpa [ckOf, Arg.inoutVar?] using ih
      · cases k <;> simpa [ckOf, Arg.inoutVar?] using ih
    · simpa [ckOf, Arg.inoutVar?] using ih
    · simpa [ckOf, Arg.inoutVar?] using ih

theorem copyKeys_nodup {c : Call} {f : Fn} (hn : (c.args.filterMap Arg.inoutVar?).Nodup) : (c.copyKeys p f).Nodup :=
  hn.sublist (ckOf_sub _ _)

theorem copyKeys_mv {c : Call} {f : Fn} (h : w ∈ c.copyKeys p f) : p.mv w = true := by
  unfold Call.copyKeys at h
  obtain ⟨⟨q, a⟩, -, e⟩ := List.mem_filterMap.1 h
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq] at e
    · obtain ⟨hb, e⟩ := e; cases e; simp only [Bool.and_eq_true] at hb; exact hb.2
  · simp at e
  · simp at e

theorem inout_once : ∀ (args : List Arg) {j j' : Nat}, (args.filterMap Arg.inoutVar?).Nodup →
    args[j]? = some (.val .inout (.var x)) → args[j']? = some (.val .inout (.var x)) → j = j'
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, 0, 0, _, _, _ => rfl
  | b :: args, 0, j' + 1, hn, h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.filterMap_cons, Arg.inoutVar?, List.nodup_cons] at hn
    exact (hn.1 (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? h', rfl⟩)).elim
  | b :: args, j + 1, 0, hn, h, h' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h'; subst h'
    simp only [List.filterMap_cons, Arg.inoutVar?, List.nodup_cons] at hn
    exact (hn.1 (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? h, rfl⟩)).elim
  | b :: args, j + 1, j' + 1, hn, h, h' => by
    have hn' : (args.filterMap Arg.inoutVar?).Nodup := by
      cases e : b.inoutVar? <;> simp only [List.filterMap_cons, e, List.nodup_cons] at hn
      · exact hn
      · exact hn.2
    rw [inout_once args hn' h h']

/-- A variable passed by copy, by position. -/
theorem copyKeys_pos {c : Call} {f : Fn} (h : w ∈ c.copyKeys p f) :
    ∃ (j : Nat) (q : Param), f.params[j]? = some q ∧ c.args[j]? = some (.val .inout (.var w)) ∧ q.viewIn p = true := by
  unfold Call.copyKeys at h
  obtain ⟨⟨q, a⟩, hm, e⟩ := List.mem_filterMap.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
  rw [List.getElem?_zip_eq_some] at hj
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq] at e
    · obtain ⟨hb, e⟩ := e; cases e; simp only [Bool.and_eq_true] at hb; exact ⟨j, q, hj.1, hj.2, hb.1⟩
  · simp at e
  · simp at e

theorem copies_mem {n : Nat} {c : Call} {f : Fn} (h : kz ∈ copies p n c f) :
    ∃ (j : Nat) (q : Param) (w : String), f.params[j]? = some q ∧ c.args[j]? = some (.val .inout (.var w)) ∧
      q.viewIn p = true ∧ p.mv w = true ∧ kz = (w, key n q.name) := by
  unfold copies at h
  obtain ⟨⟨q, a⟩, hm, e⟩ := List.mem_filterMap.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
  rw [List.getElem?_zip_eq_some] at hj
  rcases a with ⟨k, a⟩ | _ | _
  · cases k <;> cases a <;> simp only [Option.ite_none_right_eq_some, reduceCtorEq] at e
    · obtain ⟨hb, e⟩ := e; cases e; simp only [Bool.and_eq_true] at hb
      exact ⟨j, q, _, hj.1, hj.2, hb.1, hb.2, rfl⟩
  · simp at e
  · simp at e

theorem copies_ren_mem (hi : Inv p L ρ G) {c : Call} {f : Fn} (hargs : c.args.all (Arg.cleanRef p) = true)
    (h : kz ∈ copies p n (Call.ren p ρ c) f) :
    ∃ (j : Nat) (q : Param) (w : String), f.params[j]? = some q ∧ c.args[j]? = some (.val .inout (.var w)) ∧
      q.viewIn p = true ∧ w ∈ c.copyKeys p f ∧ p.nul w = false ∧ kz = (ρ w, key n q.name) := by
  obtain ⟨j, q, w, hq, ha, hvi, hmv, rfl⟩ := copies_mem h
  rw [show (Call.ren p ρ c).args = c.args.map (Arg.ren p ρ) from rfl, List.getElem?_map] at ha
  cases ha0 : c.args[j]? with
  | none => rw [ha0] at ha; cases ha
  | some a =>
    rw [ha0] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    rcases a with ⟨k, b⟩ | _ | _
    · rcases b with x | l
      · simp only [Arg.ren, Atom.ren, Arg.val.injEq, Atom.var.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        have hn : p.nul x = false := by
          have := List.all_eq_true.1 hargs _ (List.mem_of_getElem? ha0)
          simpa [Arg.cleanRef, Arg.clean] using this
        rw [rn_of hn] at hmv ⊢
        rw [hi.mvk x hn] at hmv
        exact ⟨j, q, x, hq, ha0, hvi, copyKeys_of hq ha0 hvi hmv, hn, rfl⟩
      · simp [Arg.ren, Atom.ren] at ha
    · simp [Arg.ren] at ha
    · simp [Arg.ren] at ha

theorem copies_ren_fst (hi : Inv p L ρ G) {c : Call} {f : Fn} (hargs : c.args.all (Arg.cleanRef p) = true) :
    (copies p n (Call.ren p ρ c) f).map (·.1) = (c.copyKeys p f).map ρ := by
  rw [copies_fst, copyKeys_ren (fun x => by
    cases hn : p.nul x
    · rw [rn_of hn]; exact hi.mvk x hn
    · rw [rn_nul hn])]
  refine List.map_congr_left fun x hx => rn_of (inoutVar_clean hargs ?_)
  obtain ⟨j, hj⟩ := mem_getElem? (copyKeys_mem hx)
  exact List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hj, rfl⟩

theorem lookup_some_of_mem : ∀ {l : List (String × β)} {k : String}, k ∈ l.map Prod.fst → ∃ b, l.lookup k = some b
  | [], _, h => by simp at h
  | (k', b) :: l, k, h => by
    by_cases e : k = k'
    · subst e; exact ⟨b, by simp [List.lookup]⟩
    · have : k ∈ l.map Prod.fst := by simp only [List.map_cons, List.mem_cons] at h; exact h.resolve_left e
      obtain ⟨b', hb'⟩ := lookup_some_of_mem this
      have hne : (k == k') = false := by simp [e]
      exact ⟨b', by simp only [List.lookup, hne]; exact hb'⟩

/-- Where a variable a call writes takes its final value: the parameter's location, for one passed by
copy, else its own. -/
def cloc (cs : List (String × String)) (ρ : String → String) (x : String) : String := (cs.lookup (ρ x)).getD (ρ x)

theorem copyOuts_env_other {srcs : List String} : ∀ (cs : List (String × String)) (G : St) (x : String),
    x ∉ cs.map (·.1) → (cs.foldl (Ref.copyOut srcs) G).env[x]? = G.env[x]?
  | [], _, _, _ => rfl
  | kz :: cs, G, x, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [List.foldl_cons, copyOuts_env_other cs _ x hx.2]
    obtain ⟨k, z⟩ := kz
    cases hz : G.env[z]? with
    | none => rw [copyOut_none hz]
    | some v => rw [copyOut_env hz, if_neg (Ne.symm hx.1)]

theorem copyOut_rview {srcs : List String} : (Ref.copyOut srcs G kz).rview = G.rview := by
  unfold copyOut; split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem copyOuts_rview {srcs : List String} : ∀ (cs : List (String × String)) (G : St),
    (cs.foldl (Ref.copyOut srcs) G).rview = G.rview
  | [], _ => rfl
  | kz :: cs, G => by rw [List.foldl_cons, copyOuts_rview cs, copyOut_rview]

/-- Copying out keeps what a call hands back where its source is no variable passed by copy. -/
theorem RetOk.copyEnd {srcs : List String} {cs : List (String × String)} (h : RetOk r)
    (hs : ∀ v G' e, r = .ok v G' → G'.rview = some e → e.1 ∉ cs.map (·.1)) : RetOk (Ref.copyEnd srcs cs r) := by
  intro v G' e he1 he2
  cases r with
  | err e' s => cases e' <;> simp [Ref.copyEnd] at he1
  | ok v0 s =>
    simp only [Ref.copyEnd, Res.ok.injEq] at he1
    obtain ⟨rfl, rfl⟩ := he1
    rw [copyOuts_rview] at he2
    obtain ⟨t, h1, h2⟩ := h _ s e rfl he2
    exact ⟨t, by rw [copyOuts_env_other _ _ _ (hs _ s e rfl he2)]; exact h1, h2⟩

theorem mem_ptrTgts_of {args : List Arg} (hx : x ∈ args.filterMap Arg.inoutVar?) (hxC : x ∉ C) :
    some (ρ x) ∈ ptrTgts ρ C args := by
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 hx
  exact List.mem_map.2 ⟨a, ha, by simp [e, hxC, Option.filter]⟩

/-- Where `cloc` puts the variables a direct call writes: a variable passed by copy at its
parameter's location, any other at its own. -/
theorem cloc_ren (hi : Inv p L ρ G) {c : Call} {f : Fn} (hargs : c.args.all (Arg.cleanRef p) = true)
    (hnd0 : (c.args.filterMap Arg.inoutVar?).Nodup) :
    (∀ x, p.nul x = false → x ∉ c.copyKeys p f → cloc (copies p n (Call.ren p ρ c) f) ρ x = ρ x) ∧
    (∀ (j : Nat) q x, f.params[j]? = some q → c.args[j]? = some (.val .inout (.var x)) → q.viewIn p = true →
      p.mv x = true → (ρ x, key n q.name) ∈ copies p n (Call.ren p ρ c) f ∧
        cloc (copies p n (Call.ren p ρ c) f) ρ x = key n q.name) := by
  have hCi : ∀ x ∈ c.copyKeys p f, x ∈ c.args.filterMap Arg.inoutVar? := fun x hx => by
    obtain ⟨j, hj⟩ := mem_getElem? (copyKeys_mem hx)
    exact List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hj, rfl⟩
  have hCn : ∀ x ∈ c.copyKeys p f, p.nul x = false := fun x hx => inoutVar_clean hargs (hCi x hx)
  have hcs := copies_ren_fst (n := n) (f := f) hi hargs
  refine ⟨fun x hx hxC => ?_, fun j q x hq ha hvi hmv => ?_⟩
  · have : ρ x ∉ (copies p n (Call.ren p ρ c) f).map (·.1) := fun hm => by
      rw [hcs] at hm
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
      rw [hi.inj y x (hCn y hy) hx e] at hy; exact hxC hy
    simp only [cloc, lookup_none this, Option.getD_none]
  · have hxn : p.nul x = false := inoutVar_clean hargs (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? ha, rfl⟩)
    have hm : (ρ x, key n q.name) ∈ copies p n (Call.ren p ρ c) f := by
      unfold copies
      refine List.mem_filterMap.2 ⟨(q, .val .inout (.var (ρ x))), List.mem_iff_getElem?.2 ⟨j, ?_⟩, ?_⟩
      · rw [List.getElem?_zip_eq_some]
        refine ⟨hq, ?_⟩
        rw [show (Call.ren p ρ c).args = c.args.map (Arg.ren p ρ) from rfl, List.getElem?_map, ha]
        simp [Arg.ren, Atom.ren, rn_of hxn]
      · simp [hvi, hi.mvk x hxn, hmv]
    refine ⟨hm, ?_⟩
    have hnd : ((copies p n (Call.ren p ρ c) f).map (·.1)).Nodup := by
      rw [hcs]
      exact nodup_map_on (copyKeys_nodup hnd0) fun a ha b hb e => hi.inj a b (hCn a ha) (hCn b hb) e
    simp only [cloc, lookup_of_mem hnd hm, Option.getD_some]

/-- The write-back of a direct call that may pass by copy is in sync with the store after the call,
read through `cloc`. -/
theorem wbOk_copy {outs : List (Option Value)} (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) (he : evalArgs p c.args st = .ok vs st)
    (hstep : Step (ptrTgts ρ (c.copyKeys p f) c.args) (callSt p ρ G f c) G')
    (hin : ∀ (j : Nat) x, c.args[j]? = some (.val .inout (.var x)) → x ∉ c.copyKeys p f →
      ∃ w, outs[j]? = some (some w) ∧ G'.env[ρ x]? = some w)
    (hcp : ∀ (j : Nat) q x, f.params[j]? = some q → c.args[j]? = some (.val .inout (.var x)) → q.viewIn p = true →
      x ∈ c.copyKeys p f → ∃ w, outs[j]? = some (some w) ∧ G'.env[key G.next q.name]? = some w)
    (hpo : ∀ (j : Nat) (q : Param) (g : String) (caps : List (Conv × String)), f.params[j]? = some q → c.args[j]? = some (.clos g caps) →
      q.conv = .inout → (callSt p ρ G f c).ptrs[key G.next q.name]? = some (g, capLocs ρ caps) →
      ∃ vs, outs[j]? = some (some (.clos g vs)) ∧
        ∀ (i : Nat) (l : String), (capLocs ρ caps)[i]? = some (some l) → G'.env[l]? = vs[i]?) :
    ∀ (j : Nat) a o, c.args[j]? = some a → outs[j]? = some o →
      WbOk (cloc (copies p G.next (Call.ren p ρ c) f) ρ) G' a o := by
  obtain ⟨hargs, hex, hcap, -, -⟩ := Call.clean_fn hc hv hf
  have hall := (evalArgs_inv he).2
  have hnd0 : (c.args.filterMap Arg.inoutVar?).Nodup := by
    simp only [exclusiveArgs, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1
  obtain ⟨hcl2, hcl1⟩ := cloc_ren (n := G.next) (f := f) h.inv hargs hnd0
  intro j a o ha ho
  refine ⟨fun x hx => ?_, fun g caps e hr => ?_⟩
  · have ha' := inoutVar_eq hx; subst ha'
    have hxn : p.nul x = false := inoutVar_clean hargs (List.mem_filterMap.2 ⟨_, List.mem_of_getElem? ha, rfl⟩)
    by_cases hxC : x ∈ c.copyKeys p f
    · obtain ⟨j', q, hq, hj', hvi⟩ := copyKeys_pos hxC
      have := inout_once c.args hnd0 ha hj'; subst this
      obtain ⟨w, ho', hz⟩ := hcp j q x hq ha hvi hxC
      rw [ho] at ho'; cases ho'
      exact ⟨w, rfl, by rw [(hcl1 j q x hq ha hvi (copyKeys_mv hxC)).2]; exact hz⟩
    · obtain ⟨w, ho', hw⟩ := hin j x ha hxC
      rw [ho] at ho'; cases ho'
      exact ⟨w, rfl, by rw [hcl2 x hxn hxC]; exact hw⟩
  · subst e
    have hca := List.all_eq_true.1 hargs _ (List.mem_of_getElem? ha)
    obtain ⟨q, hq, hqi, -, -, hat⟩ := call_pos hp h hc hv hf ha hr
    obtain ⟨vs', ho', hv'⟩ := hpo j q g caps hq ha hqi hat
    rw [ho] at ho'; cases ho'
    refine ⟨vs', rfl, fun i x hi => ?_⟩
    have hxr : x ∈ (Arg.clos g caps).refCaps := List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hi, by simp⟩
    have hxn : p.nul x = false := refCap_nnul hca hxr
    rw [hcl2 x hxn (refCap_notC hcap (List.mem_of_getElem? ha) hxr)]
    have hl : (capLocs ρ caps)[i]? = some (some (ρ x)) := by simp [capLocs, List.getElem?_map, hi]
    refine ⟨hv' i _ hl, ?_⟩
    obtain ⟨v, -, hv2⟩ := All2.get hall ha
    obtain ⟨cv, -, hcv⟩ := closValue_inv hv2
    obtain ⟨w, -, hw⟩ := All2.get hcv hi
    have : (G.env[ρ x]?).isSome := by rw [← rn_of (ρ := ρ) hxn, ← h.env x, hw]; rfl
    exact hstep.grow _ this

/-- The caller's side of a direct call that may pass variables by copy (#3134): given the final
values the callee hands back, the write-back of the copy semantics, and the reference semantics'
writes in place followed by its copy-outs, keep the caller's frame related. -/
theorem wbc_rel {outs outs0 : List (Option Value)} (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) (hk : Kept p ρ G (fun x => Rhs.noWriteC p x (.call c)))
    (hq : VKept p ρ G (QLive N fun y => c.noWrite y)) (hLN : ∀ w, L w → w ∈ N)
    (hstep : Step (ptrTgts ρ (c.copyKeys p f) c.args) (callSt p ρ G f c) G')
    (hvb : ∀ y e, (callSt p ρ G f c).views[key G.next y]? = some e →
        (∃ w, p.nul w = false ∧ viewOf G (ρ w) = some e) ∧ ∀ x ∈ c.args.flatMap Arg.writes, e.1 ≠ ρ x)
    (hwb : ∀ (j : Nat) a o, c.args[j]? = some a → outs[j]? = some o →
      WbOk (cloc (copies p G.next (Call.ren p ρ c) f) ρ) G' a o)
    (hlen : c.args.length = outs.length)
    (hco : COuts p f (ptrTgts ρ (c.copyKeys p f) c.args) (callSt p ρ G f c) outs0 G')
    (hvc : VCall G G') (s : St) (hs : s.env = st.env) (ho : s.out = G'.out) :
    Rel p L ρ { s with env := (wbExp c.args outs).foldl wbStep s.env }
        ((copies p G.next (Call.ren p ρ c) f).foldl
          (copyOut ((viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).map (·.2.1))) G') ∧
      Mono p ρ G ((copies p G.next (Call.ren p ρ c) f).foldl
          (copyOut ((viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).map (·.2.1))) G') := by
  obtain ⟨hargs, hex, hcap, -, -⟩ := Call.clean_fn hc hv hf
  have hn := Fn.clean_nodup (hp.fns _ _ hf)
  have hnd0 : (c.args.filterMap Arg.inoutVar?).Nodup := by
    simp only [exclusiveArgs, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1
  have hCi : ∀ x ∈ c.copyKeys p f, x ∈ c.args.filterMap Arg.inoutVar? := fun x hx => by
    obtain ⟨j, hj⟩ := mem_getElem? (copyKeys_mem hx)
    exact List.mem_filterMap.2 ⟨_, List.mem_of_getElem? hj, rfl⟩
  have hCn : ∀ x ∈ c.copyKeys p f, p.nul x = false := fun x hx => inoutVar_clean hargs (hCi x hx)
  have hcs := copies_ren_fst (n := G.next) (f := f) h.inv hargs
  obtain ⟨hcl2, hcl1⟩ := cloc_ren (n := G.next) (f := f) h.inv hargs hnd0
  obtain ⟨hA, hW⟩ := wbExp_facts (ρ := cloc (copies p G.next (Call.ren p ρ c) f) ρ) (G' := G') c.args outs hlen hwb
  have hW' : ∀ {x}, x ∈ ((wbExp c.args outs).map Prod.fst).filterMap Arg.inoutVar? ↔ x ∈ c.args.flatMap Arg.writes :=
    by rw [hW]
  have hnn : ∀ x ∈ ((wbExp c.args outs).map Prod.fst).filterMap Arg.inoutVar?, p.nul x = false :=
    fun x hx => write_nnul hargs (hW'.1 hx)
  have hst : Step (ptrTgts ρ (c.copyKeys p f) ((wbExp c.args outs).map Prod.fst)) G G' := by
    refine hstep.expand rfl rfl (fun k hk' => callSt_old hn hk') (fun z hz => ?_) (fun y z hpz => ?_)
      (fun z hz => callSt_ver_old fun _ => hz.ne_key)
    · obtain ⟨x, hx, hxC, rfl⟩ := mem_ptrTgts hz
      exact mem_ptrTgts_of (hW'.2 (mem_writes hx)) hxC
    · obtain ⟨g, ls, e, hm⟩ := hpz
      obtain ⟨j, q, g', caps, -, ha, -, -, he'⟩ := callSt_new hp hn (h.inv.pclean.none y) hargs e
      cases he'
      obtain ⟨x, hx, rfl⟩ := capLocs_mem hm
      exact mem_ptrTgts_of (hW'.2 (refCap_writes (List.mem_of_getElem? ha) hx))
        (refCap_notC hcap (List.mem_of_getElem? ha) hx)
  -- an entry the call recorded
  have hsrc0 : ∀ e, ((viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).map (·.2.1)).contains e = true →
      ∃ y e0, (callSt p ρ G f c).views[key G.next y]? = some e0 ∧ e0.1 = e := fun e hsc => by
    obtain ⟨⟨k0, e0⟩, hm0, e1⟩ := List.mem_map.1 (List.contains_iff_mem.1 hsc)
    obtain ⟨y, rfl⟩ := viewBinds_key (List.mem_map.2 ⟨_, hm0, rfl⟩)
    exact ⟨y, e0, by rw [callSt_views hn, lookup_of_mem (viewBinds_keys hn) hm0]; rfl, e1⟩
  have hval : ∀ kz ∈ copies p G.next (Call.ren p ρ c) f, ∃ v, G'.env[kz.2]? = some v ∧
      CopySrc p ρ ((viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).map (·.2.1)) G' kz.1 kz.2 v := fun kz hkz => by
    obtain ⟨j, q, w, hq', ha, hvi, hwC, hw, rfl⟩ := copies_ren_mem h.inv hargs hkz
    have htj : (ptrTgts ρ (c.copyKeys p f) c.args)[j]? = some none := by
      simp [ptrTgts, List.getElem?_map, ha, Arg.inoutVar?, hwC, Option.filter]
    obtain ⟨v, -, hz, hsync⟩ := hco j q hq' (viewIn_inout hvi) htj
    refine ⟨v, hz, fun e he hsc _ => ?_⟩
    obtain ⟨y, e0, hv0, e1⟩ := hsrc0 e.1 hsc
    refine ⟨?_, hsync e y e0 he hv0 e1⟩
    obtain ⟨⟨w', hw', hwe⟩, -⟩ := hvb y e0 hv0
    rw [← e1]
    rcases viewOf_src hwe with h1 | h1
    · exact .inl ⟨w', hw', h1⟩
    · rcases h.inv.vsrc w' e0 hw' h1 with h2 | h2
      · exact .inl h2
      · refine .inr (h2.mono hstep.next fun y hy => ?_)
        rw [hstep.pkeep _ (h.inv.range y hy)]; exact callSt_old hn (h.inv.range y hy)
  have := copyOuts_rel (srcs := (viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).map (·.2.1)) hp h
    (args := (wbExp c.args outs).map Prod.fst) (C := c.copyKeys p f) (cs := copies p G.next (Call.ren p ρ c) f) hnn
    (by rw [hW]; exact writes_nodup hex hcap)
    (fun x hx => ⟨hW'.2 (mem_writes (hCi x hx)), copyKeys_mv hx⟩)
    (copyKeys_nodup hnd0) hst hvc
    (fun x hx hxC => hk.freeLive hq (hnn x hx) (noWriteC_call hv hf (hW'.1 hx) hxC) (noWrite_writes (hW'.1 hx)) hLN)
    (fun x hx y e hy hl he ex => by
      have := hq y x e hy (hCn x hx) he ex (hLN y hl)
      exact Bool.false_ne_true ((noWrite_writes (mem_writes (hCi x hx))).symm.trans this))
    hcs
    (fun kz hkz => by
      obtain ⟨j, q, w, -, -, -, -, -, rfl⟩ := copies_ren_mem h.inv hargs hkz
      rw [hcs]; intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact (h.inv.range x (hCn x hx)).ne_key e)
    (fun kz _ e _ hsc => by
      obtain ⟨y, e0, hv0, e1⟩ := hsrc0 e.1 hsc
      rw [hcs]; intro hm
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 hm
      exact (hvb y e0 hv0).2 x (mem_writes (hCi x hx)) (by rw [e1, ex]))
    hval
    (All2.imp_mem hA fun a ha o hh x hx => by
      obtain ⟨w, ho', hw⟩ := hh x hx
      have hxn := hnn x (List.mem_filterMap.2 ⟨a, ha, hx⟩)
      refine ⟨w, ho', fun hxC => by rw [← hcl2 x hxn hxC]; exact hw, fun hxC => ?_⟩
      obtain ⟨j', q, hq, hj', hvi⟩ := copyKeys_pos hxC
      obtain ⟨hm, e⟩ := hcl1 j' q x hq hj' hvi (copyKeys_mv hxC)
      exact ⟨_, hm, by rw [← e]; exact hw⟩)
    s hs ho
  rwa [wbExp_zip] at this

/-- The entry a direct call hands back has a source no variable the call passes by copy. -/
theorem retEntry_notCopy (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f)
    (hvb : ∀ y e, (callSt p ρ G f c).views[key G.next y]? = some e →
        (∃ w, p.nul w = false ∧ viewOf G (ρ w) = some e) ∧ ∀ x ∈ c.args.flatMap Arg.writes, e.1 ≠ ρ x)
    {r' : Res Value} :
    ∀ v G'' (e : String × Nat × Nat), r'.setRview (retEntry p f (c.args.map (Arg.ren p ρ)) G r'.st.rview) = .ok v G'' →
      G''.rview = some e → e.1 ∉ (copies p G.next (Call.ren p ρ c) f).map (·.1) := by
  intro v G'' e hr1 hr2
  cases r' with
  | err => cases hr1
  | ok v0 t =>
    simp only [Res.setRview, Res.ok.injEq] at hr1
    obtain ⟨-, rfl⟩ := hr1
    simp only [Res.st] at hr2
    unfold retEntry at hr2
    split at hr2
    · rw [Option.filter_eq_some_iff] at hr2
      obtain ⟨y, e0, hy, he0⟩ := fromSrcs_callSt (Fn.clean_nodup (hp.fns _ _ hf)) (List.contains_iff_mem.1 hr2.2)
      rw [copies_ren_fst h.inv (Call.clean_fn hc hv hf).1]
      intro hm
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 hm
      obtain ⟨j, hj⟩ := mem_getElem? (copyKeys_mem hx)
      exact (hvb y e0 hy).2 x (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hj, by simp [Arg.writes, Arg.inoutVar?]⟩)
        (by rw [he0, ex])
    · cases hr2

/-- The caller's side of a call to a function of the program that may pass variables by copy
(#3134): given callee runs that end the same way, the write-back and the copy-outs keep the caller's
frame related. -/
theorem call_simC (hp : Good p) (h : Rel p L ρ st G) {c : Call} (hc : c.clean p = true) (hv : c.viaVar = false)
    (hf : p.fns[c.callee]? = some f) (hk : Kept p ρ G (fun x => Rhs.noWriteC p x (.call c)))
    (hq : VKept p ρ G (QLive N fun y => c.noWrite y)) (hLN : ∀ w, L w → w ∈ N)
    (he : evalArgs p c.args st = .ok vs st)
    (hvb : ∀ y e, (callSt p ρ G f c).views[key G.next y]? = some e →
        (∃ w, p.nul w = false ∧ viewOf G (ρ w) = some e) ∧ ∀ x ∈ c.args.flatMap Arg.writes, e.1 ≠ ρ x)
    (hr : CallRel st.env (f.params.map (·.name)) (ptrTgts ρ (c.copyKeys p f) c.args) (callSt p ρ G f c) r r')
    (hco : CopyOuts p f (ptrTgts ρ (c.copyKeys p f) c.args) (callSt p ρ G f c) r r')
    (hvc : VCall G r'.st) :
    Sim p L ρ G (r.catchThen (failHandler c f) (callRet c))
      (copyEnd ((viewBinds p G.next f (c.args.map (Arg.ren p ρ)) G).map (·.2.1))
        (copies p G.next (Call.ren p ρ c) f) r') := by
  have hcv := Call.clean_conv hc hv hf
  obtain ⟨-, -, -, hlen, -⟩ := Call.clean_fn hc hv hf
  have htgl : (ptrTgts ρ (c.copyKeys p f) c.args).length = c.args.length := by simp [ptrTgts]
  have htin : ∀ (j : Nat) x, c.args[j]? = some (.val .inout (.var x)) → x ∉ c.copyKeys p f →
      (ptrTgts ρ (c.copyKeys p f) c.args)[j]? = some (some (ρ x)) := fun j x ha hxC => by
    simp [ptrTgts, List.getElem?_map, ha, Arg.inoutVar?, hxC, Option.filter]
  have htcp : ∀ (j : Nat) x, c.args[j]? = some (.val .inout (.var x)) → x ∈ c.copyKeys p f →
      (ptrTgts ρ (c.copyKeys p f) c.args)[j]? = some none := fun j x ha hxC => by
    simp [ptrTgts, List.getElem?_map, ha, Arg.inoutVar?, hxC, Option.filter]
  cases r with
  | ok a s =>
    obtain ⟨v, outs⟩ := a
    cases r' with
    | err => exact hr.elim
    | ok v' G' =>
      obtain ⟨rfl, hs, ho, hout, hstep, hpo⟩ := hr
      have hwb := wbOk_copy (outs := outs) hp h hc hv hf he hstep
        (fun j x ha hxC => by
          obtain ⟨o, ho', hR⟩ := All2.get_right hout (htin j x ha hxC)
          obtain ⟨w, rfl, hw⟩ := hR _ rfl
          exact ⟨w, ho', hw⟩)
        (fun j q x hq ha hvi hxC => by
          obtain ⟨w, h1, h2, -⟩ := hco j q hq (viewIn_inout hvi) (htcp j x ha hxC)
          exact ⟨w, h1, h2⟩)
        (fun j q g caps hq ha _ hat => hpo j q.name g _ (by simp [List.getElem?_map, hq]) hat)
      obtain ⟨hrel, hm⟩ := wbc_rel hp h hc hv hf hk hq hLN hstep hvb hwb
        (by rw [All2.length hout, htgl]) hco hvc s hs ho
      simp only [Res.catchThen, callRet, bind_apply, writeBack_exp, pure_apply, Ref.copyEnd]
      exact Sim.ok hrel hm
  | err e s =>
    cases r' with
    | ok => exact hr.elim
    | err e' G' =>
      obtain ⟨ho, hr⟩ := hr
      cases hw : e.weak
      · rw [if_neg (by simp [hw])] at hr
        obtain ⟨v, outs, rfl, rfl, hs, hout, hstep, hpo⟩ := hr
        have hco' := hco v outs rfl
        have hol : outs.length = c.args.length := by rw [All2.length hout, htgl]
        have hwb := wbOk_copy (outs := (f.params.zip outs).map fun (q, o) => if q.conv == .inout then some o else none)
          hp h hc hv hf he hstep
          (fun j x ha hxC => by
            obtain ⟨o, ho', hR⟩ := All2.get_right hout (htin j x ha hxC)
            obtain ⟨q, hq, hqc⟩ := All2.get hcv ha
            simp only [Arg.convOk, beq_iff_eq] at hqc
            refine ⟨o, ?_, hR _ rfl⟩
            simp [List.getElem?_map, List.getElem?_zip_eq_some, hq, ho', ← hqc])
          (fun j q x hq ha hvi hxC => by
            obtain ⟨w, h1, h2, -⟩ := hco' j q hq (viewIn_inout hvi) (htcp j x ha hxC)
            have h1' : outs[j]? = some w := by simpa [List.getElem?_map] using h1
            refine ⟨w, ?_, h2⟩
            simp [List.getElem?_map, List.getElem?_zip_eq_some, hq, h1', viewIn_inout hvi])
          (fun j q g caps hq ha hqi hat => by
            obtain ⟨vs', h1, h2⟩ := hpo j q.name g _ (by simp [List.getElem?_map, hq]) hat
            refine ⟨vs', ?_, h2⟩
            simp [List.getElem?_map, List.getElem?_zip_eq_some, hq, h1, hqi])
        obtain ⟨hrel, hm⟩ := wbc_rel hp h hc hv hf hk hq hLN hstep hvb hwb
          (by simp [hlen, hol]) hco' hvc s hs ho
        simp only [Res.catchThen, failV, failHandler, bind_apply, writeBack_exp, throw_apply, Res.andThen, Ref.copyEnd]
        exact Sim.strongErr hrel hm rfl
      · rw [if_pos hw] at hr
        have : failHandler c f e s = .err e s := by
          cases e <;> simp_all [Sig.weak, failHandler]
        simp only [Res.catchThen, this, Res.andThen]
        cases e' <;> simp only [Ref.copyEnd]
        all_goals first
          | exact Sim.weakErr hw hr ho
          | exact Sim.weakErr hw hr (by rw [copyOuts_out]; exact ho)

theorem sim_callFn_fn (h1 : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false) (h2 : builtin c vs = none)
    (h3 : p.fns[c.callee]? = some f) (_ : YanCore.InvokeLoop p s.env f vs s r)
    (ih : MInvoke p s.env f vs s r) :
    MCall p st c (r.catchThen (failHandler c f) (callRet c)) := fun ρ G later hp h hk hq hc => by
  rcases evalArgs_ren hp h c.args with ⟨v, e1, e2⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨ht, hpc, hen, hve, hvb⟩ := call_pre hp h hc hv h3 hk hq (fun y hy => List.mem_append_left _ hy) e1
      fun y hy => List.mem_append_left _ hy
    obtain ⟨hmv, hem⟩ := call_mv hp h.inv hc hv h3 ht.conv
    obtain ⟨r', h4, hr, hrs, hco⟩ := ih _ (callSt p ρ G f c) hp (hp.fns _ _ h3) ht h.inv.clean hpc hen hve h.out hmv hem
    refine ⟨_, .fn e2 hv (by rw [builtin_ren hv]; exact h2) (by rw [Call.ren_callee hv]; exact h3)
      (liveArgs_ren hp h.inv fun y hy => List.mem_append_left _ (List.mem_append.2 (.inr hy)))
      (by rw [targets_ptr h.inv hc hv h3]; exact h4), ?_⟩
    have hvc := callSt_vcall (views_invokeLoop h4 hp (hp.fns _ _ h3))
    refine ⟨(call_simC hp h hc hv h3 hk hq (fun _ hw => hw) e1 hvb (hr.setRview _) (hco.setRview _)
        (by rw [Res.setRview_st]; exact hvc)).monoL msub,
      callRes_noBec hr.noBec, fun _ => RetOk.copyEnd (retOk_fn (Fn.clean_nodup (hp.fns _ _ h3)) hve hrs) ?_⟩
    exact retEntry_notCopy hp h hc hv h3 hvb
  · cases h1

/-! ## The simulation: blocks, join points, statements -/

theorem SigRel.noJump (h : SigRel e e') (hj : ∀ k a, e ≠ .jump k a) : ∀ k a, e' ≠ .jump k a := by
  intro k a e2
  subst e2
  cases e <;> simp only [SigRel] at h
  all_goals first | (obtain ⟨w', h⟩ := h; cases h) | (cases h <;> exact hj _ _ rfl)

/-- A strong error of the copy semantics, simulated: the same signal and related states. -/
theorem Sim.strong {r' : Res α} (hs : Sim p L ρ G (.err e s) r') (hw : e.weak = false) :
    ∃ t, r' = .err e t ∧ Rel p L ρ s t ∧ Mono p ρ G t := by
  obtain ⟨h1, h2⟩ := hs
  cases r' with
  | ok => exact h1.elim
  | err e' t =>
    obtain ⟨he, hr⟩ := h1
    rw [if_neg (by simp [hw])] at hr
    refine ⟨t, ?_, hr, h2 hw⟩
    cases e <;> simp only [SigRel, Sig.weak] at he hw <;> first | (subst he; rfl) | cases hw

theorem Sim.okInv {r' : Res α} (hs : Sim p L ρ G (.ok a s) r') : ∃ t, r' = .ok a t ∧ Rel p L ρ s t ∧ Mono p ρ G t := by
  obtain ⟨h1, h2⟩ := hs
  cases r' with
  | err => exact h1.elim
  | ok a' t => obtain ⟨rfl, hr⟩ := h1; exact ⟨t, rfl, hr, h2 trivial⟩

theorem jpsKeep_of_nil (h : Block.vlets p b = []) : Block.jpsKeep p b = true := by
  simp [Block.jpsKeep, vletsOut_nil h, vkeys]

theorem vlets_head : Stmt.vlets p s ⊆ Block.vlets p (s :: ss) := by
  simp only [Block.vlets]; exact List.subset_append_left _ _

theorem vlets_tail : Block.vlets p ss ⊆ Block.vlets p (s :: ss) := by
  simp only [Block.vlets]; exact List.subset_append_right _ _

theorem loopStep_st_eq (l : String) (r : Res Unit) : (loopStep l r).st = r.st := by
  cases r with
  | ok => rfl
  | err e s =>
    simp only [loopStep]
    cases e <;> simp only [loopHandler] <;> (try split) <;> rfl

/-- After a statement, which makes the views of `s`. -/
theorem Kept.stmt {r : Res Unit} (hp : Good p) (hk : Kept p ρ G P) (hm : Mono p ρ G G') (hi : Inv p L ρ G)
    (hr : Ref.ExecStmt p G (Stmt.ren p ρ s) r) (hG : r.st = G') (hc : Stmt.clean p io s = true)
    (hW : ∀ w ∈ vkeys (Stmt.vlets p s), P w = true) : Kept p ρ G' P := by
  subst hG
  exact hk.step hm hi (by have := (views_execStmt hr hp).all (vmade_srcs_stmt _); exact this.mono (vlets_ren_stmt hi.mvrn _))
    fun w hw => ⟨(vlets_nonnul_stmt s hc w (vkeys_vnames hw)).1, hW w hw⟩

/-- After a block, which makes the views of `b`. -/
theorem Kept.block {r : Res Unit} (hp : Good p) (hk : Kept p ρ G P) (hm : Mono p ρ G G') (hi : Inv p L ρ G)
    (hr : Ref.ExecBlock p G (Block.ren p ρ b) r) (hG : r.st = G') (hc : Block.clean p io b = true)
    (hW : ∀ w ∈ vkeys (Block.vlets p b), P w = true) : Kept p ρ G' P := by
  subst hG
  exact hk.step hm hi (by have := (views_execBlock hr hp).all (vmade_srcs_block _); exact this.mono (vlets_ren_block hi.mvrn _))
    fun w hw => ⟨(vlets_nonnul_block b hc w (vkeys_vnames hw)).1, hW w hw⟩

/-- After a block that makes no views. -/
theorem Kept.blockNil {r : Res Unit} (hp : Good p) (hk : Kept p ρ G P) (hm : Mono p ρ G G') (hi : Inv p L ρ G)
    (hr : Ref.ExecBlock p G (Block.ren p ρ b) r) (hG : r.st = G') (hv : Block.vlets p b = []) : Kept p ρ G' P := by
  subst hG
  exact hk.step (Ls := []) hm hi (by have := (views_execBlock hr hp).all (vmade_srcs_block _); exact this.mono (by have h := vlets_ren_block hi.mvrn b; rwa [hv] at h))
    fun _ h => by simp [vkeys] at h

/-- Where each variable's view entry is the one it had, or none (`DropsOnly`). -/
theorem Kept.sub (hk : Kept p ρ G P) (hm : Mono p ρ G G')
    (hv : ∀ x, p.nul x = false → G'.views[ρ x]? = Option.none ∨ G'.views[ρ x]? = G.views[ρ x]?) : Kept p ρ G' P :=
  fun x hx h => hk x hx (by
    rcases h with h | h
    · exact .inl (by rw [← hm.prho x hx]; exact h)
    · rcases hv x hx with e | e
      · rw [e] at h; cases h
      · exact .inr (by rw [← e]; exact h))

theorem VKept.nil (hq : VKept p ρ G Q) (hi : Inv p L ρ G) (hf : FStep ([] : List (String × String)) G G') :
    VKept p ρ G' Q :=
  (VKept.step (Ls := []) hq hi hf fun _ h => by simp [vnames] at h).imp fun _ _ _ h => by
    rcases h with h | ⟨h, -⟩
    · exact h
    · simp [vkeys] at h

/-- After a block that makes no views. -/
theorem VKept.blockNil {r : Res Unit} (hp : Good p) (hq : VKept p ρ G Q) (hi : Inv p L ρ G)
    (hr : Ref.ExecBlock p G (Block.ren p ρ b) r) (hG : r.st = G') (hv : Block.vlets p b = []) : VKept p ρ G' Q := by
  subst hG
  exact hq.nil hi (by have := (views_execBlock hr hp).all (vmade_srcs_block _); exact this.mono (by have h := vlets_ren_block hi.mvrn b; rwa [hv] at h))

/-- Where each variable's view entry is the one it had, or none (`DropsOnly`). -/
theorem VKept.sub (hq : VKept p ρ G Q)
    (hv : ∀ x, p.nul x = false → G'.views[ρ x]? = none ∨ G'.views[ρ x]? = G.views[ρ x]?) : VKept p ρ G' Q :=
  fun w y e hw hy he e1 => hq w y e hw hy (by
    rcases hv w hw with h | h
    · rw [h] at he; cases he
    · rw [← h]; exact he) e1

/-- After a statement, which makes the views of `s`. -/
theorem VKept.stmt {r : Res Unit} (hp : Good p) (hq : VKept p ρ G Q) (hi : Inv p L ρ G)
    (hr : Ref.ExecStmt p G (Stmt.ren p ρ s) r) (hG : r.st = G') (hc : Stmt.clean p io s = true) :
    VKept p ρ G' fun w y => Q w y ∨ (w ∈ vkeys (Stmt.vlets p s) ∧
      (y ∈ Stmt.vmade p s ∨ ∃ w' ∈ vsrcs (Stmt.vlets p s), Q w' y)) := by
  subst hG
  exact hq.stepM hi (by have := views_execStmt hr hp; exact this.mono (vlets_ren_stmt hi.mvrn _) (vmade_ren_stmt hi.mvrn _))
    (vmade_srcs_stmt s) fun w hw => (vlets_nonnul_stmt s hc w hw).1

/-- After a statement, as `VKept.stmt`, with the order the statement makes its entries in
(`Stmt.vsum`, #3134). -/
theorem VKept.stmtO {r : Res Unit} (hp : Good p) (hq : VKept p ρ G Q) (hi : Inv p L ρ G)
    (hr : Ref.ExecStmt p G (Stmt.ren p ρ s) r) (hG : r.st = G') (hc : Stmt.clean p io s = true) :
    VKept p ρ G' fun w y => Q w y ∨ (w ∈ vkeys (Stmt.vlets p s) ∧
      ((w, y) ∈ (Stmt.vsum p s).made ∨ ∃ w', (w, w') ∈ (Stmt.vsum p s).copy ∧ Q w' y)) := by
  subst hG
  have hW : ∀ w ∈ vnames (Stmt.vlets p s), p.nul w = false := fun w hw => (vlets_nonnul_stmt s hc w hw).1
  have hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y := fun x y hx hy e =>
    hi.inj x y hx hy (by rwa [rn_of hx, rn_of hy] at e)
  exact hq.stepR hi ((views_execStmtR hr hp).mono (vlets_ren_stmt hi.mvrn _) (VSum.Le.refl _))
    (vsum_ren_stmt hi.mvrn hI s hW) (vsum_le_stmt s) (vmade_srcs_stmt s) hW

theorem vlets_assign_mem (hn : (k, k) ∉ Stmt.vlets p (.assign pl r)) (h : (k, y) ∈ Stmt.vlets p (.assign pl r)) :
    k = pl.root ∧ (pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty) = true := by
  simp only [Stmt.vlets, List.mem_append] at h hn
  rcases h with h | h
  · split at h
    · rename_i hc
      obtain ⟨z, hz, e⟩ := List.mem_map.1 h
      cases e
      refine ⟨rfl, ?_⟩
      simp only [hc, Bool.true_and, Bool.not_eq_true']
      exact List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem hz)
    · cases h
  · exact (hn (.inr (copyPairs_self h))).elim

/-- After a statement, as `VKept.stmt`, where a view the statement re-points keeps no entry from
before it. -/
theorem VKept.stmtR0 {r : Res Unit} (hp : Good p) (hq : VKept p ρ G Q) (hi : Inv p L ρ G)
    (hr : Ref.ExecStmt p G (Stmt.ren p ρ s) r) (hG : r.st = G') (hc : Stmt.clean p io s = true) :
    VKept p ρ G' fun w y => (Q w y ∧ w ∉ Stmt.rpk p s) ∨ (w ∈ vkeys (Stmt.vlets p s) ∧
      ((w, y) ∈ (Stmt.vsum p s).made ∨ ∃ w', (w, w') ∈ (Stmt.vsum p s).copy ∧ Q w' y)) := by
  intro w y e hw hy he e1
  rcases hq.stmtO hp hi hr hG hc w y e hw hy he e1 with hQ | hn
  · by_cases hk : w ∈ Stmt.rpk p s
    · right
      by_cases hww : (w, w) ∈ Stmt.vlets p s
      · have hwk : w ∈ vkeys (Stmt.vlets p s) := List.mem_map.2 ⟨_, hww, rfl⟩
        have hws : w ∈ vsrcs (Stmt.vlets p s) := List.mem_map.2 ⟨_, hww, rfl⟩
        refine ⟨hwk, .inr ⟨w, ?_, hQ⟩⟩
        cases s with
        | assign | let_ | assert | rhs => exact mem_vprod.2 ⟨hwk, hws⟩
        | _ => simp [Stmt.rpk] at hk
      cases s with
      | assign pl rh =>
        simp only [Stmt.rpk] at hk
        refine ⟨hk, ?_⟩
        obtain ⟨⟨k0, y0⟩, hm0, rfl⟩ := List.mem_map.1 hk
        obtain ⟨ek, hcond⟩ := vlets_assign_mem hww hm0
        subst hG
        have hcond' : ((Place.ren p ρ pl).path.isEmpty && p.mv (Place.ren p ρ pl).root &&
            !(Rhs.letSrcs p (tyName "StrView") (Rhs.ren p ρ rh)).isEmpty) = true := by
          simp only [Place.ren, List.isEmpty_map, hi.mvrn, letSrcs_ren]; exact hcond
        have hroot : (Place.ren p ρ pl).root = ρ k0 := by
          simp only [Place.ren]; rw [← ek, rn_of hw]
        simp only [Stmt.ren] at hr
        cases hr with
        | assign h1 =>
          rename_i r1
          rw [← hroot] at he
          cases r1 with
          | err x s1 =>
            unfold repoint at he; rw [if_pos hcond'] at he
            simp [Res.eraseView, Res.andThen, Res.record, Res.st] at he
          | ok v t0 =>
            obtain ⟨y', hm', hy'⟩ := repoint_root hp h1 hcond' he
            rw [show Stmt.assign (Place.ren p ρ pl) (Rhs.ren p ρ rh) = Stmt.ren p ρ (.assign pl rh) from rfl] at hm'
            replace hm' := vlets_ren_stmt hi.mvrn _ hm'
            obtain ⟨⟨k1, y1⟩, hm1, e2⟩ := List.mem_map.1 hm'
            simp only [rn2, Prod.mk.injEq] at e2
            have hy1 : y1 ∈ vsrcs (Stmt.vlets p (.assign pl rh)) := List.mem_map.2 ⟨_, hm1, rfl⟩
            have hn1 := (vlets_nonnul_stmt _ hc y1 (vsrcs_vnames hy1)).1
            rw [← e2.2, rn_of hn1] at hy'
            rcases hy' with h' | ⟨e', he', h'⟩
            · rw [show Stmt.assign (Place.ren p ρ pl) (Rhs.ren p ρ rh) = Stmt.ren p ρ (.assign pl rh) from rfl] at h'
              obtain ⟨z, hz, ez⟩ := List.mem_map.1 (vmade_ren_stmt hi.mvrn _ h')
              have hzn := (vlets_nonnul_stmt _ hc z (vsrcs_vnames (vmade_srcs_stmt _ hz))).1
              rw [rn_of hzn] at ez
              have := hi.inj z y hzn hy (ez.trans e1); subst this
              exact .inl (mem_vprod.2 ⟨List.mem_map.2 ⟨_, hm0, rfl⟩, hz⟩)
            · exact .inr ⟨y1, mem_vprod.2 ⟨List.mem_map.2 ⟨_, hm0, rfl⟩, hy1⟩, hq y1 y e' hn1 hy he' (h'.trans e1)⟩
        | simple hcomp _ => simp [Stmt.compound] at hcomp
      | let_ _ _ _ r | assert r | rhs r =>
        obtain ⟨⟨w0, x0⟩, hm0, rfl⟩ := List.mem_map.1 hk
        exact (hww (by simp only [Stmt.vlets]; first | exact List.mem_append_right _ (copyPairs_self hm0) | exact copyPairs_self hm0)).elim
      | _ => simp [Stmt.rpk] at hk
    · exact .inl ⟨hQ, hk⟩
  · exact .inr hn

/-- As `VKept.stmtR0`, for a run that ends normally or with a `jump`: an `if` or `match` copies only
what such runs of it may (`Stmt.csum`, #3854). -/
theorem VKept.stmtR {r : Res Unit} (hp : Good p) (hq : VKept p ρ G Q) (hi : Inv p L ρ G)
    (hr : Ref.ExecStmt p G (Stmt.ren p ρ s) r) (hcr : Ref.Cont r) (hG : r.st = G') (hc : Stmt.clean p io s = true) :
    VKept p ρ G' fun w y => (Q w y ∧ w ∉ Stmt.rpk p s) ∨ (w ∈ vkeys (Stmt.vlets p s) ∧
      ((w, y) ∈ (Stmt.vsum p s).made ∨ ∃ w', (w, w') ∈ (Stmt.csum p s).copy ∧ Q w' y)) := by
  cases hb : Stmt.branches s
  · rw [csum_simple hb]; exact hq.stmtR0 hp hi hr hG hc
  subst hG
  have hW : ∀ w ∈ vnames (Stmt.vlets p s), p.nul w = false := fun w hw => (vlets_nonnul_stmt s hc w hw).1
  have hI : ∀ x y, p.nul x = false → p.nul y = false → rn p ρ x = rn p ρ y → x = y := fun x y hx hy e =>
    hi.inj x y hx hy (by rwa [rn_of hx, rn_of hy] at e)
  have hv := vsum_ren_stmt hi.mvrn hI s hW
  have hf := views_execStmtC hr hp hcr
  have hk : Stmt.rpk p s = [] := by cases s <;> first | rfl | cases hb
  refine (hq.stepR' (S := ⟨(Stmt.vsum p s).made, (Stmt.csum p s).copy⟩)
    (S' := ⟨(Stmt.vsum p (Stmt.ren p ρ s)).made, (Stmt.csum p (Stmt.ren p ρ s)).copy⟩) hi
    ((views_execStmtR hr hp).mono (vlets_ren_stmt hi.mvrn _) (VSum.Le.refl _)).1
    (fun k e hk' he => (hf.2 (keyed_ren hi hv (vsum_le_stmt s) hW) k e hk' he).imp_left And.right)
    ⟨hv.1, (csum_ren_stmt hi.mvrn hI s hW).2⟩ ⟨(vsum_le_stmt s).1, (csum_le_stmt s).trans (vsum_le_stmt s).2⟩
    (vmade_srcs_stmt s) hW).imp fun _ _ _ h => h.imp_left fun h => ⟨h, by simp [hk]⟩

/-- The check of a block, as its run of statements needs it. -/
theorem QSeq.block (h : ∃ C, w ∈ C ∧ Block.vkeepsB p later C y b = true) : QSeq p (blockJps b) later b w y := by
  obtain ⟨C, hw, h⟩ := h
  simp only [Block.vkeepsB, Bool.and_eq_true] at h
  exact ⟨C, hw, h.1, h.2⟩

/-- The check of a statement, from the check of the run it starts. -/
theorem QSeq.head (h : QSeq p jps later (s :: ss) w y) :
    ∃ C, w ∈ C ∧ Stmt.vkeep p (Block.names ss ++ jpsNames jps ++ later) C y s = true := by
  obtain ⟨C, hw, h, -⟩ := h
  simp only [Block.vkeeps, Bool.and_eq_true] at h
  exact ⟨C, hw, by rw [List.append_assoc]; exact h.1⟩

theorem jkeeps_tail (h : Block.jkeeps p jps later C y (s :: ss) = true) :
    Block.jkeeps p jps later (Stmt.vnext p C s) y ss = true := by
  simp only [Block.jkeeps, Bool.and_eq_true] at h; exact h.2

/-- Where the statement may jump, the join points keep `y` while a view of the group it leaves is
still to be read. -/
theorem jkeeps_head (h : Block.jkeeps p jps later C y (s :: ss) = true) (hj : Stmt.mayJump s = true)
    (hw : w ∈ Stmt.vnext p C s) (hn : w ∈ Block.names ss ++ jpsNames jps ++ later) : jpsKeepSrc y jps = true := by
  simp only [Block.jkeeps, hj, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine h.1.resolve_left fun h' => ?_
  rw [List.any_eq_true.2 ⟨w, hn, decide_eq_true hw⟩] at h'; cases h'

/-- Past a statement that makes no views. -/
theorem rpk_nil (h : Stmt.vlets p s = []) : Stmt.rpk p s = [] := by
  cases s <;> simp only [Stmt.rpk]
  case assign pl r => rw [h]; rfl
  all_goals simp only [Stmt.vlets, List.append_eq_nil_iff] at h; simp [vkeys, h]

theorem mem_vnext_of (hw : w ∈ C) (hr : w ∉ Stmt.rpk p s) : w ∈ Stmt.vnext p C s := by
  simp only [Stmt.vnext, List.mem_append, List.mem_filter, Bool.not_eq_true']
  exact .inl ⟨hw, Bool.eq_false_iff.2 fun h => hr (List.contains_iff_mem.1 h)⟩

/-- Past a statement that re-points no view. -/
theorem QSeq.skipR (hv : Stmt.rpk p s = []) (h : QSeq p jps later (s :: ss) w y) : QSeq p jps later ss w y := by
  obtain ⟨C, hw, h, hj⟩ := h
  simp only [Block.vkeeps, Bool.and_eq_true] at h
  exact ⟨Stmt.vnext p C s, mem_vnext_of hw (by rw [hv]; simp), h.2, jkeeps_tail hj⟩

theorem QSeq.skip (hv : Stmt.vlets p s = []) (h : QSeq p jps later (s :: ss) w y) : QSeq p jps later ss w y :=
  h.skipR (rpk_nil hv)

/-- A view in the group of a view a statement copies is in the group the statement leaves. -/
theorem mem_vcar_copy (hk : w ∈ vkeys (Stmt.vlets p s)) (hw'' : (w, w') ∈ (Stmt.csum p s).copy) (hwC : w' ∈ C) :
    w ∈ Stmt.vcar p C s := by
  unfold Stmt.vcar
  cases hb : Stmt.branches s
  · rw [csum_simple hb] at hw''
    have hw' : w' ∈ vsrcs (Stmt.vlets p s) := (mem_vprod.1 ((vsum_le_stmt s).2 hw'')).2
    rw [if_neg (by simp), show (vsrcs (Stmt.vlets p s)).any (· ∈ C) = true from List.any_eq_true.2 ⟨w', hw', by simpa using hwC⟩,
      if_pos rfl]
    exact hk
  · rw [if_pos rfl]
    exact List.mem_map.2 ⟨(w, w'), List.mem_filter.2 ⟨hw'', decide_eq_true hwC⟩, rfl⟩

/-- Past a statement: a view that was there keeps its group, with the views the statement made from
it; a view the statement made is checked by `Block.vsrcOk`, or joins the group of the view it was
made from. -/
theorem QSeq.tail (hsv : Block.vsrcOk p later jps (s :: ss) = true) (hne : w ≠ y)
    (h : (QSeq p jps later (s :: ss) w y ∧ w ∉ Stmt.rpk p s) ∨ (w ∈ vkeys (Stmt.vlets p s) ∧
      ((w, y) ∈ (Stmt.vsum p s).made ∨ ∃ w', (w, w') ∈ (Stmt.csum p s).copy ∧ QSeq p jps later (s :: ss) w' y))) :
    QSeq p jps later ss w y := by
  rcases h with ⟨⟨C, hw, h, hj⟩, hr⟩ | ⟨hk, hy | ⟨w', hw'', C, hwC, h, hj⟩⟩
  · simp only [Block.vkeeps, Bool.and_eq_true] at h
    exact ⟨Stmt.vnext p C s, mem_vnext_of hw hr, h.2, jkeeps_tail hj⟩
  · simp only [Block.vsrcOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hsv
    obtain ⟨⟨h1, -⟩, h3⟩ := (hsv.2 (w, y) hy).resolve_left fun h => hne h.symm
    exact ⟨[w], List.mem_singleton_self _, h1, h3⟩
  · simp only [Block.vkeeps, Bool.and_eq_true] at h
    exact ⟨Stmt.vnext p C s, List.mem_append_right _ (mem_vcar_copy hk hw'' hwC), h.2, jkeeps_tail hj⟩

/-- Where a statement jumps: the join points keep each source of a view it leaves that is still to
be read, by the rest of the run once the join point body ends, by the bodies or by `later`. -/
theorem QSeq.jumpKeep (hsv : Block.vsrcOk p later jps (s :: ss) = true) (hj : Stmt.mayJump s = true) (hne : w ≠ y)
    (h : (QSeq p jps later (s :: ss) w y ∧ w ∉ Stmt.rpk p s) ∨ (w ∈ vkeys (Stmt.vlets p s) ∧
      ((w, y) ∈ (Stmt.vsum p s).made ∨ ∃ w', (w, w') ∈ (Stmt.csum p s).copy ∧ QSeq p jps later (s :: ss) w' y)))
    (hw : w ∈ Block.names ss ++ jpsNames jps ++ later) : jpsKeepSrc y jps = true := by
  rcases h with ⟨⟨C, hwC, -, h⟩, hr⟩ | ⟨hk, hy | ⟨w', hw'', C, hwC, -, h⟩⟩
  · exact jkeeps_head h hj (mem_vnext_of hwC hr) hw
  · simp only [Block.vsrcOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hsv
    obtain ⟨⟨-, h2⟩, -⟩ := (hsv.2 (w, y) hy).resolve_left fun h => hne h.symm
    rcases h2 with (h2 | h2) | h2
    · rw [hj] at h2; cases h2
    · rw [List.contains_iff_mem.2 hw] at h2; cases h2
    · exact h2
  · exact jkeeps_head h hj (List.mem_append_right _ (mem_vcar_copy hk hw'' hwC)) hw

theorem sim_execBlock_mk (_ : YanCore.ExecSeq p (blockJps b) st b r) (ih : MSeq p (blockJps b) st b r) :
    MBlock p st b r := fun ρ G io later hp h hk hq hc hv hsv => by
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io later hp
    (h.mono fun x hx => by
      simp only [List.mem_append] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact .inl hx
      · exact .inl (jpsNames_block b hx)
      · exact .inr hx)
    (hk.imp fun x hx => by rw [hx, jpsNoWriteK_block b hx]; rfl) (hq.imp fun _ _ _ h => QSeq.block h) hc
    (by simpa only [Block.jpsKeep, List.all_eq_true] using hv) (jpsOk_block b hc) hsv
  exact ⟨r', .mk (by rw [blockJps_ren]; exact h1), hs, hb.mono Bec.block⟩

theorem QSeq.unblock (h : QSeq p (blockJps b) later b w y) : ∃ C, w ∈ C ∧ Block.vkeepsB p later C y b = true := by
  obtain ⟨C, hw, h1, h2⟩ := h
  exact ⟨C, hw, by simp only [Block.vkeepsB, h1, h2, Bool.and_self]⟩

/-- A block's run, seen as the run of its statements under its own join points. -/
theorem MSeq_of_MBlock (ih : MBlock p st b r) : MSeq p (blockJps b) st b r :=
  fun ρ G io later hp h hk hq hc hv _ hsv => by
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io later hp
    (h.mono fun x hx => by
      simp only [List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inl hx)
      · exact .inr hx)
    (hk.imp fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.1)
    (hq.imp fun _ _ _ h => QSeq.unblock h) hc
    (by simpa only [Block.jpsKeep, List.all_eq_true] using hv) hsv
  cases h1 with
  | mk h1 => exact ⟨r', by rw [blockJps_ren] at h1; exact h1, hs, hb.mono Bec.unblock⟩

theorem sim_execSeq_nil : MSeq p jps st [] (.ok () st) := fun ρ G _ _ _ h _ _ _ _ _ _ =>
  ⟨_, by simp only [Block.ren]; exact .nil, Sim.ok (h.mono msub) Mono.refl, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem Kept.seqTail (hk : Kept p ρ G (fun x => Block.noWriteK p x (s :: ss) && jpsNoWriteK p x jps)) :
    Kept p ρ G (fun x => Block.noWriteK p x ss && jpsNoWriteK p x jps) :=
  hk.imp fun x hx => by simp only [Block.noWriteK, Bool.and_eq_true] at hx ⊢; exact ⟨hx.1.2, hx.2⟩

theorem Kept.seqHead (hk : Kept p ρ G (fun x => Block.noWriteK p x (s :: ss) && jpsNoWriteK p x jps)) :
    Kept p ρ G (fun x => Stmt.noWriteK p x s) :=
  hk.imp fun x hx => by simp only [Block.noWriteK, Bool.and_eq_true] at hx; exact hx.1.1

theorem Kept.seqJps (hk : Kept p ρ G (fun x => Block.noWriteK p x ss && jpsNoWriteK p x jps)) :
    Kept p ρ G (fun x => jpsNoWriteK p x jps) :=
  hk.imp fun x hx => by simp only [Bool.and_eq_true] at hx; exact hx.2

theorem vsrcOk_head (h : Block.vsrcOk p later jps (s :: ss) = true) :
    Stmt.vsrcOk p (Block.names ss ++ jpsNames jps ++ later) s = true := by
  simp only [Block.vsrcOk, Bool.and_eq_true] at h; exact h.1.1

theorem vsrcOk_tail (h : Block.vsrcOk p later jps (s :: ss) = true) : Block.vsrcOk p later jps ss = true := by
  simp only [Block.vsrcOk, Bool.and_eq_true] at h; exact h.1.2

theorem sim_execSeq_jp (h1 : s.isJp = true) (_ : YanCore.ExecSeq p jps st ss r) (ih : MSeq p jps st ss r) :
    MSeq p jps st (s :: ss) r := fun ρ G io later hp h hk hq hc hv hj hsv => by
  simp only [Block.clean, Bool.and_eq_true] at hc
  have hsn : Stmt.rpk p s = [] := by
    cases s with
    | jp => rfl
    | _ => simp [Stmt.isJp] at h1
  obtain ⟨r', h2, hs, hb⟩ := ih ρ G io later hp (h.mono msub) hk.seqTail (hq.imp fun _ _ _ h => h.skipR hsn) hc.1.2
    (fun x hx => hv x (vkeys_mono vletsOut_tail hx)) hj (vsrcOk_tail hsv)
  exact ⟨r', by simp only [Block.ren]; exact .jp (by rw [isJp_ren]; exact h1) h2, hs, hb.mono Bec.seqTail⟩

theorem sim_execSeq_ok (h1 : s.isJp = false) (_ : YanCore.ExecStmt p st s (.ok () s1))
    (_ : YanCore.ExecSeq p jps s1 ss r) (ih1 : MStmt p st s (.ok () s1)) (ih2 : MSeq p jps s1 ss r) :
    MSeq p jps st (s :: ss) r := fun ρ G io later hp h hk hq hc hv hj hsv => by
  simp only [Block.clean, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ G io (Block.names ss ++ jpsNames jps ++ later) hp (h.mono msub) hk.seqHead
    (hq.imp fun _ _ _ h => h.head) hc.1.1 (vsrcOk_head hsv)
  obtain ⟨t, rfl, hr, hm⟩ := hs1.okInv
  have hk1 : Kept p ρ t (fun x => Block.noWriteK p x ss && jpsNoWriteK p x jps) :=
    hk.seqTail.stmt hp hm h.inv h2 rfl hc.1.1 fun w hw => by
      simp only [Bool.and_eq_true]; exact ⟨hc.2 w hw, hv w (vkeys_mono (vletsOut_head h1) hw)⟩
  obtain ⟨r', h3, hs, hb⟩ := ih2 ρ t io later hp hr hk1
    ((hq.stmtR hp h.inv h2 cont_ok rfl hc.1.1).impNe hr.inv fun _ _ _ hne h => QSeq.tail hsv hne h) hc.1.2
    (fun x hx => hv x (vkeys_mono vletsOut_tail hx)) hj (vsrcOk_tail hsv)
  exact ⟨r', by simp only [Block.ren]; exact .ok (by rw [isJp_ren]; exact h1) h2 h3, hs.mono hm,
    hb.mono Bec.seqTail⟩

theorem sim_execSeq_err (h1 : s.isJp = false) (_ : YanCore.ExecStmt p st s (.err e s1))
    (h3 : ∀ k a, e ≠ .jump k a) (ih : MStmt p st s (.err e s1)) :
    MSeq p jps st (s :: ss) (.err e s1) := fun ρ G io later hp h hk hq hc _ _ hsv => by
  simp only [Block.clean, Bool.and_eq_true] at hc
  obtain ⟨r1, h2, hs, hb⟩ := ih ρ G io (Block.names ss ++ jpsNames jps ++ later) hp (h.mono msub) hk.seqHead
    (hq.imp fun _ _ _ h => h.head) hc.1.1 (vsrcOk_head hsv)
  cases r1 with
  | ok => exact hs.1.elim
  | err e' t =>
    exact ⟨_, by simp only [Block.ren]; exact .err (by rw [isJp_ren]; exact h1) h2 (SigRel.noJump hs.1.1 h3),
      hs.monoL msub, hb.mono Bec.seqHead⟩

theorem sim_execSeq_jumpOk (h1 : s.isJp = false) (hx : YanCore.ExecStmt p st s (.err (.jump k args) s1))
    (_ : YanCore.RunJp p jps s1 k args (.ok () s2)) (_ : YanCore.ExecSeq p jps s2 ss r)
    (ih1 : MStmt p st s (.err (.jump k args) s1)) (ih2 : MJp p jps s1 k args (.ok () s2))
    (ih3 : MSeq p jps s2 ss r) : MSeq p jps st (s :: ss) r := fun ρ G io later hp h hk hq hc hv hj hsv => by
  simp only [Block.clean, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ G io (Block.names ss ++ jpsNames jps ++ later) hp (h.mono msub) hk.seqHead
    (hq.imp fun _ _ _ h => h.head) hc.1.1 (vsrcOk_head hsv)
  obtain ⟨t1, rfl, hr1, hm1⟩ := hs1.strong rfl
  have hk1 : Kept p ρ t1 (fun x => Block.noWriteK p x ss && jpsNoWriteK p x jps) :=
    hk.seqTail.stmt hp hm1 h.inv h2 rfl hc.1.1 fun w hw => by
      simp only [Bool.and_eq_true]; exact ⟨hc.2 w hw, hv w (vkeys_mono (vletsOut_head h1) hw)⟩
  have hq1 : VKept p ρ t1 (QSeq p jps later ss) :=
    (hq.stmtR hp h.inv h2 cont_jump rfl hc.1.1).impNe hr1.inv fun _ _ _ hne h => QSeq.tail hsv hne h
  obtain ⟨r2, h3, hs2, -, hd⟩ := ih2 ρ t1 io (Block.names ss ++ later) hp (hr1.mono msub) hk1.seqJps
    ((hq.stmtR hp h.inv h2 cont_jump rfl hc.1.1).impNe hr1.inv fun _ _ _ hne h hw => QSeq.jumpKeep hsv (mayJump_of_exec hx) hne h (by
      simp only [List.mem_append, or_assoc] at hw ⊢
      rcases hw with hw | hw | hw
      · exact .inr (.inl hw)
      · exact .inl hw
      · exact .inr (.inr hw))) hj
  obtain ⟨t2, rfl, hr2, hm2⟩ := hs2.okInv
  obtain ⟨r', h4, hs, hb⟩ := ih3 ρ t2 io later hp (hr2.mono msub) (hk1.sub hm2 (hd t2 rfl))
    (hq1.sub (hd t2 rfl)) hc.1.2 (fun x hx => hv x (vkeys_mono vletsOut_tail hx)) hj (vsrcOk_tail hsv)
  exact ⟨r', by simp only [Block.ren]; exact .jumpOk (by rw [isJp_ren]; exact h1) h2 h3 h4,
    hs.mono (hm1.trans hm2), hb.mono Bec.seqTail⟩

theorem sim_execSeq_jumpErr (h1 : s.isJp = false) (hx : YanCore.ExecStmt p st s (.err (.jump k args) s1))
    (_ : YanCore.RunJp p jps s1 k args (.err e s2))
    (ih1 : MStmt p st s (.err (.jump k args) s1)) (ih2 : MJp p jps s1 k args (.err e s2)) :
    MSeq p jps st (s :: ss) (.err e s2) := fun ρ G io later hp h hk hq hc hv hj hsv => by
  simp only [Block.clean, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ G io (Block.names ss ++ jpsNames jps ++ later) hp (h.mono msub) hk.seqHead
    (hq.imp fun _ _ _ h => h.head) hc.1.1 (vsrcOk_head hsv)
  obtain ⟨t1, rfl, hr1, hm1⟩ := hs1.strong rfl
  have hk1 : Kept p ρ t1 (fun x => Block.noWriteK p x ss && jpsNoWriteK p x jps) :=
    hk.seqTail.stmt hp hm1 h.inv h2 rfl hc.1.1 fun w hw => by
      simp only [Bool.and_eq_true]; exact ⟨hc.2 w hw, hv w (vkeys_mono (vletsOut_head h1) hw)⟩
  obtain ⟨r2, h3, hs2, hb, -⟩ := ih2 ρ t1 io later hp (hr1.mono msub) hk1.seqJps
    ((hq.stmtR hp h.inv h2 cont_jump rfl hc.1.1).impNe hr1.inv fun _ _ _ hne h hw => QSeq.jumpKeep hsv (mayJump_of_exec hx) hne h
      (by simp only [List.mem_append, or_assoc] at hw ⊢; exact .inr hw)) hj
  cases r2 with
  | ok => exact hs2.1.elim
  | err =>
    exact ⟨_, by simp only [Block.ren]; exact .jumpErr (by rw [isJp_ren]; exact h1) h2 h3,
      (hs2.mono hm1).monoL msub, hb.mono Bec.seqJps⟩

theorem sim_runJp_unknown (h1 : jps.lookup k = none) : MJp p jps st k args (.err (.jump k args) st) :=
  fun ρ G io _ _ h _ _ _ => ⟨_, .unknown (by rw [lookup_jpsRen, h1]; rfl), Sim.err h Mono.refl,
    BecOk.of_err (fun _ _ _ e => by cases e), fun _ e => by cases e⟩

/-- A join point body's variables are among the join points'. -/
theorem jpsNames_lookup : ∀ {jps : List (String × (List String × Block))} {x : String},
    jps.lookup k = some (ps, body) → x ∈ Block.names body → x ∈ jpsNames jps
  | [], _, h, _ => by simp [List.lookup] at h
  | (k', j) :: jps, x, h, hx => by
    rw [lookup_cons'] at h
    simp only [jpsNames, List.flatMap_cons, List.mem_append] at hx ⊢
    split at h
    · cases h; exact .inl hx
    · exact .inr (jpsNames_lookup h hx)

theorem bind_rel {ps : List String} (hp : Good p) (h : Rel p L ρ st G) (hn : ∀ x ∈ ps, p.nul x = false)
    (hk : ∀ x ∈ ps, Free p L ρ G x) (args : List Value) :
    Rel p L ρ (bindSt (ps.zip args) st) (bindT ((ps.map (rn p ρ)).zip args) G) ∧
      Mono p ρ G (bindT ((ps.map (rn p ρ)).zip args) G) := by
  have hb : ∀ b ∈ ps.zip args, p.nul b.1 = false := fun b hb => hn _ (List.of_mem_zip hb).1
  have he : ∀ b ∈ ps.zip args, Free p L ρ G b.1 := fun b hb => hk _ (List.of_mem_zip hb).1
  rw [← renB_zip]
  exact bindT_rel hp h _ hb he

theorem Kept.jp (hk : Kept p ρ G (fun x => jpsNoWriteK p x jps)) (hq : VKept p ρ G (QLive N fun y => jpsKeepSrc y jps))
    (hL : ∀ w, L w → w ∈ N) (h1 : jps.lookup k = some (ps, body)) (hn : ∀ x ∈ ps, p.nul x = false) :
    (∀ x ∈ ps, Free p L ρ G x) ∧ Kept p ρ G (fun x => Block.noWriteK p x body) := by
  refine ⟨fun x hx => ?_, hk.imp fun x hx => (jpsNoWriteK_lookup h1 hx).2⟩
  cases e : jpsNoWriteK p x jps
  · exact hk.freeLive hq (hn x hx) e (by
      cases e' : jpsKeepSrc x jps
      · rfl
      · have := jpsNoWrite_of_noWriteK e; rw [jpsNoWrite_of_keepSrc e'] at this; cases this) hL
  · have := (jpsNoWriteK_lookup h1 e).1
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at this
    exact (this x hx rfl).elim

/-- A join point body, run where the join points keep each source of a view still to be read. -/
theorem VKept.jp (hq : VKept p ρ G (QLive (jpsNames jps ++ later) fun y => jpsKeepSrc y jps))
    (h1 : jps.lookup k = some (ps, body)) :
    VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Block.vkeepsB p (jpsNames jps ++ later) C y body = true) :=
  hq.imp fun w _ _ hQ => ⟨[w], List.mem_singleton_self _, vkeepsB_of fun hw => by
    refine jpsKeepSrc_lookup h1 (hQ ?_)
    rcases List.mem_append.1 hw with hw | hw
    · exact List.mem_append_left _ (jpsNames_lookup h1 hw)
    · exact hw⟩

theorem dropViews_get {ks : List String} {t : St} {k : String} : (dropViews ks t).views[k]? = if k ∈ ks then none else t.views[k]? :=
  eraseAll_get ks t.views k

theorem dropViews_sub {ks : List String} {t : St} {k : String} {e : String × Nat × Nat} (h : (dropViews ks t).views[k]? = some e) : t.views[k]? = some e := by
  rw [dropViews_get] at h; split at h
  · cases h
  · exact h

theorem dropViews_some {ks : List String} {t : St} {k : String} (h : ((dropViews ks t).views[k]?).isSome) : (t.views[k]?).isSome := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h; rw [dropViews_sub he]; rfl

/-- Taking entries off keeps every clause, and a variable without an entry needs none read. -/
theorem Inv.drop {ks : List String} (hi : Inv p L ρ t) (hL : ∀ x, L' x → p.nul x = false → L x ∨ (dropViews ks t).views[ρ x]? = none) :
    Inv p L' ρ (dropViews ks t) where
  range := hi.range
  inj := hi.inj
  clean := hi.clean
  pclean := ⟨hi.pclean.keys, hi.pclean.ptrs⟩
  sync := hi.sync
  pdisj := hi.pdisj
  pinj := hi.pinj
  pnodup := hi.pnodup
  vclean k h := hi.vclean k (dropViews_some h)
  vstr x hx h := hi.vstr x hx (dropViews_some h)
  vsync x hx hl e he := by
    rcases hL x hl hx with h | h
    · exact hi.vsync x hx h e (dropViews_sub he)
    · rw [h] at he; cases he
  vfor x e hx he hf e' he' := hi.vfor x e hx (dropViews_sub he) hf e' (dropViews_sub he')
  vlive x e hx hl he := by
    rcases hL x hl hx with h | h
    · exact hi.vlive x e hx h (dropViews_sub he)
    · rw [h] at he; cases he
  vsrc x e hx he := hi.vsrc x e hx (dropViews_sub he)
  pview x z hx hz := by rw [dropViews_get, hi.pview x z hx hz]; split <;> rfl
  mvk := hi.mvk
  zmv := hi.zmv
  vnself x e hx he := hi.vnself x e hx (dropViews_sub he)

theorem Rel.drop {ks : List String} (hr : Rel p L ρ st t) (hL : ∀ x, L' x → p.nul x = false → L x ∨ (dropViews ks t).views[ρ x]? = none) :
    Rel p L' ρ st (dropViews ks t) :=
  ⟨hr.out, hr.env, hr.nonul, hr.inv.drop hL⟩

theorem Mono.drop {ks : List String} (hm : Mono p ρ G t) : Mono p ρ G (dropViews ks t) :=
  ⟨hm.next, hm.grow, hm.keep, hm.pkeep, hm.prho, hm.wkeep⟩

/-- After a join point body and the drop of the views it binds, each variable's view entry is the
one it had before the body, or none: the body makes views only of variables it binds
(`Block.jpOk`, #3806 item 6). -/
theorem jpDrop_views (hi : Inv p L ρ G) (hf : FStep (Block.vlets p (Block.ren p ρ body)) G t)
    (hc : Block.clean p io body = true) (hl : ∀ w ∈ vkeys (Block.vlets p body), w ∈ Block.locals body)
    (hx : p.nul x = false) :
    (dropViews (loopDrops p (Block.ren p ρ body)) t).views[ρ x]? = none ∨
      (dropViews (loopDrops p (Block.ren p ρ body)) t).views[ρ x]? = G.views[ρ x]? := by
  rw [dropViews_get]
  split
  · exact .inl rfl
  · rename_i hn
    by_cases e : t.views[ρ x]? = G.views[ρ x]?
    · exact .inr e
    · rcases hf.1.2 _ e with h | ⟨h, -⟩
      · have h' := vkeys_mono (vlets_ren_block hi.mvrn body) h
        rw [vkeys_map] at h'
        obtain ⟨w, hw, e'⟩ := List.mem_map.1 h'
        have hwn : p.nul w = false := (vlets_nonnul_block body hc w (vkeys_vnames hw)).1
        rw [rn_of hwn] at e'
        have := hi.inj w x hwn hx e'; subst this
        exact (hn (List.mem_filter.2 ⟨by rw [locals_ren]; exact List.mem_map.2 ⟨w, hl w hw, rn_of hwn⟩,
          decide_eq_true h⟩)).elim
      · exact (h (hi.range x hx)).elim

theorem Sim.dropOk {r r' : Res Unit} (hs : Sim p L ρ G r r') : Sim p L ρ G r (r'.dropOk ks) := by
  obtain ⟨h1, h2⟩ := hs
  cases r' with
  | err => exact ⟨h1, h2⟩
  | ok b t =>
    cases r with
    | err => exact h1.elim
    | ok a s' => exact ⟨⟨h1.1, h1.2.drop fun _ hx _ => .inl hx⟩, fun h => (h2 h).drop⟩

/-- The facts a join point's body runs under. -/
theorem jpOk_parts {N : List String} (h : Block.jpOk p b = true) : Block.jpsKeep p b = true ∧
    (∀ w ∈ vkeys (Block.vlets p b), w ∈ Block.locals b) ∧ Block.vsrcOk p N (blockJps b) b = true := by
  simp only [Block.jpOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, vsrcOk_jp h.2⟩

theorem sim_runJp_done (h1 : jps.lookup k = some (ps, body))
    (_ : YanCore.ExecBlock p (bindSt (ps.zip args) st) body r) (h3 : r.jump? = none)
    (ih : MBlock p (bindSt (ps.zip args) st) body r) : MJp p jps st k args r := fun ρ G io later hp h hk hq hj => by
  obtain ⟨hn, hc, hok⟩ := hj k ps body h1
  obtain ⟨hjk, hl, hsv⟩ := jpOk_parts (N := jpsNames jps ++ later) hok
  obtain ⟨hk1, hk2⟩ := hk.jp hq (fun _ hw => hw) h1 hn
  obtain ⟨hr, hm⟩ := bind_rel hp h hn hk1 args
  obtain ⟨r', h2, hs, hb⟩ := ih ρ _ io (jpsNames jps ++ later) hp
    (hr.mono fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (jpsNames_lookup h1 hx)
      · exact hx)
    (hk2.call hm h.inv (VStep.of_vk ⟨rfl, rfl⟩)) ((hq.jp h1).call (G' := bindT ((ps.map (rn p ρ)).zip args) G) h.inv (VStep.of_vk ⟨rfl, rfl⟩)) hc
    hjk hsv
  refine ⟨_, .done (by rw [lookup_jpsRen, h1]; rfl) h2 (by rw [← hs.1.jump, h3]), (hs.mono hm).dropOk,
    hb.mono (Bec.jp h1), fun t e x hx => ?_⟩
  cases r' with
  | err => cases e
  | ok u t0 =>
    cases e
    exact jpDrop_views (G := bindT ((ps.map (rn p ρ)).zip args) G) hr.inv
      ((views_execBlock h2 hp).all (vmade_srcs_block _)) hc hl hx

theorem sim_runJp_jump (h1 : jps.lookup k = some (ps, body))
    (_ : YanCore.ExecBlock p (bindSt (ps.zip args) st) body (.err (.jump k' a') s))
    (_ : YanCore.RunJp p jps s k' a' r) (ih1 : MBlock p (bindSt (ps.zip args) st) body (.err (.jump k' a') s))
    (ih2 : MJp p jps s k' a' r) : MJp p jps st k args r := fun ρ G io later hp h hk hq hj => by
  obtain ⟨hn, hc, hok⟩ := hj k ps body h1
  obtain ⟨hjk, hl, hsv⟩ := jpOk_parts (N := jpsNames jps ++ later) hok
  obtain ⟨hk1, hk2⟩ := hk.jp hq (fun _ hw => hw) h1 hn
  obtain ⟨hr, hm⟩ := bind_rel hp h hn hk1 args
  obtain ⟨r1, h2, hs1, -⟩ := ih1 ρ _ io (jpsNames jps ++ later) hp
    (hr.mono fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (jpsNames_lookup h1 hx)
      · exact hx)
    (hk2.call hm h.inv (VStep.of_vk ⟨rfl, rfl⟩)) ((hq.jp h1).call (G' := bindT ((ps.map (rn p ρ)).zip args) G) h.inv (VStep.of_vk ⟨rfl, rfl⟩)) hc
    hjk hsv
  obtain ⟨t, rfl, hr1, hm1⟩ := hs1.strong rfl
  have hd : ∀ x, p.nul x = false → (dropViews (loopDrops p (Block.ren p ρ body)) t).views[ρ x]? = none ∨
      (dropViews (loopDrops p (Block.ren p ρ body)) t).views[ρ x]? = G.views[ρ x]? := fun x hx =>
    jpDrop_views (G := bindT ((ps.map (rn p ρ)).zip args) G) hr.inv
      ((views_execBlock h2 hp).all (vmade_srcs_block _)) hc hl hx
  obtain ⟨r', h3, hs, hb, hd'⟩ := ih2 ρ _ io later hp (hr1.drop fun _ hx _ => .inl hx)
    (hk.sub (hm.trans hm1).drop hd) (hq.sub hd) hj
  refine ⟨r', .jump (by rw [lookup_jpsRen, h1]; rfl) h2 h3, hs.mono (hm.trans hm1).drop, hb, fun t' e x hx => ?_⟩
  rcases hd' t' e x hx with h' | h'
  · exact .inl h'
  · rw [h']; exact hd x hx

/-- What a simple statement writes is free for the code after it: no view still to be read
points at it. -/
theorem Kept.freeStmt (hk : Kept p ρ G (fun x => Stmt.noWrite x s))
    (hq : VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Stmt.vkeep p later C y s = true))
    (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms) (h3 : ∀ k ps b, s ≠ .jp k ps b)
    (hy : p.nul y = false) (hP : Stmt.noWrite y s = false) (hL : ∀ w, L w → w ∈ later) : Free p L ρ G y :=
  hk.freeQ hq hy hP fun w _ hl ⟨C, hC, hv⟩ => by
    rw [vkeep_live h1 h2 h3 hv hC (hL w hl)] at hP; cases hP

/-- A `let` binding `x` to a view of `z`: no entry at `z` points at `x`. -/
theorem VKept.letSrc (hq : VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Stmt.vkeep p later C y (.let_ m pat t r) = true))
    (hzn : p.nul z = false) (hx : p.nul x = false) (hxp : x ∈ Pat.names pat) (hz : z ∈ Rhs.letSrcs p t r)
    (he : G.views[ρ z]? = some e) (e1 : e.1 = ρ x) : False :=
  let ⟨_, hC, hv⟩ := hq z x e hzn hx he e1
  vkeep_let_src hv hC hz hxp

theorem vletOk_nul (h : vletOk p (.bind x) t r = true) :
    (Rhs.letSrcs p t r).all (fun y => !p.nul x && !p.nul y) = true := by
  unfold vletOk at h
  refine List.all_eq_true.2 fun y hy => ?_
  have := List.all_eq_true.1 h y hy
  simp only [Bool.and_eq_true] at this ⊢; exact ⟨this.1.2, this.2⟩

theorem vletOk_self (h : vletOk p (.bind x) t r = true) (hx : x ∈ Rhs.letSrcs p t r) : False := by
  unfold vletOk at h
  have := List.all_eq_true.1 h x hx
  simp at this

theorem vassignOk_nul
    (hrp : (pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty) = true)
    (h : vassignOk p pl r = true) :
    (Rhs.letSrcs p (tyName "StrView") r).all (fun y => !p.nul pl.root && !p.nul y) = true := by
  unfold vassignOk at h; rw [hrp] at h
  simp only [Bool.not_true, Bool.false_or] at h
  refine List.all_eq_true.2 fun y hy => ?_
  have := List.all_eq_true.1 h y hy
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at this ⊢
  obtain ⟨⟨hs, -⟩, hn⟩ := this
  rcases hs with rfl | ⟨-, hyn⟩
  · exact ⟨hn, hn⟩
  · exact ⟨hn, hyn⟩

/-- The entry a view `let` of `x`, or an assignment that re-points `x`, records once its right-hand
side ends normally: at `x`'s location, covering chars of its source's string, which are the value
bound, or its only string item where the `let` copies a view into a one-view tuple (#3806 item 2);
the source is a variable of the frame or a foreign location, and not `x` (`hns`, or `hke`
where `x` views itself, as a re-point may). The source of a direct call's entry is a variable passed
in a `from` position or that variable's source, which the frame does not write (`RetOk`). -/
theorem entry_facts {v : Value} (hp : Good p) (h : Rel p L0 ρ st G) (hL : ∀ y ∈ Rhs.names r, L0 y)
    (hc2 : (Rhs.letSrcs p t r).all (fun y => !p.nul x && !p.nul y) = true)
    (hns : p.nul x = false → ∀ z e, p.nul z = false → z ≠ x → z ∈ Rhs.letSrcs p t r → G.views[ρ z]? = some e →
      e.1 ≠ ρ x)
    (h1 : Ref.EvalRhs p G (Rhs.ren p ρ r) (.ok v t')) (hmo : Mono p ρ G t')
    (hro : ∀ c, r = .call c → c.viaVar = false → RetOk (.ok v t' : Res Value))
    (hE : ((letEntry p G t (.bind (rn p ρ x)) (Rhs.ren p ρ r)).or
      (callEntry (.bind (rn p ρ x)) (Rhs.ren p ρ r) t')) = some (k, e))
    (hke : x ∈ Rhs.letSrcs p t r → e.1 ≠ k) :
    p.nul x = false ∧ k = ρ x ∧
      (∃ s0, t'.env[e.1]? = some (.str s0) ∧ e.2.1 ≤ e.2.2 ∧ e.2.2 ≤ s0.length ∧ v.strItem = some (sub s0 e.2.1 e.2.2)) ∧
      ((∃ y, p.nul y = false ∧ e.1 = ρ y) ∨ Foreign p ρ t' e.1) ∧ e.1 ≠ ρ x := by
  cases hl : letEntry p G t (.bind (rn p ρ x)) (Rhs.ren p ρ r) with
  | none =>
    rw [hl, Option.none_or] at hE
    cases r with
    | call c =>
      simp only [callEntry, Rhs.ren] at hE
      split at hE
      · cases hE
      · rename_i hv
        simp only [Bool.not_eq_true] at hv
        obtain ⟨e0, hrv, he0⟩ := Option.map_eq_some_iff.1 hE
        simp only [Prod.mk.injEq] at he0
        obtain ⟨rfl, rfl⟩ := he0
        obtain ⟨s0, hs0, hlo, hhi, hvs⟩ := hro c rfl hv _ _ _ rfl hrv
        obtain ⟨z0, hz0, hsrc⟩ := evalRhs_rsrc (c := Call.ren p ρ c) hp h1 hv rfl hrv
        have hz0' : z0 ∈ Rhs.viewSrcs p (Rhs.ren p ρ (.call c)) := hz0
        rw [viewSrcs_ren] at hz0'
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz0'
        replace hz : z ∈ Rhs.letSrcs p t (.call c) := List.mem_append_left _ hz
        have hok := List.all_eq_true.1 hc2 z hz
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
        obtain ⟨hx, hzn⟩ := hok
        rw [rn_of hx] at hke
        rw [rn_of hzn] at hsrc
        refine ⟨hx, rn_of hx, ⟨s0, hs0, hlo, hhi, hvs⟩, ?_⟩
        rcases hsrc with ⟨h', -⟩ | ⟨e', h', h''⟩
        · refine ⟨.inl ⟨z, hzn, h'⟩, fun he1 => ?_⟩
          by_cases hxz : z = x
          · exact hke (hxz ▸ hz) he1
          · exact hxz (h.inv.inj z x hzn hx (h'.symm.trans he1))
        · refine ⟨?_, fun he1 => ?_⟩
          rotate_left
          · by_cases hxz : z = x
            · exact hke (hxz ▸ hz) he1
            · exact hns hx z e' hzn hxz hz h' (h''.trans he1)
          rcases h.inv.vsrc z e' hzn h' with ⟨y', hy', hy1⟩ | hF
          · exact .inl ⟨y', hy', h''.symm.trans hy1⟩
          · exact .inr (h'' ▸ hmo.foreign hF)
    | _ => simp [callEntry, Rhs.ren] at hE
  | some ke =>
    rw [hl, Option.some_or] at hE
    cases hE
    cases r with
    | call c =>
      cases hz : (Rhs.call c).viewSrc? with
      | none =>
        have := viewSrc_ren (p := p) (ρ := ρ) (.call c)
        rw [hz] at this
        simp only [letEntry, Rhs.ren, Option.map_eq_some_iff] at hl
        obtain ⟨e1, hl, -⟩ := hl
        unfold viewEntry at hl
        simp only [Rhs.ren] at this
        rw [this] at hl; cases hl
      | some z =>
        have hzs : z ∈ Rhs.letSrcs p t (.call c) := by
          rw [letSrcs_call, viewSrcs_some hz]; exact List.mem_singleton_self _
        simp only [letSrcs_call, viewSrcs_some hz, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true'] at hc2
        obtain ⟨hx, hzn⟩ := hc2
        have hz' : (Rhs.call (Call.ren p ρ c)).viewSrc? = some (ρ z) := by
          have := viewSrc_ren (p := p) (ρ := ρ) (.call c)
          rw [hz, Option.map_some, rn_of hzn] at this; exact this
        simp only [letEntry, Rhs.ren, Option.map_eq_some_iff, Prod.mk.injEq] at hl
        obtain ⟨e1, hl, rfl, rfl⟩ := hl
        simp only [Rhs.ren] at h1
        obtain ⟨rfl, s0, hs0, hlo, hhi, rfl⟩ := view_val hz' (h.inv.nnul hp hzn)
          (h.inv.vsync z hzn (hL z (viewSrc_names hz))) (fun vs he => viewArgs_eq hp h.inv hL he) h1 hl
        refine ⟨hx, rn_of hx, ⟨s0, hs0, hlo, hhi, rfl⟩, ?_⟩
        rw [rn_of hx] at hke
        rcases viewEntry_src hz' hl with h' | ⟨e', h', h''⟩
        · refine ⟨.inl ⟨z, hzn, h'⟩, fun he1 => ?_⟩
          by_cases hxz : z = x
          · exact hke (hxz ▸ hzs) he1
          · exact hxz (h.inv.inj z x hzn hx (h'.symm.trans he1))
        · refine ⟨?_, fun he1 => ?_⟩
          rotate_left
          · by_cases hxz : z = x
            · exact hke (hxz ▸ hzs) he1
            · exact hns hx z e' hzn hxz hzs h' (h''.trans he1)
          rcases h.inv.vsrc z e' hzn h' with ⟨y', hy', hy1⟩ | hF
          · exact .inl ⟨y', hy', h''.symm.trans hy1⟩
          · exact .inr (h'' ▸ hmo.foreign hF)
    | atom a =>
      cases a with
      | var z =>
        simp only [letEntry, Rhs.ren, Atom.ren] at hl
        split at hl
        · rename_i hty
          obtain ⟨e1, hze, he⟩ := Option.map_eq_some_iff.1 hl
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hzs : z ∈ Rhs.letSrcs p t (.atom (.var z)) := by simp [Rhs.letSrcs, Rhs.copySrcs, hty]
          have hsrc := List.all_eq_true.1 hc2 z hzs
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hsrc
          obtain ⟨hx, hzn⟩ := hsrc
          rw [rn_of hzn] at hze
          have hev : atomValue p (.var (rn p ρ z)) G = .ok v t' := by
            simp only [Rhs.ren, Atom.ren] at h1
            generalize hrr : Rhs.atom (.var (rn p ρ z)) = rr at h1
            generalize hres : (Res.ok v t' : Res Value) = res at h1
            cases h1 with
            | simple _ => subst hrr; rfl
            | _ => cases hrr
          have ht' := atomValue_st hev
          subst t'
          rw [rn_of hzn] at hev
          have hzv := atomValue_var_inv hev (h.inv.nnul hp hzn)
          obtain ⟨s0, hs0, hlo, hhi, hzs0⟩ := h.inv.vsync z hzn (hL z (by simp [Rhs.names, Atom.names])) e1 hze
          rw [hzv, Option.bind_some] at hzs0
          refine ⟨hx, rn_of hx, ⟨s0, hs0, hlo, hhi, hzs0⟩, h.inv.vsrc z e1 hzn hze, fun he1 => ?_⟩
          by_cases hxz : z = x
          · rw [rn_of hx] at hke; exact hke (hxz ▸ hzs) he1
          · exact hns hx z e1 hzn hxz hzs hze he1
        · cases hl
      | _ => simp [letEntry, Rhs.ren, Atom.ren] at hl
    | tuple as =>
      have hcs := copySrcs_ren (p := p) (ρ := ρ) t (.tuple as)
      simp only [Rhs.ren] at hcs
      simp only [letEntry, Rhs.ren] at hl
      split at hl
      · rename_i z' hz'
        obtain ⟨hk, hze⟩ := holdEntry_some hl
        rw [hcs] at hz'
        obtain ⟨z, rfl, hzs1⟩ : ∃ z, z' = rn p ρ z ∧ Rhs.copySrcs t (.tuple as) = [z] := by
          cases e : Rhs.copySrcs t (.tuple as) with
          | nil => rw [e] at hz'; cases hz'
          | cons z zs =>
            rw [e] at hz'; simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hz'
            obtain ⟨rfl, rfl⟩ := hz'; exact ⟨z, rfl, rfl⟩
        have hzs : z ∈ Rhs.letSrcs p t (.tuple as) := by simp [Rhs.letSrcs, hzs1]
        have hsrc := List.all_eq_true.1 hc2 z hzs
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsrc
        obtain ⟨hx, hzn⟩ := hsrc
        rw [rn_of hzn] at hze
        rw [rn_of hx] at hk; subst hk
        -- the tuple's value and store
        obtain ⟨hev, rfl⟩ : simpleRhs p (Rhs.ren p ρ (.tuple as)) G = .ok v t' ∧ t' = G := by
          generalize hrr : Rhs.ren p ρ (.tuple as) = rr at h1
          generalize hres : (Res.ok v t' : Res Value) = res at h1
          cases h1 with
          | simple hc =>
            subst hrr
            refine ⟨rfl, ?_⟩
            rcases simpleRhs_ren hp h (.tuple as) rfl with ⟨w, -, hw⟩ | ⟨w, w', -, hw⟩
            · rw [hw] at hres; cases hres; rfl
            · rw [hw] at hres; cases hres
          | _ => cases hrr
        simp only [holdEntry] at hl
        simp only [Rhs.ren] at hev
        rw [hev] at hl
        simp only [rn_of hx] at hl
        have hxs : (p.shapes[ρ x]? == some []) = false := h.inv.nnul hp hx
        simp only [matchPat, hxs, Bool.false_eq_true, ↓reduceIte, YanCore.bindEnv, List.foldl_cons,
          List.foldl_nil, getElem?_insert_env, Option.bind_some] at hl
        split at hl
        · rename_i hc
          obtain ⟨s0, hs0, hlo, hhi, hzs0⟩ := h.inv.vsync z hzn (hL z (letSrcs_names hzs)) e hze
          refine ⟨hx, rfl, ⟨s0, hs0, hlo, hhi, by rw [beq_iff_eq.1 hc, rn_of hzn]; exact hzs0⟩,
            h.inv.vsrc z e hzn hze, fun he1 => ?_⟩
          by_cases hxz : z = x
          · exact hke (hxz ▸ hzs) he1
          · exact hns hx z e hzn hxz hzs hze he1
        · cases hl
      · cases hl
    | ctor n fs =>
      have hcs := copySrcs_ren (p := p) (ρ := ρ) t (.ctor n fs)
      simp only [Rhs.ren] at hcs
      simp only [letEntry, Rhs.ren] at hl
      split at hl
      · rename_i z' hz'
        obtain ⟨hk, hze⟩ := holdEntry_some hl
        rw [hcs] at hz'
        obtain ⟨z, rfl, hzs1⟩ : ∃ z, z' = rn p ρ z ∧ Rhs.copySrcs t (.ctor n fs) = [z] := by
          cases e : Rhs.copySrcs t (.ctor n fs) with
          | nil => rw [e] at hz'; cases hz'
          | cons z zs =>
            rw [e] at hz'; simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hz'
            obtain ⟨rfl, rfl⟩ := hz'; exact ⟨z, rfl, rfl⟩
        have hzs : z ∈ Rhs.letSrcs p t (.ctor n fs) := by simp [Rhs.letSrcs, hzs1]
        have hsrc := List.all_eq_true.1 hc2 z hzs
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsrc
        obtain ⟨hx, hzn⟩ := hsrc
        rw [rn_of hzn] at hze
        rw [rn_of hx] at hk; subst hk
        -- the tuple's value and store
        obtain ⟨hev, rfl⟩ : simpleRhs p (Rhs.ren p ρ (.ctor n fs)) G = .ok v t' ∧ t' = G := by
          generalize hrr : Rhs.ren p ρ (.ctor n fs) = rr at h1
          generalize hres : (Res.ok v t' : Res Value) = res at h1
          cases h1 with
          | simple hc =>
            subst hrr
            refine ⟨rfl, ?_⟩
            rcases simpleRhs_ren hp h (.ctor n fs) rfl with ⟨w, -, hw⟩ | ⟨w, w', -, hw⟩
            · rw [hw] at hres; cases hres; rfl
            · rw [hw] at hres; cases hres
          | _ => cases hrr
        simp only [holdEntry] at hl
        simp only [Rhs.ren] at hev
        rw [hev] at hl
        simp only [rn_of hx] at hl
        have hxs : (p.shapes[ρ x]? == some []) = false := h.inv.nnul hp hx
        simp only [matchPat, hxs, Bool.false_eq_true, ↓reduceIte, YanCore.bindEnv, List.foldl_cons,
          List.foldl_nil, getElem?_insert_env, Option.bind_some] at hl
        split at hl
        · rename_i hc
          obtain ⟨s0, hs0, hlo, hhi, hzs0⟩ := h.inv.vsync z hzn (hL z (letSrcs_names hzs)) e hze
          refine ⟨hx, rfl, ⟨s0, hs0, hlo, hhi, by rw [beq_iff_eq.1 hc, rn_of hzn]; exact hzs0⟩,
            h.inv.vsrc z e hzn hze, fun he1 => ?_⟩
          by_cases hxz : z = x
          · exact hke (hxz ▸ hzs) he1
          · exact hns hx z e hzn hxz hzs hze he1
        · cases hl
      · cases hl
    | _ => simp [letEntry, Rhs.ren] at hl

/-- The entry `e` made at `x`'s location once `x` holds the chars `e` covers of its source, which
is not `x`'s location, and while no view still to be read points at `x`. -/
theorem Rel.stampAt (h : Rel p L ρ st G) (hx : p.nul x = false)
    (hy : (∃ y, p.nul y = false ∧ e.1 = ρ y) ∨ Foreign p ρ G e.1)
    (hs : G.env[e.1]? = some (.str s)) (hlo : e.2.1 ≤ e.2.2) (hhi : e.2.2 ≤ s.length)
    (hv : (G.env[ρ x]?).bind Value.strItem = some (sub s e.2.1 e.2.2)) (hne : e.1 ≠ ρ x)
    (hF : ∀ w e', p.nul w = false → L w → G.views[ρ w]? = some e' → e'.1 ≠ ρ x) :
    Rel p L ρ st (Ref.stamp (ρ x) e G) :=
  h.stamp (h.inv.stamp hx hy hs hlo hhi hv hne hF)

/-- What a right-hand side does to its caller's view table: it re-points only the variables it
passes by copy (`Rhs.copyPairs`, #3134). -/
theorem rhs_fstep (hp : Good p) (hi : Inv p L ρ G) {r' : Res Value} (h1 : Ref.EvalRhs p G (Rhs.ren p ρ r) r') :
    FStep ((Rhs.copyPairs p r).map (rn2 p ρ)) G r'.st := by
  have := (views_evalRhs h1 hp).all (copyMade_srcs _)
  rwa [copyPairs_ren hi.mvrn] at this

theorem noWriteC_key (hw : w ∈ vkeys (Rhs.copyPairs p r)) : Rhs.noWriteC p w r = true := by
  obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 hw
  simp only [Rhs.noWriteC, Bool.or_eq_true]; exact .inr (List.any_eq_true.2 ⟨xy, hxy, by simp⟩)

theorem copyFresh_key (h : Rhs.copyFresh p ns r = true) (hw : w ∈ vkeys (Rhs.copyPairs p r)) : w ∉ ns := by
  obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 hw
  have := List.all_eq_true.1 h xy hxy
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  intro hm; simp [hm] at this

theorem copyFresh_src (h : Rhs.copyFresh p ns r = true) (hy : y ∈ vsrcs (Rhs.copyPairs p r)) : y ∉ ns := by
  obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 hy
  have := List.all_eq_true.1 h xy hxy
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  intro hm; simp [hm] at this

/-- A variable a simple statement binds or writes, after the statement's right-hand side: the
right-hand side re-points only the variables it copies, and `y` is none of them nor a variable
whose entry they copy (`Rhs.copyFresh`); a view of what a copied view viewed is kept as the
copied one was (`vkeep_carry`). -/
theorem Kept.freeRhs (hk : Kept p ρ G (fun x => Stmt.noWriteK p x s))
    (hq : VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Stmt.vkeep p later C y s = true)) (hi : Inv p L0 ρ G)
    (hm : Mono p ρ G G') (hf : FStep ((Rhs.copyPairs p r).map (rn2 p ρ)) G G')
    (h1 : ∀ a t e, s ≠ .if_ a t e) (h2 : ∀ a arms, s ≠ .match_ a arms) (h3 : ∀ k ps b, s ≠ .jp k ps b)
    (h4 : ∀ bs, s ≠ .par bs) (h5 : ∀ l b, s ≠ .loop l b) (hcp : Rhs.copyPairs p r ⊆ Stmt.vlets p s) (hrc : r.clean p = true)
    (hW : ∀ w ∈ vkeys (Rhs.copyPairs p r), Stmt.noWriteK p w s = true)
    (hys : y ∉ vsrcs (Rhs.copyPairs p r)) (hy : p.nul y = false)
    (hPK : Stmt.noWriteK p y s = false) (hP : Stmt.noWrite y s = false)
    (hL : ∀ w, L w → w ∈ later) : Free p L ρ G' y := by
  have hn := copyPairs_noOut hrc
  have hk' := hk.step hm hi hf fun w hw => ⟨(hn w (vkeys_vnames hw)).1, hW w hw⟩
  have hq' := hq.step hi hf fun w hw => (hn w hw).1
  refine hk'.freeQ hq' hy hPK fun w _ hl hQ => ?_
  rcases hQ with ⟨C, hC, hv⟩ | ⟨hwk, hys' | ⟨w', hw', C, hC, hv⟩⟩
  · rw [vkeep_live h1 h2 h3 hv hC (hL w hl)] at hP; cases hP
  · exact hys hys'
  · rw [vkeep_carry h1 h2 h3 h4 h5 hv hC (vsrcs_mono hcp hw') (vkeys_mono hcp hwk) (hL w hl)] at hP; cases hP

/-- A `let`, simulated: a view `let` records its entry, which `Inv.stamp` keeps in sync and live, and
so does a `let` that takes a one-view tuple apart, at the name of the view item (`Pat.unpackPairs`):
that name binds the string the tuple's entry covers, and no name it binds is the entry's source,
which the statement keeps (`vkeep_unpack_src`, #3806 item 2). -/
theorem let_sim {r1 r' : Res Value} (hp : Good p) (h : Rel p L0 ρ st G) (hL : ∀ y ∈ Rhs.names r, L0 y)
    (hk : Kept p ρ G (fun x => Stmt.noWriteK p x (.let_ m pat t r)))
    (hq : VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Stmt.vkeep p later C y (.let_ m pat t r) = true))
    (hLq : ∀ w, L w → w ∈ later) (hc2 : vletOk p pat t r = true)
    (hrc : r.clean p = true) (hfr : Rhs.copyFresh p (Pat.names pat) r = true)
    (h1 : Ref.EvalRhs p G (Rhs.ren p ρ r) r') (hs : Sim p L ρ G r1 r')
    (hro : ∀ c, r = .call c → c.viaVar = false → RetOk r') :
    Sim p L ρ G (r1.andThen (letTail p pat))
      ((r'.andThen (letTailT p (Pat.ren p ρ pat))).record
        ((letEntry p G t (Pat.ren p ρ pat) (Rhs.ren p ρ r)).or (callEntry (Pat.ren p ρ pat) (Rhs.ren p ρ r) r'.st))) := by
  have hP : ∀ y, y ∈ Pat.names pat → Stmt.noWrite y (.let_ m pat t r) = false := fun y hyn => by
    simp [Stmt.noWrite, hyn]
  have hPK : ∀ y, y ∈ Pat.names pat → Stmt.noWriteK p y (.let_ m pat t r) = false := fun y hyn => by
    simp [Stmt.noWriteK, hyn]
  have hW : ∀ w ∈ vkeys (Rhs.copyPairs p r), Stmt.noWriteK p w (.let_ m pat t r) = true := fun w hw => by
    have := copyFresh_key hfr hw
    simp [Stmt.noWriteK, this, noWriteC_key hw]
  have hcp : Rhs.copyPairs p r ⊆ Stmt.vlets p (.let_ m pat t r) := by
    simp only [Stmt.vlets]; exact List.subset_append_right _ _
  have hfree : ∀ {t' : St} y, Mono p ρ G t' → FStep ((Rhs.copyPairs p r).map (rn2 p ρ)) G t' →
      p.nul y = false → y ∈ Pat.names pat → Free p L ρ t' y := fun y hm hf hy hyn =>
    hk.freeRhs hq h.inv hm hf (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) hcp hrc hW
      (fun hs => copyFresh_src hfr hs hyn) hy (hPK y hyn) (hP y hyn) hLq
  have hsim : Sim p L ρ G (r1.andThen (letTail p pat)) (r'.andThen (letTailT p (Pat.ren p ρ pat))) :=
    hs.andThenOk fun a _ t' he hr hm => letTailT_sim hp hr pat a fun y hy hyn =>
      hfree y hm (by have := rhs_fstep hp h.inv h1; rw [he] at this; exact this) hy hyn
  cases hE : (letEntry p G t (Pat.ren p ρ pat) (Rhs.ren p ρ r)).or (callEntry (Pat.ren p ρ pat) (Rhs.ren p ρ r) r'.st) with
  | none => rw [Res.record_none]; exact hsim
  | some ke =>
    obtain ⟨k, e⟩ := ke
    cases pat with
    | bind x =>
      cases r' with
      | err e2 s2 => exact hsim
      | ok v t' =>
        obtain ⟨h1', hmo⟩ := hs
        cases r1 with
        | err => simp only [RRel] at h1'
        | ok a st1 =>
          obtain ⟨rfl, hr⟩ := h1'
          have hmo := hmo trivial
          obtain ⟨hx, rfl, ⟨s0, hs0, hlo, hhi, hvs⟩, hy, hne⟩ := entry_facts hp h hL (vletOk_nul hc2)
            (fun hx z e hzn _ hz he e1 => hq.letSrc hzn hx (by simp [Pat.names]) hz he e1) h1 hmo hro hE
            (fun hx' => (vletOk_self hc2 hx').elim)
          have hfr : ∀ y, p.nul y = false → y ∈ Pat.names (.bind x) → Free p L ρ t' y := fun y hy hyn =>
            hfree y hmo (rhs_fstep hp h.inv h1) hy hyn
          have hl := letTailT_sim hp hr (.bind x) a hfr
          simp only [Pat.ren, rn_of hx, letTail_bind hx, letTailT_bind (h.inv.nnul hp hx)] at hl
          simp only [Pat.ren, rn_of hx, Res.andThen, letTail_bind hx, letTailT_bind (h.inv.nnul hp hx), Res.record]
          obtain ⟨⟨-, hr2⟩, hm2⟩ := hl
          exact ⟨⟨rfl, hr2.stampAt hx hy
            (by
              show (Std.HashMap.insert _ (ρ x) _)[e.1]? = _
              rw [getElem?_insert_env, if_neg (fun e => hne e.symm)]; exact hs0) hlo hhi
            (by show ((Std.HashMap.insert _ (ρ x) _)[ρ x]?).bind Value.strItem = _
                rw [getElem?_insert_env, if_pos rfl]; exact hvs) hne
            (hfr x hx (by simp [Pat.names])).2.2⟩, fun _ => hmo.trans ((hm2 trivial).stamp ⟨x, hx, rfl⟩)⟩
    | tuple ps =>
      cases r' with
      | err e2 s2 => exact hsim
      | ok v t' =>
        obtain ⟨h1', hmo⟩ := hs
        cases r1 with
        | err => simp only [RRel] at h1'
        | ok a st1 =>
          obtain ⟨rfl, hr⟩ := h1'
          have hmo := hmo trivial
          -- the pair the pattern takes apart, from a variable `z`
          obtain ⟨z, rfl⟩ : ∃ z, r = .atom (.var z) := by
            cases r with
            | atom a0 =>
              cases a0 with
              | var z => exact ⟨z, rfl⟩
              | _ => simp [letEntry, callEntry, Pat.ren, Rhs.ren, Atom.ren] at hE
            | _ => simp [letEntry, callEntry, Pat.ren, Rhs.ren] at hE
          have hu' := unpackPairs_ren (p := p) (ρ := ρ) t (.tuple ps) (.atom (.var z))
          simp only [Pat.ren, Rhs.ren, Atom.ren, letEntry, callEntry, Option.or_none] at hE
          simp only [Pat.ren, Rhs.ren, Atom.ren] at hu'
          rw [hu'] at hE
          obtain ⟨xz', hxz', hE⟩ := List.exists_of_findSome?_eq_some hE
          obtain ⟨⟨x, z'⟩, hu, rfl⟩ := List.mem_map.1 hxz'
          have hz' := unpackPair_rhs hu; subst z'
          obtain ⟨-, ⟨hxn, -⟩, ⟨hzn, -⟩⟩ := vletOk_unpack hc2 hu
          have hxp : x ∈ Pat.names (.tuple ps) := (unpackPair_names hu).1
          simp only [rn2] at hE
          obtain ⟨hk, hze⟩ := holdEntry_some hE
          rw [rn_of hxn] at hk
          rw [rn_of hzn] at hze
          subst hk
          obtain ⟨hev, rfl⟩ : simpleRhs p (Rhs.ren p ρ (.atom (.var z))) G = .ok a t' ∧ G = t' := by
            generalize hrr : Rhs.ren p ρ (.atom (.var z)) = rr at h1
            generalize hres : (Res.ok a t' : Res Value) = res at h1
            cases h1 with
            | simple hc =>
              subst hrr
              refine ⟨rfl, ?_⟩
              rcases simpleRhs_ren hp h (.atom (.var z)) rfl with ⟨w, -, hw⟩ | ⟨w, w', -, hw⟩
              · rw [hw] at hres; cases hres; rfl
              · rw [hw] at hres; cases hres
            | _ => cases hrr
          simp only [Rhs.ren, Atom.ren] at hev
          simp only [holdEntry, hev] at hE
          -- the names the pattern binds are none of the source's location
          have hmr := matchPat_ren (p := p) (ρ := ρ) (fun x hx => h.inv.nnul hp hx) (.tuple ps) a
          cases hm0 : matchPat p (.tuple ps) a with
          | none =>
            rw [hm0] at hmr; simp only [Pat.ren, Option.map_none] at hmr
            rw [hmr] at hE; cases hE
          | some bs0 =>
            rw [hm0] at hmr; simp only [Pat.ren, Option.map_some] at hmr
            rw [hmr] at hE
            simp only [rn_of hxn, rn_of hzn] at hE
            split at hE
            · rename_i hc
              obtain ⟨s0, hs0, hlo, hhi, hzs0⟩ := h.inv.vsync z hzn (hL z (by simp [Rhs.names, Atom.names])) e hze
              have hnot : ∀ n, n ∈ (renB p ρ bs0).map Prod.fst → e.1 ≠ n := by
                intro n hn e1
                obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
                obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
                have hb0n := matchPat_nonul _ _ _ hm0 b0 hb0
                have hb0p := matchPat_names _ _ _ hm0 b0 hb0
                rw [rn_of hb0n] at e1
                obtain ⟨C, hC, hv⟩ := hq z b0.1 e hzn hb0n hze e1
                exact vkeep_unpack_src hv hC hu hb0p
              have hne : e.1 ≠ ρ x := by
                intro e1
                obtain ⟨C, hC, hv⟩ := hq z x e hzn hxn hze e1
                exact vkeep_unpack_src hv hC hu hxp
              have hfr' : ∀ y, p.nul y = false → y ∈ Pat.names (.tuple ps) → Free p L ρ G y := fun y hy hyn =>
                hfree y hmo (rhs_fstep hp h.inv h1) hy hyn
              have hl := letTailT_sim hp hr (.tuple ps) a hfr'
              simp only [Res.andThen, letTailT, letTail, Pat.ren, hmr, hm0] at hl ⊢
              simp only [Res.record]
              obtain ⟨⟨-, hr2⟩, hm2⟩ := hl
              refine ⟨⟨rfl, hr2.stampAt hxn ((h.inv.vsrc z e hzn hze).imp id (hm2 trivial).foreign) ?_ hlo hhi ?_ hne
                (hfr' x hxn hxp).2.2⟩, fun _ => hmo.trans ((hm2 trivial).stamp ⟨x, hxn, rfl⟩)⟩
              · show (YanCore.bindEnv _ G.env)[e.1]? = _
                rw [bindEnv_keep _ _ fun hm => hnot _ hm rfl]; exact hs0
              · show ((YanCore.bindEnv _ G.env)[ρ x]?).bind Value.strItem = _
                rw [beq_iff_eq.1 hc]; exact hzs0
            · cases hE
    | ctor n fs rest =>
      cases r' with
      | err e2 s2 => exact hsim
      | ok v t' =>
        obtain ⟨h1', hmo⟩ := hs
        cases r1 with
        | err => simp only [RRel] at h1'
        | ok a st1 =>
          obtain ⟨rfl, hr⟩ := h1'
          have hmo := hmo trivial
          -- the pair the pattern takes apart, from a variable `z`
          obtain ⟨z, rfl⟩ : ∃ z, r = .atom (.var z) := by
            cases r with
            | atom a0 =>
              cases a0 with
              | var z => exact ⟨z, rfl⟩
              | _ => simp [letEntry, callEntry, Pat.ren, Rhs.ren, Atom.ren] at hE
            | _ => simp [letEntry, callEntry, Pat.ren, Rhs.ren] at hE
          have hu' := unpackPairs_ren (p := p) (ρ := ρ) t (.ctor n fs rest) (.atom (.var z))
          simp only [Pat.ren, Rhs.ren, Atom.ren, letEntry, callEntry, Option.or_none] at hE
          simp only [Pat.ren, Rhs.ren, Atom.ren] at hu'
          rw [hu'] at hE
          obtain ⟨xz', hxz', hE⟩ := List.exists_of_findSome?_eq_some hE
          obtain ⟨⟨x, z'⟩, hu, rfl⟩ := List.mem_map.1 hxz'
          have hz' := unpackPair_rhs hu; subst z'
          obtain ⟨-, ⟨hxn, -⟩, ⟨hzn, -⟩⟩ := vletOk_unpack hc2 hu
          have hxp : x ∈ Pat.names (.ctor n fs rest) := (unpackPair_names hu).1
          simp only [rn2] at hE
          obtain ⟨hk, hze⟩ := holdEntry_some hE
          rw [rn_of hxn] at hk
          rw [rn_of hzn] at hze
          subst hk
          obtain ⟨hev, rfl⟩ : simpleRhs p (Rhs.ren p ρ (.atom (.var z))) G = .ok a t' ∧ G = t' := by
            generalize hrr : Rhs.ren p ρ (.atom (.var z)) = rr at h1
            generalize hres : (Res.ok a t' : Res Value) = res at h1
            cases h1 with
            | simple hc =>
              subst hrr
              refine ⟨rfl, ?_⟩
              rcases simpleRhs_ren hp h (.atom (.var z)) rfl with ⟨w, -, hw⟩ | ⟨w, w', -, hw⟩
              · rw [hw] at hres; cases hres; rfl
              · rw [hw] at hres; cases hres
            | _ => cases hrr
          simp only [Rhs.ren, Atom.ren] at hev
          simp only [holdEntry, hev] at hE
          -- the names the pattern binds are none of the source's location
          have hmr := matchPat_ren (p := p) (ρ := ρ) (fun x hx => h.inv.nnul hp hx) (.ctor n fs rest) a
          cases hm0 : matchPat p (.ctor n fs rest) a with
          | none =>
            rw [hm0] at hmr; simp only [Pat.ren, Option.map_none] at hmr
            rw [hmr] at hE; cases hE
          | some bs0 =>
            rw [hm0] at hmr; simp only [Pat.ren, Option.map_some] at hmr
            rw [hmr] at hE
            simp only [rn_of hxn, rn_of hzn] at hE
            split at hE
            · rename_i hc
              obtain ⟨s0, hs0, hlo, hhi, hzs0⟩ := h.inv.vsync z hzn (hL z (by simp [Rhs.names, Atom.names])) e hze
              have hnot : ∀ n, n ∈ (renB p ρ bs0).map Prod.fst → e.1 ≠ n := by
                intro n hn e1
                obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
                obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
                have hb0n := matchPat_nonul _ _ _ hm0 b0 hb0
                have hb0p := matchPat_names _ _ _ hm0 b0 hb0
                rw [rn_of hb0n] at e1
                obtain ⟨C, hC, hv⟩ := hq z b0.1 e hzn hb0n hze e1
                exact vkeep_unpack_src hv hC hu hb0p
              have hne : e.1 ≠ ρ x := by
                intro e1
                obtain ⟨C, hC, hv⟩ := hq z x e hzn hxn hze e1
                exact vkeep_unpack_src hv hC hu hxp
              have hfr' : ∀ y, p.nul y = false → y ∈ Pat.names (.ctor n fs rest) → Free p L ρ G y := fun y hy hyn =>
                hfree y hmo (rhs_fstep hp h.inv h1) hy hyn
              have hl := letTailT_sim hp hr (.ctor n fs rest) a hfr'
              simp only [Res.andThen, letTailT, letTail, Pat.ren, hmr, hm0] at hl ⊢
              simp only [Res.record]
              obtain ⟨⟨-, hr2⟩, hm2⟩ := hl
              refine ⟨⟨rfl, hr2.stampAt hxn ((h.inv.vsrc z e hzn hze).imp id (hm2 trivial).foreign) ?_ hlo hhi ?_ hne
                (hfr' x hxn hxp).2.2⟩, fun _ => hmo.trans ((hm2 trivial).stamp ⟨x, hxn, rfl⟩)⟩
              · show (YanCore.bindEnv _ G.env)[e.1]? = _
                rw [bindEnv_keep _ _ fun hm => hnot _ hm rfl]; exact hs0
              · show ((YanCore.bindEnv _ G.env)[ρ x]?).bind Value.strItem = _
                rw [beq_iff_eq.1 hc]; exact hzs0
            · cases hE
    | _ => simp [letEntry, callEntry, Pat.ren] at hE

/-- An assignment that re-points `x`, simulated: the old entry goes once the right-hand side is
read, the write needs no entry at `x` (`Inv.zmv`) and no view still to be read on it, and the new
entry is recorded as a view `let`'s is. -/
theorem repoint_sim {r1 r' : Res Value} (hp : Good p) (h : Rel p L0 ρ st G) (hL : ∀ y ∈ Rhs.names r, L0 y)
    (hq : VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Stmt.vkeep p later C y (.assign pl r) = true))
    (hLq : ∀ w, L w → w ∈ later) (hpl : pl.path.isEmpty = true) (hmv : p.mv pl.root = true)
    (hsn : (Rhs.letSrcs p (tyName "StrView") r).isEmpty = false)
    (hc2 : (Rhs.letSrcs p (tyName "StrView") r).all (fun y => !p.nul pl.root && !p.nul y) = true)
    (hrc : r.clean p = true) (hfr : Rhs.copyFresh p [pl.root] r = true)
    (h1 : Ref.EvalRhs p G (Rhs.ren p ρ r) r') (hs : Sim p L ρ G r1 r')
    (hro : ∀ c, r = .call c → c.viaVar = false → RetOk r') :
    Sim p L ρ G (r1.andThen (assignTail pl))
      (((r'.eraseView (rn p ρ pl.root)).andThen (assignTailT (Place.ren p ρ pl))).record
        (((letEntry p G (tyName "StrView") (.bind (rn p ρ pl.root)) (Rhs.ren p ρ r)).or
          (callEntry (.bind (rn p ρ pl.root)) (Rhs.ren p ρ r) r'.st)).filter fun ke => ke.2.1 != ke.1)) := by
  have hP : Stmt.noWrite pl.root (.assign pl r) = false := by simp [Stmt.noWrite]
  have hx : p.nul pl.root = false := by
    cases hz : Rhs.letSrcs p (tyName "StrView") r with
    | nil => rw [hz] at hsn; cases hsn
    | cons z _ =>
      have hok := List.all_eq_true.1 hc2 z (by rw [hz]; exact List.mem_cons_self ..)
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      exact hok.1
  obtain ⟨h1', hmo⟩ := hs
  cases r' with
  | err e2 s2 =>
    cases r1 with
    | ok => simp only [RRel] at h1'
    | err =>
      have hre : ∀ o (t : St), Res.record o (.err e2 t) = .err e2 t := fun o _ => by rcases o with _ | ⟨_, _⟩ <;> rfl
      simp only [Res.eraseView, Res.andThen, hre]
      refine ⟨?_, fun hs' => (hmo hs').views _⟩
      obtain ⟨hsg, hst⟩ := h1'
      refine ⟨hsg, ?_⟩
      split
      · rw [if_pos ‹_›] at hst; exact hst
      · rw [if_neg ‹_›] at hst; exact hst.eraseView _
  | ok v t' =>
    cases r1 with
    | err => simp only [RRel] at h1'
    | ok a st1 =>
      obtain ⟨rfl, hr⟩ := h1'
      have hmo := hmo trivial
      have hF : FStep ((Rhs.copyPairs p r).map (rn2 p ρ)) G t' := rhs_fstep hp h.inv h1
      have hcp : Rhs.copyPairs p r ⊆ Stmt.vlets p (.assign pl r) := by
        simp only [Stmt.vlets]; exact List.subset_append_right _ _
      have hfree : Free p L ρ { t' with views := t'.views.erase (ρ pl.root) } pl.root := by
        refine ⟨?_, by simp, fun w e hw hl he e1 => ?_⟩
        · cases e : t'.ptrs[ρ pl.root]? with
          | none => rfl
          | some _ => have := (hr.inv.zmv pl.root _ hx e).1; rw [hmv] at this; cases this
        · rcases (hq.step h.inv hF fun z hz => (copyPairs_noOut hrc z hz).1) w pl.root e hw hx (views_erase he) e1
            with ⟨C, hC, hk⟩ | ⟨hwk, hys | ⟨w', hw', C, hC, hk⟩⟩
          · rw [vkeep_live (by intros; simp) (by intros; simp) (by intros; simp) hk hC (hLq w hl)] at hP; cases hP
          · exact copyFresh_src hfr hys (List.mem_singleton_self _)
          · rw [vkeep_carry (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) hk hC (vsrcs_mono hcp hw') (vkeys_mono hcp hwk)
              (hLq w hl)] at hP; cases hP
      have hl := assignTailT_sim hp (hr.eraseView (ρ pl.root)) pl a fun _ => hfree
      rw [rn_of hx]
      show Sim p L ρ G (assignTail pl a st1) ((assignTailT _ a _).record
        (((letEntry p G (tyName "StrView") (.bind (ρ pl.root)) (Rhs.ren p ρ r)).or
          (callEntry (.bind (ρ pl.root)) (Rhs.ren p ρ r) t')).filter fun ke => ke.2.1 != ke.1))
      cases hE : ((letEntry p G (tyName "StrView") (.bind (ρ pl.root)) (Rhs.ren p ρ r)).or
          (callEntry (.bind (ρ pl.root)) (Rhs.ren p ρ r) t')).filter fun ke => ke.2.1 != ke.1 with
      | none => rw [Res.record_none]; exact ⟨hl.1, fun hs => hmo.trans ((Mono.refl.views _).trans (hl.2 hs))⟩
      | some ke =>
        obtain ⟨k, e⟩ := ke
        obtain ⟨hE, hf⟩ := Option.filter_eq_some_iff.1 hE
        obtain ⟨-, rfl, ⟨s0, hs0, hlo, hhi, hvs⟩, hy, hne⟩ := entry_facts (x := pl.root) hp h hL hc2
          (fun _ z e hzn _ hz he e1 => let ⟨_, hC, hk⟩ := hq z pl.root e hzn hx he e1
            vkeep_assign_src hk hC hz hpl hmv) h1 hmo hro (by rw [rn_of hx]; exact hE)
          (fun _ => by simpa using hf)
        obtain ⟨hl1, hl2⟩ := hl
        generalize hA : assignTail pl _ st1 = A at hl1 hl2 ⊢
        generalize hB : assignTailT _ _ _ = B at hl1 hl2 ⊢
        cases A <;> cases B <;> simp only [RRel] at hl1
        · rename_i u s2 u' t2
          obtain ⟨-, hr2⟩ := hl1
          obtain ⟨hv2, he2, hw2⟩ := assignTailT_nil hB (by simpa [Place.ren] using hpl)
          simp only [Place.ren, rn_of hx] at hv2 he2
          have hm2 : Mono p ρ t' t2 := (Mono.refl.views _).trans (hl2 trivial)
          simp only [Res.record]
          refine ⟨⟨rfl, hr2.stampAt hx (hy.imp id hm2.foreign) ?_ hlo hhi (by rw [hv2]; exact hvs) hne
            fun w e' hw hl he' => ?_⟩,
            fun _ => hmo.trans (hm2.stamp ⟨_, hx, rfl⟩)⟩
          · rw [he2 _ hne]; exact hs0
          · rw [hw2] at he'; exact hfree.2.2 w e' hw hl he'
        · simp only [Res.record]; exact ⟨hl1, fun hs => hmo.trans ((Mono.refl.views _).trans (hl2 hs))⟩

theorem sim_execStmt_let (_ : YanCore.EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.let_ m pat t r) (r1.andThen (letTail p pat)) := fun ρ G io later hp h hk hq hc hsv => by
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, hn, hro⟩ := ih ρ G (Stmt.names (.let_ m pat t r) ++ later) hp (h.mono msub)
    (hk.imp fun x hx => by simp only [Stmt.noWriteK, Bool.and_eq_true] at hx; exact hx.2)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC (by mmem hw) with h' | ⟨h', ha⟩
      · replace h' := keepsSrc_noWrite h'; simp only [Stmt.noWrite, Bool.and_eq_true] at h'; exact h'.2
      · exact (vleaf_let h' ha).1) hc.1.1
  exact ⟨_, .let_ h1, let_sim hp h (fun y hy => by simp [Stmt.names, hy]) hk hq (fun _ hw => hw) hc.1.2 hc.1.1 hc.2 h1
    (hs.monoL msub) hro, BecOk.of_err (hn.andThen fun a s => letTail_noBec pat a s)⟩

theorem sim_execStmt_assign (_ : YanCore.EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.assign pl r) (r1.andThen (assignTail pl)) := fun ρ G io later hp h hk hq hc hsv => by
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, hn, hro⟩ := ih ρ G (Stmt.names (.assign pl r) ++ later) hp (h.mono msub)
    (hk.imp fun x hx => by simp only [Stmt.noWriteK, Bool.and_eq_true] at hx; exact hx.2)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC (by mmem hw) with h' | ⟨h', ha⟩
      · replace h' := keepsSrc_noWrite h'; simp only [Stmt.noWrite, Bool.and_eq_true] at h'; exact h'.2
      · exact vleaf_assign h' ha) hc.1.1
  refine ⟨_, .assign h1, ?_, BecOk.of_err (hn.andThen fun a s => assignTail_noBec pl a s)⟩
  have hcond : ((Place.ren p ρ pl).path.isEmpty && p.mv (Place.ren p ρ pl).root &&
      !(Rhs.letSrcs p (tyName "StrView") (Rhs.ren p ρ r)).isEmpty) =
      (pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty) := by
    simp only [Place.ren, List.isEmpty_map, h.inv.mvrn, letSrcs_ren]
  unfold repoint
  by_cases hrp : (pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty) = true
  · rw [if_pos (hcond.trans hrp)]
    have hc2 := vassignOk_nul hrp hc.1.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrp
    obtain ⟨⟨hpl, hmv⟩, hsn⟩ := hrp
    exact repoint_sim hp h (fun y hy => by simp [Stmt.names, hy]) hq (fun _ hw => hw) hpl hmv hsn hc2 hc.1.1 hc.2 h1
      (hs.monoL msub) hro
  · rw [if_neg (by rw [hcond]; exact hrp)]
    have hK : Stmt.noWriteK p pl.root (.assign pl r) = false := by
      have e := Bool.eq_false_iff.2 hrp
      simp only [Stmt.noWriteK, e, bne_self_eq_false, Bool.false_or, Bool.false_and]
    exact (hs.monoL msub).andThenOk fun a _ t' he hr hm => assignTailT_sim hp hr pl a fun hx =>
      hk.freeRhs hq h.inv hm (by have := rhs_fstep hp h.inv h1; rw [he] at this; exact this)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by simp only [Stmt.vlets]; exact List.subset_append_right _ _) hc.1.1
        (fun w hw => by
          have hne : w ≠ pl.root := by simpa using copyFresh_key hc.2 hw
          simp [Stmt.noWriteK, Ne.symm hne, noWriteC_key hw])
        (fun hs => copyFresh_src hc.2 hs (List.mem_singleton_self _)) hx hK (by simp [Stmt.noWrite]) fun _ hw => hw

theorem sim_execStmt_assert (_ : YanCore.EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.assert r) (r1.andThen assertTail) := fun ρ G io later hp h hk hq hc hsv => by
  obtain ⟨r', h1, hs, hn, -⟩ := ih ρ G later hp h (hk.imp fun x hx => by simpa only [Stmt.noWriteK] using hx)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC hw with h' | ⟨h', ha⟩
      · replace h' := keepsSrc_noWrite h'; simpa only [Stmt.noWrite] using h'
      · exact vleaf_assert h' ha) hc
  exact ⟨_, .assert h1, hs.andThen fun a _ _ hr _ => assertTail_sim hr a,
    BecOk.of_err (hn.andThen fun a s => assertTail_noBec a s)⟩

theorem sim_execStmt_rhs (_ : YanCore.EvalRhs p st r r1) (ih : MRhs p st r r1) :
    MStmt p st (.rhs r) (r1.andThen fun _ => pure ()) := fun ρ G io later hp h hk hq hc hsv => by
  obtain ⟨r', h1, hs, hn, -⟩ := ih ρ G later hp h (hk.imp fun x hx => by simpa only [Stmt.noWriteK] using hx)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC hw with h' | ⟨h', ha⟩
      · replace h' := keepsSrc_noWrite h'; simpa only [Stmt.noWrite] using h'
      · exact vleaf_rhs h' ha) hc
  exact ⟨_, .rhs h1, hs.andThen fun _ _ _ hr _ => Sim.ok hr Mono.refl,
    BecOk.of_err (hn.andThen fun _ _ => noBec_ok)⟩

theorem cond_ro (hp : Good p) (h : Rel p L ρ st G) (c : Atom) :
    RO ((atomValue p c >>= asBool) st) ((atomValue p (Atom.ren p ρ c) >>= asBool) G) st G :=
  RO.bind (atomValue_ren hp h c) fun v => asBool_ro v

theorem sim_execStmt_ifErr (h1 : (atomValue p c >>= asBool) st = .err e s) :
    MStmt p st (.if_ c t el) (.err e s) := fun ρ G io later hp h _ _ _ _ => by
  rcases cond_ro hp h c with ⟨v, e1, -⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
  · cases h1
    exact ⟨_, .ifErr e2, Sim.weakErr rfl ⟨w', rfl⟩ h.out, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem sim_execStmt_ifTrue (h1 : (atomValue p c >>= asBool) st = .ok true s)
    (_ : YanCore.ExecBlock p s t r) (ih : MBlock p s t r) :
    MStmt p st (.if_ c t el) r := fun ρ G io later hp h hk hq hc hsv => by
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  rcases cond_ro hp h c with ⟨v, e1, e2⟩ | ⟨w, w', e1, -⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨r', h2, hs, hb⟩ := ih ρ G io later hp (h.mono msub)
      (hk.imp fun x hx => by simp only [Stmt.noWriteK, Bool.and_eq_true] at hx; exact hx.1)
      (hq.imp fun _ _ _ ⟨C, hC, hv⟩ => ⟨C, hC, by rw [vkeep_if, Bool.and_eq_true] at hv; exact hv.1⟩)
      hc.1.1.1 hc.1.2 (by rw [vsrcOk_if, Bool.and_eq_true] at hsv; exact hsv.1)
    exact ⟨r', .ifTrue e2 h2, hs, hb.mono Bec.ifThen⟩
  · cases h1

theorem sim_execStmt_ifFalse (h1 : (atomValue p c >>= asBool) st = .ok false s)
    (_ : YanCore.ExecBlock p s el r) (ih : MBlock p s el r) :
    MStmt p st (.if_ c t el) r := fun ρ G io later hp h hk hq hc hsv => by
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  rcases cond_ro hp h c with ⟨v, e1, e2⟩ | ⟨w, w', e1, -⟩ <;> rw [e1] at h1
  · cases h1
    obtain ⟨r', h2, hs, hb⟩ := ih ρ G io later hp (h.mono msub)
      (hk.imp fun x hx => by simp only [Stmt.noWriteK, Bool.and_eq_true] at hx; exact hx.2)
      (hq.imp fun _ _ _ ⟨C, hC, hv⟩ => ⟨C, hC, by rw [vkeep_if, Bool.and_eq_true] at hv; exact hv.2⟩)
      hc.1.1.2 hc.2 (by rw [vsrcOk_if, Bool.and_eq_true] at hsv; exact hsv.2)
    exact ⟨r', .ifFalse e2 h2, hs, hb.mono Bec.ifElse⟩
  · cases h1

theorem sim_execStmt_matchErr (h1 : atomValue p a st = .err e s) :
    MStmt p st (.match_ a arms) (.err e s) := fun ρ G io later hp h _ _ _ _ => by
  rcases atomValue_ren hp h a with ⟨v, e1, -⟩ | ⟨w, w', e1, e2⟩ <;> rw [e1] at h1
  · cases h1
  · cases h1
    exact ⟨_, .matchErr e2, Sim.weakErr rfl ⟨w', rfl⟩ h.out, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem selectArm_in : ∀ {arms : List (Pat × Block)} {v : Value},
    selectArm p arms v = some (bs, b) → ∃ q, (q, b) ∈ arms ∧ matchPat p q v = some bs
  | [], _, h => by cases h
  | (q, b') :: arms, v, h => by
    simp only [selectArm, List.findSome?_cons] at h
    cases hm : matchPat p q v with
    | none =>
      rw [hm] at h
      obtain ⟨q', h1, h2⟩ := selectArm_in h
      exact ⟨q', List.mem_cons_of_mem _ h1, h2⟩
    | some bs' =>
      rw [hm] at h; cases h
      exact ⟨q, List.mem_cons_self .., hm⟩

theorem noWriteArms_mem : ∀ {arms : List (Pat × Block)}, (q, b) ∈ arms → Stmt.noWriteArms x arms = true →
    (Pat.names q).contains x = false ∧ Block.noWrite x b = true
  | [], h, _ => by cases h
  | (q', b') :: arms, h, hn => by
    simp only [Stmt.noWriteArms, Bool.and_eq_true, Bool.not_eq_true'] at hn
    rcases List.mem_cons.1 h with e | h
    · cases e; exact ⟨hn.1.1, hn.1.2⟩
    · exact noWriteArms_mem h hn.2

theorem Bec.arm {p : Prog} (hm : (q, b) ∈ arms) (h : Bec (Block.noWrite · (p.armB a q b))) :
    Bec (Stmt.noWrite · (.match_ a arms)) :=
  h.imp fun x hx => by
    obtain ⟨h1, h2⟩ := noWriteArms_mem hm (by simpa only [Stmt.noWrite] using hx)
    rw [noWrite_armB h1]; exact h2

theorem noWriteKArms_mem : ∀ {arms : List (Pat × Block)}, (q, b) ∈ arms → Stmt.noWriteKArms p x arms = true →
    (Pat.names q).contains x = false ∧ Block.noWriteK p x b = true
  | [], h, _ => by cases h
  | (q', b') :: arms, h, hn => by
    simp only [Stmt.noWriteKArms, Bool.and_eq_true, Bool.not_eq_true'] at hn
    rcases List.mem_cons.1 h with e | h
    · cases e; exact ⟨hn.1.1, hn.1.2⟩
    · exact noWriteKArms_mem h hn.2

theorem namesArms_mem : ∀ {arms : List (Pat × Block)} {x : String}, (q, b) ∈ arms → x ∈ Block.names b →
    x ∈ Stmt.namesArms arms
  | [], _, h, _ => by cases h
  | (q', b') :: arms, x, h, hx => by
    simp only [Stmt.namesArms, List.mem_append]
    rcases List.mem_cons.1 h with e | h
    · cases e; exact .inl (.inr hx)
    · exact .inr (namesArms_mem h hx)

theorem namesArms_pat : ∀ {arms : List (Pat × Block)} {x : String}, (q, b) ∈ arms → x ∈ Pat.names q →
    x ∈ Stmt.namesArms arms
  | [], _, h, _ => by cases h
  | (q', b') :: arms, x, h, hx => by
    simp only [Stmt.namesArms, List.mem_append]
    rcases List.mem_cons.1 h with e | h
    · cases e; exact .inl (.inl hx)
    · exact .inr (namesArms_pat h hx)

theorem noWriteK_armB {p : Prog} (hy : (Pat.names q).contains y = false) :
    Block.noWriteK p y (p.armB a q b) = Block.noWriteK p y b := by
  unfold Prog.armB; split
  · have hy' : y ∉ Pat.names q := by simpa using hy
    simp [Block.noWriteK, armStmt, Stmt.noWriteK, Rhs.noWriteC, Rhs.copyPairs, Rhs.noWrite, hy']
  · rfl

theorem sim_execStmt_matchArm (h1 : atomValue p a st = .ok v s) (h2 : selectArm p arms v = some (bs, b))
    (hb0 : YanCore.ExecBlock p (bindSt bs s) b r) (ih : MBlock p (bindSt bs s) b r) :
    MStmt p st (.match_ a arms) r := fun ρ G io later hp h hk hq hc hsv => by
  rcases atomValue_ren hp h a with ⟨v, e1, e2⟩ | ⟨w, w', e1, -⟩ <;> rw [e1] at h1
  · cases h1
    have hn : ∀ x, p.nul x = false → p.nul (ρ x) = false := fun x hx => h.inv.nnul hp hx
    rw [selectArm_q] at h2
    obtain ⟨⟨q, bs', b'⟩, hQ, e⟩ := Option.map_eq_some_iff.1 h2
    simp only [Prod.mk.injEq] at e
    rw [e.1, e.2] at hQ
    obtain ⟨hqm, hqp, hcb, hkb⟩ := selectArmQ_mem hQ hc
    have hsel : selectArmQ p (Stmt.renArms p ρ arms) v = some (Pat.ren p ρ q, renB p ρ bs, Block.ren p ρ b) := by
      rw [selectArmQ_ren hn, hQ]; rfl
    have hkw : ∀ x, Stmt.noWriteK p x (.match_ a arms) = true →
        (Pat.names q).contains x = false ∧ Block.noWriteK p x b = true := fun x hx =>
      noWriteKArms_mem hqm (by simpa only [Stmt.noWriteK] using hx)
    have hvk := hq.imp fun _ _ _ ⟨C, hC, hv⟩ =>
      (⟨C, hC, by rw [vkeep_match] at hv; exact (vkeepArms_mem hqm hv).2⟩ :
        ∃ C, _ ∈ C ∧ Block.vkeepsB p later C _ (p.armB a q b) = true)
    have hsv : Block.vsrcOk p later (blockJps (p.armB a q b)) (p.armB a q b) = true := by
      rw [vsrcOk_match] at hsv; exact vsrcOkArms_mem hqm hsv
    cases hl : p.armLet a q with
    | none =>
      have harm : p.armB a q b = b := by unfold Prog.armB; rw [hl]
      rw [harm] at hcb hkb hvk hsv
      have hb := matchPat_nonul q v bs hqp
      have h' : Rel p (· ∈ Block.names b ++ later) ρ st G := h.mono fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (List.mem_append_right _ (namesArms_mem hqm hx))
        · exact List.mem_append_right _ hx
      have he : ∀ b' ∈ bs, Free p (· ∈ Block.names b ++ later) ρ G b'.1 := fun b' hb' => by
        have hy := matchPat_names q v bs hqp b' hb'
        cases e : Stmt.noWriteK p b'.1 (.match_ a arms)
        · refine hk.freeQ hq (hb b' hb') e fun w _ hl ⟨C, hC, hv⟩ => ?_
          rw [vkeep_match] at hv
          rcases (vkeepArms_mem hqm hv).1 with h1 | h1
          · rw [List.contains_iff_mem.mpr hy] at h1; cases h1
          · rw [List.any_eq_true.2 ⟨w, hl, by simp [hC]⟩] at h1; cases h1
        · have := (hkw _ e).1
          rw [List.contains_iff_mem.mpr hy] at this; cases this
      obtain ⟨hrb, hm⟩ := bindT_rel hp h' bs hb he
      obtain ⟨r', h3, hs, hbo⟩ := ih ρ _ io later hp hrb
        ((hk.imp fun x hx => (hkw x hx).2).call hm h.inv (VStep.of_vk ⟨rfl, rfl⟩))
        (hvk.callM hm h.inv (VStep.of_vk ⟨rfl, rfl⟩)) hcb hkb hsv
      refine ⟨r', .matchArm e2 hsel ?_ h3, hs.mono hm, hbo.mono fun h => Bec.arm hqm (by rw [harm]; exact h)⟩
      rw [armLet_ren_eq hn, hl]; rfl
    | some y =>
      obtain ⟨rfl, -⟩ := armLet_some hl
      have harm : p.armB (.var y) q b = armStmt q y :: b := by
        unfold Prog.armB; rw [hl]
      have hlet : (simpleRhs p (.atom (.var y)) st).andThen (letTail p q) = .ok () (bindSt bs st) := by
        show (atomValue p (.var y) st).andThen (letTail p q) = _
        rw [e1]; show letTail p q v st = _
        unfold letTail; rw [hqp]; rfl
      have hS : YanCore.ExecStmt p st (armStmt q y) (.ok () (bindSt bs st)) := by
        rw [← hlet]; exact .let_ (.simple rfl)
      have ih1 : MStmt p st (armStmt q y) (.ok () (bindSt bs st)) := by
        rw [← hlet]; exact sim_execStmt_let (.simple rfl) (sim_evalRhs_simple rfl)
      cases hb0 with
      | mk hseq =>
      have hM : MBlock p st (p.armB (.var y) q b) r := by
        have hj := blockJps_armB (p := p) (.var y) q b
        rw [harm] at hj ⊢
        exact sim_execBlock_mk (by rw [hj]; exact .ok rfl hS hseq)
          (by rw [hj]; exact sim_execSeq_ok rfl hS hseq ih1 (MSeq_of_MBlock ih))
      obtain ⟨r', h3, hs, hbo⟩ := hM ρ G io later hp
        (h.mono fun u hu => by
          simp only [List.mem_append] at hu ⊢
          rcases hu with hu | hu
          · rcases names_armB hu with hu | hu | hu
            · exact .inl (List.mem_append_left _ hu)
            · exact .inl (List.mem_append_right _ (namesArms_pat hqm hu))
            · exact .inl (List.mem_append_right _ (namesArms_mem hqm hu))
          · exact .inr hu)
        (hk.imp fun x' hx' => by rw [noWriteK_armB (hkw x' hx').1]; exact (hkw x' hx').2)
        hvk hcb hkb hsv
      refine ⟨r', .matchLet e2 hsel (by rw [armLet_ren_eq hn, hl]; rfl) ?_, hs, hbo.mono (Bec.arm hqm)⟩
      rw [armB_ren hn]; exact h3
  · cases h1

theorem sim_execStmt_matchNone (h1 : atomValue p a st = .ok v s) (h2 : selectArm p arms v = none) :
    MStmt p st (.match_ a arms) (.err (.panic "unreachable") s) := fun ρ G io later hp h _ _ _ _ => by
  rcases atomValue_ren hp h a with ⟨v', e1, e2⟩ | ⟨w, w', e1, -⟩ <;> rw [e1] at h1
  · cases h1
    refine ⟨_, .matchNone e2 ?_, Sim.panic h.out, BecOk.of_err fun _ _ _ e => by cases e⟩
    rw [selectArm_ren (fun x hx => h.inv.nnul hp hx), h2]; rfl
  · cases h1

theorem sim_execStmt_loop (_ : YanCore.LoopIter p st l body r) (ih : MLoop p st l body r) :
    MStmt p st (.loop l body) r := fun ρ G io later hp h hk hq hc hsv => by
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io later hp (h.mono msub) (hk.imp fun x hx => by simpa only [Stmt.noWriteK] using hx)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC hw with h' | ⟨h', ha⟩
      · simpa only [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove] using h'
      · exact vleaf_loop h' ha)
    hc.1 hc.2 (by simpa only [Stmt.vsrcOk] using hsv)
  exact ⟨r', .loop h1, hs, hb.mono Bec.loop⟩

theorem sim_execStmt_par (_ : YanCore.ExecPar p st bs r) (ih : MPar p st bs r) :
    MStmt p st (.par bs) r := fun ρ G io later hp h hk hq hc hsv => by
  simp only [Stmt.clean, Bool.and_eq_true] at hc
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io later hp (h.mono msub) (hk.imp fun x hx => by simpa only [Stmt.noWriteK] using hx)
    (hq.imp fun w y _ ⟨C, hC, hv⟩ hw => by
      rcases vkeep_names (by intros; simp) (by intros; simp) (by intros; simp) hv hC hw with h' | ⟨h', ha⟩
      · simpa only [Stmt.keepsSrc, Stmt.noWrite, Stmt.noMove] using h'
      · exact vleaf_par h' ha)
    hc.1 hc.2 (by simpa only [Stmt.vsrcOk] using hsv)
  exact ⟨r', .par h1, hs, hb.mono Bec.par⟩

/-- A `ret` hands back a live view: every view still to be read is. -/
theorem retLive_ren (hp : Good p) (hi : Inv p L ρ G) (hL : ∀ y ∈ Stmt.names s, L y) :
    RetLive G (Stmt.ren p ρ s) := by
  cases s with
  | ret a =>
    cases a with
    | var x =>
      intro e he
      cases hx : p.nul x
      · rw [rn_of hx] at he ⊢
        exact hi.vlive x e hx (hL x (by simp [Stmt.names, Atom.names])) he
      · rw [rn_nul hx] at he
        have := (hi.vclean x (by rw [he]; rfl)).nul hp; rw [hx] at this; cases this
    | _ => trivial
  | _ => trivial

theorem sim_execStmt_simple (hc : s.compound = false) : MStmt p st s (simpleStmt p s st) :=
  fun ρ G io later hp h hk hq hcl hsv =>
    ⟨_, .simple ((compound_ren s).trans hc) (retLive_ren hp h.inv fun y hy => List.mem_append_left _ hy), ((simpleStmt_sim hp h s hc).retMark _).monoL msub, simpleStmt_bec s hcl fun c e => by
      subst e; exact fun _ => by simp [Stmt.noWrite]⟩

theorem BecOk.cast {α β} {e : Sig} {s : St} (h : BecOk p io K (.err e s : Res α)) :
    BecOk p io K (.err e s : Res β) := fun g gargs t e' => h g gargs t (by cases e'; rfl)

theorem loopOk_jpsKeep (h : Block.loopOkL p l b = true) : Block.jpsKeep p b = true := by
  simp only [Block.loopOkL, Bool.and_eq_true] at h; exact h.1

/-- A body that reaches the back edge does not run once (`Block.once`), so it checks as
`Block.loopOk`. -/
theorem loopOkL_again (hv : Block.loopOkL p l b = true) (hb : Ref.ExecBlock p G (Block.ren p ρ b) r1)
    (h : loopStep l r1 = .ok true s) : Block.loopOk p b = true := by
  cases ho : Block.once l b
  · simp only [Block.loopOkL, ho, Bool.false_or, Bool.and_eq_true] at hv; exact hv.2
  · exact (Ref.once_again hb (by rw [Ref.once_ren]; exact ho) h).elim

theorem loopOk_keys (h : Block.loopOk p b = true) :
    ∀ w ∈ vkeys (Block.vlets p b), (decide (w ∈ Block.locals b) || Block.noWriteK p w b) = true := by
  unfold Block.loopOk at h; simp only [Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2

theorem loopOk_srcs (h : Block.loopOk p b = true) : (∀ w ∈ vkeys (Block.vlets p b), w ∈ Block.locals b) ∨
    ∀ y ∈ vsrcs (Block.vlets p b), Block.noWrite y b = true ∧ Block.noMove y b = true := by
  unfold Block.loopOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h; exact h.2

theorem loopNames_sub (h : x ∈ Block.names b ++ (Block.loopNames b ++ later)) : x ∈ Block.names b ++ later := by
  simp only [List.mem_append, Block.loopNames, List.mem_filter] at h ⊢
  rcases h with h | ⟨h, -⟩ | h
  · exact .inl h
  · exact .inl h
  · exact .inr h

/-! ## A loop's back edge: the views the body binds lose their entries (#3035) -/

/-- After the body and its back edge, no variable the body binds has a view entry: it had none
before the body, which keeps none of them, and any the body made is taken off. -/
theorem loopDrops_none (hk : Kept p ρ G fun x => Block.noWriteK p x body) (hi : Inv p L ρ G)
    (hf : FStep (Block.vlets p (Block.ren p ρ body)) G t) (hx : p.nul x = false) (hl : x ∈ Block.locals body) :
    (dropViews (loopDrops p (Block.ren p ρ body)) t).views[ρ x]? = none := by
  rw [dropViews_get]
  split
  · rfl
  · rename_i hn
    by_cases e : t.views[ρ x]? = G.views[ρ x]?
    · rw [e]; exact hk.vnone hx (noWriteK_locals hl)
    · rcases hf.1.2 _ e with h | ⟨h, -⟩
      · exact (hn (List.mem_filter.2 ⟨by rw [locals_ren]; exact List.mem_map.2 ⟨x, hl, rn_of hx⟩,
          decide_eq_true h⟩)).elim
      · exact (h (hi.range x hx)).elim

/-- Each variable still to be read after the back edge is still to be read after the body, or
is one the body binds. -/
theorem Rel.loopDrop (hr : Rel p (· ∈ Block.loopNames body ++ later) ρ st t)
    (hk : Kept p ρ G fun x => Block.noWriteK p x body) (hi : Inv p L ρ G)
    (hf : FStep (Block.vlets p (Block.ren p ρ body)) G t) :
    Rel p (· ∈ Block.names body ++ later) ρ st (dropViews (loopDrops p (Block.ren p ρ body)) t) :=
  hr.drop fun x hx hn => by
    by_cases hl : x ∈ Block.locals body
    · exact .inr (loopDrops_none hk hi hf hn hl)
    · refine .inl ?_
      simp only [List.mem_append, Block.loopNames, List.mem_filter, decide_eq_true_eq] at hx ⊢
      rcases hx with h | h
      · exact .inl ⟨h, hl⟩
      · exact .inr h

theorem Kept.loopIter {r : Res Unit} (hp : Good p) (hk : Kept p ρ G fun x => Block.noWriteK p x body)
    (hm : Mono p ρ G t) (hi : Inv p L ρ G) (hr : Ref.ExecBlock p G (Block.ren p ρ body) r) (hG : r.st = t)
    (hc : Block.clean p io body = true) (hv : Block.loopOk p body = true) :
    Kept p ρ (dropViews (loopDrops p (Block.ren p ρ body)) t) fun x => Block.noWriteK p x body := by
  have hf : FStep (Block.vlets p (Block.ren p ρ body)) G t := hG ▸ (views_execBlock hr hp).all (vmade_srcs_block _)
  have hk' := (hk.imp (Q := fun x => decide (x ∈ Block.locals body) || Block.noWriteK p x body)
    fun x h => by simp [h]).block hp hm hi hr hG hc (loopOk_keys hv)
  intro x hx h
  by_cases hl : x ∈ Block.locals body
  · rcases h with h | h
    · have e : (dropViews (loopDrops p (Block.ren p ρ body)) t).ptrs[ρ x]? = G.ptrs[ρ x]? := hm.prho x hx
      rw [e, hk.none hx (noWriteK_locals hl)] at h; cases h
    · rw [loopDrops_none hk hi hf hx hl] at h; cases h
  · have := hk' x hx (h.imp id dropViews_some)
    simpa [hl] using this

/-- After a loop body and its back edge: a view the body made keeps its source through the next
run of the body, or was taken off. -/
theorem VKept.loopIter {r : Res Unit} (hp : Good p) (hq : VKept p ρ G (QLive (Block.names body ++ later) fun y =>
      Block.noWrite y body && Block.noMove y body)) (hk : Kept p ρ G fun x => Block.noWriteK p x body)
    (hi : Inv p L ρ G) (hr : Ref.ExecBlock p G (Block.ren p ρ body) r) (hG : r.st = t) (hc : Block.clean p io body = true)
    (hv : Block.loopOk p body = true) :
    VKept p ρ (dropViews (loopDrops p (Block.ren p ρ body)) t)
      (QLive (Block.names body ++ later) fun y => Block.noWrite y body && Block.noMove y body) := by
  have hf : FStep (Block.vlets p (Block.ren p ρ body)) G t := hG ▸ (views_execBlock hr hp).all (vmade_srcs_block _)
  have hq' := hq.step hi (hf.mono (vlets_ren_block hi.mvrn _)) fun w hw => (vlets_nonnul_block body hc w hw).1
  intro w y e hw hy he e1
  rcases hq' w y e hw hy (dropViews_sub he) e1 with h | ⟨hwk, h | ⟨w', hw', h⟩⟩
  · exact h
  · rcases loopOk_srcs hv with hs | hs
    · rw [loopDrops_none hk hi hf hw (hs w hwk)] at he; cases he
    · exact fun _ => by simp only [Bool.and_eq_true]; exact hs y h
  · exact fun _ => h (List.mem_append_left _ (vlets_names_block body w' (vsrcs_vnames hw')))

/-- A loop body, run where each view still to be read keeps its source through the body. -/
theorem VKept.loopBody (hq : VKept p ρ G (QLive (Block.names body ++ later) fun y => Block.noWrite y body && Block.noMove y body)) :
    VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Block.vkeepsB p (Block.loopNames body ++ later) C y body = true) :=
  hq.imp fun w _ _ hQ => ⟨[w], List.mem_singleton_self _, vkeepsB_of fun hw => hQ (loopNames_sub hw)⟩

theorem VKept.parHead (hq : VKept p ρ G (QLive (Stmt.namesBranches (b :: bs) ++ later) fun y =>
      Stmt.noWriteBranches y (b :: bs) && Stmt.noMoveBranches y (b :: bs))) :
    VKept p ρ G (fun w y => ∃ C, w ∈ C ∧ Block.vkeepsB p (Stmt.namesBranches bs ++ later) C y b = true) :=
  hq.imp fun w _ _ hQ => ⟨[w], List.mem_singleton_self _, vkeepsB_of fun hw => by
    have := hQ (by mmem hw)
    simp only [Stmt.noWriteBranches, Stmt.noMoveBranches, Bool.and_eq_true] at this ⊢
    exact ⟨this.1.1, this.2.1⟩⟩

theorem VKept.parTail (hq : VKept p ρ G (QLive (Stmt.namesBranches (b :: bs) ++ later) fun y =>
      Stmt.noWriteBranches y (b :: bs) && Stmt.noMoveBranches y (b :: bs))) :
    VKept p ρ G (QLive (Stmt.namesBranches bs ++ later) fun y => Stmt.noWriteBranches y bs && Stmt.noMoveBranches y bs) :=
  hq.live (fun w hw => by mmem hw) fun y hy => by
    simp only [Stmt.noWriteBranches, Stmt.noMoveBranches, Bool.and_eq_true] at hy ⊢; exact ⟨hy.1.2, hy.2.2⟩

/-- After a `par` branch: a view the branch made that is still to be read keeps its source
through the later branches (`Stmt.vsrcOkBranches`). -/
theorem VKept.parIter {r : Res Unit} (hp : Good p) (hq : VKept p ρ G (QLive (Stmt.namesBranches (b :: bs) ++ later) fun y =>
      Stmt.noWriteBranches y (b :: bs) && Stmt.noMoveBranches y (b :: bs)))
    (hi : Inv p L ρ G) (hr : Ref.ExecBlock p G (Block.ren p ρ b) r) (hG : r.st = t) (hc : Block.clean p io b = true)
    (hv : ((vkeys (Block.vlets p b)).all (fun x => !(Stmt.namesBranches bs ++ later).contains x) ||
      (vsrcs (Block.vlets p b)).all fun y => Stmt.noWriteBranches y bs && Stmt.noMoveBranches y bs) = true) :
    VKept p ρ t (QLive (Stmt.namesBranches bs ++ later) fun y => Stmt.noWriteBranches y bs && Stmt.noMoveBranches y bs) := by
  have hf : FStep (Block.vlets p (Block.ren p ρ b)) G t := hG ▸ (views_execBlock hr hp).all (vmade_srcs_block _)
  have hq' := hq.step hi (hf.mono (vlets_ren_block hi.mvrn _)) fun w hw => (vlets_nonnul_block b hc w hw).1
  have hdrop : ∀ y, (Stmt.noWriteBranches y (b :: bs) && Stmt.noMoveBranches y (b :: bs)) = true →
      (Stmt.noWriteBranches y bs && Stmt.noMoveBranches y bs) = true := fun y hy => by
    simp only [Stmt.noWriteBranches, Stmt.noMoveBranches, Bool.and_eq_true] at hy ⊢; exact ⟨hy.1.2, hy.2.2⟩
  intro w y e hw hy he e1 hN
  rcases hq' w y e hw hy he e1 with h | ⟨hwk, h | ⟨w', hw', h⟩⟩
  · exact hdrop y (h (by mmem hN))
  · simp only [Bool.or_eq_true, List.all_eq_true] at hv
    rcases hv with hv | hv
    · have := hv w hwk
      rw [List.contains_iff_mem.2 hN] at this; cases this
    · exact hv y h
  · exact hdrop y (h (List.mem_append_left _ (List.mem_append_left _ (vlets_names_block b w' (vsrcs_vnames hw')))))

theorem sim_loopIter_again (_ : YanCore.ExecBlock p st body r1) (h2 : loopStep l r1 = .ok true s)
    (_ : YanCore.LoopIter p s l body r) (ih1 : MBlock p st body r1) (ih2 : MLoop p s l body r) :
    MLoop p st l body r := fun ρ G io later hp h hk hq hc hv hsv => by
  obtain ⟨r1', h1, hs1, -⟩ := ih1 ρ G io (Block.loopNames body ++ later) hp (h.mono fun _ => loopNames_sub) hk
    hq.loopBody hc (loopOk_jpsKeep hv) hsv
  have hl := loopStep_sim hs1 l
  rw [h2] at hl
  obtain ⟨t, e, hr, hm⟩ := hl.okInv
  have hG : r1'.st = t := by rw [← loopStep_st_eq l r1', e]; rfl
  obtain ⟨r', h3, hs, hb⟩ := ih2 ρ _ io later hp (hr.loopDrop hk h.inv (hG ▸ (views_execBlock h1 hp).all (vmade_srcs_block _)))
    (hk.loopIter hp hm h.inv h1 hG hc (loopOkL_again hv h1 e)) (hq.loopIter hp hk h.inv h1 hG hc (loopOkL_again hv h1 e))
    hc hv hsv
  exact ⟨r', .again h1 e h3, hs.mono hm.drop, hb⟩

theorem sim_loopIter_exit (_ : YanCore.ExecBlock p st body r1) (h2 : loopStep l r1 = .ok false s)
    (ih1 : MBlock p st body r1) : MLoop p st l body (.ok () s) := fun ρ G io later hp h hk hq hc hv hsv => by
  obtain ⟨r1', h1, hs1, -⟩ := ih1 ρ G io (Block.loopNames body ++ later) hp (h.mono fun _ => loopNames_sub) hk
    hq.loopBody hc (loopOk_jpsKeep hv) hsv
  have hl := loopStep_sim hs1 l
  rw [h2] at hl
  obtain ⟨t, e, hr, hm⟩ := hl.okInv
  exact ⟨_, .exit h1 e, Sim.ok (hr.mono msub) hm, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem sim_loopIter_err (_ : YanCore.ExecBlock p st body r1) (h2 : loopStep l r1 = .err e s)
    (ih1 : MBlock p st body r1) : MLoop p st l body (.err e s) := fun ρ G io later hp h hk hq hc hv hsv => by
  obtain ⟨r1', h1, hs1, hb1⟩ := ih1 ρ G io (Block.loopNames body ++ later) hp (h.mono fun _ => loopNames_sub) hk
    hq.loopBody hc (loopOk_jpsKeep hv) hsv
  have hl := loopStep_sim hs1 l
  have hb := loopStep_bec hb1 l
  rw [h2] at hl hb
  cases e2 : loopStep l r1' with
  | ok => rw [e2] at hl; exact hl.1.elim
  | err e' t => rw [e2] at hl; exact ⟨_, .err h1 e2, hl.monoL msub, hb.cast⟩

theorem sim_execPar_nil : MPar p st [] (.ok () st) := fun ρ G io _ _ h _ _ _ _ _ =>
  ⟨_, by simp only [Stmt.renBranches]; exact .nil, Sim.ok (h.mono msub) Mono.refl, BecOk.of_err fun _ _ _ e => by cases e⟩

theorem sim_execPar_err (_ : YanCore.ExecBlock p st b (.err e s)) (ih : MBlock p st b (.err e s)) :
    MPar p st (b :: bs) (.err e s) := fun ρ G io later hp h hk hq hc hv hsv => by
  simp only [Stmt.cleanBranches, Bool.and_eq_true] at hc
  simp only [Stmt.parKeys, Bool.and_eq_true] at hv
  simp only [Stmt.vsrcOkBranches, Bool.and_eq_true] at hsv
  obtain ⟨r', h1, hs, hb⟩ := ih ρ G io (Stmt.namesBranches bs ++ later) hp (h.mono msub)
    (hk.imp fun x hx => by simp only [Stmt.noWriteKBranches, Bool.and_eq_true] at hx; exact hx.1) hq.parHead hc.1
    hv.1.1 hsv.1.1
  cases r' with
  | ok => exact hs.1.elim
  | err => exact ⟨_, by simp only [Stmt.renBranches]; exact .err h1, hs.monoL msub, hb.mono Bec.parHead⟩

theorem sim_execPar_ok (_ : YanCore.ExecBlock p st b (.ok () s)) (_ : YanCore.ExecPar p s bs r)
    (ih1 : MBlock p st b (.ok () s)) (ih2 : MPar p s bs r) : MPar p st (b :: bs) r := fun ρ G io later hp h hk hq hc hv hsv => by
  simp only [Stmt.cleanBranches, Bool.and_eq_true] at hc
  simp only [Stmt.parKeys, Bool.and_eq_true] at hv
  simp only [Stmt.vsrcOkBranches, Bool.and_eq_true] at hsv
  obtain ⟨r1, h1, hs1, -⟩ := ih1 ρ G io (Stmt.namesBranches bs ++ later) hp (h.mono msub)
    (hk.imp fun x hx => by simp only [Stmt.noWriteKBranches, Bool.and_eq_true] at hx; exact hx.1) hq.parHead hc.1
    hv.1.1 hsv.1.1
  obtain ⟨t, rfl, hr, hm⟩ := hs1.okInv
  obtain ⟨r', h2, hs, hb⟩ := ih2 ρ t io later hp hr
    ((hk.imp (Q := fun x => Stmt.noWriteKBranches p x bs) fun x hx => by
      simp only [Stmt.noWriteKBranches, Bool.and_eq_true] at hx; exact hx.2).block hp hm h.inv h1 rfl hc.1
      (List.all_eq_true.1 hv.1.2))
    (hq.parIter hp h.inv h1 rfl hc.1 hsv.1.2) hc.2 hv.2 hsv.2
  exact ⟨r', by simp only [Stmt.renBranches]; exact .ok h1 h2, hs.mono hm, hb.mono Bec.parTail⟩

/-! ## Function bodies -/

theorem fnClean_parts {f : Fn} (hf : f.clean p = true) :
    f.requires.all (fun r => r.clean p && Rhs.noCopy p r) = true ∧
      f.ensures.all (fun r => r.clean p && Rhs.noCopy p r) = true ∧
      Block.clean p f.inouts f.body = true := by
  simp only [Fn.clean, Bool.and_eq_true] at hf
  exact ⟨hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2⟩

theorem Sim.parts {r r' : Res Unit} (hs : Sim p L ρ G r r') :
    OSigRel r.sig r'.sig ∧ r.st.out = r'.st.out ∧ (OStrong r.sig → Rel p L ρ r.st r'.st ∧ Mono p ρ G r'.st) := by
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

theorem BecOk.of_sig {r : Res Unit} (h : BecOk p io K r) (e : r.sig = some x) : BecOk p io K (.err x r.st : Res Unit) := by
  cases r with
  | ok => cases e
  | err e' s => cases e; exact h

theorem SigRel.plain (h : SigRel e e') (hp : e.plain = true) : e'.plain = true := by
  cases e <;> simp only [SigRel] at h <;> first | (obtain ⟨w, rfl⟩ := h; rfl) | (subst h; exact hp)

theorem Step.trans (h1 : Step tgt G0 G) (h2 : Step tgt G G') : Step tgt G0 G' where
  next := Nat.le_trans h1.next h2.next
  grow z hz := h2.grow z (h1.grow z hz)
  keep z hz ht hn := by rw [h2.keep z (hz.mono h1.next) ht fun _ => h1.pclean.nokey, h1.keep z hz ht hn]
  wkeep z hz ht hn := by rw [h2.wkeep z (hz.mono h1.next) ht fun _ => h1.pclean.nokey, h1.wkeep z hz ht hn]
  clean := h2.clean
  pclean := h2.pclean
  pkeep k hk := by rw [h2.pkeep k (hk.mono h1.next), h1.pkeep k hk]

/-- A `become` from a frame whose call has no entries: the replacing call ends as the frame's would. -/
theorem CallRel.lift (hs : Step tgt G0 G) (hn : ∀ y, G0.ptrs[key G0.next y]? = none)
    (h : CallRel saved ns' tgt G r r') : CallRel saved ns tgt G0 r r' := by
  cases r with
  | ok a s =>
    obtain ⟨v, outs⟩ := a
    cases r' with
    | ok v' G' =>
      obtain ⟨e1, e2, e3, e4, e5, -⟩ := h
      exact ⟨e1, e2, e3, e4, hs.trans e5, fun j y g ls _ e => by rw [hn] at e; cases e⟩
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
        obtain ⟨v, outs, e1, e2, e3, e4, e5, -⟩ := h
        exact ⟨v, outs, e1, e2, e3, e4, hs.trans e5, fun j y g ls _ e => by rw [hn] at e; cases e⟩

theorem NoEnt.fwd (hk : NoEnt p ρ G) (hm : Mono p ρ G G') : NoEnt p ρ G' :=
  fun x hx => by rw [hm.prho x hx]; exact hk x hx

theorem PClean.mono (h : PClean G n) (hm : n ≤ m) : PClean G m := ⟨fun k hk => (h.keys k hk).mono hm, h.ptrs⟩

theorem Fn.keeps_req {f : Fn} (h : f.keeps x = true) : f.requires.all (Rhs.noWrite x) = true := by
  simp only [Fn.keeps, Bool.and_eq_true] at h; exact h.1.1.2

theorem Fn.keeps_ens {f : Fn} (h : f.keeps x = true) : f.ensures.all (Rhs.noWrite x) = true := by
  simp only [Fn.keeps, Bool.and_eq_true] at h; exact h.1.2

theorem Fn.keeps_body {f : Fn} (h : f.keeps x = true) : Block.noWrite x f.body = true := by
  simp only [Fn.keeps, Bool.and_eq_true] at h; exact h.2

/-- So the `ensures` clauses keep every variable with an entry and every view and source. -/
theorem Frame.keptEns (hf : f.clean p = true) (h : Frame f tgt G0 G) (hv : VFrame p f tgt G0 G) :
    Kept p (frameRen f tgt G0.next) G (fun x => f.ensures.all (Rhs.noWrite x)) := fun x hx he => by
  rcases he with he | he
  · exact Fn.keeps_ens (h.keeps he)
  · rcases hv.mark x hx (.inl he) with h' | h'
    · exact (Fn.clean_views hf).2.2.2.1 x h'
    · exact Fn.keepsV_ens h'

/-- And keep every source of a view. -/
theorem Frame.vkeptEns (hf : f.clean p = true) (hv : VFrame p f tgt G0 G) :
    VKept p (frameRen f tgt G0.next) G (QLive N fun y => f.ensures.all (Rhs.noWrite y)) :=
  fun w y e hw hy he e1 _ => by
    rcases hv.mark y hy (.inr ⟨w, e, hw, he, e1⟩) with h' | h'
    · exact (Fn.clean_views hf).2.2.2.1 y h'
    · exact Fn.keepsV_ens h'

/-- A frame just entered: each view's source is a location of an older frame. -/
theorem VKept.enter (ht : TgtOk f args tgt G) (hv : VEntOk p f args tgt G) :
    VKept p (frameRen f tgt G.next) (enter f tgt args G) Q :=
  fun _ y _ _ _ he e1 => (enter_src ht hv he y e1).elim

theorem Fn.clean_vsrc {f : Fn} (hf : f.clean p = true) : Block.vsrcOk p f.ensNames (blockJps f.body) f.body = true := by
  simp only [Fn.clean, Bool.and_eq_true] at hf; exact hf.2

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

/-- The frame's views as its body ends: the `requires` clauses make none and the body makes only
its own. -/
theorem vframe_body (hf : f.clean p = true) (hfr : TgtFree p f tgt) (ht : TgtOk f args tgt G) (hve : VEntOk p f args tgt G)
    (hi : Inv p L (frameRen f tgt G.next) t)
    (hie : Inv p L (frameRen f tgt G.next) (enter f tgt args G)) (hv1 : VCall (enter f tgt args G) t)
    (hv2 : FStep ((Block.vlets p f.body).map (rn2 p (frameRen f tgt G.next))) t G')
    (hm : Mono p (frameRen f tgt G.next) (enter f tgt args G) G') : VFrame p f tgt G G' where
  tnone k hk := by
    have hkk : Keyed k G.next := by obtain ⟨a, -, hr⟩ := All2.mem_right ht.val hk; exact (hr k rfl).1
    have h0 : t.views[k]? = none := (hv1.keep (hkk.mono (Nat.le_succ _))).trans (ht.vnoent k hk)
    by_cases e : G'.views[k]? = t.views[k]?
    · rw [e, h0]
    · rcases hv2.1.2 k e with hS | hS
      · rw [vkeys_map] at hS
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hS
        obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 hz
        have hzn := (Fn.clean_views hf).1 _ (mem_vnames.2 ⟨xy, hxy, .inl rfl⟩)
        rw [rn_of hzn] at hkk
        rcases Fn.clean_vkeys hf xy hxy with hpar | hmv
        · rw [frameRen_local hpar] at hkk; exact (hkk.ne_key rfl).elim
        · rw [frameRen_mvLocal hfr hmv] at hkk; exact (hkk.ne_key rfl).elim
      · exact (hS.1 (hkk.mono (Nat.le_trans (Nat.le_succ _) hv1.1))).elim
  mark x hx hm := by
    rcases VMark.step hi hv2 (fun w hw => (Fn.clean_views hf).1 w hw) hx hm with h | h
    · exact .inr (enter_mark hf ht hve (fun y hy => hv1.keep (hie.range y hy)) hx h)
    · exact .inl h
  vfor y e he := hm.foreign (enter_foreign ht hve he)

theorem sim_invokeLoop_requiresErr (_ : YanCore.CheckAll p (frame f args st) f.requires (.err e s))
    (ih : MCheck p (frame f args st) f.requires (.err e s)) : MInvoke p saved f args st (abort f saved e s) :=
  fun tgt G hp hf ht hc hpc hen hve ho hmv hem => by
  obtain ⟨hreq, -, -⟩ := fnClean_parts hf
  have hr := enter_rel (L := fun _ => True) hp hf ht hc hpc hen hve ho hmv hem
  have hF := enter_frame hp hf ht hc hpc hen hve (ht.val.length.trans ht.conv.length.symm) ho hmv hem
  obtain ⟨r1, h1, hs1⟩ := ih _ _ [] hp (hr.mono fun _ _ => trivial) ((hF.kept fun x hx => enter_mark hf ht hve (fun _ _ => rfl) hx).imp
    fun x hx => Fn.keepsV_req hx) (VKept.enter ht hve) hreq
  obtain ⟨hsig, hout, hstr⟩ := hs1.parts
  cases r1 with
  | ok => exact hsig.elim
  | err e' t =>
    exact ⟨_, .requiresErr h1, abort_call hf ht.conv hout hsig (fun hw =>
      let ⟨a, b⟩ := hstr hw; ⟨a, hF.mono b a.inv⟩), RetSync.err,
      abort_copy hf ht.conv fun hw => let ⟨a, b⟩ := hstr hw;
        ⟨a, hF.mono b a.inv, fun y e0 he => b.foreign (enter_foreign ht hve he)⟩⟩

theorem sim_invokeLoop_body (_ : YanCore.CheckAll p (frame f args st) f.requires (.ok () s))
    (_ : YanCore.ExecBlock p s f.body r) (_ : YanCore.AfterBody p saved f r.sig r.st r')
    (ih1 : MCheck p (frame f args st) f.requires (.ok () s)) (ih2 : MBlock p s f.body r)
    (ih3 : MAfter p saved f r.sig r.st r') : MInvoke p saved f args st r' :=
  fun tgt G hp hf ht hc hpc hen hve ho hmv hem => by
  obtain ⟨hreq, -, hbody⟩ := fnClean_parts hf
  have hr := enter_rel (L := fun _ => True) hp hf ht hc hpc hen hve ho hmv hem
  have hF := enter_frame hp hf ht hc hpc hen hve (ht.val.length.trans ht.conv.length.symm) ho hmv hem
  have hK := hF.kept (p := p) fun x hx => enter_mark hf ht hve (fun _ _ => rfl) hx
  obtain ⟨r1, h1, hs1⟩ := ih1 _ _ (Block.names f.body ++ f.ensNames) hp (hr.mono fun _ _ => trivial)
    (hK.imp fun x hx => Fn.keepsV_req hx) (VKept.enter ht hve) hreq
  obtain ⟨t, rfl, hrt, hmt⟩ := hs1.okInv
  have hv1 : VCall (enter f tgt args G) t := views_checkAll_vcall hp (Fn.clean_req hf) h1
  obtain ⟨rb, h2, hsb, hbec⟩ := ih2 _ _ _ f.ensNames hp hrt ((hK.imp fun x hx => Fn.keepsV_body hx).call hmt hr.inv hv1)
    ((VKept.enter ht hve).call hr.inv hv1) hbody (Fn.clean_views hf).2.2.1 (Fn.clean_vsrc hf)
  have hv2 : FStep ((Block.vlets p f.body).map (rn2 p (frameRen f tgt G.next))) t rb.st := by
    exact ((views_execBlock h2 hp).all (vmade_srcs_block _)).mono (vlets_ren_block hrt.inv.mvrn _)
  obtain ⟨hsig, hout, hstr⟩ := hsb.parts
  obtain ⟨r'', h3, hcr, hrs, hco⟩ := ih3 tgt G rb.st rb.sig hp hf hmv ht.conv ht.nodup hsig hout
    (fun hs => let ⟨a, b⟩ := hstr hs; ⟨a, (hF.mono hmt hrt.inv).mono b a.inv, vframe_body hf hmv ht hve hrt.inv (hr.inv.mono fun _ _ => trivial) hv1 hv2 (hmt.trans b)⟩)
    (fun g ga e => hbec.of_sig e) (retIn_body h2)
  exact ⟨r'', .body hmv h1 h2 h3, hcr, hrs, hco⟩

/-! ### What a `become` hands back by copy (#3134) -/

theorem passOut_same (st : St) (kz : String × String) :
    ∃ E W V, passOut st kz = { st with env := E, views := W, ver := V } := by
  unfold passOut; split
  · exact ⟨st.env, st.views, st.ver, rfl⟩
  · exact ⟨_, _, _, rfl⟩

theorem passOuts_same : ∀ (cs : List (String × String)) (st : St),
    ∃ E W V, cs.foldl passOut st = { st with env := E, views := W, ver := V }
  | [], st => ⟨st.env, st.views, st.ver, rfl⟩
  | kz :: cs, st => by
    obtain ⟨E, W, V, e⟩ := passOut_same st kz
    obtain ⟨E', W', V', e'⟩ := passOuts_same cs (passOut st kz)
    exact ⟨E', W', V', by rw [List.foldl_cons, e', e]⟩

theorem passOut_other {st : St} {kz : String × String} {z : String} (h : kz.1 ≠ z) :
    (passOut st kz).env[z]? = st.env[z]? ∧ (passOut st kz).ver z = st.ver z ∧
      (passOut st kz).views[z]? = st.views[z]? := by
  unfold passOut; split
  · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨by show ((st.env.insert _ _))[z]? = _; rw [getElem?_insert_env, if_neg h], ?_, ?_⟩
    · show (if z ∈ [kz.1] then _ else _) = _
      rw [if_neg (by simpa using Ne.symm h)]
    · show (st.views.erase kz.1)[z]? = _
      rw [Std.HashMap.getElem?_erase]; simp [h]

theorem passOuts_other : ∀ {cs : List (String × String)} {st : St} {z : String}, (∀ kz ∈ cs, kz.1 ≠ z) →
    (cs.foldl passOut st).env[z]? = st.env[z]? ∧ (cs.foldl passOut st).ver z = st.ver z ∧
      (cs.foldl passOut st).views[z]? = st.views[z]?
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | kz :: cs, st, z, h => by
    obtain ⟨h1, h2, h3⟩ := passOuts_other (cs := cs) (st := passOut st kz) fun kz' hm => h kz' (List.mem_cons_of_mem _ hm)
    obtain ⟨g1, g2, g3⟩ := passOut_other (st := st) (h kz List.mem_cons_self)
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3⟩

theorem passOuts_grow : ∀ {cs : List (String × String)} {st : St} {z : String}, (st.env[z]?).isSome →
    ((cs.foldl passOut st).env[z]?).isSome
  | [], _, _, h => h
  | kz :: cs, st, z, h => passOuts_grow (cs := cs) (by
      unfold passOut; split
      · exact h
      · show ((st.env.insert _ _))[z]?.isSome
        rw [getElem?_insert_env]; split
        · rfl
        · exact h)

/-- A location a `become` copies to from one source, which it copies to nowhere, takes the source's
value and has no entry. -/
theorem passOuts_get : ∀ {cs : List (String × String)} {st : St} {d k : String} {w : Value},
    (∀ kz ∈ cs, kz.1 = d → kz.2 = k) → (∀ kz ∈ cs, kz.1 ≠ k) → (d, k) ∈ cs → st.env[k]? = some w →
    (cs.foldl passOut st).env[d]? = some w ∧ (cs.foldl passOut st).views[d]? = none
  | [], _, _, _, _, _, _, hm, _ => by cases hm
  | kz :: cs, st, d, k, w, hs, hk, hm, hw => by
    rw [List.foldl_cons]
    have hw' : (passOut st kz).env[k]? = some w := by
      rw [(passOut_other (hk kz List.mem_cons_self)).1, hw]
    have hs' : ∀ kz' ∈ cs, kz'.1 = d → kz'.2 = k := fun kz' h => hs kz' (List.mem_cons_of_mem _ h)
    have hk' : ∀ kz' ∈ cs, kz'.1 ≠ k := fun kz' h => hk kz' (List.mem_cons_of_mem _ h)
    by_cases hin : (d, k) ∈ cs
    · exact passOuts_get hs' hk' hin hw'
    · have hrest : ∀ kz' ∈ cs, kz'.1 ≠ d := fun kz' h e => hin (by
        have e2 := hs' kz' h e
        rw [show kz' = (d, k) from Prod.ext e e2] at h; exact h)
      obtain ⟨h1, -, h3⟩ := passOuts_other (st := passOut st kz) hrest
      rw [h1, h3]
      have hkz : kz = (d, k) := by
        rcases List.mem_cons.1 hm with e | e
        · exact e.symm
        · exact (hin e).elim
      subst hkz
      unfold passOut
      simp only [hw]
      exact ⟨by simp [touch, getElem?_insert_env], by simp [touch, Std.HashMap.getElem?_erase]⟩

theorem passEnd_weak (hw : e.weak = true) (hs : SigRel e e') :
    passEnd cs (.err e' s) = .err e' s := by
  cases e <;> simp [Sig.weak] at hw <;> simp only [SigRel] at hs
  all_goals first | (subst hs; rfl) | (obtain ⟨w, rfl⟩ := hs; rfl)

theorem passEnd_err (cs : List (String × String)) (e : Sig) (s : St) : ∃ s', passEnd cs (.err e s) = .err e s' := by
  cases e <;> exact ⟨_, rfl⟩

/-- What a `become` hands back by copy goes to locations of the frame's own: the frame's results
relate as the run it became has them. -/
theorem passEnd_rel {cs : List (String × String)} {G0 : St} {ns : List String} {tgt : List (Option String)}
    {r : Res (Value × List (Option Value))} {r' : Res Value}
    (hd : ∀ kz ∈ cs, ∃ y, kz.1 = key G0.next y) (hlt : G0.next < r'.st.next)
    (hpn : ∀ y, G0.ptrs[key G0.next y]? = none) (hk : ∀ k, some k ∈ tgt → Keyed k G0.next)
    (h : CallRel saved ns tgt G0 r r') : CallRel saved ns tgt G0 r (passEnd cs r') := by
  have hnd : ∀ z, Keyed z G0.next → ∀ kz ∈ cs, kz.1 ≠ z := fun z hz kz hm e => by
    obtain ⟨y, ey⟩ := hd kz hm; rw [ey] at e; exact hz.ne_key e.symm
  have hstep : ∀ {G'}, G0.next < G'.next → Step tgt G0 G' → Step tgt G0 (cs.foldl passOut G') := fun {G'} hl hst => by
    obtain ⟨E, W, V, e⟩ := passOuts_same cs G'
    refine ⟨?_, fun z hz => passOuts_grow (hst.grow z hz), fun z hz hT hpt => ?_, fun z hz => ?_, ?_,
      fun k hk => ?_, fun z hz hT hpt => ?_⟩
    · rw [e]; exact hst.next
    · rw [(passOuts_other (hnd z hz)).1]; exact hst.keep z hz hT hpt
    · by_cases hz' : ∃ kz ∈ cs, kz.1 = z
      · obtain ⟨kz, hm, rfl⟩ := hz'
        obtain ⟨y, ey⟩ := hd kz hm
        rw [e, ey]; exact ⟨G0.next, y, rfl, hl⟩
      · rw [(passOuts_other fun kz hm e' => hz' ⟨kz, hm, e'⟩).1] at hz
        rw [e]; exact hst.clean z hz
    · rw [e]; exact ⟨hst.pclean.keys, hst.pclean.ptrs⟩
    · rw [e]; exact hst.pkeep k hk
    · rw [(passOuts_other (hnd z hz)).2.1]; exact hst.wkeep z hz hT hpt
  have hout : ∀ {G'}, (cs.foldl passOut G').out = G'.out := fun {G'} => by
    obtain ⟨E, W, V, e⟩ := passOuts_same cs G'; rw [e]
  have hP : ∀ {outs G'}, PtrOuts ns outs G0 G' := fun _ _ _ _ _ he => by rw [hpn] at he; cases he
  have hPF : ∀ {outs G'}, PtrOutsF ns outs G0 G' := fun _ _ _ _ _ he => by rw [hpn] at he; cases he
  rcases r with ⟨⟨v, outs⟩, s⟩ | ⟨e, s⟩ <;> rcases r' with ⟨v', G'⟩ | ⟨e', G'⟩
  · obtain ⟨h1, h2, h3, ho, hst, -⟩ := h
    refine ⟨h1, h2, h3.trans hout.symm, ?_, hstep hlt hst, hP⟩
    refine All2.of_get ho.length fun j o t hj ht k hk' => ?_
    obtain ⟨t', ht', hr⟩ := All2.get ho hj
    rw [ht] at ht'; cases ht'
    subst hk'
    obtain ⟨w, e1, e2⟩ := hr k rfl
    exact ⟨w, e1, by rw [(passOuts_other (hnd k (hk k (List.mem_of_getElem? ht)))).1]; exact e2⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨h1, h2⟩ := h
    by_cases hw : e.weak = true
    · rw [if_pos hw] at h2
      rw [passEnd_weak hw h2]
      exact ⟨h1, by rw [if_pos hw]; exact h2⟩
    · rw [if_neg hw] at h2
      obtain ⟨v, outs, rfl, rfl, h3, hfo, hst, -⟩ := h2
      refine ⟨h1.trans hout.symm, ?_⟩
      rw [if_neg hw]
      refine ⟨v, outs, rfl, rfl, h3, ?_, hstep hlt hst, hPF⟩
      refine All2.of_get hfo.length fun j o t hj ht k hk' => ?_
      obtain ⟨t', ht', hr⟩ := All2.get hfo hj
      rw [ht] at ht'; cases ht'
      subst hk'
      rw [(passOuts_other (hnd k (hk k (List.mem_of_getElem? ht)))).1]; exact hr k rfl

theorem passEnd_retSync {cs : List (String × String)} {n : Nat} {tgt : List (Option String)} {r' : Res Value}
    (hd : ∀ kz ∈ cs, ∃ y, kz.1 = key n y) (h : RetSync n tgt r') : RetSync n tgt (passEnd cs r') := by
  intro v G' hr e he hk ht
  cases r' with
  | ok v0 G0' =>
    simp only [passEnd, Res.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨E, W, V, eq⟩ := passOuts_same cs G0'
    have hne : ∀ kz ∈ cs, kz.1 ≠ e.1 := fun kz hm e' => by
      obtain ⟨y, ey⟩ := hd kz hm; rw [ey] at e'; exact hk.ne_key e'.symm
    rw [(passOuts_other hne).1]
    have he' : G0'.rview = some e := by rw [eq] at he; exact he
    exact h _ _ rfl e he' hk ht
  | err e' s => obtain ⟨s', e2⟩ := passEnd_err cs e' s; rw [e2] at hr; cases hr

theorem mem_becomeCopies {f g : Fn} {tgt : List (Option String)} {ρ : String → String} {m : Nat} {d k : String}
    (h : (d, k) ∈ becomeCopies f tgt ρ g m) : ∃ (j : Nat) (q q' : Param), f.params[j]? = some q ∧ q.conv = .inout ∧
      tgt[j]? = some none ∧ g.params[j]? = some q' ∧ d = ρ q.name ∧ k = key m q'.name := by
  obtain ⟨⟨⟨q, t⟩, q'⟩, hm, e⟩ := List.mem_filterMap.1 h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
  simp only [List.getElem?_zip_eq_some] at hj
  simp only at e
  split at e
  · rename_i hc
    cases e
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hc
    obtain ⟨hc1, rfl⟩ := hc
    exact ⟨j, q, q', hj.1.1, hc1, hj.1.2, hj.2, rfl, rfl⟩
  · cases e

theorem becomeCopies_of {f g : Fn} {tgt : List (Option String)} {ρ : String → String} {m j : Nat} {q q' : Param}
    (hq : f.params[j]? = some q) (hio : q.conv = .inout) (ht : tgt[j]? = some none) (hq' : g.params[j]? = some q') :
    (ρ q.name, key m q'.name) ∈ becomeCopies f tgt ρ g m :=
  List.mem_filterMap.2 ⟨((q, none), q'), List.mem_iff_getElem?.2 ⟨j, by simp [List.getElem?_zip_eq_some, hq, ht, hq']⟩,
    by simp [hio]⟩

/-- What a `become` hands back: at each `inout` parameter with no location of the caller's, the
final value of the parameter in its position of the function it became. -/
theorem becCOuts {f g' : Fn} {tgt : List (Option String)} {G0 G G' s : St} {outs : List (Option Value)}
    {gargs : List Value} (hnd : (f.params.map (·.name)).Nodup) (hlt : G0.next < G.next)
    (hl : f.inouts.length = gargs.length)
    (hb : All2 (fun (xa : Option String × Value) (q : Param) => ∀ y, xa.1 = some y →
      q.conv = .inout ∧ s.env[y]? = some xa.2) (f.inouts.zip gargs) g'.params)
    (hco : COuts p g' tgt G outs G') :
    COuts p f tgt G0 outs ((becomeCopies f tgt (frameRen f tgt G0.next) g' G.next).foldl passOut G') := by
  intro j q hq hio ht
  have hjl : j < gargs.length := by
    rw [← hl, show f.inouts.length = f.params.length by simp [Fn.inouts]]
    exact (List.getElem?_eq_some_iff.1 hq).1
  have hi : f.inouts[j]? = some (some q.name) := by simp [Fn.inouts, List.getElem?_map, hq, hio]
  obtain ⟨q', hq', hr⟩ := All2.get hb
    (List.getElem?_zip_eq_some (z := (some q.name, gargs[j])).2 ⟨hi, List.getElem?_eq_getElem hjl⟩)
  obtain ⟨w, h1, h2, -⟩ := hco j q' hq' (hr q.name rfl).1 ht
  have hfr : ∀ {i : Nat} {q2 : Param}, f.params[i]? = some q2 → tgt[i]? = some none →
      frameRen f tgt G0.next q2.name = key G0.next q2.name := fun hi2 ht2 =>
    frameRen_none hnd (List.mem_iff_getElem?.2 ⟨_, List.getElem?_zip_eq_some.2 ⟨hi2, ht2⟩⟩)
  have hm := becomeCopies_of (ρ := frameRen f tgt G0.next) (m := G.next) hq hio ht hq'
  rw [hfr hq ht] at hm
  obtain ⟨e1, e2⟩ := passOuts_get (st := G') (w := w) (fun kz hm' ed => by
      obtain ⟨d, k⟩ := kz
      obtain ⟨j2, q2, q2', hq2, -, ht2, hq2', e3, e4⟩ := mem_becomeCopies hm'
      simp only at ed ⊢
      rw [e3, hfr hq2 ht2] at ed
      have := nodup_get_inj hnd (i := j2) (j := j) (a := q.name) (by simp [List.getElem?_map, hq2, (key_inj ed).2])
        (by simp [List.getElem?_map, hq])
      subst this
      rw [hq] at hq2; cases hq2
      rw [hq'] at hq2'; cases hq2'
      exact e4)
    (fun kz hm' e => by
      obtain ⟨d, k⟩ := kz
      obtain ⟨j2, q2, q2', hq2, -, ht2, -, e3, -⟩ := mem_becomeCopies hm'
      simp only at e
      rw [e3, hfr hq2 ht2] at e
      have := (key_inj e).1; omega) hm h2
  exact ⟨w, h1, e1, fun e y e0 he => by rw [e2] at he; cases he⟩

/-- A frame whose body holds a `become` has no pointer entry: a call records one only at a
parameter the function keeps (`Frame.keeps`), and a body that holds a `become` keeps none (#3134). -/
theorem Frame.noEntBec (h : Frame f tgt G0 G) (hK : Bec (Block.noWrite · f.body)) :
    NoEnt p (frameRen f tgt G0.next) G := fun x _ => by
  cases e : G.ptrs[frameRen f tgt G0.next x]? with
  | none => rfl
  | some _ =>
    have := Fn.keeps_body (h.keeps (by rw [e]; rfl)); rw [show Block.noWrite x f.body = false from hK x] at this
    cases this

/-- The end of a frame that becomes another function: the run it became, with the copies the
`become` hands back (`passEnd`). -/
theorem become_end {f g' : Fn} {tgt : List (Option String)} {G0 G s : St} {gargs : List Value} {ns' : List String}
    {r : Res (Value × List (Option Value))} {r' : Res Value}
    (hf : f.clean p = true) (hF : Frame f tgt G0 G) (hn : ∀ y, G0.ptrs[key G0.next y]? = none)
    (hl : f.inouts.length = gargs.length)
    (hb : All2 (fun (xa : Option String × Value) (q : Param) => ∀ y, xa.1 = some y →
      q.conv = .inout ∧ s.env[y]? = some xa.2) (f.inouts.zip gargs) g'.params)
    (hlt : G.next < r'.st.next)
    (hcr : CallRel saved ns' tgt G r r') (hrs : RetSync G.next tgt r') (hco : CopyOuts p g' tgt G r r') :
    CallRel saved (f.params.map (·.name)) tgt G0 r (passEnd (becomeCopies f tgt (frameRen f tgt G0.next) g' G.next) r') ∧
      RetSync G0.next tgt (passEnd (becomeCopies f tgt (frameRen f tgt G0.next) g' G.next) r') ∧
      CopyOuts p f tgt G0 r (passEnd (becomeCopies f tgt (frameRen f tgt G0.next) g' G.next) r') := by
  have hnd := Fn.clean_nodup hf
  have hd : ∀ kz ∈ becomeCopies f tgt (frameRen f tgt G0.next) g' G.next, ∃ y, kz.1 = key G0.next y :=
    fun ⟨d, k⟩ hm => by
    obtain ⟨j, q, -, hq, -, ht, -, rfl, -⟩ := mem_becomeCopies hm
    exact ⟨q.name, frameRen_none hnd (List.mem_iff_getElem?.2 ⟨j, List.getElem?_zip_eq_some.2 ⟨hq, ht⟩⟩)⟩
  refine ⟨passEnd_rel hd (Nat.lt_trans hF.next hlt) hn hF.keyed (hcr.lift hF.step hn),
    passEnd_retSync hd (hrs.mono (Nat.le_of_lt hF.next)), ?_⟩
  rcases r with ⟨⟨v, outs⟩, s0⟩ | ⟨e, s0⟩ <;> rcases r' with ⟨v', G'⟩ | ⟨e', G'⟩
  · exact becCOuts (p := p) hnd hF.next hl hb hco
  · obtain ⟨s', e2⟩ := passEnd_err (becomeCopies f tgt (frameRen f tgt G0.next) g' G.next) e' G'
    rw [e2]; trivial
  · trivial
  · obtain ⟨-, h2⟩ := hcr
    by_cases hw : e.weak = true
    · rw [if_pos hw] at h2
      rw [passEnd_weak hw h2]
      intro v outs he
      subst he; simp [Sig.weak] at hw
    · rw [if_neg hw] at h2
      obtain ⟨v1, outs1, rfl, rfl, -⟩ := h2
      intro v outs he
      simp [failV] at he
      obtain ⟨rfl, rfl⟩ := he
      exact becCOuts (p := p) hnd hF.next hl hb (hco v1 outs1 rfl)

theorem sim_afterBody_become (h1 : p.fns[g]? = some g') (_ : YanCore.InvokeLoop p saved g' gargs st r)
    (ih : MInvoke p saved g' gargs st r) : MAfter p saved f (some (.become g gargs)) st r :=
  fun tgt G0 G sig' hp hf hmv hconv hnd hsig ho hst hbec _ => by
  cases sig' with
  | none => exact hsig.elim
  | some e' =>
    simp only [OSigRel, SigRel] at hsig
    subst hsig
    obtain ⟨hr, hF, hV⟩ := hst rfl
    obtain ⟨hK, hbs⟩ := hbec g gargs rfl g gargs st rfl
    obtain ⟨hl, hb, hvw⟩ := hbs g' h1
    obtain ⟨-, hout⟩ := outsOk_frame hf hconv hr hF
    obtain ⟨hc', hv⟩ := bec_tgt f.params tgt gargs g'.params hconv hout hb
      (hl.symm.trans (by simp [Fn.inouts])) fun k hk => (hF.keyed k hk).mono (Nat.le_of_lt hF.next)
    have hne : ∀ k, some k ∈ tgt → G.ptrs[k]? = none := fun k hk => by
      rw [hF.pkeep k ((hF.keyed k hk).mono (Nat.le_succ _))]; exact hF.noent k hk
    obtain ⟨r', h2, hcr, hrs, hco⟩ := ih tgt G hp (hp.fns g g' h1)
      ⟨hc', hv, hnd, hne, fun k hk => (hr.inv.vclean k hk).mono (Nat.le_succ _), hV.tnone⟩ hF.clean
      (hF.pclean.mono (Nat.le_succ _)) (EntOk.none hF.pclean) (VEntOk.none hr.inv.vclean) ho
      (TgtFree.of_conv (hp.fns g g' h1) hc' (bec_noView f.params tgt g'.params hvw fun q k hm => (hmv q k hm).2)
        (hmv.tgts hconv.length)) (EntMv.none hF.pclean)
    obtain ⟨h3, h4, h5⟩ := become_end hf hF (hF.noEnt hf (hF.noEntBec hK)) hl hb (views_invokeLoop h2 hp (hp.fns g g' h1)).2 hcr hrs hco
    exact ⟨_, .become h1 h2, h3, h4, h5⟩

theorem sim_afterBody_becomeUnknown (h1 : p.fns[g]? = none) :
    MAfter p saved f (some (.become g gargs)) st
      (.err (.unsupported s!"become to `{g}`") (withEnv saved st)) :=
  fun tgt G0 G sig' _ _ _ _ _ hsig ho _ _ _ => by
  cases sig' with
  | none => exact hsig.elim
  | some e' =>
    simp only [OSigRel, SigRel] at hsig
    subst hsig
    exact ⟨_, .becomeUnknown h1, ⟨ho, by simp [Sig.weak, SigRel]⟩, RetSync.err, fun _ _ e => by cases e⟩

/-- A frame that returns hands back the entry of the variable it returns. Where that entry's source
is a location of an older frame and no target, it is one the frame can neither name nor write
(`Inv.vsrc`), so the `ensures` clauses leave it as it was and the entry stays in sync. -/
theorem retSync_ret {G0 : St} {r : Res Unit} {r' : Res Unit} (hp : Good p) (h1 : sig = none ∨ ∃ v, sig = some (.ret v))
    (hi : Inv p L (frameRen f tgt G0.next) G) (hR : RetIn p (frameRen f tgt G0.next) sig G)
    (hx : p.nul "out" = false)
    (hs : Sim p L (frameRen f tgt G0.next) { G with env := G.env.insert (frameRen f tgt G0.next "out") w } r r') :
    RetSync G0.next tgt ((r'.elim (fun e => throw e.escape) fun _ => pure (retValue sig)).setRview
      (if sig.isSome then G.rview else none)) := by
  intro v G' hr e he hk ht
  cases r' with
  | err e' s' => simp [Res.elim, throw_apply, Res.setRview] at hr
  | ok u t =>
    simp only [Res.elim, pure_apply, Res.setRview, Res.ok.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rcases h1 with rfl | ⟨v0, rfl⟩
    · simp at he
    · simp only [Option.isSome_some, if_true] at he
      obtain ⟨y, hy1, hy2⟩ := hR v0 e rfl he
      have hyn : p.nul y = false := by
        cases hn : p.nul y
        · rfl
        · rw [rn_nul hn] at hy2
          have := (hi.vclean y (by rw [hy2]; rfl)).nul hp
          rw [hn] at this; cases this
      rw [rn_of hyn] at hy1 hy2
      have hv := atomValue_var_inv hy1 (hi.nnul hp hyn)
      have hF : Foreign p (frameRen f tgt G0.next) G e.1 := by
        rcases hi.vsrc y e hyn hy2 with ⟨z, -, ez⟩ | hF
        · exfalso
          rw [frameRen_eq] at ez
          rcases fr_cases G0.next _ tgt z with ⟨k, hk', e2, -⟩ | e2
          · rw [e2] at ez; rw [ez] at ht; exact ht hk'
          · rw [e2] at ez; exact hk.ne_key ez
        · exact hF
      obtain ⟨s, hs1, hlo, hhi, hs4⟩ := hi.vfor y e hyn hy2 hF e hy2
      rw [hv] at hs4
      obtain ⟨h1', h2'⟩ := hs
      cases r with
      | err => simp [RRel] at h1'
      | ok a s0 =>
        have hkeep : t.env[e.1]? = (G.env.insert (frameRen f tgt G0.next "out") w)[e.1]? :=
          (h2' trivial).keep e.1 hF.1 hF.2
        refine ⟨s, ?_, hlo, hhi, hs4⟩
        show t.env[e.1]? = _
        rw [hkeep, getElem?_insert_env, if_neg (fun e' => hF.ne hx e'.symm)]; exact hs1

theorem sim_afterBody_ret (h1 : sig = none ∨ ∃ v, sig = some (.ret v))
    (_ : YanCore.CheckAll p (setOut (retValue sig) st) f.ensures r)
    (ih : MCheck p (setOut (retValue sig) st) f.ensures r) :
    MAfter p saved f sig st (r.elim (abort f saved) fun _ => leave f saved (retValue sig)) :=
  fun tgt G0 G sig' hp hf _ hconv _ hsig _ hst _ hR => by
  obtain ⟨-, hens, -⟩ := fnClean_parts hf
  have e1 : sig' = sig := by
    rcases h1 with rfl | ⟨v, rfl⟩ <;> cases sig' <;> simp only [OSigRel, SigRel] at hsig <;>
      first | rfl | rw [hsig]
  subst e1
  obtain ⟨hr, hF, hV⟩ := hst (by rcases h1 with rfl | ⟨v, rfl⟩ <;> simp [OStrong, Sig.weak])
  have hx := out_nnul hf
  have hvo : ¬VMark p (frameRen f tgt G0.next) G "out" := fun hm => (hV.mark _ hx hm).elim
    (Fn.clean_views hf).2.2.2.2 fun h' => by simp [Fn.keepsV] at h'
  have hn : G.ptrs[frameRen f tgt G0.next "out"]? = none := by
    cases e : G.ptrs[frameRen f tgt G0.next "out"]?
    · rfl
    · have := hF.keeps (x := "out") (by rw [e]; rfl); simp [Fn.keeps] at this
  obtain ⟨r', h2, hs⟩ := ih _ _ [] hp
    ((hr.insert hp hx _ (VMark.freeV hvo) (SyncAt.of_none hn)).mono fun x hx => by simpa [Fn.ensNames] using hx)
    ((hF.keptEns hf hV).env _) (fun w y e hw hy he => Frame.vkeptEns hf hV w y e hw hy he) hens
  have hr0 := hr.mono (L' := (· ∈ ([] : List String))) fun _ h => by simp at h
  exact ⟨_, .ret h1 (by rw [rn_of hx]; exact h2), (ret_call hf hconv hr0 hF hvo hn _ hs).setRview _,
    retSync_ret hp h1 hr0.inv hR hx hs, (ret_copy hf hconv hr0 hF hV.vfor hvo hn _ hs).setRview _⟩

theorem sim_afterBody_abort (h1 : s.plain = true) : MAfter p saved f (some s) st (abort f saved s st) :=
  fun tgt G0 G sig' _ hf _ hconv _ hsig ho hst _ _ => by
  cases sig' with
  | none => exact hsig.elim
  | some e' => exact ⟨_, .abort (hsig.plain h1), abort_call hf hconv ho hsig (fun hw =>
    let ⟨a, b, _⟩ := hst hw; ⟨a, b⟩), RetSync.err, abort_copy hf hconv fun hw => let ⟨a, b, c⟩ := hst hw; ⟨a, b, c.vfor⟩⟩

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

theorem outcome_rel (h : CallRel saved ns tgt G r r') : OutcomeRel (outcome r) (outcome r') := by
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
  noent k hk := by obtain ⟨_, _, e⟩ := List.mem_map.1 hk; cases e
  vclean k hk := by simp at hk
  vnoent k _ := by simp

theorem pclean_empty : PClean ({} : St) n := ⟨fun k h => by simp at h, fun k z ⟨g, ls, e, _⟩ => by simp at e⟩

theorem clean_empty : Clean ({} : St) := fun z h => by simp at h

/-- T2: a run of a clean module under copy-in, copy-out is a run under the reference semantics
with the same outcome and output. -/
theorem t2 (hp : Good (Prog.ofModule m)) (h : YanCore.RunsTo m o) : ∃ o', RunsTo m o' ∧ OutcomeRel o o' := by
  cases h with
  | noMain hf => exact ⟨_, .noMain hf, OutcomeRel.refl _⟩
  | main hf h =>
    obtain ⟨r', h', hr⟩ := sim_invokeLoop h _ {} hp (hp.fns _ _ hf) (tgtOk_main _) clean_empty pclean_empty
      (EntOk.none pclean_empty) (VEntOk.none fun k hk => by simp at hk) rfl
      (TgtFree.of_conv (hp.fns _ _ hf) (tgtOk_main _).conv (fun _ _ hm => by simpa using (List.of_mem_zip hm).2)
        fun k hk => by simp at hk)
      (EntMv.none pclean_empty)
    exact ⟨_, .main hf h', outcome_rel hr.1⟩

theorem good_of_typeOk (h : m.typeOk = true) (hc : m.clean = true) : Good (Prog.ofModule m) := by
  simp only [Module.typeOk, Bool.and_eq_true, List.all_eq_true] at h
  simp only [Module.clean, List.all_eq_true, Bool.and_eq_true] at hc
  replace hc := fun f hf => (hc f hf).1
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
