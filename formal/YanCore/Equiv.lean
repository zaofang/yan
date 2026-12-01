import YanCore.Step

/-! The inductive semantics equals the interpreter (formal core, phase 1).

`sound`: a result the interpreter gives with some fuel, other than running out, is derivable.
`complete`: a derivable result is what the interpreter gives with all large enough fuel.
Together: `equiv`, and the relation is deterministic. -/

namespace YanCore

open M

set_option maxHeartbeats 200000

@[simp] theorem Res.oof_ok (a : α) (s : St) : (Res.ok a s).oof = false := rfl
@[simp] theorem Res.oof_err (e : Sig) (s : St) : (Res.err e s : Res α).oof = e.isOof := rfl

theorem oof_contra {r : Res α} (hno : r.oof = false) (h : r = .err .outOfFuel s) : False := by
  subst h; cases hno

theorem Res.andThen_oof {r : Res α} {k : α → M β} (h : (r.andThen k).oof = false) : r.oof = false := by
  cases r <;> simp_all [Res.andThen]

theorem abort_oof (h : ((abort f saved e : M α) st).oof = false) : e.isOof = false := by
  cases e <;> first | rfl | (simp only [abort, M.bind_apply, restoreEnv, M.modify_apply,
    M.throw_apply, Sig.escape] at h; cases h)

theorem Res.elim_abort_oof {r : Res α} {k : α → M β} (h : (r.elim (abort f saved) k).oof = false) :
    r.oof = false := by
  cases r with
  | ok => rfl
  | err e s => exact abort_oof h

theorem afterBody_oof : (afterBody n p saved f (some .outOfFuel) st).oof = true := rfl

/-- `t` did not run out of fuel, else `h` (which mentions `t`) would be absurd. -/
syntax "no_oof " term " using " ident : tactic
macro_rules
  | `(tactic| no_oof $t using $h) => `(tactic|
      (cases hx : $t with
       | ok => rfl
       | err e s => cases e <;> first | rfl | (rw [hx] at $h:ident; exact (oof_contra $h rfl).elim)))

structure SoundAt (n : Nat) : Prop where
  invokeLoop : ∀ {p saved f args st r}, invokeLoop n p saved f args st = r → r.oof = false →
    InvokeLoop p saved f args st r
  checkAll : ∀ {p st rs r}, checkAll n p rs st = r → r.oof = false → CheckAll p st rs r
  callFn : ∀ {p st c r}, callFn n p c st = r → r.oof = false → CallFn p st c r
  evalRhs : ∀ {p st rhs r}, evalRhs n p rhs st = r → r.oof = false → EvalRhs p st rhs r
  execBlock : ∀ {p st b r}, execBlock n p b st = r → r.oof = false → ExecBlock p st b r
  execSeq : ∀ {p jps st ss r}, execSeq n p jps ss st = r → r.oof = false → ExecSeq p jps st ss r
  runJp : ∀ {p jps st k args r}, runJp n p jps k args st = r → r.oof = false →
    RunJp p jps st k args r
  execStmt : ∀ {p st s r}, execStmt n p s st = r → r.oof = false → ExecStmt p st s r
  loopIter : ∀ {p st l body r}, loopIter n p l body st = r → r.oof = false →
    LoopIter p st l body r
  execPar : ∀ {p st bs r}, execPar n p bs st = r → r.oof = false → ExecPar p st bs r

theorem sound_zero : SoundAt 0 where
  invokeLoop h hno := by subst h; exact (oof_contra hno rfl).elim
  checkAll h hno := by subst h; exact (oof_contra hno rfl).elim
  callFn h hno := by subst h; exact (oof_contra hno rfl).elim
  evalRhs h hno := by subst h; exact (oof_contra hno rfl).elim
  execBlock h hno := by subst h; exact (oof_contra hno rfl).elim
  execSeq h hno := by subst h; exact (oof_contra hno rfl).elim
  runJp h hno := by subst h; exact (oof_contra hno rfl).elim
  execStmt h hno := by subst h; exact (oof_contra hno rfl).elim
  loopIter h hno := by subst h; exact (oof_contra hno rfl).elim
  execPar h hno := by subst h; exact (oof_contra hno rfl).elim

section
variable (ih : SoundAt n)
include ih

theorem sound_checkAll : checkAll (n+1) p rs st = r → r.oof = false → CheckAll p st rs r := by
  intro hr hno; subst hr
  cases rs with
  | nil => exact .nil
  | cons rh rs =>
    rw [checkAll_cons] at hno ⊢
    cases he : evalRhs n p rh st with
    | err e s => rw [he] at hno; exact .err (ih.evalRhs he hno)
    | ok v s =>
      rw [he] at hno
      dsimp only [Res.andThen] at hno ⊢
      cases hb : asBool v s with
      | err e s' => exact .notBool (ih.evalRhs he rfl) hb
      | ok b s' =>
        rw [hb] at hno
        cases b
        · exact .false_ (ih.evalRhs he rfl) hb
        · exact .true_ (ih.evalRhs he rfl) hb (ih.checkAll rfl hno)

theorem sound_execPar : execPar (n+1) p bs st = r → r.oof = false → ExecPar p st bs r := by
  intro hr hno; subst hr
  cases bs with
  | nil => exact .nil
  | cons b bs =>
    rw [execPar_cons] at hno ⊢
    cases he : execBlock n p b st with
    | ok u s => cases u; rw [he] at hno; exact .ok (ih.execBlock he rfl) (ih.execPar rfl hno)
    | err e s => rw [he] at hno; exact .err (ih.execBlock he hno)

theorem sound_execBlock : execBlock (n+1) p b st = r → r.oof = false → ExecBlock p st b r := by
  intro hr hno; subst hr
  rw [execBlock_succ] at hno ⊢
  exact .mk (ih.execSeq rfl hno)

theorem sound_execSeq : execSeq (n+1) p jps ss st = r → r.oof = false → ExecSeq p jps st ss r := by
  intro hr hno; subst hr
  cases ss with
  | nil => exact .nil
  | cons s ss =>
    rw [execSeq_cons] at hno ⊢
    cases hj : s.isJp
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hno ⊢
      cases he : execStmt n p s st with
      | ok u s1 => cases u; rw [he] at hno; exact .ok hj (ih.execStmt he rfl) (ih.execSeq rfl hno)
      | err e s1 =>
        rw [he] at hno
        cases e with
        | jump k a =>
          dsimp only [Res.catchThen, seqHandler, Res.andThen] at hno ⊢
          cases hr : runJp n p jps k a s1 with
          | ok u s2 =>
            cases u
            rw [hr] at hno
            exact .jumpOk hj (ih.execStmt he rfl) (ih.runJp hr rfl) (ih.execSeq rfl hno)
          | err e2 s2 =>
            rw [hr] at hno
            exact .jumpErr hj (ih.execStmt he rfl) (ih.runJp hr hno)
        | outOfFuel => exact (oof_contra hno rfl).elim
        | _ => exact .err hj (ih.execStmt he rfl) (by intro _ _ h; cases h)
    · simp only [hj, ↓reduceIte] at hno ⊢
      exact .jp hj (ih.execSeq rfl hno)

theorem sound_runJp : runJp (n+1) p jps k args st = r → r.oof = false → RunJp p jps st k args r := by
  intro hr hno; subst hr
  rw [runJp_succ] at hno ⊢
  cases hl : jps.lookup k with
  | none => exact .unknown hl
  | some pb =>
    obtain ⟨ps, body⟩ := pb
    rw [hl] at hno
    dsimp only at hno ⊢
    cases he : execBlock n p body (bindSt (ps.zip args) st) with
    | ok u s => cases u; exact .done hl (ih.execBlock he rfl) rfl
    | err e s =>
      rw [he] at hno
      cases e with
      | jump k' a' => exact .jump hl (ih.execBlock he rfl) (ih.runJp rfl hno)
      | outOfFuel => exact (oof_contra hno rfl).elim
      | _ => exact .done hl (ih.execBlock he rfl) rfl

theorem sound_loopIter : loopIter (n+1) p l body st = r → r.oof = false → LoopIter p st l body r := by
  intro hr hno; subst hr
  rw [loopIter_succ] at hno ⊢
  have hbo : (execBlock n p body st).oof = false := by no_oof execBlock n p body st using hno
  have hb := ih.execBlock rfl hbo
  cases hs : loopStep l (execBlock n p body st) with
  | ok b s =>
    rw [hs] at hno
    cases b
    · exact .exit hb hs
    · exact .again hb hs (ih.loopIter rfl hno)
  | err e s => exact .err hb hs

theorem sound_callFn : callFn (n+1) p c st = r → r.oof = false → CallFn p st c r := by
  intro hr hno; subst hr
  rw [callFn_succ] at hno ⊢
  cases ha : evalArgs p c.args st with
  | err e s => exact .argsErr ha
  | ok vs s =>
    rw [ha] at hno
    dsimp only at hno ⊢
    cases hv : c.viaVar
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hno ⊢
      cases hb : builtin c vs with
      | some act => exact .builtin ha hv hb
      | none =>
        rw [hb] at hno
        dsimp only at hno ⊢
        cases hf : p.fns[c.callee]? with
        | none => exact .unknown ha hv hb hf
        | some f =>
          rw [hf] at hno
          dsimp only at hno ⊢
          have hio : (invokeLoop n p s.env f vs s).oof = false := by
            no_oof invokeLoop n p s.env f vs s using hno
          exact .fn ha hv hb hf (ih.invokeLoop rfl hio)
    · simp only [hv, ↓reduceIte] at hno ⊢
      cases hc : closAt s c.callee with
      | none => exact .closNone ha hv hc
      | some gc =>
        obtain ⟨g, cv⟩ := gc
        rw [hc] at hno
        dsimp only at hno ⊢
        cases hf : closFn p g cv.length c.args with
        | none => exact .closUnknown ha hv hc hf
        | some f =>
          rw [hf] at hno
          dsimp only at hno ⊢
          have hio : (invokeLoop n p s.env f (cv ++ vs) s).oof = false := by
            no_oof invokeLoop n p s.env f (cv ++ vs) s using hno
          exact .clos ha hv hc hf (ih.invokeLoop rfl hio)

theorem sound_evalRhs : evalRhs (n+1) p rhs st = r → r.oof = false → EvalRhs p st rhs r := by
  intro hr hno; subst hr
  rw [evalRhs_succ] at hno ⊢
  cases rhs with
  | call c => exact .call (ih.callFn rfl hno)
  | prop c => exact .prop (ih.callFn rfl hno)
  | try_ c =>
    dsimp only at hno ⊢
    have hco : (callFn n p c st).oof = false := by no_oof callFn n p c st using hno
    exact .try_ (ih.callFn rfl hco)
  | _ => exact .simple rfl

theorem sound_afterBody : afterBody n p saved f sig st = r → r.oof = false →
    AfterBody p saved f sig st r := by
  intro hr hno; subst hr
  cases sig with
  | none =>
    rw [afterBody_ret (.inl rfl)] at hno ⊢
    exact .ret (.inl rfl) (ih.checkAll rfl (Res.elim_abort_oof hno))
  | some e =>
    cases e with
    | ret v =>
      rw [afterBody_ret (.inr ⟨v, rfl⟩)] at hno ⊢
      exact .ret (.inr ⟨v, rfl⟩) (ih.checkAll rfl (Res.elim_abort_oof hno))
    | become g gargs =>
      rw [afterBody_become] at hno ⊢
      cases hg : p.fns[g]? with
      | some g' => rw [hg] at hno; exact .become hg (ih.invokeLoop rfl hno)
      | none => exact .becomeUnknown hg
    | outOfFuel => exact (oof_contra hno rfl).elim
    | _ => exact .abort rfl

theorem sound_invokeLoop : invokeLoop (n+1) p saved f args st = r → r.oof = false →
    InvokeLoop p saved f args st r := by
  intro hr hno; subst hr
  rw [invokeLoop_succ] at hno ⊢
  cases hc : checkAll n p f.requires (frame f args st) with
  | err e s => rw [hc] at hno; exact .requiresErr (ih.checkAll hc (Res.elim_abort_oof hno))
  | ok u s =>
    cases u
    rw [hc] at hno
    dsimp only [Res.elim] at hno ⊢
    have hbo : (execBlock n p f.body s).oof = false := by
      cases hx : execBlock n p f.body s with
      | ok => rfl
      | err e s' =>
        cases e <;> first
          | rfl
          | (rw [hx] at hno; simp only [Res.sig, Res.st] at hno; rw [afterBody_oof] at hno; cases hno)
    exact .body (ih.checkAll hc rfl) (ih.execBlock rfl hbo) (sound_afterBody ih rfl hno)

theorem sound_execStmt : execStmt (n+1) p s st = r → r.oof = false → ExecStmt p st s r := by
  intro hr hno; subst hr
  rw [execStmt_succ] at hno ⊢
  cases s with
  | let_ m pat t rhs => exact .let_ (ih.evalRhs rfl (Res.andThen_oof hno))
  | assign pl rhs => exact .assign (ih.evalRhs rfl (Res.andThen_oof hno))
  | assert rhs => exact .assert (ih.evalRhs rfl (Res.andThen_oof hno))
  | rhs rhs => exact .rhs (ih.evalRhs rfl (Res.andThen_oof hno))
  | loop l body => exact .loop (ih.loopIter rfl hno)
  | par bs => exact .par (ih.execPar rfl hno)
  | if_ c t el =>
    dsimp only at hno ⊢
    cases ha : (atomValue p c >>= asBool) st with
    | err e s => exact .ifErr ha
    | ok b s =>
      rw [ha] at hno
      cases b
      · exact .ifFalse ha (ih.execBlock rfl hno)
      · exact .ifTrue ha (ih.execBlock rfl hno)
  | match_ a arms =>
    dsimp only at hno ⊢
    cases ha : atomValue p a st with
    | err e s => exact .matchErr ha
    | ok v s =>
      rw [ha] at hno
      dsimp only [Res.andThen] at hno ⊢
      cases hs : selectArm p arms v with
      | none => exact .matchNone ha hs
      | some bb =>
        obtain ⟨bs, b⟩ := bb
        rw [hs] at hno
        exact .matchArm ha hs (ih.execBlock rfl hno)
  | _ => exact .simple rfl

end

theorem sound_succ (ih : SoundAt n) : SoundAt (n+1) where
  invokeLoop := sound_invokeLoop ih
  checkAll := sound_checkAll ih
  callFn := sound_callFn ih
  evalRhs := sound_evalRhs ih
  execBlock := sound_execBlock ih
  execSeq := sound_execSeq ih
  runJp := sound_runJp ih
  execStmt := sound_execStmt ih
  loopIter := sound_loopIter ih
  execPar := sound_execPar ih

theorem sound (n : Nat) : SoundAt n := by
  induction n with
  | zero => exact sound_zero
  | succ n ih => exact sound_succ ih

/-! Completeness: a derivation fixes the interpreter's result for all large enough fuel.
Lean has no structural recursion over mutual inductive predicates, so each rule is a lemma
(`cmp_*`, the induction hypotheses as arguments) and the recursors put them together. -/

set_option hygiene false in
/-- `Ev[e, r]`: the expression `e` in the fuel `m` equals `r` for all large enough `m`. -/
macro "Ev[" e:term ", " r:term "]" : term => `(∃ N, ∀ m, N ≤ m → $e = $r)

theorem ev_succ {g : Nat → β} {r : β} (N : Nat) (h : ∀ k, N ≤ k → g (k+1) = r) :
    ∃ N, ∀ m, N ≤ m → g m = r :=
  ⟨N+1, fun m hm => by obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩; exact h k (by omega)⟩

theorem cmp_invokeLoop_requiresErr (_ : CheckAll p (frame f args st) f.requires (.err e s))
    (ih : Ev[checkAll m p f.requires (frame f args st), .err e s]) :
    Ev[invokeLoop m p saved f args st, abort f saved e s] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [invokeLoop_succ, h k hk]; rfl

theorem cmp_invokeLoop_body (_ : CheckAll p (frame f args st) f.requires (.ok () s))
    (_ : ExecBlock p s f.body r) (_ : AfterBody p saved f r.sig r.st r')
    (ih1 : Ev[checkAll m p f.requires (frame f args st), .ok () s])
    (ih2 : Ev[execBlock m p f.body s, r]) (ih3 : Ev[afterBody m p saved f r.sig r.st, r']) :
    Ev[invokeLoop m p saved f args st, r'] := by
  obtain ⟨N1, h1⟩ := ih1; obtain ⟨N2, h2⟩ := ih2; obtain ⟨N3, h3⟩ := ih3
  exact ev_succ (max N1 (max N2 N3)) fun k hk => by
    rw [invokeLoop_succ, h1 k (by omega)]
    dsimp only [Res.elim]
    rw [h2 k (by omega)]
    exact h3 k (by omega)

theorem cmp_afterBody_become (hg : p.fns[g]? = some g') (_ : InvokeLoop p saved g' gargs st r)
    (ih : Ev[invokeLoop m p saved g' gargs st, r]) :
    Ev[afterBody m p saved f (some (.become g gargs)) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ⟨N, fun k hk => by rw [afterBody_become, hg]; exact h k hk⟩

theorem cmp_afterBody_becomeUnknown (hg : p.fns[g]? = none) :
    Ev[afterBody m p saved f (some (.become g gargs)) st,
      .err (.unsupported s!"become to `{g}`") (withEnv saved st)] :=
  ⟨0, fun _ _ => by rw [afterBody_become, hg]⟩

theorem cmp_afterBody_ret (hs : sig = none ∨ ∃ v, sig = some (.ret v))
    (_ : CheckAll p (setOut (retValue sig) st) f.ensures r)
    (ih : Ev[checkAll m p f.ensures (setOut (retValue sig) st), r]) :
    Ev[afterBody m p saved f sig st, r.elim (abort f saved) fun _ => leave f saved (retValue sig)] := by
  obtain ⟨N, h⟩ := ih
  exact ⟨N, fun k hk => by rw [afterBody_ret hs, h k hk]⟩

theorem cmp_afterBody_abort (hp : s.plain) :
    Ev[afterBody m p saved f (some s) st, abort f saved s st] :=
  ⟨0, fun _ _ => afterBody_plain hp⟩

theorem cmp_checkAll_nil : Ev[checkAll m p [] st, .ok () st] := ev_succ 0 fun _ _ => checkAll_nil

theorem cmp_checkAll_err (_ : EvalRhs p st rh (.err e s)) (ih : Ev[evalRhs m p rh st, .err e s]) :
    Ev[checkAll m p (rh :: rs) st, .err e s] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [checkAll_cons, h k hk]; rfl

theorem cmp_checkAll_notBool (_ : EvalRhs p st rh (.ok v s)) (hb : asBool v s = .err e s')
    (ih : Ev[evalRhs m p rh st, .ok v s]) : Ev[checkAll m p (rh :: rs) st, .err e s'] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [checkAll_cons, h k hk]; dsimp only [Res.andThen]; rw [hb]

theorem cmp_checkAll_false (_ : EvalRhs p st rh (.ok v s)) (hb : asBool v s = .ok false s')
    (ih : Ev[evalRhs m p rh st, .ok v s]) :
    Ev[checkAll m p (rh :: rs) st, .err (.panic "contract") s'] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by
    rw [checkAll_cons, h k hk]; dsimp only [Res.andThen]; rw [hb]; rfl

theorem cmp_checkAll_true (_ : EvalRhs p st rh (.ok v s)) (hb : asBool v s = .ok true s')
    (_ : CheckAll p s' rs r) (ih1 : Ev[evalRhs m p rh st, .ok v s]) (ih2 : Ev[checkAll m p rs s', r]) :
    Ev[checkAll m p (rh :: rs) st, r] := by
  obtain ⟨N1, h1⟩ := ih1; obtain ⟨N2, h2⟩ := ih2
  exact ev_succ (max N1 N2) fun k hk => by
    rw [checkAll_cons, h1 k (by omega)]; dsimp only [Res.andThen]; rw [hb]
    exact h2 k (by omega)

theorem cmp_callFn_argsErr (ha : evalArgs p c.args st = .err e s) : Ev[callFn m p c st, .err e s] :=
  ev_succ 0 fun _ _ => by rw [callFn_succ, ha]

theorem cmp_callFn_builtin (ha : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false)
    (hb : builtin c vs = some act) : Ev[callFn m p c st, act s] :=
  ev_succ 0 fun _ _ => by
    rw [callFn_succ, ha]; simp only [hv, Bool.false_eq_true, ↓reduceIte]; rw [hb]

theorem cmp_callFn_unknown (ha : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false)
    (hb : builtin c vs = none) (hf : p.fns[c.callee]? = none) :
    Ev[callFn m p c st, .err (.unsupported s!"call to `{c.callee}`") s] :=
  ev_succ 0 fun _ _ => by
    rw [callFn_succ, ha]; simp only [hv, Bool.false_eq_true, ↓reduceIte]; rw [hb]; dsimp only; rw [hf]

theorem cmp_callFn_fn (ha : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = false)
    (hb : builtin c vs = none) (hf : p.fns[c.callee]? = some f) (_ : InvokeLoop p s.env f vs s r)
    (ih : Ev[invokeLoop m p s.env f vs s, r]) :
    Ev[callFn m p c st, r.catchThen (failHandler c f) (callRet c)] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by
    rw [callFn_succ, ha]; simp only [hv, Bool.false_eq_true, ↓reduceIte]; rw [hb]; dsimp only
    rw [hf]; dsimp only; rw [h k hk]

theorem cmp_callFn_closNone (ha : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = true)
    (hc : closAt s c.callee = none) :
    Ev[callFn m p c st, .err (.unsupported s!"`{c.callee}` is not a closure") s] :=
  ev_succ 0 fun _ _ => by rw [callFn_succ, ha]; simp only [hv, ↓reduceIte]; rw [hc]

theorem cmp_callFn_closUnknown (ha : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = true)
    (hc : closAt s c.callee = some (g, cv)) (hf : closFn p g cv.length c.args = none) :
    Ev[callFn m p c st, .err (.unsupported s!"closure of `{g}`") s] :=
  ev_succ 0 fun _ _ => by rw [callFn_succ, ha]; simp only [hv, ↓reduceIte]; rw [hc]; dsimp only; rw [hf]

theorem cmp_callFn_clos (ha : evalArgs p c.args st = .ok vs s) (hv : c.viaVar = true)
    (hc : closAt s c.callee = some (g, cv)) (hf : closFn p g cv.length c.args = some f)
    (_ : InvokeLoop p s.env f (cv ++ vs) s r) (ih : Ev[invokeLoop m p s.env f (cv ++ vs) s, r]) :
    Ev[callFn m p c st, r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length)] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by
    rw [callFn_succ, ha]; simp only [hv, ↓reduceIte]; rw [hc]; dsimp only
    rw [hf]; dsimp only; rw [h k hk]

theorem cmp_evalRhs_call (_ : CallFn p st c r) (ih : Ev[callFn m p c st, r]) :
    Ev[evalRhs m p (.call c) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [evalRhs_succ]; exact h k hk

theorem cmp_evalRhs_prop (_ : CallFn p st c r) (ih : Ev[callFn m p c st, r]) :
    Ev[evalRhs m p (.prop c) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [evalRhs_succ]; exact h k hk

theorem cmp_evalRhs_try (_ : CallFn p st c r) (ih : Ev[callFn m p c st, r]) :
    Ev[evalRhs m p (.try_ c) st, (r.map tryOk).catch tryHandler] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [evalRhs_succ]; dsimp only; rw [h k hk]

theorem cmp_evalRhs_simple (hc : rhs.calls = false) : Ev[evalRhs m p rhs st, simpleRhs p rhs st] :=
  ev_succ 0 fun _ _ => by rw [evalRhs_succ]; cases rhs <;> first | rfl | cases hc

theorem cmp_execBlock_mk (_ : ExecSeq p (blockJps b) st b r) (ih : Ev[execSeq m p (blockJps b) b st, r]) :
    Ev[execBlock m p b st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execBlock_succ]; exact h k hk

theorem cmp_execSeq_nil : Ev[execSeq m p jps [] st, .ok () st] := ev_succ 0 fun _ _ => execSeq_nil

theorem cmp_execSeq_jp (hj : s.isJp) (_ : ExecSeq p jps st ss r) (ih : Ev[execSeq m p jps ss st, r]) :
    Ev[execSeq m p jps (s :: ss) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execSeq_cons, if_pos hj]; exact h k hk

theorem cmp_execSeq_ok (hj : s.isJp = false) (_ : ExecStmt p st s (.ok () s1))
    (_ : ExecSeq p jps s1 ss r) (ih1 : Ev[execStmt m p s st, .ok () s1])
    (ih2 : Ev[execSeq m p jps ss s1, r]) : Ev[execSeq m p jps (s :: ss) st, r] := by
  obtain ⟨N1, h1⟩ := ih1; obtain ⟨N2, h2⟩ := ih2
  exact ev_succ (max N1 N2) fun k hk => by
    rw [execSeq_cons]; simp only [hj, Bool.false_eq_true, ↓reduceIte]
    rw [h1 k (by omega)]; exact h2 k (by omega)

theorem cmp_execSeq_err (hj : s.isJp = false) (_ : ExecStmt p st s (.err e s1))
    (hne : ∀ k a, e ≠ .jump k a) (ih : Ev[execStmt m p s st, .err e s1]) :
    Ev[execSeq m p jps (s :: ss) st, .err e s1] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by
    rw [execSeq_cons]; simp only [hj, Bool.false_eq_true, ↓reduceIte]
    rw [h k hk]
    cases e <;> first | rfl | exact absurd rfl (hne _ _)

theorem cmp_execSeq_jumpOk (hj : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.ok () s2)) (_ : ExecSeq p jps s2 ss r)
    (ih1 : Ev[execStmt m p s st, .err (.jump k args) s1])
    (ih2 : Ev[runJp m p jps k args s1, .ok () s2]) (ih3 : Ev[execSeq m p jps ss s2, r]) :
    Ev[execSeq m p jps (s :: ss) st, r] := by
  obtain ⟨N1, h1⟩ := ih1; obtain ⟨N2, h2⟩ := ih2; obtain ⟨N3, h3⟩ := ih3
  exact ev_succ (max N1 (max N2 N3)) fun i hi => by
    rw [execSeq_cons]; simp only [hj, Bool.false_eq_true, ↓reduceIte]
    rw [h1 i (by omega)]; dsimp only [Res.catchThen, seqHandler]
    rw [h2 i (by omega)]; exact h3 i (by omega)

theorem cmp_execSeq_jumpErr (hj : s.isJp = false) (_ : ExecStmt p st s (.err (.jump k args) s1))
    (_ : RunJp p jps s1 k args (.err e s2))
    (ih1 : Ev[execStmt m p s st, .err (.jump k args) s1])
    (ih2 : Ev[runJp m p jps k args s1, .err e s2]) :
    Ev[execSeq m p jps (s :: ss) st, .err e s2] := by
  obtain ⟨N1, h1⟩ := ih1; obtain ⟨N2, h2⟩ := ih2
  exact ev_succ (max N1 N2) fun i hi => by
    rw [execSeq_cons]; simp only [hj, Bool.false_eq_true, ↓reduceIte]
    rw [h1 i (by omega)]; dsimp only [Res.catchThen, seqHandler]
    rw [h2 i (by omega)]; rfl

theorem cmp_runJp_unknown (hl : jps.lookup k = none) : Ev[runJp m p jps k args st, .err (.jump k args) st] :=
  ev_succ 0 fun _ _ => by rw [runJp_succ, hl]

theorem cmp_runJp_done (hl : jps.lookup k = some (ps, body))
    (_ : ExecBlock p (bindSt (ps.zip args) st) body r) (hj : r.jump? = none)
    (ih : Ev[execBlock m p body (bindSt (ps.zip args) st), r]) : Ev[runJp m p jps k args st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun i hi => by
    rw [runJp_succ, hl]; dsimp only; rw [h i hi]
    cases r with
    | ok => rfl
    | err e s => cases e <;> first | rfl | cases hj

theorem cmp_runJp_jump (hl : jps.lookup k = some (ps, body))
    (_ : ExecBlock p (bindSt (ps.zip args) st) body (.err (.jump k' a') s))
    (_ : RunJp p jps s k' a' r)
    (ih1 : Ev[execBlock m p body (bindSt (ps.zip args) st), .err (.jump k' a') s])
    (ih2 : Ev[runJp m p jps k' a' s, r]) : Ev[runJp m p jps k args st, r] := by
  obtain ⟨N1, h1⟩ := ih1; obtain ⟨N2, h2⟩ := ih2
  exact ev_succ (max N1 N2) fun i hi => by
    rw [runJp_succ, hl]; dsimp only; rw [h1 i (by omega)]; exact h2 i (by omega)

theorem cmp_execStmt_let (_ : EvalRhs p st rh r1) (ih : Ev[evalRhs m p rh st, r1]) :
    Ev[execStmt m p (.let_ md pat t rh) st, r1.andThen (letTail p pat)] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execStmt_succ]; dsimp only; rw [h k hk]

theorem cmp_execStmt_assign (_ : EvalRhs p st rh r1) (ih : Ev[evalRhs m p rh st, r1]) :
    Ev[execStmt m p (.assign pl rh) st, r1.andThen (assignTail pl)] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execStmt_succ]; dsimp only; rw [h k hk]

theorem cmp_execStmt_ifErr (ha : (atomValue p c >>= asBool) st = .err e s) :
    Ev[execStmt m p (.if_ c t el) st, .err e s] :=
  ev_succ 0 fun _ _ => by rw [execStmt_succ]; dsimp only; rw [ha]; rfl

theorem cmp_execStmt_ifTrue (ha : (atomValue p c >>= asBool) st = .ok true s) (_ : ExecBlock p s t r)
    (ih : Ev[execBlock m p t s, r]) : Ev[execStmt m p (.if_ c t el) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execStmt_succ]; dsimp only; rw [ha]; exact h k hk

theorem cmp_execStmt_ifFalse (ha : (atomValue p c >>= asBool) st = .ok false s) (_ : ExecBlock p s el r)
    (ih : Ev[execBlock m p el s, r]) : Ev[execStmt m p (.if_ c t el) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execStmt_succ]; dsimp only; rw [ha]; exact h k hk

theorem cmp_execStmt_matchErr (ha : atomValue p a st = .err e s) :
    Ev[execStmt m p (.match_ a arms) st, .err e s] :=
  ev_succ 0 fun _ _ => by rw [execStmt_succ]; dsimp only; rw [ha]; rfl

theorem cmp_execStmt_matchArm (ha : atomValue p a st = .ok v s) (hs : selectArm p arms v = some (bs, b))
    (_ : ExecBlock p (bindSt bs s) b r) (ih : Ev[execBlock m p b (bindSt bs s), r]) :
    Ev[execStmt m p (.match_ a arms) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by
    rw [execStmt_succ]; dsimp only; rw [ha]; dsimp only [Res.andThen]; rw [hs]; exact h k hk

theorem cmp_execStmt_matchNone (ha : atomValue p a st = .ok v s) (hs : selectArm p arms v = none) :
    Ev[execStmt m p (.match_ a arms) st, .err (.panic "unreachable") s] :=
  ev_succ 0 fun _ _ => by
    rw [execStmt_succ]; dsimp only; rw [ha]; dsimp only [Res.andThen]; rw [hs]; rfl

theorem cmp_execStmt_loop (_ : LoopIter p st l body r) (ih : Ev[loopIter m p l body st, r]) :
    Ev[execStmt m p (.loop l body) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execStmt_succ]; exact h k hk

theorem cmp_execStmt_par (_ : ExecPar p st bs r) (ih : Ev[execPar m p bs st, r]) :
    Ev[execStmt m p (.par bs) st, r] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execStmt_succ]; exact h k hk

theorem cmp_execStmt_assert (_ : EvalRhs p st rh r1) (ih : Ev[evalRhs m p rh st, r1]) :
    Ev[execStmt m p (.assert rh) st, r1.andThen assertTail] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execStmt_succ]; dsimp only; rw [h k hk]

theorem cmp_execStmt_rhs (_ : EvalRhs p st rh r1) (ih : Ev[evalRhs m p rh st, r1]) :
    Ev[execStmt m p (.rhs rh) st, r1.andThen fun _ => pure ()] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execStmt_succ]; dsimp only; rw [h k hk]

theorem cmp_execStmt_simple (hc : s.compound = false) : Ev[execStmt m p s st, simpleStmt p s st] :=
  ev_succ 0 fun _ _ => by rw [execStmt_succ]; cases s <;> first | rfl | cases hc

theorem cmp_loopIter_again (_ : ExecBlock p st body r1) (hs : loopStep l r1 = .ok true s)
    (_ : LoopIter p s l body r) (ih1 : Ev[execBlock m p body st, r1]) (ih2 : Ev[loopIter m p l body s, r]) :
    Ev[loopIter m p l body st, r] := by
  obtain ⟨N1, h1⟩ := ih1; obtain ⟨N2, h2⟩ := ih2
  exact ev_succ (max N1 N2) fun k hk => by
    rw [loopIter_succ, h1 k (by omega), hs]; exact h2 k (by omega)

theorem cmp_loopIter_exit (_ : ExecBlock p st body r1) (hs : loopStep l r1 = .ok false s)
    (ih : Ev[execBlock m p body st, r1]) : Ev[loopIter m p l body st, .ok () s] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [loopIter_succ, h k hk, hs]; rfl

theorem cmp_loopIter_err (_ : ExecBlock p st body r1) (hs : loopStep l r1 = .err e s)
    (ih : Ev[execBlock m p body st, r1]) : Ev[loopIter m p l body st, .err e s] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [loopIter_succ, h k hk, hs]; rfl

theorem cmp_execPar_nil : Ev[execPar m p [] st, .ok () st] := ev_succ 0 fun _ _ => execPar_nil

theorem cmp_execPar_err (_ : ExecBlock p st b (.err e s)) (ih : Ev[execBlock m p b st, .err e s]) :
    Ev[execPar m p (b :: bs) st, .err e s] := by
  obtain ⟨N, h⟩ := ih
  exact ev_succ N fun k hk => by rw [execPar_cons, h k hk]; rfl

theorem cmp_execPar_ok (_ : ExecBlock p st b (.ok () s)) (_ : ExecPar p s bs r)
    (ih1 : Ev[execBlock m p b st, .ok () s]) (ih2 : Ev[execPar m p bs s, r]) :
    Ev[execPar m p (b :: bs) st, r] := by
  obtain ⟨N1, h1⟩ := ih1; obtain ⟨N2, h2⟩ := ih2
  exact ev_succ (max N1 N2) fun k hk => by
    rw [execPar_cons, h1 k (by omega)]; exact h2 k (by omega)

theorem complete_invokeLoop (h : InvokeLoop p saved f args st r) : Ev[invokeLoop m p saved f args st, r] :=
  InvokeLoop.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_afterBody (h : AfterBody p saved f sig st r) : Ev[afterBody m p saved f sig st, r] :=
  AfterBody.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_checkAll (h : CheckAll p st rs r) : Ev[checkAll m p rs st, r] :=
  CheckAll.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_callFn (h : CallFn p st c r) : Ev[callFn m p c st, r] :=
  CallFn.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_evalRhs (h : EvalRhs p st rhs r) : Ev[evalRhs m p rhs st, r] :=
  EvalRhs.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_execBlock (h : ExecBlock p st b r) : Ev[execBlock m p b st, r] :=
  ExecBlock.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_execSeq (h : ExecSeq p jps st ss r) : Ev[execSeq m p jps ss st, r] :=
  ExecSeq.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_runJp (h : RunJp p jps st k args r) : Ev[runJp m p jps k args st, r] :=
  RunJp.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_execStmt (h : ExecStmt p st s r) : Ev[execStmt m p s st, r] :=
  ExecStmt.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_loopIter (h : LoopIter p st l body r) : Ev[loopIter m p l body st, r] :=
  LoopIter.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

theorem complete_execPar (h : ExecPar p st bs r) : Ev[execPar m p bs st, r] :=
  ExecPar.rec
    (motive_1 := fun p saved f args st r _ => Ev[invokeLoop m p saved f args st, r])
    (motive_2 := fun p saved f sig st r _ => Ev[afterBody m p saved f sig st, r])
    (motive_3 := fun p st rs r _ => Ev[checkAll m p rs st, r])
    (motive_4 := fun p st c r _ => Ev[callFn m p c st, r])
    (motive_5 := fun p st rhs r _ => Ev[evalRhs m p rhs st, r])
    (motive_6 := fun p st b r _ => Ev[execBlock m p b st, r])
    (motive_7 := fun p jps st ss r _ => Ev[execSeq m p jps ss st, r])
    (motive_8 := fun p jps st k args r _ => Ev[runJp m p jps k args st, r])
    (motive_9 := fun p st s r _ => Ev[execStmt m p s st, r])
    (motive_10 := fun p st l body r _ => Ev[loopIter m p l body st, r])
    (motive_11 := fun p st bs r _ => Ev[execPar m p bs st, r])
    cmp_invokeLoop_requiresErr cmp_invokeLoop_body
    cmp_afterBody_become cmp_afterBody_becomeUnknown cmp_afterBody_ret cmp_afterBody_abort
    cmp_checkAll_nil cmp_checkAll_err cmp_checkAll_notBool cmp_checkAll_false cmp_checkAll_true
    cmp_callFn_argsErr cmp_callFn_builtin cmp_callFn_unknown cmp_callFn_fn
    cmp_callFn_closNone cmp_callFn_closUnknown cmp_callFn_clos
    cmp_evalRhs_call cmp_evalRhs_prop cmp_evalRhs_try cmp_evalRhs_simple
    cmp_execBlock_mk
    cmp_execSeq_nil cmp_execSeq_jp cmp_execSeq_ok cmp_execSeq_err cmp_execSeq_jumpOk cmp_execSeq_jumpErr
    cmp_runJp_unknown cmp_runJp_done cmp_runJp_jump
    cmp_execStmt_let cmp_execStmt_assign cmp_execStmt_ifErr cmp_execStmt_ifTrue cmp_execStmt_ifFalse
    cmp_execStmt_matchErr cmp_execStmt_matchArm cmp_execStmt_matchNone cmp_execStmt_loop cmp_execStmt_par
    cmp_execStmt_assert cmp_execStmt_rhs cmp_execStmt_simple
    cmp_loopIter_again cmp_loopIter_exit cmp_loopIter_err
    cmp_execPar_nil cmp_execPar_err cmp_execPar_ok
    h

/-! The results. -/

/-- A call's derivable results are exactly the interpreter's results that did not run out of
fuel. -/
theorem invokeLoop_equiv : (InvokeLoop p saved f args st r ∧ r.oof = false) ↔
    ∃ n, invokeLoop n p saved f args st = r ∧ r.oof = false := by
  constructor
  · rintro ⟨h, hno⟩
    obtain ⟨N, e⟩ := complete_invokeLoop h
    exact ⟨N, e N (Nat.le_refl _), hno⟩
  · rintro ⟨n, e, hno⟩
    exact ⟨(sound n).invokeLoop e hno, hno⟩

/-- The semantics is deterministic. -/
theorem InvokeLoop.det (h1 : InvokeLoop p saved f args st r1) (h2 : InvokeLoop p saved f args st r2) :
    r1 = r2 := by
  obtain ⟨N1, e1⟩ := complete_invokeLoop h1
  obtain ⟨N2, e2⟩ := complete_invokeLoop h2
  rw [← e1 (max N1 N2) (by omega), e2 _ (by omega)]

/-- A module's derivable run is what the interpreter reports with all large enough fuel. -/
theorem runMainN_of_runsTo (h : RunsTo m o) : ∃ N, ∀ n, N ≤ n → runMainN n m = o := by
  cases h with
  | noMain hm => exact ⟨0, fun n _ => by simp only [runMainN, hm]⟩
  | main hm hi =>
    obtain ⟨N, e⟩ := complete_invokeLoop hi
    exact ⟨N, fun n hn => by simp only [runMainN, hm]; rw [e n hn]⟩

/-- A run the interpreter finishes without running out of fuel is derivable. -/
theorem runsTo_of_runMainN (hno : ∀ f, (Prog.ofModule m).fns["main"]? = some f →
    (invokeLoop n (Prog.ofModule m) {} f (mainArgs f) {}).oof = false) :
    RunsTo m (runMainN n m) := by
  cases hm : (Prog.ofModule m).fns["main"]? with
  | none => simp only [runMainN, hm]; exact .noMain hm
  | some f =>
    simp only [runMainN, hm]
    exact .main hm ((sound n).invokeLoop rfl (hno f hm))

/-- A module has at most one outcome. -/
theorem RunsTo.det (h1 : RunsTo m o1) (h2 : RunsTo m o2) : o1 = o2 := by
  obtain ⟨N1, e1⟩ := runMainN_of_runsTo h1
  obtain ⟨N2, e2⟩ := runMainN_of_runsTo h2
  rw [← e1 (max N1 N2) (by omega), e2 _ (by omega)]

end YanCore
