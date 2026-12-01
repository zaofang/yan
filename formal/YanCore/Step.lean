import YanCore.Sem

/-! One step of each interpreter function, written with the `Res` combinators the rules of
`YanCore.Sem` use. `YanCore.Equiv` rewrites with these. -/

namespace YanCore

open M

set_option maxHeartbeats 100000

def seqHandler (n : Nat) (p : Prog) (jps : List (String × (List String × Block))) : Sig → M Unit
  | .jump k args => runJp n p jps k args
  | sig => throw sig

def jpHandler (n : Nat) (p : Prog) (jps : List (String × (List String × Block))) : Sig → M Unit
  | .jump k' a' => runJp n p jps k' a'
  | sig => throw sig

theorem Res.andThen_assoc (r : Res α) (k : α → M β) (g : β → M γ) :
    (r.andThen k).andThen g = r.andThen fun a s => (k a s).andThen g := by
  cases r <;> rfl

theorem checkAll_nil : checkAll (n+1) p [] st = .ok () st := rfl

theorem checkAll_cons : checkAll (n+1) p (r :: rs) st =
    ((evalRhs n p r st).andThen asBool).andThen
      (fun b => if b then checkAll n p rs else panic "contract") := by
  simp only [checkAll, bind_apply]; cases evalRhs n p r st <;> rfl

theorem execPar_nil : execPar (n+1) p [] st = .ok () st := rfl

theorem execPar_cons : execPar (n+1) p (b :: bs) st = (execBlock n p b st).andThen (fun _ => execPar n p bs) := by
  simp only [execPar, bind_apply]; cases execBlock n p b st <;> rfl

theorem execBlock_succ : execBlock (n+1) p b st = execSeq n p (blockJps b) b st := by
  simp only [execBlock]

theorem execSeq_nil : execSeq (n+1) p jps [] st = .ok () st := rfl

theorem execSeq_cons : execSeq (n+1) p jps (s :: ss) st =
    if s.isJp then execSeq n p jps ss st
    else (execStmt n p s st).catchThen (seqHandler n p jps) (fun _ => execSeq n p jps ss) := by
  simp only [execSeq]
  split
  · rfl
  · simp only [bind_apply, tryCatch_apply, Res.catchThen]
    cases execStmt n p s st with
    | ok => rfl
    | err e s1 => cases e <;> simp only [seqHandler] <;> rfl

theorem runJp_succ : runJp (n+1) p jps k args st =
    match jps.lookup k with
    | none => .err (.jump k args) st
    | some (ps, body) => (execBlock n p body (bindSt (ps.zip args) st)).catch (jpHandler n p jps) := by
  simp only [runJp]
  cases hl : jps.lookup k with
  | none => rfl
  | some pb =>
    obtain ⟨ps, body⟩ := pb
    simp only [bind_apply, tryCatch_apply, modify_apply, bindAll, Res.catch, bindSt]
    cases execBlock n p body _ with
    | ok => rfl
    | err e s1 => cases e <;> rfl

theorem loopIter_succ : loopIter (n+1) p l body st =
    (loopStep l (execBlock n p body st)).andThen
      (fun b => if b then loopIter n p l body else pure ()) := by
  simp only [loopIter, bind_apply, tryCatch_apply, loopStep]
  cases execBlock n p body st <;> rfl

theorem evalRhs_succ : evalRhs (n+1) p rhs st =
    match rhs with
    | .call c | .prop c => callFn n p c st
    | .try_ c => ((callFn n p c st).map tryOk).catch tryHandler
    | r => simpleRhs p r st := by
  cases rhs
  all_goals simp only [evalRhs]
  all_goals first
    | rfl
    | (simp only [tryCatch_apply, map_apply, Res.catch, Res.map]; cases callFn n p _ st <;> rfl)

theorem callFn_succ : callFn (n+1) p c st =
    match evalArgs p c.args st with
    | .err e s => .err e s
    | .ok vs s =>
      if c.viaVar then
        match closAt s c.callee with
        | none => .err (.unsupported s!"`{c.callee}` is not a closure") s
        | some (g, cv) =>
          match closFn p g cv.length c.args with
          | none => .err (.unsupported s!"closure of `{g}`") s
          | some f =>
            (invokeLoop n p s.env f (cv ++ vs) s).catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length)
      else
      match builtin c vs with
      | some act => act s
      | none =>
        match p.fns[c.callee]? with
        | none => .err (.unsupported s!"call to `{c.callee}`") s
        | some f => (invokeLoop n p s.env f vs s).catchThen (failHandler c f) (callRet c) := by
  simp only [callFn, bind_apply]
  cases evalArgs p c.args st with
  | err => rfl
  | ok vs s =>
    simp only
    cases hv : c.viaVar
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hb : builtin c vs with
      | some => rfl
      | none =>
        cases hf : p.fns[c.callee]? with
        | none => rfl
        | some f =>
          simp only [bind_apply, tryCatch_apply]
          cases invokeLoop n p s.env f vs s <;> rfl
    · simp only [↓reduceIte, bind_apply, get_apply]
      cases hc : closAt s c.callee with
      | none => simp only [unsupported, throw_apply]
      | some gc =>
        obtain ⟨g, cv⟩ := gc
        simp only
        cases hf : closFn p g cv.length c.args with
        | none => simp only [unsupported, throw_apply]
        | some f =>
          simp only [bind_apply, tryCatch_apply, get_apply]
          cases invokeLoop n p s.env f (cv ++ vs) s <;> rfl

/-- `abort` throws whatever type it is used at. -/
theorem abort_andThen (k : α → M β) : ((abort f saved e : M α) st).andThen k = (abort f saved e : M β) st := by
  unfold abort
  cases e <;> simp only [bind_apply, restoreEnv, modify_apply, throw_apply, Res.andThen] <;>
    cases inoutVals f st <;> rfl

theorem abort_bind (k : α → M β) : ((abort f saved e : M α) >>= k) st = (abort f saved e : M β) st :=
  abort_andThen k

theorem invokeLoop_succ : invokeLoop (n+1) p saved f args st =
    (checkAll n p f.requires (frame f args st)).elim (abort f saved) fun _ s =>
      let r := execBlock n p f.body s
      afterBody n p saved f r.sig r.st := by
  simp only [invokeLoop, bind_apply, restoreEnv, bindAll, modify_apply, tryCatch_apply, frame]
  cases checkAll n p f.requires _ with
  | err e s => exact abort_andThen _
  | ok _ s => simp only [Res.elim]; cases execBlock n p f.body s <;> rfl

theorem afterBody_ret (h : sig = none ∨ ∃ v, sig = some (.ret v)) : afterBody n p saved f sig st =
    (checkAll n p f.ensures (setOut (retValue sig) st)).elim (abort f saved)
      fun _ => leave f saved (retValue sig) := by
  rcases h with h | ⟨v, h⟩ <;> subst h <;>
    simp only [afterBody, bind_apply, setVar, modify_apply, setOut, tryCatch_apply] <;>
    cases checkAll n p f.ensures _ <;> first | rfl | exact abort_andThen _

theorem afterBody_become : afterBody n p saved f (some (.become g gargs)) st =
    match p.fns[g]? with
    | some g' => invokeLoop n p saved g' gargs st
    | none => .err (.unsupported s!"become to `{g}`") (withEnv saved st) := by
  simp only [afterBody]; cases p.fns[g]? <;> rfl

theorem afterBody_oof' : afterBody n p saved f (some .outOfFuel) st = .err .outOfFuel st := rfl

theorem afterBody_plain (h : s.plain) : afterBody n p saved f (some s) st = abort f saved s st := by
  cases s <;> first | rfl | simp [Sig.plain] at h

theorem execStmt_succ : execStmt (n+1) p s st =
    match s with
    | .let_ _ pat _ r => (evalRhs n p r st).andThen (letTail p pat)
    | .assign pl r => (evalRhs n p r st).andThen (assignTail pl)
    | .if_ c t e => ((atomValue p c >>= asBool) st).andThen fun b => if b then execBlock n p t else execBlock n p e
    | .match_ a arms => (atomValue p a st).andThen fun v =>
        match selectArm p arms v with
        | some (bs, b) => fun s => execBlock n p b (bindSt bs s)
        | none => panic "unreachable"
    | .loop l body => loopIter n p l body st
    | .par bs => execPar n p bs st
    | .assert r => (evalRhs n p r st).andThen assertTail
    | .rhs r => (evalRhs n p r st).andThen fun _ => pure ()
    | s => simpleStmt p s st := by
  cases s
  all_goals simp only [execStmt, bind_apply, letTail, assignTail, assertTail, Res.andThen]
  all_goals first
    | rfl
    | (cases evalRhs n p _ st <;> rfl)
    | (cases (atomValue p _ >>= asBool) st <;> rfl)
    | (cases atomValue p _ st with
        | err => rfl
        | ok v s => simp only; split <;> rfl)

end YanCore
