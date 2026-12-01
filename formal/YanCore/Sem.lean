import YanCore.Eval

/-! The inductive (big-step) semantics of Yan-K (formal core, phase 1).

One judgment per construct that runs a block or a call; each relates a start state to a
`Res`, the value or abrupt completion and the final state. Steps that run no block or call
(an atom, a pattern match, writing a path, a built-in) are the plain functions of
`YanCore.Eval`, shared with the interpreter. The relation has no fuel and no rule mentions
`Sig.outOfFuel`; a run that does not terminate has no derivation.

`YanCore.Equiv` proves each judgment equal to the interpreter function of the same name. -/

namespace YanCore

def Sig.isOof : Sig → Bool
  | .outOfFuel => true
  | _ => false

def Res.oof : Res α → Bool
  | .ok .. => false
  | .err e _ => e.isOof

/-- A signal a function body can end with that leaves the call as it is: not `ret`, not
`become`, not out of fuel. -/
def Sig.plain : Sig → Bool
  | .ret _ | .become .. | .outOfFuel => false
  | _ => true

/-- The jump a result carries, if any. -/
def Res.jump? : Res α → Option (String × List Value)
  | .err (.jump k args) _ => some (k, args)
  | _ => none

/-- How a body ended, as the call sees it, and the state it ended in. -/
def Res.sig : Res Unit → Option Sig
  | .ok .. => none
  | .err e _ => some e

def Res.st : Res α → St
  | .ok _ s | .err _ s => s

/-- Continue with an action after a success; a handler takes an abrupt completion. -/
def Res.catchThen (r : Res α) (h : Sig → M α) (k : α → M β) : Res β :=
  match r with
  | .ok a s => k a s
  | .err e s => (h e s).andThen k

/-- Continue with an action after a success, or with a handler after an abrupt completion. -/
def Res.elim (r : Res α) (h : Sig → M β) (k : α → M β) : Res β :=
  match r with
  | .ok a s => k a s
  | .err e s => h e s

def Res.catch (r : Res α) (h : Sig → M α) : Res α :=
  match r with
  | .ok a s => .ok a s
  | .err e s => h e s

def Res.map (f : α → β) : Res α → Res β
  | .ok a s => .ok (f a) s
  | .err e s => .err e s

def Rhs.calls : Rhs → Bool
  | .call _ | .prop _ | .try_ _ => true
  | _ => false

/-- Statements with their own rules; the rest run as `simpleStmt`. -/
def Stmt.compound : Stmt → Bool
  | .let_ .. | .assign .. | .if_ .. | .match_ .. | .loop .. | .par _ | .assert _ | .rhs _ => true
  | _ => false

/-- The frame a call starts in: the parameters bound to the arguments, nothing else. -/
def frame (f : Fn) (args : List Value) (st : St) : St :=
  { st with env := bindEnv (f.params.map (·.name) |>.zip args) {} }

def bindSt (bs : List (String × Value)) (st : St) : St := { st with env := bindEnv bs st.env }

def setOut (v : Value) (st : St) : St := { st with env := st.env.insert "out" v }

def withEnv (env : Env) (st : St) : St := { st with env := env }

def letTail (p : Prog) (pat : Pat) (v : Value) : M Unit :=
  match matchPat p pat v with
  | some bs => bindAll bs
  | none => panic "unreachable"

def assignTail (pl : Place) (v : Value) : M Unit := do
  let old ← getVar pl.root
  let v' ← writePath old pl.path v
  setVar pl.root v'

def assertTail (v : Value) : M Unit := do
  let b ← asBool v
  if b then pure () else panic "assert"

def loopStep (l : String) : Res Unit → Res Bool
  | .ok _ s => .ok true s
  | .err e s => loopHandler l e s

mutual

inductive InvokeLoop : Prog → Env → Fn → List Value → St → Res (Value × List (Option Value)) → Prop
  | requiresErr : CheckAll p (frame f args st) f.requires (.err e s) →
      InvokeLoop p saved f args st (abort f saved e s)
  | body : CheckAll p (frame f args st) f.requires (.ok () s) →
      ExecBlock p s f.body r →
      AfterBody p saved f r.sig r.st r' →
      InvokeLoop p saved f args st r'

inductive AfterBody : Prog → Env → Fn → Option Sig → St → Res (Value × List (Option Value)) → Prop
  | become : p.fns[g]? = some g' → InvokeLoop p saved g' gargs st r →
      AfterBody p saved f (some (.become g gargs)) st r
  | becomeUnknown : p.fns[g]? = none →
      AfterBody p saved f (some (.become g gargs)) st
        (.err (.unsupported s!"become to `{g}`") (withEnv saved st))
  | ret : (sig = none ∨ ∃ v, sig = some (.ret v)) →
      CheckAll p (setOut (retValue sig) st) f.ensures r →
      AfterBody p saved f sig st (r.elim (abort f saved) fun _ => leave f saved (retValue sig))
  | abort : s.plain → AfterBody p saved f (some s) st (abort f saved s st)

inductive CheckAll : Prog → St → List Rhs → Res Unit → Prop
  | nil : CheckAll p st [] (.ok () st)
  | err : EvalRhs p st r (.err e s) → CheckAll p st (r :: rs) (.err e s)
  | notBool : EvalRhs p st r (.ok v s) → asBool v s = .err e s' →
      CheckAll p st (r :: rs) (.err e s')
  | false_ : EvalRhs p st r (.ok v s) → asBool v s = .ok false s' →
      CheckAll p st (r :: rs) (.err (.panic "contract") s')
  | true_ : EvalRhs p st r (.ok v s) → asBool v s = .ok true s' → CheckAll p s' rs r' →
      CheckAll p st (r :: rs) r'

inductive CallFn : Prog → St → Call → Res Value → Prop
  | argsErr : evalArgs p c.args st = .err e s → CallFn p st c (.err e s)
  | builtin : evalArgs p c.args st = .ok vs s → c.viaVar = false → builtin c vs = some act →
      CallFn p st c (act s)
  | unknown : evalArgs p c.args st = .ok vs s → c.viaVar = false → builtin c vs = none →
      p.fns[c.callee]? = none → CallFn p st c (.err (.unsupported s!"call to `{c.callee}`") s)
  | fn : evalArgs p c.args st = .ok vs s → c.viaVar = false → builtin c vs = none →
      p.fns[c.callee]? = some f → InvokeLoop p s.env f vs s r →
      CallFn p st c (r.catchThen (failHandler c f) (callRet c))
  | closNone : evalArgs p c.args st = .ok vs s → c.viaVar = true → closAt s c.callee = none →
      CallFn p st c (.err (.unsupported s!"`{c.callee}` is not a closure") s)
  | closUnknown : evalArgs p c.args st = .ok vs s → c.viaVar = true → closAt s c.callee = some (g, cv) →
      closFn p g cv.length c.args = none → CallFn p st c (.err (.unsupported s!"closure of `{g}`") s)
  | clos : evalArgs p c.args st = .ok vs s → c.viaVar = true → closAt s c.callee = some (g, cv) →
      closFn p g cv.length c.args = some f → InvokeLoop p s.env f (cv ++ vs) s r →
      CallFn p st c (r.catchThen (closFailHandler c g f cv.length) (closRet c g f cv.length))

inductive EvalRhs : Prog → St → Rhs → Res Value → Prop
  | call : CallFn p st c r → EvalRhs p st (.call c) r
  | prop : CallFn p st c r → EvalRhs p st (.prop c) r
  | try_ : CallFn p st c r → EvalRhs p st (.try_ c) ((r.map tryOk).catch tryHandler)
  | simple : rhs.calls = false → EvalRhs p st rhs (simpleRhs p rhs st)

inductive ExecBlock : Prog → St → Block → Res Unit → Prop
  | mk : ExecSeq p (blockJps b) st b r → ExecBlock p st b r

inductive ExecSeq : Prog → List (String × (List String × Block)) → St → List Stmt → Res Unit → Prop
  | nil : ExecSeq p jps st [] (.ok () st)
  | jp : s.isJp → ExecSeq p jps st ss r → ExecSeq p jps st (s :: ss) r
  | ok : s.isJp = false → ExecStmt p st s (.ok () s1) → ExecSeq p jps s1 ss r →
      ExecSeq p jps st (s :: ss) r
  | err : s.isJp = false → ExecStmt p st s (.err e s1) → (∀ k a, e ≠ .jump k a) →
      ExecSeq p jps st (s :: ss) (.err e s1)
  | jumpOk : s.isJp = false → ExecStmt p st s (.err (.jump k args) s1) →
      RunJp p jps s1 k args (.ok () s2) → ExecSeq p jps s2 ss r →
      ExecSeq p jps st (s :: ss) r
  | jumpErr : s.isJp = false → ExecStmt p st s (.err (.jump k args) s1) →
      RunJp p jps s1 k args (.err e s2) →
      ExecSeq p jps st (s :: ss) (.err e s2)

inductive RunJp : Prog → List (String × (List String × Block)) → St → String → List Value → Res Unit → Prop
  | unknown : jps.lookup k = none → RunJp p jps st k args (.err (.jump k args) st)
  | done : jps.lookup k = some (ps, body) → ExecBlock p (bindSt (ps.zip args) st) body r →
      r.jump? = none → RunJp p jps st k args r
  | jump : jps.lookup k = some (ps, body) →
      ExecBlock p (bindSt (ps.zip args) st) body (.err (.jump k' a') s) →
      RunJp p jps s k' a' r → RunJp p jps st k args r

inductive ExecStmt : Prog → St → Stmt → Res Unit → Prop
  | let_ : EvalRhs p st r r1 → ExecStmt p st (.let_ m pat t r) (r1.andThen (letTail p pat))
  | assign : EvalRhs p st r r1 → ExecStmt p st (.assign pl r) (r1.andThen (assignTail pl))
  | ifErr : (atomValue p c >>= asBool) st = .err e s → ExecStmt p st (.if_ c t el) (.err e s)
  | ifTrue : (atomValue p c >>= asBool) st = .ok true s → ExecBlock p s t r →
      ExecStmt p st (.if_ c t el) r
  | ifFalse : (atomValue p c >>= asBool) st = .ok false s → ExecBlock p s el r →
      ExecStmt p st (.if_ c t el) r
  | matchErr : atomValue p a st = .err e s → ExecStmt p st (.match_ a arms) (.err e s)
  | matchArm : atomValue p a st = .ok v s → selectArm p arms v = some (bs, b) →
      ExecBlock p (bindSt bs s) b r → ExecStmt p st (.match_ a arms) r
  | matchNone : atomValue p a st = .ok v s → selectArm p arms v = none →
      ExecStmt p st (.match_ a arms) (.err (.panic "unreachable") s)
  | loop : LoopIter p st l body r → ExecStmt p st (.loop l body) r
  | par : ExecPar p st bs r → ExecStmt p st (.par bs) r
  | assert : EvalRhs p st r r1 → ExecStmt p st (.assert r) (r1.andThen assertTail)
  | rhs : EvalRhs p st r r1 → ExecStmt p st (.rhs r) (r1.andThen fun _ => pure ())
  | simple : s.compound = false → ExecStmt p st s (simpleStmt p s st)

inductive LoopIter : Prog → St → String → Block → Res Unit → Prop
  | again : ExecBlock p st body r1 → loopStep l r1 = .ok true s → LoopIter p s l body r →
      LoopIter p st l body r
  | exit : ExecBlock p st body r1 → loopStep l r1 = .ok false s → LoopIter p st l body (.ok () s)
  | err : ExecBlock p st body r1 → loopStep l r1 = .err e s → LoopIter p st l body (.err e s)

inductive ExecPar : Prog → St → List Block → Res Unit → Prop
  | nil : ExecPar p st [] (.ok () st)
  | err : ExecBlock p st b (.err e s) → ExecPar p st (b :: bs) (.err e s)
  | ok : ExecBlock p st b (.ok () s) → ExecPar p s bs r → ExecPar p st (b :: bs) r

end

/-- A module's run: `main` started with its capabilities, from an empty state. -/
inductive RunsTo : Module → Outcome × Array String → Prop
  | noMain : (Prog.ofModule m).fns["main"]? = none → RunsTo m (.unsupported "no `fn main`", #[])
  | main : (Prog.ofModule m).fns["main"]? = some f →
      InvokeLoop (Prog.ofModule m) {} f (mainArgs f) {} r → RunsTo m (outcome r)

end YanCore
