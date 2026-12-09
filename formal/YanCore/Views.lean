import YanCore.Typing

/-! The rules for views (4.5) that the model checks: `Module.viewsOk`.

A view is second-class: it is never stored where it escapes, and a function returns one only with
a `from` clause that names the parameters it borrows. The model has one view type, `StrView`, a
view of a `Str`. `YanCore.Eval` reads a view as its chars, so T1 holds without these rules; they
say which programs the pointer reading of a view will have to cover.

The rules, each a check on syntax, reported as E414:
- `from` names only `let` parameters of type `Str` or `StrView`;
- a function that returns a view has a `from` clause, every `ret` of it returns a view whose
  sources are among the `from` parameters, and it does not `become`;
- no failure type, record field or variant field is a view, and no closure captures one.

The sources of a view are found once per function, by its bindings, without regard to their order
(`Fn.viewSrcs`): a view parameter borrows itself, `std.text.view(let t)` borrows `t` when `t` is a
`let` parameter of type `Str`, a slice borrows what the sliced view borrows, a call of a function
of the module that returns a view borrows what its arguments in the callee's `from` positions
borrow, and a copy of a view borrows what that view does. Anything else, a local `Str` among them,
is a source that is not a parameter, written `""`, which no `from` names. -/

namespace YanCore

/-- A view type. -/
def isViewTy (t : Ty) : Bool := t == tyName "StrView"

/-- A source that is not a parameter of the function. -/
def localSrc : String := ""

/-- The places a function binds a variable whole: each `let` of a name and each assignment to
one, with its right-hand side. -/
partial def blockBinds : Block → List (String × Rhs)
  | [] => []
  | s :: rest => stmt s ++ blockBinds rest
where
  stmt : Stmt → List (String × Rhs)
    | .let_ _ (.bind x) _ r => [(x, r)]
    | .assign ⟨x, []⟩ r => [(x, r)]
    | .if_ _ t e => blockBinds t ++ blockBinds e
    | .match_ _ arms => arms.flatMap fun (_, b) => blockBinds b
    | .loop _ b | .jp _ _ b => blockBinds b
    | .par bs => bs.flatMap blockBinds
    | _ => []

/-- Every statement of a block, nested ones included. -/
partial def blockStmts : Block → List Stmt
  | [] => []
  | s :: rest => s :: nested s ++ blockStmts rest
where
  nested : Stmt → List Stmt
    | .if_ _ t e => blockStmts t ++ blockStmts e
    | .match_ _ arms => arms.flatMap fun (_, b) => blockStmts b
    | .loop _ b | .jp _ _ b => blockStmts b
    | .par bs => bs.flatMap blockStmts
    | _ => []

section
variable (fns : Std.HashMap String Fn) (f : Fn)

/-- What `x` borrows, given what the bound variables borrow so far. -/
def srcOf (m : List (String × List String)) (x : String) : List String :=
  match m.lookup x with
  | some s => s
  | none =>
    match f.params.find? (·.name == x) with
    | some q =>
      if q.conv == .let_ && !q.isCap && (q.ty == tyName "Str" || isViewTy q.ty) then [x] else [localSrc]
    | none => [localSrc]

/-- What a right-hand side borrows. -/
def rhsSrcs (m : List (String × List String)) : Rhs → List String
  | .atom (.var y) => srcOf f m y
  | .copy ⟨y, []⟩ | .move ⟨y, []⟩ | .proj ⟨y, []⟩ => srcOf f m y
  | .call c =>
    if c.viaVar then [localSrc]
    else if c.callee == "std.text.view" || c.callee == "std.str_slices.slice_clamped" then
      match c.args with
      | .val .let_ (.var y) :: _ => srcOf f m y
      | _ => [localSrc]
    else
      match fns[c.callee]? with
      | some g =>
        if !isViewTy g.ret then [localSrc] else
        (g.params.zip c.args).flatMap fun
          | (q, .val _ (.var y)) => if q.name ∈ g.from_ then srcOf f m y else []
          | (q, _) => if q.name ∈ g.from_ then [localSrc] else []
      | none => [localSrc]
  | _ => [localSrc]

/-- One round: each bound variable borrows what it borrowed and what each binding of it borrows. -/
def srcsStep (bs : List (String × Rhs)) (m : List (String × List String)) : List (String × List String) :=
  bs.foldl (fun acc (x, r) =>
    let old := (acc.lookup x).getD []
    let new := (rhsSrcs fns f m r).filter (· ∉ old)
    (x, old ++ new.eraseDups) :: acc.filter (·.1 != x)) m

/-- What each bound variable of `f` borrows: the least solution of its bindings. A round adds at
least one source to some variable until none changes, and there are at most as many sources as
parameters plus one, so the fuel suffices. -/
def Fn.viewSrcs : List (String × List String) :=
  let bs := blockBinds f.body
  let init := (bs.map (·.1)).eraseDups.map (·, [])
  let rec go : Nat → List (String × List String) → List (String × List String)
    | 0, m => m
    | n + 1, m =>
      let m' := srcsStep fns f bs m
      if m'.all (fun (x, s) => ((m.lookup x).getD []).length == s.length) then m else go n m'
  go ((bs.length + 1) * (f.params.length + 2)) init

/-- The E414 problems of `f`, each a line of text. -/
def Fn.viewErrors (S : Shapes) : List String :=
  let Γ := gamma S f
  let srcs := f.viewSrcs fns
  let fromBad := f.from_.filter fun x =>
    !(f.params.any fun q => q.name == x && q.conv == .let_ && !q.isCap &&
        (q.ty == tyName "Str" || isViewTy q.ty))
  let e1 := fromBad.map fun x => s!"`from {x}` does not name a `let` parameter of type `Str` or `StrView`"
  let stmts := blockStmts f.body
  let e2 :=
    if !isViewTy f.ret then [] else
    (if f.from_.isEmpty then ["returns a view with no `from` clause"] else []) ++
    stmts.filterMap fun
      | .ret (.var x) =>
        let s := srcOf f srcs x
        if s.all (· ∈ f.from_) then none
        else some s!"returns `{x}`, a view that borrows something its `from` clause does not name"
      | .become _ => some "returns a view by `become`"
      | _ => none
  let e3 := if f.fails.any isViewTy then ["fails with a view"] else []
  let viewVar := fun (x : String) => (Γ.lookup x).any isViewTy
  let e4 := stmts.flatMap fun s =>
    let caps : List (Conv × String) := match s with
      | .let_ _ _ _ (.closure _ cs) | .assign _ (.closure _ cs) | .rhs (.closure _ cs) => cs
      | .let_ _ _ _ (.call c) | .assign _ (.call c) | .rhs (.call c) | .become c =>
        c.args.flatMap fun | .clos _ cs => cs | _ => []
      | _ => []
    caps.filterMap fun (_, x) =>
      if viewVar x then some s!"a closure captures the view `{x}`" else none
  e1 ++ e2 ++ e3 ++ e4

end

/-- E414 (4.5): the view rules the model checks, as `fn`-or-item names with their problems. -/
def Module.viewErrors (m : Module) : List (String × String) :=
  let p := Prog.ofModule m
  let S := Shapes.ofModule m
  (m.shapes.flatMap fun sh =>
    (sh.fields.filter (isViewTy ·.2)).map fun (x, _) => (sh.name, s!"field `{x}` is a view")) ++
  m.fns.flatMap fun f => (f.viewErrors p.fns S).map (f.name, ·)

def Module.viewsOk (m : Module) : Bool := m.viewErrors.isEmpty

/-! ### The caller's borrow (E402)

`yancore check` reports E402 where a source is written or moved while a view of it is in use
(`Block.borrowKeeps`, 4.5 with 4.3). A view of a variable that is itself a view borrows that
view's sources, which the view's own borrow already covers, so only a variable that is not a view
is a source here. Join points run after a jump from any later statement, so a variable they read
is read later at every statement of their block and of the blocks within it (#3075), and a source
they write or move is kept by none. In a loop body, what runs before
a view is made runs again before the next iteration makes it again, so a variable read there is
read later too. The check assumes the module is well typed: a variable is read only in its scope. -/

section
variable (p : Prog) (Γ : List (String × Ty))

mutual
/-- The borrows a statement makes, each a view with a source that is not a view: one it binds, or
assigns from a call that returns a view (#3136), and one a block of it makes and leaves, by
itself or by a copy, in a variable of an enclosing block (#3132). A loop body's are followed
through the copies the body makes as it runs again; a `par` that exports its bindings leaves
them too. Each statement's are distinct, so nested blocks don't multiply them (#3149). -/
def Stmt.borrows : Stmt → List (String × String)
  | .let_ _ (.bind x) _ r | .assign ⟨x, []⟩ r =>
    ((Rhs.borrowSrcs p r).filter fun y => !(Γ.lookup y).any isViewTy).map (x, ·)
  | .if_ _ t e => (Block.borrowsOut [] true t ++ Block.borrowsOut [] true e).eraseDups
  | .match_ _ arms => (Stmt.borrowsArms arms).eraseDups
  | .loop l b =>
    let out := Block.borrowsOut [] true b
    (out ++ out.flatMap fun (w, y) => (Stmt.carries p [w] (.loop l b)).map (·, y)).eraseDups
  | .jp _ ps b => (Block.borrowsOut (ps.map (·.1)) true b).eraseDups
  | .par bs => (Stmt.borrowsBranches (parExports bs) bs).eraseDups
  | _ => []

/-- The borrows the statements of a block make that outlive it: the view, or each copy of it the
rest of the block makes, to a name the block has not bound by then (`Block.carriesOut`). -/
def Block.borrowsOut (bound : List String) (own : Bool) : Block → List (String × String)
  | [] => []
  | s :: ss =>
    let bd := bound ++ (if own then Stmt.topBinds s else [])
    (Stmt.borrows s).flatMap (fun (x, y) =>
      ((x :: if (Block.names ss).contains x then Block.carriesOut p [x] bd own ss else []).filter
        (· ∉ bd)).eraseDups.map (·, y)) ++
      Block.borrowsOut bd own ss

def Stmt.borrowsArms : List (Pat × Block) → List (String × String)
  | [] => []
  | (q, b) :: rest => Block.borrowsOut (Pat.names q) true b ++ Stmt.borrowsArms rest

def Stmt.borrowsBranches (exports : Bool) : List Block → List (String × String)
  | [] => []
  | b :: bs => Block.borrowsOut [] (!exports) b ++ Stmt.borrowsBranches exports bs
end

mutual
/-- The borrows broken inside a statement's blocks, as source and view. `later` are the names
read after the statement; in a loop body (`wrap`), `pre` are those read before it, which run
again in the next iteration. -/
def Stmt.borrowBad (later : List String) (wrap : Bool) (pre : List String) : Stmt → List (String × String)
  | .if_ _ t e =>
    Block.borrowBadAt later wrap (blockJps t) pre t ++ Block.borrowBadAt later wrap (blockJps e) pre e
  | .match_ _ arms => Stmt.borrowBadArms later wrap pre arms
  | .loop _ b => Block.borrowBadAt later true (blockJps b) (if wrap then pre else []) b
  | .jp _ _ b => Block.borrowBadAt later wrap (blockJps b) pre b
  | .par bs => Stmt.borrowBadBranches later wrap pre bs
  | _ => []

/-- The borrows broken in a block with join points `jps`, from the statement after `pre`; `after`
are the names read after the block, and `wrap` says the block is in a loop body, whose
statements before the view run again before the next iteration makes it again. -/
def Block.borrowBadAt (after : List String) (wrap : Bool) (jps : List (String × (List String × Block)))
    (pre : List String) : Block → List (String × String)
  | [] => []
  | s :: ss =>
    let later := after ++ jpsNames jps ++ (if wrap then pre else [])
    ((Stmt.borrows p Γ s).filter fun (x, y) =>
        !(Block.borrowKeeps p later [x] y ss &&
          (!(Block.names ss ++ later).contains x || jpsKeepSrc y jps))).map (fun (x, y) => (y, x)) ++
      Stmt.borrowBad (Block.names ss ++ after ++ jpsNames jps) wrap pre s ++
      Block.borrowBadAt after wrap jps (pre ++ Stmt.names s) ss

def Stmt.borrowBadArms (later : List String) (wrap : Bool) (pre : List String) :
    List (Pat × Block) → List (String × String)
  | [] => []
  | (_, b) :: rest => Block.borrowBadAt later wrap (blockJps b) pre b ++ Stmt.borrowBadArms later wrap pre rest

def Stmt.borrowBadBranches (later : List String) (wrap : Bool) (pre : List String) :
    List Block → List (String × String)
  | [] => []
  | b :: bs => Block.borrowBadAt later wrap (blockJps b) pre b ++ Stmt.borrowBadBranches later wrap pre bs
end

end

/-- The E402 problems of `f`, each a line of text. -/
def Fn.borrowErrors (p : Prog) (S : Shapes) (f : Fn) : List String :=
  (Block.borrowBadAt p (gamma S f) [] false (blockJps f.body) [] f.body).eraseDups.map fun (y, x) =>
    s!"writes or moves `{y}` while `{x}`, a view of it, is in use"

/-- E402 (4.5 with 4.3): sources written or moved while a view of them is in use. -/
def Module.borrowErrors (m : Module) : List (String × String) :=
  let p := Prog.ofModule m
  let S := Shapes.ofModule m
  m.fns.flatMap fun f => (f.borrowErrors p S).map (f.name, ·)

def Module.borrowOk (m : Module) : Bool := m.borrowErrors.isEmpty

/-! A block that never writes or moves `y` keeps every borrow of it: the rule for views within a
frame (`Block.clean`), which writes no source once a view of it is made, passes the caller's
borrow wherever it moves no source either. -/

section
variable {p : Prog} {y : String}

mutual
theorem borrowKeeps_of_keeps : ∀ (later : List String) (b : Block) (C : List String), Block.noWrite y b = true →
    Block.noMove y b = true → Block.borrowKeeps p later C y b = true
  | _, [], _, _, _ => by simp [Block.borrowKeeps]
  | later, t :: ts, C, hw, hm => by
    simp only [Block.noWrite, Block.noMove, Bool.and_eq_true] at hw hm
    rw [Block.borrowKeeps]
    split
    · simp only [Stmt.keepsSrc, hw.1, hm.1, Bool.and_self, borrowKeeps_of_keeps later ts _ hw.2 hm.2]
    · split
      · simp only [borrowLast_of_keeps _ t C hw.1 hm.1, borrowKeeps_of_keeps later ts _ hw.2 hm.2,
          Bool.and_self]
      · exact borrowLast_of_keeps later t C hw.1 hm.1

theorem borrowLast_of_keeps : ∀ (later : List String) (s : Stmt) (C : List String), Stmt.noWrite y s = true →
    Stmt.noMove y s = true → Stmt.borrowLast p later C y s = true
  | later, .if_ a t e, C, hw, hm => by
    have hk : Stmt.keepsSrc y (.if_ a t e) = true := by simp only [Stmt.keepsSrc, hw, hm, Bool.and_self]
    simp only [Stmt.noWrite, Stmt.noMove, Bool.and_eq_true] at hw hm
    simp only [Stmt.borrowLast]
    split
    · exact hk
    · simp only [borrowKeeps_of_keeps _ t C hw.1 hm.1, borrowKeeps_of_keeps _ e C hw.2 hm.2, Bool.and_self]
  | later, .match_ a arms, C, hw, hm => by
    have hk : Stmt.keepsSrc y (.match_ a arms) = true := by simp only [Stmt.keepsSrc, hw, hm, Bool.and_self]
    simp only [Stmt.noWrite, Stmt.noMove] at hw hm
    simp only [Stmt.borrowLast]
    split
    · exact hk
    · exact borrowLastArms_of_keeps later arms C hw hm
  | later, .let_ m pat t r, C, hw, hm => by
    have hk : Stmt.keepsSrc y (.let_ m pat t r) = true := by simp only [Stmt.keepsSrc, hw, hm, Bool.and_self]
    simp only [Stmt.noWrite, Stmt.noMove, Bool.and_eq_true] at hw hm
    simp only [Stmt.borrowLast]
    split
    · simp only [hw.2, hm, Bool.and_self]
    · simp only [hk, Bool.or_true]
  | later, .assign pl r, C, hw, hm => by
    have hk : Stmt.keepsSrc y (.assign pl r) = true := by simp only [Stmt.keepsSrc, hw, hm, Bool.and_self]
    simp only [Stmt.noWrite, Stmt.noMove, Bool.and_eq_true] at hw hm
    simp only [Stmt.borrowLast]
    split
    · exact hk
    · simp only [hw.2, hm, Bool.and_self, Bool.or_true]
  | _, .loop l b, C, hw, hm | _, .break_ l v, C, hw, hm | _, .continue_ l, C, hw, hm
  | _, .jp k ps b, C, hw, hm | _, .jump k as, C, hw, hm | _, .ret a, C, hw, hm | _, .fail a, C, hw, hm
  | _, .become c, C, hw, hm | _, .par bs, C, hw, hm | _, .assert r, C, hw, hm | _, .unreachable, C, hw, hm
  | _, .rhs r, C, hw, hm => by
    simp only [Stmt.borrowLast, Stmt.keepsSrc, hw, hm, Bool.and_self, Bool.or_true]

theorem borrowLastArms_of_keeps : ∀ (later : List String) (arms : List (Pat × Block)) (C : List String),
    Stmt.noWriteArms y arms = true → Stmt.noMoveArms y arms = true →
    Stmt.borrowLastArms p later C y arms = true
  | _, [], _, _, _ => by simp [Stmt.borrowLastArms]
  | later, (q, b) :: rest, C, hw, hm => by
    simp only [Stmt.noWriteArms, Stmt.noMoveArms, Bool.and_eq_true] at hw hm
    simp only [Stmt.borrowLastArms, hw.1.1, borrowKeeps_of_keeps _ b C hw.1.2 hm.1,
      borrowLastArms_of_keeps later rest C hw.2 hm.2, Bool.and_self]
end

end

end YanCore
