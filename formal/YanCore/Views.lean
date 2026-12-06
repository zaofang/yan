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

end YanCore
