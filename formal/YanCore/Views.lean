import YanCore.Typing

/-! The rules for views (4.5) that the model checks: `Module.viewsOk`.

A view is second-class: it is never stored where it escapes, and a function returns one only with
a `from` clause that names the parameters it borrows. The model has one view type, `StrView`, a
view of a `Str`. `YanCore.Eval` reads a view as its chars, so T1 holds without these rules; they
say which programs the pointer reading of a view will have to cover.

The rules, each a check on syntax, reported as E414:
- `from` names only `let` or `inout` parameters of type `Str` or `StrView`, or `let` parameters of
  a record or sum that holds a closure and no view (`Param.lendsHolder`, #3712);
- a function whose result holds a view (a `StrView`, or a type with an argument or a field that
  holds one, a tuple of views or a record with a view field among them: `Shapes.holdsView`) has
  a `from` clause, every `ret` of it returns a value whose sources are among the `from`
  parameters, and it does not `become`;
- a function whose result holds a closure returns one whose sources are among the `from`
  parameters: a closure borrows what its captures borrow, and a closure parameter is passed on
  as itself (4.6, R1416);
- no failure type holds a view. A record or sum whose fields hold a view holds one itself, with
  one set of sources (RFC 0174 D6), so it follows these rules too (`Shapes.holdsView`);
- an `inout` parameter that holds a view escapes the call: it is assigned only what borrows `let`
  or `inout` view parameters, which the caller sees the call carry there (`Rhs.inoutCarry`), never a local
  or another parameter's own storage (R1433, #3716); a container (a list, a record or sum, a tuple)
  is assigned nothing another parameter lends, which its caller does not see it keep (R1433,
  #3162, #3833).

The sources of a view are found once per function, by its bindings, without regard to their order
(`Fn.viewSrcs`): a view parameter borrows itself, `std.text.view(let t)` borrows `t` when `t` is a
`let` parameter of type `Str`, a slice borrows what the sliced view borrows, a call of a function
of the module that returns a view or a closure borrows what its arguments in the callee's `from`
positions borrow and what the closures it takes at parameters of a closure type carry, and a copy
of a view borrows what that view does. A closure borrows what its captures borrow, a tuple what
its items that hold a view borrow, and a name a pattern binds, in a `let` or a `match` arm, borrows what the whole
value borrows (RFC 0191 D4). A list borrows what is appended to it, an item read from it what the
list borrows, and a `let` or `inout` parameter of type `List[StrView]` borrows itself (#3162). A variable borrows what an assignment to a part of it borrows, beside
what it held (`Fn.partBinds`, RFC 0174 D6). Anything else, a local `Str` among them, is a source that is not a
parameter, written `""`, which no `from` names. -/

namespace YanCore

/-- `Ty.holdsView` read through the module's records and sums: a record holds a view when one of
its fields does, and a sum when a field of one of its variants does (RFC 0174 D6, one origin per
record). `n` bounds the nesting; past it a type may hold a view. -/
def Shapes.holdsView (S : Shapes) : Nat → Ty → Bool
  | 0, _ => true
  | _ + 1, .named "StrView" [] => true
  | _ + 1, .named "Fn" _ => false
  | _ + 1, .named "std.View" _ | _ + 1, .named "std.MutView" _ => true
  | k + 1, .named n [] =>
    !builtinTy n &&
      S.map.fold (fun acc _ sh =>
        acc || ((sh.name == n && sh.sum.isNone) || sh.sum == some n) &&
          sh.fields.any (S.holdsView k ·.2))
        false
  | k + 1, .named _ ts => ts.any (S.holdsView k)

/-- `Shapes.holdsView` with room for the module's records nested in each other. -/
def Shapes.holds (S : Shapes) (t : Ty) : Bool := S.holdsView (S.map.size + 8) t

/-- `Ty.holdsFn` read through the module's records and sums, as `Shapes.holdsView`. -/
def Shapes.holdsFnK (S : Shapes) : Nat → Ty → Bool
  | 0, _ => true
  | _ + 1, .named "Fn" _ => true
  | k + 1, .named n [] =>
    !builtinTy n &&
      S.map.fold (fun acc _ sh =>
        acc || ((sh.name == n && sh.sum.isNone) || sh.sum == some n) &&
          sh.fields.any (S.holdsFnK k ·.2))
        false
  | k + 1, .named _ ts => ts.any (S.holdsFnK k)

/-- `Shapes.holdsFnK` with room for the module's records nested in each other. -/
def Shapes.holdsFn (S : Shapes) (t : Ty) : Bool := S.holdsFnK (S.map.size + 8) t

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
    | .let_ _ q t r => (Pat.viewNames q t).map (·, r)
    | .assign ⟨x, []⟩ r => [(x, r)]
    | .if_ _ t e => blockBinds t ++ blockBinds e
    | .match_ a arms => arms.flatMap fun (q, b) => (Pat.names q).map (·, .atom a) ++ blockBinds b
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

/-- A `let` parameter that holds a closure only through a declared record or sum, and no view:
R1435 does not pass what it carries through a call, so a result borrows it only through `from`
(R1416, #3712). -/
def Param.lendsHolder (S : Shapes) (q : Param) : Bool :=
  q.conv == .let_ && !q.isCap && S.holdsFn q.ty && !q.ty.holdsFn && !S.holds q.ty

/-- A `let` parameter of a closure type: a call through it borrows it (`Rhs.carried`, #3906), so a
result of such a call names it in `from` (#3909). -/
def Param.lendsFn (q : Param) : Bool :=
  q.conv == .let_ && !q.isCap && (Ty.fnSig? q.ty).isSome


section
variable (fns : Std.HashMap String Fn) (f : Fn) (Γ : List (String × Ty)) (S : Shapes)

/-- An `inout` parameter of `f` named `x` of type `Str`: a view of it borrows the caller's
variable, whatever the function assigns it. -/
def inoutStr (x : String) : Bool :=
  f.params.any fun q => q.name == x && q.conv == .inout && !q.isCap && q.ty == tyName "Str"

/-- What `x` borrows, given what the bound variables borrow so far. -/
def srcOf (m : List (String × List String)) (x : String) : List String :=
  if inoutStr f x then [x] else
  match m.lookup x with
  | some s => s
  | none =>
    match f.params.find? (·.name == x) with
    | some q =>
      if q.lends then [x]
      -- a parameter whose type shows a closure and no view is passed on as itself: what it
      -- carries, its caller lends (R1435)
      else if !q.isCap && q.ty.holdsFn && !S.holds q.ty then []
      -- one that holds a closure only through a declared record or sum is lent only to a
      -- result its `from` names (R1416, #3712)
      else if Param.lendsHolder S q then [x]
      else [localSrc]
    | none => [localSrc]

/-- What a right-hand side borrows. A tuple borrows what its items that may carry a view borrow,
and a closure what its captures that may carry one borrow (4.6, R1416). -/
def rhsSrcs (m : List (String × List String)) : Rhs → List String
  | .atom (.var y) => srcOf f S m y
  | .tuple xs => xs.flatMap fun
    | .var y => if (Γ.lookup y).any Ty.mayCarry then srcOf f S m y else []
    | _ => []
  | .ctor _ fs => fs.flatMap fun
    | (_, .var y) => if (Γ.lookup y).any Ty.mayCarry then srcOf f S m y else []
    | _ => []
  | .closure _ cs => cs.flatMap fun (_, y) => if (Γ.lookup y).any Ty.mayCarry then srcOf f S m y else []
  | .copy ⟨y, _⟩ | .move ⟨y, _⟩ | .proj ⟨y, _⟩ => srcOf f S m y
  | .call c | .prop c | .try_ c =>
    -- a closure's result borrows what the closure and the arguments that may carry a view
    -- borrow, and each `Str` it is passed `let` or `inout`: a closure is `from` every parameter
    -- that lends (`desugar`, #3906, #3911)
    if c.viaVar then
      srcOf f S m c.callee ++ c.args.flatMap fun
        | .val c' (.var y) =>
          if (Γ.lookup y).any fun t =>
              t.mayCarry || c' != .sink && t == tyName "Str" then srcOf f S m y else []
        | .clos _ cs => cs.flatMap fun (_, y) => if (Γ.lookup y).any Ty.mayCarry then srcOf f S m y else []
        | _ => []
    else if c.callee == "std.text.view" || c.callee == "std.str_slices.slice_clamped" then
      match c.args with
      | .val .let_ (.var y) :: _ => srcOf f S m y
      | _ => [localSrc]
    else
      match listOp? c.callee with
      -- a list holds what is appended to it, and an item read from it borrows what the list does
      | some (op, _) =>
        if op == "new" || op == "len" then [] else
        c.args.flatMap fun
          | .val _ (.var y) => if (Γ.lookup y).any Ty.mayCarry then srcOf f S m y else []
          | _ => []
      | none =>
      match fns[c.callee]? with
      | some g =>
        if !g.ret.mayCarry then [localSrc] else
        -- what the callee's `from` arguments borrow, and what the closures it takes carry, which
        -- it may return as themselves
        (g.params.zip c.args).flatMap fun
          | (q, .val _ (.var y)) => if q.name ∈ g.from_ || q.ty.holdsFn then srcOf f S m y else []
          | (q, .clos _ cs) =>
            if q.ty.holdsFn then
              cs.flatMap fun (_, y) => if (Γ.lookup y).any Ty.mayCarry then srcOf f S m y else []
            else []
          | (q, _) => if q.name ∈ g.from_ then [localSrc] else []
      | none => [localSrc]
  | _ => [localSrc]

/-- One round: each bound variable borrows what it borrowed and what each binding of it borrows. -/
def srcsStep (bs : List (String × Rhs)) (m : List (String × List String)) : List (String × List String) :=
  bs.foldl (fun acc (x, r) =>
    let old := (acc.lookup x).getD []
    let new := (rhsSrcs fns f Γ S m r).filter (· ∉ old)
    (x, old ++ new.eraseDups) :: acc.filter (·.1 != x)) m

/-- A right-hand side assigned to a part of a variable may carry a view: a variable whose type,
read through the module's records and sums, holds a view or a closure, a copy, move or projection
whose own type holds one (a part of unknown type counts), a call that may return one, or a value
made of parts, whose items `rhsSrcs` reads by type. A literal, a variable or a part of one whose type holds neither, or a call of a function that
returns nothing that carries a view, adds no source to the whole. -/
def Rhs.partCarries : Rhs → Bool
  | .atom (.var y) | .copy ⟨y, []⟩ | .move ⟨y, []⟩ | .proj ⟨y, []⟩ =>
    (Γ.lookup y).any fun t => S.holds t || S.holdsFn t
  | .copy ⟨y, ps⟩ | .move ⟨y, ps⟩ | .proj ⟨y, ps⟩ =>
    match (Γ.lookup y).bind ((f.ctx ⟨fns, {}⟩ S Γ).pathTy · ps) with
    | some t => S.holds t || S.holdsFn t
    | none => true
  | .atom _ => false
  | .call c | .prop c | .try_ c =>
    c.viaVar || c.callee == "std.text.view" || c.callee == "std.str_slices.slice_clamped" ||
      (listOp? c.callee).isSome || (fns[c.callee]?).any (·.ret.mayCarry)
  | _ => true

/-- The assignments of `f` to a part of a variable that may carry a view, each with the variable
it writes: the whole holds what the part does as well as what it held, one set of sources for the
whole (RFC 0174 D6). -/
def Fn.partBinds : List (String × Rhs) :=
  (blockStmts f.body).filterMap fun
    | .assign ⟨x, _ :: _⟩ r => if Rhs.partCarries fns f Γ S r then some (x, r) else none
    | _ => none

/-- What each bound variable of `f` borrows: the least solution of its bindings, assignments to
a part of it included (`Fn.partBinds`), from what it held before them. A whole binding replaces
what a variable held, but an `inout` parameter that may hold a view, and that the function
assigns, may still hold what the caller lent, whether or not a `from` may name it, and a variable bound only in part keeps the rest of what it held unbound (`srcOf`), a
parameter as itself: a `from` names it only where it lends, and the `inout` check reads it as what
the caller passed. A round adds at least one source to some variable until none changes, and there
are at most as many sources as parameters plus one, so the fuel suffices. -/
def Fn.viewSrcs : List (String × List String) :=
  let whole := blockBinds f.body
  let bs := whole ++ f.partBinds fns Γ S
  let init := (bs.map (·.1)).eraseDups.map fun x =>
    (x, if f.params.any (fun q => q.name == x && q.conv == .inout && (q.lends || S.holds q.ty)) then [x]
      else if whole.any (·.1 == x) then []
      else if f.params.any (·.name == x) then (srcOf f S [] x).map fun _ => x
      else srcOf f S [] x)
  let rec go : Nat → List (String × List String) → List (String × List String)
    | 0, m => m
    | n + 1, m =>
      let m' := srcsStep fns f Γ S bs m
      if m'.all (fun (x, s) => ((m.lookup x).getD []).length == s.length) then m else go n m'
  go ((bs.length + 1) * (f.params.length + 2)) init

/-- The E414 problems of `f`, each a line of text. -/
def Fn.viewErrors : List String :=
  let Γ := gamma S f
  let srcs := f.viewSrcs fns Γ S
  let fromBad := f.from_.filter fun x =>
    !(f.params.any fun q => q.name == x && (q.lends || Param.lendsHolder S q || Param.lendsFn q))
  let e1 := fromBad.map fun x =>
    s!"`from {x}` does not name a `let` or `inout` parameter of type `Str` or `StrView`, or a `let` parameter of a closure type or of a record holding a closure"
  let stmts := blockStmts f.body
  -- a result that holds a view needs a `from` clause; one that holds a closure borrows only
  -- what the closure captured (4.6, R1416)
  let e2 :=
    if S.holds f.ret then
      (if f.from_.isEmpty then ["returns a view with no `from` clause"] else []) ++
      stmts.filterMap fun
        | .ret (.var x) =>
          let s := srcOf f S srcs x
          if s.all (· ∈ f.from_) then none
          else some s!"returns `{x}`, a view that borrows something its `from` clause does not name"
        | .become _ => some "returns a view by `become`"
        | _ => none
    else if S.holdsFn f.ret then
      stmts.filterMap fun
        | .ret (.var x) =>
          if (srcOf f S srcs x).all (· ∈ f.from_) then none
          else some s!"returns `{x}`, a closure that borrows something its `from` clause does not name"
        | .become c =>
          if (rhsSrcs fns f Γ S srcs (.call c)).all (· ∈ f.from_) then none
          else some "returns by `become` a closure that borrows something its `from` clause does not name"
        | _ => none
    else []
  let e3 := if f.fails.any S.holds then ["fails with a view"] else []
  -- an `inout` parameter escapes the call: what is stored there may borrow only what the caller
  -- lent as a view, which the caller sees the call carry there, and a container (a list, a
  -- record or sum, a tuple) takes nothing another parameter lends (R1433, #3162, #3716, #3833)
  let e4 := f.params.filterMap fun q =>
    if q.conv == .inout && S.holds q.ty &&
        ((srcs.lookup q.name).getD []).any (fun x =>
          x == localSrc || f.params.any fun q' => q'.name == x && q'.name != q.name &&
            (!isViewTy q'.ty || !isViewTy q.ty))
    then some s!"stores in `{q.name}`, which the caller reads, a view of a local or of another parameter's own storage, or a view another parameter lends in a container"
    else none
  e1 ++ e2 ++ e3 ++ e4

end

/-- E414 (4.5): the view rules the model checks, as `fn`-or-item names with their problems. -/
def Module.viewErrors (m : Module) : List (String × String) :=
  let p := Prog.ofModule m
  let S := Shapes.ofModule m
  m.fns.flatMap fun f => (f.viewErrors p.fns S).map (f.name, ·)

def Module.viewsOk (m : Module) : Bool := m.viewErrors.isEmpty

mutual
/-- Every run of the statement leaves the function (`ret`, `fail`, `become`, `unreachable`) unless
it breaks, continues or jumps out, which `Block.halts` rules out. -/
def Stmt.leavesFn : Stmt → Bool
  | .ret _ | .fail _ | .become _ | .unreachable => true
  | .if_ _ t e => Block.leavesFn t && Block.leavesFn e
  | .match_ _ arms => Stmt.leavesFnArms arms
  | _ => false

def Block.leavesFn : Block → Bool
  | [] => false
  | s :: ss => Stmt.leavesFn s || Block.leavesFn ss

def Stmt.leavesFnArms : List (Pat × Block) → Bool
  | [] => true
  | (_, b) :: rest => Block.leavesFn b && Stmt.leavesFnArms rest

/-- The statement holds a `break` or a `continue`, of any loop. -/
def Stmt.loopExits : Stmt → Bool
  | .break_ _ _ | .continue_ _ => true
  | .if_ _ t e => Block.loopExits t || Block.loopExits e
  | .match_ _ arms => Stmt.loopExitsArms arms
  | .loop _ b | .jp _ _ b => Block.loopExits b
  | .par bs => Stmt.loopExitsBranches bs
  | _ => false

def Block.loopExits : Block → Bool
  | [] => false
  | s :: ss => Stmt.loopExits s || Block.loopExits ss

def Stmt.loopExitsArms : List (Pat × Block) → Bool
  | [] => false
  | (_, b) :: rest => Block.loopExits b || Stmt.loopExitsArms rest

def Stmt.loopExitsBranches : List Block → Bool
  | [] => false
  | b :: bs => Block.loopExits b || Stmt.loopExitsBranches bs
end

/-- A branch every run of which leaves the function: no code after its `if` or `match`, in this
block or an enclosing one, runs after it, so the borrows it makes reach no later read (#3147). -/
def Block.halts (b : Block) : Bool :=
  Block.leavesFn b && !Block.loopExits b && ((Block.jumpsOut b).filter (· ∉ blockJpNames b)).isEmpty

mutual
/-- Every run of the statement leaves the loop body it stands in, by a `break` or by leaving the
function, unless it continues or jumps out, which `Block.leavesIter` rules out. -/
def Stmt.endsIter : Stmt → Bool
  | .break_ _ _ | .ret _ | .fail _ | .become _ | .unreachable => true
  | .if_ _ t e => Block.endsIter t && Block.endsIter e
  | .match_ _ arms => Stmt.endsIterArms arms
  | _ => false

def Block.endsIter : Block → Bool
  | [] => false
  | s :: ss => Stmt.endsIter s || Block.endsIter ss

def Stmt.endsIterArms : List (Pat × Block) → Bool
  | [] => true
  | (_, b) :: rest => Block.endsIter b && Stmt.endsIterArms rest
end

/-- A branch of the body of the loop labelled `l` none of whose runs reaches the body's next
iteration: each ends in a `break` or leaves the function, and none continues `l` or jumps to a
join point outside it (#3153). -/
def Block.leavesIter (l : String) (b : Block) : Bool :=
  Block.endsIter b && !Block.exits l true b &&
    ((Block.jumpsOut b).filter (· ∉ blockJpNames b)).isEmpty

/-- A branch whose borrows reach no later statement: one that leaves the function
(`Block.halts`, #3147), or, where `brk` names the loop whose back edge the borrows are for, one
that leaves that loop's iteration (`Block.leavesIter`, #3153). -/
def Block.skipBorrows (brk : Option String) (b : Block) : Bool :=
  Block.halts b || brk.any (Block.leavesIter · b)

/-! ### The caller's borrow (E402)

`yancore check` reports E402 where a source is written or moved while a view of it is in use
(`Block.borrowKeeps`, 4.5 with 4.3). A view of a variable that is itself a view borrows that
view's sources, which the view's own borrow already covers, so only a variable that is not a view
is a source here. Join points run after a jump from any later statement, so a variable they read
is read later at every statement of their block and of the blocks within it (#3075), and a source
they write or move is kept by none. In a loop body, what runs before
a view is made runs again before the next iteration makes it again, so a variable read there is
read later too. A borrow a loop leaves in a variable reaches the top of the next iteration, so the
body keeps its source from its start (#3143), and a `jump` lends its arguments' borrows to the
join point's parameters (#3144), so the body keeps their sources while it reads them. A tuple carries its items' borrows, and a `let` that takes a
value apart gives each name it binds to a part that may hold a view the whole's borrows (RFC 0191
D4). An assignment to a part of a variable gives the whole the part's borrows beside the ones it
holds (RFC 0174 D6, #3562), unless it writes every part that may carry a view, as one to the only
view field of a record does: then it replaces them, as an assignment to the whole does
(`Stmt.strong`, #3806 item 1). The check assumes the module is well typed: a variable is read only in
its scope. -/

section
variable (p : Prog) (Γ : List (String × Ty))

mutual
/-- The borrows a statement makes, each a view with a source that is not a view: one it binds, or
assigns, whole or to a part, from a call that returns a view (#3136, #3562), and one a block of it makes and leaves, by
itself or by a copy, in a variable of an enclosing block (#3132). A loop body's are followed
through the copies the body makes as it runs again, where it may (`Block.backEdge`, #3448); a `par` that exports its bindings leaves
them too. Each statement's are distinct, so nested blocks don't multiply them (#3149). `J` holds
the join points in scope, whose bodies a `jump` carries its arguments' borrows into (#3144). -/
def Stmt.borrows (J : JpCarry) (brk : Option String) : Stmt → List (String × String)
  | .let_ _ (.bind x) _ r | .assign ⟨x, _⟩ r =>
    if Rhs.viaVar r && !(Γ.lookup x).any Ty.mayCarry then [] else
    ((Rhs.borrowSrcs p r).filter fun y => !(Γ.lookup y).any isViewTy).map (x, ·)
  | .let_ _ q t r =>
    ((Rhs.borrowSrcs p r).filter fun y => !(Γ.lookup y).any isViewTy).flatMap fun y =>
      (Pat.viewNames q t).map (·, y)
  | .if_ _ t e =>
    ((if Block.skipBorrows brk t then [] else Block.borrowsOut (Block.jpCarry p J t ++ J) brk [] true t) ++
      (if Block.skipBorrows brk e then [] else
        Block.borrowsOut (Block.jpCarry p J e ++ J) brk [] true e)).eraseDups
  | .match_ _ arms => (Stmt.borrowsArms J brk arms).eraseDups
  | .loop l b =>
    let out := Block.borrowsOut (Block.jpCarry p J b ++ J) none [] true b
    -- Only what reaches the back edge runs again: a branch that breaks out feeds nothing back
    -- (#3153).
    let back := Block.borrowsOut (Block.jpCarry p J b ++ J) (some l) [] true b
    if Block.backEdge l b then
      (out ++ back.flatMap fun (w, y) => (Stmt.carries p J [w] (.loop l b)).map (·, y)).eraseDups
    else out.eraseDups
  | .jp _ ps b => (Block.borrowsOut (Block.jpCarry p J b ++ J) brk (ps.map (·.1)) true b).eraseDups
  | .par bs => (Stmt.borrowsBranches J brk (parExports bs) bs).eraseDups
  | _ => []

/-- The borrows the statements of a block make that outlive it: the view, or each copy of it the
rest of the block makes, to a name the block has not bound by then (`Block.carriesOut`). -/
def Block.borrowsOut (J : JpCarry) (brk : Option String) (bound : List String) (own : Bool) :
    Block → List (String × String)
  | [] => []
  | s :: ss =>
    let bd := bound ++ (if own then Stmt.topBinds s else [])
    (Stmt.borrows J brk s).flatMap (fun (x, y) =>
      ((x :: if (Block.names ss).contains x then Block.carriesOut p J [x] bd own ss else []).filter
        (· ∉ bd)).eraseDups.map (·, y)) ++
      Block.borrowsOut J brk bd own ss

def Stmt.borrowsArms (J : JpCarry) (brk : Option String) : List (Pat × Block) → List (String × String)
  | [] => []
  | (q, b) :: rest =>
    (if Block.skipBorrows brk b then [] else
      Block.borrowsOut (Block.jpCarry p J b ++ J) brk (Pat.names q) true b) ++
      Stmt.borrowsArms J brk rest

def Stmt.borrowsBranches (J : JpCarry) (brk : Option String) (exports : Bool) :
    List Block → List (String × String)
  | [] => []
  | b :: bs =>
    Block.borrowsOut (Block.jpCarry p J b ++ J) brk [] (!exports) b ++
      Stmt.borrowsBranches J brk exports bs
end

mutual
/-- The borrows broken inside a statement's blocks, as source and view. `later` are the names
read after the statement; in a loop body (`wrap`), `pre` are those read before it, which run
again in the next iteration. A borrow a loop leaves in a variable reaches the top of the next
iteration, so its body keeps the source from its start while that variable, or a copy the body
makes of it, is still to be read (#3143). -/
def Stmt.borrowBad (later : List String) (wrap : Bool) (pre : List String) (J : JpCarry) (K : JpBad) :
    Stmt → List (String × String)
  | .if_ _ t e =>
    Block.borrowBadAt later wrap (blockJps t) pre (Block.jpCarry p J t ++ J) (Block.jpBad p J K t ++ K) t ++
      Block.borrowBadAt later wrap (blockJps e) pre (Block.jpCarry p J e ++ J) (Block.jpBad p J K e ++ K) e
  | .match_ _ arms => Stmt.borrowBadArms later wrap pre J K arms
  | .loop l b =>
    let pre' := if wrap then pre else []
    -- A body that leaves on every path runs once, as a block (#3448).
    if Block.backEdge l b then
      Block.borrowBadAt later true (blockJps b) pre' (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K) b ++
        ((Stmt.borrows p Γ J none (.loop l b)).filter fun (w, y) =>
          !Block.borrowKeeps p (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K) (later ++ jpsNames (blockJps b) ++ pre')
            [w] y b).map (fun (w, y) => (y, w))
    else
      Block.borrowBadAt later wrap (blockJps b) pre (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K) b
  | .jp _ _ b =>
    Block.borrowBadAt later wrap (blockJps b) pre (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K) b
  | .par bs => Stmt.borrowBadBranches later wrap pre J K (parExports bs) bs
  | _ => []

/-- The borrows broken in a block with join points `jps`, from the statement after `pre`; `after`
are the names read after the block, and `wrap` says the block is in a loop body, whose
statements before the view run again before the next iteration makes it again. `J` holds the
join points in scope, the block's own among them. -/
def Block.borrowBadAt (after : List String) (wrap : Bool) (jps : List (String × (List String × Block)))
    (pre : List String) (J : JpCarry) (K : JpBad) : Block → List (String × String)
  | [] => []
  | s :: ss =>
    let later := after ++ jpsNames jps ++ (if wrap then pre else [])
    ((Stmt.borrows p Γ J none s).filter fun (x, y) =>
        !Block.borrowKeeps p J K later [x] y ss).map (fun (x, y) => (y, x)) ++
      Stmt.borrowBad (Block.names ss ++ after ++ jpsNames jps) wrap pre J K s ++
      Block.borrowBadAt after wrap jps (pre ++ Stmt.names s) J K ss

def Stmt.borrowBadArms (later : List String) (wrap : Bool) (pre : List String) (J : JpCarry) (K : JpBad) :
    List (Pat × Block) → List (String × String)
  | [] => []
  | (_, b) :: rest =>
    Block.borrowBadAt later wrap (blockJps b) pre (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K) b ++
      Stmt.borrowBadArms later wrap pre J K rest

/-- The branches of a `par` run in source order (R1072), so a borrow a branch leaves in a variable
read later is kept through the later branches too (#3761). -/
def Stmt.borrowBadBranches (later : List String) (wrap : Bool) (pre : List String) (J : JpCarry) (K : JpBad)
    (exports : Bool) : List Block → List (String × String)
  | [] => []
  | b :: bs =>
    let rest := bs.flatten
    Block.borrowBadAt later wrap (blockJps b) pre (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K) b ++
      ((Block.borrowsOut p Γ (Block.jpCarry p J b ++ J) none [] (!exports) b).filter fun (x, y) =>
        !Block.borrowKeeps p J K later [x] y rest).map (fun (x, y) => (y, x)) ++
      Stmt.borrowBadBranches later wrap pre J K exports bs
end

end

/-- An assignment through the fields `ps` of a value of type `t` writes every part of it that may
carry a view: each step is a field of a record that is the only one of its fields whose type may
hold a view or a closure (`Shapes.holds`, `Shapes.holdsFn`). -/
def Shapes.soleCarrier (S : Shapes) : Ty → List Step → Bool
  | _, [] => true
  | .named n [], .field f :: ps =>
    match S[n]? with
    | some sh =>
      sh.sum.isNone && !builtinTy n &&
        match sh.fields.filter fun (_, t) => S.holds t || S.holdsFn t with
        | [(g, t)] => g == f && S.soleCarrier t ps
        | _ => false
    | none => false
  | _, _ => false

mutual
/-- `q` with every name outside `keep` bound to nothing: a wildcard in its place. -/
def Pat.only (keep : List String) : Pat → Pat
  | .bind x => if keep.contains x then .bind x else .wild
  | .ctor n fs r => .ctor n (Pat.onlyFields keep fs) r
  | .tuple qs => .tuple (Pat.onlyItems keep qs)
  | .alt a b => .alt (Pat.only keep a) (Pat.only keep b)
  | q => q

def Pat.onlyFields (keep : List String) : List (String × Pat) → List (String × Pat)
  | [] => []
  | (f, q) :: rest => (f, Pat.only keep q) :: Pat.onlyFields keep rest

def Pat.onlyItems (keep : List String) : List Pat → List Pat
  | [] => []
  | q :: qs => Pat.only keep q :: Pat.onlyItems keep qs
end

section
variable (S : Shapes) (Γ : List (String × Ty))

/-- The types the function gives a variable, one for each scope that binds it. -/
def tysOf (x : String) : List Ty := Γ.filterMap fun (y, t) => if y == x then some t else none

mutual
/-- The statement as E402 reads it: an assignment to a part of a variable that writes every part
of it that may carry a view (`Shapes.soleCarrier`, a record with a single view field among them)
replaces what the variable carried, as an assignment to the whole does (`Stmt.carriesNext`), so the
old loan ends there (#3806 item 1). Any other assignment to a part adds the part's borrows to the
whole's, one set for the record (RFC 0174 D6). A `match` arm binds the matched value's borrows
only to the names its pattern gives a part that may carry a view (`Pat.viewNames`, read at every
type the function gives the matched variable, RFC 0191 D4); E402 reads the others as bound to
nothing, so a write of a source while one is read is no broken borrow (#3814). -/
def Stmt.strong : Stmt → Stmt
  | .assign ⟨w, ps⟩ r =>
    if !ps.isEmpty && (Γ.lookup w).any (S.soleCarrier · ps) then .assign ⟨w, []⟩ r else .assign ⟨w, ps⟩ r
  | .if_ a t e => .if_ a (Block.strong t) (Block.strong e)
  | .match_ a arms =>
    .match_ a (Stmt.strongArms (match a with | .var x => tysOf Γ x | _ => []) arms)
  | .loop l b => .loop l (Block.strong b)
  | .jp k ps b => .jp k ps (Block.strong b)
  | .par bs => .par (Stmt.strongBranches bs)
  | s => s

def Block.strong : Block → Block
  | [] => []
  | s :: ss => Stmt.strong s :: Block.strong ss

def Stmt.strongArms (ts : List Ty) : List (Pat × Block) → List (Pat × Block)
  | [] => []
  | (q, b) :: rest =>
    (if ts.isEmpty then q else Pat.only (ts.flatMap (Pat.viewNames q)) q, Block.strong b) ::
      Stmt.strongArms ts rest

def Stmt.strongBranches : List Block → List Block
  | [] => []
  | b :: bs => Block.strong b :: Stmt.strongBranches bs
end

end

/-- The E402 problems of `f`, each a line of text. -/
def Fn.borrowErrors (p : Prog) (S : Shapes) (f : Fn) : List String :=
  let Γ := gamma S f
  let b := Block.strong S Γ f.body
  (Block.borrowBadAt p Γ [] false (blockJps b) [] (Block.jpCarry p [] b)
    (Block.jpBad p [] [] b) b).eraseDups.map fun (y, x) =>
    s!"writes or moves `{y}` while `{x}`, a view of it, is in use"

/-! ### Unique loans (E402)

A unique view of a list, `let m: MutView[T] = std.list.mut_view[T](inout y)`, lends `y` for as long
as `m`, or a view or copy made from it (`Stmt.carriesNext`), is still to be read: no statement may
name `y` meanwhile, reads among them (4.5 Exclusivity, R1462), except one that goes through such a
name, which the reader writes with `y` beside it (`Parse.lean`): an item read, a write and a shared
view made from it. Taking the unique view writes `y`, so a shared view of `y` in use then breaks its
borrow (`Fn.borrowErrors`), and a write through a unique view takes it `inout`, so a shared view made
from it breaks too. A statement with blocks that names a name of `C` and `y` other than through it
counts as a conflict, wherever in its blocks each stands. -/

/-- A use of `y` through a name of `C`: an item read, a write or a shared view (`Parse.lean`). -/
def Rhs.through (C : List String) (y : String) : Rhs → Bool
  | .call c =>
    match listOp? c.callee, c.args with
    | some (op, _), .val _ (.var y') :: .val _ (.var w) :: _ =>
      (op == "mv_at" || op == "mv_set" || op == "mv_view") && y' == y && C.contains w &&
        !((c.args.drop 2).flatMap Arg.names).contains y
    | _, _ => false
  | _ => false

mutual
/-- `s` names `y` other than through a name of `C`. -/
def Stmt.touches (C : List String) (y : String) : Stmt → Bool
  | .let_ _ pat _ r => (Pat.names pat).contains y || (!Rhs.through C y r && (Rhs.names r).contains y)
  | .assign pl r =>
    if pl.root == y && pl.path.isEmpty && Rhs.through C y r then false
    else (Place.names pl).contains y || (Rhs.names r).contains y
  | .if_ a t e => (Atom.names a).contains y || Block.touches C y t || Block.touches C y e
  | .match_ a arms => (Atom.names a).contains y || Stmt.touchesArms C y arms
  | .loop _ b => Block.touches C y b
  | .jp _ ps b => ps.any (·.1 == y) || Block.touches C y b
  | .par bs => Stmt.touchesBranches C y bs
  | s => (Stmt.names s).contains y

def Block.touches (C : List String) (y : String) : Block → Bool
  | [] => false
  | s :: ss => Stmt.touches C y s || Block.touches C y ss

def Stmt.touchesArms (C : List String) (y : String) : List (Pat × Block) → Bool
  | [] => false
  | (q, b) :: rest => (Pat.names q).contains y || Block.touches C y b || Stmt.touchesArms C y rest

def Stmt.touchesBranches (C : List String) (y : String) : List Block → Bool
  | [] => false
  | b :: bs => Block.touches C y b || Stmt.touchesBranches C y bs
end

/-- A statement of `ss` names `y` other than through a name of `C` while a name of `C` is still to
be read by it, a later statement or `later`. -/
def Block.uniqueBad (p : Prog) (J : JpCarry) (later C : List String) (y : String) : Block → Bool
  | [] => false
  | t :: ts =>
    if !((Stmt.names t ++ Block.names ts ++ later).any (· ∈ C)) then false
    else Stmt.touches C y t || Block.uniqueBad p J later (Stmt.carriesNext p J C t) y ts

/-- A unique view taken by `s`, with its list. -/
def Stmt.uniqueLoan? : Stmt → Option (String × String)
  | .let_ _ (.bind m) _ (.call c) =>
    match listOp? c.callee, c.args with
    | some ("mut_view", _), [.val _ (.var y)] => some (m, y)
    | _, _ => none
  | _ => none

mutual
/-- The unique loans of a block broken while in use, as list and view, with `J` the join points in
scope, the block's own among them. `later` are the names read after the block; a loop body's own
names are read again in its next iteration. -/
def Block.uniqueErrsAt (p : Prog) (J : JpCarry) (later : List String) : Block → List (String × String)
  | [] => []
  | s :: ss =>
    (match Stmt.uniqueLoan? s with
      | some (m, y) => if Block.uniqueBad p J later [m] y ss then [(y, m)] else []
      | none => []) ++
      Stmt.uniqueErrs p J (Block.names ss ++ later) s ++ Block.uniqueErrsAt p J later ss

def Stmt.uniqueErrs (p : Prog) (J : JpCarry) (later : List String) : Stmt → List (String × String)
  | .if_ _ t e =>
    Block.uniqueErrsAt p (Block.jpCarry p J t ++ J) later t ++ Block.uniqueErrsAt p (Block.jpCarry p J e ++ J) later e
  | .match_ _ arms => Stmt.uniqueErrsArms p J later arms
  | .loop _ b => Block.uniqueErrsAt p (Block.jpCarry p J b ++ J) (later ++ Block.names b) b
  | .jp _ _ b => Block.uniqueErrsAt p (Block.jpCarry p J b ++ J) later b
  | .par bs => Stmt.uniqueErrsBranches p J later bs
  | _ => []

def Stmt.uniqueErrsArms (p : Prog) (J : JpCarry) (later : List String) : List (Pat × Block) → List (String × String)
  | [] => []
  | (_, b) :: rest => Block.uniqueErrsAt p (Block.jpCarry p J b ++ J) later b ++ Stmt.uniqueErrsArms p J later rest

def Stmt.uniqueErrsBranches (p : Prog) (J : JpCarry) (later : List String) : List Block → List (String × String)
  | [] => []
  | b :: bs =>
    Block.uniqueErrsAt p (Block.jpCarry p J b ++ J) (later ++ Stmt.namesBranches bs) b ++
      Stmt.uniqueErrsBranches p J later bs
end

/-- The E402 problems of `f`'s unique loans, each a line of text. -/
def Fn.uniqueErrors (p : Prog) (f : Fn) : List String :=
  (Block.uniqueErrsAt p (Block.jpCarry p [] f.body) [] f.body).eraseDups.map fun (y, m) =>
    s!"names `{y}` while `{m}`, a unique view of it, is in use"

/-- E402 (4.5 with 4.3): sources written or moved while a view of them is in use, and lists named
while a unique view of them is in use. -/
def Module.borrowErrors (m : Module) : List (String × String) :=
  let p := Prog.ofModule m
  let S := Shapes.ofModule m
  m.fns.flatMap fun f => (f.borrowErrors p S ++ f.uniqueErrors p).map (f.name, ·)

def Module.borrowOk (m : Module) : Bool := m.borrowErrors.isEmpty

/-- `f` may copy a view where its rules for views within a frame do not follow the copy.
`YanCore.Ref` records an entry only at a view `let` (a `let` of a one-view tuple, and one that
takes it apart, and a `Some` of type `Option[StrView]` and one that takes it apart, among them), a
re-pointed variable and a `match` arm binder (`Prog.armLet`: of the whole matched variable, of its
one item a tuple pattern binds, or of `Some`'s value, also as a tuple item, #3806 items 2 and 8),
and reads every other copy of
a view (in a tuple taken apart otherwise, an `Option` built or taken apart otherwise, a record or
another sum, a list, a part assigned, a join point parameter, a projection, a closure's capture) as the
string it held, while 4.5 has the copy borrow what the view borrows (RFC 0191 D4). That string is
what a borrow reads while no source of it is written or moved, which is what E402 asks of every
borrow a copy carries (`Fn.borrowErrors`, through items, patterns, assignments to parts, closures
passed on to a function of the module, loops and jumps, into the join point's body). So
`f` copies a view where E402 finds a broken borrow, or where it makes a copy E402 does not follow
(`Stmt.copies`). Such a function keeps the strict rule (`Fn.cleanStrict`, #3133; #3562 step 4d). -/
def Fn.copiesView (p : Prog) (S : Shapes) (std : String → Bool) (f : Fn) : Bool :=
  Block.copies p std (f.viewFreeVar std) f.body ||
    !(f.borrowErrors p S).isEmpty

/-- Every function is clean: the modules T2 covers. Closures passed on may capture by copy or by
reference; one that captures by reference goes only to a parameter its callee keeps, in a call of
a function of the module, and its by-reference captures are named once among the call's
arguments (RFC 0121 D2, D3). Each rule is a check on syntax, so `Module.clean` is decidable. -/
def Module.clean (m : Module) : Bool :=
  let p := Prog.ofModule m
  m.fns.all fun f => f.clean p && (!f.copiesView p (Shapes.ofModule m) m.stdSum || f.cleanStrict p)

end YanCore
