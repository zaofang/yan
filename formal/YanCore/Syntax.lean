/-! Abstract syntax of Yan-K, the mechanized fragment of Yan Core text (spec 3.5). -/

namespace YanCore

inductive Conv where
  | let_ | inout | sink
  deriving Repr, BEq, Inhabited

inductive Ty where
  | named (path : String) (args : List Ty)
  deriving Repr, Inhabited

mutual
def Ty.decEq : (a b : Ty) → Decidable (a = b)
  | .named p as, .named q bs =>
    if h : p = q then
      match Ty.decEqList as bs with
      | isTrue h' => isTrue (by subst h; subst h'; rfl)
      | isFalse h' => isFalse (by intro e; cases e; exact h' rfl)
    else isFalse (by intro e; cases e; exact h rfl)

def Ty.decEqList : (as bs : List Ty) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match Ty.decEq a b, Ty.decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
    | _, isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq Ty := Ty.decEq

def Conv.kw : Conv → String
  | .let_ => "let" | .inout => "inout" | .sink => "sink"

def Conv.ofKw? : String → Option Conv
  | "let" => some .let_ | "inout" => some .inout | "sink" => some .sink | _ => none

/-- The function type `Fn(k1 A1, ...) -> R fail E1 | ...` (3.4): each parameter as its convention
over its type, then the result, then the failure types. `uses` is not modelled. -/
def Ty.fn (ps : List (Conv × Ty)) (r : Ty) (fs : List Ty) : Ty :=
  .named "Fn" [.named "(" (ps.map fun (k, t) => .named k.kw [t]), r, .named "fail" fs]

def Ty.fnParams? : List Ty → Option (List (Conv × Ty))
  | [] => some []
  | .named k [t] :: rest => do return (← Conv.ofKw? k, t) :: (← Ty.fnParams? rest)
  | _ => none

/-- The parts of a function type. -/
def Ty.fnSig? : Ty → Option (List (Conv × Ty) × Ty × List Ty)
  | .named "Fn" [.named "(" ps, r, .named "fail" fs] => do return (← Ty.fnParams? ps, r, fs)
  | _ => none

inductive Lit where
  | int (n : Int)
  | float (f : Float)
  | bool (b : Bool)
  | str (s : String)
  | unit
  deriving Repr, Inhabited

inductive Atom where
  | var (name : String)
  | lit (l : Lit)
  deriving Repr, Inhabited

inductive Arg where
  | val (conv : Conv) (a : Atom)
  | cap (name : String)
  /-- a closure created in this function, passed on: its lifted function and captures (RFC 0121) -/
  | clos (fn : String) (caps : List (Conv × String))
  deriving Repr, Inhabited

structure Call where
  callee : String
  args : List Arg
  /-- the callee is a local closure value, not a function of the module -/
  viaVar : Bool := false
  deriving Repr, Inhabited

inductive Step where
  | field (name : String)
  | index (a : Atom)
  deriving Repr, Inhabited

structure Place where
  root : String
  path : List Step
  deriving Repr, Inhabited

inductive Rhs where
  | atom (a : Atom)
  | call (c : Call)
  | prop (c : Call)
  | try_ (c : Call)
  | ctor (name : String) (fields : List (String × Atom))
  | tuple (items : List Atom)
  | proj (p : Place)
  | copy (p : Place)
  | move (p : Place)
  /-- a closure: the function the parser lifted its body to, whose first parameters are the
  captures, and the captured names with their conventions (RFC 0121) -/
  | closure (fn : String) (caps : List (Conv × String))
  deriving Repr, Inhabited

inductive Pat where
  | wild
  | lit (l : Lit)
  | bind (name : String)
  | ctor (name : String) (fields : List (String × Pat)) (rest : Bool)
  | tuple (items : List Pat)
  | alt (p q : Pat)
  deriving Repr, Inhabited

structure Param where
  conv : Conv
  name : String
  ty : Ty
  isCap : Bool
  deriving Repr, Inhabited

inductive Stmt where
  | let_ (mutable : Bool) (pat : Pat) (ty : Ty) (rhs : Rhs)
  | assign (place : Place) (rhs : Rhs)
  | if_ (cond : Atom) (thn els : List Stmt)
  | match_ (scrutinee : Atom) (arms : List (Pat × List Stmt))
  | loop (label : String) (body : List Stmt)
  | break_ (label : String) (value : Option Atom)
  | continue_ (label : String)
  | jp (name : String) (params : List (String × Ty)) (body : List Stmt)
  | jump (name : String) (args : List Atom)
  | ret (a : Atom)
  | fail (a : Atom)
  | become (c : Call)
  | par (branches : List (List Stmt))
  | assert (pred : Rhs)
  | unreachable
  | rhs (r : Rhs)
  deriving Repr, Inhabited

abbrev Block := List Stmt

structure Fn where
  name : String
  params : List Param
  /-- the return type -/
  ret : Ty
  /-- the parameters a returned view borrows, `-> T from a, b` (4.5) -/
  from_ : List String := []
  /-- the failure types, `fail A | B`; empty when the function cannot fail -/
  fails : List Ty := []
  requires : List Rhs
  ensures : List Rhs
  body : Block
  /-- has a `decreases` clause (8.4) -/
  decreases : Bool := false
  /-- the expressions of its `example` and `decreases` clauses, which only E403 reads
  (`Fn.mutOk`, #3843) -/
  checks : List Rhs := []
  /-- has an `example` clause or a loop `invariant`; with `requires`/`ensures` these make a module contractual (R940) -/
  contractual : Bool := false
  deriving Repr, Inhabited

/-- A record or a sum variant: its fields in declaration order, and for a variant its sum. -/
structure Shape where
  name : String
  fields : List (String × Ty)
  sum : Option String := none
  deriving Repr, Inhabited

structure Module where
  name : String
  fns : List Fn
  shapes : List Shape
  deriving Repr, Inhabited

/-- The join points a block declares itself. -/
def blockJpNames (b : Block) : List String :=
  b.filterMap fun | .jp k _ _ => some k | _ => none

mutual
/-- The join points a statement jumps to that no block within it declares (`Block.jumpsOut` is
a block's before its own join points are taken out). -/
def Stmt.jumpsOut : Stmt → List String
  | .jump k _ => [k]
  | .if_ _ t e =>
    (Block.jumpsOut t).filter (· ∉ blockJpNames t) ++ (Block.jumpsOut e).filter (· ∉ blockJpNames e)
  | .match_ _ arms => Stmt.jumpsOutArms arms
  | .loop _ b | .jp _ _ b => (Block.jumpsOut b).filter (· ∉ blockJpNames b)
  | .par bs => Stmt.jumpsOutBranches bs
  | _ => []

def Block.jumpsOut : Block → List String
  | [] => []
  | s :: ss => Stmt.jumpsOut s ++ Block.jumpsOut ss

def Stmt.jumpsOutArms : List (Pat × Block) → List String
  | [] => []
  | (_, b) :: rest => (Block.jumpsOut b).filter (· ∉ blockJpNames b) ++ Stmt.jumpsOutArms rest

def Stmt.jumpsOutBranches : List Block → List String
  | [] => []
  | b :: bs => (Block.jumpsOut b).filter (· ∉ blockJpNames b) ++ Stmt.jumpsOutBranches bs
end

/-- A `par` whose branches jump to no join point outside them: `stmtOk` then exports what its
branches bind to the enclosing block, so their bindings are no boundary. -/
def parExports (bs : List Block) : Bool := (Stmt.jumpsOutBranches bs).isEmpty

def tyName (t : String) : Ty := .named t []

/-- A shared view type: `StrView` or `View[T]`. -/
def isViewTy : Ty → Bool
  | .named "StrView" [] | .named "std.View" [_] => true
  | _ => false

/-- A parameter a result may borrow (4.5): a `let` or `inout` parameter of type `Str`, of view
type or a list of views, whose items it lends (#3162). One passed `inout` lends, at the call's end, the caller's variable or what its view borrows
(`next(self: inout) -> View[T] from self`, #3049). -/
def Param.lends (q : Param) : Bool :=
  (q.conv == .let_ || q.conv == .inout) && !q.isCap &&
    (q.ty == tyName "Str" || isViewTy q.ty || q.ty == .named "List" [tyName "StrView"])

/-- A type as one string, `Name` or `Name[a,b]`: the element type a std function on lists
carries in its name (`std.list.at[Option[i64]]`), read back by `Ty.dec`. -/
partial def Ty.enc : Ty → String
  | .named p [] => p
  | .named p as => p ++ "[" ++ ",".intercalate (as.map Ty.enc) ++ "]"

mutual
/-- A type read from the front of `cs`, and what follows it; `n` bounds the depth and width. -/
def Ty.decAux : Nat → List Char → Option (Ty × List Char)
  | 0, _ => none
  | n + 1, cs =>
    let name := cs.takeWhile fun c => c != '[' && c != ',' && c != ']'
    match cs.drop name.length with
    | '[' :: r => do
      let (as, r) ← Ty.decArgs n r
      pure (.named (String.mk name) as, r)
    | r => some (.named (String.mk name) [], r)

/-- Types separated by `,` up to the `]` that closes them. -/
def Ty.decArgs : Nat → List Char → Option (List Ty × List Char)
  | 0, _ => none
  | n + 1, cs => do
    let (t, r) ← Ty.decAux n cs
    match r with
    | ',' :: r => do
      let (ts, r) ← Ty.decArgs n r
      pure (t :: ts, r)
    | ']' :: r => pure ([t], r)
    | _ => none
end

/-- The type `Ty.enc` wrote; a string it did not write is the name of a type without arguments. -/
def Ty.dec (s : String) : Ty :=
  match Ty.decAux (2 * s.length + 2) s.toList with
  | some (t, []) => t
  | _ => tyName s

/-- A function the parser lifted a closure's body to. -/
def isClosureFn (name : String) : Bool := (name.splitOn "%closure").length > 1

mutual
/-- The names a statement binds by `var` with a type `P` holds. -/
def Stmt.varsWhere (P : Ty → Bool) : Stmt → List String
  | .let_ true (.bind x) ty _ => if P ty then [x] else []
  | .if_ _ t e => Block.varsWhere P t ++ Block.varsWhere P e
  | .match_ _ arms => Stmt.varsWhereArms P arms
  | .loop _ b | .jp _ _ b => Block.varsWhere P b
  | .par bs => Stmt.varsWhereBranches P bs
  | _ => []

def Block.varsWhere (P : Ty → Bool) : Block → List String
  | [] => []
  | s :: ss => Stmt.varsWhere P s ++ Block.varsWhere P ss

def Stmt.varsWhereArms (P : Ty → Bool) : List (Pat × Block) → List String
  | [] => []
  | (_, b) :: rest => Block.varsWhere P b ++ Stmt.varsWhereArms P rest

def Stmt.varsWhereBranches (P : Ty → Bool) : List Block → List String
  | [] => []
  | b :: bs => Block.varsWhere P b ++ Stmt.varsWhereBranches P bs
end

/-- The names a block binds by `var` with type `StrView`: the variables an assignment may
re-point. -/
def Block.viewVars (b : Block) : List String := Block.varsWhere (· == tyName "StrView") b

end YanCore
