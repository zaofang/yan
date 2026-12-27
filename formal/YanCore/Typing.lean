import YanCore.Sem

/-! The type system of Yan-K (formal core, phase 1, T1).

`VTy` gives the values of each type. The checker is a function on syntax: `Module.typeOk`. It
works per function against a fixed list `Γ` of the types of the function's variables, and every
binder must agree with `Γ`. The list comes from `gamma`, which the proofs never look at: a wrong
guess makes the checker reject the function, never accept it.

Restrictions beyond 3.5, each a choice of this model:
- a jump goes only to a join point already declared, and a join point's body does not jump to
  a join point of its own block;
- a variable bound in a `par` branch is visible after the `par` only when no branch jumps out;
- `try` needs a callee with one failure type, and contract clauses call nothing that fails;
- a function whose return type is not `Unit` has a `ret`, `fail`, `become` or `unreachable`
  among the top-level statements of its body;
- `become` needs a function of the module (not a closure) with the same parameters and return type;
- a `become` passes the function's own `inout` parameters in place, at the same positions;
- a variable a function binds, or passes `inout`, is not the name of a nullary variant;
- the one capability type is `Io`, the string type is `Str` and the view types are `StrView`,
  a view of a `Str` read as its chars, and the list views `std.View[T]`, read as its items, and
  `std.MutView[T]`, read as a range of its root list, whose items the reader reaches through the
  root (`mv_at`, `mv_set`, `mv_view`); a slice bound is an `Option[i64]`;
- the std `Option[T]` (3.3) is `Some { value: a }`, with `a` of type `T`, or `None`;
- a closure's type is the `Fn` type of its own parameters, result and failure (R1200); its
  captures are not part of it. So a closure that fails is bound or passed only at a `Fn` type
  with that `fail`, and a call through a `Fn` parameter fails only with the parameter's `fail`:
  fail-transparency at a `Fn` type without `fail` (R1173) is not typed;
- a closure with an `inout` capture is passed only `inout` (RFC 0121 D3);
- a tuple type `Tuple(..)` has at least one item, is built from atoms and taken apart only by a
  tuple pattern: a place does not project an item.
- the reader takes `std.list.new`, `std.list.len`, `std.list.append[T](inout xs, sink v)` as a
  statement and an item read `xs[i]` (by a `let` or an assignment, `itemRead`), each a
  std function on lists that takes its arguments by `let` (`listFn`), but for `std.list.mut_view`
  and `mv_set`, which take the root list `inout` and the unique view `inout`; `std.list.get` is not
  modelled. A list view is not a parameter, a result, a capture or a join point parameter.

T2 covers the modules `Module.clean` also passes, which restricts further:
- no parameter, join point parameter, variable passed `inout` or variable a closure argument
  captures by reference is the name of a nullary variant, nor is `out`, and a function names its
  parameters once;
- the law of exclusivity: a call names no variable it writes in another argument
  (`exclusiveArgs`), and names a variable a closure argument captures by reference only once
  among all its arguments (`exclusiveCaps`, RFC 0121 D2, E402);
- a closure that captures by reference is passed on only in a call of a function of the module,
  to a parameter the callee keeps (`Fn.keeps`): no part of the callee binds, assigns, passes
  `inout`, captures by reference or `become`s it, so the closure the callee calls is the one
  passed, with the caller's variables as its captures;
- a call through a closure variable and a `become` pass no closure that captures by reference,
  and a call through a variable does not pass that variable `inout`;
- a `become` passes the function's own `inout` parameters in place;
- views within a frame (4.5): a view `let` binds a name other than its source, and neither is
  `out` or a nullary variant; once a view is made, no later statement, join point of its block or
  `ensures` clause binds, assigns, passes `inout`, captures by reference or `become`s the view
  (`Block.clean`, `Block.jpsKeep` on `vkeys`); its source is kept the same way only while the
  view, or a view made from it, is still to be read by a later statement, a join point of an
  enclosing block or an `ensures` clause, and may be written after that last read
  (`Block.vsrcOk`, `Block.vkeeps`, #3074); no loop or `par` body makes a view, a join point body
  makes only views it binds and keeps their sources to its end (`Block.jpOk`, #3806 item 6), and no
  view is a parameter but an `inout` one of type `StrView`, which a call passes by copy and the
  function keeps but for re-pointing it (`Fn.viewsClean`, `Param.viewIn`, #3134). A `let` or `var` of type `StrView` of a variable is a
  view `let` of that variable (`Rhs.copySrcs`): the copy shares the view's entry (#3134). A
  variable that may hold a view (`Prog.mv`), reassigned whole to a view of a variable, meets the
  checks of a view `let` (`vassignOk`); the reference semantics then records its new entry in place
  of the old (`Ref.repoint`), so its old source is kept only until that assignment and its new one
  from there (`Stmt.noWriteK`, #3562 step 4b). It may view itself, as a slice of itself does: it then
  keeps its source, or its lack of one (#3701 item 3). Any other assignment to it writes it. A `match`
  arm that binds the whole of the variable it matches to one name, or items of it by a tuple
  pattern, or the value of `Some`, runs as a view `let` of that variable by the arm's pattern and
  then its body (`Prog.armB`), so the binder shares the view's entry (step 4c, #3806 item 2).
  `YanCore.Ref` reads any other copy of a view (a join point parameter, a part of a tuple, an
  `Option` built or taken apart otherwise, a record or another sum) as the string it held, which
  is what a borrow reads while E402
  (`Fn.borrowErrors`, which follows a `jump`'s arguments into the join point's body) holds; a
  function where it fails or that makes a copy it does not follow (`Fn.copiesView`, step 4d) keeps the rule that kept the source for the rest of its
  block, `Fn.cleanStrict` (#3133). Every
  module `Module.cleanStrict` passes passes this one (`Module.clean_of_strict`). A loop body runs
  again with the views it made: one it binds loses its entry at the back edge (#3035), and it
  re-points any other only where it keeps the source (`Block.loopOk`); a body that runs once
  (`Block.once`) never reaches the back edge and needs neither (`Block.loopOkL`, #3134);
- views passed in a call (4.5): a function keeps (`Fn.keeps`) each `let` parameter of type
  `StrView`, and each `let` parameter of type `Str` its `from` clause names, so a view a direct
  call passes it stays in sync with its source while the callee runs (`Fn.borrows`,
  `Fn.viewsClean`); a `let` parameter of type `StrView` may also be passed on through a
  `become`, which leaves its entry (`Call.becLets`, #3134);
- views returned `from` a parameter (4.5): a `let` of a direct call of a function of the module
  that returns a view counts as a view of each variable the call passes in the callee's `from`
  positions (`Rhs.viewSrcs`, as `Fn.viewSrcs` reads such a call), so the rules for views within a
  frame keep those variables unwritten while the view is in use, and keep such a `let` out of a
  loop, join point or `par` body.

`YanCore.Safety` proves T1: a run of a well-typed module ends normally, fails or panics. -/

namespace YanCore

/-- What the types of values depend on: the shapes of records and variants, and the functions,
whose parameters give a closure's captures their types. -/
structure Shapes where
  map : Std.HashMap String Shape
  fns : Std.HashMap String Fn

instance : GetElem? Shapes String Shape (fun S x => x ∈ S.map) where
  getElem S x h := S.map[x]'h
  getElem? S x := S.map[x]?
  getElem! S x := S.map[x]!

@[simp] theorem Shapes.getElem?_map (S : Shapes) (x : String) : S[x]? = S.map[x]? := rfl

def Shapes.ofModule (m : Module) : Shapes :=
  { map := m.shapes.foldl (fun h s => h.insert s.name s) {}, fns := (Prog.ofModule m).fns }

/-- An `Option [a]` type. -/
def Ty.isOption : Ty → Bool
  | .named "Option" [_] => true
  | _ => false

def isCapTy (t : String) : Bool := t == "Io"

/-- Type names that are not records or sums. -/
def builtinTy (t : String) : Bool :=
  (intRange t).isSome || t == "f64" || t == "bool" || t == "Str" || t == "StrView" || t == "Unit" || t == "Result" ||
    isCapTy t

/-- A record or variant with no fields: its bare name is a value, not a variable. -/
def nullary (S : Shapes) (x : String) : Bool :=
  match S[x]? with
  | some sh => sh.fields.isEmpty
  | none => false

mutual

/-- `v` is a value of type `t`. A record's type is its name; a variant's is its sum's. -/
inductive VTy (S : Shapes) : Value → Ty → Prop
  | int : (intRange t).isSome → VTy S (.int n) (tyName t)
  | float : VTy S (.float x) (tyName "f64")
  | bool : VTy S (.bool b) (tyName "bool")
  | str : VTy S (.str s) (tyName "Str")
  /-- a view of a `Str` is its chars (4.5) -/
  | strView : VTy S (.str s) (tyName "StrView")
  | unit : VTy S .unit (tyName "Unit")
  | cap : isCapTy t → VTy S (.cap c) (tyName t)
  | data : S[n]? = some sh → builtinTy (sh.sum.getD n) = false → FTy S fs sh.fields →
      VTy S (.data n fs) (tyName (sh.sum.getD n))
  | ok : VTy S v a → VTy S (.data "Ok" [("value", v)]) (.named "Result" [a, e])
  | err : VTy S v e → VTy S (.data "Err" [("error", v)]) (.named "Result" [a, e])
  /-- the std `Option` (3.3): `Some` of a value of its argument, or `None` -/
  | some : VTy S v t → VTy S (.data "Some" [("value", v)]) (.named "Option" [t])
  | none : VTy S (.data "None" []) (.named "Option" [t])
  /-- a tuple of at least one item, each of its type -/
  | tuple : LTy S vs (t :: ts) → VTy S (.tuple vs) (.named "Tuple" (t :: ts))
  /-- A closure of `g`: its captures have the types of `g`'s first parameters, and its type is
  the function type of the rest. -/
  | clos : S.fns[g]? = some f → LTy S cv ((f.params.take cv.length).map (·.ty)) →
      VTy S (.clos g cv) (.fn ((f.params.drop cv.length).map fun q => (q.conv, q.ty)) f.ret f.fails)
  /-- a list, each item of its element type -/
  | list : ETy S vs t → VTy S (.list vs) (.named "List" [t])
  /-- a shared view of a list is its items (4.5) -/
  | view : ETy S vs t → VTy S (.list vs) (.named "std.View" [t])
  /-- a unique view of a list is the range of its source it covers (`mutViewOf`, 4.5) -/
  | mutView : VTy S (.data "std.MutView" [("lo", .int a), ("len", .int b)]) (.named "std.MutView" [t])

/-- Fields, in declaration order, each of its declared type. -/
inductive FTy (S : Shapes) : List (String × Value) → List (String × Ty) → Prop
  | nil : FTy S [] []
  | cons : VTy S v t → FTy S fs ts → FTy S ((f, v) :: fs) ((f, t) :: ts)

/-- Values, each of its type. -/
inductive LTy (S : Shapes) : List Value → List Ty → Prop
  | nil : LTy S [] []
  | cons : VTy S v t → LTy S vs ts → LTy S (v :: vs) (t :: ts)

/-- Values, each of the one type `t`: the items of a list. -/
inductive ETy (S : Shapes) : List Value → Ty → Prop
  | nil : ETy S [] t
  | cons : VTy S v t → ETy S vs t → ETy S (v :: vs) t

end

theorem fnParams_map : ∀ ps : List (Conv × Ty), Ty.fnParams? (ps.map fun (k, t) => .named k.kw [t]) = some ps
  | [] => rfl
  | (k, t) :: ps => by
    simp only [List.map_cons, Ty.fnParams?]
    rw [fnParams_map ps]
    cases k <;> rfl

theorem fnSig_fn (ps : List (Conv × Ty)) (r : Ty) (fs : List Ty) : Ty.fnSig? (.fn ps r fs) = some (ps, r, fs) := by
  simp [Ty.fn, Ty.fnSig?, fnParams_map]

/-- Argument and result types of a std function on string views (4.5). A slice bound is an
`Option[i64]`. -/
def strSig (name : String) : List Ty × Ty :=
  if name == "std.str_slices.char_count" then ([tyName "StrView"], tyName "i64")
  else if name == "std.str_slices.slice_clamped" then
    ([tyName "StrView", .named "Option" [tyName "i64"], .named "Option" [tyName "i64"]], tyName "StrView")
  else if name == "std.text.view" then ([tyName "Str"], tyName "StrView")
  else ([tyName "StrView"], tyName "Str")

/-- Argument and result types of a std function on lists of `t` (`listFn`). -/
def listSig (op : String) (t : Ty) : Option (List Ty × Ty) :=
  if op == "new" then some ([], .named "List" [t])
  else if op == "append" then some ([.named "List" [t], t], .named "List" [t])
  else if op == "at" then some ([.named "List" [t], tyName "i64"], t)
  else if op == "len" then some ([.named "List" [t]], tyName "i64")
  else if op == "view" then some ([.named "List" [t]], .named "std.View" [t])
  else if op == "v_len" then some ([.named "std.View" [t]], tyName "i64")
  else if op == "v_at" then some ([.named "std.View" [t], tyName "i64"], t)
  else if op == "v_slice" then
    some ([.named "std.View" [t], .named "Option" [tyName "i64"], .named "Option" [tyName "i64"]], .named "std.View" [t])
  else if op == "mut_view" then some ([.named "List" [t]], .named "std.MutView" [t])
  else if op == "mv_len" then some ([.named "std.MutView" [t]], tyName "i64")
  else if op == "mv_slice" then
    some ([.named "std.MutView" [t], .named "Option" [tyName "i64"], .named "Option" [tyName "i64"]], .named "std.MutView" [t])
  else if op == "mv_at" then some ([.named "List" [t], .named "std.MutView" [t], tyName "i64"], t)
  else if op == "mv_set" then some ([.named "List" [t], .named "std.MutView" [t], tyName "i64", t], .named "List" [t])
  else if op == "mv_view" then some ([.named "List" [t], .named "std.MutView" [t]], .named "std.View" [t])
  else if op == "v_exact" then some ([.named "std.View" [t], tyName "i64", tyName "i64"], .named "std.View" [t])
  else if op == "v_bisl" then some ([.named "std.View" [t], tyName "i64"], tyName "i64")
  else if op == "v_bisr" then some ([.named "std.View" [t], tyName "i64"], tyName "i64")
  else if op == "v_count" then some ([.named "std.View" [t], tyName "i64"], tyName "i64")
  else if op == "v_has" then some ([.named "std.View" [t], tyName "i64"], tyName "bool")
  else none

/-- Argument and result types of an intrinsic. It follows `intrinsic` case by case;
`exclusive_check` has none. -/
def intrinsicSig (name : String) : Option (List Ty × Ty) :=
  if name == "exclusive_check" then none
  else if name == "not_bool" then some ([tyName "bool"], tyName "bool")
  else if strName name then some (strSig name) else
  match listOp? name with
  | some (op, e) => listSig op (Ty.dec e)
  | none =>
  match name.splitOn "_" |>.reverse with
  | [] => none
  | ty :: rest =>
    let op := "_".intercalate rest.reverse
    let t := tyName ty
    if (intRange ty).isSome then
      if op ∈ ["add_checked", "sub_checked", "mul_checked", "floordiv", "mod"] then some ([t, t], t)
      else if op == "div" then some ([t, t], tyName "f64")
      else if op ∈ ["eq", "ne", "lt", "le", "gt", "ge"] then some ([t, t], tyName "bool")
      else none
    else if ty == "f64" then
      if op ∈ ["add", "sub", "mul", "div"] then some ([t, t], t)
      else if op ∈ ["eq", "ne", "lt", "le", "gt", "ge"] then some ([t, t], tyName "bool")
      else none
    else if ty == "bool" then
      if op ∈ ["and", "or", "eq", "ne"] then some ([t, t], t) else none
    else none

/-- A block's join points that are declared so far, with the scope at the declaration and the
parameter types. `rt` is the list the interpreter looks a jump up in. -/
structure Frame where
  rt : List (String × (List String × Block))
  decl : List (String × (List String × List Ty)) := []

/-- What the checker knows inside a function body. -/
structure Ctx where
  p : Prog
  S : Shapes
  Γ : List (String × Ty)
  ret : Ty
  sig : List (Conv × Ty)
  fails : List Ty
  labels : List String := []
  jps : List Frame := []
  /-- The function's `inout` parameters, by position. -/
  inouts : List (Option String) := []

/-- The join point a jump to `k` reaches: the first enclosing block that has one named `k`. -/
def resolve (k : String) : List Frame → Option (List String × List Ty)
  | [] => none
  | fr :: rest => if (fr.rt.lookup k).isSome then fr.decl.lookup k else resolve k rest

def isIntTy : Ty → Bool
  | .named t [] => (intRange t).isSome
  | _ => false

def terminal : Stmt → Bool
  | .ret _ | .fail _ | .become _ | .unreachable => true
  | _ => false

/-- The variable an argument names, if any. -/
def Arg.var? : Arg → Option String
  | .val _ (.var x) | .cap x => some x
  | _ => none

/-- The variable an `inout` argument writes back. -/
def Arg.inoutVar? : Arg → Option String
  | .val .inout (.var x) => some x
  | _ => none

/-- An argument passed with the convention its parameter declares. A closure that captures by
reference is passed `inout`, so that the write-back carries its captures home (RFC 0121). -/
def Arg.convOk : Arg → Param → Bool
  | .val k _, q => k == q.conv
  | .cap _, _ => true
  | .clos _ caps, q => q.conv == .inout || caps.all (·.1 != .inout)

/-- `Arg.convOk` against a parameter of a function type. -/
def Arg.convIs : Arg → Conv → Bool
  | .val k _, k' => k == k'
  | .cap _, _ => true
  | .clos _ caps, k => k == .inout || caps.all (·.1 != .inout)

/-- The law of exclusivity (4.3) for a call, whose `inout` arguments in Yan-K are whole
variables: no variable passed `inout` is named by any other argument. -/
def exclusiveArgs (args : List Arg) : Bool :=
  let ins := args.filterMap Arg.inoutVar?
  decide ins.Nodup && args.all fun a => a.inoutVar?.isSome || a.var?.all (· ∉ ins)

namespace Ctx

variable (c : Ctx)

/-- A binder of `x` at `t`: `Γ` agrees, and `x` is not a nullary shape. -/
def binder (x : String) (t : Ty) : Bool := c.Γ.lookup x == some t && !nullary c.S x

def atomTy (sc : List String) : Atom → Option Ty
  | .var x =>
    if x ∈ sc then c.Γ.lookup x else
    match c.S[x]? with
    | some sh => if sh.fields.isEmpty && !builtinTy (sh.sum.getD x) then some (tyName (sh.sum.getD x)) else none
    | none => none
  | .lit (.int _) => some (tyName "i64")
  | .lit (.float _) => some (tyName "f64")
  | .lit (.bool _) => some (tyName "bool")
  | .lit (.str _) => some (tyName "Str")
  | .lit .unit => some (tyName "Unit")

/-- An integer literal has every integer type, and the variant `None`, when it is a nullary
variant the module has, every `Option` type. -/
def atomOk (sc : List String) (a : Atom) (t : Ty) : Bool :=
  match a with
  | .lit (.int _) => isIntTy t
  | .var x => c.atomTy sc (.var x) == some t || (x == "None" && !decide (x ∈ sc) && nullary c.S x && t.isOption)
  | a => c.atomTy sc a == some t

def atomsOk (sc : List String) : List Atom → List Ty → Bool
  | [], [] => true
  | a :: as, t :: ts => c.atomOk sc a t && atomsOk sc as ts
  | _, _ => false

/-- Captures named in scope, each with the convention and type of its parameter. -/
def capsOk (sc : List String) : List (Conv × String) → List Param → Bool
  | [], [] => true
  | (k, x) :: cs, q :: qs => k == q.conv && decide (x ∈ sc) && c.Γ.lookup x == some q.ty && capsOk sc cs qs
  | _, _ => false

/-- The type of a closure of `g` with these captures: the function type of `g`'s parameters
after the captures (RFC 0121). -/
def closTy (sc : List String) (g : String) (caps : List (Conv × String)) : Option Ty :=
  match c.p.fns[g]? with
  | some f =>
    if c.capsOk sc caps (f.params.take caps.length) then
      some (.fn ((f.params.drop caps.length).map fun q => (q.conv, q.ty)) f.ret f.fails)
    else none
  | none => none

/-- An `inout` argument is a variable in scope, so the call can write it back. -/
def argOk (sc : List String) : Arg → Ty → Bool
  | .val .inout (.var x), t | .cap x, t => decide (x ∈ sc) && c.Γ.lookup x == some t
  | .val _ a, t => c.atomOk sc a t
  | .clos g caps, t => c.closTy sc g caps == some t

def argsOk (sc : List String) : List Arg → List Ty → Bool
  | [], [] => true
  | a :: as, t :: ts => c.argOk sc a t && argsOk sc as ts
  | _, _ => false

/-- A callee that is a function of the program, not a built-in. -/
def userFn (name : String) : Option Fn :=
  if name == "std.io.print" || name == "exclusive_check" || (intrinsicSig name).isSome then none
  else c.p.fns[name]?

/-- A call's result type and the failure types it can raise. -/
def callSig (sc : List String) (cl : Call) : Option (Ty × List Ty) :=
  if cl.viaVar then
    match (if cl.callee ∈ sc then c.Γ.lookup cl.callee else none).bind Ty.fnSig? with
    | some (ps, r, fs) =>
      if c.argsOk sc cl.args (ps.map (·.2)) && (cl.args.zip ps).all (fun (a, k, _) => a.convIs k)
          && exclusiveArgs cl.args && cl.args.all (·.var? != some cl.callee) then some (r, fs)
      else none
    | none => none
  else
  if cl.callee == "std.io.print" then
    if c.argsOk sc cl.args [tyName "Io", tyName "Str"] then some (tyName "Unit", []) else none
  else
  match intrinsicSig cl.callee with
  | some (ts, r) => if c.argsOk sc cl.args ts then some (r, []) else none
  | none =>
    match c.userFn cl.callee with
    | some g =>
      if c.argsOk sc cl.args (g.params.map (·.ty)) && (cl.args.zip g.params).all (fun (a, q) => a.convOk q)
          && exclusiveArgs cl.args then some (g.ret, g.fails) else none
    | none => none

def fieldsOk (sc : List String) : List (String × Atom) → List (String × Ty) → Bool
  | [], [] => true
  | (f, a) :: fs, (g, t) :: ts => f == g && c.atomOk sc a t && fieldsOk sc fs ts
  | _, _ => false

def stepTy : Ty → Step → Option Ty
  | .named n [], .field f =>
    match c.S[n]? with
    | some sh => if sh.sum.isNone && !builtinTy n then sh.fields.lookup f else none
    | none => none
  | _, _ => none

def pathTy : Ty → List Step → Option Ty
  | t, [] => some t
  | t, s :: rest => (c.stepTy t s).bind (pathTy · rest)

def placeTy (sc : List String) (pl : Place) : Option Ty :=
  if pl.root ∈ sc then (c.Γ.lookup pl.root).bind (c.pathTy · pl.path) else none

def rhsTy (sc : List String) : Rhs → Option Ty
  | .atom a => c.atomTy sc a
  | .call cl | .prop cl =>
    match c.callSig sc cl with
    | some (t, fs) => if fs.all (· ∈ c.fails) then some t else none
    | none => none
  | .try_ cl =>
    match c.callSig sc cl with
    | some (t, [e]) => some (.named "Result" [t, e])
    | _ => none
  | .ctor n fs =>
    match c.S[n]? with
    | some sh =>
      if !builtinTy (sh.sum.getD n) && c.fieldsOk sc fs sh.fields then some (tyName (sh.sum.getD n))
      else none
    | none => none
  | .tuple _ => none
  | .proj pl | .copy pl | .move pl => c.placeTy sc pl
  | .closure g caps => c.closTy sc g caps

/-- `Some { value: a }` at a std `Option` type. -/
def someOk (sc : List String) (n : String) (fs : List (String × Atom)) (t : Ty) : Bool :=
  match fs, t with
  | [(f, a)], .named o [u] => n == "Some" && f == "value" && o == "Option" && c.atomOk sc a u
  | _, _ => false

def rhsOk (sc : List String) (r : Rhs) (t : Ty) : Bool :=
  match r with
  | .atom a => c.atomOk sc a t
  | .tuple xs =>
    match t with
    | .named "Tuple" (u :: us) => c.atomsOk sc xs (u :: us)
    | _ => false
  | .ctor n fs => c.rhsTy sc (.ctor n fs) == some t || c.someOk sc n fs t
  | r => c.rhsTy sc r == some t

/-- The fields a pattern for constructor `n` sees in a value of type `t`. -/
def ctorFields (t : Ty) (n : String) : Option (List (String × Ty)) :=
  match t with
  | .named "Result" [a, e] =>
    if n == "Ok" then some [("value", a)] else if n == "Err" then some [("error", e)] else none
  | .named "Option" [a] => if n == "Some" then some [("value", a)] else if n == "None" then some [] else none
  | .named tn [] =>
    match c.S[n]? with
    | some sh => if sh.sum.getD n == tn && !builtinTy tn then some sh.fields else none
    | none => none
  | _ => none

mutual
/-- The variables a pattern binds when it matches a value of type `t`. -/
def patOk : Pat → Ty → Option (List String)
  | .wild, _ | .lit _, _ => some []
  | .bind x, t => if nullary c.S x then some [] else if c.binder x t then some [x] else none
  | .ctor n fs _, t => (c.ctorFields t n).bind (patFields fs)
  | .tuple qs, .named "Tuple" (u :: us) => patItems qs (u :: us)
  | .tuple _, _ => none
  | .alt a b, t =>
    match patOk a t, patOk b t with
    | some xs, some ys => if xs.all (· ∈ ys) && ys.all (· ∈ xs) then some xs else none
    | _, _ => none

def patFields : List (String × Pat) → List (String × Ty) → Option (List String)
  | [], _ => some []
  | (f, q) :: rest, fts =>
    match fts.lookup f with
    | some t =>
      match patOk q t, patFields rest fts with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none
    | none => none

def patItems : List Pat → List Ty → Option (List String)
  | [], [] => some []
  | q :: qs, t :: ts =>
    match patOk q t, patItems qs ts with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none
  | _, _ => none
end

end Ctx

/-- Enter a block: its join points become the first frame. -/
def Ctx.push (c : Ctx) (b : Block) : Ctx := { c with jps := { rt := blockJps b } :: c.jps }

mutual

/-- The scope after the statement, or `none` if it is ill-typed. Join points are `seqOk`'s. -/
def stmtOk (c : Ctx) (sc : List String) : Stmt → Option (List String)
  | .let_ _ pat t r => if c.rhsOk sc r t then (c.patOk pat t).map (sc ++ ·) else none
  | .assign pl r =>
    match c.placeTy sc pl with
    | some t => if c.rhsOk sc r t then some sc else none
    | none => none
  | .if_ a t e =>
    if c.atomOk sc a (tyName "bool") && (seqOk (c.push t) sc t).isSome && (seqOk (c.push e) sc e).isSome
    then some sc else none
  | .match_ a arms =>
    match c.atomTy sc a with
    | some t => if armsOk c sc t arms then some sc else none
    | none => none
  | .loop l b =>
    if (seqOk ({ c with labels := l :: c.labels }.push b) sc b).isSome then some sc else none
  | .break_ l _ | .continue_ l => if l ∈ c.labels then some sc else none
  | .jp .. => none
  | .jump k as =>
    match resolve k c.jps with
    | some (dk, ts) => if dk.all (· ∈ sc) && c.atomsOk sc as ts then some sc else none
    | none => none
  | .ret a => if c.atomOk sc a c.ret then some sc else none
  | .fail a => if c.fails.any (c.atomOk sc a) then some sc else none
  | .become cl =>
    match c.userFn cl.callee with
    | some g =>
      if !cl.viaVar && g.params.map (fun q => (q.conv, q.ty)) == c.sig && g.ret == c.ret && g.fails.all (· ∈ c.fails)
        && c.argsOk sc cl.args (g.params.map (·.ty)) && (cl.args.zip g.params).all (fun (a, q) => a.convOk q)
        && cl.args.map Arg.inoutVar? == c.inouts then some sc
      else none
    | none => none
  | .par bs =>
    match parOk { c with jps := [] } sc bs with
    | some xs => some (sc ++ xs)
    | none => if (parOk c sc bs).isSome then some sc else none
  | .assert r => if c.rhsOk sc r (tyName "bool") then some sc else none
  | .unreachable => some sc
  | .rhs r => if (c.rhsTy sc r).isSome then some sc else none

/-- The first frame of `c.jps` is the block's. Its join point names are distinct. A join
point's body may not jump to its own block, so it is checked with that frame's declarations
cleared. -/
def seqOk (c : Ctx) (sc : List String) : List Stmt → Option (List String)
  | [] => some sc
  | .jp k ps body :: ss =>
    match c.jps with
    | fr :: rest =>
      let ns := ps.map (·.1)
      if fr.rt.countP (·.1 == k) == 1 && ps.all (fun (x, t) => c.binder x t) &&
        (seqOk ({ c with jps := { fr with decl := [] } :: rest }.push body) (sc ++ ns) body).isSome then
        seqOk { c with jps := { fr with decl := (k, (sc, ps.map (·.2))) :: fr.decl } :: rest } sc ss
      else none
    | [] => none
  | s :: ss =>
    match stmtOk c sc s with
    | some sc' => seqOk c sc' ss
    | none => none

def armsOk (c : Ctx) (sc : List String) (t : Ty) : List (Pat × Block) → Bool
  | [] => true
  | (q, b) :: arms =>
    match c.patOk q t with
    | some xs => (seqOk (c.push b) (sc ++ xs) b).isSome && armsOk c sc t arms
    | none => false

/-- Every branch checks from `sc`; the result is what they bind. -/
def parOk (c : Ctx) (sc : List String) : List Block → Option (List String)
  | [] => some []
  | b :: bs =>
    match seqOk (c.push b) sc b, parOk c sc bs with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

end

def blockOk (c : Ctx) (sc : List String) (b : Block) : Option (List String) := seqOk (c.push b) sc b

def Fn.ctx (p : Prog) (S : Shapes) (Γ : List (String × Ty)) (f : Fn) : Ctx :=
  { p, S, Γ, ret := f.ret, sig := f.params.map (fun q => (q.conv, q.ty)), fails := f.fails,
    inouts := f.params.map fun q => if q.conv == .inout then some q.name else none }

/-- `f` is well typed with its variables at `Γ`. `out` is the result in `ensures`. -/
def fnOk (p : Prog) (S : Shapes) (Γ : List (String × Ty)) (f : Fn) : Bool :=
  let c := Fn.ctx p S Γ f
  let ps := f.params.map (·.name)
  f.params.all (fun q => c.binder q.name q.ty) && c.binder "out" f.ret &&
  f.requires.all (fun r => { c with fails := [] }.rhsOk ps r (tyName "bool")) &&
  f.ensures.all (fun r => { c with fails := [] }.rhsOk (ps ++ ["out"]) r (tyName "bool")) &&
  (blockOk c ps f.body).isSome &&
  (f.ret == tyName "Unit" || f.body.any terminal)

/-! `gamma` guesses `Γ` from the binders in order. Nothing depends on it being right. -/

partial def patBinders (S : Shapes) : Pat → Ty → List (String × Ty)
  | .bind x, t => if nullary S x then [] else [(x, t)]
  | .ctor n fs _, t =>
    let fts : List (String × Ty) := match t with
      | .named "Result" [a, e] => [("Ok.value", a), ("Err.error", e)]
      | .named "Option" [a] => [("value", a)]
      | _ => match S[n]? with | some sh => sh.fields | none => []
    let key := fun (f : String) => if n == "Ok" || n == "Err" then n ++ "." ++ f else f
    fs.flatMap fun (f, q) =>
      match fts.lookup (key f) with | some t => patBinders S q t | none => []
  | .tuple qs, .named "Tuple" ts => (qs.zip ts).flatMap fun (q, t) => patBinders S q t
  | .alt a _, t => patBinders S a t
  | _, _ => []

partial def gammaBlock (S : Shapes) (Γ : List (String × Ty)) : Block → List (String × Ty)
  | [] => Γ
  | s :: ss => gammaBlock S (stmt Γ s) ss
where
  stmt (Γ : List (String × Ty)) : Stmt → List (String × Ty)
    | .let_ _ pat t _ => Γ ++ patBinders S pat t
    | .if_ _ t e => gammaBlock S (gammaBlock S Γ t) e
    | .match_ a arms =>
      let t := match a with
        | .var x => (Γ.lookup x).getD (match S[x]? with | some sh => tyName (sh.sum.getD x) | none => tyName "")
        | _ => tyName "i64"
      arms.foldl (fun g (q, b) => gammaBlock S (g ++ patBinders S q t) b) Γ
    | .loop _ b => gammaBlock S Γ b
    | .jp _ ps b => gammaBlock S (Γ ++ ps) b
    | .par bs => bs.foldl (gammaBlock S) Γ
    | _ => Γ

def gamma (S : Shapes) (f : Fn) : List (String × Ty) :=
  gammaBlock S (f.params.map (fun q => (q.name, q.ty)) ++ [("out", f.ret)]) f.body

/-! Names the reference semantics (`YanCore.Ref`) gives a location: a variable a frame binds or an
`inout` argument writes is not a nullary variant, whose bare name is a value. -/

def Prog.nul (p : Prog) (x : String) : Bool := p.shapes[x]? == some []

/-- An argument `YanCore.Ref` passes as `YanCore.Sem` does, at any call: a variable it writes is
not a nullary variant, and a closure passed on captures by copy only. -/
def Arg.clean (p : Prog) : Arg → Bool
  | .val .inout (.var x) | .cap x => !p.nul x
  | .clos _ caps => caps.all (·.1 != .inout)
  | _ => true

/-- The variables a closure passed on captures by reference. -/
def Arg.refCaps : Arg → List String
  | .clos _ caps => caps.filterMap fun c => if c.1 == .inout then some c.2 else none
  | _ => []

/-- An argument of a call to a function of the module: as `Arg.clean`, but a closure passed on
may capture by reference, a variable that is not a nullary variant. `YanCore.Ref` passes the
captured variables' locations with it (RFC 0121 D3). -/
def Arg.cleanRef (p : Prog) : Arg → Bool
  | .clos _ caps => caps.all fun c => c.1 != .inout || !p.nul c.2
  | a => a.clean p

/-- The variables an argument names: its variable, or a closure's captures. -/
def Arg.names : Arg → List String
  | .clos _ caps => caps.map (·.2)
  | a => a.var?.toList

/-- The variables an argument writes: an `inout` variable, or a by-reference capture. -/
def Arg.writes (a : Arg) : List String := a.inoutVar?.toList ++ a.refCaps

/-- The law of exclusivity (4.3) for by-reference captures (RFC 0121 D2, E402): a variable a
closure passed on captures by reference is named once among all the call's arguments. With
`exclusiveArgs`, no variable a call writes is named by another argument. -/
def exclusiveCaps (args : List Arg) : Bool :=
  (args.flatMap Arg.refCaps).all fun x => (args.flatMap Arg.names).count x == 1

mutual
/-- The variables a pattern binds. -/
def Pat.names : Pat → List String
  | .bind x => [x]
  | .ctor _ fs _ => Pat.namesFields fs
  | .tuple qs => Pat.namesItems qs
  | .alt a b => Pat.names a ++ Pat.names b
  | _ => []

def Pat.namesFields : List (String × Pat) → List String
  | [] => []
  | (_, q) :: rest => Pat.names q ++ Pat.namesFields rest

def Pat.namesItems : List Pat → List String
  | [] => []
  | q :: qs => Pat.names q ++ Pat.namesItems qs
end

mutual
/-- The variables a statement binds, with the type it gives each where it gives one. -/
def Stmt.binds : Stmt → List (String × Option Ty)
  | .let_ _ (.bind x) ty _ => [(x, some ty)]
  | .let_ _ pat _ _ => (Pat.names pat).map (·, none)
  | .if_ _ t e => Block.binds t ++ Block.binds e
  | .match_ _ arms => Stmt.bindsArms arms
  | .loop _ b => Block.binds b
  | .jp _ ps b => ps.map (fun q => (q.1, some q.2)) ++ Block.binds b
  | .par bs => Stmt.bindsBranches bs
  | _ => []

def Block.binds : Block → List (String × Option Ty)
  | [] => []
  | s :: ss => Stmt.binds s ++ Block.binds ss

def Stmt.bindsArms : List (Pat × Block) → List (String × Option Ty)
  | [] => []
  | (q, b) :: rest => (Pat.names q).map (·, none) ++ Block.binds b ++ Stmt.bindsArms rest

def Stmt.bindsBranches : List Block → List (String × Option Ty)
  | [] => []
  | b :: bs => Block.binds b ++ Stmt.bindsBranches bs
end

/-- A name with every frame prefix, a NUL, a run of `a`s and a NUL (`YanCore.Ref.key`), taken
off: the name a location carries. -/
def unkeyData : List Char → List Char
  | '\x00' :: cs =>
    match h : cs.dropWhile (· == 'a') with
    | '\x00' :: xs =>
      have : xs.length < cs.length + 1 := by
        have := (List.dropWhile_suffix (p := (· == 'a')) (l := cs)).length_le
        rw [h] at this; simp at this; omega
      unkeyData xs
    | _ => '\x00' :: cs
  | cs => cs
termination_by cs => cs.length

def unkey (z : String) : String := ⟨unkeyData z.data⟩

/-- An `inout` parameter of type `StrView` of a declared function (not a lifted closure). The
reader gives it the function's name (`paramName`, `x%f`), as it does a `var` view. -/
def Fn.viewParam (f : Fn) (q : Param) : Bool :=
  !isClosureFn f.name && q.conv == .inout && q.ty == tyName "StrView"

/-- `x` may hold a view `YanCore.Ref` re-points (4.5): some function of the program binds a
variable of the name `x` carries (`unkey`) by `var` with type `StrView`, or has a parameter of
that name that `Fn.viewParam` marks. The reference semantics re-points the entry of such a
variable when an assignment writes it whole from a view (#3562 step 4b), and a call passes such a
parameter by copy with its argument's entry (#3134); it asks of its location: a location carries
its variable's name. Any other parameter and an immutable `let` are never assigned a view, so they
mark no name. -/
def Prog.mv (p : Prog) (x : String) : Bool :=
  p.fns.fold (fun b _ f => b || (Block.viewVars f.body).any (fun y => unkey y == unkey x) ||
    f.params.any fun q => f.viewParam q && unkey q.name == unkey x) false

/-- An `inout` parameter of view type whose name may hold a view (`Prog.mv`): an assignment in
the frame re-points its entry, so a call that passes it a variable by copy (`YanCore.Ref.copies`)
passes the variable's entry too (#3134). -/
def Param.viewIn (p : Prog) (q : Param) : Bool :=
  q.conv == .inout && q.ty == tyName "StrView" && p.mv q.name

/-- The std `Option` of a view, `Option[StrView]`: `Some { value }` holds the view as its only
item, which `YanCore.Ref` copies in and out with its entry (#3806 item 2). -/
def Ty.optView : Ty := .named "Option" [tyName "StrView"]

/-- The positions `i` of `ts`, from `n`, whose type is `StrView` or `Option[StrView]`. -/
def viewItems : List Ty → Nat → List Nat
  | [], _ => []
  | t :: ts, n => (if t == tyName "StrView" || t == Ty.optView then [n] else []) ++ viewItems ts (n + 1)

/-- The position of the only item of type `StrView` or `Option[StrView]` of a tuple type: a
one-view tuple, whose view `YanCore.Ref` copies in and out with its entry (#3806 items 2, 8). -/
def Ty.viewItem? : Ty → Option Nat
  | .named "Tuple" ts =>
    match viewItems ts 0 with
    | [i] => some i
    | _ => none
  | _ => none

/-- `Some { value: _ }`: the variant and field of the std `Option` that hold its item. -/
def someField (n f : String) : Bool := n == "Some" && f == "value"

/-- The variable `Some { value: y }` holds, for a variant `n` with fields `fs`. -/
def someVar? (n : String) : List (String × Atom) → Option String
  | [(f, .var y)] => if someField n f then some y else none
  | _ => none

/-- The binder of the pattern `Some { value: x }`, for a variant `n` with field patterns `fs`. -/
def someBind? (n : String) : List (String × Pat) → Option String
  | [(f, .bind x)] => if someField n f then some x else none
  | _ => none

/-- The names the items `ps` of a tuple pattern bind at items of type `StrView`, by the item types
`ts`, and the binder of an item `Some { value: x }` of type `Option[StrView]` (#3806 item 8). -/
def bindsTy : List Pat → List Ty → List String
  | .bind x :: ps, t :: ts => (if t == tyName "StrView" then [x] else []) ++ bindsTy ps ts
  | .ctor n fs _ :: ps, t :: ts => (if t == Ty.optView then (someBind? n fs).toList else []) ++ bindsTy ps ts
  | _ :: ps, _ :: ts => bindsTy ps ts
  | _, _ => []

/-- The names a tuple pattern binds at items of type `StrView` of the tuple type `ty`. -/
def Ty.bindsAt (ty : Ty) (ps : List Pat) : List String :=
  match ty with
  | .named "Tuple" ts => bindsTy ps ts
  | _ => []

/-- The views a pattern of type `ty` may copy out of the variable `y` it takes apart, each paired
with `y`: the names a tuple pattern binds at the items of type `StrView`, or as `Some { value: x }`
at those of type `Option[StrView]` (`Ty.bindsAt`), and the
binder of `Some { value: x }` where `ty` is `Option[StrView]` (`Ty.optView`). `YanCore.Ref` copies
`y`'s entry to the first of them that holds `y`'s only string item (#3806 item 2). -/
def Pat.unpackPairs (ty : Ty) : Pat → Rhs → List (String × String)
  | .tuple ps, .atom (.var y) => (ty.bindsAt ps).map (·, y)
  | .ctor n fs _, .atom (.var y) => if ty == Ty.optView then (someBind? n fs).toList.map (·, y) else []
  | _, _ => []

/-- An item of a tuple pattern an arm takes apart (`Prog.armLet`): a binder, `Some { value: x }`
(#3806 item 8), or an item that binds no name. -/
def Pat.armItem : Pat → Bool
  | .bind _ => true
  | .ctor n fs r => (someBind? n fs).isSome || (Pat.names (.ctor n fs r)).isEmpty
  | q => (Pat.names q).isEmpty

/-- The type an arm's `let` gives an item of a tuple pattern (`Pat.armTy`): `StrView` for a binder
and `Option[StrView]` for `Some { value: x }`. -/
def Pat.armItemTy : Pat → Ty
  | .bind _ => tyName "StrView"
  | .ctor n fs _ => if (someBind? n fs).isSome then Ty.optView else tyName "Unit"
  | _ => tyName "Unit"

/-- The patterns of an arm that copies a view (`Prog.armLet`): a binder of the whole, a tuple pattern
of binders, items `Some { value: x }` and items that bind nothing, which binds some name, and
`Some { value: x }`. -/
def Pat.armShape : Pat → Bool
  | .bind _ => true
  | .tuple ps => ps.all Pat.armItem && !(Pat.namesItems ps).isEmpty
  | .ctor n fs _ => (someBind? n fs).isSome
  | _ => false

/-- The type the view `let` an arm runs first (`Prog.armB`) gives its pattern: `StrView` for a
binder of the whole, for a tuple pattern a tuple whose items of type `StrView` are its
binders and of type `Option[StrView]` its items `Some { value: x }` (#3806 item 8), and
`Option[StrView]` for a variant pattern (#3806 item 2). -/
def Pat.armTy : Pat → Ty
  | .tuple ps => .named "Tuple" (ps.map Pat.armItemTy)
  | .ctor .. => Ty.optView
  | _ => tyName "StrView"

/-- A `match` arm that may copy a view: the arm binds the whole of the variable it matches to one
name, takes it apart by a tuple pattern each of whose names is an item of the tuple, or binds the
value of `Some`. The reference semantics runs it as a view `let` of that variable by the arm's
pattern (`Pat.armTy`) followed by the arm's body (`Prog.armB`), so where the variable is a view
the binder shares its entry (4.5, #3134, #3562 step 4c), where it is a one-view tuple the binder
of its view item takes the tuple's entry (`Pat.unpackPairs`, #3806 item 2), and an arm
`Some { value: x }` runs the same way with type `Option[StrView]`, so `x` takes the entry of an
`Option` a view was copied into. A match does not give the matched variable's type, so the arm's
`let` reads every item a tuple pattern binds as a view (`Pat.armTy`): `YanCore.Ref` gives the entry
to the binder that holds the tuple's only string item, and the rules for views within a frame read
each binder as a view of the variable whatever its type. The result is the matched variable. -/
def Prog.armLet (p : Prog) : Atom → Pat → Option String
  | .var y, q => if q.armShape && (Pat.names q).all (!p.nul ·) && !p.nul y then some y else none
  | _, _ => none

/-- The view `let` an arm that copies a view runs first (`Prog.armLet`): of the matched variable
`y`, by the arm's pattern. -/
def armStmt (q : Pat) (y : String) : Stmt := .let_ false q (Pat.armTy q) (.atom (.var y))

/-- The block an arm runs: a view `let` of the matched variable first where the arm copies a view
(`Prog.armLet`). -/
def Prog.armB (p : Prog) (a : Atom) (q : Pat) (b : Block) : Block :=
  match p.armLet a q with
  | some y => armStmt q y :: b
  | none => b

/-- The views an arm's `let` makes (`Prog.armLet`): each name the arm binds, of the matched
variable. -/
def Prog.armPairs (p : Prog) (a : Atom) (q : Pat) : List (String × String) :=
  match p.armLet a q with
  | some y => (Pat.names q).map (·, y)
  | none => []

def Call.noWrite (x : String) (c : Call) : Bool := !(c.args.flatMap Arg.writes).contains x

def Rhs.noWrite (x : String) : Rhs → Bool
  | .call c | .prop c | .try_ c => c.noWrite x
  | _ => true

mutual
/-- No statement writes `x`: binds it, assigns it, passes it `inout`, captures it by reference
in a closure passed on, or `become`s. A call through `x` may change its closure's captures. -/
def Stmt.noWrite (x : String) : Stmt → Bool
  | .let_ _ pat _ r => !(Pat.names pat).contains x && Rhs.noWrite x r
  | .assign pl r => pl.root != x && Rhs.noWrite x r
  | .if_ _ t e => Block.noWrite x t && Block.noWrite x e
  | .match_ _ arms => Stmt.noWriteArms x arms
  | .loop _ b => Block.noWrite x b
  | .jp _ ps b => ps.all (·.1 != x) && Block.noWrite x b
  | .become _ => false
  | .par bs => Stmt.noWriteBranches x bs
  | .assert r | .rhs r => Rhs.noWrite x r
  | _ => true

def Block.noWrite (x : String) : Block → Bool
  | [] => true
  | s :: ss => Stmt.noWrite x s && Block.noWrite x ss

def Stmt.noWriteArms (x : String) : List (Pat × Block) → Bool
  | [] => true
  | (q, b) :: rest => !(Pat.names q).contains x && Block.noWrite x b && Stmt.noWriteArms x rest

def Stmt.noWriteBranches (x : String) : List Block → Bool
  | [] => true
  | b :: bs => Block.noWrite x b && Stmt.noWriteBranches x bs
end

/-- No join point writes `x`: has it as a parameter or writes it in its body. -/
def jpsNoWrite (x : String) (jps : List (String × (List String × Block))) : Bool :=
  jps.all fun j => j.2.1.all (· != x) && Block.noWrite x j.2.2

/-- A `let` parameter of view type: a direct call that passes it a view passes the view's entry
in `YanCore.Ref` (4.5). -/
def Param.viewLet (q : Param) : Bool := q.conv == .let_ && q.ty == tyName "StrView"

/-- The variable a right-hand side makes a view of, where the reference semantics reads that view
as a pointer (4.5): `std.text.view(let y)` or `std.str_slices.slice_clamped(let y, a, b)`. -/
def Rhs.viewSrc? : Rhs → Option String
  | .call c =>
    if !c.viaVar && (c.callee == "std.text.view" || c.callee == "std.str_slices.slice_clamped") then
      match c.args with
      | .val .let_ (.var y) :: _ => some y
      | _ => none
    else none
  | _ => none

/-- A `let` parameter of type `Str` that `f` names in its `from` clause: a view `f` returns may
cover it (4.5). -/
def Fn.strFrom (f : Fn) (q : Param) : Bool :=
  q.conv == .let_ && q.ty == tyName "Str" && f.from_.contains q.name

/-- A parameter a direct call of `f` passes as a view of its argument in `YanCore.Ref` (4.5): a
`let` parameter of view type, or a `let` parameter of type `Str` in the `from` clause. -/
def Fn.borrows (f : Fn) (q : Param) : Bool := q.viewLet || f.strFrom q

/-- The variables a call passes at the positions `f`'s `from` clause names. -/
def Fn.fromVars (f : Fn) (args : List Arg) : List String :=
  (f.params.zip args).filterMap fun (q, a) =>
    if f.from_.contains q.name then
      match a with
      | .val _ (.var y) => some y
      | _ => none
    else none

/-- The variables a right-hand side makes a view of, where the reference semantics reads that
view as a pointer (4.5): the variable of `Rhs.viewSrc?`, or, for a direct call of a function of
the module that returns a view, the variables it passes in the callee's `from` positions, as
`Fn.viewSrcs` (E414) reads such a call. -/
def Rhs.viewSrcs (p : Prog) (r : Rhs) : List String :=
  match r.viewSrc? with
  | some y => [y]
  | none =>
    match r with
    | .call c =>
      if c.viaVar then []
      else
        match p.fns[c.callee]? with
        | some f => if f.ret == tyName "StrView" then f.fromVars c.args else []
        | none => []
    | _ => []

/-- The variables a call passes to `let` parameters of type `Str` in `f`'s `from` clause
(`Fn.strFrom`): `YanCore.Ref` may give such a parameter an entry at the variable itself (`viewOf`). -/
def Fn.strVars (f : Fn) (args : List Arg) : List String :=
  (f.params.zip args).filterMap fun (q, a) =>
    if f.strFrom q then
      match a with
      | .val _ (.var y) => some y
      | _ => none
    else none

/-- The variables of `Rhs.viewSrcs` at which `YanCore.Ref` may make an entry: the variable of a
std function on views (`viewOf`), and those a direct call passes to a `let` parameter of type `Str`
in the callee's `from` clause (`Fn.strVars`). An entry the right-hand side records from any other
variable of `Rhs.viewSrcs` is a copy of that variable's own entry (`viewArgEnt`, #3134). -/
def Rhs.madeSrcs (p : Prog) (r : Rhs) : List String :=
  match r.viewSrc? with
  | some y => [y]
  | none =>
    match r with
    | .call c =>
      if c.viaVar then []
      else
        match p.fns[c.callee]? with
        | some f => if f.ret == tyName "StrView" then f.strVars c.args else []
        | none => []
    | _ => []

/-- The variable a `let` of type `ty` copies whole, where the copy borrows what it copies (4.5,
#3134): a variable, where `ty` is `StrView`; the variable at the view item of a one-view tuple
`ty` built from atoms (`Ty.viewItem?`), which `YanCore.Ref` copies into the tuple with its entry,
and the variable `Some { value: y }` holds where `ty` is `Option[StrView]` (#3806 item 2). -/
def Rhs.copySrcs (ty : Ty) : Rhs → List String
  | .atom (.var y) => if ty == tyName "StrView" then [y] else []
  | .tuple as =>
    match ty.viewItem? with
    | some i =>
      match as[i]? with
      | some (.var y) => [y]
      | _ => []
    | none => []
  | .ctor n fs => if ty == Ty.optView then (someVar? n fs).toList else []
  | _ => []

/-- The variables a `let` makes a view of: those of `Rhs.viewSrcs`, and the variable a view copy
copies (`Rhs.copySrcs`). -/
def Rhs.letSrcs (p : Prog) (ty : Ty) (r : Rhs) : List String :=
  Rhs.viewSrcs p r ++ Rhs.copySrcs ty r

/-- The variables a direct call of `f` passes by copy-in, copy-out (`YanCore.Ref.copies`): one that
may hold a view (`Prog.mv`) passed to an `inout` parameter that may too (`Param.viewIn`). -/
def Call.copyKeys (p : Prog) (f : Fn) (c : Call) : List String :=
  (f.params.zip c.args).filterMap fun
    | (q, .val .inout (.var w)) => if q.viewIn p && p.mv w then some w else none
    | _ => none

/-- The variables whose entries, or which, a direct call of `f` records at its parameters
(`YanCore.Ref.viewBinds`): passed to a `let` parameter of view type, to a `let` parameter of type
`Str` in the `from` clause, or by copy. -/
def Call.entSrcs (p : Prog) (f : Fn) (c : Call) : List String :=
  (f.params.zip c.args).filterMap fun
    | (q, .val _ (.var x)) => if q.viewLet || f.strFrom q || q.viewIn p && p.mv x then some x else none
    | _ => none

/-- A direct call re-points each variable it passes by copy (`Call.copyKeys`): when the call ends,
the variable takes its parameter's final value and an entry the call recorded, or none
(`YanCore.Ref.copyEnd`). So it is a view of each variable the call records an entry of, itself
included (#3134). -/
def Rhs.copyPairs (p : Prog) : Rhs → List (String × String)
  | .call c | .prop c | .try_ c =>
    if c.viaVar then [] else
    match p.fns[c.callee]? with
    | some f => (c.copyKeys p f).flatMap fun w => (c.entSrcs p f).map (w, ·)
    | none => []
  | _ => []

/-- The sources of `Rhs.copyPairs` at which `YanCore.Ref` may make an entry: a variable passed to a
`let` parameter of type `Str` in the callee's `from` clause (`Fn.strVars`), where the call passes
some variable by copy. Every other entry `copyOut` hands back is a copy of the entry of a variable
passed to a `let` parameter of view type or by copy (#3134). -/
def Rhs.copyMade (p : Prog) : Rhs → List String
  | .call c | .prop c | .try_ c =>
    if c.viaVar then [] else
    match p.fns[c.callee]? with
    | some f => (c.copyKeys p f).flatMap fun _ => f.strVars c.args
    | none => []
  | _ => []

/-- `r` passes no argument `inout` to a parameter that may hold a view (`Param.viewIn`), so it
copies nothing (`Rhs.copyPairs`), whatever its variables are named. A contract passes nothing by
copy (`Fn.clean`, #3134). -/
def Rhs.noCopy (p : Prog) : Rhs → Bool
  | .call c | .prop c | .try_ c =>
    c.viaVar || match p.fns[c.callee]? with
      | some f => (f.params.zip c.args).all fun qa => !qa.1.viewIn p || qa.2.inoutVar?.isNone
      | none => true
  | _ => true

/-- The variables a `become` passes `let` to a `let` parameter of view type of the function it
becomes (`Param.viewLet`). `YanCore.Ref` gives that function the value only, in a frame of its own,
with no entry, so the `become` leaves such a variable and its entry as they are (#3134). -/
def Call.becLets (p : Prog) (c : Call) : List String :=
  match p.fns[c.callee]? with
  | some g => (g.params.zip c.args).filterMap fun
      | (q, .val .let_ (.var w)) => if q.viewLet then some w else none
      | _ => none
  | none => []

/-- `r` writes `x` only by a copy it re-points (`Rhs.copyPairs`), if at all. -/
def Rhs.noWriteC (p : Prog) (x : String) (r : Rhs) : Bool :=
  Rhs.noWrite x r || (Rhs.copyPairs p r).any (·.1 == x)

/-- No variable of `ns` is passed by copy or has its entry copied by `r` (`Rhs.copyPairs`): a
statement that binds or writes `ns` after `r` neither writes over a copied view nor leaves one
viewing a variable it then binds (#3134). -/
def Rhs.copyFresh (p : Prog) (ns : List String) (r : Rhs) : Bool :=
  (Rhs.copyPairs p r).all fun xy => !ns.contains xy.1 && !ns.contains xy.2

mutual
/-- No statement writes `x`, but an assignment may write `x` whole where `x` may hold a view
(`Prog.mv`) to a view of a variable: such an assignment re-points the entry of `x` in `YanCore.Ref` (#3562 step 4b), so a
view `x` may be assigned while it has an entry. A loop body makes views only by such assignments
(`Block.loopOk`); a parallel block's branches are read as blocks (#3701 item 2). A `become` writes
every variable but one it passes by copy (`Rhs.copyPairs`) and one it passes `let` to a `let`
parameter of view type (`Call.becLets`): the frame's location of the first takes, as a copy with no
entry, the final value of the parameter in its position when the function it became ends
(`YanCore.Ref.passEnd`), so it drops its entry as a re-point to a copy does, and the second is only
read (#3134). -/
def Stmt.noWriteK (p : Prog) (x : String) : Stmt → Bool
  | .let_ _ pat _ r => !(Pat.names pat).contains x && Rhs.noWriteC p x r
  | .assign pl r => (pl.root != x || (pl.path.isEmpty && p.mv x && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty)) &&
      Rhs.noWriteC p x r
  | .assert r | .rhs r => Rhs.noWriteC p x r
  | .if_ _ t e => Block.noWriteK p x t && Block.noWriteK p x e
  | .match_ _ arms => Stmt.noWriteKArms p x arms
  | .loop _ b => Block.noWriteK p x b
  | .jp _ ps b => ps.all (·.1 != x) && Block.noWriteK p x b
  | .par bs => Stmt.noWriteKBranches p x bs
  | .become c => (Rhs.copyPairs p (.call c)).any (·.1 == x) || (Call.becLets p c).contains x
  | s => Stmt.noWrite x s

def Block.noWriteK (p : Prog) (x : String) : Block → Bool
  | [] => true
  | s :: ss => Stmt.noWriteK p x s && Block.noWriteK p x ss

def Stmt.noWriteKArms (p : Prog) (x : String) : List (Pat × Block) → Bool
  | [] => true
  | (q, b) :: rest => !(Pat.names q).contains x && Block.noWriteK p x b && Stmt.noWriteKArms p x rest

def Stmt.noWriteKBranches (p : Prog) (x : String) : List Block → Bool
  | [] => true
  | b :: bs => Block.noWriteK p x b && Stmt.noWriteKBranches p x bs

end

/-- No join point writes `x`, as `Stmt.noWriteK` reads a write. -/
def jpsNoWriteK (p : Prog) (x : String) (jps : List (String × (List String × Block))) : Bool :=
  jps.all fun j => j.2.1.all (· != x) && Block.noWriteK p x j.2.2

mutual
/-- The views a statement makes, nested blocks included: each view variable with each variable
it views. -/
def Stmt.vlets (p : Prog) : Stmt → List (String × String)
  | .let_ _ pat ty r =>
    (match pat with | .bind x => (Rhs.letSrcs p ty r).map (x, ·) | _ => Pat.unpackPairs ty pat r) ++
      Rhs.copyPairs p r
  | .assign pl r => (if pl.path.isEmpty && p.mv pl.root then (Rhs.letSrcs p (tyName "StrView") r).map (pl.root, ·) else []) ++
      Rhs.copyPairs p r
  | .assert r | .rhs r => Rhs.copyPairs p r
  | .if_ _ t e => Block.vlets p t ++ Block.vlets p e
  | .match_ a arms => Stmt.vletsArms p a arms
  | .loop _ b => Block.vlets p b
  | .jp _ _ b => Block.vlets p b
  | .par bs => Stmt.vletsBranches p bs
  | _ => []

def Block.vlets (p : Prog) : Block → List (String × String)
  | [] => []
  | s :: ss => Stmt.vlets p s ++ Block.vlets p ss

def Stmt.vletsArms (p : Prog) (a : Atom) : List (Pat × Block) → List (String × String)
  | [] => []
  | (q, b) :: rest => p.armPairs a q ++ Block.vlets p b ++ Stmt.vletsArms p a rest

def Stmt.vletsBranches (p : Prog) : List Block → List (String × String)
  | [] => []
  | b :: bs => Block.vlets p b ++ Stmt.vletsBranches p bs
end

mutual
/-- The sources of the views a statement makes (`Stmt.vlets`) at which `YanCore.Ref` may make an
entry (`Rhs.madeSrcs`, `Rhs.copyMade`). A view of any other source only carries a borrow: its new
entry is always a copy of the source's own (a view copy, `letEntry`; an arm binder,
`Prog.armLet`; a variable passed to a `let` parameter of view type or by copy, `viewArgEnt`), so it
points where a view of the source already pointed (#3134). -/
def Stmt.vmade (p : Prog) : Stmt → List String
  | .let_ _ pat _ r => (match pat with | .bind _ => Rhs.madeSrcs p r | _ => []) ++ Rhs.copyMade p r
  | .assign pl r => (if pl.path.isEmpty && p.mv pl.root then Rhs.madeSrcs p r else []) ++ Rhs.copyMade p r
  | .assert r | .rhs r => Rhs.copyMade p r
  | .if_ _ t e => Block.vmade p t ++ Block.vmade p e
  | .match_ _ arms => Stmt.vmadeArms p arms
  | .loop _ b => Block.vmade p b
  | .jp _ _ b => Block.vmade p b
  | .par bs => Stmt.vmadeBranches p bs
  | _ => []

def Block.vmade (p : Prog) : Block → List String
  | [] => []
  | s :: ss => Stmt.vmade p s ++ Block.vmade p ss

def Stmt.vmadeArms (p : Prog) : List (Pat × Block) → List String
  | [] => []
  | (_, b) :: rest => Block.vmade p b ++ Stmt.vmadeArms p rest

def Stmt.vmadeBranches (p : Prog) : List Block → List String
  | [] => []
  | b :: bs => Block.vmade p b ++ Stmt.vmadeBranches p bs
end

/-- The variables of some views: each view and what it views. -/
def vnames (l : List (String × String)) : List String := l.flatMap fun (x, y) => [x, y]

/-- The view variables of some views. -/
def vkeys (l : List (String × String)) : List String := l.map (·.1)

/-- The variables some views view. -/
def vsrcs (l : List (String × String)) : List String := l.map (·.2)

def Atom.names : Atom → List String
  | .var x => [x]
  | _ => []

/-- The variables a place names: its root and its index variables. -/
def Place.names (pl : Place) : List String :=
  pl.root :: pl.path.flatMap fun
    | .index a => Atom.names a
    | _ => []

/-- The variables a call names: the closure variable it calls through, and its arguments. -/
def Call.names (c : Call) : List String :=
  (if c.viaVar then [c.callee] else []) ++ c.args.flatMap Arg.names

def Rhs.names : Rhs → List String
  | .atom a => Atom.names a
  | .call c | .prop c | .try_ c => Call.names c
  | .ctor _ fs => fs.flatMap fun f => Atom.names f.2
  | .tuple xs => xs.flatMap Atom.names
  | .proj pl | .copy pl | .move pl => Place.names pl
  | .closure _ caps => caps.map (·.2)

mutual
/-- Every variable a statement names, nested blocks included: read, written or bound. -/
def Stmt.names : Stmt → List String
  | .let_ _ pat _ r => Pat.names pat ++ Rhs.names r
  | .assign pl r => Place.names pl ++ Rhs.names r
  | .if_ c t e => Atom.names c ++ Block.names t ++ Block.names e
  | .match_ a arms => Atom.names a ++ Stmt.namesArms arms
  | .loop _ b => Block.names b
  | .break_ _ v => (v.map Atom.names).getD []
  | .jp _ ps b => ps.map (·.1) ++ Block.names b
  | .jump _ as => as.flatMap Atom.names
  | .ret a | .fail a => Atom.names a
  | .become c => Call.names c
  | .par bs => Stmt.namesBranches bs
  | .assert r | .rhs r => Rhs.names r
  | .continue_ _ | .unreachable => []

def Block.names : Block → List String
  | [] => []
  | s :: ss => Stmt.names s ++ Block.names ss

def Stmt.namesArms : List (Pat × Block) → List String
  | [] => []
  | (q, b) :: rest => Pat.names q ++ Block.names b ++ Stmt.namesArms rest

def Stmt.namesBranches : List Block → List String
  | [] => []
  | b :: bs => Block.names b ++ Stmt.namesBranches bs
end

/-- The variables a block binds, its join points' parameters included: their scope ends with
the block, so `YanCore.Ref` drops their view entries at a loop's back edge (#3035). -/
def Block.locals (b : Block) : List String := (Block.binds b).map Prod.fst

/-- The names a loop body reads that it does not bind: what it may still read after its back edge,
where `YanCore.Ref` drops the view entries of the names it binds (#3035). -/
def Block.loopNames (b : Block) : List String := (Block.names b).filter (· ∉ Block.locals b)

/-- Join point bodies' variables: what a jump may read later. -/
def jpsNames (jps : List (String × (List String × Block))) : List String :=
  jps.flatMap fun j => Block.names j.2.2

/-- The variables the `ensures` clauses of `f` name: what is read after its body. -/
def Fn.ensNames (f : Fn) : List String := f.ensures.flatMap Rhs.names

/-- Whether running the statement can end with a `jump` (`YanCore.execStmt_noJump`). -/
def Stmt.mayJump : Stmt → Bool
  | .let_ .. | .assign .. | .assert _ | .rhs _ | .jp .. => false
  | _ => true

/-- `Stmt.mayJump`, or a right-hand side with a call: `YanCore.Ref` has no proof yet that a call
never ends with a `jump` (#3854). -/
def Stmt.mayJumpR : Stmt → Bool
  | .let_ _ _ _ r | .assign _ r | .assert r | .rhs r => r.calls
  | s => Stmt.mayJump s

mutual
/-- The statement may go on to the next: it is no `break`, `continue`, `ret`, `fail`, `become`,
`jump` or `unreachable`, no `if` or `match` none of whose blocks may end, and no loop without a
`break` of its own. -/
def Stmt.mayEnd : Stmt → Bool
  | .break_ _ _ | .continue_ _ | .ret _ | .fail _ | .become _ | .jump _ _ | .unreachable => false
  | .if_ _ t e => Block.mayEnd t || Block.mayEnd e
  | .match_ _ arms => Stmt.mayEndArms arms
  | .loop l b => Block.exits l false b
  | _ => true

def Block.mayEnd : Block → Bool
  | [] => true
  | s :: ss => Stmt.mayEnd s && Block.mayEnd ss

def Stmt.mayEndArms : List (Pat × Block) → Bool
  | [] => false
  | (_, b) :: rest => Block.mayEnd b || Stmt.mayEndArms rest

/-- The statement holds a `continue` (`cont`) or a `break` of the loop labelled `l`. -/
def Stmt.exits (l : String) (cont : Bool) : Stmt → Bool
  | .break_ k _ => !cont && k == l
  | .continue_ k => cont && k == l
  | .if_ _ t e => Block.exits l cont t || Block.exits l cont e
  | .match_ _ arms => Stmt.exitsArms l cont arms
  | .loop k b => k != l && Block.exits l cont b
  | .jp _ _ b => Block.exits l cont b
  | .par bs => Stmt.exitsBranches l cont bs
  | _ => false

def Block.exits (l : String) (cont : Bool) : Block → Bool
  | [] => false
  | s :: ss => Stmt.exits l cont s || Block.exits l cont ss

def Stmt.exitsArms (l : String) (cont : Bool) : List (Pat × Block) → Bool
  | [] => false
  | (_, b) :: rest => Block.exits l cont b || Stmt.exitsArms l cont rest

def Stmt.exitsBranches (l : String) (cont : Bool) : List Block → Bool
  | [] => false
  | b :: bs => Block.exits l cont b || Stmt.exitsBranches l cont bs
end

/-- The views the bodies of some join points make. -/
def jpsVlets (p : Prog) (jps : List (String × (List String × Block))) : List (String × String) :=
  jps.flatMap fun j => Block.vlets p j.2.2

/-- The sources at which the bodies of some join points may make an entry. -/
def jpsVmade (p : Prog) (jps : List (String × (List String × Block))) : List String :=
  jps.flatMap fun j => Block.vmade p j.2.2

/-- The pairs of a name of `ks` with a name of `ms`. -/
def vprod (ks ms : List String) : List (String × String) := ks.flatMap fun k => ms.map (k, ·)

/-- `C` after `R`: `(k, u)` for each `(k, m)` of `C` and `(m, u)` of `R`. -/
def vcomp (C R : List (String × String)) : List (String × String) :=
  C.flatMap fun km => (R.filter fun mu => mu.1 == km.2).map fun mu => (km.1, mu.2)

/-- Where a run of some text may leave the entry of a view it makes (#3134): `made` pairs a view
with a source at which the run may make its entry (`Stmt.vmade`), and `copy` pairs a view with a
variable whose entry, as the run found it, the run may copy to it. -/
structure VSum where
  made : List (String × String)
  copy : List (String × String)

namespace VSum

/-- A run that makes no entry. -/
def nil : VSum := ⟨[], []⟩

/-- A run that makes the views `L`, with any source of `Ms` at any view of `L`, and the entry of
any source of `L` copied to any view of `L`. -/
def prod (L : List (String × String)) (Ms : List String) : VSum :=
  ⟨vprod (vkeys L) Ms, vprod (vkeys L) (vsrcs L)⟩

/-- `a` with each pair once. `union` and `seq` keep their pairs this way: kept with repeats, the
lists of a block's summary double with each statement that copies a view (#3804). -/
def norm (a : VSum) : VSum := ⟨a.made.eraseDups, a.copy.eraseDups⟩

/-- One run or the other. -/
def union (a b : VSum) : VSum := norm ⟨a.made ++ b.made, a.copy ++ b.copy⟩

/-- A run of `a` then one of `b`: an entry `b` copies may be one `a` made or copied. -/
def seq (a b : VSum) : VSum :=
  norm ⟨a.made ++ b.made ++ vcomp b.copy a.made, a.copy ++ b.copy ++ vcomp b.copy a.copy⟩

end VSum

/-- A statement that never ends normally and never jumps. -/
def Stmt.leaves : Stmt → Bool
  | .break_ _ _ | .ret _ | .fail _ | .unreachable => true
  | _ => false

/-- The block's last statement never ends normally and never jumps (`Stmt.leaves`). -/
def Block.endsLeaving : Block → Bool
  | [] => false
  | [s] => Stmt.leaves s
  | _ :: ss => Block.endsLeaving ss

/-- The body `b` of the loop labelled `l` runs once: its last statement leaves and nothing in it
continues `l`, so a run of it never ends normally or with a `continue` of `l`. Unlike
`Block.backEdge` it does not take a `jump` as leaving: a join point's body that ends normally
goes on after the `jump`. -/
def Block.once (l : String) (b : Block) : Bool := !Block.exits l true b && Block.endsLeaving b

mutual
/-- Where a run of a statement may leave the entries of the views it makes (`VSum`), in order: a
block composes its statements (`Block.vsum`), an `if` or `match` joins its blocks, and a loop whose
body runs once (`Block.once`) is its body. A block whose join points make views, a loop that may
run again and a `par` give every source of the views they make at every view (`VSum.prod`); so
does a simple statement. A join point runs where a `jump` reaches it, not where it stands. -/
def Stmt.vsum (p : Prog) : Stmt → VSum
  | .if_ _ t e =>
    (if (jpsVlets p (blockJps t)).isEmpty then Block.vsum p t else VSum.prod (Block.vlets p t) (Block.vmade p t)).union
      (if (jpsVlets p (blockJps e)).isEmpty then Block.vsum p e else VSum.prod (Block.vlets p e) (Block.vmade p e))
  | .match_ a arms => Stmt.vsumArms p a arms
  | .loop l b =>
    if Block.once l b && (jpsVlets p (blockJps b)).isEmpty then Block.vsum p b
    else VSum.prod (Block.vlets p b) (Block.vmade p b)
  | .jp _ _ _ => VSum.nil
  | s => VSum.prod (Stmt.vlets p s) (Stmt.vmade p s)

def Block.vsum (p : Prog) : Block → VSum
  | [] => VSum.nil
  | s :: ss => (Stmt.vsum p s).seq (Block.vsum p ss)

/-- Each arm runs its block (`Prog.armB`): an arm binder first, where it copies a view. -/
def Stmt.vsumArms (p : Prog) (a : Atom) : List (Pat × Block) → VSum
  | [] => VSum.nil
  | (q, b) :: rest =>
    (if (jpsVlets p (blockJps b)).isEmpty then
      (match p.armLet a q with
        | some y =>
          (VSum.prod (Stmt.vlets p (armStmt q y)) (Stmt.vmade p (armStmt q y))).seq (Block.vsum p b)
        | none => Block.vsum p b)
    else VSum.prod (Block.vlets p (p.armB a q b)) (Block.vmade p (p.armB a q b))).union (Stmt.vsumArms p a rest)
end

/-- A block's run under its own join points: in order where they make no views. -/
def Block.vsumB (p : Prog) (b : Block) : VSum :=
  if (jpsVlets p (blockJps b)).isEmpty then Block.vsum p b else VSum.prod (Block.vlets p b) (Block.vmade p b)

/-- Where a run of text that ends normally or with a `jump`, `break` or `continue` may leave the
entries of the views it makes (#3854): `kill` holds views each such run re-points, so the entry
they had before it is gone, and `copy` pairs a view with a variable whose entry, as the run found
it, the run may copy to it. A `ret` or error may end a run before it re-points a view, so only
`VSum` speaks of those ends. -/
structure CSum where
  kill : List String
  copy : List (String × String)

namespace CSum

def nil : CSum := ⟨[], []⟩

/-- What `S` says of any end of a run, which surely re-points no view. -/
def any (S : VSum) : CSum := ⟨[], S.copy⟩

/-- One run or the other: each re-points a view the two re-point. -/
def union (a b : CSum) : CSum := ⟨a.kill.filter (· ∈ b.kill), (a.copy ++ b.copy).eraseDups⟩

/-- A run of `a` then one of `b`: a view `b` re-points keeps no entry `a` copied to it, and an
entry `b` copies from a view `a` re-points is one `a` made or copied. -/
def seq (a b : CSum) : CSum :=
  ⟨(a.kill ++ b.kill).eraseDups,
    (a.copy.filter (·.1 ∉ b.kill) ++ b.copy.filter (·.2 ∉ a.kill) ++ vcomp b.copy a.copy).eraseDups⟩

/-- One run of `a` or more in a row: each re-points what `a` does, and a view `a` copies to may
end with an entry of any variable `a` copies from (`vprod`), which takes in every chain of copies.
Both sides are deduplicated first, so a loop in a loop builds each pair once (#3903). -/
def star (a : CSum) : CSum := ⟨a.kill, vprod (vkeys a.copy).eraseDups (vsrcs a.copy).eraseDups⟩

end CSum

/-- The view an assignment surely re-points: a whole `StrView` variable given a view
(`Ref.repoint`), which on an error loses its entry. -/
def Stmt.kill (p : Prog) : Stmt → List String
  | .assign pl r =>
    if (pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty) then [pl.root] else []
  | _ => []

/-- Some statement of the block may end with a `jump`, `break` or `continue` (`Stmt.mayJumpR`). -/
def Block.mayJumpR (b : Block) : Bool := b.any Stmt.mayJumpR

mutual
/-- As `Stmt.vsum`, for the runs that end normally or with a `jump` (`CSum`, #3854). A block runs
its statements in order, so a view a later statement re-points keeps nothing an earlier one copied
to it; a statement that may `jump` may end the block, or go on at a join point, which makes no
views where this is used. An `if` re-points what both blocks do, a `match` what every arm does, a
`par` what its branches do up to the first that may `jump` (`Block.mayJumpR`, #3928), and a loop
whose body may run again what its body does, as its runs end with a `break` or `jump` after runs of
the body (`CSum.star`). A `break` or `continue` ends a block as a `jump` does. -/
def Stmt.csum (p : Prog) : Stmt → CSum
  | .if_ _ t e =>
    (if (jpsVlets p (blockJps t)).isEmpty then Block.csum p t else CSum.any (VSum.prod (Block.vlets p t) (Block.vmade p t))).union
      (if (jpsVlets p (blockJps e)).isEmpty then Block.csum p e else CSum.any (VSum.prod (Block.vlets p e) (Block.vmade p e)))
  | .match_ a arms => Stmt.csumArms p a arms
  | .assign pl r => ⟨Stmt.kill p (.assign pl r), (Stmt.vsum p (.assign pl r)).copy⟩
  | .par bs => Stmt.csumPar p bs
  | .loop l b =>
    if (jpsVlets p (blockJps b)).isEmpty && !Block.once l b then (Block.csum p b).star
    else CSum.any (Stmt.vsum p (.loop l b))
  | s => CSum.any (Stmt.vsum p s)

def Block.csum (p : Prog) : Block → CSum
  | [] => CSum.nil
  | s :: ss =>
    if Stmt.mayJumpR s then (Stmt.csum p s).union ((Stmt.csum p s).seq (Block.csum p ss))
    else (Stmt.csum p s).seq (Block.csum p ss)

def Stmt.csumArms (p : Prog) (a : Atom) : List (Pat × Block) → CSum
  | [] => CSum.nil
  | (q, b) :: rest =>
    let c := if (jpsVlets p (blockJps b)).isEmpty then
      (match p.armLet a q with
        | some y => (CSum.any (VSum.prod (Stmt.vlets p (armStmt q y)) (Stmt.vmade p (armStmt q y)))).seq (Block.csum p b)
        | none => Block.csum p b)
    else CSum.any (VSum.prod (Block.vlets p (p.armB a q b)) (Block.vmade p (p.armB a q b)))
    if rest.isEmpty then c else c.union (Stmt.csumArms p a rest)

/-- `par` runs its branches in order: a run that goes on past a branch ended it normally, and one
that ends in a branch ends it as that branch's run does, with a `jump`, `break` or `continue`, which
a branch none of whose statements may `jump` cannot do (#3928). -/
def Stmt.csumPar (p : Prog) : List Block → CSum
  | [] => CSum.nil
  | b :: bs =>
    let c := if (jpsVlets p (blockJps b)).isEmpty then Block.csum p b
      else CSum.any (VSum.prod (Block.vlets p b) (Block.vmade p b))
    if Block.mayJumpR b then c.union (c.seq (Stmt.csumPar p bs)) else c.seq (Stmt.csumPar p bs)
end

/-- A block's runs that end normally or with a `jump`, under its own join points. -/
def Block.csumB (p : Prog) (b : Block) : CSum :=
  if (jpsVlets p (blockJps b)).isEmpty then Block.csum p b else CSum.any (VSum.prod (Block.vlets p b) (Block.vmade p b))

/-- An `if`, `match`, `par` or loop: its blocks' runs go on to the next statement. -/
def Stmt.branches : Stmt → Bool
  | .if_ .. | .match_ .. | .par _ | .loop .. => true
  | _ => false

/-- The views a statement makes, where one of them views one of `C`: a view made from a view of
`C` points where that view points, so it carries the same borrow. An `if` or `match` passes on
only the views its blocks may copy from one of `C` and not re-point after (`Stmt.csum`, #3854), and
so do a `par` and a loop. -/
def Stmt.vcar (p : Prog) (C : List String) (s : Stmt) : List String :=
  if Stmt.branches s then ((Stmt.csum p s).copy.filter (·.2 ∈ C)).map Prod.fst
  else if (vsrcs (Stmt.vlets p s)).any (· ∈ C) then vkeys (Stmt.vlets p s) else []

/-- The view an assignment re-points (`Ref.repoint`): its old entry is gone. -/
def Stmt.rpk (p : Prog) : Stmt → List String
  | .assign pl r => vkeys (Stmt.vlets p (.assign pl r))
  | .let_ _ _ _ r | .assert r | .rhs r => vkeys (Rhs.copyPairs p r)
  | _ => []

/-- A group of views past a statement: a view it re-points leaves the group, and a view it makes
from a view of the group joins it. -/
def Stmt.vnext (p : Prog) (C : List String) (s : Stmt) : List String :=
  C.filter (fun u => !(Stmt.rpk p s).contains u) ++ Stmt.vcar p C s

/-- The variable an argument passes `sink`, which leaves the caller. -/
def Arg.sinkVar? : Arg → Option String
  | .val .sink (.var x) => some x
  | _ => none

def Rhs.noMove (x : String) : Rhs → Bool
  | .call c | .prop c | .try_ c => !(c.args.filterMap Arg.sinkVar?).contains x
  | .move pl => pl.root != x
  | _ => true

mutual
/-- No statement moves `x` out: by `move`, or by passing it `sink`. -/
def Stmt.noMove (x : String) : Stmt → Bool
  | .let_ _ _ _ r | .assign _ r | .assert r | .rhs r => Rhs.noMove x r
  | .if_ _ t e => Block.noMove x t && Block.noMove x e
  | .match_ _ arms => Stmt.noMoveArms x arms
  | .loop _ b | .jp _ _ b => Block.noMove x b
  | .become c => Rhs.noMove x (.call c)
  | .par bs => Stmt.noMoveBranches x bs
  | _ => true

def Block.noMove (x : String) : Block → Bool
  | [] => true
  | s :: ss => Stmt.noMove x s && Block.noMove x ss

def Stmt.noMoveArms (x : String) : List (Pat × Block) → Bool
  | [] => true
  | (_, b) :: rest => Block.noMove x b && Stmt.noMoveArms x rest

def Stmt.noMoveBranches (x : String) : List Block → Bool
  | [] => true
  | b :: bs => Block.noMove x b && Stmt.noMoveBranches x bs
end

/-- A statement that leaves `y` as it is: it neither writes `y` (`Stmt.noWrite`) nor moves it. -/
def Stmt.keepsSrc (y : String) (s : Stmt) : Bool := Stmt.noWrite y s && Stmt.noMove y s

/-- `Stmt.keepsSrc`, where a join point's declaration keeps everything: its body runs at each
`jump` to it (`Stmt.jumpsKeep`, `Block.jkeeps`). -/
def Stmt.declKeepsSrc (y : String) : Stmt → Bool
  | .jp _ _ _ => true
  | s => Stmt.keepsSrc y s


/-- No join point writes or moves `y`. -/
def jpsKeepSrc (y : String) (jps : List (String × (List String × Block))) : Bool :=
  jps.all fun j => j.2.1.all (· != y) && Block.noWrite y j.2.2 && Block.noMove y j.2.2

/-- What a statement after which no view of `C` is read needs, to write or move `y`: a statement
that names no view of `C` may do either; one that reads one moves nothing of `y` and may write it
only once that read is done, by binding or assigning, and a `let` may not bind, nor an assignment
re-point, `y` to a view made from a view of `C`, nor take apart a view of `C` into `y`
(`Pat.unpackPairs`, #3806 item 2). A move ends `y` in 4.5, so a view of it read by the same call would dangle
(#3128). -/
def Stmt.vleaf (p : Prog) (C : List String) (y : String) (s : Stmt) : Bool :=
  !(Stmt.names s).any (· ∈ C) || match s with
    | .let_ _ pat ty r => Rhs.noWrite y r && Rhs.noMove y r &&
        (!(Pat.names pat).contains y || !(Rhs.letSrcs p ty r).any (· ∈ C) && !(Pat.unpackPairs ty pat r).any (·.2 ∈ C))
    | .assign pl r => Rhs.noWrite y r && Rhs.noMove y r &&
        !(Stmt.vlets p (.assign pl r)).any fun (k, z) => k == y && z ∈ C
    | .assert r | .rhs r => Rhs.noWrite y r && Rhs.noMove y r
    | s => Stmt.declKeepsSrc y s

/-- The join points `jps` keep `y` at each statement of `ss` that may `jump` (`Stmt.mayJump`) while a
view of `C`, as it stands after that statement, is still to be read: by a later statement of `ss`,
which runs when the join point body ends, by a join point body or by `later`. A view the statement
does not leave behind is dead once the run jumps, so it asks nothing of the join points (#3846). -/
def Block.jkeeps (p : Prog) (jps : List (String × (List String × Block))) (later C : List String) (y : String) :
    Block → Bool
  | [] => true
  | s :: ss =>
    (!Stmt.mayJump s || !(Block.names ss ++ jpsNames jps ++ later).any (· ∈ Stmt.vnext p C s) || jpsKeepSrc y jps) &&
      Block.jkeeps p jps later (Stmt.vnext p C s) y ss

mutual
/-- `b` keeps `y` while a view of `C` (views of `y`, and the views made from them as `b` runs) is
still to be read, by a later statement of `b` or by `later`: the reference semantics reads a view
through its entry, which points at `y` (4.5). Keeping `y` is neither writing nor moving it
(`Stmt.keepsSrc`): the reference semantics does not end `y` at a move, but 4.5 does, so the rule
keeps moves out as E402 does (#3128). A statement after which none is read may write `y`
once its own reads are done (`Stmt.vleaf`); an `if` or `match` checks each branch the same way.
A branch's join points run at each `jump` to them, so the names their bodies read are still to be
read at every statement of the branch, and they keep `y` where the branch may jump while a view of
`C` is still to be read (`Block.jkeeps`). -/
def Block.vkeeps (p : Prog) (later C : List String) (y : String) : Block → Bool
  | [] => true
  | t :: ts => Stmt.vkeep p (Block.names ts ++ later) C y t && Block.vkeeps p later (Stmt.vnext p C t) y ts

def Stmt.vkeep (p : Prog) (later C : List String) (y : String) : Stmt → Bool
  | .if_ _ t e =>
    (Block.vkeeps p (jpsNames (blockJps t) ++ later) C y t && Block.jkeeps p (blockJps t) later C y t) &&
    (Block.vkeeps p (jpsNames (blockJps e) ++ later) C y e && Block.jkeeps p (blockJps e) later C y e)
  | .match_ a arms => Stmt.vkeepArms p later C y a arms
  | s => if later.any (· ∈ C ++ Stmt.vcar p C s) then Stmt.declKeepsSrc y s else Stmt.vleaf p C y s

def Stmt.vkeepArms (p : Prog) (later C : List String) (y : String) (a : Atom) : List (Pat × Block) → Bool
  | [] => true
  | (q, b) :: rest =>
    (!(Pat.names q).contains y || !(Block.names b ++ later).any (· ∈ C)) &&
      ((match p.armLet a q with
        | some z =>
          let s := armStmt q z
          (if (Block.names b ++ (jpsNames (blockJps b) ++ later)).any (· ∈ C ++ Stmt.vcar p C s) then
            Stmt.keepsSrc y s else Stmt.vleaf p C y s) &&
            Block.vkeeps p (jpsNames (blockJps b) ++ later) (Stmt.vnext p C s) y b
        | none => Block.vkeeps p (jpsNames (blockJps b) ++ later) C y b) &&
        Block.jkeeps p (blockJps b) later C y (p.armB a q b)) &&
      Stmt.vkeepArms p later C y a rest
end

/-- A block keeps `y` while a view of `C` is still to be read, its join points included. -/
def Block.vkeepsB (p : Prog) (later C : List String) (y : String) (b : Block) : Bool :=
  Block.vkeeps p (jpsNames (blockJps b) ++ later) C y b && Block.jkeeps p (blockJps b) later C y b


mutual
/-- Each view a statement makes in a branch keeps its source while it is still to be read. -/
def Stmt.vsrcOk (p : Prog) (later : List String) : Stmt → Bool
  | .if_ _ t e => Block.vsrcOk p later (blockJps t) t && Block.vsrcOk p later (blockJps e) e
  | .match_ a arms => Stmt.vsrcOkArms p later a arms
  | .loop _ b => Block.vsrcOk p (Block.loopNames b ++ later) (blockJps b) b
  | .par bs => Stmt.vsrcOkBranches p later bs
  | _ => true

/-- Each view a statement of the block makes keeps each source at which it may make the view's
entry (`(Stmt.vsum p s).made`) while the view is still to be read: by the rest of the block
(`Block.vkeeps`), by the block's join points `jps`, or by `later`. The pairs come in order, so a
view that a compound statement copies before it re-points the copied view at a new source is not
paired with that source (#3134). A view that only carries a borrow, such as a view copy or a view
returned `from` a view passed by copy, points where a view of its source pointed, so it joins that
view's group (`Stmt.vcar`) and needs nothing of the source itself (#3134). A view re-pointed at a
slice of itself keeps nothing new: no entry points at the location that holds it (`Ref.repoint`,
#3701 items 3 and 6). -/
def Block.vsrcOk (p : Prog) (later : List String) (jps : List (String × (List String × Block))) : Block → Bool
  | [] => true
  | s :: ss =>
    Stmt.vsrcOk p (Block.names ss ++ jpsNames jps ++ later) s && Block.vsrcOk p later jps ss &&
      (Stmt.vsum p s).made.all fun xu => xu.2 == xu.1 ||
        Block.vkeeps p (jpsNames jps ++ later) [xu.1] xu.2 ss &&
          (!Stmt.mayJump s || !(Block.names ss ++ jpsNames jps ++ later).contains xu.1 || jpsKeepSrc xu.2 jps) &&
          Block.jkeeps p jps later [xu.1] xu.2 ss

/-- Each arm checks as a block. An arm binder (`Prog.armLet`) only carries the matched variable's
borrow, so it asks nothing of that variable (#3134). -/
def Stmt.vsrcOkArms (p : Prog) (later : List String) (a : Atom) : List (Pat × Block) → Bool
  | [] => true
  | (_, b) :: rest => Block.vsrcOk p later (blockJps b) b && Stmt.vsrcOkArms p later a rest

/-- `par` runs its branches in order. Each branch is checked as a block with the later branches
still to run; a view a branch makes that is still to be read after the branch keeps what its
branch's views view through the later branches (#3701 item 2). -/
def Stmt.vsrcOkBranches (p : Prog) (later : List String) : List Block → Bool
  | [] => true
  | b :: bs =>
    Block.vsrcOk p (Stmt.namesBranches bs ++ later) (blockJps b) b &&
      ((vkeys (Block.vlets p b)).all (fun x => !(Stmt.namesBranches bs ++ later).contains x) ||
        (vsrcs (Block.vlets p b)).all fun y => Stmt.noWriteBranches y bs && Stmt.noMoveBranches y bs) &&
      Stmt.vsrcOkBranches p later bs
end

/-- A view `let` the reference semantics records binds a name that is not a nullary variant, not
`out` and not a name it views, which is not `out` or a nullary variant either. -/
def vletOk (p : Prog) (pat : Pat) (ty : Ty) (r : Rhs) : Bool :=
  match pat with
  | .bind x => (Rhs.letSrcs p ty r).all fun y => x != y && x != "out" && y != "out" && !p.nul x && !p.nul y
  | _ => (Pat.unpackPairs ty pat r).all fun (x, y) => x != y && x != "out" && y != "out" && !p.nul x && !p.nul y

/-- An assignment the reference semantics re-points (`Stmt.vlets`: it writes whole a variable that
may hold a view) makes a view, of a variable or by a view call, as a view `let` does (`vletOk`):
the entry it records, or the lack of one, is at a view it makes. It may view the variable it
writes, as `d = slice_clamped(let d, ..)` does: the new entry is then that of the old one, or none
where the old view had none (`Ref.repoint`, #3701 item 3). -/
def vassignOk (p : Prog) (pl : Place) (r : Rhs) : Bool :=
  !(pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty) ||
    (Rhs.letSrcs p (tyName "StrView") r).all fun y =>
      (pl.root == y || pl.root != y && y != "out" && !p.nul y) && pl.root != "out" && !p.nul pl.root

/-- The views the statements of a block make, but for its join points' bodies: a join point body
runs where a `jump` reaches it, and `YanCore.Ref` drops the entries of the views it makes when it
ends normally or jumps (#3806 item 6). -/
def Block.vletsOut (p : Prog) : Block → List (String × String)
  | [] => []
  | s :: ss => (if s.isJp then [] else Stmt.vlets p s) ++ Block.vletsOut p ss

/-- No join point of the block writes a view a statement of the block makes: a jump may run one
after the view is made. A view a join point body makes is its own (`Stmt.clean`). -/
def Block.jpsKeep (p : Prog) (b : Block) : Bool :=
  (vkeys (Block.vletsOut p b)).all fun x => jpsNoWriteK p x (blockJps b)

/-- A loop body runs again with the views it made: a view it binds loses its entry at the back
edge, and it makes any other view only by re-pointing a view it writes no other way
(`Stmt.noWriteK`, #3701 item 2). Where it makes such a view, it writes and moves nothing its views
view; its join points write none of them. -/
def Block.loopOk (p : Prog) (b : Block) : Bool :=
  Block.jpsKeep p b && (vkeys (Block.vlets p b)).all (fun k => k ∈ Block.locals b || Block.noWriteK p k b) &&
    ((vkeys (Block.vlets p b)).all (· ∈ Block.locals b) ||
      (vsrcs (Block.vlets p b)).all fun y => Block.noWrite y b && Block.noMove y b)

/-- The body `b` of the loop labelled `l` checks as `Block.loopOk`, unless it runs once
(`Block.once`): it then never reaches the back edge, and only its join points write none of its
views (#3134). -/
def Block.loopOkL (p : Prog) (l : String) (b : Block) : Bool :=
  Block.jpsKeep p b && (Block.once l b || Block.loopOk p b)

/-- A view a `par` branch makes is not written by a later branch but by a re-point
(`Stmt.noWriteK`), and the branch's join points write none of its views (#3701 item 2). -/
def Stmt.parKeys (p : Prog) : List Block → Bool
  | [] => true
  | b :: bs => Block.jpsKeep p b && (vkeys (Block.vlets p b)).all (Stmt.noWriteKBranches p · bs) && Stmt.parKeys p bs

/-- `f` keeps its parameter `x`: nothing in it writes `x`. A closure that captures by reference
is passed on only to a parameter its callee keeps, so the closure stays the one passed and its
captures stay the caller's variables. -/
def Fn.keeps (f : Fn) (x : String) : Bool :=
  x != "out" && f.requires.all (Rhs.noWrite x) && f.ensures.all (Rhs.noWrite x) && Block.noWrite x f.body

/-- `f` keeps its parameter `x` but for re-pointing it (`Block.noWriteK`): its contracts write
`x` nowhere, and its body writes `x` only whole, to a view of a variable, or by passing it by
copy, to a call or through a `become`. A call passes an `inout` parameter that may hold a view (`Param.viewIn`) its argument's entry
(`YanCore.Ref.viewBinds`), so the parameter is a view from the frame's entry, which the body may
re-point as it may a `var` view it makes (#3134). -/
def Fn.keepsV (p : Prog) (f : Fn) (x : String) : Bool :=
  x != "out" && f.requires.all (Rhs.noWrite x) && f.ensures.all (Rhs.noWrite x) && Block.noWriteK p x f.body

/-- A call that `YanCore.Ref` passes the same way as `YanCore.Sem`: clean arguments, the law of
exclusivity, and each argument with its parameter's convention. A call through a variable does
not pass that variable `inout`, so the write-back leaves the closure in place, and passes no
closure that captures by reference. A call of a function of the module may pass a closure that
captures by reference, to a parameter the callee keeps, and passes a variable that may hold a view
(`Prog.mv`) `inout` only by copy (`Call.copyKeys`): to a parameter that may hold one too, which
takes no other argument (#3134). -/
def Call.clean (p : Prog) (c : Call) : Bool :=
  if c.viaVar then
    c.args.all (Arg.clean p) && exclusiveArgs c.args && c.args.all (·.inoutVar? != some c.callee) &&
    (c.args.flatMap Arg.writes).all (!p.mv ·)
  else
    c.args.all (Arg.cleanRef p) && exclusiveArgs c.args && exclusiveCaps c.args &&
    (Rhs.copyPairs p (.call c)).all (fun (w, x) => w != "out" && x != "out" && !p.nul w && !p.nul x) &&
    match p.fns[c.callee]? with
    | some f => (c.args.flatMap Arg.writes).all (fun x => !p.mv x || (c.copyKeys p f).contains x) &&
        c.args.length == f.params.length && (c.args.zip f.params).all fun (a, q) =>
        a.convOk q && (a.refCaps.isEmpty || f.keeps q.name && !p.mv q.name) &&
        (!q.viewIn p || a.inoutVar?.any (p.mv ·))
    | none => (c.args.flatMap Arg.writes).all (!p.mv ·)

def Rhs.clean (p : Prog) : Rhs → Bool
  | .call c | .prop c | .try_ c => c.clean p
  | _ => true

/-- What the view `let` an arm runs first (`Prog.armB`) adds to `Block.clean` of the arm: the
`let` is clean (`vletOk`) and the arm's body writes none of its binders. -/
def Prog.armClean (p : Prog) (a : Atom) (q : Pat) (b : Block) : Bool :=
  match p.armLet a q with
  | some z => vletOk p q q.armTy (.atom (.var z)) && (Pat.names q).all (Block.noWriteK p · b)
  | none => true

/-- What the view `let` an arm runs first adds to `Block.cleanStrict` of the arm. -/
def Prog.armCleanStrict (p : Prog) (a : Atom) (q : Pat) (b : Block) : Bool :=
  match p.armLet a q with
  | some z => vletOk p q q.armTy (.atom (.var z)) &&
      (Pat.names q ++ [z]).all fun w => Block.noWrite w b && Block.noMove w b
  | none => true

/-- A join point body makes only views it binds, so `YanCore.Ref` drops their entries when the body
ends normally or jumps (`Ref.RunJp`, as a loop's back edge does, `Ref.loopDrops`); its own join
points write none of them; and it keeps each source while a view made from it may still be read in
the body or after it, the views read as still to be read when it ends (`Block.vsrcOk` with the
views it makes as `later`): a jump may reach the body from anywhere in its block, and a view a body
leaving by `ret`, `break` or `fail` makes keeps its entry (#3806 item 6). -/
def Block.jpOk (p : Prog) (b : Block) : Bool :=
  Block.jpsKeep p b && (vkeys (Block.vlets p b)).all (Block.locals b).contains &&
    Block.vsrcOk p (vkeys (Block.vlets p b)) (blockJps b) b

mutual
/-- `io` lists, per parameter of the enclosing function, the name of an `inout` parameter; a
`become` passes exactly these in place. -/
def Stmt.clean (p : Prog) (io : List (Option String)) : Stmt → Bool
  | .let_ _ pat ty r => r.clean p && vletOk p pat ty r && Rhs.copyFresh p (Pat.names pat) r
  | .assign pl r => r.clean p && vassignOk p pl r && Rhs.copyFresh p [pl.root] r
  | .assert r | .rhs r => r.clean p
  | .if_ _ t e => Block.clean p io t && Block.clean p io e && Block.jpsKeep p t && Block.jpsKeep p e
  | .match_ a arms => Stmt.cleanArms p io a arms
  | .loop l b => Block.clean p io b && Block.loopOkL p l b
  | .jp _ ps b => ps.all (fun q => !p.nul q.1) && Block.clean p io b && Block.jpOk p b
  | .become c => !c.viaVar && c.clean p && c.args.all (Arg.clean p) && c.args.map Arg.inoutVar? == io
  | .par bs => Stmt.cleanBranches p io bs && Stmt.parKeys p bs
  | _ => true

/-- A clean block: clean statements, and once a statement makes a view, no later statement writes
the view (4.5). What it views is kept while the view is still to be read (`Block.vsrcOk`). -/
def Block.clean (p : Prog) (io : List (Option String)) : Block → Bool
  | [] => true
  | s :: ss => Stmt.clean p io s && Block.clean p io ss && (vkeys (Stmt.vlets p s)).all fun x => Block.noWriteK p x ss

def Stmt.cleanArms (p : Prog) (io : List (Option String)) (a : Atom) : List (Pat × Block) → Bool
  | [] => true
  | (q, b) :: rest => Block.clean p io b && p.armClean a q b && Block.jpsKeep p (p.armB a q b) &&
      Stmt.cleanArms p io a rest

def Stmt.cleanBranches (p : Prog) (io : List (Option String)) : List Block → Bool
  | [] => true
  | b :: bs => Block.clean p io b && Stmt.cleanBranches p io bs
end

def Fn.inouts (f : Fn) : List (Option String) :=
  f.params.map fun q => if q.conv == .inout then some q.name else none

/-- The views a function makes are of its own: no view variable is a parameter but an `inout`
parameter of type `StrView` that may hold a view (`Param.viewIn`), and no `ensures` clause writes a
view or what it views. An `inout` parameter that may hold a view (`Prog.mv`) is such a parameter: a
call passes it by copy, and the function keeps it but for re-pointing it (`Fn.keepsV`, #3134). A parameter a direct call passes as a view of its argument
(`Fn.borrows`: a `let` parameter of view type, or of type `Str` in the `from` clause) is kept:
nothing in the function writes it, so a view it returns `from` that parameter covers the
caller's argument (4.5). A `let` parameter of view type may also be passed on through a `become`
(`Call.becLets`), which leaves its entry as it is: it is kept as `Fn.keepsV` reads it (#3134). -/
def Fn.viewsClean (p : Prog) (f : Fn) : Bool :=
  Block.jpsKeep p f.body &&
    (Block.vlets p f.body).all (fun xy => f.params.all fun q => q.name != xy.1 || q.viewIn p) &&
    (vnames (Block.vlets p f.body)).all (fun x => f.ensures.all (Rhs.noWrite x)) &&
    f.params.all (fun q => !f.borrows q || f.keeps q.name || q.viewLet && f.keepsV p q.name) &&
    f.params.all fun q => ((q.conv != .inout || !p.mv q.name) || q.viewIn p) && (!q.viewIn p || f.keepsV p q.name)

/-! ### The rule up to #3043

Up to #3043, `Block.clean` kept a view's source for the rest of the block: no later statement
wrote the view or what it views, and no join point of the block wrote either. Since #3128 none
moves it either. -/

/-- No join point of the block writes or moves a variable of a view the block makes. -/
def Block.jpsKeepStrict (p : Prog) (b : Block) : Bool :=
  (vnames (Block.vlets p b)).all fun x => jpsKeepSrc x (blockJps b)

mutual
def Stmt.cleanStrict (p : Prog) (io : List (Option String)) : Stmt → Bool
  | .let_ _ pat ty r => r.clean p && vletOk p pat ty r && Rhs.copyFresh p (Pat.names pat) r
  | .assign pl r => r.clean p && vassignOk p pl r && Rhs.copyFresh p [pl.root] r
  | .assert r | .rhs r => r.clean p
  | .if_ _ t e => Block.cleanStrict p io t && Block.cleanStrict p io e && Block.jpsKeepStrict p t &&
      Block.jpsKeepStrict p e
  | .match_ a arms => Stmt.cleanArmsStrict p io a arms
  | .loop _ b => Block.cleanStrict p io b && (Block.vlets p b).isEmpty
  | .jp _ ps b => ps.all (fun q => !p.nul q.1) && Block.cleanStrict p io b && (Block.vlets p b).isEmpty
  | .become c => !c.viaVar && c.clean p && c.args.all (Arg.clean p) && c.args.map Arg.inoutVar? == io
  | .par bs => Stmt.cleanBranchesStrict p io bs && (Stmt.vletsBranches p bs).isEmpty
  | _ => true

/-- Once a statement makes a view, no later statement of the block writes the view or what it
views. -/
def Block.cleanStrict (p : Prog) (io : List (Option String)) : Block → Bool
  | [] => true
  | s :: ss => Stmt.cleanStrict p io s && Block.cleanStrict p io ss &&
      (vnames (Stmt.vlets p s)).all fun x => Block.noWrite x ss && Block.noMove x ss

def Stmt.cleanArmsStrict (p : Prog) (io : List (Option String)) (a : Atom) : List (Pat × Block) → Bool
  | [] => true
  | (q, b) :: rest => Block.cleanStrict p io b && p.armCleanStrict a q b && Block.jpsKeepStrict p (p.armB a q b) &&
      Stmt.cleanArmsStrict p io a rest

def Stmt.cleanBranchesStrict (p : Prog) (io : List (Option String)) : List Block → Bool
  | [] => true
  | b :: bs => Block.cleanStrict p io b && Stmt.cleanBranchesStrict p io bs
end

def Fn.viewsCleanStrict (p : Prog) (f : Fn) : Bool :=
  Block.jpsKeepStrict p f.body && (Block.vlets p f.body).all (fun xy => f.params.all (·.name != xy.1)) &&
    (vnames (Block.vlets p f.body)).all (fun x => f.ensures.all (Rhs.noWrite x)) &&
    f.params.all (fun q => !f.borrows q || f.keeps q.name) &&
    f.params.all fun q => q.conv != .inout || !p.mv q.name

def Fn.cleanStrict (p : Prog) (f : Fn) : Bool :=
  f.params.all (fun q => !p.nul q.name) && decide (f.params.map (·.name)).Nodup && !p.nul "out" &&
    f.requires.all (Rhs.clean p) && f.ensures.all (Rhs.clean p) && Block.cleanStrict p f.inouts f.body &&
    f.viewsCleanStrict p

/-- The rule up to #3043. -/
def Module.cleanStrict (m : Module) : Bool := m.fns.all (·.cleanStrict (Prog.ofModule m))

/-- A type that holds no view: a scalar, `Str`, `Unit`, a capability, or the std `Option [a]` or
`Result [a, e]` (`std` says the module has not declared its own) of such types. Any other type, a
record or sum of the module included, may hold one. -/
def Ty.viewFree (std : String → Bool) : Ty → Bool
  | .named t [] => (intRange t).isSome || t == "f64" || t == "bool" || t == "Str" || t == "Unit" || isCapTy t
  | .named "Option" [a] => std "Option" && Ty.viewFree std a
  | .named "Result" [a, e] => std "Result" && Ty.viewFree std a && Ty.viewFree std e
  | _ => false

/-- The module's `Option` and `Result` are the std ones: `Option` has only the std variants
`Some { value: T }` and `None` (the parser adds them unless the module declares its own), and no
shape is a variant of a sum `Result` (`Ok` and `Err` are built in). -/
def Module.stdSum (m : Module) (t : String) : Bool :=
  if t == "Option" then
    (m.shapes.filter (·.sum == some "Option")).all fun sh =>
      (sh.name == "Some" && match sh.fields with | [("value", .named "T" [])] => true | _ => false) ||
        (sh.name == "None" && sh.fields.isEmpty)
  else t == "Result" && !m.shapes.any (·.sum == some "Result")


/-- `x` holds no view in `f`: `f` binds it, and every binding of it, a parameter, a `let` or a
join point parameter, gives it a view-free type. -/
def Fn.viewFreeVar (std : String → Bool) (f : Fn) (x : String) : Bool :=
  let bs := f.params.map (fun q => (q.name, some q.ty)) ++ Block.binds f.body
  bs.any (·.1 == x) && bs.all fun (y, t) => y != x || (t.map (Ty.viewFree std)).getD false

def Fn.clean (p : Prog) (f : Fn) : Bool :=
  f.params.all (fun q => !p.nul q.name) && decide (f.params.map (·.name)).Nodup && !p.nul "out" &&
    f.requires.all (fun r => r.clean p && Rhs.noCopy p r) &&
    f.ensures.all (fun r => r.clean p && Rhs.noCopy p r) && Block.clean p f.inouts f.body && f.viewsClean p &&
    Block.vsrcOk p f.ensNames (blockJps f.body) f.body

/-! ### Mutable places (E403, 4.1)

Only a `var` of one name and an `inout` parameter may be assigned, whole or in part. A `let`, a
pattern's or an arm's binder, a join point parameter, and a `let`, `sink` or capability parameter
may not. A `let` (binding, pattern, arm or join point parameter, or parameter) is not passed
`inout` either; a `sink` parameter is owned and may be. A closure that captures a variable by
reference writes it only where the function that makes it may assign it: the function the reader
lifts the closure to keeps (`Block.noWrite`) a capture of any other variable. A call of such a
closure in the function that makes it passes the captures first (`Call.ownArgs`), which are checked
where it is made. -/

mutual
/-- The variables a statement binds that no assignment may write: all but a `var` of one name. -/
def Stmt.fixedBinds : Stmt → List String
  | .let_ true (.bind _) _ _ => []
  | .let_ _ pat _ _ => Pat.names pat
  | .if_ _ t e => Block.fixedBinds t ++ Block.fixedBinds e
  | .match_ _ arms => Stmt.fixedBindsArms arms
  | .loop _ b => Block.fixedBinds b
  | .jp _ ps b => ps.map (·.1) ++ Block.fixedBinds b
  | .par bs => Stmt.fixedBindsBranches bs
  | _ => []

def Block.fixedBinds : Block → List String
  | [] => []
  | s :: ss => Stmt.fixedBinds s ++ Block.fixedBinds ss

def Stmt.fixedBindsArms : List (Pat × Block) → List String
  | [] => []
  | (q, b) :: rest => Pat.names q ++ Block.fixedBinds b ++ Stmt.fixedBindsArms rest

def Stmt.fixedBindsBranches : List Block → List String
  | [] => []
  | b :: bs => Block.fixedBinds b ++ Stmt.fixedBindsBranches bs
end

/-- The variables of `f` no assignment may write: every parameter but an `inout` one, and every
binder but a `var` of one name. -/
def Fn.fixed (f : Fn) : List String :=
  (f.params.filter (·.conv != .inout)).map (·.name) ++ Block.fixedBinds f.body

/-- The variables of `f` no call may pass `inout`: its `let` parameters and every binder but a
`var` of one name. -/
def Fn.lets (f : Fn) : List String :=
  (f.params.filter fun q => q.conv == .let_ && !q.isCap).map (·.name) ++ Block.fixedBinds f.body


mutual
/-- The closures a statement makes, each with its captures. -/
def Stmt.closureCaps : Stmt → List (String × List (Conv × String))
  | .let_ _ _ _ (.closure g caps) => [(g, caps)]
  | .if_ _ t e => Block.closureCaps t ++ Block.closureCaps e
  | .match_ _ arms => Stmt.closureCapsArms arms
  | .loop _ b | .jp _ _ b => Block.closureCaps b
  | .par bs => Stmt.closureCapsBranches bs
  | _ => []

def Block.closureCaps : Block → List (String × List (Conv × String))
  | [] => []
  | s :: ss => Stmt.closureCaps s ++ Block.closureCaps ss

def Stmt.closureCapsArms : List (Pat × Block) → List (String × List (Conv × String))
  | [] => []
  | (_, b) :: rest => Block.closureCaps b ++ Stmt.closureCapsArms rest

def Stmt.closureCapsBranches : List Block → List (String × List (Conv × String))
  | [] => []
  | b :: bs => Block.closureCaps b ++ Stmt.closureCapsBranches bs
end

/-- The closures a block makes, each with its number of captures. -/
def Block.closures (b : Block) : List (String × Nat) :=
  (Block.closureCaps b).map fun (g, caps) => (g, caps.length)

/-- A closure of `g` capturing `caps`: a variable of `fixed` captured by reference is one the
function `g` keeps (its capture parameters come first), and so does every closure `g` makes that
captures it by reference in turn, as yan check reads a nested closure's body in its maker's
bindings. Out of fuel, no variable of `fixed` is captured by reference. -/
def capsMutOkN (p : Prog) : Nat → List String → String → List (Conv × String) → Bool
  | 0, fixed, _, caps => caps.all fun (k, x) => k != .inout || x ∉ fixed
  | n + 1, fixed, g, caps =>
    match p.fns[g]? with
    | some gf => (caps.zip gf.params).all fun ((k, x), q) => k != .inout || x ∉ fixed ||
        (Block.noWrite q.name gf.body &&
          (Block.closureCaps gf.body).all fun (h, cs) => capsMutOkN p n [q.name] h cs)
    | none => caps.all fun (k, x) => k != .inout || x ∉ fixed

def capsMutOk (p : Prog) (fixed : List String) (g : String) (caps : List (Conv × String)) : Bool :=
  capsMutOkN p (p.fns.size + 1) fixed g caps

def Arg.mutOk (p : Prog) (fixed lets : List String) : Arg → Bool
  | .val .inout (.var x) => x ∉ lets
  | .clos g caps => capsMutOk p fixed g caps
  | _ => true


/-- The arguments a call passes, less the captures the reader passes first in a call of a closure
the function makes (`cl` counts each one's captures), which `capsMutOk` checks where it is made. -/
def Call.ownArgs (cl : List (String × Nat)) (c : Call) : List Arg :=
  if c.viaVar then c.args else c.args.drop ((cl.lookup c.callee).getD 0)

/-- A write through a unique view takes the view `inout` (`Parse.lean`), so that E402 sees it as a
write while a shared view made from it is in use; the view itself need not be mutable (4.5). -/
def Rhs.mutOk (p : Prog) (cl : List (String × Nat)) (fixed lets : List String) : Rhs → Bool
  | .call c | .prop c | .try_ c =>
    let as := c.ownArgs cl
    (if (listOp? c.callee).any (·.1 == "mv_set") then as.eraseIdx 1 else as).all (Arg.mutOk p fixed lets)
  | .closure g caps => capsMutOk p fixed g caps
  | _ => true

mutual
/-- Every assignment writes a variable outside `fixed`, every call passes `inout` none of
`lets`, and every closure writes through a capture by reference only a variable outside `fixed`
(E403). -/
def Stmt.mutOk (p : Prog) (cl : List (String × Nat)) (fixed lets : List String) : Stmt → Bool
  | .let_ _ _ _ r | .assert r | .rhs r => Rhs.mutOk p cl fixed lets r
  | .assign pl r => pl.root ∉ fixed && Rhs.mutOk p cl fixed lets r
  | .if_ _ t e => Block.mutOk p cl fixed lets t && Block.mutOk p cl fixed lets e
  | .match_ _ arms => Stmt.mutOkArms p cl fixed lets arms
  | .loop _ b | .jp _ _ b => Block.mutOk p cl fixed lets b
  | .become c => (c.ownArgs cl).all (Arg.mutOk p fixed lets)
  | .par bs => Stmt.mutOkBranches p cl fixed lets bs
  | _ => true

def Block.mutOk (p : Prog) (cl : List (String × Nat)) (fixed lets : List String) : Block → Bool
  | [] => true
  | s :: ss => Stmt.mutOk p cl fixed lets s && Block.mutOk p cl fixed lets ss

def Stmt.mutOkArms (p : Prog) (cl : List (String × Nat)) (fixed lets : List String) :
    List (Pat × Block) → Bool
  | [] => true
  | (_, b) :: rest => Block.mutOk p cl fixed lets b && Stmt.mutOkArms p cl fixed lets rest

def Stmt.mutOkBranches (p : Prog) (cl : List (String × Nat)) (fixed lets : List String) :
    List Block → Bool
  | [] => true
  | b :: bs => Block.mutOk p cl fixed lets b && Stmt.mutOkBranches p cl fixed lets bs
end

/-- `f` writes only what it may (E403): in its body, and in its contracts, which name only its
parameters (#3812): `requires`, `ensures`, where the result `out` is not mutable either, and the
`example` and `decreases` expressions (`Fn.checks`, #3843). -/
def Fn.mutOk (p : Prog) (f : Fn) : Bool :=
  Block.mutOk p (Block.closures f.body) f.fixed f.lets f.body &&
    (f.requires ++ f.checks).all (Rhs.mutOk p [] f.fixed f.lets) &&
    f.ensures.all (Rhs.mutOk p [] f.fixed ("out" :: f.lets))

/-- The module is well typed: no sum shares a name with a record or variant, no shape repeats a
field or has a name starting with NUL, every function checks, names its parameters once and
writes only what it may (`Fn.mutOk`, E403), and `main` takes only capabilities and unit values. -/
def Module.typeOk (m : Module) : Bool :=
  let p := Prog.ofModule m
  let S := Shapes.ofModule m
  m.shapes.all (fun sh => sh.sum.all (fun t => S[t]?.isNone) && decide (sh.fields.map (·.1)).Nodup &&
    sh.name.data.head? != some '\x00') &&
  m.fns.all (fun f => fnOk p S (gamma S f) f && (decide (f.params.map (·.name)).Nodup && f.mutOk p)) &&
  match p.fns["main"]? with
  | some f => f.params.all fun q => if q.isCap then q.ty == tyName "Io" else q.ty == tyName "Unit"
  | none => false

/-! ### The caller's borrow (4.5 with 4.3)

A view borrows its sources until its last use: the caller of a function that returns a view
`from` some parameters treats the variables it passed there as borrowed until the result's last
use, and a view made by `std.text.view` or `slice_clamped` borrows its argument the same way. A
source is not written, passed `inout` or `sink`, moved, or rebound while the view, or a view
made from it or a copy of it, is still to be read (E402). After that last read it may be. The
check is on syntax: `Block.borrowKeeps` reads "still to be read" as "named by a later statement
or by the body of a join point of an enclosing block", so a view named in a loop is in use for the
whole loop, and one a join point reads is in use at every statement of the join point's block. -/

mutual
/-- A type whose values may hold a view: `StrView`, or a type with an argument that holds one, a
tuple's items among them. A function type holds none, and a record or sum of the module holds
none, as no field of one is a view (E414). -/
def Ty.holdsView : Ty → Bool
  | .named "StrView" [] => true
  | .named "Fn" _ => false
  | .named _ ts => Ty.holdsViewList ts

def Ty.holdsViewList : List Ty → Bool
  | [] => false
  | t :: ts => Ty.holdsView t || Ty.holdsViewList ts
end

mutual
/-- A type whose values may hold a view, read without the module's shapes: `StrView`, a record or
sum of the module, which may (RFC 0174 D6), or a type with an argument that may, a list or a
tuple of such records among them (#3162). A function type holds none. -/
def Ty.mayHoldView : Ty → Bool
  | .named n [] => !builtinTy n || n == "StrView"
  | .named "Fn" _ => false
  | .named "std.View" _ | .named "std.MutView" _ => true
  | .named _ ts => Ty.mayHoldViewList ts

def Ty.mayHoldViewList : List Ty → Bool
  | [] => false
  | t :: ts => Ty.mayHoldView t || Ty.mayHoldViewList ts
end

mutual
/-- A type whose values hold a closure: a function type, or a type with an argument that holds
one. A closure holds the views it captures (4.6, R1416). -/
def Ty.holdsFn : Ty → Bool
  | .named "Fn" _ => true
  | .named _ ts => Ty.holdsFnList ts

def Ty.holdsFnList : List Ty → Bool
  | [] => false
  | t :: ts => Ty.holdsFn t || Ty.holdsFnList ts
end

/-- A type whose values may carry a view's sources: one that may hold a view, or a closure, which
carries what it captures. Its type does not say what it captured, so its bindings decide what it
borrows. -/
def Ty.mayCarry (t : Ty) : Bool := t.mayHoldView || t.holdsFn

/-- `x` may be assigned a value that carries a view or a closure (`Ty.mayCarry`): some function
of the program binds a variable of the name `x` carries (`unkey`) by `var` with such a type, or
has a parameter of that name and such a type. An assignment from a call through a variable to any
other name carries nothing from the call (#3912). -/
def Prog.mayCarry (p : Prog) (x : String) : Bool :=
  p.fns.fold (fun b _ f => b || (Block.varsWhere Ty.mayCarry f.body).any (fun y => unkey y == unkey x) ||
    f.params.any fun q => q.ty.mayCarry && unkey q.name == unkey x) false

mutual
/-- The names a pattern for a value of type `t` binds to a part that may carry a view (a view or
a closure, `Ty.mayCarry`): a tuple's items by position, and every name a constructor pattern
binds. -/
def Pat.viewNames : Pat → Ty → List String
  | .bind x, t => if t.mayCarry then [x] else []
  | .tuple qs, .named "Tuple" ts => Pat.viewNamesItems qs ts
  | .alt a _, t => Pat.viewNames a t
  | q, _ => Pat.names q

def Pat.viewNamesItems : List Pat → List Ty → List String
  | q :: qs, t :: ts => Pat.viewNames q t ++ Pat.viewNamesItems qs ts
  | _, _ => []
end

/-- The variables whose borrows a right-hand side's value holds as a part or takes a part of: a
tuple's items, a record's or variant's fields, the root of a projection, whose part has the
whole's borrows (RFC 0191 D4), and the arguments of a std function on lists: a list holds what is
appended to it, and an item read from it has the list's borrows (#3162); its length, a bisect
index, a count and `contains` borrow nothing. -/
def Rhs.items : Rhs → List String
  | .tuple xs => xs.flatMap Atom.names
  | .call c =>
    match listOp? c.callee with
    | some (op, _) =>
      if op ∈ ["len", "v_len", "mv_len", "mut_view", "mv_slice", "v_bisl", "v_bisr", "v_count", "v_has"] then []
      else if op == "mv_at" || op == "mv_view" then (c.args.take 1).flatMap Arg.names
      else if op == "mv_set" then (c.args.take 1 ++ c.args.drop 3).flatMap Arg.names
      else c.args.flatMap Arg.names
    | none => []
  | .ctor _ fs => fs.flatMap (Atom.names ·.2)
  | .proj pl | .copy pl | .move pl => if pl.path.isEmpty then [] else [pl.root]
  | _ => []

/-- A call through a variable. The model reads no signature for it, so the type its value is
bound at says whether that value may carry a borrow: one that cannot, such as `i64`, borrows
nothing from it (#3906). -/
def Rhs.viaVar : Rhs → Bool
  | .call c | .prop c | .try_ c => c.viaVar
  | _ => false

/-- The variables the value of a right-hand side borrows (4.5): those of `Rhs.viewSrcs`, also
through `?` and `try`, whose results carry the view, and for a direct call of a function of the
module whose result holds a view (a tuple of views among them), the variables it passes in the
callee's `from` positions. -/
def Rhs.borrowSrcs (p : Prog) : Rhs → List String
  | .prop c | .try_ c | .call c =>
    match Rhs.viewSrc? (.call c) with
    | some y => [y]
    | none =>
      -- a closure is `from` every parameter that lends (#3906)
      if c.viaVar then c.args.flatMap Arg.names else
      match listOp? c.callee with
      | some (op, _) =>
        if op ∈ ["view", "v_slice", "v_exact", "mv_slice"] then (c.args.take 1).flatMap Arg.names
        else if op == "mv_view" then ((c.args.drop 1).take 1).flatMap Arg.names
        else []
      | none =>
      match p.fns[c.callee]? with
      | some f => if f.ret.mayCarry then f.fromVars c.args else []
      | none => []
  | r => Rhs.viewSrcs p r

/-- The variables whose borrows a value carries beside `Rhs.borrowSrcs`: a closure's captures,
and the closures a direct call of a function of the module whose result may carry a view passes
at parameters of a closure type, which it may return as themselves (4.6, R1416). -/
def Rhs.carried (p : Prog) : Rhs → List String
  | .closure _ caps => caps.map (·.2)
  | .prop c | .try_ c | .call c =>
    -- a closure's result carries what the closure captured (#3906)
    if c.viaVar then [c.callee] else
    match p.fns[c.callee]? with
    | some f =>
      if !f.ret.mayCarry then [] else
      (f.params.zip c.args).flatMap fun (q, a) => if q.ty.holdsFn then Arg.names a else []
    | none => []
  | _ => []

/-- A list of views, `List[StrView]` or `List[View[T]]`: a function stores in one passed `inout`
nothing another parameter lends (R1433, #3833). -/
def Ty.isViewList : Ty → Bool
  | .named "List" [.named "StrView" []] | .named "List" [.named "std.View" [_]] => true
  | _ => false

/-- What a direct call of a function of the module carries to its `inout` arguments that may hold
a view: the borrows of its other `let` and `inout` arguments that may hold one, and of the
captures of each closure it passes on, which the callee may store there. It goes by the
signature, as the caller sees the call (4.5, R1433, #3162, #3049, #3562). A list of views takes
none of them, as the callee may store none there (#3833). A call through a variable has no
signature the model reads, so each `inout` variable argument that may hold a view (`Prog.mv`)
takes the borrows of every other `let` or `inout` variable argument, of each closure's captures,
and of the closure called, which may store any of them there (#3134). -/
def Rhs.inoutCarry (p : Prog) : Rhs → List (String × String)
  | .prop c | .try_ c | .call c =>
    if c.viaVar then
      c.args.flatMap fun
        | .val .inout (.var w) => if !p.mv w then [] else
          (c.callee :: c.args.flatMap fun
            | .val c' (.var x) => if c' == .let_ || c' == .inout then [x] else []
            | .clos _ cs => cs.map (·.2)
            | _ => []).filterMap fun x => if x != w then some (x, w) else none
        | _ => []
    else
    match p.fns[c.callee]? with
    | some f =>
      let qs := f.params.zip c.args
      qs.flatMap fun
        | (q, .val .inout (.var w)) =>
          if q.ty.mayCarry && !q.ty.isViewList then
            qs.flatMap fun
              | (q', .val c' (.var x)) =>
                if (c' == .let_ || c' == .inout) && q'.ty.mayCarry && x != w then [(x, w)] else []
              | (q', .clos _ cs) =>
                if q'.ty.mayCarry then (cs.map (·.2)).filterMap fun x => if x != w then some (x, w) else none
                else []
              | _ => []
          else []
        | _ => []
    | none => []
  | _ => []

/-- The variable a right-hand side copies whole, if any: a copy of a view borrows what the view
borrows. -/
def Rhs.copyOf? : Rhs → Option String
  | .atom (.var v) | .proj ⟨v, []⟩ | .copy ⟨v, []⟩ | .move ⟨v, []⟩ => some v
  | _ => none

mutual
/-- The names a statement binds in its own block: what a `let` binds, and what the branches of a
`par` that exports them bind in theirs (`parOk`). A name bound in a nested block is bound there,
so the escapes of each block are filtered at its own boundary and renaming a binder never changes
what escapes (#3137). -/
def Stmt.topBinds : Stmt → List String
  | .let_ _ pat _ _ => Pat.names pat
  | .par bs => if parExports bs then Stmt.topBindsBranches bs else []
  | _ => []

def Block.topBinds : Block → List String
  | [] => []
  | s :: ss => Stmt.topBinds s ++ Block.topBinds ss

def Stmt.topBindsBranches : List Block → List String
  | [] => []
  | b :: bs => Block.topBinds b ++ Stmt.topBindsBranches bs
end


/-- The body `b` of the loop labelled `l` may run again: it may reach its end or a `continue` of
`l`. A body that leaves on every path has no back edge, so nothing it carries or borrows reaches
the top of another iteration (#3448). -/
def Block.backEdge (l : String) (b : Block) : Bool := Block.mayEnd b || Block.exits l true b

/-- `D` grows by what `f` adds to it until nothing new comes, at most `n` times: the copies a loop
body makes as it runs again. -/
def growCarries (f : List String → List String) : Nat → List String → List String
  | 0, D => D
  | n + 1, D =>
    let new := (f D).filter (· ∉ D)
    if new.isEmpty then D else growCarries f n (D ++ new.eraseDups)

/-- A carry relation: `(c, w)` says that a borrow of `c` reaches `w`. What a statement carries is
the same for each name of `C` taken alone and for all of them (each rule asks whether some name
it reads is in `C`), so a statement's carries are a relation, computed once however often a
loop around it asks (#3142). -/
abbrev Carry := List (String × String)

/-- The names `R` carries from `C`. -/
def Carry.img (R : Carry) (C : List String) : List String :=
  (R.filter fun (e : String × String) => e.1 ∈ C).map (·.2)

/-- `S` run after `R`, which binds `B`: what `S` carries from `C` with what `R` carried from `C`
added. A name of `B` that `S` reads is `R`'s binding, not the incoming name it shadows. -/
def Carry.seq (R S : Carry) (B : List String) : Carry :=
  (S.filter (fun (e : String × String) => e.1 ∉ B) ++ R.flatMap fun (cm : String × String) =>
    (S.filter fun (e : String × String) => e.1 == cm.2).map fun e => (cm.1, e.2)).eraseDups

/-- A loop body with relations `A` (what it carries as it runs, bound in it or not) and `O`
(what it leaves outside its bindings): the body runs again until nothing new comes, at most `n`
times, then leaves what it carries. -/
def Carry.loop (A O : Carry) (n : Nat) : Carry :=
  ((A ++ O).map (·.1)).eraseDups.flatMap fun c =>
    (O.img (c :: growCarries (fun D => A.img (c :: D)) n [])).eraseDups.map (c, ·)

mutual
/-- The statement leaves the enclosing block only by going on to the next: an `if`, `match` or
`par` whose blocks hold only bindings, assignments, assertions, expressions and such statements. -/
def Stmt.stays : Stmt → Bool
  | .let_ .. | .assign .. | .rhs _ | .assert _ => true
  | .if_ _ t e => Block.stays t && Block.stays e
  | .match_ _ arms => Stmt.staysArms arms
  | .par bs => Stmt.staysPar bs
  | _ => false

def Block.stays : Block → Bool
  | [] => true
  | s :: ss => Stmt.stays s && Block.stays ss

def Stmt.staysArms : List (Pat × Block) → Bool
  | [] => true
  | (_, b) :: rest => Block.stays b && Stmt.staysArms rest

def Stmt.staysPar : List Block → Bool
  | [] => true
  | b :: bs => Block.stays b && Stmt.staysPar bs
end

mutual
/-- The variables a statement reassigns whole on every run that ends normally: what follows reads
their new values, never the ones they held before (#3856). An `if` reassigns what both blocks do,
a `match` what every arm does outside the names its pattern binds, and a `par` what any branch
does, since a run that goes on past it ran every branch to its end (#3900). -/
def Stmt.overwrites : Stmt → List String
  | .assign ⟨w, []⟩ _ => [w]
  | .if_ _ t e => (Block.overwrites t).filter (· ∈ Block.overwrites e)
  | .match_ _ arms => Stmt.overwritesArms arms
  | .par bs => Stmt.overwritesPar bs
  | _ => []

/-- The outer variables a block reassigns whole before any statement that may leave it or run
something else first (`Stmt.stays`): a run that leaves the block early, by a `jump` or otherwise,
may skip what comes after. A name a statement binds, or a `par` exports, is the block's own from
there on. -/
def Block.overwrites : Block → List String
  | [] => []
  | s :: ss =>
    if Stmt.stays s then Stmt.overwrites s ++ (Block.overwrites ss).filter (· ∉ Stmt.topBinds s)
    else []

/-- What every arm reassigns whole, outside the names its pattern binds. -/
def Stmt.overwritesArms : List (Pat × Block) → List String
  | [] => []
  | [(q, b)] => (Block.overwrites b).filter (· ∉ Pat.names q)
  | (q, b) :: rest =>
    ((Block.overwrites b).filter (· ∉ Pat.names q)).filter (· ∈ Stmt.overwritesArms rest)

/-- What any branch of a `par` reassigns whole. -/
def Stmt.overwritesPar : List Block → List String
  | [] => []
  | b :: bs => Block.overwrites b ++ Stmt.overwritesPar bs
end

/-- The outer variables a block reassigns whole before any statement that may leave it or run
something else first: a carry into one of them does not reach the end of the block. An `if`,
`match` or `par` that stays in the block counts with what it reassigns on every branch (#3900). -/
def Block.kills (b : Block) : List String := Block.overwrites b

/-- The join points in scope, innermost first, each with its parameters and what its body
carries from them to names it does not bind (`Block.jpCarry`). -/
abbrev JpCarry := List (String × (List String × Carry))

mutual
/-- What a statement carries (`Stmt.carries`), as a relation: the variables it binds or assigns
to a value that carries a borrow of a name, a view made from it or a copy of one. A statement
with blocks carries what its blocks assign such a value to outside the names each block binds,
the variables of an enclosing block (#3132): a loop body as it runs again, to a fixed point, a
`match` on a name through the names its patterns bind, and a `par` that exports its bindings
with them. A `jump k(args)` carries from each argument what `k`'s body carries from the
parameter it binds (#3144); `J` holds the join points in scope. -/
def Stmt.carry (p : Prog) (J : JpCarry) : Stmt → Carry
  | .let_ _ (.bind w) t r =>
    (if Rhs.viaVar r && !t.mayCarry then [] else
      (Rhs.borrowSrcs p r ++ (Rhs.copyOf? r).toList ++ Rhs.carried p r ++
        (if t.mayCarry then r.items else [])).eraseDups.map (·, w)) ++
      Rhs.inoutCarry p r
  | .assign ⟨w, _⟩ r =>
    (if Rhs.viaVar r && !p.mayCarry w then [] else
      (Rhs.borrowSrcs p r ++ (Rhs.copyOf? r).toList ++ Rhs.carried p r ++ r.items).eraseDups.map (·, w)) ++
      Rhs.inoutCarry p r
  | .let_ _ q t r =>
    ((Rhs.borrowSrcs p r ++ (Rhs.copyOf? r).toList ++ Rhs.carried p r ++ r.items).eraseDups.flatMap
      fun y => (Pat.viewNames q t).map (y, ·)) ++ Rhs.inoutCarry p r
  | .if_ _ t e =>
    (Block.carry p (Block.jpCarry p J t ++ J) [] true t).2 ++
      (Block.carry p (Block.jpCarry p J e ++ J) [] true e).2
  | .match_ a arms => Stmt.carryArms p J (Atom.names a) arms
  | .loop l b =>
    let (A, O) := Block.carry p (Block.jpCarry p J b ++ J) [] true b
    Carry.loop A O (if Block.backEdge l b then (Block.names b).length else 0)
  | .jp _ ps b =>
    (Block.carry p (Block.jpCarry p J b ++ J) (ps.map (·.1)) true b).2.filter (·.1 ∉ ps.map (·.1))
  | .jump k as =>
    match J.lookup k with
    | some (ps, R) => (ps.zip as).flatMap fun
      | (q, .var x) => (R.img [q]).map (x, ·)
      | _ => []
    | none => []
  | .par bs => Stmt.carryBranches p J (parExports bs) bs
  | .rhs r => Rhs.inoutCarry p r
  | _ => []

/-- What a block carries as it runs, bound in it or not, and what it carries to names it has not
bound so far: `bound` and, when `own`, the names its own statements bind before them. The second
drops what a statement carries to a name the rest of the block reassigns whole before it can
leave (`Block.kills`), as `Stmt.carriesNext` does (#3853). What the rest carries from a name the
statement reassigns whole comes only through the statement's own carry into it
(`Stmt.overwrites`, #3856). -/
def Block.carry (p : Prog) (J : JpCarry) (bound : List String) (own : Bool) : Block → Carry × Carry
  | [] => ([], [])
  | t :: ts =>
    let R := Stmt.carry p J t
    let bd := bound ++ (if own then Stmt.topBinds t else [])
    let (A, O) := Block.carry p J bd own ts
    let B := Stmt.topBinds t ++ Stmt.overwrites t
    let K := Block.kills ts
    ((R ++ R.seq A B).eraseDups, (R.filter (fun e => e.2 ∉ bd && e.2 ∉ K) ++ R.seq O B).eraseDups)

/-- The join points a block declares, each with its parameters and what its body carries from
them to names the body does not bind. A body is checked without its own block's join points
(`seqOk`), so `J` holds those of the enclosing blocks. -/
def Block.jpCarry (p : Prog) (J : JpCarry) : Block → JpCarry
  | [] => []
  | .jp k ps b :: ss =>
    (k, (ps.map (·.1), (Block.carry p (Block.jpCarry p J b ++ J) (ps.map (·.1)) true b).2.filter
      (·.1 ∈ ps.map (·.1)))) :: Block.jpCarry p J ss
  | _ :: ss => Block.jpCarry p J ss

/-- A `match` on the names `on`: an arm carries through its pattern's names from any of them, and
from no incoming name its pattern shadows. -/
def Stmt.carryArms (p : Prog) (J : JpCarry) (on : List String) : List (Pat × Block) → Carry
  | [] => []
  | (q, b) :: rest =>
    let O := (Block.carry p (Block.jpCarry p J b ++ J) (Pat.names q) true b).2
    O.filter (·.1 ∉ Pat.names q) ++ on.flatMap (fun a => (O.img (Pat.names q)).map (a, ·)) ++
      Stmt.carryArms p J on rest

/-- `par` runs its branches in order: a later branch reads what an earlier one carried to an outer
name (#3849). Branch bindings leave the `par` only when it exports them. -/
def Stmt.carryBranches (p : Prog) (J : JpCarry) (exports : Bool) : List Block → Carry
  | [] => []
  | b :: bs =>
    let J' := Block.jpCarry p J b ++ J
    let S := (Block.carry p J' [] true b).2
    (if exports then (Block.carry p J' [] false b).2 else S) ++
      S.seq (Stmt.carryBranches p J exports bs) []
end

/-- The variables a statement binds or assigns to a value that carries a borrow of one of `C`
(`Stmt.carry`). -/
def Stmt.carries (p : Prog) (J : JpCarry) (C : List String) (s : Stmt) : List String :=
  (Stmt.carry p J s).img C

/-- What the statements of a block carry from `C` to names it has not bound so far: `bound` and,
when `own`, the names its own statements bind before them. -/
def Block.carriesOut (p : Prog) (J : JpCarry) (C bound : List String) (own : Bool) : Block → List String
  | [] => []
  | t :: ts =>
    let n := Stmt.carries p J C t
    let bd := bound ++ (if own then Stmt.topBinds t else [])
    n.filter (· ∉ bd) ++ Block.carriesOut p J (C.filter (· ∉ Stmt.topBinds t) ++ n) bd own ts

/-- The names of `C` that still carry its borrow past `s`, with what `s` carries from them: an
assignment to a whole variable replaces its value, so the variable carries only what its new value
does (#3562 step 4b). -/
def Stmt.carriesNext (p : Prog) (J : JpCarry) (C : List String) (s : Stmt) : List String :=
  (match s with
    | .assign ⟨w, []⟩ _ => C.filter (· != w)
    | _ => C) ++ Stmt.carries p J C s

/-- `s` reads a name of `C`: an assignment to a whole variable reads only its right-hand side. -/
def Stmt.readsAny (C : List String) : Stmt → Bool
  | .assign ⟨_, []⟩ r => (Rhs.names r).any (· ∈ C)
  | s => (Stmt.names s).any (· ∈ C)

/-- A name of `C` is still to be read by `ss`, or by `later`, the names read after `ss`, before an
assignment to the whole of it gives it a new value: the old value is not read again (#3146). -/
def Block.readsAny (C later : List String) : Block → Bool
  | [] => later.any (· ∈ C)
  | t :: ts =>
    Stmt.readsAny C t ||
      Block.readsAny (match t with | .assign ⟨w, []⟩ _ => C.filter (· != w) | _ => C) later ts

/-- `C` with what a loop body carries from it across its back edge, to a fixed point: the names
that may hold a borrow of `C` at the top of some iteration (`Stmt.jumpsKeep`). -/
def loopCarries (p : Prog) (J : JpCarry) (b : Block) : Nat → List String → List String
  | 0, C => C
  | n + 1, C =>
    let C' := (C ++ b.foldl (fun D s => Stmt.carriesNext p J D s) C).eraseDups
    if C'.length == C.length then C else loopCarries p J b n C'

/-- What E402 needs of a join point at a `jump` to it (`Block.jpBad`): the pairs of a parameter and
a variable the body may write or move while the parameter, or a view or copy made from it, is
still to be read (`bad`); the names the body reads that it does not bind as parameters (`free`);
and the variables it may write or move (`writes`). The last two take in those of the join points
of enclosing blocks that the body jumps to, which run in its place. -/
structure JpInfo where
  bad : List (String × String)
  free : List String
  writes : List String

/-- The join points in scope, each with its `JpInfo`. -/
abbrev JpBad := List (String × JpInfo)

mutual
/-- `ss` keeps `y` while it is borrowed: no statement writes or moves `y` while a name of `C`
(views of `y`, and the views and copies made from them as `ss` runs, less those assigned anew:
`Stmt.carriesNext`) is still to be read by a
later statement or by `later`, the names read after `ss`, before it is assigned anew
(`Block.readsAny`). The last statement that reads one of
them may not touch `y` either, except in a branch of an `if` or `match` after that branch's own
last read, and by the binding or assignment a `let` or an assignment makes once its right-hand
side, which reads the view, has run. A statement whose copies alone are read after it is such a
last read too, with what follows it read later (#3132). A join point's declaration runs nothing
(`Stmt.declKeepsSrc`): no `jump` runs a body that does not keep `y` while a name of `C` it is lent
is still to be read (`Stmt.jumpsKeep`, #3134). -/
def Block.borrowKeeps (p : Prog) (J : JpCarry) (K : JpBad) (later C : List String) (y : String) :
    Block → Bool
  | [] => true
  | t :: ts =>
    Stmt.jumpsKeep p J K C (Block.names ts ++ later) (Block.names ts ++ later) [] y t &&
    if Block.readsAny C later ts then
      Stmt.declKeepsSrc y t && Block.borrowKeeps p J K later (Stmt.carriesNext p J C t) y ts
    else if Block.readsAny (Stmt.carries p J C t) later ts then
      Stmt.borrowLast p J K (Block.names ts ++ later) C y t &&
        Block.borrowKeeps p J K later (Stmt.carriesNext p J C t) y ts
    else Stmt.borrowLast p J K later C y t

/-- The statement that reads a name of `C` last keeps `y` until its own last read. A branch's
join points run at each `jump` to them, so the names their bodies read are still to be read at
every statement of the branch (#3075). -/
def Stmt.borrowLast (p : Prog) (J : JpCarry) (K : JpBad) (later C : List String) (y : String) :
    Stmt → Bool
  | .if_ a t e =>
    if (Atom.names a).any (· ∈ C) then Stmt.keepsSrc y (.if_ a t e)
    else Block.borrowKeeps p (Block.jpCarry p J t ++ J) (Block.jpBad p J K t ++ K)
        (later ++ jpsNames (blockJps t)) C y t &&
      Block.borrowKeeps p (Block.jpCarry p J e ++ J) (Block.jpBad p J K e ++ K)
        (later ++ jpsNames (blockJps e)) C y e
  | .match_ a arms => Stmt.borrowLastArms p J K later ((Atom.names a).any (· ∈ C)) C y arms
  | .let_ m pat t r =>
    if (Rhs.names r).any (· ∈ C) then Rhs.noWrite y r && Rhs.noMove y r
    else !(Pat.names pat).any (· ∈ C) || Stmt.keepsSrc y (.let_ m pat t r)
  | .assign pl r =>
    if (Place.names pl).any (· ∈ C) then Stmt.keepsSrc y (.assign pl r)
    else !(Rhs.names r).any (· ∈ C) || (Rhs.noWrite y r && Rhs.noMove y r)
  | s => !(Stmt.names s).any (· ∈ C) || Stmt.declKeepsSrc y s

/-- A `match` reads its scrutinee before an arm runs, so an arm on a name of `C` (`on`) keeps `y`
while its binders, which carry the scrutinee's borrows (`Stmt.carryArms`), are still to be read,
and no longer (#3814). -/
def Stmt.borrowLastArms (p : Prog) (J : JpCarry) (K : JpBad) (later : List String) (on : Bool)
    (C : List String) (y : String) : List (Pat × Block) → Bool
  | [] => true
  | (q, b) :: rest =>
    !(Pat.names q).contains y &&
      Block.borrowKeeps p (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K)
        (later ++ jpsNames (blockJps b)) (C ++ if on then Pat.names q else []) y b &&
      Stmt.borrowLastArms p J K later on C y rest

/-- No `jump` in the statement runs a join point body that may write or move `y` while a name of
`C` it is lent (`K`) is still to be read. The body runs with the argument's borrows (#3144), so it
may not touch `y` while it reads a parameter a name of `C` is passed to; and when the body reads a
name of `C` it does not bind, or a name of `C`, or one the body assigns a borrow of one to, is
still to be read where the body ends normally, it may not touch `y` at all (#3134). The run goes on
after the statement of the join point's block that holds the `jump` (`Ref.RunJp`): for a join
point a block within the statement declares, `M` gives the names read from there; for any other,
`R0`. `R` are the names read after the statement. A join point's declaration runs nothing: its
body runs at each `jump` to it. -/
def Stmt.jumpsKeep (p : Prog) (J : JpCarry) (K : JpBad) (C R0 R : List String)
    (M : List (String × List String)) (y : String) : Stmt → Bool
  | .jump k as =>
    match J.lookup k, K.lookup k with
    | some (ps, _), some i =>
      if ((M.lookup k).getD R0).any (· ∈ C ++ Stmt.carries p J C (.jump k as)) ||
          i.free.any (· ∈ C) then
        !i.writes.contains y
      else (ps.zip as).all fun
        | (q, .var x) => !(C.contains x && i.bad.contains (q, y))
        | _ => true
    | _, _ => true
  | .if_ _ t e =>
    Block.jumpsKeep p (Block.jpCarry p J t ++ J) (Block.jpBad p J K t ++ K) C R0 R (blockJpNames t) M y t &&
      Block.jumpsKeep p (Block.jpCarry p J e ++ J) (Block.jpBad p J K e ++ K) C R0 R (blockJpNames e) M y e
  | .match_ a arms =>
    Stmt.jumpsKeepArms p J K ((Atom.names a).any (· ∈ C)) C R0 R M y arms
  | .loop l b =>
    let J' := Block.jpCarry p J b ++ J
    if Block.backEdge l b then
      Block.jumpsKeep p J' (Block.jpBad p J K b ++ K)
        (loopCarries p J' b ((Block.names b).length + 1) C.eraseDups) R0 (R ++ Block.names b) (blockJpNames b) M y b
    else Block.jumpsKeep p J' (Block.jpBad p J K b ++ K) C R0 R (blockJpNames b) M y b
  | .par bs => Stmt.jumpsKeepBranches p J K C R0 (R ++ Stmt.namesBranches bs) M y bs
  | _ => true

/-- `R` are the names read after the block, and `own` its join points. -/
def Block.jumpsKeep (p : Prog) (J : JpCarry) (K : JpBad) (C R0 R own : List String)
    (M : List (String × List String)) (y : String) : Block → Bool
  | [] => true
  | s :: ss =>
    Stmt.jumpsKeep p J K C R0 (Block.names ss ++ R) (own.map (·, Block.names ss ++ R) ++ M) y s &&
      Block.jumpsKeep p J K (Stmt.carriesNext p J C s) R0 R own M y ss

/-- An arm's binders carry the scrutinee's borrows when it reads a name of `C` (`on`), as in
`Stmt.carryArms`. -/
def Stmt.jumpsKeepArms (p : Prog) (J : JpCarry) (K : JpBad) (on : Bool)
    (C R0 R : List String) (M : List (String × List String)) (y : String) :
    List (Pat × Block) → Bool
  | [] => true
  | (q, b) :: rest =>
    Block.jumpsKeep p (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K)
        (C ++ if on then Pat.names q else []) R0 R (blockJpNames b) M y b &&
      Stmt.jumpsKeepArms p J K on C R0 R M y rest

/-- Each branch is checked with what the earlier branches carried from `C` to outer names
(#3849). -/
def Stmt.jumpsKeepBranches (p : Prog) (J : JpCarry) (K : JpBad) (C R0 R : List String)
    (M : List (String × List String)) (y : String) : List Block → Bool
  | [] => true
  | b :: bs =>
    Block.jumpsKeep p (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K) C R0 R (blockJpNames b) M y b &&
      Stmt.jumpsKeepBranches p J K
        (C ++ (Block.carry p (Block.jpCarry p J b ++ J) [] true b).2.img C) R0 R M y bs

/-- The join points a block declares, each with its `JpInfo`: the pairs of a parameter and a
variable the body names, or that a join point it jumps to may not keep, that the body does not
keep while the parameter is still to be read (`Block.borrowKeeps`, with nothing read after the
body but the names of its own join points' bodies), and the names it reads and the variables it
writes or moves, with those of the join points it jumps to. As in `Block.jpCarry`, `J` and `K` are
those of the enclosing blocks: a body jumps to no join point of its own block. -/
def Block.jpBad (p : Prog) (J : JpCarry) (K : JpBad) : Block → JpBad
  | [] => []
  | .jp k ps b :: ss =>
    let qs := ps.map (·.1)
    let outs := ((Block.jumpsOut b).filter (· ∉ blockJpNames b)).filterMap K.lookup
    let ys := (Block.names b ++ K.flatMap fun e => e.2.bad.map (·.2) ++ e.2.writes).eraseDups
    (k, { bad := qs.flatMap fun q =>
            (ys.filter fun y =>
              !Block.borrowKeeps p (Block.jpCarry p J b ++ J) (Block.jpBad p J K b ++ K)
                (jpsNames (blockJps b)) [q] y b).map (q, ·)
          free := ((Block.names b).filter (· ∉ qs) ++ outs.flatMap (·.free)).eraseDups
          writes := ((Block.names b).filter (fun y => !(Block.noWrite y b && Block.noMove y b)) ++
            outs.flatMap (·.writes)).eraseDups }) :: Block.jpBad p J K ss
  | _ :: ss => Block.jpBad p J K ss
end

/-! ### Copies of a view that E402 follows -/

/-- A direct call of a function of the module, or a call through a variable: E402 follows what it
stores in its `inout` arguments (`Rhs.inoutCarry`), and `YanCore.Ref` passes them as the caller's
locations, so a view the callee stores there is the caller's entry. -/
def Call.known (p : Prog) (c : Call) : Bool := c.viaVar || (p.fns[c.callee]?).isSome

/-- A call that E402 follows a closure passed on through: a direct call of a function of the
module that fails with nothing that may carry a view and passes no closure that captures by
reference. A closure it is passed then reaches only the call's result (`Rhs.carried`) and its
`inout` arguments that may carry a view (`Rhs.inoutCarry`), each read by the callee's signature,
and E402 carries the closure's captures to both. A closure that captures by reference would let
the callee store it, or a view, in a captured variable, which neither reads (#3562). -/
def Call.followsClos (p : Prog) (c : Call) : Bool :=
  !c.viaVar && c.args.all (·.refCaps.isEmpty) && match p.fns[c.callee]? with
    | some f => f.fails.all (!·.mayCarry)
    | none => false

/-- An argument that may copy a variable that can hold a view: a closure capturing one, where
`follow` does not say that E402 follows the closure (`Call.followsClos`, in a `let`, an
assignment or a call statement), or one passed `inout` to a call that is not `Call.known`, where
the callee may store a view E402 does not follow (#3134). Making a closure copies none: a direct
call of it passes its captures as arguments (RFC 0121). -/
def Arg.mayCopy (vf : String → Bool) (known follow : Bool) : Arg → Bool
  | .clos _ caps => !follow && caps.any fun c => !vf c.2
  | a => !known && a.inoutVar?.any fun x => !vf x

def Rhs.mayCopy (p : Prog) (vf : String → Bool) (follow : Bool) : Rhs → Bool
  | .call c | .prop c | .try_ c => c.args.any (Arg.mayCopy vf (c.known p) (follow && c.followsClos p))
  | _ => false

/-- A call whose result's sources `Rhs.borrowSrcs` cannot name: one of a function that is neither
of the module nor a std view function. A std function on lists is not: its result carries its
arguments' borrows (`Rhs.items`), and `YanCore.Ref` reads a view in a list as the string it held,
a copy E402 follows (#3162). Nor is a call through a variable: its result borrows its arguments
and the closure (`Rhs.borrowSrcs`, `Rhs.carried`, #3906), and E402 follows both (#3134). -/
def Rhs.opaque (p : Prog) : Rhs → Bool
  | .call c | .prop c | .try_ c =>
    !c.viaVar && (p.fns[c.callee]?).isNone && (Rhs.viewSrc? (.call c)).isNone && (listOp? c.callee).isNone
  | _ => false

mutual
/-- The statement may copy a view where neither `Block.vsrcOk` nor E402 (`Fn.borrowErrors`)
follows the copy (`vf` says which variables hold no view): a `let` of a type that may hold a view
of a call whose sources are unknown (`Rhs.opaque`); an assignment of such a call to a variable
that may hold one, whole or a part of it, or an `inout` argument of one to a call that is not
`Call.known`; or a closure capturing one passed on in an `assert`, a `become` or a call that is not
`Call.followsClos`. A `break` that carries a view copies nothing: a loop has no value in the model
(`Sig.brk` carries none, and the elaborator emits no `break` value), #3134. An assignment to a part of a variable copies nothing E402
does not follow: the whole takes the part's borrows beside its own (`Stmt.carry`, #3562), and
neither does a closure passed on in a `let`, an assignment or a call statement of a call that is
`Call.followsClos` (#3562). -/
def Stmt.copies (p : Prog) (std vf : String → Bool) : Stmt → Bool
  | .let_ _ _ ty r => (!ty.viewFree std && Rhs.opaque p r) || Rhs.mayCopy p vf true r
  | .assign pl r => (!vf pl.root && Rhs.opaque p r) || Rhs.mayCopy p vf true r
  | .rhs r => Rhs.mayCopy p vf true r
  | .assert r => Rhs.mayCopy p vf false r
  | .if_ _ t e => Block.copies p std vf t || Block.copies p std vf e
  | .match_ _ arms => Stmt.copiesArms p std vf arms
  | .loop _ b | .jp _ _ b => Block.copies p std vf b
  | .become c => c.args.any (Arg.mayCopy vf (c.known p) false)
  | .par bs => Stmt.copiesBranches p std vf bs
  | _ => false

def Block.copies (p : Prog) (std vf : String → Bool) : Block → Bool
  | [] => false
  | s :: ss => Stmt.copies p std vf s || Block.copies p std vf ss

def Stmt.copiesArms (p : Prog) (std vf : String → Bool) : List (Pat × Block) → Bool
  | [] => false
  | (_, b) :: rest => Block.copies p std vf b || Stmt.copiesArms p std vf rest

def Stmt.copiesBranches (p : Prog) (std vf : String → Bool) : List Block → Bool
  | [] => false
  | b :: bs => Block.copies p std vf b || Stmt.copiesBranches p std vf bs
end

end YanCore
