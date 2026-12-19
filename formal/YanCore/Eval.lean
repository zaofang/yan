import Std.Data.HashMap
import YanCore.Syntax

/-! An executable semantics for Yan-K (formal core, phases 0 and 1).

It states the meaning the spec gives, not the Rust implementation's:
- `inout` is copy-in, copy-out (mutable value semantics, 4.1): the callee works on its own value
  and the caller's variable takes the final value when the call returns, including on failure.
- `par` runs its branches in source order (the `sequential` handler, 9.1); the lowest failing
  branch wins (9.2) and later branches do not run.
- panics are immediate (8.3); R380 permits an implementation to raise them later.

Every recursive function takes fuel and stops with `Sig.outOfFuel` when it runs out, so all of
them are total and the proofs can unfold them. `runMain` uses fuel no test can exhaust.
`YanCore.Sem` gives the inductive semantics; `YanCore.Equiv` proves the two equal. -/

namespace YanCore

inductive Value where
  | int (n : Int)
  | float (f : Float)
  | bool (b : Bool)
  | str (s : String)
  | unit
  | data (name : String) (fields : List (String × Value))
  | tuple (items : List Value)
  | cap (name : String)
  /-- a closure: its lifted function and the values of its captures, in order -/
  | clos (fn : String) (caps : List Value)
  /-- a `List[T]`: its items, in order -/
  | list (items : List Value)
  deriving Inhabited

/-- Abrupt completion of a statement. -/
inductive Sig where
  | ret (v : Value)
  | fail (v : Value)
  | panic (kind : String)
  | brk (label : String)
  | cont (label : String)
  | jump (name : String) (args : List Value)
  | become (callee : String) (args : List Value)
  | unsupported (what : String)
  /-- the fuel ran out; never caught, so it reaches the top unchanged -/
  | outOfFuel
  deriving Inhabited

abbrev Env := Std.HashMap String Value

structure St where
  env : Env := {}
  out : Array String := #[]
  /-- the next frame number; only `YanCore.Ref` uses it -/
  next : Nat := 0
  /-- where a parameter holds a closure that captures by reference: the closure's function and
  the locations of its captures, by position; only `YanCore.Ref` uses it -/
  ptrs : Std.HashMap String (String × List (Option String)) := {}
  /-- where a variable holds a view read as a pointer: the location of its source and the char
  range it covers; only `YanCore.Ref` uses it -/
  views : Std.HashMap String (String × Nat × Nat) := {}
  /-- the view entry a `ret` or a direct call hands back with the value it returns: what a view
  returned `from` a parameter covers of its source; only `YanCore.Ref` uses it -/
  rview : Option (String × Nat × Nat) := none
  /-- each location's version (RFC 0191 D5.2): a write moves it on, and a view's location takes
  its source's version plus one when the entry is made, so the entry is live while its source's
  version stays below its own; only `YanCore.Ref` uses it -/
  ver : String → Nat := fun _ => 0

/-- The result of running an action from a state. -/
inductive Res (α : Type) where
  | ok (a : α) (s : St)
  | err (e : Sig) (s : St)

/-- State and abrupt completion. A caught signal keeps the state it was raised in. -/
def M (α : Type) : Type := St → Res α

namespace M

@[inline] protected def pure (a : α) : M α := fun s => .ok a s

@[inline] protected def bind (x : M α) (f : α → M β) : M β := fun s =>
  match x s with
  | .ok a s' => f a s'
  | .err e s' => .err e s'

instance : Monad M where
  pure := M.pure
  bind := M.bind

instance : MonadStateOf St M where
  get := fun s => .ok s s
  set s' := fun _ => .ok () s'
  modifyGet f := fun s => .ok (f s).1 (f s).2

instance : MonadExceptOf Sig M where
  throw e := fun s => .err e s
  tryCatch x h := fun s =>
    match x s with
    | .ok a s' => .ok a s'
    | .err e s' => h e s'

@[simp] theorem pure_apply (a : α) (s : St) : (pure a : M α) s = .ok a s := rfl
@[simp] theorem bind_apply (x : M α) (f : α → M β) (s : St) :
    (x >>= f) s = (match x s with | .ok a s' => f a s' | .err e s' => .err e s') := rfl
@[simp] theorem throw_apply (e : Sig) (s : St) : (throw e : M α) s = .err e s := rfl
@[simp] theorem tryCatch_apply (x : M α) (h : Sig → M α) (s : St) :
    (tryCatch x h : M α) s = (match x s with | .ok a s' => .ok a s' | .err e s' => h e s') := rfl
@[simp] theorem map_apply (f : α → β) (x : M α) (s : St) :
    (f <$> x) s = (match x s with | .ok a s' => .ok (f a) s' | .err e s' => .err e s') := rfl
@[simp] theorem get_apply (s : St) : (get : M St) s = .ok s s := rfl
@[simp] theorem modify_apply (f : St → St) (s : St) : (modify f : M Unit) s = .ok () (f s) := rfl

end M

/-- Continue a result with an action, passing an abrupt completion through. -/
def Res.andThen (r : Res α) (k : α → M β) : Res β :=
  match r with
  | .ok a s => k a s
  | .err e s => .err e s

structure Prog where
  fns : Std.HashMap String Fn
  shapes : Std.HashMap String (List String)

def unsupported {α} (what : String) : M α := throw (.unsupported what)
def panic {α} (kind : String) : M α := throw (.panic kind)

/-- Integer types and their ranges (3.2). -/
def intRange : String → Option (Int × Int)
  | "i8" => some (-2^7, 2^7 - 1) | "i16" => some (-2^15, 2^15 - 1)
  | "i32" => some (-2^31, 2^31 - 1) | "i64" => some (-2^63, 2^63 - 1)
  | "i128" => some (-2^127, 2^127 - 1)
  | "u8" => some (0, 2^8 - 1) | "u16" => some (0, 2^16 - 1) | "u32" => some (0, 2^32 - 1)
  | "u64" => some (0, 2^64 - 1) | "u128" => some (0, 2^128 - 1)
  | _ => none

/-- `a / b` as the correctly rounded f64 (3.4, SQ21). Exact quotient bits plus a sticky bit,
then one rounding by the hardware conversion. -/
def divRound (a b : Int) : Float :=
  if a == 0 then 0 else
  let neg := decide (a < 0) != decide (b < 0)
  let n := a.natAbs
  let d := b.natAbs
  -- pick k with 2^63 <= n * 2^k / d < 2^64, so the quotient has exactly 64 bits
  let quo := fun (k : Int) => if k >= 0 then (n * 2 ^ k.toNat, d) else (n, d * 2 ^ k.natAbs)
  let k0 : Int := 63 - ((Nat.log2 n : Int) - (Nat.log2 d : Int))
  let k := match quo k0 with
    | (x, y) => if x / y >= 2 ^ 64 then k0 - 1 else if x / y < 2 ^ 63 then k0 + 1 else k0
  let (x, y) := quo k
  let q := if x % y == 0 then x / y else (x / y) ||| 1
  let f := Float.scaleB (UInt64.toFloat q.toUInt64) (-k)
  if neg then -f else f

/-- `a / 0` as IEEE division of the converted operands (3.4, R1395): +∞, −∞ or the canonical
(positive quiet) NaN, never a panic. -/
def divZero (a : Int) : Float :=
  if a > 0 then Float.ofBits 0x7FF0000000000000
  else if a < 0 then Float.ofBits 0xFFF0000000000000
  else Float.ofBits 0x7FF8000000000000

def floorDiv (a b : Int) : Int := Int.fdiv a b
def floorMod (a b : Int) : Int := Int.fmod a b

/-! ### String views (4.5)

A `StrView` is read as its chars: `view` of a `Str` is its chars, a slice is the chars it
covers, and `of_view` (`copy v`) is the same chars as a `Str`. So a view is a value here, the
copy the elaborator once made; `from` says which parameters a returned view borrows, and
`YanCore.Views` checks it. Positions count chars, and `slice_clamped` clamps as a `Str` slice does
(R1412): a negative bound counts from the end, a missing one is the start or the end. -/

/-- The std functions on string views, by their Yan Core names. -/
def strName (name : String) : Bool :=
  name == "std.text.view" || name == "std.text.of_view" || name == "std.str_slices.char_count" ||
    name == "std.str_slices.slice_clamped"

/-- A slice bound: `Some { value: i }` or `None`. -/
def optInt? : Value → Option (Option Int)
  | .data "Some" [("value", .int i)] => some (some i)
  | .data "None" [] => some none
  | _ => none

/-- The chars of `s` from `a` to `b`, clamped as `s[a:b]` is. -/
def sliceClamped (s : String) (a b : Option Int) : String :=
  let n : Int := s.length
  let norm := fun (i : Int) => if i < 0 then max 0 (n + i) else min i n
  let lo := (a.map norm).getD 0
  let hi := (b.map norm).getD n
  String.mk ((s.data.drop lo.toNat).take (hi - lo).toNat)

/-- A std function on string views, applied. -/
def strOp (name : String) (args : List Value) : M Value :=
  if name == "std.str_slices.char_count" then
    match args with
    | [.str s] => pure (.int s.length)
    | _ => unsupported s!"{name} arguments"
  else if name == "std.str_slices.slice_clamped" then
    match args with
    | [.str s, a, b] =>
      match optInt? a, optInt? b with
      | some a, some b => pure (.str (sliceClamped s a b))
      | _, _ => unsupported s!"{name} bounds"
    | _ => unsupported s!"{name} arguments"
  else
    match args with
    | [.str s] => pure (.str s)
    | _ => unsupported s!"{name} arguments"

/-! ### Lists

A `List[T]` is its items. The reader names each std function on lists with its element type,
`std.list.new[T]`, and reads `std.list.append[T](inout xs, sink v)` as `xs =
std.list.append[T](let xs, let v)` and `let x: T = xs[i]` as `let x: T = std.list.at[T](let xs, let
i)` (`Parse.lean`), so every function on lists takes its arguments by `let` and returns a value. -/

/-- The operation and the element type of a std function on lists the reader named
`std.list.op[T]`. -/
def listOp? (name : String) : Option (String × String) :=
  if name.startsWith "std.list." && name.endsWith "]" then
    match ((name.drop 9).dropRight 1).splitOn "[" with
    | op :: e :: rest => some (op, "[".intercalate (e :: rest))
    | _ => none
  else none

/-- The start and length of `[a:b]` in `n` items, clamped as `sliceClamped` is. -/
def clampRange (n : Int) (a b : Option Int) : Int × Int :=
  let norm := fun (i : Int) => if i < 0 then max 0 (n + i) else min i n
  let lo := (a.map norm).getD 0
  let hi := (b.map norm).getD n
  (lo, max 0 (hi - lo))

/-- A unique view of a list (4.5): the start and length of the items it covers in its source,
which the reader names at each use (`Parse.lean`). -/
def mutViewOf (lo len : Int) : Value := .data "std.MutView" [("lo", .int lo), ("len", .int len)]

/-- The binary search `yan` runs for `bisect_left` (`right` false) and `bisect_right`
(`keyed.rs`): halve `[lo, hi)` at `mid`, going right when the item at `mid` is below `x` (`right`:
at or below). Each step narrows the range, so `fuel` of the list's length is enough. -/
def bisectGo (xs : List Int) (x : Int) (right : Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let y := xs.getD mid 0
      if y < x || (right && y == x) then bisectGo xs x right fuel (mid + 1) hi
      else bisectGo xs x right fuel lo mid
    else lo

/-- `bisect_left` or `bisect_right` of `x` in the items of a view of `i64`s: on a sorted view the
first index whose item is not below `x` (`right`: above `x`), and on any view what `yan`'s search
gives. The reader passes only views of `i64`; an item of another kind reads as 0. -/
def bisect (xs : List Value) (x : Int) (right : Bool) : Int :=
  let ys := xs.map fun | .int i => i | _ => 0
  bisectGo ys x right ys.length 0 ys.length

/-- Whether an item of a view of `i64`s equals `x`, as `count` and `contains` in yan's std
(`core/slices.yag`, `y == x` for `T: Eq`) test it. The reader passes only views of `i64`; an item
of another kind equals nothing. -/
def itemEq (x : Int) : Value → Bool
  | .int i => i == x
  | _ => false

/-- A std function on lists, applied: `new`, `append` (the list with one more item), `at` (an
item; `bounds` panics outside the list) and `len`. A shared view of a list, `View[T]`, is a copy of
its items: `view`, `v_len`, `v_at`, `v_slice`, `v_exact` (`slice_exact`, which panics with
`bounds` unless `0 <= a <= b <= len`, R499), `v_bisl` and `v_bisr` (`bisect_left` and
`bisect_right` of an `i64` with no key, `bisect`), `v_count` and `v_has` (`count` and `contains`
of an `i64`: how many items equal it, and whether any does, `itemEq`). A unique view, `MutView[T]`, is the range it covers
(`mutViewOf`), and its source comes as an argument: `mut_view`, `mv_len`, `mv_slice`, `mv_at`,
`mv_set` (the source with the item set) and `mv_view` (a shared view of its items). -/
def listFn (op : String) (args : List Value) : Option (M Value) :=
  if op == "new" then
    some (match args with
      | [] => pure (.list [])
      | _ => unsupported "std.list.new arguments")
  else if op == "append" then
    some (match args with
      | [.list xs, v] => pure (.list (xs ++ [v]))
      | _ => unsupported "std.list.append arguments")
  else if op == "at" then
    some (match args with
      | [.list xs, .int i] =>
        if i < 0 then panic "bounds" else
        match xs[i.toNat]? with
        | some v => pure v
        | none => panic "bounds"
      | _ => unsupported "list indexing arguments")
  else if op == "len" then
    some (match args with
      | [.list xs] => pure (.int xs.length)
      | _ => unsupported "std.list.len arguments")
  else if op == "view" then
    some (match args with
      | [.list xs] => pure (.list xs)
      | _ => unsupported "std.list.view arguments")
  else if op == "v_len" then
    some (match args with
      | [.list xs] => pure (.int xs.length)
      | _ => unsupported "std.slices.len arguments")
  else if op == "v_at" then
    some (match args with
      | [.list xs, .int i] =>
        if i < 0 then panic "bounds" else
        match xs[i.toNat]? with
        | some v => pure v
        | none => panic "bounds"
      | _ => unsupported "view indexing arguments")
  else if op == "v_slice" then
    some (match args with
      | [.list xs, a, b] =>
        match optInt? a, optInt? b with
        | some a, some b =>
          pure (.list ((xs.drop (clampRange xs.length a b).1.toNat).take (clampRange xs.length a b).2.toNat))
        | _, _ => unsupported "std.slices.slice_clamped bounds"
      | _ => unsupported "std.slices.slice_clamped arguments")
  else if op == "mut_view" then
    some (match args with
      | [.list xs] => pure (mutViewOf 0 xs.length)
      | _ => unsupported "std.list.mut_view arguments")
  else if op == "mv_len" then
    some (match args with
      | [.data "std.MutView" [("lo", .int _), ("len", .int n)]] => pure (.int n)
      | _ => unsupported "std.mut_slices.len arguments")
  else if op == "mv_slice" then
    some (match args with
      | [.data "std.MutView" [("lo", .int lo), ("len", .int n)], a, b] =>
        match optInt? a, optInt? b with
        | some a, some b => pure (mutViewOf (lo + (clampRange n a b).1) (clampRange n a b).2)
        | _, _ => unsupported "std.mut_slices.slice_clamped bounds"
      | _ => unsupported "std.mut_slices.slice_clamped arguments")
  else if op == "mv_at" then
    some (match args with
      | [.list xs, .data "std.MutView" [("lo", .int lo), ("len", .int n)], .int i] =>
        if i < 0 || n <= i || lo + i < 0 then panic "bounds" else
        match xs[(lo + i).toNat]? with
        | some v => pure v
        | none => panic "bounds"
      | _ => unsupported "unique view indexing arguments")
  else if op == "mv_set" then
    some (match args with
      | [.list xs, .data "std.MutView" [("lo", .int lo), ("len", .int n)], .int i, v] =>
        if i < 0 || n <= i || lo + i < 0 || xs.length <= lo + i then panic "bounds" else
        pure (.list (xs.set (lo + i).toNat v))
      | _ => unsupported "unique view assignment arguments")
  else if op == "mv_view" then
    some (match args with
      | [.list xs, .data "std.MutView" [("lo", .int lo), ("len", .int n)]] =>
        pure (.list ((xs.drop lo.toNat).take n.toNat))
      | _ => unsupported "std.mut_slices.view arguments")
  else if op == "v_exact" then
    some (match args with
      | [.list xs, .int a, .int b] =>
        if a < 0 || b < a || xs.length < b then panic "bounds" else
        pure (.list ((xs.drop a.toNat).take (b - a).toNat))
      | _ => unsupported "std.slices.slice_exact arguments")
  else if op == "v_bisl" then
    some (match args with
      | [.list xs, .int x] => pure (.int (bisect xs x false))
      | _ => unsupported "std.slices.bisect_left arguments")
  else if op == "v_bisr" then
    some (match args with
      | [.list xs, .int x] => pure (.int (bisect xs x true))
      | _ => unsupported "std.slices.bisect_right arguments")
  else if op == "v_count" then
    some (match args with
      | [.list xs, .int x] => pure (.int (xs.countP (itemEq x)))
      | _ => unsupported "std.slices.count arguments")
  else if op == "v_has" then
    some (match args with
      | [.list xs, .int x] => pure (.bool (xs.any (itemEq x)))
      | _ => unsupported "std.slices.contains arguments")
  else none

def intrinsic (name : String) (args : List Value) : Option (M Value) :=
  if name == "exclusive_check" then
    some (match args with
      | [.int a, .int b] => if a == b then panic "exclusivity" else pure .unit
      | _ => unsupported "exclusive_check on non-integers")
  else if name == "not_bool" then
    match args with
    | [.bool a] => some (pure (.bool !a))
    | _ => none
  else if strName name then some (strOp name args)
  else
  match listOp? name with
  | some (op, _) => listFn op args
  | none =>
  match name.splitOn "_" |>.reverse with
  | [] => none
  | ty :: rest =>
    let op := "_".intercalate rest.reverse
    match intRange ty, args with
    | some (lo, hi), [.int a, .int b] =>
      let checked := fun (r : Int) => if lo <= r && r <= hi then pure (Value.int r) else panic "overflow"
      match op with
      | "add_checked" => some (checked (a + b))
      | "sub_checked" => some (checked (a - b))
      | "mul_checked" => some (checked (a * b))
      | "floordiv" => some (if b == 0 then panic "div_zero" else checked (floorDiv a b))
      | "mod" => some (if b == 0 then panic "div_zero" else checked (floorMod a b))
      | "div" => some (pure (.float (if b == 0 then divZero a else divRound a b)))
      | "eq" => some (pure (.bool (a == b))) | "ne" => some (pure (.bool (a != b)))
      | "lt" => some (pure (.bool (a < b))) | "le" => some (pure (.bool (a <= b)))
      | "gt" => some (pure (.bool (a > b))) | "ge" => some (pure (.bool (a >= b)))
      | _ => none
    | none, [.float a, .float b] =>
      if ty != "f64" then none else
      match op with
      | "add" => some (pure (.float (a + b))) | "sub" => some (pure (.float (a - b)))
      | "mul" => some (pure (.float (a * b))) | "div" => some (pure (.float (a / b)))
      | "eq" => some (pure (.bool (a == b))) | "ne" => some (pure (.bool (a != b)))
      | "lt" => some (pure (.bool (a < b))) | "le" => some (pure (.bool (a <= b)))
      | "gt" => some (pure (.bool (a > b))) | "ge" => some (pure (.bool (a >= b)))
      | _ => none
    | none, [.bool a, .bool b] =>
      if ty != "bool" then none else
      match op with
      | "and" => some (pure (.bool (a && b))) | "or" => some (pure (.bool (a || b)))
      | "eq" => some (pure (.bool (a == b))) | "ne" => some (pure (.bool (a != b)))
      | _ => none
    | _, _ => none

def litValue : Lit → Value
  | .int n => .int n | .float f => .float f | .bool b => .bool b | .str s => .str s | .unit => .unit

def litEq : Lit → Value → Bool
  | .int n, .int m => n == m
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .unit, .unit => true
  | .float a, .float b => a == b
  | _, _ => false

def getVar (x : String) : M Value := do
  match (← get).env[x]? with
  | some v => return v
  | none => throw (.unsupported s!"unbound `{x}`")

def setVar (x : String) (v : Value) : M Unit := modify fun s => { s with env := s.env.insert x v }

def bindEnv (bs : List (String × Value)) (env : Env) : Env :=
  bs.foldl (fun e (x, v) => e.insert x v) env

def bindAll (bs : List (String × Value)) : M Unit :=
  modify fun s => { s with env := bindEnv bs s.env }

def restoreEnv (saved : Env) : M Unit := modify fun s => { s with env := saved }

def readPath : Value → List Step → M Value
  | v, [] => pure v
  | .data _ fs, .field f :: rest =>
    match fs.lookup f with
    | some v => readPath v rest
    | none => unsupported s!"no field `{f}`"
  | _, .index _ :: _ => unsupported "indexing"
  | _, _ => unsupported "projection of a non-record"

def writePath : Value → List Step → Value → M Value
  | _, [], new => pure new
  | .data n fs, .field f :: rest, new => do
    match fs.lookup f with
    | some v =>
      let v' ← writePath v rest new
      return .data n (fs.map fun (g, w) => if g == f then (g, v') else (g, w))
    | none => unsupported s!"no field `{f}`"
  | _, _, _ => unsupported "assignment through a non-record"

def atomValue (p : Prog) : Atom → M Value
  | .lit l => pure (litValue l)
  | .var x => do
    match (← get).env[x]? with
    | some v => return v
    | none =>
      -- a nullary constructor written as a bare name
      if p.shapes[x]? == some [] then return .data x [] else unsupported s!"unbound `{x}`"

mutual
/-- Match `v` against `pat`, returning the bindings. A bare name that is a nullary variant is
that variant, not a binding. -/
def matchPat (p : Prog) : Pat → Value → Option (List (String × Value))
  | .wild, _ => some []
  | .lit l, v => if litEq l v then some [] else none
  | .bind x, v =>
    if p.shapes[x]? == some [] then
      match v with | .data n _ => if n == x then some [] else none | _ => none
    else some [(x, v)]
  | .ctor n fs _, .data m vs => if n != m then none else matchFields p fs vs
  | .tuple qs, .tuple vs => if qs.length != vs.length then none else matchItems p qs vs
  | .alt a b, v => (matchPat p a v).orElse fun _ => matchPat p b v
  | _, _ => none

def matchFields (p : Prog) : List (String × Pat) → List (String × Value) → Option (List (String × Value))
  | [], _ => some []
  | (f, q) :: rest, vs => do
    let v ← vs.lookup f
    let a ← matchPat p q v
    let b ← matchFields p rest vs
    return a ++ b

def matchItems (p : Prog) : List Pat → List Value → Option (List (String × Value))
  | q :: qs, v :: vs => do
    let a ← matchPat p q v
    let b ← matchItems p qs vs
    return a ++ b
  | _, _ => some []
end

def asBool (v : Value) : M Bool :=
  match v with | .bool b => pure b | _ => unsupported "condition is not a bool"

/-- A closure's value: the values of its captures, read when it is created (RFC 0121). -/
def closValue (f : String) (caps : List (Conv × String)) : M Value := do
  return .clos f (← caps.mapM fun (_, x) => getVar x)

def evalArgs (p : Prog) (args : List Arg) : M (List Value) :=
  args.mapM fun
    | .val _ a => atomValue p a
    | .cap n => getVar n
    | .clos f caps => closValue f caps

/-- Write back the by-reference captures of a closure passed on to their variables (D3). A
callee that put another closure in the parameter hands back captures that are not these
variables, so they keep their values. -/
def writeCaps (caps : List (Conv × String)) (vs : List Value) : M Unit :=
  (caps.zip vs).forM fun
    | ((.inout, x), v) => setVar x v
    | _ => pure ()

def writeBack (args : List Arg) (outs : List (Option Value)) : M Unit :=
  (args.zip outs).forM fun
    | (.val .inout (.var x), some v) => setVar x v
    | (.clos g caps, some (.clos g' vs)) => if g' == g then writeCaps caps vs else pure ()
    | _ => pure ()

/-- The values of `f`'s `inout` parameters, by position. -/
def inoutVals (f : Fn) : M (List (Option Value)) :=
  f.params.mapM fun q => if q.conv == .inout then some <$> getVar q.name else pure none

/-- The right-hand sides that call nothing. -/
def simpleRhs (p : Prog) : Rhs → M Value
  | .atom a => atomValue p a
  | .ctor n fs => do return .data n (← fs.mapM fun (f, a) => do return (f, ← atomValue p a))
  | .tuple xs => do return .tuple (← xs.mapM (atomValue p))
  | .proj pl | .copy pl | .move pl => do readPath (← getVar pl.root) pl.path
  | .closure f caps => closValue f caps
  | .call _ | .prop _ | .try_ _ => unsupported "a call where none was expected"

def Stmt.isJp : Stmt → Bool
  | .jp .. => true
  | _ => false

/-- The join points a block declares. -/
def blockJps (b : Block) : List (String × (List String × Block)) :=
  b.filterMap fun | .jp n ps body => some (n, (ps.map (·.1), body)) | _ => none

/-- The first arm whose pattern matches, with its bindings. -/
def selectArm (p : Prog) (arms : List (Pat × Block)) (v : Value) : Option (List (String × Value) × Block) :=
  arms.findSome? fun (q, b) => (matchPat p q v).map (·, b)

/-- How a function body that ended normally or with `ret` returns: the `ret` value or unit. -/
def retValue : Option Sig → Value
  | some (.ret v) => v
  | _ => .unit

/-- How a signal leaves the function it was raised in. A `break`, `continue`, jump, `ret` or
`become` belongs to the function, so one that leaves it is an error, not a signal for the
caller. -/
def Sig.escape : Sig → Sig
  | .brk _ | .cont _ | .jump .. | .ret _ | .become .. => .unsupported "a signal escaped its function"
  | s => s

/-- Leave a function whose body or contract clause ended with `s` (not `ret`, `become` or out of
fuel). A failure carries the final values of the `inout` parameters so the caller can write them
back. Any other signal leaves at once: a panic raised in a callee's frame must not read this
frame's variables. -/
def abort {α} (f : Fn) (saved : Env) (s : Sig) : M α := do
  match s with
  | .fail v =>
    let outs ← inoutVals f
    restoreEnv saved
    throw (.fail (.data "__fail" [("value", v), ("outs", .tuple (outs.map (·.getD .unit)))]))
  | s => restoreEnv saved; throw s.escape

/-- Return from a function after its `ensures` clauses held. -/
def leave (f : Fn) (saved : Env) (v : Value) : M (Value × List (Option Value)) := do
  let outs ← inoutVals f
  restoreEnv saved
  return (v, outs)

/-- The handler a call puts around the callee: a failure writes back `inout` arguments. -/
def failHandler (c : Call) (f : Fn) : Sig → M (Value × List (Option Value))
  | .fail (.data "__fail" [("value", v), ("outs", .tuple outs)]) => do
    writeBack c.args (f.params.zip outs |>.map fun (q, o) => if q.conv == .inout then some o else none)
    throw (.fail v)
  | s => throw s

/-- After a call returns: write back the `inout` arguments, then yield the result. -/
def callRet (c : Call) (r : Value × List (Option Value)) : M Value := do
  writeBack c.args r.2
  return r.1

/-- The closure a variable holds: its lifted function and captures. -/
def closAt (st : St) (x : String) : Option (String × List Value) :=
  match st.env[x]? with
  | some (.clos f vs) => some (f, vs)
  | _ => none

/-- Each value replaced by its final value, where it has one. -/
def mergeOuts : List Value → List (Option Value) → List Value
  | v :: vs, o :: os => o.getD v :: mergeOuts vs os
  | vs, _ => vs

/-- Replace the by-reference captures of the closure of `g` in `x` with their final values. -/
def updateCaps (x g : String) (outs : List (Option Value)) : M Unit := do
  match (← get).env[x]? with
  | some (.clos f vs) => if f == g then setVar x (.clos f (mergeOuts vs outs)) else pure ()
  | _ => pure ()

/-- The handler a call through a closure puts around it: a failure writes back the `inout`
arguments and the by-reference captures (R765). -/
def closFailHandler (c : Call) (g : String) (f : Fn) (k : Nat) : Sig → M (Value × List (Option Value))
  | .fail (.data "__fail" [("value", v), ("outs", .tuple outs)]) => do
    let os := f.params.zip outs |>.map fun (q, o) => if q.conv == .inout then some o else none
    writeBack c.args (os.drop k)
    updateCaps c.callee g (os.take k)
    throw (.fail v)
  | s => throw s

/-- The final values of `f`'s `inout` parameters, by position; none for the others. A `become`
in the callee hands back the final values of the last function's parameters, so only the
positions `f` declares `inout` are written back. -/
def inoutOuts (f : Fn) (outs : List (Option Value)) : List (Option Value) :=
  (f.params.zip outs).map fun (q, o) => if q.conv == .inout then o else none

/-- After a call through a closure of `f` with `k` captures returns: write back the `inout`
arguments and the by-reference captures, then yield the result. -/
def closRet (c : Call) (g : String) (f : Fn) (k : Nat) (r : Value × List (Option Value)) : M Value := do
  writeBack c.args ((inoutOuts f r.2).drop k)
  updateCaps c.callee g ((inoutOuts f r.2).take k)
  return r.1

/-- The lifted function of a closure of `g` with `k` captures, called on `args`: only when it
takes that many parameters. -/
def closFn (p : Prog) (g : String) (k : Nat) (args : List Arg) : Option Fn :=
  (p.fns[g]?).filter fun f => k + args.length == f.params.length

/-- A built-in callee: `std.io.print` or an intrinsic. -/
def builtin (c : Call) (vs : List Value) : Option (M Value) :=
  if c.callee == "std.io.print" then
    some (match vs with
      | [.cap _, .str s] => do modify fun st => { st with out := st.out.push s }; return .unit
      | _ => unsupported "std.io.print arguments")
  else intrinsic c.callee vs

/-- `become` to `c` is to a function of the program, not through a closure. -/
def becomeOk (p : Prog) (c : Call) : Bool :=
  !c.viaVar && !(intrinsic c.callee []).isSome && p.fns.contains c.callee

/-- The statements that run no block or call. -/
def simpleStmt (p : Prog) : Stmt → M Unit
  | .break_ l _ => throw (.brk l)
  | .continue_ l => throw (.cont l)
  | .jump k args => do throw (.jump k (← args.mapM (atomValue p)))
  | .ret a => do throw (.ret (← atomValue p a))
  | .fail a => do throw (.fail (← atomValue p a))
  | .become c =>
    if becomeOk p c then do throw (.become c.callee (← evalArgs p c.args))
    else unsupported "become to a non-function"
  | .unreachable => panic "unreachable"
  | _ => pure ()

def tryOk (v : Value) : Value := .data "Ok" [("value", v)]

def tryHandler : Sig → M Value
  | .fail e => pure (.data "Err" [("error", e)])
  | s => throw s

def loopHandler (l : String) : Sig → M Bool
  | .brk l' => if l' == l then pure false else throw (.brk l')
  | .cont l' => if l' == l then pure true else throw (.cont l')
  | sig => throw sig

mutual

/-- Run `f` on `args` from a fresh frame; `saved` is the caller's frame. A `become` in the body
continues with the new callee in the same call (R260). Returns the result and the final values
of the `inout` parameters, by position. -/
def invokeLoop : Nat → Prog → Env → Fn → List Value → M (Value × List (Option Value))
  | 0, _, _, _, _ => throw .outOfFuel
  | n+1, p, saved, f, args => do
    restoreEnv {}
    bindAll (f.params.map (·.name) |>.zip args)
    tryCatch (checkAll n p f.requires) (abort f saved)
    let sig ← tryCatch (do execBlock n p f.body; pure none) fun s => pure (some s)
    -- `afterBody`, inlined so that `become` is a self tail call, which compiles to a loop.
    match sig with
    | some .outOfFuel => throw .outOfFuel
    | some (.become g gargs) =>
      match p.fns[g]? with
      | some g' => invokeLoop n p saved g' gargs
      | none => do restoreEnv saved; unsupported s!"become to `{g}`"
    | some (.ret _) | none => do
      setVar "out" (retValue sig)
      tryCatch (checkAll n p f.ensures) (abort f saved)
      leave f saved (retValue sig)
    | some s => abort f saved s

/-- Each clause evaluates to `true`, or the run panics with kind `contract`. -/
def checkAll : Nat → Prog → List Rhs → M Unit
  | 0, _, _ => throw .outOfFuel
  | _+1, _, [] => pure ()
  | n+1, p, r :: rs => do
    let b ← evalRhs n p r >>= asBool
    if b then checkAll n p rs else panic "contract"

def callFn : Nat → Prog → Call → M Value
  | 0, _, _ => throw .outOfFuel
  | n+1, p, c => do
    let vs ← evalArgs p c.args
    if c.viaVar then
      match closAt (← get) c.callee with
      | none => unsupported s!"`{c.callee}` is not a closure"
      | some (g, cv) =>
        match closFn p g cv.length c.args with
        | none => unsupported s!"closure of `{g}`"
        | some f => do
          let saved := (← get).env
          tryCatch (invokeLoop n p saved f (cv ++ vs)) (closFailHandler c g f cv.length) >>= closRet c g f cv.length
    else
    match builtin c vs with
    | some r => r
    | none =>
      match p.fns[c.callee]? with
      | none => unsupported s!"call to `{c.callee}`"
      | some f => do
        let saved := (← get).env
        tryCatch (invokeLoop n p saved f vs) (failHandler c f) >>= callRet c

def evalRhs : Nat → Prog → Rhs → M Value
  | 0, _, _ => throw .outOfFuel
  | n+1, p, r =>
    match r with
    | .call c | .prop c => callFn n p c
    | .try_ c => tryCatch (tryOk <$> callFn n p c) tryHandler
    | r => simpleRhs p r

def execBlock : Nat → Prog → Block → M Unit
  | 0, _, _ => throw .outOfFuel
  | n+1, p, b => execSeq n p (blockJps b) b

/-- Run the statements of a block in order. A jump to one of its join points runs that join
point, then continues after the statement that jumped (R764). -/
def execSeq : Nat → Prog → List (String × (List String × Block)) → List Stmt → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | _+1, _, _, [] => pure ()
  | n+1, p, jps, s :: ss =>
    if s.isJp then execSeq n p jps ss else do
      tryCatch (execStmt n p s) fun
        | .jump k args => runJp n p jps k args
        | sig => throw sig
      execSeq n p jps ss

def runJp : Nat → Prog → List (String × (List String × Block)) → String → List Value → M Unit
  | 0, _, _, _, _ => throw .outOfFuel
  | n+1, p, jps, k, args =>
    match jps.lookup k with
    | none => throw (.jump k args)
    | some (ps, body) => do
      bindAll (ps.zip args)
      tryCatch (execBlock n p body) fun
        | .jump k' a' => runJp n p jps k' a'
        | sig => throw sig

def execStmt : Nat → Prog → Stmt → M Unit
  | 0, _, _ => throw .outOfFuel
  | n+1, p, s =>
    match s with
    | .let_ _ pat _ r => do
      let v ← evalRhs n p r
      match matchPat p pat v with
      | some bs => bindAll bs
      | none => panic "unreachable"
    | .assign pl r => do
      let v ← evalRhs n p r
      let old ← getVar pl.root
      let v' ← writePath old pl.path v
      setVar pl.root v'
    | .if_ c t e => do
      let b ← atomValue p c >>= asBool
      if b then execBlock n p t else execBlock n p e
    | .match_ a arms => do
      let v ← atomValue p a
      match selectArm p arms v with
      | some (bs, b) => do bindAll bs; execBlock n p b
      | none => panic "unreachable"
    | .loop l body => loopIter n p l body
    | .par bs => execPar n p bs
    | .assert r => do
      let b ← evalRhs n p r >>= asBool
      if b then pure () else panic "assert"
    | .rhs r => do let _ ← evalRhs n p r; pure ()
    | s => simpleStmt p s

def loopIter : Nat → Prog → String → Block → M Unit
  | 0, _, _, _ => throw .outOfFuel
  | n+1, p, l, body => do
    let again ← tryCatch (do execBlock n p body; pure true) (loopHandler l)
    if again then loopIter n p l body else pure ()

def execPar : Nat → Prog → List Block → M Unit
  | 0, _, _ => throw .outOfFuel
  | _+1, _, [] => pure ()
  | n+1, p, b :: bs => do execBlock n p b; execPar n p bs

end

/-- Finish a call whose body ended with `sig` (`none` when it ran off its end). `invokeLoop`
repeats this match inline; `YanCore.Step.invokeLoop_succ` proves the two agree. -/
def afterBody (n : Nat) (p : Prog) (saved : Env) (f : Fn) (sig : Option Sig) :
    M (Value × List (Option Value)) :=
  match sig with
  | some .outOfFuel => throw .outOfFuel
  | some (.become g gargs) =>
    match p.fns[g]? with
    | some g' => invokeLoop n p saved g' gargs
    | none => do restoreEnv saved; unsupported s!"become to `{g}`"
  | some (.ret _) | none => do
    setVar "out" (retValue sig)
    tryCatch (checkAll n p f.ensures) (abort f saved)
    leave f saved (retValue sig)
  | some s => abort f saved s

def Prog.ofModule (m : Module) : Prog :=
  { fns := m.fns.foldl (fun h f => h.insert f.name f) {}
    shapes := m.shapes.foldl (fun h s => h.insert s.name (s.fields.map (·.1))) {} }

/-- How a run ends, as the conformance runner sees it (24.1, 8.3, SQ23). -/
inductive Outcome where
  | ok
  | failed
  | panicked (kind : String)
  | unsupported (what : String)

def outcome : Res α → Outcome × Array String
  | .ok _ st => (.ok, st.out)
  | .err (.fail _) st => (.failed, st.out)
  | .err (.panic k) st => (.panicked k, st.out)
  | .err (.unsupported w) st => (.unsupported w, st.out)
  | .err .outOfFuel st => (.unsupported "out of fuel", st.out)
  | .err _ st => (.unsupported "a jump, break or continue escaped its target", st.out)

/-- The arguments `main` gets: its capabilities. -/
def mainArgs (f : Fn) : List Value := f.params.map fun q => if q.isCap then Value.cap q.name else .unit

/-- Run `main` with `fuel`. -/
def runMainN (fuel : Nat) (m : Module) : Outcome × Array String :=
  let p := Prog.ofModule m
  match p.fns["main"]? with
  | none => (.unsupported "no `fn main`", #[])
  | some f => outcome (invokeLoop fuel p {} f (mainArgs f) {})

/-- More fuel than any run that terminates in practice can use. -/
def bigFuel : Nat := 2 ^ 62

def runMain (m : Module) : Outcome × Array String := runMainN bigFuel m

end YanCore
