import YanCore.Sem
import YanCore.Typing
import YanCore.Views

/-! The reference semantics of Yan-K (formal core, phase 2, T2).

`YanCore.Sem` gives `inout` its meaning by copy-in, copy-out: the callee works on its own copy
and the caller's variable takes the final value when the call ends. A compiler passes a pointer
instead. This file is that semantics. One store, `St.env`, holds every variable of every live
frame under its location `key n x` (frame `n`, name `x`). A frame renames its function's text so
each variable names its location: a `let` or `sink` parameter and every local get a location of
the frame's own, an `inout` parameter is the location of the caller's argument. A call writes the
caller's variable as it runs; nothing is copied back. Statements that call nothing run the same
functions as `YanCore.Sem`, on the renamed text.

A direct call passes a variable that may hold a view (`Prog.mv`) to an `inout` parameter of view
type that may too (`Param.viewIn`) by copy-in, copy-out, as `YanCore.Sem` does (`copies`): the
parameter gets a location of the callee's frame and the variable's entry, and when the call ends
normally or fails the variable takes the parameter's final value and re-points to its final entry
(`copyEnd`, #3134).

A `become` passes the frame's `inout` locations on by position, which is the pointer reading only
for the `become` that `Module.typeOk` accepts: each `inout` argument is the function's own
`inout` parameter in the same position. A parameter the frame got by copy has no such location:
the function it becomes gets the parameter's value in a frame of its own, and when it ends
normally or fails the parameter takes, as a copy, the final value of the parameter in its position
(`passEnd`, `becomeCopies`), which is what `YanCore.Sem` hands back for it. So does any other
`inout` parameter the frame got no location for. The function it becomes gets no entry for it: it
holds a copy there. The parameter drops its own entry when it takes the final value, so `Module.clean`
reads such a `become` as a re-point of the parameter, as it reads a direct call that passes it by
copy (`Stmt.noWriteK`, #3134). A `let` argument is passed as its value only, with no entry, so a
`let` parameter of view type passed on that way keeps its own entry: `Module.clean` reads the
`become` as leaving it (`Call.becLets`, #3134).

A call through a closure variable passes the captures first, as `YanCore.Sem` does; an argument
is passed as a pointer only where the lifted function declares its parameter `inout`
(`viaTargets`). An `inout` capture is a pointer where the closure was passed on by reference (RFC
0121 D3): a call of a function of the module that passes a closure with an `inout` capture
records, at the parameter's location, the closure's function and the locations of its captured
variables (`ptrBinds`). A call through that parameter passes those locations for the `inout`
captures (`ptrsAt`, `capTargets`), so the callee writes the caller's variables as it runs. Any
other `inout` capture gets a location of a new frame (`capFresh`, `capAlloc`). When the call
ends, the closure variable takes the final values of its `inout` captures (`closEnd`). A parameter
that may hold a view (`Param.viewIn`) gets no pointer, as an argument or as a capture: it is
passed by copy, as `YanCore.Sem` passes it through a closure the same way as in a direct call
(`viewMask`). When the call ends normally or fails, the location the call would have passed for
it, the argument's, the captured variable's or the new frame's, takes its final value
(`viewCopies`, `copyBackEnd`) before the closure takes its captures, as `YanCore.closRet` and
`YanCore.writeBack` write it back (#3134).

The pointers are not values. They live in `St.ptrs`, a side table of the store that only the two
call rules above touch: no expression reads it, no `Value` holds an entry, and its keys and the
locations it records are frame locations (`key`), which start with a NUL that no source name has.
So no program can make, copy, compare or print a pointer, and `YanCore.Sem` and `YanCore.Eval`
never look at the table. The closure value itself stays `.clos g cv`, the copy `YanCore.Sem`
passes.

`YanCore.T2` proves the two semantics agree on every module `Module.typeOk` accepts and
`Module.clean` passes. -/

namespace YanCore.Ref

/-- The location of variable `x` in frame `n`. No source name starts with a NUL, and the frame
number is a run of `a`s ended by a NUL, so distinct pairs have distinct locations. -/
def key (n : Nat) (x : String) : String := ⟨'\x00' :: (List.replicate n 'a' ++ '\x00' :: x.data)⟩

theorem unkey_key (n : Nat) (x : String) : unkey (key n x) = unkey x := by
  have h : ∀ m : Nat, (List.replicate m 'a' ++ '\x00' :: x.data).dropWhile (· == 'a') = '\x00' :: x.data := by
    intro m; induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih]
  simp only [unkey, key]
  rw [unkeyData]; split
  · rename_i xs hd; rw [h] at hd; cases hd; rfl
  · rename_i hn; exact absurd (h n) (hn _)

theorem mv_key (p : Prog) (n : Nat) (x : String) : p.mv (key n x) = p.mv x := by
  simp only [Prog.mv, unkey_key]

section
variable (p : Prog) (ρ : String → String)

/-- A bare name that is a nullary variant stays itself; any other name becomes its location. -/
def rn (x : String) : String := if p.nul x then x else ρ x

def Atom.ren : Atom → Atom
  | .var x => .var (rn p ρ x)
  | a => a

def Arg.ren : Arg → Arg
  | .val k a => .val k (Atom.ren p ρ a)
  | .cap n => .cap (rn p ρ n)
  | .clos f caps => .clos f (caps.map fun (k, x) => (k, rn p ρ x))

def Step.ren : Step → Step
  | .index a => .index (Atom.ren p ρ a)
  | s => s

def Place.ren (pl : Place) : Place := { root := rn p ρ pl.root, path := pl.path.map (Step.ren p ρ) }

/-- A call through a variable names the variable's location; any other callee is a function. -/
def Call.ren (c : Call) : Call :=
  { c with callee := if c.viaVar then rn p ρ c.callee else c.callee, args := c.args.map (Arg.ren p ρ) }

def Rhs.ren : Rhs → Rhs
  | .atom a => .atom (Atom.ren p ρ a)
  | .call c => .call (Call.ren p ρ c)
  | .prop c => .prop (Call.ren p ρ c)
  | .try_ c => .try_ (Call.ren p ρ c)
  | .ctor n fs => .ctor n (fs.map fun (f, a) => (f, Atom.ren p ρ a))
  | .tuple xs => .tuple (xs.map (Atom.ren p ρ))
  | .proj pl => .proj (Place.ren p ρ pl)
  | .copy pl => .copy (Place.ren p ρ pl)
  | .move pl => .move (Place.ren p ρ pl)
  | .closure f caps => .closure f (caps.map fun (k, x) => (k, rn p ρ x))

mutual
def Pat.ren : Pat → Pat
  | .bind x => .bind (rn p ρ x)
  | .ctor n fs r => .ctor n (Pat.renFields fs) r
  | .tuple qs => .tuple (Pat.renItems qs)
  | .alt a b => .alt (Pat.ren a) (Pat.ren b)
  | q => q

def Pat.renFields : List (String × Pat) → List (String × Pat)
  | [] => []
  | (f, q) :: rest => (f, Pat.ren q) :: Pat.renFields rest

def Pat.renItems : List Pat → List Pat
  | [] => []
  | q :: qs => Pat.ren q :: Pat.renItems qs
end

mutual
def Stmt.ren : Stmt → Stmt
  | .let_ m pat t r => .let_ m (Pat.ren p ρ pat) t (Rhs.ren p ρ r)
  | .assign pl r => .assign (Place.ren p ρ pl) (Rhs.ren p ρ r)
  | .if_ c t e => .if_ (Atom.ren p ρ c) (Block.ren t) (Block.ren e)
  | .match_ a arms => .match_ (Atom.ren p ρ a) (Stmt.renArms arms)
  | .loop l b => .loop l (Block.ren b)
  | .break_ l v => .break_ l (v.map (Atom.ren p ρ))
  | .jp k ps b => .jp k (ps.map fun (x, t) => (rn p ρ x, t)) (Block.ren b)
  | .jump k as => .jump k (as.map (Atom.ren p ρ))
  | .ret a => .ret (Atom.ren p ρ a)
  | .fail a => .fail (Atom.ren p ρ a)
  | .become c => .become (Call.ren p ρ c)
  | .par bs => .par (Stmt.renBranches bs)
  | .assert r => .assert (Rhs.ren p ρ r)
  | .rhs r => .rhs (Rhs.ren p ρ r)
  | s => s

def Block.ren : Block → Block
  | [] => []
  | s :: ss => Stmt.ren s :: Block.ren ss

def Stmt.renArms : List (Pat × Block) → List (Pat × Block)
  | [] => []
  | (q, b) :: rest => (Pat.ren p ρ q, Block.ren b) :: Stmt.renArms rest

def Stmt.renBranches : List Block → List Block
  | [] => []
  | b :: bs => Block.ren b :: Stmt.renBranches bs
end

end

/-- The locations a frame's `inout` parameters stand for, by position: the caller's arguments, but
one that may hold a view (`Prog.mv`) passed to a parameter that may too (`Param.viewIn`), which the
call passes by copy (`copies`, #3134). -/
def targets (p : Prog) (c : Call) (f : Fn) : List (Option String) :=
  (f.params.zip c.args).map fun
    | (q@{ conv := .inout, .. }, .val _ (.var k)) => if q.viewIn p && p.mv k then none else some k
    | _ => none

/-- The variables a direct call of `f` passes by copy-in, copy-out, each with its parameter's
location in frame `n`: one that may hold a view (`Prog.mv`) passed to an `inout` parameter that may
too (`Param.viewIn`). A pointer to it would let an assignment in the frame write it without
re-pointing its entry (#3134). -/
def copies (p : Prog) (n : Nat) (c : Call) (f : Fn) : List (String × String) :=
  (f.params.zip c.args).filterMap fun
    | (q, .val .inout (.var k)) => if q.viewIn p && p.mv k then some (k, key n q.name) else none
    | _ => none

/-- Frame `n` of `f` with `inout` locations `tgt`: each name to its location. -/
def frameRen (f : Fn) (tgt : List (Option String)) (n : Nat) (x : String) : String :=
  (((f.params.map (·.name)).zip tgt).lookup x).join.getD (key n x)

/-- The store a call starts from: a new frame number, and a location of the frame's own for each
parameter that is not `inout`, holding its argument. -/
def enter (f : Fn) (tgt : List (Option String)) (args : List Value) (st : St) : St :=
  { st with
    next := st.next + 1
    env := bindEnv (((f.params.zip args).zip tgt).filterMap fun
      | ((q, v), none) => some (key st.next q.name, v)
      | _ => none) st.env }

/-- The locations a call passes for parameters `ps`, by position, given the locations `ls` the
closure's captures already have (`ptrsAt`). -/
def capWith (g : Param → Option String → Option String) : List Param → List (Option String) → List (Option String)
  | [], _ => []
  | q :: qs, ls => g q ls.head?.join :: capWith g qs ls.tail

/-- An `inout` capture's location: the caller's, where it has one, else frame `n`'s. -/
def capLoc (n : Nat) (q : Param) (l : Option String) : Option String :=
  if q.conv == .inout then some (l.getD (key n q.name)) else none

/-- An `inout` capture with no location of the caller's gets one of frame `n`. -/
def capNew (n : Nat) (q : Param) (l : Option String) : Option String :=
  if q.conv == .inout && l.isNone then some (key n q.name) else none

/-- The locations of a closure call's `inout` captures, by position, for the first `k` parameters
of `f`: the captured variables themselves where the closure was passed on by reference (`ls`),
else locations of frame `n`. -/
def capTargets (n : Nat) (f : Fn) (k : Nat) (ls : List (Option String)) : List (Option String) :=
  capWith (capLoc n) (f.params.take k) ls

/-- Those of them that are locations of frame `n`. -/
def capFresh (n : Nat) (f : Fn) (k : Nat) (ls : List (Option String)) : List (Option String) :=
  capWith (capNew n) (f.params.take k) ls

/-- The locations a call through a closure passes on: an argument's location only where `f`
declares the parameter `inout` and the argument is passed `inout`. -/
def viaTargets (f : Fn) (k : Nat) (args : List Arg) : List (Option String) :=
  ((f.params.drop k).zip args).map fun (q, a) => if q.conv == .inout then a.inoutVar? else none

/-- The store a call through a closure of `f` with captures `cv` starts from: a new frame number
whose locations hold the `inout` captures that have no location of the caller's. -/
def capAlloc (f : Fn) (cv : List Value) (ls : List (Option String)) (st : St) : St :=
  { st with
    next := st.next + 1
    env := bindEnv (((capFresh st.next f cv.length ls).zip cv).filterMap fun (t, v) => t.map (·, v)) st.env }

/-- The capture locations recorded for the closure in `x` (`[]` when none are). -/
def ptrsAt (st : St) (x : String) : List (Option String) := ((st.ptrs[x]?).map (·.2)).getD []

/-- A closure argument that captures by reference: its function, and its captures as locations
by position, the captured variable's location where it is captured `inout` (RFC 0121 D3). -/
def Arg.ptrs? : Arg → Option (String × List (Option String))
  | .clos g caps =>
    if (Arg.clos g caps).refCaps.isEmpty then none
    else some (g, caps.map fun c => if c.1 == .inout then some c.2 else none)
  | _ => none

/-- What a call of `f` on `args` records: each parameter passed a closure that captures by
reference, at its location in frame `n`. -/
def ptrBinds (n : Nat) (f : Fn) (args : List Arg) : List (String × (String × List (Option String))) :=
  (f.params.zip args).filterMap fun (q, a) => (Arg.ptrs? a).map (key n q.name, ·)

def addPtrs (bs : List (String × (String × List (Option String)))) (st : St) : St :=
  { st with ptrs := bs.foldl (fun m b => m.insert b.1 b.2) st.ptrs }

mutual
/-- The strings a value holds, through its tuples' items and its variants' fields. -/
def _root_.YanCore.Value.strs : Value → List String
  | .str s => [s]
  | .tuple vs => Value.strsItems vs
  | .data _ fs => Value.strsFields fs
  | _ => []

def _root_.YanCore.Value.strsItems : List Value → List String
  | [] => []
  | v :: vs => Value.strs v ++ Value.strsItems vs

def _root_.YanCore.Value.strsFields : List (String × Value) → List String
  | [] => []
  | (_, v) :: fs => Value.strs v ++ Value.strsFields fs
end

/-- The only string item of a value: a string itself, or the only string a tuple or variant holds,
through nested tuples and variants (`Value.strs`). A location with a view entry holds a value with
one, the chars the entry covers: a view, or a one-view tuple or `Some` a `let` copied the view
into, `Some` inside a tuple among them (#3806 items 2, 8). -/
def _root_.YanCore.Value.strItem : Value → Option String
  | .str s => some s
  | .tuple vs =>
    match Value.strsItems vs with
    | [s] => some s
    | _ => none
  | .data _ fs =>
    match Value.strsFields fs with
    | [s] => some s
    | _ => none
  | _ => none

/-- What a view of `y` covers: `y`'s entry, or all of `y` when it has none. -/
def viewOf (st : St) (y : String) : Option (String × Nat × Nat) :=
  match st.views[y]? with
  | some e => some e
  | none =>
    match st.env[y]? with
    | some (.str s) => some (y, 0, s.length)
    | _ => none

/-- The entry an argument passes to parameter `q` of `f`: a variable's entry, where `q` is a `let`
parameter of view type, or an `inout` one passed by copy (`Param.viewIn`); what a view of the
variable covers, where `q` is a `let` parameter of type `Str` in `f`'s `from` clause
(`Fn.strFrom`). -/
def viewArgEnt (p : Prog) (f : Fn) (st : St) (q : Param) : Arg → Option (String × Nat × Nat)
  | .val _ (.var y) =>
    if q.viewLet then st.views[y]? else if f.strFrom q then viewOf st y
    else if q.viewIn p && p.mv y then st.views[y]? else none
  | _ => none

/-- What a call of `f` on `args` records in the view table (4.5): each `let` parameter of view
type passed a variable whose location has an entry gets that entry, and each `let` parameter of
type `Str` in the `from` clause passed a string variable gets an entry covering it, at its
location in frame `n`. The callee then reads the parameter through the table, at its source's
current value, which is a location of an older frame: it borrows the caller's string. An `inout`
parameter of view type passed by copy gets the entry of the variable passed (#3134). -/
def viewBinds (p : Prog) (n : Nat) (f : Fn) (args : List Arg) (st : St) : List (String × (String × Nat × Nat)) :=
  (f.params.zip args).filterMap fun (q, a) => (viewArgEnt p f st q a).map (key n q.name, ·)

/-- The sources of the entries a call of `f` on `args` records at the parameters `f`'s `from`
clause names: what a view `f` returns may cover, in the caller's store. -/
def fromSrcs (p : Prog) (f : Fn) (args : List Arg) (st : St) : List String :=
  (f.params.zip args).filterMap fun (q, a) =>
    if f.from_.contains q.name then (viewArgEnt p f st q a).map (·.1) else none

/-- The entry a direct call of `f` hands back with its value (4.5): the entry of the view `f`
returned, where `f` returns a view and the entry's source is one of the caller's that a `from`
parameter borrows; else none, and the caller holds a copy. -/
def retEntry (p : Prog) (f : Fn) (args : List Arg) (st : St) (e : Option (String × Nat × Nat)) :
    Option (String × Nat × Nat) :=
  if f.ret == tyName "StrView" then e.filter fun e => (fromSrcs p f args st).contains e.1 else none

/-- A result with the entry `e` handed back. -/
def _root_.YanCore.Res.setRview (e : Option (String × Nat × Nat)) : Res α → Res α
  | .ok a s => .ok a { s with rview := e }
  | .err x s => .err x { s with rview := e }

/-- The entry a `ret` hands back: the entry of the variable it returns. -/
def retView (st : St) : Atom → Option (String × Nat × Nat)
  | .var x => st.views[x]?
  | _ => none

/-- A `ret` hands back the returned variable's entry with its value; the other simple statements
leave the store as they found it. -/
def _root_.YanCore.Res.retMark : Stmt → Res Unit → Res Unit
  | .ret a, .err e s => .err e { s with rview := retView s a }
  | _, r => r

/-- What a call records in the view table: each entry, and at its location its source's version
plus one (`St.ver`), so the entry is live. -/
def addViews (bs : List (String × (String × Nat × Nat))) (st : St) : St :=
  { st with
    views := bs.foldl (fun m b => m.insert b.1 b.2) st.views
    ver := fun z => match (bs.reverse.lookup z) with
      | some e => st.ver e.1 + 1
      | none => st.ver z }

/-- The final values of a closure call's `inout` captures. -/
def capOuts (tc : List (Option String)) (st : St) : List (Option Value) :=
  tc.map (·.bind fun t => st.env[t]?)

/-- After a call through the closure of `g` in `x`, normal or failed: the closure takes the final
values of its `inout` captures, as in `YanCore.closRet`. -/
def closEnd (x g : String) (tc : List (Option String)) : Res Value → Res Value
  | .ok v s => (updateCaps x g (capOuts tc s) s).andThen fun _ => pure v
  | .err (.fail v) s => (updateCaps x g (capOuts tc s) s).andThen fun _ => throw (.fail v)
  | r => r

/-! ### Views read as pointers (4.5)

A view `let` that makes a view of a variable (`Rhs.viewSrc?`) records, at the location it binds,
the location of the view's source and the char range the view covers (`St.views`). A view of a
variable with no entry covers all of it; a slice of a view composes the view's entry, so every
entry points at a variable that is not a view. A direct call that passes a view with an entry to
a `let` parameter of type `StrView` records that entry at the parameter's new location
(`viewBinds`), so the callee reads the caller's source too. The std functions on views read each
view argument with an entry through the table, as the chars of its source's current value
(`viewArgs`). The
location still holds the chars the call returned, as in `YanCore.Sem`: `YanCore.T2` proves that a
clean module never writes a view or its source while the view is in use, so the two readings
agree. -/

/-- The chars of `s` from position `lo` to position `hi`. -/
def sub (s : String) (lo hi : Nat) : String := String.mk ((s.data.drop lo).take (hi - lo))

/-- The positions `slice_clamped` takes of a string of `n` chars (`sliceClamped`). -/
def clampR (n : Nat) (a b : Option Int) : Nat × Nat :=
  let norm := fun (i : Int) => if i < 0 then max 0 ((n : Int) + i) else min i n
  let lo := (a.map norm).getD 0
  let hi := (b.map norm).getD n
  (lo.toNat, (max lo hi).toNat)

/-- The entry a view `let` with right-hand side `.call c` records, from the store it starts in. -/
def viewEntry (p : Prog) (st : St) (c : Call) : Option (String × Nat × Nat) :=
  match (Rhs.call c).viewSrc? with
  | none => none
  | some y =>
    if c.callee == "std.text.view" then viewOf st y
    else
      match c.args with
      | [_, .val _ a, .val _ b] =>
        match atomValue p a st, atomValue p b st with
        | .ok va _, .ok vb _ =>
          match optInt? va, optInt? vb, viewOf st y with
          | some a, some b, some (src, lo, hi) => some (src, lo + (clampR (hi - lo) a b).1, lo + (clampR (hi - lo) a b).2)
          | _, _, _ => none
        | _, _ => none
      | _ => none

/-- The entry of `y` copied to `x` by a `let` of `pat` and `r` that copies a view into or out of a
one-view tuple (#3806 item 2): where the value the `let` binds at `x` has the same only string item
as `y`'s (`Value.strItem`), which is the view's chars. -/
def holdEntry (p : Prog) (st : St) (pat : Pat) (r : Rhs) (x y : String) :
    Option (String × (String × Nat × Nat)) :=
  match simpleRhs p r st with
  | .ok v _ =>
    match matchPat p pat v with
    | some bs =>
      if ((bindEnv bs st.env)[x]?).bind Value.strItem == (st.env[y]?).bind Value.strItem then
        st.views[y]?.map (x, ·)
      else none
    | none => none
  | .err _ _ => none

/-- The entry a `let` records, at the location it binds: a view a call makes, or the entry of the
view a `let` of type `StrView` copies, which the copy shares (4.5, #3134). A `let` of a one-view
tuple built from atoms copies the entry of the view at its view item to the tuple, and a tuple
pattern of a variable copies the variable's entry to the first name at an item of type `StrView`
that holds the variable's only string item (`Rhs.copySrcs`, `Pat.unpackPairs`, `holdEntry`, #3806
item 2); `Some { value: v }` of type `Option[StrView]` and
the pattern `Some { value: x }` of that type do the same. -/
def letEntry (p : Prog) (st : St) (ty : Ty) : Pat → Rhs → Option (String × (String × Nat × Nat))
  | .bind x, .call c => (viewEntry p st c).map (x, ·)
  | .bind x, .atom (.var y) => if ty == tyName "StrView" then st.views[y]?.map (x, ·) else none
  | .bind x, .tuple as =>
    match Rhs.copySrcs ty (.tuple as) with
    | [y] => holdEntry p st (.bind x) (.tuple as) x y
    | _ => none
  | .tuple ps, .atom (.var y) =>
    (Pat.unpackPairs ty (.tuple ps) (.atom (.var y))).findSome? fun xz => holdEntry p st (.tuple ps) (.atom (.var y)) xz.1 y
  | .bind x, .ctor n fs =>
    match Rhs.copySrcs ty (.ctor n fs) with
    | [y] => holdEntry p st (.bind x) (.ctor n fs) x y
    | _ => none
  | .ctor n fs rest, .atom (.var y) =>
    (Pat.unpackPairs ty (.ctor n fs rest) (.atom (.var y))).findSome? fun xz =>
      holdEntry p st (.ctor n fs rest) (.atom (.var y)) xz.1 y
  | _, _ => none

/-- The entry a `let` of a direct call records, from the result's store: the entry the call handed
back (`retEntry`), at the location it binds. -/
def callEntry (pat : Pat) (r : Rhs) (s : St) : Option (String × (String × Nat × Nat)) :=
  match pat, r with
  | .bind x, .call c => if c.viaVar then none else s.rview.map (x, ·)
  | _, _ => none

/-- The store with entry `e` made at `k`: `k` takes the version of `e`'s source plus one, or keeps
its own where that is higher, so a version never goes down and an entry made from `k` that a write
of `k` ended stays dead (#3701 item 1). -/
def stamp (k : String) (e : String × Nat × Nat) (st : St) : St :=
  { st with views := st.views.insert k e, ver := fun z => if z = k then max (st.ver k) (st.ver e.1 + 1) else st.ver z }

/-- A `let` that ended normally records its entry. -/
def _root_.YanCore.Res.record : Option (String × (String × Nat × Nat)) → Res Unit → Res Unit
  | some (k, e), .ok u s => .ok u (stamp k e s)
  | _, r => r

/-- The result with the entry at `k` taken off, however the run ended. -/
def _root_.YanCore.Res.eraseView (k : String) : Res α → Res α
  | .ok a s => .ok a { s with views := s.views.erase k }
  | .err e s => .err e { s with views := s.views.erase k }

/-! ### The loan table (RFC 0191 D5.2)

The view table is a table of loans. Each write of a location moves its version past every
version an entry's location or a written location has (`touch`), and an entry takes its source's
version plus one when it is made, or keeps a higher one (`stamp`, `addViews`). An entry is live
while its source's version stays below the version of the entry's location (`Live`): no write of
the source since the entry was made (`touch_kills`), since a view's location is never written
while it has an entry. A write that conflicts with a loan invalidates it, and reading an invalidated entry
has no rule: a std function on views, a direct call and a `ret` each need the entries they read
live (`LiveArgs`, `RetLive`). `YanCore.T2` proves a clean module never reads one. -/

/-- The highest version of an entry's location or of a location of `ks`. -/
def verTop (ks : List String) (st : St) : Nat :=
  max (st.views.fold (fun m k _ => max m (st.ver k)) 0) (ks.foldl (fun m z => max m (st.ver z)) 0)

/-- The store after a write of the locations `ks`: each one's version moves past `verTop`, so
every entry whose source is written is dead, whatever its location's version (#3701 item 1). -/
def touch (ks : List String) (st : St) : St :=
  { st with ver := fun z => if z ∈ ks then verTop ks st + 1 else st.ver z }

theorem le_foldl_max (f : String → Nat) : ∀ (l : List String) (a : Nat),
    a ≤ l.foldl (fun m z => max m (f z)) a ∧ ∀ z ∈ l, f z ≤ l.foldl (fun m z => max m (f z)) a
  | [], _ => ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max a (f y))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 z hz

theorem ver_le_top (ks : List String) (st : St) (z : String)
    (h : z ∈ ks ∨ (st.views[z]?).isSome) : st.ver z ≤ verTop ks st := by
  unfold verTop
  rcases h with h | h
  · exact Nat.le_trans ((le_foldl_max st.ver ks 0).2 z h) (Nat.le_max_right _ _)
  · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
    refine Nat.le_trans ?_ (Nat.le_max_left _ _)
    rw [Std.HashMap.fold_eq_foldl_toList]
    have hm : (z, e) ∈ st.views.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 he
    have := (le_foldl_max st.ver (st.views.toList.map Prod.fst) 0).2 z (List.mem_map.2 ⟨_, hm, rfl⟩)
    rwa [List.foldl_map] at this

/-- A write of a location moves its version up, and keeps every other. -/
theorem touch_ver (ks : List String) (st : St) (z : String) :
    st.ver z ≤ (touch ks st).ver z ∧ (z ∉ ks → (touch ks st).ver z = st.ver z) := by
  show st.ver z ≤ (if z ∈ ks then _ else _) ∧ (z ∉ ks → (if z ∈ ks then _ else _) = _)
  by_cases hz : z ∈ ks
  · rw [if_pos hz]; exact ⟨Nat.le_succ_of_le (ver_le_top ks st z (.inl hz)), fun h => absurd hz h⟩
  · rw [if_neg hz]; exact ⟨Nat.le_refl _, fun _ => rfl⟩

def _root_.YanCore.Res.touch (ks : List String) : Res α → Res α
  | .ok a s => .ok a (YanCore.Ref.touch ks s)
  | r => r

/-- `bindSt`, moving on the version of each location it writes. -/
def bindT (bs : List (String × Value)) (st : St) : St := touch (bs.map Prod.fst) (bindSt bs st)

/-- `letTail`, moving on the version of each location it binds. -/
def letTailT (p : Prog) (pat : Pat) (v : Value) : M Unit := fun st =>
  match matchPat p pat v with
  | some bs => .ok () (bindT bs st)
  | none => panic "unreachable" st

/-- `assignTail`, moving on the version of the variable it writes. -/
def assignTailT (pl : Place) (v : Value) : M Unit := fun st => (assignTail pl v st).touch [pl.root]

/-- An assignment that writes whole the location of a variable that may hold a view (`Prog.mv`),
from a view it makes (`Rhs.letSrcs`), re-points its entry: it drops the old entry once the
right-hand side has run, whether it ended normally or not, writes, and records the entry a `let`
of type `StrView` would (#3562 step 4b), unless that entry's source is the variable it writes:
`d = slice_clamped(let d, ..)` of a `d` with no entry leaves `d` with none, holding the chars the
call returned (#3701 item 3). Any other assignment writes. -/
def repoint (p : Prog) (st : St) (pl : Place) (r : Rhs) (r1 : Res Value) : Res Unit :=
  if pl.path.isEmpty && p.mv pl.root && !(Rhs.letSrcs p (tyName "StrView") r).isEmpty then
    ((r1.eraseView pl.root).andThen (assignTailT pl)).record
      (((letEntry p st (tyName "StrView") (.bind pl.root) r).or (callEntry (.bind pl.root) r r1.st)).filter
        fun ke => ke.2.1 != ke.1)
  else r1.andThen (assignTailT pl)

/-- After a direct call, the variable at `kz.1` it passed by copy to the parameter at `kz.2`
(`copies`): the variable takes the parameter's final value, drops its entry and, where the
parameter's final entry points at the source of an entry the call recorded (`srcs`) other than
the variable, re-points to it, as an assignment from a view does (`repoint`); else it has none and
holds a copy (#3134). -/
def copyOut (srcs : List String) (st : St) (kz : String × String) : St :=
  match st.env[kz.2]? with
  | none => st
  | some v =>
    let st' := touch [kz.1] { st with env := st.env.insert kz.1 v, views := st.views.erase kz.1 }
    match st.views[kz.2]? with
    | some e => if srcs.contains e.1 && e.1 != kz.1 then stamp kz.1 e st' else st'
    | none => st'

/-- After a direct call that ended normally or failed (R765): each variable it passed by copy
takes its parameter's final value, and its entry where `copyOut` keeps one. -/
def copyEnd (srcs : List String) (cs : List (String × String)) : Res Value → Res Value
  | .ok v s => .ok v (cs.foldl (copyOut srcs) s)
  | .err (.fail v) s => .err (.fail v) (cs.foldl (copyOut srcs) s)
  | r => r

/-- A call through a closure passes a parameter that may hold a view (`Param.viewIn`) by copy, as
`YanCore.Sem` passes every parameter: it gets no pointer, so it starts at its location in the new
frame, holding its argument or capture (#3134). -/
def viewMask (p : Prog) : List Param → List (Option String) → List (Option String)
  | q :: qs, t :: ts => (if q.viewIn p then none else t) :: viewMask p qs ts
  | _, ts => ts

/-- The copies a call through a closure makes when it ends, each with its parameter's location in
frame `m`: at each parameter passed by copy (`Param.viewIn`), the location the call would have
passed for it (`ts`), as `YanCore.closRet` and `YanCore.writeBack` write it back. -/
def viewCopies (p : Prog) (m : Nat) (ps : List Param) (ts : List (Option String)) : List (String × String) :=
  (ps.zip ts).filterMap fun (q, t) => if q.viewIn p then t.map (·, key m q.name) else none

/-- Location `kz.1` takes the final value of location `kz.2`, as a write does. -/
def copyBack (st : St) (kz : String × String) : St :=
  match st.env[kz.2]? with
  | none => st
  | some v => touch [kz.1] { st with env := st.env.insert kz.1 v }

/-- After a call through a closure that ended normally or failed: each copy it makes
(`viewCopies`, `copyBack`). -/
def copyBackEnd (cs : List (String × String)) : Res Value → Res Value
  | .ok v s => .ok v (cs.foldl copyBack s)
  | .err (.fail v) s => .err (.fail v) (cs.foldl copyBack s)
  | r => r

/-- A frame's location `kz.1` takes the final value of location `kz.2` as a copy: it drops its
entry. -/
def passOut (st : St) (kz : String × String) : St :=
  match st.env[kz.2]? with
  | none => st
  | some v => touch [kz.1] { st with env := st.env.insert kz.1 v, views := st.views.erase kz.1 }

/-- After a `become` that ended normally or failed: each `inout` parameter the frame got no
location for takes the final value of the parameter of the function it became in the same
position, which is what `YanCore.Sem` hands back for it (`becomeCopies`). -/
def passEnd (cs : List (String × String)) : Res Value → Res Value
  | .ok v s => .ok v (cs.foldl passOut s)
  | .err (.fail v) s => .err (.fail v) (cs.foldl passOut s)
  | r => r

/-- The locations a `become` from frame `ρ` of `f` with `inout` locations `tgt` to `g` in frame
`m` hands back: each `inout` parameter of `f` with no location (`tgt`), such as one passed by copy
(`Param.viewIn`), from the parameter of `g` in its position. -/
def becomeCopies (f : Fn) (tgt : List (Option String)) (ρ : String → String) (g : Fn) (m : Nat) :
    List (String × String) :=
  ((f.params.zip tgt).zip g.params).filterMap fun ((q, t), q') =>
    if q.conv == .inout && t.isNone then some (ρ q.name, key m q'.name) else none

/-- The map without the keys `ks`. -/
def eraseAll : List String → Std.HashMap String (String × Nat × Nat) → Std.HashMap String (String × Nat × Nat)
  | [], m => m
  | k :: ks, m => eraseAll ks (m.erase k)

theorem eraseAll_get : ∀ (ks : List String) (m : Std.HashMap String (String × Nat × Nat)) (k : String),
    (eraseAll ks m)[k]? = if k ∈ ks then none else m[k]?
  | [], _, _ => by simp [eraseAll]
  | a :: ks, m, k => by
    rw [eraseAll, eraseAll_get ks, Std.HashMap.getElem?_erase]
    by_cases h : k ∈ ks
    · simp [h]
    · by_cases e : a = k
      · subst e; simp
      · simp [h, e, Ne.symm e]

/-- The store with the view entries at `ks` taken off. -/
def dropViews (ks : List String) (st : St) : St := { st with views := eraseAll ks st.views }

/-- The views a loop body binds: their scope ends with the body, so their entries go at the back
edge (#3035). A join point body's views go the same way when it ends normally or jumps (#3806
item 6). -/
def loopDrops (p : Prog) (b : Block) : List String := (Block.locals b).filter (· ∈ vkeys (Block.vlets p b))

/-- The result with the view entries at `ks` taken off where the run ended normally. -/
def _root_.YanCore.Res.dropOk (ks : List String) : Res Unit → Res Unit
  | .ok u s => .ok u (dropViews ks s)
  | r => r

/-- The entry `e` at `k` is live: its source was not written since it was made. -/
def Live (st : St) (k : String) (e : String × Nat × Nat) : Prop := st.ver e.1 < st.ver k

/-- A write of an entry's source kills the entry, where its location is not written too. -/
theorem touch_kills (ks : List String) (st : St) (k : String) (e : String × Nat × Nat)
    (he : st.views[k]? = some e) (hs : e.1 ∈ ks) (hk : k ∉ ks) : ¬Live (touch ks st) k e := by
  have h1 := ver_le_top ks st k (.inr (by rw [he]; rfl))
  show ¬(if e.1 ∈ ks then _ else _) < (if k ∈ ks then _ else _)
  rw [if_pos hs, if_neg hk]; omega

/-- Every variable passed with a view entry has a live one. -/
def LiveArgs (st : St) (args : List Arg) : Prop :=
  ∀ k y e, Arg.val k (.var y) ∈ args → st.views[y]? = some e → Live st y e

/-- A `ret` of a variable with a view entry hands back a live one. -/
def RetLive (st : St) : Stmt → Prop
  | .ret (.var y) => ∀ e, st.views[y]? = some e → Live st y e
  | _ => True

/-- An argument read through the table: a view, a variable holding a string with an entry, is the
chars of its source. A variable whose source holds no string, which no clean run reaches, is read
as it is, and so is a tuple a view was copied into, which only carries the entry (#3806 item 2). -/
def viewArg (st : St) : Arg → Value → Value
  | .val _ (.var y), .str t =>
    match st.views[y]? with
    | some (src, lo, hi) =>
      match st.env[src]? with
      | some (.str s) => .str (sub s lo hi)
      | _ => .str t
    | none => .str t
  | _, v => v

/-- The arguments a built-in takes: a std function on views reads its view arguments through the
table. -/
def viewArgs (st : St) (c : Call) (vs : List Value) : List Value :=
  if strName c.callee then (c.args.zip vs).map fun (a, v) => viewArg st a v else vs

/-- No location a frame of `f` writes through, an `inout` parameter's or a by-reference capture's,
carries a variable that may hold a view (`Prog.mv`), nor does the parameter's name: an assignment
in the frame re-points no entry of the caller's. A body runs only then; `YanCore.T2` proves a clean
module always has it. -/
def TgtFree (p : Prog) (f : Fn) (tgt : List (Option String)) : Prop :=
  ∀ q k, (q, some k) ∈ f.params.zip tgt → p.mv k = false ∧ p.mv q.name = false

/-- The arm a value selects, with its pattern: `selectArm`, keeping the pattern. -/
def selectArmQ (p : Prog) (arms : List (Pat × Block)) (v : Value) : Option (Pat × List (String × Value) × Block) :=
  arms.findSome? fun (q, b) => (matchPat p q v).map (q, ·, b)

theorem selectArm_q (p : Prog) : ∀ (arms : List (Pat × Block)) (v : Value),
    selectArm p arms v = (selectArmQ p arms v).map fun t => (t.2.1, t.2.2)
  | [], _ => rfl
  | (q, b) :: arms, v => by
    simp only [selectArm, selectArmQ, List.findSome?_cons]
    cases matchPat p q v with
    | none => exact selectArm_q p arms v
    | some bs => rfl

mutual

inductive InvokeLoop : Prog → List (Option String) → Fn → List Value → St → Res Value → Prop
  | requiresErr :
      CheckAll p (enter f tgt args st) (f.requires.map (Rhs.ren p (frameRen f tgt st.next))) (.err e s) →
      InvokeLoop p tgt f args st (.err e.escape s)
  | body : TgtFree p f tgt →
      CheckAll p (enter f tgt args st) (f.requires.map (Rhs.ren p (frameRen f tgt st.next))) (.ok () s) →
      ExecBlock p s (Block.ren p (frameRen f tgt st.next) f.body) r →
      AfterBody p tgt f (frameRen f tgt st.next) r.sig r.st r' →
      InvokeLoop p tgt f args st r'

inductive AfterBody : Prog → List (Option String) → Fn → (String → String) → Option Sig → St → Res Value → Prop
  | become : p.fns[g]? = some g' → InvokeLoop p tgt g' gargs st r →
      AfterBody p tgt f ρ (some (.become g gargs)) st (passEnd (becomeCopies f tgt ρ g' st.next) r)
  | becomeUnknown : p.fns[g]? = none →
      AfterBody p tgt f ρ (some (.become g gargs)) st (.err (.unsupported s!"become to `{g}`") st)
  | ret : (sig = none ∨ ∃ v, sig = some (.ret v)) →
      CheckAll p { st with env := st.env.insert (rn p ρ "out") (retValue sig) }
        (f.ensures.map (Rhs.ren p ρ)) r →
      AfterBody p tgt f ρ sig st ((r.elim (fun e => throw e.escape) fun _ => pure (retValue sig)).setRview
        (if sig.isSome then st.rview else none))
  | abort : s.plain → AfterBody p tgt f ρ (some s) st (.err s.escape st)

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
  | builtin : evalArgs p c.args st = .ok vs s → c.viaVar = false → (strName c.callee → LiveArgs s c.args) →
      builtin c (viewArgs s c vs) = some act → CallFn p st c (act { s with rview := none })
  | unknown : evalArgs p c.args st = .ok vs s → c.viaVar = false → builtin c vs = none →
      p.fns[c.callee]? = none → CallFn p st c (.err (.unsupported s!"call to `{c.callee}`") s)
  | fn : evalArgs p c.args st = .ok vs s → c.viaVar = false → builtin c vs = none →
      p.fns[c.callee]? = some f → LiveArgs s c.args →
      InvokeLoop p (targets p c f) f vs (addViews (viewBinds p s.next f c.args s) (addPtrs (ptrBinds s.next f c.args) s)) r →
      CallFn p st c (copyEnd ((viewBinds p s.next f c.args s).map (·.2.1)) (copies p s.next c f)
        (r.setRview (retEntry p f c.args s r.st.rview)))
  | closNone : evalArgs p c.args st = .ok vs s → c.viaVar = true → closAt s c.callee = none →
      CallFn p st c (.err (.unsupported s!"`{c.callee}` is not a closure") s)
  | closUnknown : evalArgs p c.args st = .ok vs s → c.viaVar = true → closAt s c.callee = some (g, cv) →
      closFn p g cv.length c.args = none → CallFn p st c (.err (.unsupported s!"closure of `{g}`") s)
  | clos : evalArgs p c.args st = .ok vs s → c.viaVar = true → closAt s c.callee = some (g, cv) →
      closFn p g cv.length c.args = some f →
      InvokeLoop p (viewMask p f.params (capTargets s.next f cv.length (ptrsAt s c.callee) ++ viaTargets f cv.length c.args))
        f (cv ++ vs) (capAlloc f cv (ptrsAt s c.callee) s) r →
      CallFn p st c (closEnd c.callee g (capTargets s.next f cv.length (ptrsAt s c.callee))
        (copyBackEnd (viewCopies p (s.next + 1) f.params
          (capTargets s.next f cv.length (ptrsAt s c.callee) ++ viaTargets f cv.length c.args)) r))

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

/-- A join point body runs where a `jump` reaches it. When it ends normally or jumps, the view
entries of the names it binds go (`loopDrops`), as their scope ends with the body; a read of such a
name later reads the chars its location holds, as `YanCore.Sem` does (#3806 item 6). -/
inductive RunJp : Prog → List (String × (List String × Block)) → St → String → List Value → Res Unit → Prop
  | unknown : jps.lookup k = none → RunJp p jps st k args (.err (.jump k args) st)
  | done : jps.lookup k = some (ps, body) → ExecBlock p (bindT (ps.zip args) st) body r →
      r.jump? = none → RunJp p jps st k args (r.dropOk (loopDrops p body))
  | jump : jps.lookup k = some (ps, body) →
      ExecBlock p (bindT (ps.zip args) st) body (.err (.jump k' a') s) →
      RunJp p jps (dropViews (loopDrops p body) s) k' a' r → RunJp p jps st k args r

inductive ExecStmt : Prog → St → Stmt → Res Unit → Prop
  | let_ : EvalRhs p st r r1 →
      ExecStmt p st (.let_ m pat t r)
        ((r1.andThen (letTailT p pat)).record ((letEntry p st t pat r).or (callEntry pat r r1.st)))
  | assign : EvalRhs p st r r1 → ExecStmt p st (.assign pl r) (repoint p st pl r r1)
  | ifErr : (atomValue p c >>= asBool) st = .err e s → ExecStmt p st (.if_ c t el) (.err e s)
  | ifTrue : (atomValue p c >>= asBool) st = .ok true s → ExecBlock p s t r →
      ExecStmt p st (.if_ c t el) r
  | ifFalse : (atomValue p c >>= asBool) st = .ok false s → ExecBlock p s el r →
      ExecStmt p st (.if_ c t el) r
  | matchErr : atomValue p a st = .err e s → ExecStmt p st (.match_ a arms) (.err e s)
  | matchArm : atomValue p a st = .ok v s → selectArmQ p arms v = some (q, bs, b) → p.armLet a q = none →
      ExecBlock p (bindT bs s) b r → ExecStmt p st (.match_ a arms) r
  | matchLet : atomValue p a st = .ok v s → selectArmQ p arms v = some (q, bs, b) → p.armLet a q = some xy →
      ExecBlock p s (p.armB a q b) r → ExecStmt p st (.match_ a arms) r
  | matchNone : atomValue p a st = .ok v s → selectArm p arms v = none →
      ExecStmt p st (.match_ a arms) (.err (.panic "unreachable") s)
  | loop : LoopIter p st l body r → ExecStmt p st (.loop l body) r
  | par : ExecPar p st bs r → ExecStmt p st (.par bs) r
  | assert : EvalRhs p st r r1 → ExecStmt p st (.assert r) (r1.andThen assertTail)
  | rhs : EvalRhs p st r r1 → ExecStmt p st (.rhs r) (r1.andThen fun _ => pure ())
  | simple : s.compound = false → RetLive st s → ExecStmt p st s ((simpleStmt p s st).retMark s)

/-- A loop runs its body again from the store its back edge leaves: the view entries of the
names the body binds go (`loopDrops`), as their scope ends with the body. A view a later run binds
again gets a fresh entry; until then a read of that name reads the chars its location holds, as
`YanCore.Sem` does (#3035). -/
inductive LoopIter : Prog → St → String → Block → Res Unit → Prop
  | again : ExecBlock p st body r1 → loopStep l r1 = .ok true s → LoopIter p (dropViews (loopDrops p body) s) l body r →
      LoopIter p st l body r
  | exit : ExecBlock p st body r1 → loopStep l r1 = .ok false s → LoopIter p st l body (.ok () s)
  | err : ExecBlock p st body r1 → loopStep l r1 = .err e s → LoopIter p st l body (.err e s)

inductive ExecPar : Prog → St → List Block → Res Unit → Prop
  | nil : ExecPar p st [] (.ok () st)
  | err : ExecBlock p st b (.err e s) → ExecPar p st (b :: bs) (.err e s)
  | ok : ExecBlock p st b (.ok () s) → ExecPar p s bs r → ExecPar p st (b :: bs) r

end

/-- A module's run under the reference semantics. -/
inductive RunsTo : Module → Outcome × Array String → Prop
  | noMain : (Prog.ofModule m).fns["main"]? = none → RunsTo m (.unsupported "no `fn main`", #[])
  | main : (Prog.ofModule m).fns["main"]? = some f →
      InvokeLoop (Prog.ofModule m) (f.params.map fun _ => none) f (mainArgs f) {} r →
      RunsTo m (outcome r)

end YanCore.Ref
