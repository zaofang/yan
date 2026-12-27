import YanCore.Syntax
import YanCore.Typing

/-! A reader for the Yan-K subset of the Yan Core text grammar (spec 3.5).
It is independent of the Rust parser on purpose: differential testing needs two readings. -/

namespace YanCore

inductive Tok where
  | ident (s : String)
  | int (n : Int)
  | float (text : String)
  | str (s : String)
  | sym (s : String)
  deriving Repr, BEq, Inhabited

structure Token where
  tok : Tok
  line : Nat
  deriving Inhabited

private def symbols : List String :=
  ["..=", "->", "=>", "..", "{", "}", "(", ")", "[", "]", ",", ":", "=", ".", "?", "|", "@", "'", "+", "*", "<"]

private def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The value of one hex digit; the Rust reader has already refused anything else (E100). -/
private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c ∧ c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def lex (src : String) : Except String (Array Token) := Id.run do
  let cs := src.toList.toArray
  let mut i := 0
  let mut line := 1
  let mut out : Array Token := #[]
  let ch := fun (k : Nat) => cs.getD k '\x00'
  while i < cs.size do
    let c := ch i
    if c == '\n' then
      line := line + 1; i := i + 1
    else if c.isWhitespace then
      i := i + 1
    else if c == '-' && ch (i+1) == '-' then
      while i < cs.size && ch i != '\n' do i := i + 1
    else if c.isDigit || (c == '-' && (ch (i+1)).isDigit) then
      let start := i
      i := i + 1
      while (ch i).isDigit || ch i == '_' do i := i + 1
      let mut isFloat := false
      if ch i == '.' && (ch (i+1)).isDigit then
        isFloat := true
        i := i + 1
        while (ch i).isDigit do i := i + 1
      if (ch i == 'e' || ch i == 'E') && ((ch (i+1)).isDigit || ((ch (i+1) == '-' || ch (i+1) == '+') && (ch (i+2)).isDigit)) then
        isFloat := true
        i := i + 2
        while (ch i).isDigit do i := i + 1
      let text := String.mk ((cs.extract start i).toList.filter (· != '_'))
      if isFloat then
        out := out.push ⟨.float text, line⟩
      else
        let n := if text.startsWith "-" then -((text.drop 1).toNat! : Int) else (text.toNat! : Int)
        out := out.push ⟨.int n, line⟩
    else if isIdentStart c then
      let start := i
      while isIdentChar (ch i) do i := i + 1
      out := out.push ⟨.ident (String.mk (cs.extract start i).toList), line⟩
    else if c == '"' then
      i := i + 1
      let mut s := ""
      while i < cs.size && ch i != '"' do
        if ch i == '\\' then
          -- Yan's escapes (spec 3.5, RFC 0162): `\xHH`, `\u{H}` and the single-character ones.
          let e := ch (i+1)
          if e == 'x' then
            s := s.push (Char.ofNat (hexVal (ch (i+2)) * 16 + hexVal (ch (i+3))))
            i := i + 4
          else if e == 'u' && ch (i+2) == '{' then
            let mut j := i + 3
            let mut v := 0
            while j < cs.size && ch j != '}' do
              v := v * 16 + hexVal (ch j)
              j := j + 1
            s := s.push (Char.ofNat v)
            i := j + 1
          else
            s := s.push (match e with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | '0' => '\x00' | x => x)
            i := i + 2
        else
          if ch i == '\n' then line := line + 1
          s := s.push (ch i); i := i + 1
      if i >= cs.size then return .error s!"line {line}: unterminated string"
      i := i + 1
      out := out.push ⟨.str s, line⟩
    else
      match symbols.find? (fun s => (s.toList.zipIdx.all fun (x, k) => ch (i+k) == x)) with
      | some s => out := out.push ⟨.sym s, line⟩; i := i + s.length
      | none => return .error s!"line {line}: unexpected character {c}"
  return .ok out

/-- The reader's position, and the closures it has lifted to functions so far (RFC 0121). -/
structure PS where
  pos : Nat := 0
  /-- the function being read, which names its closures -/
  home : String := ""
  count : Nat := 0
  lifted : Array Fn := #[]

abbrev P := ReaderT (Array Token) (StateT PS (Except String))

namespace P

def peekAt (k : Nat) : P (Option Token) := do
  return (← read)[(← get).pos + k]?

def peek : P (Option Tok) := return (← peekAt 0).map (·.tok)

def fail {α} (msg : String) : P α := do
  let line := ((← peekAt 0).map (·.line)).getD 0
  throw s!"line {line}: {msg}"

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

def next : P Tok := do
  match ← peek with
  | some t => advance; return t
  | none => fail "unexpected end of file"

def isSym (s : String) : P Bool := return (← peek) == some (.sym s)
def isKw (s : String) : P Bool := return (← peek) == some (.ident s)

def sym (s : String) : P Unit := do
  if ← isSym s then advance else fail s!"expected `{s}`"

def kw (s : String) : P Unit := do
  if ← isKw s then advance else fail s!"expected `{s}`"

def eatSym (s : String) : P Bool := do
  if ← isSym s then advance; return true else return false

def eatKw (s : String) : P Bool := do
  if ← isKw s then advance; return true else return false

def ident : P String := do
  match ← next with
  | .ident s => return s
  | _ => fail "expected a name"

def path : P String := do
  let mut p ← ident
  while (← isSym ".") && ((← peekAt 1).map (·.tok) matches some (Tok.ident _)) do
    advance; p := p ++ "." ++ (← ident)
  return p

/-- Try `p`; on failure rewind and return none. -/
def attempt {α} (p : P α) : P (Option α) := do
  let save ← get
  try some <$> p catch _ => do set save; return none

partial def sepBy {α} (close : String) (p : P α) : P (List α) := do
  let mut xs := #[]
  while !(← isSym close) do
    xs := xs.push (← p)
    if !(← eatSym ",") then break
  sym close
  return xs.toList

/-- Skip a balanced bracket group starting at the current opener. -/
partial def skipGroup : P Unit := do
  let close := match ← next with
    | .sym "(" => ")" | .sym "[" => "]" | .sym "{" => "}" | _ => ""
  while !(← isSym close) do
    match ← peek with
    | some (.sym "(") | some (.sym "[") | some (.sym "{") => skipGroup
    | _ => advance
  advance

end P

open P

def keywords : List String :=
  ["let", "var", "if", "else", "match", "loop", "break", "continue", "jp", "jump", "ret", "fail",
   "become", "par", "assert", "unreachable", "with", "comptime", "unsafe", "asm", "drop", "reuse",
   "yield", "fn", "record", "sum", "module", "try", "copy", "move", "cap", "inout", "sink"]

def literal : P (Option Lit) := do
  match ← peek with
  | some (.int n) => advance; return some (.int n)
  | some (.float t) =>
    advance
    -- digits, optional fraction, optional exponent: an exact decimal, rounded once
    let neg := t.startsWith "-"
    let t := if neg then t.drop 1 else t
    let (mant, expPart) := match t.splitOn "e" with
      | [m, e] => (m, e) | _ => match t.splitOn "E" with | [m, e] => (m, e) | _ => (t, "0")
    let (ip, fp) := match mant.splitOn "." with | [a, b] => (a, b) | _ => (mant, "")
    let digits := (ip ++ fp).toNat!
    let e : Int := (if expPart.startsWith "-" then -((expPart.drop 1).toNat! : Int)
      else ((expPart.dropWhile (· == '+')).toNat! : Int)) - fp.length
    let f := if e >= 0 then Float.ofScientific (digits * 10 ^ e.toNat) false 0
      else Float.ofScientific digits true e.natAbs
    return some (.float (if neg then -f else f))
  | some (.str s) => advance; return some (.str s)
  | some (.ident "true") => advance; return some (.bool true)
  | some (.ident "false") => advance; return some (.bool false)
  | some (.sym "(") =>
    if (← peekAt 1).map (·.tok) == some (.sym ")") then advance; advance; return some .unit
    return none
  | _ => return none

def atom : P Atom := do
  if let some l ← literal then return .lit l
  return .var (← ident)

partial def ty : P Ty := do
  let name ← path
  if ← isSym "[" then
    advance
    let args ← sepBy "]" (do
      match ← peek with
      | some (.int n) => advance; return .named (toString n) []
      | _ => ty)
    return .named name args
  if ← isSym "(" then
    advance
    let args ← sepBy ")" (do
      let k ← if ← eatKw "inout" then pure Conv.inout else if ← eatKw "sink" then pure Conv.sink
        else do let _ ← eatKw "let"; pure Conv.let_
      return (k, ← ty))
    if ← eatSym "->" then
      let r ← ty
      if ← eatKw "uses" then
        let _ ← ident
        while ← eatSym "," do let _ ← ident
      let fs ← if ← eatKw "fail" then failTy else pure []
      if name == "Fn" then return .fn args r fs
      return .named name (args.map (·.2) ++ [r])
    return .named name (args.map (·.2))
  return .named name []
where
  failTy : P (List Ty) := do
    let t ← ty
    if ← eatSym "|" then return t :: (← failTy)
    return [t]

def conv : P Conv := do
  if ← eatKw "let" then return .let_
  if ← eatKw "inout" then return .inout
  if ← eatKw "sink" then return .sink
  fail "expected `let`, `inout` or `sink`"

def arg : P Arg := do
  if ← eatKw "cap" then return .cap (← ident)
  let c ← conv
  return .val c (← atom)

def place : P Place := do
  let root ← ident
  let mut steps := #[]
  repeat
    if ← eatSym "." then steps := steps.push (.field (← ident))
    else if ← eatSym "[" then
      steps := steps.push (.index (← atom)); sym "]"
    else break
  return ⟨root, steps.toList⟩

/-- A std function on lists or list views keeps its element type in its name,
`std.list.new[T]` (`Ty.enc`), which `intrinsic` reads (`listOp?`) once the reader has named each
view function as a list one (`dCall`); one with a key type too keeps both, `[T;K]` (a `;`
since an encoded type may hold a `,`), which `viewCall` reads. Any other callee's type arguments are skipped. -/
def callTail (callee : String) : P Call := do
  let callee ← if ← isSym "[" then
      if callee.startsWith "std.list." || callee.startsWith "std.slices." ||
          callee.startsWith "std.mut_slices." then do
        advance
        let ts ← sepBy "]" ty
        if ts.isEmpty then fail "expected a type argument"
        pure s!"{callee}[{";".intercalate (ts.map Ty.enc)}]"
      else do skipGroup; pure callee
    else pure callee
  sym "("
  return { callee, args := ← sepBy ")" arg }

/-- A call written in the source. `std.list.append` takes its list `inout` (17), so it is read
only as the statement `listAppend` reads, which no `let` receiver passes (E404). -/
def srcCallTail (callee : String) : P Call := do
  let c ← callTail callee
  if c.callee.startsWith "std.list.append[" then
    fail "not supported yet: `std.list.append` other than as `std.list.append[T](inout xs, sink v)` statement"
  return c

/-- `std.list.append[T](inout xs, sink v)` as a statement, read as `xs = std.list.append[T](let xs,
let v)`: every std function on lists then takes its arguments by `let` (`listFn`). -/
def listAppend : P Stmt := do
  let p ← path
  if p != "std.list.append" then fail "not an append"
  let c ← callTail p
  match c.args with
  | [.val .inout (.var xs), .val .sink a] =>
    if (match a with | .var y => y == xs | _ => false) then fail "not supported yet: a list appended to itself"
    return .assign ⟨xs, []⟩ (.call { c with args := [.val .let_ (.var xs), .val .let_ a] })
  | _ => fail "not supported yet: `std.list.append` arguments"

/-- A read of a part of an item, `xs[i].f`, as two statements: the item read into a variable of
its own, `%item`, whose type `desugar` fills in, then the part read from it (`itemRead`). -/
def splitItem : Stmt → List Stmt
  | .let_ m q t (.proj ⟨xs, .index a :: s :: rest⟩) =>
    [.let_ false (.bind "%item") (tyName "?") (.proj ⟨xs, [.index a]⟩), .let_ m q t (.proj ⟨"%item", s :: rest⟩)]
  | .let_ m q t (.copy ⟨xs, .index a :: s :: rest⟩) =>
    [.let_ false (.bind "%item") (tyName "?") (.proj ⟨xs, [.index a]⟩), .let_ m q t (.copy ⟨"%item", s :: rest⟩)]
  | .assign pl (.proj ⟨xs, .index a :: s :: rest⟩) =>
    [.let_ false (.bind "%item") (tyName "?") (.proj ⟨xs, [.index a]⟩), .assign pl (.proj ⟨"%item", s :: rest⟩)]
  | .assign pl (.copy ⟨xs, .index a :: s :: rest⟩) =>
    [.let_ false (.bind "%item") (tyName "?") (.proj ⟨xs, [.index a]⟩), .assign pl (.copy ⟨"%item", s :: rest⟩)]
  | st => [st]

def call : P Call := do srcCallTail (← path)

def param : P Param := do
  let _ ← eatKw "comptime"
  if ← eatKw "cap" then
    let n ← ident; sym ":"
    return ⟨.let_, n, ← ty, true⟩
  let c ← conv
  let n ← ident; sym ":"
  return ⟨c, n, ← ty, false⟩

/-- The failure types after `fail`: `A | B | ...`. -/
partial def failTys : P (List Ty) := do
  let t ← ty
  if ← eatSym "|" then return t :: (← failTys)
  return [t]

partial def pat : P Pat := do
  let p ← one
  if ← eatSym "|" then return .alt p (← pat)
  return p
where
  one : P Pat := do
    if ← isSym "(" then
      if (← peekAt 1).map (·.tok) != some (.sym ")") then
        advance; return .tuple (← sepBy ")" pat)
    if let some l ← literal then
      if ← isSym "..=" then fail "not supported yet: range patterns"
      return .lit l
    let n ← path
    if n == "_" then return .wild
    if ← eatSym "{" then
      let mut fs := #[]
      let mut rest := false
      while !(← isSym "}") do
        if ← eatSym ".." then rest := true; break
        let f ← ident; sym ":"; fs := fs.push (f, ← pat)
        if !(← eatSym ",") then break
      sym "}"
      return .ctor n fs.toList rest
    return .bind n

def label : P String := do sym "'"; ident

def onSameLine : P Bool := do
  let s := (← get).pos; let toks ← read
  match toks[s - 1]?, toks[s]? with
  | some a, some b => return a.line == b.line
  | _, _ => return false

def pred : P Rhs := do
  match ← attempt call with
  | some c => return .call c
  | none => return .atom (← atom)

mutual
partial def rhs : P Rhs := do
  if ← eatKw "try" then return .try_ (← call)
  if ← eatKw "copy" then return .copy (← place)
  if ← eatKw "move" then return .move (← place)
  if let some l ← literal then return .atom (.lit l)
  if ← isSym "(" then
    advance; return .tuple (← sepBy ")" atom)
  if ← eatKw "fn" then return ← closure
  let save ← get
  let p ← path
  -- `f[T](...)` is a generic call; `xs[i]` is a place
  let isCall ← do
    if ← isSym "(" then pure true
    else if ← isSym "[" then
      let s ← get; skipGroup
      let r ← isSym "("; set s; pure r
    else pure false
  if isCall then
    let c ← srcCallTail p
    if ← eatSym "?" then
      if ← eatKw "via" then let _ ← path
      return .prop c
    return .call c
  if (← isSym "{") && (← do
      let t1 := (← peekAt 1).map (·.tok); let t2 := (← peekAt 2).map (·.tok)
      pure (t1 == some (.sym "}") || (t1 matches some (Tok.ident _)) && t2 == some (.sym ":"))) then
    advance
    let fields ← sepBy "}" (do let f ← ident; sym ":"; return (f, ← atom))
    return .ctor p fields
  if p.contains '.' || (← isSym "[") then
    set save; return .proj (← place)
  return .atom (.var p)

/-- A closure: its body becomes a function of the module whose first parameters are the
captures, named as the captured variables; `desugar` fills in their types (RFC 0121). -/
partial def closure : P Rhs := do
  sym "["
  let mut cs := #[]
  while !(← eatSym "]") do cs := cs.push (← conv, ← ident)
  let caps := cs.toList
  sym "("
  let ps ← sepBy ")" param
  sym "->"
  let ret ← ty
  if ← eatKw "uses" then
    let _ ← ident
    while ← eatSym "," do let _ ← ident
  let fails ← if ← eatKw "fail" then failTys else pure []
  let body ← block
  let st ← get
  let name := s!"{st.home}%closure{st.count}"
  let capPs := caps.map fun (k, x) => ({ conv := k, name := x, ty := .named "?" [], isCap := false } : Param)
  let f : Fn := { name, params := capPs ++ ps, ret, fails, requires := [], ensures := [], body }
  set { st with count := st.count + 1, lifted := st.lifted.push f }
  return .closure name caps

partial def block : P Block := do
  sym "{"
  let mut ss := #[]
  while !(← isSym "}") do ss := ss ++ splitItem (← stmt)
  sym "}"
  return ss.toList

partial def stmt : P Stmt := do
  match ← peek with
  | some (.ident "let") | some (.ident "var") =>
    let m := (← next) == Tok.ident "var"
    let p ← pat; sym ":"; let t ← ty; sym "="
    return .let_ m p t (← rhs)
  | some (.ident "if") =>
    advance
    let c ← atom; let t ← block
    let e ← if ← eatKw "else" then block else pure []
    return .if_ c t e
  | some (.ident "match") =>
    advance
    let s ← atom; sym "{"
    let mut arms := #[]
    while !(← isSym "}") do
      let p ← pat; sym "=>"; arms := arms.push (p, ← block)
    sym "}"
    return .match_ s arms.toList
  | some (.ident "loop") =>
    advance
    let l ← label
    while ← eatKw "invariant" do let _ ← pred
    if ← eatKw "decreases" then
      let _ ← pred
      while ← eatSym "," do let _ ← pred
    return .loop l (← block)
  | some (.ident "break") =>
    advance
    let l ← label
    let v ← if (← onSameLine) && !((← peek) == some (.sym "}")) then some <$> atom else pure none
    return .break_ l v
  | some (.ident "continue") => advance; return .continue_ (← label)
  | some (.ident "jp") =>
    advance
    let n ← ident; sym "("
    let ps ← sepBy ")" (do
      -- a join point parameter is a `let` (E403 on an assignment to it); `inout` and `sink` ones
      -- are not modelled
      if (← conv) != .let_ then fail "not supported yet: an `inout` or `sink` join point parameter"
      let x ← ident; sym ":"; return (x, ← ty))
    return .jp n ps (← block)
  | some (.ident "jump") =>
    advance
    let n ← ident; sym "("
    return .jump n (← sepBy ")" atom)
  | some (.ident "ret") => advance; return .ret (← atom)
  | some (.ident "fail") => advance; return .fail (← atom)
  | some (.ident "become") => advance; return .become (← call)
  | some (.ident "par") =>
    advance
    if ← isKw "concurrent" then fail "not supported yet: par concurrent"
    sym "{"
    let mut bs := #[]
    while !(← isSym "}") do bs := bs.push (← block)
    sym "}"
    return .par bs.toList
  | some (.ident "assert") => advance; return .assert (← pred)
  | some (.ident "unreachable") => advance; return .unreachable
  | some (.ident k) =>
    if ["with", "comptime", "unsafe", "asm", "drop", "reuse", "yield"].contains k then
      fail s!"not supported yet: `{k}`"
    match ← attempt (do let p ← place; sym "="; pure p) with
    | some p => return .assign p (← rhs)
    | none =>
      if k == "std" then if let some a ← attempt listAppend then return a
      return .rhs (← rhs)
  | _ => return .rhs (← rhs)
end

def skipAttrs : P Unit := do
  while ← eatSym "@" do
    let _ ← path
    if ← isSym "(" then skipGroup

def fields : P (List (String × Ty)) := do
  sym "{"
  sepBy "}" (do
    let _ ← eatKw "pub"
    let f ← ident; sym ":"; let t ← ty
    if ← eatSym "=" then let _ ← literal
    return (f, t))

def fnItem : P Fn := do
  let name ← path
  if ← isSym "[" then skipGroup
  sym "("
  let ps ← sepBy ")" param
  sym "->"
  let ret ← ty
  let mut from_ := #[]
  if ← eatKw "from" then
    from_ := from_.push (← ident)
    while ← eatSym "," do from_ := from_.push (← ident)
  let fails ← if ← eatKw "fail" then failTys else pure []
  let mut req := #[]
  let mut ens := #[]
  let mut dec := false
  let mut ex := false
  let mut checks := #[]
  repeat
    if ← eatKw "requires" then req := req.push (← pred)
    else if ← eatKw "ensures" then ens := ens.push (← pred)
    else if ← eatKw "decreases" then
      dec := true
      checks := checks.push (← pred)
      while ← eatSym "," do checks := checks.push (← pred)
    else if ← eatKw "example" then ex := true; checks := checks.push (← pred)
    else if ← isKw "cost" then fail "not supported yet: cost"
    else break
  let start := (← get).pos
  let b ← block
  let toks ← read
  let inv := (toks.extract start (← get).pos).any (·.tok == .ident "invariant")
  return { name, params := ps, ret, from_ := from_.toList, fails, requires := req.toList, ensures := ens.toList, body := b,
           decreases := dec, contractual := ex || inv, checks := checks.toList }

def moduleP : P Module := do
  kw "module"
  let name ← path
  let mut fns := #[]
  let mut shapes := #[]
  while (← peek).isSome do
    skipAttrs
    let _ ← eatKw "pub"
    let _ ← eatKw "unsafe"
    match ← next with
    | .ident "fn" =>
      modify fun s => { s with home := "", count := 0, lifted := #[] }
      let start := (← get).pos
      let n ← path
      modify fun s => { s with pos := start, home := n }
      let f ← fnItem
      -- the function before its closures, outer before inner, as `desugar` needs
      fns := fns.push f ++ (← get).lifted.reverse
    | .ident "record" =>
      let n ← path
      if ← isSym "[" then skipGroup
      shapes := shapes.push { name := n, fields := ← fields }
    | .ident "sum" =>
      let s ← path
      if ← isSym "[" then skipGroup
      sym "{"
      let vs ← sepBy "}" (do
        let v ← ident
        let fs ← if ← isSym "{" then fields else pure []
        return ({ name := v, fields := fs, sum := some s } : Shape))
      shapes := shapes ++ vs.toArray
    | .ident k => fail s!"not supported yet: `{k}` items"
    | _ => fail "expected an item"
  -- the std sum `Option`, which a view's slice bounds use (4.5), unless the module declares one
  let opt : List Shape :=
    [{ name := "Some", fields := [("value", .named "T" [])], sum := some "Option" },
     { name := "None", fields := [], sum := some "Option" }]
  let opt := opt.filter fun o => !shapes.any (·.name == o.name)
  return ⟨name, fns.toList, shapes.toList ++ opt⟩

/-! ## Closures (RFC 0121)

A closure bound by `let` in a function is called there as a direct call of the function its
body was lifted to, with each capture passed by its capture convention: an `inout` capture is the
variable itself, and a copy capture reads a variable that cannot change after the closure is made.
Passed as an argument, it becomes `Arg.clos`, a value that carries the captures, and a call through
a parameter or another local is `Call.viaVar`. The model handles a closure that is bound once,
captures no closure, and is passed `inout` when it captures by reference, so that the write-back
of the argument carries its captures home. -/

partial def Pat.binds : Pat → List String
  | .bind x => [x]
  | .ctor _ fs _ => fs.flatMap fun (_, p) => p.binds
  | .tuple ps => ps.flatMap Pat.binds
  | .alt p _ => p.binds
  | _ => []

structure Scope where
  /-- the declared type of a variable, and whether it can change -/
  tys : List (String × Ty × Bool) := []
  locals : List String := []
  clos : List (String × String × List (Conv × String)) := []
  /-- the list each variable that holds a unique view (`MutView[T]`) is a view of -/
  roots : List (String × String) := []
  /-- the module's nullary variants, which a pattern's bare name tests rather than binds -/
  nul : List String := []

def Scope.bind (sc : Scope) (xs : List String) : Scope :=
  { sc with
    tys := sc.tys.filter (!xs.contains ·.1), locals := xs ++ sc.locals,
    clos := sc.clos.filter (!xs.contains ·.1), roots := sc.roots.filter (!xs.contains ·.1) }

def Scope.typed (sc : Scope) (x : String) (t : Ty) (var : Bool) : Scope :=
  let sc := sc.bind [x]
  { sc with tys := (x, t, var) :: sc.tys }

/-- The types of each lifted function's captures, found where its closure is made. -/
abbrev D := StateT (List (String × List Ty)) (Except String)

/-! ### List views (4.5)

A shared view of a list, `View[T]`, is a copy of its items, which E402 keeps unchanged while the
view is in use; one of items that hold no view may be passed `let` to a function of the module
(`Ty.isPlainView`), which E402 reads as a use of the view at the call, and a function may return
one `from` such a parameter. A unique view, `MutView[T]`, is the range of its source it covers (`mutViewOf`):
the reader knows the list each unique view is a view of (`Scope.roots`), names it at each use of
the view, and reads `m[i] = x` as `xs = std.list.mv_set[T](let xs, let m, let i, let x)`. A unique
view goes to no function of the module, comes from none, and is not captured or reassigned, so its
list is known where it is used. A write through a unique view takes it `inout`, so E402 sees the
write while a shared view made from it is in use. -/

partial def Ty.mentions (n : String) : Ty → Bool
  | .named p ts => p == n || ts.any (Ty.mentions n)

/-- The std view types named as the model names them, `std.View` and `std.MutView`, in a module that
declares no type of either name, whose own type the name would be (RFC 0173 D3). -/
partial def Ty.stdViews : Ty → Ty
  | .named p ts =>
    .named (if p == "View" || p == "MutView" then s!"std.{p}" else p) (ts.map Ty.stdViews)

mutual
partial def Block.stdViews (b : Block) : Block := b.map Stmt.stdViews

partial def Stmt.stdViews : Stmt → Stmt
  | .let_ m q t r => .let_ m q t.stdViews r
  | .if_ a t e => .if_ a (Block.stdViews t) (Block.stdViews e)
  | .match_ a arms => .match_ a (arms.map fun (q, b) => (q, Block.stdViews b))
  | .loop l b => .loop l (Block.stdViews b)
  | .jp k ps b => .jp k (ps.map fun (x, t) => (x, t.stdViews)) (Block.stdViews b)
  | .par bs => .par (bs.map Block.stdViews)
  | s => s
end

def Fn.stdViews (f : Fn) : Fn :=
  let params := f.params.map fun q => { q with ty := q.ty.stdViews }
  { f with params, ret := f.ret.stdViews, body := Block.stdViews f.body }

def Ty.isView (t : Ty) : Bool := t.mentions "std.View" || t.mentions "std.MutView"

/-- A shared list view of items that hold no view, `View[T]`: a copy of its items, which a
function may take as a `let` parameter (#3868 item 1). -/
def Ty.isPlainView : Ty → Bool
  | .named "std.View" [t] => !t.isView && !t.mentions "StrView"
  | _ => false

def Scope.isTy (sc : Scope) (x n : String) : Bool :=
  match sc.tys.lookup x with
  | some (.named m _, _) => m == n
  | none => false

/-- The list the unique views among `xs` are views of, when it is one. -/
def Scope.rootOf (sc : Scope) (xs : List String) : D String :=
  match (xs.filterMap sc.roots.lookup).eraseDups with
  | [y] => pure y
  | [] => throw "a unique view whose list the reader does not know"
  | _ => throw "a value that holds unique views of two lists"

def rhsVars : Rhs → List String
  | .atom (.var x) => [x]
  | .call c | .prop c | .try_ c => c.args.flatMap fun | .val _ (.var x) => [x] | _ => []
  | .ctor _ fs => fs.flatMap fun | (_, .var x) => [x] | _ => []
  | .tuple xs => xs.flatMap fun | .var x => [x] | _ => []
  | .proj pl | .copy pl | .move pl => [pl.root]
  | _ => []

/-- The element type of a std view function, `[T]` at the end of its name. -/
def elemOf (callee : String) : String :=
  match callee.splitOn "[" with
  | _ :: e :: rest => ("[".intercalate (e :: rest)).dropRight 1
  | _ => ""

/-- A std function on list views, named as the list function `intrinsic` reads (`listFn`), with
the list of a unique view passed before it. `bisect_left` and `bisect_right` are read only on a
view of `i64` with an `i64` and no key (`v_bisl`, `v_bisr`); any other has two type arguments or
a key the model does not read. `count` and `contains` are read only on a view of `i64` with an
`i64` (`v_count`, `v_has`). -/
def viewCall (sc : Scope) (c : Call) : D Call := do
  let e := elemOf c.callee
  let base := (c.callee.splitOn "[").headD c.callee
  let listOp := fun (op : String) => s!"std.list.{op}[{e}]"
  let first : Option String := match c.args with
    | .val _ (.var x) :: _ => some x
    | _ => none
  let withRoot := fun (op : String) => do
    let some m := first | throw s!"`{c.callee}` arguments"
    let y ← sc.rootOf [m]
    pure { c with callee := listOp op, args := .val .let_ (.var y) :: c.args }
  let bisect := fun (op : String) =>
    match e, c.args with
    | "i64;i64", [v@(.val .let_ _), x@(.val .let_ _), .val .let_ (.var "None")] =>
      pure { c with callee := s!"std.list.{op}[i64]", args := [v, x] }
    | _, _ => throw s!"`{base}` other than by `let` on a `View[i64]` with an `i64` and no key"
  let onI64 := fun (op : String) =>
    match e, c.args with
    | "i64", [.val .let_ _, .val .let_ _] => pure { c with callee := listOp op }
    | _, _ => throw s!"`{base}` other than by `let` on a `View[i64]` with an `i64`"
  if base == "std.slices.bisect_left" then bisect "v_bisl"
  else if base == "std.slices.bisect_right" then bisect "v_bisr"
  else if base == "std.slices.count" then onI64 "v_count"
  else if base == "std.slices.contains" then onI64 "v_has"
  else if e.contains ';' then throw s!"`{base}` with two type arguments"
  else if base == "std.list.mut_view" then
    match c.args with
    | [.val .inout (.var _)] => pure c
    | _ => throw "not supported yet: `std.list.mut_view` arguments"
  else if base == "std.list.at" && first.any (fun x => (sc.roots.lookup x).isSome) then withRoot "mv_at"
  else if base == "std.list.at" && first.any (fun x => sc.isTy x "std.View") then pure { c with callee := listOp "v_at" }
  else if base == "std.mut_slices.len" then pure { c with callee := listOp "mv_len" }
  else if base == "std.mut_slices.slice_clamped" then pure { c with callee := listOp "mv_slice" }
  else if base == "std.mut_slices.view" then withRoot "mv_view"
  else if base == "std.slices.len" then pure { c with callee := listOp "v_len" }
  else if base == "std.slices.slice_clamped" then pure { c with callee := listOp "v_slice" }
  else if base == "std.slices.slice_exact" then pure { c with callee := listOp "v_exact" }
  else if base.startsWith "std.slices." || base.startsWith "std.mut_slices." then
    throw s!"not supported yet: `{base}`"
  else pure c

def dArg (sc : Scope) : Arg → D Arg
  | .val k (.var x) =>
    match sc.clos.lookup x with
    | some (f, caps) =>
      if caps.any (·.1 == .inout) && k != .inout then
        throw s!"closure `{x}` captures by reference and is passed by copy"
      else pure (.clos f caps)
    | none => pure (.val k (.var x))
  | a => pure a

def dCall (sc : Scope) (c : Call) : D Call := do
  let c ← viewCall sc c
  if c.callee.startsWith "std.list." && !c.callee.startsWith "std.list.mut_view[" &&
      !c.callee.startsWith "std.list.mv_set[" &&
      c.args.any (fun | .val .inout _ => true | _ => false) then
    throw s!"`{c.callee}` other than as `std.list.append[T](inout xs, sink v)` statement"
  if !c.callee.startsWith "std." &&
      c.args.any (fun
        | .val k (.var x) => (sc.tys.lookup x).any fun (t, _) => t.isView && !(k == .let_ && t.isPlainView)
        | _ => false) then
    throw "not supported yet: a list view passed to a function"
  let args ← c.args.mapM (dArg sc)
  match sc.clos.lookup c.callee with
  | some (f, caps) => return { callee := f, args := caps.map (fun (k, x) => .val k (.var x)) ++ args }
  | none => return { c with args, viaVar := sc.locals.contains c.callee }

/-- An item read, `xs[i]` or `copy xs[i]`, of a list or a list view: the element type and
`std.list.at[T](let xs, let i)` (`listFn`), which `dCall` names for a view. -/
def itemRead (sc : Scope) : Rhs → D (Option (Ty × Rhs))
  | .proj ⟨xs, [.index a]⟩ | .copy ⟨xs, [.index a]⟩ =>
    match sc.tys.lookup xs with
    | some (.named n [e], _) =>
      if n ∈ ["List", "std.View", "std.MutView"] then
        pure (some (e, .call { callee := s!"std.list.at[{e.enc}]", args := [.val .let_ (.var xs), .val .let_ a] }))
      else throw s!"`{xs}[..]` indexes a `{n}`"
    | _ => throw s!"not supported yet: an item read of `{xs}`, whose type the reader does not know"
  | _ => pure none

def dRhs (sc : Scope) : Rhs → D Rhs
  | .call c => .call <$> dCall sc c
  | .prop c => .prop <$> dCall sc c
  | .try_ c => .try_ <$> dCall sc c
  | .closure .. => throw "a closure not bound by `let` or `var`"
  | r => pure r

def capTy (sc : Scope) : Conv × String → D Ty
  | (k, x) => do
    if (sc.clos.lookup x).isSome then throw s!"a closure that captures closure `{x}`"
    match sc.tys.lookup x with
    | none => throw s!"a capture of `{x}`, whose type the reader does not know"
    | some (t, var) =>
      if t.isView then throw s!"not supported yet: a capture of list view `{x}`"
      else if var && k != .inout then throw s!"a copy capture of `{x}`, which can change"
      else pure t

/-- A `match` arm whose tuple pattern of binders binds an item that carries no view, on a
variable of known tuple type, read as a wildcard arm whose body first takes the variable apart by
a `let` of that type: a match does not give the arm the variable's type (`Pat.armTy`), so the
reference semantics would read every binder as a view of the variable, where the `let` reads each
item at its own type (`Pat.viewNames`), as E402 does (#3844). A bare name that is a nullary
variant tests the item (`Scope.nul`), so such an arm is left as it is; any other such pattern is
irrefutable, and the arm runs on the same values. -/
def typedArm (sc : Scope) : Atom → Pat → Option Stmt
  | .var y, .tuple ps =>
    match sc.tys.lookup y with
    | some (t@(.named "Tuple" ts), _) =>
      if ps.length == ts.length && ps.all (fun | .bind x => !sc.nul.contains x | .wild => true | _ => false)
          && (ps.zip ts).any (fun | (.bind _, u) => !u.mayCarry | _ => false)
          && !t.mentions "std.MutView" then
        some (.let_ false (.tuple ps) t (.atom (.var y)))
      else none
    | _ => none
  | _, _ => none

mutual
partial def dBlock (sc : Scope) : Block → D Block
  | [] => pure []
  | s :: ss => do
    let (s, sc') ← dStmt sc s
    return s :: (← dBlock sc' ss)

partial def dStmt (sc : Scope) : Stmt → D (Stmt × Scope)
  | .let_ m pat t (.closure f caps) => do
    let .bind c := pat | throw "a closure bound by a pattern"
    let tys ← caps.mapM (capTy sc)
    modify ((f, tys) :: ·)
    let sc' := sc.typed c t m
    return (.let_ m pat t (.closure f caps), { sc' with clos := (c, f, caps) :: sc'.clos })
  | .let_ m pat t r => do
    let (t, r) ← match ← itemRead sc r with
      | some (e, r) => pure (if t == tyName "?" then e else t, r)
      | none => pure (t, r)
    let root ← if t.mentions "std.MutView" then
        match r with
        | .call c =>
          match c.args with
          | [.val .inout (.var y)] =>
            if c.callee.startsWith "std.list.mut_view[" then pure (some y) else some <$> sc.rootOf (rhsVars r)
          | _ => some <$> sc.rootOf (rhsVars r)
        | _ => some <$> sc.rootOf (rhsVars r)
      else pure none
    let r ← dRhs sc r
    let sc' := match pat with
      | .bind x => sc.typed x t m
      | _ => sc.bind pat.binds
    let sc' := match root with
      | some y => { sc' with roots := pat.binds.map (·, y) ++ sc'.roots }
      | none => sc'
    return (.let_ m pat t r, sc')
  | .assign pl r => do
    if (sc.clos.lookup pl.root).isSome then throw s!"an assignment to closure `{pl.root}`"
    match sc.roots.lookup pl.root, pl.path, r, sc.tys.lookup pl.root with
    | some y, [.index i], .atom a, some (.named "std.MutView" [e], _) =>
      let args := [.val .let_ (.var y), .val .inout (.var pl.root), .val .let_ i, .val .let_ a]
      return (.assign ⟨y, []⟩ (.call { callee := s!"std.list.mv_set[{e.enc}]", args }), sc)
    | some _, _, _, _ => throw s!"not supported yet: an assignment to unique view `{pl.root}` other than `{pl.root}[i] = x`"
    | none, _, _, _ =>
    if (sc.tys.lookup pl.root).any (·.1.mentions "std.MutView") then
      throw s!"not supported yet: an assignment to `{pl.root}`, which holds a unique view"
    let r ← match ← itemRead sc r with
      | some (_, r) => pure r
      | none => pure r
    return (.assign pl (← dRhs sc r), sc)
  | .if_ a t e => return (.if_ a (← dBlock sc t) (← dBlock sc e), sc)
  | .match_ a arms => do
    let arms ← arms.mapM fun (p, b) =>
      match typedArm sc a p with
      | some s => return (.wild, ← dBlock sc (s :: b))
      | none => return (p, ← dBlock (sc.bind p.binds) b)
    return (.match_ a arms, sc)
  | .loop l b => return (.loop l (← dBlock sc b), sc)
  | .jp n ps b => do
    if ps.any (·.2.mentions "std.MutView") then throw "not supported yet: a join point parameter that holds a unique view"
    let sc' := ps.foldl (fun sc (x, t) => sc.typed x t false) sc
    return (.jp n ps (← dBlock sc' b), sc)
  | .become c => return (.become (← dCall sc c), sc)
  | .par bs => return (.par (← bs.mapM (dBlock sc)), sc)
  | .assert r => return (.assert (← dRhs sc r), sc)
  | .rhs r => return (.rhs (← dRhs sc r), sc)
  | .jump k as => do
    if as.any (fun | .var x => (sc.roots.lookup x).isSome | _ => false) then
      throw "not supported yet: a unique view passed to a join point"
    pure (.jump k as, sc)
  | s => pure (s, sc)
end

def patchTys : List Param → List Ty → List Param
  | q :: qs, t :: ts => { q with ty := t } :: patchTys qs ts
  | qs, _ => qs

/-- A closure is written with no `from` clause: once its captures are typed, it is `from` every
parameter and capture that lends, and a call of it gives the result what those borrow (4.5 R1462,
as `yan check` reads it, #3906). -/
def dFn (nul : List String) (f : Fn) : D Fn := do
  let f := match (← get).lookup f.name with
    | some tys => { f with params := patchTys f.params tys }
    | none => f
  let f := if isClosureFn f.name && f.from_.isEmpty then
      { f with from_ := (f.params.filter Param.lends).map (·.name) }
    else f
  if (f.ret.isView && !f.ret.isPlainView) ||
      f.params.any (fun q => q.ty.isView && !(q.conv == .let_ && q.ty.isPlainView)) then
    throw s!"not supported yet: `{f.name}` takes or returns a list view"
  let sc := f.params.foldl (fun sc q => sc.typed q.name q.ty (q.conv == .inout)) { nul }
  return { f with
    requires := ← f.requires.mapM (dRhs sc), ensures := ← f.ensures.mapM (dRhs (sc.typed "out" f.ret false)),
    checks := ← f.checks.mapM (dRhs sc), body := ← dBlock sc f.body }

/-- Lowers closures to calls; a function comes before the closures it makes. -/
def desugar (m : Module) : Except String Module := do
  let own := m.shapes.any fun sh =>
    sh.name == "View" || sh.name == "MutView" || sh.sum == some "View" || sh.sum == some "MutView"
  let fns := if own then m.fns else m.fns.map Fn.stdViews
  let nul := (m.shapes.filter (·.fields.isEmpty)).map (·.name)
  let (fns, _) ← (fns.mapM (dFn nul)).run []
  return { m with fns }

/-! ### Bindings (RFC 0191 D1)

A `let`, a pattern, a join point parameter or a `match` arm makes a new variable, which ends with
its block: a loop body's ends with each iteration, and a branch's with its `par` unless the `par`
exports it. The semantics keep one flat environment, so the reader gives each binding of a name the
function bound before, in scope or not, a name of its own, `x%k`, and renames its uses in its
scope: a variable that ended then shares no name with a later one. A name read before a loop body rebinds it then reads the
outer variable in every iteration, as `yan` does (R1462). A pattern's bare name that is a nullary
variant of the module is a value, not a binding. -/

/-- The names in scope, each with the name it is read as. -/
abbrev Ren := List (String × String)

def Ren.get (r : Ren) (x : String) : String := (r.lookup x).getD x

def rnAtom (r : Ren) : Atom → Atom
  | .var x => .var (r.get x)
  | a => a

def rnArg (r : Ren) : Arg → Arg
  | .val k a => .val k (rnAtom r a)
  | .cap x => .cap (r.get x)
  | .clos f caps => .clos f (caps.map fun (k, x) => (k, r.get x))

def rnCall (r : Ren) (c : Call) : Call :=
  { c with callee := r.get c.callee, args := c.args.map (rnArg r) }

def rnPlace (r : Ren) (pl : Place) : Place :=
  { root := r.get pl.root, path := pl.path.map fun | .index a => .index (rnAtom r a) | st => st }

def rnRhs (r : Ren) : Rhs → Rhs
  | .atom a => .atom (rnAtom r a)
  | .call c => .call (rnCall r c)
  | .prop c => .prop (rnCall r c)
  | .try_ c => .try_ (rnCall r c)
  | .ctor n fs => .ctor n (fs.map fun (f, a) => (f, rnAtom r a))
  | .tuple xs => .tuple (xs.map (rnAtom r))
  | .proj pl => .proj (rnPlace r pl)
  | .copy pl => .copy (rnPlace r pl)
  | .move pl => .move (rnPlace r pl)
  | .closure f caps => .closure f (caps.map fun (k, x) => (k, r.get x))

partial def Pat.rename (σ : String → String) : Pat → Pat
  | .bind x => .bind (σ x)
  | .ctor n fs rest => .ctor n (fs.map fun (f, q) => (f, q.rename σ)) rest
  | .tuple qs => .tuple (qs.map (·.rename σ))
  | .alt a b => .alt (a.rename σ) (b.rename σ)
  | q => q

/-- Renaming reads the function's name and the names its `var` views bind, and keeps, per
function, a count of the new names it makes and the names the function has bound so far, its
parameters included. -/
abbrev RnM := ReaderT (String × List String) (StateM (Nat × List String))

/-- Bind `xs` in `r`: a new name for each one the function bound before, in scope or not, and for
each name a `var` view of the function binds, which gets the function's name too: `Prog.mv` marks a
name module-wide, so a view's name then marks no variable of another function (#3701 item 4). -/
def rnBinds (r : Ren) : List String → RnM Ren
  | [] => pure r
  | x :: xs => do
    let (fn, vs) ← read
    let (k, seen) ← get
    if vs.contains x || seen.contains x then
      set (k + 1, x :: seen)
      rnBinds ((x, if vs.contains x then s!"{x}%{fn}%{k}" else s!"{x}%{k}") :: r) xs
    else
      set (k, x :: seen)
      rnBinds ((x, x) :: r) xs

/-- Bind what a pattern binds, other than the nullary variants `nul` names. -/
def rnPat (nul : String → Bool) (r : Ren) (q : Pat) : RnM (Pat × Ren) := do
  let xs := (Pat.binds q).eraseDups.filter (!nul ·)
  let r' ← rnBinds r xs
  return (q.rename fun x => if xs.contains x then r'.get x else x, r')

mutual
partial def rnBlock (nul : String → Bool) (r : Ren) : Block → RnM (Block × Ren)
  | [] => pure ([], r)
  | s :: ss => do
    let (s', r') ← rnStmt nul r s
    let (ss', r'') ← rnBlock nul r' ss
    return (s' :: ss', r'')

/-- A statement renamed, and the names in scope after it. -/
partial def rnStmt (nul : String → Bool) (r : Ren) : Stmt → RnM (Stmt × Ren)
  | .let_ m q t rhs => do
    let rhs := rnRhs r rhs
    let (q', r') ← rnPat nul r q
    return (.let_ m q' t rhs, r')
  | .assign pl rhs => return (.assign (rnPlace r pl) (rnRhs r rhs), r)
  | .if_ a t e => return (.if_ (rnAtom r a) (← rnBlock nul r t).1 (← rnBlock nul r e).1, r)
  | .match_ a arms => do
    let arms ← arms.mapM fun (q, b) => do
      let (q', r') ← rnPat nul r q
      return (q', (← rnBlock nul r' b).1)
    return (.match_ (rnAtom r a) arms, r)
  | .loop l b => return (.loop l (← rnBlock nul r b).1, r)
  | .break_ l v => return (.break_ l (v.map (rnAtom r)), r)
  | .jp k ps b => do
    let r' ← rnBinds r (ps.map (·.1))
    return (.jp k (ps.map fun (x, t) => (r'.get x, t)) (← rnBlock nul r' b).1, r)
  | .jump k as => return (.jump k (as.map (rnAtom r)), r)
  | .ret a => return (.ret (rnAtom r a), r)
  | .fail a => return (.fail (rnAtom r a), r)
  | .become c => return (.become (rnCall r c), r)
  | .par bs => do
    let outs ← bs.mapM (rnBlock nul r)
    -- a `par` that exports its bindings leaves them in scope
    let r' := if parExports bs then outs.foldl (fun acc (_, rb) => rb.filter (· ∉ acc) ++ acc) r else r
    return (.par (outs.map (·.1)), r')
  | .assert rhs => return (.assert (rnRhs r rhs), r)
  | .rhs rhs => return (.rhs (rnRhs r rhs), r)
  | s => pure (s, r)
end

/-- The name a parameter is read as: an `inout` parameter of type `StrView` of a declared function
(not a lifted closure) gets the function's name, `x%f`, as a `var` view does, so a name that
marks it marks no variable of another function (#3134). -/
def paramName (f : Fn) (q : Param) : String :=
  if !isClosureFn f.name && q.conv == .inout && q.ty == tyName "StrView" then s!"{q.name}%{f.name}"
  else q.name

/-- Each binding of a name the function bound before renamed apart, and each `inout` parameter
of type `StrView` of a declared function given the function's name (`paramName`) in its
parameters, its `from` clause, its contracts and its body. -/
def renameBinds (m : Module) : Module :=
  let nul := fun x => m.shapes.any fun sh => sh.name == x && sh.fields.isEmpty
  { m with fns := m.fns.map fun f =>
      let r0 : Ren := f.params.map fun q => (q.name, paramName f q)
      { f with
        params := f.params.map fun q => { q with name := paramName f q }
        from_ := f.from_.map r0.get
        requires := f.requires.map (rnRhs r0)
        ensures := f.ensures.map (rnRhs r0)
        checks := f.checks.map (rnRhs r0)
        body := (((rnBlock nul r0 f.body).run (f.name, Block.viewVars f.body)).run' (0, f.params.map (·.name))).1 } }

/-! ### The failure of a closure (R1200)

A closure written without `fail` fails with the types its `fail` statements raise and the
failures of the calls it applies `?` to or `become`s, in order of first appearance. A closure
that calls another closure takes that closure's failure, so the pass repeats until nothing
changes. -/

def Ty.addAll (acc : List Ty) (ts : List Ty) : List Ty :=
  ts.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) acc

def literalTy : Lit → Ty
  | .int _ => .named "i64" [] | .float _ => .named "f64" [] | .bool _ => .named "bool" []
  | .str _ => .named "Str" [] | .unit => .named "Unit" []

partial def raised (m : Module) (fns : List Fn) (tys : List (String × Ty)) (acc : List Ty) :
    Block → Except String (List Ty)
  | [] => pure acc
  | s :: ss => do
    let (acc, tys) ← stmt tys acc s
    raised m fns tys acc ss
where
  callFails (tys : List (String × Ty)) (c : Call) : List Ty :=
    if c.viaVar then
      match (tys.lookup c.callee).bind Ty.fnSig? with
      | some (_, _, fs) => fs
      | none => []
    else (fns.find? (·.name == c.callee)).map (·.fails) |>.getD []
  atomTy (tys : List (String × Ty)) : Atom → Except String Ty
    | .lit l => pure (literalTy l)
    | .var x =>
      match tys.lookup x with
      | some t => pure t
      | none =>
        match m.shapes.find? (·.name == x) with
        | some sh => if sh.fields.isEmpty then pure (.named (sh.sum.getD x) []) else
          throw s!"the failure of a closure that fails with `{x}`; write its `fail`"
        | none => throw s!"the failure of a closure that fails with `{x}`; write its `fail`"
  forget (tys : List (String × Ty)) (xs : List String) : List (String × Ty) :=
    tys.filter (!xs.contains ·.1)
  stmt (tys : List (String × Ty)) (acc : List Ty) : Stmt → Except String (List Ty × List (String × Ty))
    | .let_ _ pat t r => do
      let acc := match r with | .prop c => Ty.addAll acc (callFails tys c) | _ => acc
      let tys := forget tys pat.binds
      return (acc, match pat with | .bind x => (x, t) :: tys | _ => tys)
    | .assign _ (.prop c) | .assert (.prop c) | .rhs (.prop c) =>
      return (Ty.addAll acc (callFails tys c), tys)
    | .become c => return (Ty.addAll acc (callFails tys c), tys)
    | .fail a => return (Ty.addAll acc [← atomTy tys a], tys)
    | .if_ _ t e => do return (← raised m fns tys (← raised m fns tys acc t) e, tys)
    | .match_ _ arms => do
      let acc ← arms.foldlM (fun acc (q, b) => raised m fns (forget tys q.binds) acc b) acc
      return (acc, tys)
    | .loop _ b => do return (← raised m fns tys acc b, tys)
    | .jp _ ps b => do return (← raised m fns (ps ++ forget tys (ps.map (·.1))) acc b, tys)
    | .par bs => do return (← bs.foldlM (raised m fns tys) acc, tys)
    | _ => pure (acc, tys)

def inferFails (m : Module) : Except String Module := do
  let todo := (m.fns.filter fun f => isClosureFn f.name && f.fails.isEmpty).map (·.name)
  let mut fns := m.fns
  for _ in [0:todo.length + 1] do
    let cur := fns
    fns ← fns.mapM fun f => do
      if todo.contains f.name then
        return { f with fails := ← raised m cur (f.params.map fun q => (q.name, q.ty)) [] f.body }
      else pure f
  return { m with fns }

def parse (src : String) : Except String Module := do
  let toks ← lex src
  let (m, _) ← (moduleP.run toks).run {}
  inferFails (← desugar (renameBinds m))

end YanCore
