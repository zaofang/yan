## 15. Yan: the human surface

Yan is the surface people write and read. It covers layers L0 to L6, and files use the extension `.yn`. Its lexer, parser, printer and lowering were pulled forward to M2a (R969); M3 completes the surface and gates the round-trip laws (23). Yan infers the return type of a single-expression body, and `uses` and `fail` on non-`pub` items. Everything else is written. Every Yan tree has exactly one printing: for every Yan module W, `wen(elaborate(W)) == fmt(W)` byte for byte, comments kept at their items, so the formatter and the projection are one printer. For that reason Yan has no `where` blocks (write `let`), no shadowing and no alignment. A function whose whole body is one `match` on its parameters also has one printing: the clause form, whose body is the match arms alone (15.2, 15.3, R266, R370). The formatter never prints that function as `= match p`.

### 15.1 Lexical rules

- **Encoding and safety.** As Yan Agent (13.1): UTF-8, ASCII identifiers, and the lexical safety rules (E105).
- **Names.** Value names are snake\_case and type names PascalCase, exactly as in Yan Agent (E110, E112), so both surfaces spell every name identically. Backticks quote foreign names only (section 16.2).
- **Comments.** ` --  ` (with the space) runs to end of line; `--` anywhere else is E132. ` ---  ` starts a Markdown doc comment. A line starting ` -->  ` holds a watch expression. Examples are `ex` clauses, not doc-comment lines. ` ---  ` lines also document a field, a variant field, a dict, list or tuple entry, an associated type and, in a signature broken one parameter per line, a parameter; the lines directly above the node are its doc (RFC 0035, R845). ` ---  ` lines directly above any other declaration (a function, type, trait, impl block, const or extern item, with its attributes) are its doc, and so are those above a variant in the block layout of a sum (R1313, R1314). A ` ---  ` run followed by a blank line, a plain statement or the end of a block documents no node and is W866; its fix turns it into ` --  ` (R1317).
- **Layout.** Blocks are indentation only, 2 spaces; tabs are E133. Newlines inside brackets are joined. A line whose first token is `.` or a binary operator continues the previous line. There is no `;` outside grid literals. A line whose first token is `fail` or `uses` also continues a function signature that has not yet reached its `=`, which gives the signature layout of 15.3 (R460).
- **Literals.** Integers, floats, `True`, `False` and `None` as in Yan Agent. Strings `"..."`, raw `r"..."`, bytes `b"..."` (R1275), C strings `c"..."` (E140 on interior NUL) and triple-quoted strings; non-raw strings interpolate `\(expr)` and `\(expr:spec)`, and braces are literal. A non-raw string that contains `${` followed by a name or expression and `}` is lint W854, whose fix rewrites it to `\(...)` (R663). A char is `c'a'`. A non-raw string or char takes the escapes shared with Yan Agent, `\n`, `\r`, `\t`, `\\`, `\"`, `\'`, `\0`, `\xHH` and `\u{H}` (13.1), and every other escape is E100 at the escape, including `\uHHHH`, `\{`, `\}` and a backslash before a line end (R1329).
- **Units, dates and grids.** Unit-suffixed numbers such as `150ms`, `64MB`, `2.5bp` and `5pct`, where the suffix must be a declared unit. A date is `2026-10-30` (PlainDate), a time `09:00:00`, an instant `2026-10-30T09:00:00Z`, and a zoned time `2026-10-30T09:00[America/Chicago]`, with an offset when it falls in a fold; there is no implicit local zone. These are checked at compile time (14.2). Grid literals separate elements by spaces and rows by `;`: `[1 2; 3 4]`; newlines inside the brackets are joined as elsewhere (R463). An element is a literal, a name or a parenthesized expression, with an optional attached sign. Inside a grid, a `-` or `+` after a space and before a non-space is a sign (SIGN in 15.2), so `[1 -2]` is two elements, and `a -b` is E134; a `(` after a space starts a new element (SPLPAREN in 15.2), so `[a (b)]` is two elements and `[a(b)]` one call. A grid has two elements or a `;`, so `[e]` is a list (R374). Display widths count graphemes.
- **Keywords.** Reserved: `let var take pub type trait impl dyn use as try if then else match is for in while loop break continue return par with unsafe extern and or not copy share self assert unreachable become fail` (`fail` as in Yan Agent, R462). Soft (keywords only where the grammar expects them, ordinary names elsewhere): `pkg safe lib link asm gen sub yield select concurrent from uses pre post ex invariant decreases ghost lemma reveal`, and `deadline` and `timeout` after `with` (R444, R374). A soft word follows Yan Agent's next-token rule (13.1, R462).

### 15.2 Grammar

This is the complete Yan grammar. Notation as in 13.2; NEWLINE, INDENT and DEDENT come from the layout rules.

```
module    = {modattr} {item}
modattr   = "@@" NAME ["(" [args] ")"] NEWLINE                 -- module attribute, as @@prove (R466)
item      = {attr} [vis] (["unsafe"] fundef | gendef | subdef | lemmadef | typedef | traitdef | impldef | constdef | externdef)   -- unsafe fn (R1010); in a trait or impl only for an unsafe method (R1289)
          | usedecl
attr      = "@" NAME {"." NAME} ["(" [args] ")"] NEWLINE          -- a path names an attribute function of another module (10.4)
vis       = "pub" | "pkg"                                      -- pkg is soft: the modifier only before a name or keyword (R1069)
usedecl   = ["pub"] "use" ["."] NAME {"." NAME} ["as" NAME] NEWLINE   -- private: aliases only; pub: one re-export (R1135)

fundef    = sig "=" body
gendef    = "gen" sig "=" body                                         -- yields the declared type
subdef    = "sub" sig "=" body                                         -- yields one place (R457)
lemmadef  = "lemma" sig "=" body                                       -- pre and post as contract lines (R458, R465)
sig       = NAME [tparams] "(" [params] ")" ("->" fntype                 -- clauses after a function type are its own (R464)
            | ["->" vtype ["from" NAME {"," NAME}]] ["fail" vtype] ["uses" capitem {"," capitem}])
body      = expr NEWLINE
          | NEWLINE INDENT {contract} stmt {stmt} DEDENT
          | NEWLINE INDENT {contract} arm {arm} DEDENT                    -- clause form (R266, R370)
contract  = clause
          | "decreases" expr NEWLINE
          | "ex" expr ["panics" panickind [STRING]] NEWLINE   -- an expected panic (R1337); panics is a soft keyword here
          | "cost" bound {"," bound} NEWLINE            (R610; cost, steps and alloc are soft keywords here)
panickind = NAME | "assert" | "unreachable"                          -- a kind of 8.3 (R1338)
clause    = ("pre" | "post") expr NEWLINE                            -- alone below a trait's signature (R1634)
bound     = ("steps" | "alloc") "<=" expr
capitem   = NAME [":" TYPENAME] | TYPENAME | "none"                  -- TYPENAME: a capability set (R431)
tparams   = "[" tparam {"," tparam} "]"
tparam    = TYPENAME [":" bound {"+" bound}] | NAME ":" type          -- type or compile-time value
bound     = traitat | "Nat"
traitat   = tpath ["[" type {"," type} "]"]
params    = param {"," param} [","]                                   -- at most one "/" and one "**", in that order, checked after parsing (R460)
param     = ["var" | "take" | "ghost"] (NAME | "self") [":" type] ["=" expr] | "/" | "**" NAME ":" type   -- type omitted only for self; ghost (R458, R465)

typedef   = "type" TYPENAME [tparams] "=" (record | variant {"|" variant} | atype | "newtype" "[" type "]" | "uses" capitem {"," capitem}) ["where" expr] NEWLINE   -- "= {" always starts a record
record    = "{" rfield {"," rfield} [","] "}"                          -- R437
rfield    = field | "/"                                                -- at most one "/", checked after parsing
field     = {attr} [vis] NAME ":" type ["=" expr]                      -- vis only in the record of a typedef, never in a variant or a record type (R1151)
variant   = attr variant | TYPENAME "(" [field {"," field}] ")"       -- B() when field-less; a sum iff every alternative is a variant (R423, R371)
traitdef  = ["unsafe"] "trait" TYPENAME [tparams] [":" traitat {"+" traitat}] NEWLINE [INDENT {"type" TYPENAME NEWLINE}   -- supertraits (R1210, R1262)
            {{attr} ["unsafe"] sig ("=" body | NEWLINE [INDENT clause {clause} DEDENT])} ["derived" NEWLINE INDENT {{attr} fundef} DEDENT] DEDENT]   -- R1181; no block: a marker (R1345)
impldef   = ["unsafe"] "impl" [tparams] tpath ["[" type {"," type} "]"] "for" type NEWLINE   -- impl[T: A] Tr for Pair[T] (R1227)
            [INDENT {"type" TYPENAME "=" type NEWLINE} {{attr} ["unsafe"] fundef} DEDENT]   -- no block: a marker impl (R1003, R1345)
constdef  = "let" NAME ":" type "=" expr NEWLINE                  -- top level, stage 0 (R444), or a `Lazy` (R1324)
externdef = "unsafe" "extern" STRING "lib" NAME ["link" STRING] NEWLINE INDENT
            {xitem} DEDENT                                             -- ffi modules only
xitem     = {attr} ("safe" | "unsafe") (NAME "(" [xparam {"," xparam} [","]] ")" ["->" vtype ["from" NAME {"," NAME}]]
            ["uses" "none"] ["nonblocking"] | "static" NAME ":" type) NEWLINE
          | "type" TYPENAME "drop" NAME NEWLINE
xparam    = NAME ":" (type ["=" "len" "(" NAME {"," NAME} ")"] | ("scoped" | "escaping") fntype) | "..."   -- bound count (R1280)

stmt      = simple NEWLINE | compound
simple    = fallback [assignop expr] | bind | "ghost" bind            -- the left side of assignop is reinterpreted as a place; ghost (R465)
          | "return" [expr] | "fail" expr | "yield" expr | "reveal" NAME {"." NAME}   -- reveal (R458)
          | "break" [NAME] | "continue" [NAME] | "assert" expr | "unreachable" | "become" postfix
bind      = ("let" | "var") pattern [":" type] "=" (lambda | cond ["else" (NAME "->" expr | diverge | cond)])   -- the else is the let's: a fallback after a bare name, a let-else otherwise (R374, R464)
assignop  = "=" | "+=" | "-=" | "*=" | "/=" | "//=" | "%=" | "**=" | "&=" | "|=" | "^=" | "<<=" | ">>="
place     = NAME {"." NAME | "[" expr "]"}
compound  = ifstmt | matchstmt | forstmt | whilestmt | loopstmt | parstmt | selectstmt
          | withstmt | unsafestmt | stagestmt | blockbind
blockbind = ("let" | "var") pattern [":" type] "=" (NEWLINE INDENT stmt {stmt} DEDENT | parfor)
          | ("let" | "var") pattern [":" type] "=" cond "else" [NAME "->"] dblock   -- R433; only let and no type, checked after parsing
ifstmt    = "if" expr block {"else" "if" expr block} ["else" block]
matchstmt = "match" expr NEWLINE INDENT arm {arm} DEDENT
arm       = pattern ["if" disj] "->" (expr NEWLINE | block)
forstmt   = [NAME ":"] "for" ["var"] pattern "in" expr lbody
whilestmt = [NAME ":"] "while" expr lbody
loopstmt  = [NAME ":"] "loop" lbody
lbody     = NEWLINE INDENT {("invariant" | "decreases") expr NEWLINE} stmt {stmt} DEDENT
parstmt   = "par" ["concurrent"] NEWLINE INDENT stmt {stmt} DEDENT | parfor
parfor    = "par" ["concurrent"] ["(" "limit" ":" expr ")"] "for" pattern "in" expr block   -- also a let value
selectstmt = "select" NEWLINE INDENT selarm {selarm} DEDENT
selarm    = postfix ["is" pattern] "->" (expr NEWLINE | block)            -- recv(), send(v), after(d), deadline(t)
withstmt  = "with" (NAME "=" ["dyn"] expr | ("deadline" | "timeout" | "shield" | "supervisor") "(" expr ")") block   -- R444
unsafestmt   = "unsafe" block
stagestmt = "#" "for" pattern "in" expr block | "#" "if" expr block ["else" block]
block     = NEWLINE INDENT stmt {stmt} DEDENT

expr      = lambda | fallback
lambda    = (NAME | "(" [NAME {"," NAME}] ")") "->" expr
fallback  = cond ["else" (NAME "->" expr | diverge | cond)]
dblock    = NEWLINE INDENT stmt {stmt} DEDENT                          -- R433; the last statement diverges, checked after parsing
diverge   = "return" [cond] | "fail" cond | "break" [NAME] | "continue" [NAME] | "unreachable"
cond      = "if" disj "then" (diverge | disj) "else" (diverge | cond) | disj   -- branches as in Yan Agent (R464); a diverge in one branch only (R1132)
disj      = conj {"or" conj}
conj      = neg {"and" neg}
neg       = "not" neg | comp
comp      = bitor [compop bitor] | bitor "is" ["not"] pattern          -- no chaining
compop    = "==" | "!=" | "<" | "<=" | ">" | ">=" | "in" | "not" "in"
bitor     = bitxor {"|" bitxor}
bitxor    = bitand {"^" bitand}
bitand    = shift {"&" shift}
shift     = arith {("<<" | ">>") arith}
arith     = term {("+" | "-") term}
term      = unary {("*" | "/" | "//" | "%" | "@") unary}
unary     = ("-" | "+" | "~" | SIGN) unary | ("copy" | "share" | "try") unary | power
power     = cast ["**" unary]
cast      = postfix {"as" base}
postfix   = atom {"." NAME | "." TYPENAME | "." "(" NAME ")" | "(" [args] ")" | "[" ixarg {"," ixarg} "]" | "?"}
ixarg     = expr | slice | (TYPENAME | scalar) ":" (expr | slice)      -- labelled and multi-axis indexing (11.2)
slice     = [bitor] ".." ["="] [bitor]
args      = arg {"," arg} [","]
arg       = expr | "&" place | "become" postfix | NAME ":" ["become" postfix | expr]   -- "name:" alone passes name; become (R456)
atom      = literal | NAME | "_" | TYPENAME | "self" | ("(" | SPLPAREN) [expr ["," [expr {"," expr}]]] ")"
          | "[" [expr {"," expr}] "]" | "{" [expr ":" expr {"," expr ":" expr}] "}"
          | "{" expr {"," expr} "}" | grid | subject | "#" atom | asmexpr
subject   = "." NAME
grid      = "[" unary (gelem {gelem} {";" row} | ";" row {";" row}) "]"   -- two elements or a ";", so [e] is a list (R374, R463)
row       = gelem {gelem}
gelem     = [SIGN] (literal | NAME | TYPENAME | SPLPAREN expr ")")    -- the first element is read as a unary and must have this form (R463)
asmexpr   = "asm" "(" STRING {"," asmarg} ")"                           -- only inside unsafe
asmarg    = ("in" | "out" | "inout" | "lateout") "(" (NAME | STRING) ")" (expr | NAME ":" type)
          | "clobber_abi" "(" STRING ")" | "pure" | "nomem" | "readonly" | "nostack"
literal   = INT | FLOAT | STRING | BYTES | CHAR | TSTRING | UNITNUM | DATE | TIME | INSTANT | ZONED | "True" | "False" | "None"   -- 15.1

pattern   = alt {"|" alt}
alt       = "_" | literal [".." ["="] literal] | NAME
          | vpath ["(" [ppat {"," ppat} [","]] ")"]                          -- ".." only last, checked after parsing
vpath     = {(NAME | TYPENAME) "."} TYPENAME                           -- a variant of another module, as schema.Grocery (R652), or of a sum, as Shape.Circle (R1110)
          | "(" pattern "," pattern {"," pattern} [","] ")"
          | "[" [spat {"," spat} [","]] "]" | alt "as" NAME
ppat      = pattern | NAME ":" [pattern] | ".."
spat      = pattern | ".." [NAME]

type      = vtype | fntype
vtype     = base ["?" | "|" base {"|" base}]                          -- unions only after fail
atype     = nbase ["?" | "|" base {"|" base}] | fntype                -- alias right side
fntype    = "par" "once" fnsig | "par" fnsig | "once" fnsig | fnsig
fnsig     = "(" [type {"," type}] ")" "->" (fntype | vtype ["fail" vtype] ["uses" fcaps])   -- R464
fcaps     = capitem | "(" capitem {"," capitem} ")"                    -- several capabilities are parenthesized (R464)
base      = nbase | "{" field {"," field} "}"
nbase     = tpath ["[" targ {"," targ} "]"] | scalar | "dyn" TYPENAME ["[" type {"," type} "]"]
          | "(" ")" | "(" type ")" | "(" type "," type {"," type} ")"   -- () is unit (R374)
          | "Ref" "[" type "]" | "Ptr" "[" type "]" | "Vec" "[" NAT "," scalar "]"
targ      = type | NAT
tpath     = TYPENAME | NAME "." tpath                                   -- qualified type names, as http.HttpError
scalar    = "i8" | "i16" | "i32" | "i64" | "i128" | "u8" | "u16" | "u32" | "u64" | "u128"
          | "f16" | "bf16" | "f32" | "f64" | "f128" | "dec128" | "int" | "float" | "bool" | "char" | "str"
          | "Addr"
```

**Precedence** is Python's, tightest first: postfix, `as`, `**`, unary, multiplicative, additive, shifts, `&`, `^`, `|`, comparison and `is`, `not`, `and`, `or`, conditional, fallback `else`, lambda. **Mixes that require parentheses** (E101, auto-fixable) are the same as Yan Agent's (13.2). Chained comparisons are E104. As in Yan Agent, `type X = ...` is a sum exactly when every alternative is a variant, so a one-variant sum is written `type N = N(v: T)` and a field-less one `type U = U()` (R371).

**Factorings (R460, R464).** Yan uses the R428 factorings, and three places need two tokens of lookahead. A clause-form body's line is read as an expression or pattern and is an arm when `->` follows it at the top level; no statement has a top-level `->`, because a lambda is not a statement. A `(` in an expression starts a lambda's parameters, and a `(` in a type starts a function type, exactly when `) ->` closes it. Conditional branches are disjunctions, as in Yan Agent, so an `else` after `if a then b else c` is a fallback. `fail` and `uses` after a function type belong to it, and several capabilities there are parenthesized: `g: () -> int uses (io, net)`. So a result that is a function type is parenthesized before the clauses of the signature or function type it ends, `f() -> ((int) -> int) fail Bad`, and each tree has one printing (R1340). The `else` after a `let` belongs to the `let`: a fallback when the pattern is a bare name, a let-else that must diverge otherwise. With those three places marked, the grammar has no LALR(1) conflicts. `/` in records and parameters, `..` in patterns, and the diverging last statement of a `dblock` are checked after parsing.

### 15.3 Semantics (normative mapping to Yan Core)

**Bindings.** `let x = e` binds an immutable name and `var x = e` a mutable one. Only `var` bindings and `var` parameters may be assigned (E403). There is no shadowing (E230). An unused binding is lint W812.

**Functions.** Parameters are always annotated (E240), lambda parameters need not be. A single-expression body `= e` may omit `-> T`; a block body declares `-> T` unless it returns unit, and its last expression is the result. The last expression is found through the body's last statement: an `if` with an `else`, a `match`, a `select`, a `with` block and an `unsafe` block each pass the last expression of their blocks on, to any depth; a loop never does, so a value that ends a `for`, `while` or `loop` body is a discarded result (8.1). Yan Agent writes the same function with `return` inside the block (R1131). A non-unit last expression in a unit body is E312. `pub` functions write `fail` and `uses` in full; others may omit them, and the elaborator infers both per strongly connected component and shows them as inlay hints. `var p: T` is inout, `take p: T` is sink and a plain parameter is let. A `self` parameter has type `Self`.

**Signature layout.** A signature that fits in 100 columns stays on one line. Otherwise each of the `fail` and `uses` clauses goes on its own line indented 4, with the `=` at the end of the last clause line. If the parameter list still does not fit, each parameter goes on its own line indented 4, with a trailing comma, and `) -> T` opens the next line, followed by any clauses that fit on it.

```
sync_prices(src: Url, dst: Path, since: PlainDate) -> Report
    fail SyncError
    uses net, fs, time =
  let rows = fetch(src, since)?
  write(dst, rows)
```

**Calls.** `x.f(a)` and `f(x, a)` are one call, resolved by the method rules (17.2). An inout argument is written `&place` (E404 missing, E405 extra); a receiver that is a mutable place takes no mark. If two parameters of a callee with three or more parameters share a type, arguments are passed by label (`name: e`) unless they are positional-only (E210); a callee with exactly two parameters takes them positionally (R800). `name:` alone passes the variable of that name, in calls, constructors and patterns. Explicit generic application is `parse[int](s)`.

**Records, sums, aliases and newtypes (R371).** `type R = { a: A, b: B = d }` declares a record, built as `R(a: 1, b: 2)` and immutable unless bound with `var`; `evolve(r, a: 3)` returns a changed copy. Records derive Eq, Hash and Show, as in Yan Agent. `type S = A(x: X) | B()` declares a sum whose variants are introduced here; a field-less variant is written `B()` in the declaration and in patterns. A sum may also be written in block layout (R1314): `type S =`, then one `| V(...)` per indented line, each with its attributes and ` ---  ` doc on the lines above it; the formatter prints the block layout when any variant has a doc or attribute, and the one-line layout otherwise when it fits the line width. Any other `type X = T` is an alias with Yan Agent's meaning (14.1): `X` and `T` are the same type. `type N = newtype[T]` declares a newtype, built with `N(v)` and unwrapped with `.value`, optionally refined with `where`, which on any other type is E147 (R1627). **Field modifiers (R1151, R1152).** A field of a declared record may be written `pub` or `pkg` before its name and after its attributes, as in `type P = { pub sym: str, pkg qty: int }`; `pkg` is soft as it is before an item (R1069), so `pkg: int` declares a field named `pkg`. A variant field and a field of a record type `{ a: A }` written in type position take no modifier, and writing one is E100. The modifier is the `Vis` of the Yan Core field (3.5), a field with none has none there, and the canonical form prints it as written. Fields and variants take attributes and --- doc comments on the line above; when any field has one, the formatter prints one field per line with a trailing comma. A dict, list or tuple literal that holds a documented entry is printed one entry per line, and a signature that documents a parameter above it is printed one parameter per line (R845, R846). A record may end its fields with / to make the fields before it positional-only, so V2(1.0, 2.0) is legal and exempt from E210. std attributes include @wire(name: "customSlug") on a field or variant, and @wire(names: {a: "x"}) on the type (R886) and @cli(short: "b"); field docs feed --help and yan doc (R437).

**Generics and traits.** `name[T: A + B, N: Nat](...)` declares type and `Nat` parameters with bounds; there is no where-clause. A trait takes an indented list of signatures, each with an optional `= body` default or, without one, an indented block of the `pre` and `post` lines that every impl keeps (R1634, 8.5), and `type Item` declares an associated type. `impl Trait[Args] for Type` takes indented definitions, and `impl[T: A + B] Trait[Args] for Type` declares the type parameters the impl ranges over (R1227). A trait or impl with no members is its header line alone, with no indented block: `trait Marker` declares a marker trait and `impl Concurrent for H` is a marker impl (9.1, R1003), as Yan Agent writes `impl Concurrent for H: ...`; the printer writes an empty one so (R1345). `dyn Trait` is a type.

**Optional values.** `T?` is `Option[T]`. `x is None` and `x is not None` narrow as in Yan Agent. `x?` propagates None in a function returning an optional type, and `x else y` falls back.

**Failure.** `-> T fail E` is Yan's `-> T fail E`. `fail e` returns a failure. `x?` propagates, injecting into a union or converting through `From`. `x else y` handles None and failure; `x else err -> h` binds the failure; `x else return` and `x else fail e` exit. `try x` gives `Result[T, E]` for `match`. `.context(msg)` wraps a failure. Closures passed to non-escaping parameters may use `?`. In let P = e else and x else err ->, the fallback may also be an indented block whose last statement diverges (return, fail, break, continue, unreachable), as in Swift's guard (R433). A diverging form may also be either branch of `if c then a else b`, `if b == 0 then fail Zero() else a // b`: the conditional has the type of the other branch, and two diverging branches are E100 (R1132). The conditional's value is the whole of a `let` initializer, an assignment, a `return` or an expression statement; a diverging branch deeper inside an operand is E017.

**Lambdas and the implicit subject.** `x -> e` and `(a, b) -> e` are closures. `.a.b(...)` in argument position elaborates against the parameter's expected type: a function type `R -> T` gives a closure; a type implementing `Subject[R]` (`ColExpr`, the one column-expression type of 5.6, for `Soa`, tables and frames; R448) gives a column expression rooted at the receiver's current row type R, and several `.field` uses in one argument are one subject. Implicit-subject closures may not nest (E135).

**Copies, sharing and views.** The elaborator inserts moves at last use. Storing a heap-backed value that is still used needs `copy x`, a deep copy (E413). `share x` makes an O(1) alias of a `Share` value; `copy` on one is E416. `View[T]`, `MutView[T]` and `StrView` are second-class borrows (4.5).

**Indexing and strings.** As in Yan Agent, an `xs[i]` that cannot be proven in bounds compiles with one runtime check, which the editor shows as a hint; Yan raises no W820 for it (R372). `@forbid(panic)` forbids such checks. Slices clamp as in Yan Agent. No `len` and no integer indexing on `str` (E504). Maps index as in Yan Agent (R287): `m[k]` reads with a check and `m[k] = v` inserts or replaces. `m[k]` is a mutable place when `m` is, so `m[k].hits += 1` works, and `m[k] op= v` inserts `Default` first when `k` is missing (R438). `for var x in xs` binds `x` to the mutable place of each element of a mutable place `xs` (`List`, `Deque`, `Soa` rows, `Map` values through `.values()`); the body may not otherwise touch `xs` (E402), and the loop lowers to an index loop with no bounds checks (R434).

**Patterns.** `match` must be exhaustive (E503), decided with guards as facts (8.6, R606). On a sum, `_` is lint W811 (deny under `--strict` and release) rather than E502. `e is P` is a bool expression whose bindings scope over the branch it guards. `let P = e else d` requires `d` to diverge; P is never a bare name, since let x = e already binds (R374). Or-patterns, range patterns (`0..=9`), slice patterns on `View`, `StrView` and `List` (`[p, q, ..]`, `[p, ..rest]`, with `rest` a view of the scrutinee) and named-field patterns (`Rect(w:, h: 0.0)`) are available. **List coverage (R1547).** A `match` on a list, `View` or `MutView` is covered by length: an unguarded wildcard or binder covers every length, a slice pattern or a guard comparing `len` of the case's binder or the scrutinee with an integer literal covers the lengths it allows, so `[]` and `[x, ..]` cover every list; E503 names the shortest length no case covers. A variant pattern may name another module's variant by its qualified name, `schema.Grocery()`, as Yan Agent's may (R652). **Qualified variants (R1110).** `T.V(args)` names the variant `V` of the sum `T` in an expression, a pattern or an argument, in Yan and Yan Agent; it is always legal, and is the only legal spelling of a variant name declared by two sums in scope (a bare one is E200, R799). **Extractors (R817, R818).** `@pattern` on a function whose first parameter is `let` or `sink` lets its name appear in pattern position, `case even(k)`, in `match`, `is` and `let ... else`. An `Option[T]` result is partial: the pattern matches when it is `Some(v)` and `v` matches the sub-pattern. A `bool` result matches on `true` and takes no sub-pattern. Any other result is total and matches when the result matches the sub-pattern; arms applying the same total extractor at the same place are checked for exhaustiveness as a match on that sum. A view pattern `(f -> p)` applies any pure function of one parameter to the scrutinee and matches `p` against the result. Extractors and view functions use no capability but `alloc` and no `fail`, the contract fragment of 8.4 (E329); they may return owned values or views with `from`. Evaluation order and count are unspecified, so extractors must not be relied on for effects. A `sink` extractor consumes the scrutinee, and a later arm testing the same place is E401. Further parameters are written as arguments before the sub-pattern, `case prefix("GET ")(rest)`, and must be compile-time constants. A trait method marked `@pattern` works on every implementing type, resolved at monomorphization. `Box`, `Rc` and `Str` are matched through their pointee by `Box(p)`, `Rc(p)` and `Str(p)`. Extractors lower to a call and a match on its result; Yan Core gains no form.

**Effects and handlers.** `uses` lists capabilities, never failure. `with name = e` binds a handler for the block and `with name = dyn e` makes it dynamic. When `e` is a `MutexGuard` (a `m.lock()` call), `with g = m.lock()` binds the guard for the block and no longer (R1036, 6.3); there is no `dyn` form.

**Concurrency.** `par` runs each top-level statement of its block as a branch; `par for x in xs` collects a `List` in input order, or streams when its body is unit, with `limit:`. `par concurrent` requires concurrent progress (E708). `select` waits on channel operations, `after(d)` and `deadline(t)`; the first ready arm in source order wins, and a recv arm's pattern matches `T?`, where None means the channel closed (E711 for any other arm form). `select` needs `uses nondet`. `with deadline(t)` and `with timeout(d)` open cancel scopes, as in Yan Agent (R444). Actors (R435): an actor handler is a function whose first parameter is `var self: S`, the state. `actor.spawn(e, mailbox:, overflow:)` starts an actor locally and `cluster.spawn(e, placement:)` on a node (R400, R412); Yan has no spawn keyword. `h.f(args)` on an `Actor[S]` or `Remote[Actor[S]]` sends a message, found by 17.2 in the module that declares S, and its fail type is the handler's plus Timeout (9.6), plus RemoteError for a Remote handle (R408). `@reentrant` marks an actor handler.

**Contracts and tests.** `pre`, `post`, `ex`, `decreases`, `cost` (R610) and loop `invariant` lines open a body, in that order; `yan doc` renders `ex` lines under the doc comment. A `pub` item without `ex` is lint W813. A top-level function named `test_...` is a test, as in Yan Agent.

**Numbers and operators.** As Yan Agent: `int` is a checked i64, `/` on integers gives a float, `//` and `%` floor, `**` is power, and `& | ^ ~ << >>` are bitwise. `as`, `wrap_as`, `sat_as` and `trunc_as` convert. The percent unit is `pct`.

**Layers.** L4: `Arena`, `Ref`, `@layout` and the proof attributes. L5: `#expr`, `#for`, `#if`, user attributes, `derived` bodies, the reflection API and generators. L6: `unsafe`, `Ptr`, `RawCell`, extern blocks, `Vec` and `asm`. Extern blocks appear only in `ffi` modules (E902). An `unsafe fn` appears only in std and `ffi` modules (E901, R1011), and `Ptr` may appear in the signature of any function there, as 3 allows (R1015). None of L4 to L6 may appear in Yan Agent.

**Modules and `use` (R1067).** `use` binds an alias for one module and nothing else: `use billing.invoice` binds `invoice`, `use billing.invoice as inv` binds `inv`, and `use .invoice` names a sibling of this file's directory, one level, never `..`. There is no item import and no glob, so every name from another module is written qualified, in expressions, types and patterns alike (`inv.total(x)`, `inv.Paid(n)`). A path whose first name is an alias is that module's path followed by the rest. A `use` of a module the package does not have is E200; a `use` of any other root is E017 until dependencies resolve (RFC 0084 D4). A `.yn` and a `.yag` module of one package name each other's items the same way, and `use` is read only by Yan.

**Clause form (R266, R370).** A function whose body is match arms (`pattern -> ...`, one per line after any contracts) elaborates to the same Yan Core as a body that is one `match` on its parameters: on `p` when there is one parameter, and on the tuple `(p1, ..., pn)` when there are several, each arm's pattern then being a tuple pattern. A function with no parameters has no clause form: a first body line with a top-level `->` there is E100, with an auto fix that parenthesizes the line as the body's value when the declared result is a function type and the line is the whole body (R1424). The formatter prints a function in clause form exactly when its whole body, contracts aside, is that one `match` with no other statement. The item hash and the printing are therefore the same whichever way the author wrote it. Yan Agent has no clause form (R426). `become f(x)` maps to Yan Core `become` (3.5).

### 15.4 Canonical form

- 2-space indentation, LF line endings, no trailing whitespace, one final newline.
- One blank line between top-level items; inside a body, author blank lines are kept, at most one in a row and none at the body's start or end (18.5, R376).
- Items in author order; patches append new items at the end of the module.
- Signature clauses in the order `-> T from p`, `fail E`, `uses`, laid out as 15.3 says. Clauses the author left to inference are not printed.
- Contracts in the order `pre`, `post`, `ex`, `decreases`, `cost`.
- Double-quoted strings, minimal parentheses plus those E101 requires, and nothing aligned.
- Lines over 100 characters wrap inside brackets, one element per line with a trailing comma. Method chains wrap with one leading-`.` call per line.
- A lambda whose body is a field-access chain on its parameter prints as the implicit subject.

**Yan prints every Yan Core item (R768).** Yan is the review view, not the admission gate. A Yan Core extension (26.6) may land before Yan has idiomatic syntax for it; until then Yan prints its nodes in a generic canonical form that Yan also reads, so law 5 holds and the text stays writable by hand. The extension's RFC gives either the idiomatic Yan syntax or the generic form; the first extension that needs a generic form fixes its grammar for all of them. The generic form keeps every mark of the five facts (law 4).

### 15.5 Diagnostics in Yan

Message templates are keyed per code and rendered per surface, and fixes are rendered in that surface's syntax. Yan prose never uses Yan Core terms (inout, sink, projection, heap-backed, elaborate). A Yan diagnostic states what happened at the span, the rule in one sentence, then the fix and its cost. The JSON `message` field keeps the registry text. The voice is neutral, with no "I", "we" or blame (R296), and templates are rendered per surface as R297 says. A habit child (R662) is rendered after the fix as `note:`, naming the TypeScript or Python habit and the Yan form.

### 15.6 Example

The Yan Agent program from 14.5, in Yan:

```
--- Fetch quotes concurrently and value a portfolio.

type Position = { sym: str, qty: int }
type Quote = { sym: str, px: float }
type PortErr = MissingQuote(sym: str) | Fetch(msg: str)

impl From[http.HttpError] for PortErr
  convert(e: http.HttpError) -> PortErr = Fetch(msg: copy e.msg)

fetch_quote(sym: str) -> Quote =
  let body = http.get_text("https://px.example/\(sym)")?
  let px = json.parse_float(body) else fail Fetch(msg: "bad price: \(sym)")
  Quote(sym: copy sym, px:)

pub value(ps: List[Position], qs: Map[str, Quote]) -> float fail PortErr =
  pre ps.len() > 0
  ex try value([Position(sym: "A", qty: 2)], {"A": Quote(sym: "A", px: 10.0)}) == Ok(20.0)
  var total = 0.0
  for p in ps
    let q = qs.get(p.sym) else fail MissingQuote(sym: copy p.sym)
    total += float(p.qty) * q.px
  total

pub main() fail PortErr uses io, net =
  let ps = [Position(sym: "SPX", qty: 10), Position(sym: "NDX", qty: 5)]
  let quotes = par for p in ps
    fetch_quote(p.sym)?
  let qs = quotes.index_by(.sym)
  io.print("portfolio value: \(value(ps, qs)?)")
```

A data-science fragment. Yan Agent has the same types but spells the literals differently (`2.5 * bp`, `array([0.6, 0.4])`):

```
let r: Array[PlainDate, str, float] = returns(bars)
let vol = r.std(over: PlainDate) * sqrt(252.0)
let demeaned = r - r.mean(over: PlainDate)    -- broadcasts along PlainDate
let spx = r[str: "SPX"]
let fee = 2.5bp
let w = [0.6 0.4]
```
