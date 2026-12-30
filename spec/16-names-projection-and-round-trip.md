## 16. Names, projection and round-trip

### 16.1 Names are word lists

Yan stores every identifier as a sequence of lowercase ASCII words plus a class, `value` or `type`:

| Class | Yan Agent | Yan | Yan Core text |
| --- | --- | --- | --- |
| value | words joined by `_` | words joined by `_` | words joined by `_` |
| type | PascalCase | PascalCase | PascalCase |

PascalCase is split into words at each capital letter, which is why consecutive capitals are forbidden (E112). Digits attach to the preceding word. A `@capability` trait binds in `uses` under its value-class name (`HttpClient` is `http_client`).

### 16.2 Foreign names

Names that come from outside (C symbols, SQL columns, JSON keys, Python attributes) are stored verbatim with the flag `foreign` and printed unchanged by both surfaces. They are introduced only by extern blocks, `@export(name=...)`, schema declarations and the Python bridge. Within Yan, a foreign name that is not a valid Yan name is written in backticks. So is a value name that is a Yan reserved word (15.1), which another surface may allow: Yan Agent's `loop`, `then` or `let` is `` `loop` ``, `` `then` `` or `` `let` `` in Yan, the same name as the bare word, at every place a name stands but after a dot, where any word is a name (`b.type`); `self` and `_` are never quoted. `yan fmt` and `yan view --as yn` print such a name in backticks, so the projection of every Yan Agent name loads (R1344).

### 16.3 The projection table

Some names and forms differ by surface on purpose, so each reads natively. The table is part of the edition (section 20.4), and the round-trip laws hold through it.

| Yan Core | Yan Agent | Yan |
| --- | --- | --- |
| `List`, `Map`, `Set` (insertion-ordered) | `list`, `dict`, `set` | `List`, `Map`, `Set` |
| `Deque`, `Heap` (min-heap) | `deque`, `heap` | `Deque`, `Heap` |
| `SortedMap`, `SortedSet` | `sorted_dict`, `sorted_set` | `SortedMap`, `SortedSet` |
| `Soa` | `soa` | `Soa` |
| `BigInt` | `bigint` | `BigInt` |
| `Str`, `Bytes` | `str`, `bytes` | `str`, `Bytes` |
| `dec128` | `decimal` | `dec128` |
| `i8` ... `i128`, `u8` ... `u128` | `int8` ... `int128`, `uint8` ... `uint128`; `int` | `i8` ... `i128`, `u8` ... `u128`; `int` |
| `f16`, `bf16`, `f32`, `f64`, `f128` | `float16`, `bfloat16`, `float32`, `float128`; `float` | `f16`, `bf16`, `f32`, `f64`, `f128`; `float` |
| `Option[T]` | `T \| None` | `T?` |
| inout parameter | `var p: T` | `var p: T` |
| inout argument | `&x` | `&x` |
| sink parameter | `take p: T` | `take p: T` |
| failure in a signature | `-> T fail E` | `-> T fail E` |
| reify a failure | the call used as a value | `try f(x)` |
| deep copy, alias | `x.copy()`, `x.share()` | `copy x`, `share x` |
| interpolation | `f"{x:.2f}"` | `"\(x:.2f)"` |
| closure | `lambda x: e` | `x -> e`, or the implicit subject `.f` |
| record | `class C:` with fields | `type C = { ... }` |
| sum | `type S = A(...) \| B()` (R423) | `type S = A(...) \| B()` (R371) |
| field `Vis` (3.5) | `pub f: T`, `pkg f: T` in a class; none when unmarked (R1152) | `pub f: T`, `pkg f: T` in a declared record; none when unmarked (R1152) |
| loop forever, while | `while True:`, `while c:` | `loop`, `while c` |
| cancel scope | `with deadline(t):` | `with deadline(t)` |
| `par for` | `par [e for x in xs]` for values, `par for x in xs:` for effects (R427) | `par for x in xs` |
| `comptime` | compile-time parameters only | `#for`, `#if`, `#expr` |
| generator | none | `gen f(...) -> T` |
| type alias | `type X = T` | `type X = T` (R371) |
| `Newtype` | `type N = newtype[T]` | `type N = newtype[T]` (R371) |
| a body that is one match on the parameters | a match body (R426) | clause form (R266, R370) |
| `become Call` | `become f(x)` | `become f(x)` |

### 16.4 Projection operations

| Command | Input | Output |
| --- | --- | --- |
| `yan view --as yn F` | a Yan Agent module | idiomatic Yan: `let` added, implicit-subject lambdas where a lambda is a single field-access chain, contracts and examples kept |
| `yan view --as yag W` | a Yan module | canonical Yan Agent, for every item within the Yan Agent subset |
| `yan view --as yir X` | either surface | Yan Core text |

**Projection as composition (R559).** Each surface has six steps: parse (text to lossless tree), abstract (tree to surface AST), lower (AST to HIR, with spelling notes and the name table), and their inverses print, resugar and the shared raise (Yan to HIR). Each surface has exactly one canonical printer, over its own AST, and both `yan fmt` and `yan view` use it: `fmt F` is print(abstract(parse(F))), and `view --as S X` is print(resugar(raise(elaborate(X)))). The laws of 16.5 are statements about these compositions. Raise restores written names from the name table and removes what elaboration inserted (R565).

Items outside the Yan Agent subset are reported, not dropped. The report names the first construct that excludes each item (for example "uses `Ref` (L4)"). `view` takes `--edition`. Yan Agent and Yan reject shadowing (E230), so projection between them renames nothing. A projection from Yan Meta, which admits shadowing (R521), gives each shadowed local a fresh name from the name table (RFC 0001 section 6).

### 16.5 Round-trip laws

These MUST hold within each edition and MUST be tested on every conformance program (section 24):

1. For any canonical Yan Agent module F: `yag(elaborate(F)) == F`, byte for byte.
2. For any canonical Yan Agent module F: `yag(yn(F)) == F`, byte for byte.
3. For any Yan module W within the Yan Agent subset: `elaborate(yag(W)) == elaborate(W)` as Yan Core, compared by item hash.
4. For any module X in any surface: the item hashes of `elaborate(X)` do not depend on formatting, comments or item order.
5. For any Yan module W: `yn(elaborate(W)) == fmt(W)`, byte for byte, comments kept at their items. A function whose whole body is one `match` on its parameters prints in clause form (15.3, R266), so this law keeps one printing per tree.
6. For any canonical Yan Meta module F: `ymt(elaborate(F), spelling(F)) == F`, byte for byte, comments kept at their items; and every Yan Core item has a canonical Yan Meta printing with no spelling notes (R518).

**Arrays through Yan Core (R1504).** Yan Core holds a literal-sized array's elements as one flat list, built by appends and indexed at the row-major offset `std.array.offset2` folds axis by axis (11.2). Raise prints its type as written, nests a flat list literal by row where an array of rank 2 or more is expected (a binding, a `return`, an argument of a module function, a field of a module record, and inside a list, dict, tuple or option literal of arrays), keeps, without marks to go by, the type of the first binding of a local whose type holds an array to a literal, which alone would be a list, and prints the offset chain of `a[(i, j)]` as that index, so laws 1 and 3 and the bare check of law 1 hold for array programs (RFC 0206 D4).

**Type words through Yan Core (R1567).** Raise reads a bare `Str`, `CStr` or `Unit` as the module's own type where the module declares a type of the name and as the built-in elsewhere (R1565). It writes the built-in `Unit` as `None`, so a function returning it has no written result type, `std.text.Str` as `str`, a string literal bound at the built-in `CStr` as `c"..."` whether or not the module declares a `CStr` (Yan Core has one string literal, 12.1), and `std.ffi.CStr` through its std module as `ffi.CStr`. So the view of a `class Unit` program keeps `def f() -> Unit:` and `s = c"abc"` keeps its prefix.

**Trivia through Yan Core.** Yan Core carries seven hash-neutral kinds of trivia, so laws 1, 2, 5 and 6 hold byte for byte: comments and docstrings; blank lines; literal spelling (18.5); local names (3.6, R519); Yan Meta spelling notes, which record which of several Yan Meta spellings produced a node (16.6, R518); origin marks, which record that elaboration inserted a node (a capability argument, a copy, a move or a conversion) rather than the author writing it (R565); and spelling marks, which record a choice the author made among spellings of one tree (R838). Trivia is kept in one side table per module, keyed by item hash and node path, and is never hashed. A note whose spelling no longer matches its node after an edit is dropped, and the default spelling prints. Comments attach as leading (on their own line, to the next node), trailing (on the same line, to the previous node) or dangling (in an empty construct or before a closer).

**Lossless syntax tree (RFC 0065 D2, R995).** Every reader builds one lossless red-green syntax tree (as rowan) holding every token with its whitespace and comments. Elaboration derives the trivia above from that tree and from nothing else, and no reader keeps trivia in another form. Plain Yan and Yan Agent build it before 0.1.0; each niche reader builds it from its first version.

**Spelling marks (RFC 0034).** Elaboration of every surface writes spelling marks; no surface lowering does. A node is named by its item hash and a node path from the one walker in `yan-core` (`yan_core::path::walk`), which elaboration and raise both use (R837). Parameter k of a function is `[0, k]`, contract k is `[1, k]`, body statement s is `[2, s]` and, in the b-th nested block of a statement, `[2, s, b, s']`; function f of an `impl` is walked under the prefix `[3, f]`. The call of a statement is its path plus `0`, argument k of a call is the call's path plus `k`, a literal atom is its parent's path plus `0`, and field k of a named constructor is its statement's path plus `0, k`. A closure's statement s is its statement's path plus `0, s` (R862). Elaboration records a mark against the HIR span and kind of a node and moves it, once the item is built, to the first node in walk order with that span and kind; a span is this join key only and is never stored.

The marks are a closed set, and adding or retiring one is a row (R838, R1460). Each records a fact, never source text:

| Mark | On | Records |
| --- | --- | --- |
| `Keyword`, `Positional` | call argument, constructor field, constructor pattern field | passed by keyword, or by position where a keyword was allowed; a pattern field carries only `Keyword` (R1366) |
| `Method`, `Function` | call | written `x.f(..)`, or `f(x, ..)` |
| `Annotated` | `let` | the binding had a written type |
| `Derived(trait)` | `impl` | generated by `@derive(trait)` |
| `Prove` | first item of the module | the module had `@@prove` |
| `DocAbove` | parameter `Doc` node | the doc was written above the parameter, not in an `Args:` entry (RFC 0035, R846) |
| `DocInSection` | variant `Doc` node | the doc was written in a `Variants:` entry, not above the variant in the block layout of its sum (RFC 0120, R1314) |
| `Const` | statement or atom | an inlined std constant (`math.pi`, `math.e`, `math.inf`, `math.nan`) was written by name (RFC 0036, R850) |
| `Negated` | int subtraction | written as unary `-x`, lowered to `0 - x` on an int (R851); a float `-x` is `neg_f64` or `neg_f32` and needs no mark (R1386) |
| `Qualified` | constructor call | a std variant was written module-qualified, as `math.Up()` (R852) |
| `Lenient(code)` | call, atom, or first statement of a rewrite | a lenient reader's rewrite, named by its N-code, produced the node or the statements up to the binding the alias uses (R853, R858); N12 (`s[i]`), N34, N50 (`s[a:b]`), N51 (`int(s)`, `float(s)`), N53 (`s.len()`), N54, N56 (`input()`) and N57 (`fs.read_text`) put it on the call they produce, and raise undoes the rewrite on the call's default printing (R1363) |
| `Alias(name)` | call | the name a lenient rewrite read where it reads several names as the node: the `re` function N35 reads as `find_all` (`finditer`, `find_all`), the module N54 drops (`collections`, `std`), or the method N53 reads as `str(x)` (`to_str`, `to_string`, `__str__`) (R1364, R1453, R1469) |
| `Operator` | call | a power was written with `**`, lowered to `int_pow`, `bigint_pow` or `std.math.pow`/`pown` (R856); on the first `std.text.concat` of a chain, the chain was written with `+`, not as an f-string (RFC 0037, R857) |
| `Explicit` | loop statement or `std.prelude.range` call | an argument equal to the parameter's default was written, as the `0` of `range(0, n)` (R859) |
| `Parallel` | first snapshot binding | k targets were assigned together, as `a, b = b, a` (R860) |
| `Prelude` | tuple or power call | the node is the expansion of a prelude `divmod` or `pow` call (R861) |
| `Hoisted` | declaring `let` | elaboration declared the name before an `if` or `with` that binds it on every path (RFC 0038, R863) |
| `View` | parameter or result type | a view type was written, as `View[int]` (R864) |
| `Schema(type)` | call | `cli.parse_args[T]` or `cli.parse[T]()` was written, lowered to a schema literal (R865) |
| `WireCall(typed, delimiter)` | `std.json` or `std.csv` `parse` or `dump` call | the call was written in typed form, as `json.parse[T](s)`, lowered to a call carrying `T`'s schema literal; whether `[T]` was written (a `dump` may infer it) and whether a csv delimiter was written (R1361) |
| `Wire(args)` | record or sum | an item-level `@wire(...)` (R886), which elaboration keeps only in schema literals: its `names`, `tag` and `unknown` arguments in written order, each `names` key with whether it was a bare name (R1362) |
| `Decorator(k, name, args)` | item | an item decorator that elaboration reads and Yan Core does not keep (R1354): `@capability`, `@export`, `@messages`, `@deny`, `@help` or `@prove` (R1570); its position `k` among the item's written decorators, its name, and its arguments in written order, each a string literal or a bare name with its keyword if written, or none when written without parentheses (R1371) |
| `MethodDecorator(m, k, name, args)` | trait or `impl` | a decorator written on method `m`, which Yan Core keeps on no method (R1354): `@prove`, `@inline`, `@deprecated`, `@constant_time`, `@deny`, `@expect` or `@forbid`; its position `k` among the method's written decorators, its name and its arguments as `Decorator` records them (R1570) |
| `SumQualified` | `let` or assignment, call argument, constructor field, `match` pattern | a variant of a sum the module declares was written qualified by the sum's name, as `Shape.Circle(r)`, where Yan Core names it bare: on the `let` or assignment whose right side is the constructor or the nullary variant's name, or on the argument or field that takes that name (R1569) |
| `Comprehension` | binding statement | a comprehension was lowered to an empty collection and an appending loop (R866) |
| `Parenthesized` | binding statement of a tuple | the tuple was written in parentheses (R868) |
| `ByteString` | `std.encoding.from_list` call | the call was written as a byte string literal `b"..."` (R1275), which raise prints in its canonical spelling; a written `bytes.from_list([..])` has no mark and prints as written (R1353) |
| `Interpolated` | call argument or constructor field | a `str` value was written as the f-string `f"{s}"`, which elaboration lowers to the value itself (R1356) |
| `Expanded` | assignment | an arithmetic update was written `x = x op e`, not `x op= e` (R1357) |
| `Captured` | `match` pattern | the case was written `case P as n`; its arm starts with the binding of `n` to the scrutinee that elaboration inserts (R1370) |
| `SelfType` | method parameter of an impl or trait | the parameter's type was written `Self`; raise prints `Self` while the type is the impl's for-type (R1359) |
| `DefaultBody(m)` | `impl` | method `m` was left out and the trait's default completes it; raise prints the impl without it while the trait keeps the default body (R1358), so the body prints once, in the trait (R1360) |
| `Example(text)` | item | an `ex` line of a Yan Agent function, as written; hash-neutral (R867) |
| `Lemma(text)`, `GhostParam(k, text)`, `GhostStmt(k, text)`, `GhostContract(k, text)` | item | what elaboration erases in a proof, as written on one line or, for a lemma, as its header and indented lines: a lemma (it rides on the next item elaboration lowers), a ghost parameter, a top-level ghost statement, and a `pre` or `post` over ghost values; `k` is the position among the written parameters, statements, or contracts other than `ex`; hash-neutral (R870) |
| `FlagsKeyword`, `FlagsPositional` | call | Python `re` flags were written on a `re` call lifted to `regex.compile` (N40), as `flags=re.I` or by position; the letters come from the inline flags of the pattern literal, printed as `re.I`, `re.M`, `re.S`, `re.X` joined by `\|` (R869) |

Literal spelling stays the existing literal trivia (18.5), valid only if it denotes the node's value; it covers float, string and char literals as well as integers (R855). Raise removes a widening conversion that carries an origin mark, as it does any inserted node (R854). An item with a name-table entry came from source, so for it raise reads marks as facts: an argument without `Keyword` is positional, a `let` without `Annotated` prints no type (R839). For an item without an entry (hand-written `.yir`, `yan-opt` output, a patch) raise uses its heuristics. Raise checks each mark against its node before use and drops one that fails, so the default prints (R840): `Keyword` needs a non-positional-only parameter of that name, `Method` needs a receiver, a literal spelling must parse to the node's value, `Derived(t)` needs an impl of `t` for the item, `Operator` on a concat chain needs every part to be a `str` operand with no format spec, `Explicit` on a range needs the literal start `0`, `ByteString` needs the call's argument to be a list of integer literals from 0 to 255, `Interpolated` needs the value to be a `str`, `WireCall` needs the schema literal's root to be the call's type argument, that argument to have a Yan Agent spelling and, with no delimiter written, the delimiter `","`, `Wire` needs each `names` key to name a field of the record or a variant or variant field of the sum and `tag` to be on a sum, `Decorator` needs the decorator to apply to the item with the arguments elaboration reads (`@capability` on a trait with no arguments, `@export` on a function with at most `name=` a string, `@messages` on a class with `source=` a string, `@deny` with one or more codes, `@help` on a class whose `@derive` prints `Cli` with every argument a keyword string, `@prove` on a function with no arguments) and prints at position `k` among the item's decorators, `MethodDecorator(m, ..)` needs method `m` to print in the item and the decorator to be one a method may carry with the arguments elaboration reads (`@prove`, `@inline` and `@constant_time` with none, `@deny`, `@expect` and `@forbid` with one or more codes, `@deprecated`) and prints on `m` at position `k` among its decorators, `SumQualified` needs the node to be a variant that exactly one sum of the module declares, or one already qualified by a sum that declares it, and prints it as `Sum.V`, `Expanded` needs the assignment to have the shape `x = x op e` for an arithmetic `op`, `Captured` needs the arm to start with the binding of a name to the whole scrutinee, `Parallel` needs k snapshot bindings followed by k assignments to the targets, `Prelude` and `Lenient(code)` need the call's expansion or rewrite to reproduce the node, so a rewrite is undone only on the default printing it produces, and `Alias(name)` needs the rewrite named beside it to read `name` as the call's callee. Without `Parallel`, raise keeps the snapshot bindings, so a swap never prints as two sequential assignments (R860). `raise` takes the trivia table, restores the contracts, the decorators and the `out` use the marks name, and returns the marks it used. `yan view --as yag --strict` makes a mark that raise neither used nor validly dropped an error, E279, naming the mark, item and path (R841). Marks live from elaboration to raise within one load; they are not stored beside `.yir` text and are not kept across an edit (R843).

**Sub-item docs (RFC 0035, R844).** A doc on a parameter, field, variant, associated type or literal entry is one `Doc` trivia node, hash-neutral like an item doc (3.6), keyed by item hash and a node path from the same walker; adding or removing a doc at any position leaves every item hash unchanged. The walker gains these paths, rooted at the item: field k of a record or class `[0, k]`; variant k of a sum `[0, k]` and field j of that variant `[0, k, j]`; associated type k of a trait `[0, k]`; entry k of a dict, list or tuple literal at literal path p is `p` then `k`, where a dict entry (key and value) is one node. A parameter keeps `[0, k]`. A doc written in an `Args:` section and one written above the parameter elaborate to the same node; the `DocAbove` mark records the second, and a node without it prints in the section (R846). A variant keeps `[0, k]` in either layout of its sum; a doc written above it in the block layout and one written in a `Variants:` entry elaborate to the same node, the `DocInSection` mark records the second, and a node without it prints above the variant in the block layout (R1314).

**Capabilities raised (R1372).** A `cap` parameter of Yan Core prints in `uses` as its binding alone when the binding is its trait's value-class name (`cap kv: Kv` is `uses kv`), and as `T as b` otherwise (`cap cache: Kv` is `uses Kv as cache`, 7.1). A call whose callee is an operation that a trait of the module declares with `self` first, and whose first argument is a `cap` parameter of that trait, prints as a method call on the binding, `cache.get(k)`, the only form that reaches the operation. A trait of the module that one of its functions, impl methods or trait signatures takes as a `cap` prints `@capability` without a mark, first among its decorators unless a `Decorator` mark places it, so a raise without marks loads (R842); a capability trait no function of the module takes keeps `@capability` only through its mark.

**Pattern marks (R1365, R1366).** A `match` pattern is a node of the walker: the pattern of arm i of a `match` with n arms is the statement's path plus `n + i`, after the arms' blocks at `0` to `n - 1`, and child k of a pattern (field k of a constructor pattern, element k of a tuple, or-pattern or slice pattern) is the pattern's path plus `k`; a statement's patterns are walked after it and before its arms' blocks (R1365). A pattern has no span, so elaboration joins a pattern's mark by the span of its `match` statement and the pattern's path below the statement. A constructor pattern field written `f=p` carries `Keyword`; a field without it prints by position, except that a field out of its declared place, and every field after a keyword field, prints by keyword, so a raised pattern never binds another field; a pattern that names fewer fields than its constructor declares prints the fields it names. A payload-less variant written `case A:`, which the lenient reader takes as `case A():` (N25), carries `Lenient("N25")` on the arm's pattern; raise prints `case A:` while the pattern is a payload-less variant and refuses the mark otherwise, and without the mark a payload-less variant prints `A()` (R1366).

**Guarded `match` (R1368).** Yan Core's `match` has no guards, so elaboration lowers a `match` with a guard to a labelled loop that tries each case in turn: per case, a one-case `match` on the scrutinee (on a copy of it, inserted as in R565, where the case's pattern moves out of it) with the case's pattern and an empty wildcard arm; in the arm, the guard's temporaries and an `if` on the guard around the case's body, and a `break` out of the loop after a body that does not end in `return`, `fail` or `become`; then a final `break`, or `unreachable` when the match is exhaustive by its cases: on a sum, `Option`, `Result`, tuple or record (the covering `match` checks it, R1546), where an unguarded case's pattern matches every value (a wildcard, a binder, an `as` of one, or a record or tuple pattern of such patterns, the catch-all of W853), or where the `bool`, integer and list-length coverage of R606 and R1547 shows it (R1540, RFC 0220 D3). Raise reads exactly that shape back, with either ending, with or without marks, as one `match` whose cases keep their guards, leaving out the inserted copies; pattern marks join by each case's span (R1365, R1366). A guard whose temporaries do not fold into its condition stops raise, so the loop never prints as one-arm matches. A loop of that shape written by hand prints as the guarded `match` it elaborates like. A block raised with no statements prints `pass`.

**Short-circuit operators (R1369).** Yan Core has no short-circuit operator, so elaboration lowers `x and y` to a join point `k` with one `bool` parameter, whose body is the rest of the block, followed by an `if` on `x` whose `then` arm computes `y` and jumps to `k` with it and whose `else` arm jumps to `k` with `false`; `x or y` is the mirror, its `then` arm jumping with `true`. Raise reads exactly that shape back as the operator, with or without marks: nested on either side, as a `while` test (the join point's body then starts with `if v {} else { break }` before the loop's body), as a `match` guard (the join point's body is the guard's `if`, R1368) and wherever else a `bool` value is read; the `break` that ends a guarded case, which lands at the end of a join point's body when the case's body ends in a join, prints as nothing. A join point of that shape whose parameter is read other than once stops raise. A conditional expression `y if x else False` or `True if x else y` elaborates to the same tree and prints as `x and y` or `x or y`.

**Capture patterns (R1370).** A case written `case P as n` lowers to an arm with pattern `P` that starts with `let n = s`, or `let n = copy s` for a scrutinee `s` that is not `Copy`; the arm's pattern carries `Captured`. Raise prints `case P as n` and leaves that binding out while the arm starts with it, in a guarded `match` too, where the binding comes before the guard's temporaries (R1368), else refuses the mark, and a scrutinee temporary read only by the `match` and those bindings folds into the `match`. In an item with a name-table entry, an arm without the mark prints that binding as the first statement of the case, as written; before a guard's temporaries, where no written statement can stand, and in an item without an entry (hand-written `.yir`, `--bare`), such a binding of a name to the whole scrutinee prints as the capture, which elaborates to the same tree.

**Std derives without marks (R1373).** A `@derive` of a std trait (10.4) leaves no impl in Yan Core, so an item with a name-table entry prints it from its `Derived` marks. An item without an entry (hand-written `.yir`, `--bare`) prints `@derive` with each std trait, in 10.4's order, that Yan Core obliges its record or sum to implement and no impl of the module gives: each supertrait of a trait it has an impl of; each bound of a type parameter that a call of a module function or of a std function instantiates at it, or that a generic record or sum of the module instantiates at it in a parameter's, a `let`'s, a field's or a result's type; each supertrait of an obliged trait (R1217); and, for `Eq`, `Ord`, `Hash`, `Show` and `Wire`, the same trait of each module type a field of an obliged type names, alone or inside a list, set, option, map or tuple (R872). The bounds of `std.cmp.eq`, `std.cmp.ne` and `std.fmt.show` oblige nothing: elaboration lowers `==`, `!=` and an f-string piece to them without checking them. A std trait the std sources declare, as `Cli`, is obliged only while the module declares it (R1351). A module that declares a derivable std trait which no raised `@derive`, bound, supertrait or impl names stops raise, so the raised module never loses the declaration (R1367).

**Trait functions on unnamed types (R1374).** A trait's function called on a value whose type has no path of its own (`int`, `list[T]`) is the function's name alone in Yan Core, `twice(let n)`. Where no function of the module and no local has that name and a trait of the module declares a function of it that takes `self` first, raise prints the call on its first argument, `n.twice()`, with or without a `Method` mark.

**Std constructors raised (R1571).** A call of the constructor of `Once`, `Lazy`, `Mutex` or `Atomic` (6.3) keeps its type argument in Yan Core, `std.sync.once.Once[i64]()`, and prints as `Once[int]()`, the one spelling that reaches the constructor, with no mark: the type argument in Yan Agent's names where Yan Agent writes it as an index (a name, or a name with arguments), and the module path otherwise.

**Effect order (R1472).** Elaboration evaluates a call's arguments in source order, binding each to a temporary, and passes the temporaries in parameter order. Raise folds a temporary read once into its read, except where that would move an effect: a temporary whose value has an effect (a call, other than a std call whose arguments are all `let`) stays a binding when, in the statement that reads it, an argument read before it is a temporary bound after it whose value has an effect or took such a temporary in. So `f(b=g(), a=h())` prints as `t = g()` then `f(a=h(), b=t)`, and the raised program runs `g` before `h` as written.

**Read and write order (R1579).** Raise keeps the source order of reads and writes as R1472 keeps that of effects, for every value, one without an effect included (`len(xs)`, a std call whose arguments are all `let`): a temporary whose value reads a binding is not folded past code that writes it, nor one whose value writes a binding past code that reads or writes it, where that code is a statement printed in place, a temporary bound in place because its own fold is refused, or what the statement that reads the temporary reads before it. A value that the statements after its temporary build folds as one temporary of all its parts, for this rule and for R1472's: a list, set or dict literal (`var t = std.list.new()` and the appends after it, its elements the parts), a comprehension (the loop that appends to it) and an `evolve` (`var t = copy p` and the stores to its fields). Where such a value does not fold, raise binds it in place after the statements that build it; a statement printed in place that has an effect, or took one in, counts for R1472 as a temporary bound in place. So `f(b=[xs.pop()], a=len(xs))` prints as `t = [xs.pop()]` then `f(a=len(xs), b=t)`, and `len(xs)` still reads `xs` after the pop.

**Raise (R565).** Raise removes every node that carries an origin mark. For Yan Core text without marks, such as hand-written `.yir` files, raise removes a node of an inserted kind only if elaborating the result inserts it again at the same place, so the raised item elaborates to the same Yan.

**Checking the laws (R564).** `tools/conform.py --laws` checks every law that applies (laws 1 to 6, and N7 for each niche surface) on every conformance program, with no extra case files. CI reports the results once the printers from Yan exist and gates on them from M3. `conformance/roundtrip/` holds cases that pin spellings the suite does not otherwise reach.

Law 1 also has a bare companion for every case it runs on: raise with an empty trivia table, print, elaborate the result, and compare item hashes with `elaborate(F)`; `yan view --bare` produces the raised text. A case that passes law 1 and fails the companion shows a mark covering for a raise bug, and fails law 1 (R842). `tools/conform.py --laws` runs law 1 in strict mode and runs the companion.

**Std items by reference (R1367).** The std items an elaborated module declares (std classes and sums, the std traits of R1351 and the std items written in Yan) are those the names it refers to reach. A name is a reference where the tree uses it: an expression name, an attribute or method name, a type, bound, trait or `dyn` path and the words of an error union or dimension, a pattern's constructor, constant or capture, a decorator and its arguments, a capability list, a `reveal` or re-export target. A name being declared or bound (an item, parameter, field, variant, type parameter, associated type, local or loop label), a keyword argument's or a keyword pattern field's name, a view's `from` names, the text of a literal (a string, an f-string's literal pieces and format specs, a byte string, a character, a number), an `asm` template, an extern's ABI, library and link names, an erased lemma's lines, comments and docs are not references. `**` and `**=` name `std.math` (R657) and a byte string literal names `bytes` (R1275) with no word. So every spelling of one tree declares the same std items: `case Err(error=e)` and `case Err(e)`, `x **= e` and `x = x ** e`, a typed codec call and its schema literal written out (R1361). A reference counts whatever it resolves to, a local included.

N7 is checked as a lens law pair (RFC 0065 D3, R996): for each niche surface S, PutGet `S(elaborate(F)) == F` and GetPut `elaborate(S(W)) == elaborate(W)` run as one seeded property test parameterised by surface, over generated modules as well as the conformance programs, and a failure prints the smallest counterexample found.

**Item identity.** An item's hash is defined in section 3.6. Two items with the same hash are the same item, whichever surface they came from.

### 16.6 Yan Meta: the lab and canary surface

Yan Meta (言元; 元语言, "metalanguage") is the dense ASCII surface and the lab, kitchen sink and canary of the language (R516, R776): where Yan and Yan Core try syntax and features before committing to them. Files use the extension `.ymt`. It covers layers L0 to L6. Its print-only view, `yan view --as ymt`, ships in M3 beside the Yan printer, printing any Yan Core item with no spelling notes (R563); its reader, lenient reader and spelling-note round trip are built in M4. Any Yan Core item prints as Yan Meta. Yan Meta adds only syntax (law 1): every Yan Meta module elaborates to the same Yan Core items, with the same hashes, as its Yan projection. Where Yan Meta leaves a conversion, a `None` or a loop implicit in its text, the Yan Core text is explicit (law 5). The full reference, with the lexicon, precedence, grammar, spelling-note model and one entry per form, is RFC 0001 (`rfcs/0001-yan-meta.md`); it moves into this section before the Yan Meta build starts.

**Admission (R517).** A Yan Meta form is admitted only if it passes all five rules:

1. **K1 Same core (R768).** It lowers to Yan Core: the core, or an accepted Yan Core extension (26.6). Yan need not have idiomatic syntax for it; Yan prints it as 15.4 says. A form that needs an extension is rejected with a diagnostic naming it until the extension lands.
2. **K2 No invented hashed names.** A lowering never creates or drops a name the item hash includes (3.6).
3. **K3 Recognisable.** The printer has a decidable recogniser for the lowered shape, and the grammar is LL(1) after the four factorings of RFC 0001 section 4.
4. **K4 Spelling kept like comments.** Where several spellings elaborate to one tree, the author's choice is a spelling note (16.5): `ymt(elaborate(F), spelling(F)) == F`. A tree with no notes prints with each shape's default.
5. **K5 Five facts visible.** Each of the five facts (law 4) keeps a mark in the text. A form may move a mark to the definition (variadic parameters, properties) but never drop it.

**Lifecycle (R777).** Every Yan Meta form carries a stage in RFC 0001: `experimental`, `stable`, `graduated` or `retired`. Forms accepted on 2026-11-01 are `stable`; a new form enters `experimental`. A form becomes `stable` by an accepted row, once it appears in the std or examples corpus and law 6 of 16.5 holds for it over the whole suite with and without spelling notes. It `graduates` when Yan or Yan Agent adopts its spelling, or the extension behind it lands in Yan Core, with a probe on the R566 harness showing models read and write it and a reviewer reading its `yan view --as yn` print without the note; Yan Meta keeps reading it. A `retired` form is withdrawn within the preview window of 20.6, and until then `yan fmt` rewrites each use to the default spelling of the same tree, so no item hash changes. The forms that need no core change (RFC 0029 D3, R779) are RFC 0001's "Yan Meta additions", all `experimental`; the forms that need one wait on 26.6 (R780 to R786 and the rows before them).

**Lab opt-in (R778).** A module that uses an experimental form names it in a header line, `@lab(trains, defer)`; use without the line is E001, naming the form and the line to add. `@lab` is a spelling note (16.5) and hash-neutral. An experimental form is a preview (20.6): outside the compatibility promise, and a published package at 1.0 or later may not contain a `@lab` line (E002).

**Keyboard rule (R520).** Every Yan Meta token outside string literals and comments is ASCII, so all of Yan Meta can be typed on an ordinary keyboard. Unicode is allowed in strings and comments, as in every surface (R338). Operator glyphs outside ASCII are not admitted, even as aliases.

**Open admission (R521).** Any form that makes Yan Meta more expressive is admitted if it passes K1 to K5. Yan Meta therefore admits forms that Yan Agent and Yan leave out: shadowing, `where`, for-else, `goto` to join points, parallel assignment, try/catch over typed failures, `defer`, null as `None`, lossless implicit widening, `extends` as delegation (no subtyping), `async`/`await` as branch and join inside `par concurrent`, file-local operator fixity, tacit trains and the rest of RFC 0001's catalogue. Forms that need an accepted extension (macros, `@memo`, effects with resume, symbols, `any`, `recover`, `atomic`, `eval`) wait for it. Out: operator glyphs outside ASCII (R520), juxtaposition calls and implicit multiplication (ambiguous, law 3), global monkey patching (law 6) and multi-shot continuations.

**Core spellings.** `:=` binds, `<-` assigns, `=` is equality, prefix `~` marks mutation, `!` in a type and `!!` in code mark failure, `|-` lists capabilities, `|>` is the pipeline, `e |?` opens a match, `||` and `|||` are `par` and `par concurrent`, and `<~` sends and receives on channels. Precedence comes from an operator's characters, so a file parses before any import is resolved; a file may declare fixity for operators it defines or imports, relative to an existing operator, for that file only.

### 16.7 Planned niche surfaces (R536 to R550)

A niche surface is a small, domain-shaped language over Yan. It may be a spelling of a subset of Yan, or it may give its items semantics of their own (R568). None is part of 0.1.0. The reference for each is RFC 0002; each enters this section normatively through its own RFC, with its grammar, subset predicate, projection column (16.3), diagnostic codes and conformance column.

**Admission (R536).** A niche surface is admitted only if it meets all nine rules:

1. **N1 Semantics (R568, R768).** It lowers to Yan Core, the core or an accepted Yan Core extension, which Yan prints as 15.4 says; or it defines semantics of its own under the boundary rules below. Its RFC says which, per form.
2. **N2 Subset with a checker.** A decidable predicate says which items print in the surface; outside it, `yan view --as <name>` reports the first excluding construct, as 16.4 does for Yan Agent.
3. **N3 One printing.** Law 8 holds as for Yan Agent and Yan. Sugar is recovered from the Yan Core tree, from stage-0 metadata attached by the lowering, or from the trivia of 16.5, which come from the reader's lossless syntax tree (R995).
4. **N4 Same item hash.** A lowering never creates or drops a hashed name (3.6); generated names follow a fixed rule.
5. **N5 Five facts visible.** Each of the five facts (law 4) keeps a mark in the text.
6. **N6 Crate.** `yan-<name>` holds the lexer, parser, AST and lowering into `yan-hir`, and touches nothing below it. A surface engine (R568), if the surface has one, is a separate crate `yan-<name>-engine` or a std package, at the runtime layer beside `yan-rt` (R576).
7. **N7 Round-trip laws.** For surface S: `S(elaborate(F)) == F` byte for byte for canonical F, and `elaborate(S(W)) == elaborate(W)` by item hash for any Yan W in the subset. The pair is tested as lens laws, as 16.5 says (R996).
8. **N8 Names and diagnostics.** A column in 16.3 for names it spells differently; messages render per surface (R297); new codes only for its own syntax.
9. **N9 Files and lexis.** Extension `.<name>`, one surface per file, any mix per package, calls across surfaces by name; lexical rules as 13.1.

| Row | Surface | Extension | Job | Lowers to | Waits for | Track |
| --- | --- | --- | --- | --- | --- | --- |
| R537 | Yan Schema 言契 | `.ysd` | wire schemas and remote interfaces with version history | `derive(Wire)` types, refinements, `@remote` traits, R406 converters | streams over `Remote` (R555) for stream methods | practical |
| R538 | Yan Prompt 言询 | `.ypm` | typed model programs | `model.generate_chat` and `validate` (17.4) | none | practical |
| R539 | Yan Query Language 言查 | `.yql` | typed table queries | `LazyFrame[R]` plans (11.9) | none | practical |
| R540 | Yan Shell 言行 | `.ynsh` | capability-safe shell scripts | line iterators, rooted handles, argv-only `proc` (R448) | none | practical |
| R541 | Yan Workflow 言序 | `.ywf` | durable workflows | `@durable` functions (R416, R453), durable timers (R552) | `@yan/durable` (M4) | practical |
| R542 | Yan Infra 言基 | `.yinf` | infrastructure with plan and apply | resource capabilities with `Deferred[T]` results | dry-run handler class (R554) | practical |
| R543 | Yan Binary Format 言码 | `.ybf` | binary layouts with checked parsers and writers | view-backed records over `View[u8]`, `@layout(bits)` for LSB-first registers | none | practical |
| R544 | Yan Dataflow 言川 | `.ydf` | synchronous dataflow on the embedded profile | state records and step functions under `executor` or `srp` (R323) | none | practical |
| R545 | Yan Delegate 言代 | `.ydl` | contracts whose bodies are generated by the agent loop and pinned by hash | functions with pinned bodies; Yan Agent holes (R212) before a body exists | none | research |
| R546 | Yan Probabilistic 言随 | `.ypb` | probabilistic models with inference as handlers | a `Prob` capability in `@yan/prob` over seeded `rand` | `grad` (11.5) for gradient samplers | research |
| R547 | Yan Protocol 言礼 | `.ypc` | session-typed protocols | `@linear` state types (R443) over `std.chan` | none | research |
| R548 | Yan Spec 言规 | `.ysp` | specs checked against actors by trace refinement | `std.sim` models and replay checks (17.7) | none | research |
| R549 | Yan Law 言法 | `.ylaw` | statute-shaped rules with default logic | `uses none` functions over `Money` (11.7) | none | research |

**Design bases (RFC 0065 D8 to D10, R1001).** The Yan Binary Format RFC starts from the EverParse 3D constructs (dependent records, validators that never read out of bounds, no double fetch) as its core forms, with a Kaitai Struct importer after the reader. The Yan Law RFC starts from the Catala default calculus as its semantics. The Yan Workflow RFC starts from event-history replay as in Temporal, with determinism from law 7 and workflow versions pinned by item hash.

**Own semantics (R568).** A niche surface is exempt from law 1. Inside its items it may define behavior that Yan cannot express, such as three-valued logic, inference as evaluation, or clocked time. These rules still bind it:

1. **Boundary signature.** Every item another surface can call has a signature in Yan Core types, with `fail` and `uses`. Calls across surfaces go through that signature only, and checked Yan Core sees the item as that signature.
2. **Laws kept.** Laws 2 (safe by default), 4 (five facts), 6 (local reasoning) and 7 (deterministic by default) hold under the surface's own semantics. Effects happen only through capabilities named in `uses`, so capability ceilings, `nondet` and record and replay apply unchanged.
3. **Two routes.** A form either lowers to checked Yan Core, which keeps N4, N7 and the one back end, or runs on a surface engine: an interpreter or compiler in `yan-<name>-engine` or a std package, linked to its boundary signature as an extern item is (section 12). N6 allows the engine crates. Lowering is preferred where it can express the form.
4. **Engine items.** For an item on an engine, N2, N3 and N7 apply to its boundary signature only. `yan view --as yn` and `--as yag` print the signature and report the body as "<name> semantics (R568)". The item hash covers the canonical surface text and the engine's identity hash (R348).
5. **Conformance.** The surface's conformance column tests its semantics, including determinism under two hash keys (M0), and every engine item passes `yan test --ub`.

**Order (R550).** No niche surface is built before 0.1.0. After 0.1.0, Yan Schema comes first, then Yan Prompt, then Yan Query Language and Yan Shell; Yan Workflow and Yan Infra follow the items they wait for. Each surface ships first as a print-only view, `yan view --as <name>`, before it has a reader.
