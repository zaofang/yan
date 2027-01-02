## 3. Yan: kinds, types and terms

Yan Core is a typed intermediate language in administrative normal form. Every intermediate value is named, every parameter and argument states its convention, every capability is an explicit parameter, and every operator is a named function. Yan Core has a text format (`.yir`) used for golden tests and debugging; the grammar in 3.5 is that format, and it MUST round-trip through the Yan Core parser and printer. Yan Core performs no inference: every `let` carries its type and every generic application lists its arguments.

### 3.1 Kinds

Kinds other than `Type` exist only at compile time and MUST be erased before code generation.

| Kind | Inhabitants |
| --- | --- |
| `Type` | value types; also a stage-0 value (section 10.4) |
| `Nat` | natural literals and size variables (positional array axes, fixed arrays, `Vec` widths, user `Nat` parameters such as `SMatrix[R, C, T]`) |
| `Dim` | rational exponent vectors over base dimensions (units, section 11.4) |

### 3.2 Scalars

| Yan Core | Yan Agent | Yan | Notes |
| --- | --- | --- | --- |
| `i8` ... `i128` | `int8`, `int16`, `int32`, `int128`; `int` is 64-bit (`int64` is lenient, N27) | `i8` ... `i128`; `int` = i64 | two's complement; overflow checked (3.4) |
| `u8` ... `u128` | `uint8` ... `uint128` | `u8` ... `u128` |  |
| `f16`, `bf16`, `f32`, `f64`, `f128` | `float16`, `bfloat16`, `float32`, `float128`; `float` is 64-bit (`float64` is lenient, N27) | `f16`, `bf16`, `f32`, `f64`, `f128`; `float` = f64 | IEEE 754; `f128` is software, correctly rounded `+ - * / sqrt fma` and conversions |
| `dec128` | `decimal` | `dec128` | IEEE 754-2008 decimal128 (11.7) |
| `bool`, `char` | `bool`, `char` | `bool`, `char` | `char` is a Unicode scalar value (4 bytes), never a grapheme |
| `Addr` | `Addr` | `Addr` | unsigned, the target's address width (u64 on 64-bit, u32 on CHERIoT); never a length or index; `size_of[Ptr[T]]` may exceed it |

Large integers are the library type `BigInt` (Yan Agent `bigint`).

### 3.3 Strings and bytes

- `Str` (Yan Agent `str`) is immutable UTF-8 with a 23-byte small-string optimization. It has no O(1) integer indexing and no single "length". Views are explicit: `bytes()`, `chars()` (Unicode scalars) and `graphemes()` (UAX #29). Counts are `byte_len()`, `char_count()` and `grapheme_count()`.
- Slicing takes `StrIndex` values returned by searches. Slicing by byte offset checks that both ends fall on char boundaries and panics with kind `bounds` otherwise. A borrowed part of a `Str` is a `StrView` (4.5).
- `StrIndex` (`std.text`) is a byte offset into a `Str`. It is `Copy`, `Eq`, `Ord`, `Hash` and `Show` (it prints the decimal offset), has no arithmetic and no constructor from an integer, and is not tied to one `Str`: the check that uses it refuses an offset out of range or inside a char and never rounds, but cannot tell an index taken from another `Str` that lands on a char boundary (R1421).
- On a `Str`, `start()` and `end()` are the offsets 0 and `byte_len()`; `after(i)` and `before(i)` step one char and panic with kind `bounds` past either end or when `i` is not a char boundary; `index_at_byte(n)` (O(1)) and `index_at_char(k)` (O(k)) give `None` off a boundary or out of range; `i.byte_offset()` is the offset as `int` (R1422).
- `slice_bytes(a, b)` is the `StrView` of bytes `a` to `b`, panicking with kind `bounds` unless `0 <= a <= b <= byte_len()` and both are char boundaries; `is_char_boundary(n)` is O(1), `True` at 0 and `byte_len()` and `False` outside them (R1423).
- `s[i:j]` (Yan `s[i..j]`) with `StrIndex` ends is exact: an omitted end is `start()` or `end()`, the result is a `StrView` of `s` where one is expected and a new `Str` elsewhere, and it panics with kind `bounds` unless `i <= j <= byte_len()` on char boundaries, the message naming the refused end. A step, or an end of another type, is E201. It is not the lenient char slice, so it is legal under `--strict` and in Yan (R1425).
- `s[i]` with a `StrIndex` is the `char` that starts at `i`, panicking with kind `bounds` at `end()` or inside a char (R1426).
- `find(part)` and `rfind(part)` return the `StrIndex` where the first or last occurrence of `part` starts, or `None`; an empty `part` is found at `start()` and at `end()`. Yan Agent's lenient reader reads Python's `-1` sentinel tests of one as tests for `None` (N62), and any other `int` use of a `StrIndex` is E201 with a note naming `byte_offset()` and `index_at_char(k)` (R1428, R1429).
- Normalization (NFC, NFD) is explicit. Case mapping is locale-independent; locale-aware operations live in `@yan/i18n` (ICU4X).
- `std.unicode` (R331) holds every locale-free algorithm, all `uses none`: `nfc`, `nfd`, `nfkc`, `nfkd` and `is_nfc` (UAX #15); default full case mapping `to_lower`, `to_upper`, `to_title` and full case folding `casefold`, `eq_casefold`; `graphemes`, `words`, `sentences` (UAX #29 default rules) and `line_breaks` (UAX #14); `width` in terminal columns (UAX #11 with UTS #51 emoji presentation); `skeleton` (UTS #39); and typed UCD properties. `==` and `Ord` on `Str` compare scalar values, which equals UTF-8 byte order; canonical equivalence is opt-in through `nfc` or `eq_canonical`. f-strings and `Show` never consult a locale (R336).
- The Unicode version is pinned per edition, so grapheme, case, normalization and UAX #31 results never change under a fixed edition. Tables are generated from the UCD and shared by every implementation; the 0.1.0 edition pins Unicode 18.0 (SQ25, amended by R330).
- `Bytes` is arbitrary octets. `OsStr` holds platform strings, bytes on Unix and WTF-8 on Windows: an environment value, argument or directory entry that is not UTF-8. A path is not one: `Path` is UTF-8 (R587).
- There is no symbol type: interned strings are `Interner[T]` in std.collections, which hands out `Copy` keys (R445).

**In-place concatenation (R388).** When the left operand of `Concat` is a uniquely owned value at its last use (`s = s + t`, `s += t`, `xs = xs + [x]`, `xs += ys`), the result reuses its block with amortized doubling growth. The heap form of `Str` is `{ptr, len, cap}` within its 24 bytes. W822 flags `+` in a loop on a `Str` or `List` that is not at its last use.

### 3.4 Integers and floats

There is no implicit widening or narrowing. Integer literals take any integer type whose range contains them, and any binary float type (`f16`, `bf16`, `f32`, `f64`, `f128`) in which their value is exactly representable, so `x * 2` and `f(3)` work for a float `x` and a float parameter; a variable never converts (R656). A one-character `str` literal (without a prefix or with `r`) likewise takes type `char` where `char` is expected, so `c >= "0"` and `"a" in cs` work for a `char` `c` and a list of `char` `cs` (R802); the left operand of `in` is checked against the element type (E201). Yan Agent's lenient reader also takes a `char` where `str` is expected as its one-character `str` (N36, R830); Yan does not. `x as T` is checked and panics with kind `overflow` when the value does not fit; `checked_as[T](x)` is `x as T` as a function and is the only checked spelling in Yan Agent; `wrap_as` and `sat_as` convert explicitly (R1112); `try_as[T](x)` returns `Some` of the value when it fits `T` and `None` otherwise (R1122); `trunc_as[T](f)` converts a `float` into any integer type `T`, `bigint` included, truncating toward zero, and panics with kind `overflow` when `f` is NaN or the result does not fit `T` (R1123, R1397); `float(x)` takes every integer type and rounds once, ties to even (R1396, section 11.1). Arithmetic families are `wrapping_*`, `checked_*` (returning `Option`), `saturating_*` and `overflowing_*`. Yan Agent's lenient reader takes an `int` variable where a `float` is expected, or mixed with a `float` operand, as `float(x)` (N38, R833).

- Overflow is checked in every build mode. Builds never change behavior. The range solver (section 8.6) removes provable checks; hot paths use `wrapping_*`, `wrap_as` and `sat_as`.
- `//` and `%` on integers panic with kind `div_zero` when the divisor is zero; `int / int` with a zero divisor gives ±∞ or NaN, as float division: +∞ for a positive dividend, −∞ for a negative one and NaN for zero (R1395).
- Bit operators (R682). `& | ^ ~ << >>` work on the fixed-width integer types and `int` through `Bits`, on the two's-complement pattern. `>>` is arithmetic on signed types and logical on unsigned ones. `x << n` is `x * 2**n` exactly or panics with kind `overflow` when a shifted-out bit differs from the result's sign bit; `bits.wrapping_shl` discards those bits. The shift amount may be any integer type, and a negative amount or one at least the width panics with kind `overflow`. On `bigint`, `& | ^ ~` act on the infinite two's-complement form, `<<` and `>>` never overflow, `>>` floors, and a negative amount panics with kind `overflow`.
- On integers `%` is the floored remainder and `//` floor division, both exact. On a binary float type (`float`, `f32`, `f16`, `bf16`, `f128`) `%`, `//`, `%=`, `//=` and `divmod` are E201, with a fix naming `math.floor_mod`, `math.floor_div` or `math.floor_divmod` (section 17), whatever made the operand a float: a variable, a literal typed by the other operand or Yan Agent's reading of an `int` as `float(x)`; `math.fmod` is the truncated remainder and `math.remainder` the IEEE one (R1391). Yan Agent's lenient reader reads them on `float` as those `std.math` calls (N61, R1393). `int / int` is a correctly rounded `float` (SQ21). `round()` is half-even to an integer.
- Float division by zero follows IEEE: ±inf or NaN.
- Floats are strict IEEE 754 (section 7.7): no contraction, reassociation or flush-to-zero unless `@fast_math` or `@unordered` under `nondet`. There is no floating-point environment: no global rounding mode and no exception flags (section 11.1).

**Deferred traps (R380).** A panic with kind `overflow` or `div_zero`, or from a failed `as`, MAY be raised after the operation that caused it, but MUST be raised before the next observable event: a capability operation, an atomic or volatile access, an FFI call, the function's return, or a loop back-edge outside the current strip of at most 64 iterations. Until then the wrapped value may flow only into arithmetic and into checked indexing. The panic names the first overflowing operation in iteration order, so its message is identical in every build mode and backend. This lets a checked loop vectorize: the compiler ORs the overflow flags of a strip and tests once.

### 3.5 Yan Core text grammar

This is the complete grammar of `.yir` files. `{X}` is zero or more, `[X]` optional, `"t"` a terminal. Line comments start with `--` and carry conformance headers.

```
Module   ::= "module" Path {Item}
Item     ::= {Attr} (Fn | Gen | Record | Sum | Newtype | Trait | Impl | Const | Lazy | Test | Extern | Inst)
Inst     ::= "inst" (Fn | Gen)                            -- only after optimization (R772)
Attr     ::= "@" Name ["(" AttrArg {"," AttrArg} ")"]
Vis      ::= "pub" | "pkg"                                -- R1069
AttrArg  ::= [Name "="] ConstVal

Fn       ::= [Vis] ["unsafe"] "fn" Path [TParams] "(" [Param {"," Param}] ")"
             "->" Type [From] ["fail" Type] {Contract} Block
Gen      ::= [Vis] "gen" Path [TParams] "(" [Param {"," Param}] ")"
             "->" Type [From] {Contract} Block                -- yields Type
Param    ::= ["comptime"] Conv Name ":" Type | "cap" Name ":" CapType
Conv     ::= "let" | "inout" | "sink"                -- R446
From     ::= "from" Name {"," Name}
CapType  ::= Path ["[" TArg {"," TArg} "]"]
Contract ::= "requires" Pred | "ensures" Pred | "decreases" Expr {"," Expr}
           | "example" Expr ["panics" Name [String]]      -- R1346
           | "cost" CostBound {"," CostBound}             -- R610
CostBound ::= ("steps" | "alloc") "<=" Expr

Record   ::= [Vis] "record" Path [TParams] "{" [Field {"," Field}] "}"
Field    ::= [Vis] Name ":" Type ["=" ConstVal]
Sum      ::= [Vis] "sum" Path [TParams] "{" Variant {"," Variant} "}"
Variant  ::= Name ["{" VField {"," VField} "}"]
VField   ::= Name ":" Type ["=" ConstVal]                 -- no Vis: its sum's (R1163)
Newtype  ::= [Vis] "newtype" Path [TParams] "=" Type ["where" Pred]
Trait    ::= [Vis] ["unsafe"] "trait" Path [TParams] ["is" Named {"+" Named}] "{" {"type" Name} {Sig} ["derived" "{" {Fn} "}"] "}"
Sig      ::= ["unsafe"] "fn" Name [TParams] "(" [Param {"," Param}] ")" "->" Type [From] ["fail" Type]
             {Contract} [Block]                               -- unsafe (R1289); cap Params are its uses (R1216)
Impl     ::= ["unsafe"] "impl" [TParams] Path ["[" TArg {"," TArg} "]"] "for" Type
             "{" {"type" Name "=" Type} {Fn} "}"
Const    ::= [Vis] "const" Path ":" Type "=" ConstVal
Lazy     ::= [Vis] "lazy" Path ":" Type "=" Path            -- top-level `Lazy`, read by calling it, `Path()` (R1325)
Test     ::= "test" Path Block
Extern   ::= "unsafe" "extern" String "lib" Name ["link" String] "{" {XItem} "}"
XItem    ::= ("safe" | "unsafe") "fn" Name "(" [XParam {"," XParam}] ["," "..."] ")" "->" Type
             [From] ["uses" "none"] ["nonblocking"]
           | "type" Name "drop" Path
           | ("safe" | "unsafe") "static" Name ":" Type
XParam   ::= Name ":" Type ["=" "len" "(" Name {"," Name} ")"] | Name ":" ("scoped" | "escaping") FnType   -- bound count (R1280)

TParams  ::= "[" TParam {"," TParam} "]"
TParam   ::= ["comptime"] Name ":" Kind ["is" Named {"+" Named}]
Kind     ::= "Type" | "Nat" | "Dim"                    -- R440
TArg     ::= Type | Nat | Dim

Type     ::= Scalar | "Str" | "StrView" | "Bytes" | "OsStr" | "Unit" | "Addr" | "Never"
           | "List[" Type "]" | "Map[" Type "," Type "]" | "Set[" Type "]"
           | "Tuple(" Type {"," Type} ")"
           | "Option[" Type "]" | "Result[" Type "," Type "]"
           | "View[" Type "]" | "MutView[" Type "]"
           | "Array[" AxisArg {"," AxisArg} "," Type "]" | "Table[" Type "]"
           | "Quantity[" Type "," Dim "]"
           | Path ["[" TArg {"," TArg} "]"]            -- nominal: record, sum, newtype
           | "dyn" Path ["[" TArg {"," TArg} "]"]
           | FnType
           | "{" Name ":" Type "|" Pred "}"             -- refinement
           | Type "|" Type                              -- anonymous error union, after "fail" or as a TArg (R1188)
           | "Ref[" Type "]" | "Ptr[" Type "]" | "Uninit[" Type "]" | "Vec[" Nat "," Scalar "]"
FnType   ::= ["par"] "Fn(" [Conv Type {"," Conv Type}] ")" "->" Type ["uses" CapSet] ["fail" Type]
Scalar   ::= "i8" | "i16" | "i32" | "i64" | "i128" | "u8" | "u16" | "u32" | "u64" | "u128"
           | "f16" | "bf16" | "f32" | "f64" | "f128" | "dec128" | "bool" | "char"
AxisArg  ::= Nat | Name | Type
CapSet   ::= "none" | Name {"," Name}

Block    ::= "{" {Stmt} "}"
Stmt     ::= ("let" | "var") Pat ":" Type "=" Rhs
           | Place ["except" Parts] "=" Rhs                     -- "except" only after optimization
           | "if" Atom Block ["else" Block]
           | "match" Atom "{" {Pat "=>" Block} "}"
           | "loop" Label {"invariant" Pred} ["decreases" Expr {"," Expr}] Block
           | "break" Label [Atom] | "continue" Label
           | "jp" Name "(" [Param {"," Param}] ")" Block       -- join point, declared before its jumps
           | "jump" Name "(" [Atom {"," Atom}] ")"
           | "ret" Atom | "fail" Atom | "yield" Atom             -- yield only in a Gen body
           | "become" Call                                      -- guaranteed tail call (R260)
           | "with" Name "=" ["dyn"] Atom Block
           | "deadline" Atom Block                              -- cancel scope ending at a MonoInstant (R788)
           | "par" ["concurrent"] "{" {Block} "}"
           | "comptime" "for" Name ":" Type "in" Atom Block
           | "comptime" "if" Atom Block ["else" Block]
           | "assert" Pred | "unreachable"
           | "unsafe" Block
           | "asm" "(" String {"," AsmOperand} ")"                -- only inside unsafe
           | "drop" Dropped | "reuse" Name "as" Ctor              -- only after optimization
           | Rhs
Dropped  ::= Name ["except" Parts]
Parts    ::= "(" Part {"," Part} ")"
Part     ::= Name {"." Name} ["if" Name]                     -- a path below the local, and its flag
Rhs      ::= Atom | Call | Call "?" ["via" Path] | "try" Call
           | Ctor | Proj | "copy" Place | "move" Place | Closure
Call     ::= Path ["[" TArg {"," TArg} "]"] "(" [Arg {"," Arg}] ")"
Arg      ::= Conv Atom | "inout" Place | "cap" Name
Ctor     ::= Path ["[" TArg {"," TArg} "]"] "{" [Name ":" Atom {"," Name ":" Atom}] "}"
           | "(" Atom {"," Atom} ")"
Proj     ::= Place
Place    ::= Name {"." Name | "[" Atom "]" | "[" "key" Atom ":" Type "]"}   -- the last, a dict's value (R1715)
Closure  ::= "fn" "[" {Conv Name} "]" "(" [Param {"," Param}] ")" "->" Type
             ["uses" CapSet] ["fail" Type] Block
Pat      ::= "_" | Literal | Name | Path ["{" Name ":" Pat {"," Name ":" Pat} ["," ".."] "}"]
           | "(" Pat {"," Pat} ")" | Pat "|" Pat | Literal "..=" Literal
           | "[" [Pat {"," Pat}] ["," ".." [Name]] "]"
Label    ::= "'" Name
AsmOperand ::= ("in" | "out" | "inout" | "lateout") "(" (Name | String) ")" Atom
           | "clobber_abi(" String ")" | "options(" Name {"," Name} ")"
Atom     ::= Name | Literal
ConstVal ::= Literal | Path ["{" [Name ":" ConstVal {"," Name ":" ConstVal}] "}"]
           | Path "(" [AttrArg {"," AttrArg}] ")"                -- `@access` regions (R982)
           | "[" [ConstVal {"," ConstVal}] "]" | "(" ConstVal {"," ConstVal} ")"
Expr     ::= Atom | Call                                       -- pure; in contracts only
Pred     ::= the decidable fragment of section 8.6, written with intrinsic calls over Atoms
Comment  ::= "--" to end of line
```

Rules on the grammar:

- Records, sums and newtypes are nominal. Tuples are structural.
- **Refinements (R1264).** A refined type `{x: T | p}` is structural: a value of it is accepted where `T` is expected, and the predicate is dropped. A value of `T` enters `{x: T | p}` only through the check of R340. Only the outermost refinement erases, since type arguments are invariant (R1265, 10.1): `list[{x: i64 | p}]` is not a `list[i64]` (E201). A newtype stays nominal whatever it wraps: it never converts implicitly, and `.value` unwraps it.
- **Literal-sized arrays (R1501, R1502).** An `Array` whose axes are all literal sizes is spelled `Array[d1, ..., dn, T]`, the sizes in written order and in decimal; it is a type of its own, so it names its sizes in every type argument, generic instance, impl head and reified type. Its storage is `List[T]` (11.2): a value of `List[T]` is accepted where `Array[d.., T]` is declared, and a value of `Array[d.., T]` where `List[T]` is declared, for the same `T`. Two arrays never fit each other by this rule, so `Array[3, T]` where `Array[4, T]` is declared is E201, and it applies at the top of a type only, as a refinement's erasure does: `List[Array[3, T]]` is not `List[List[T]]` (RFC 0206 D2).
- **Names (R1610).** A read of a name that is neither a binding in scope nor an item is E200 at the name, wherever the value goes, as an assignment to one and an `inout` argument are. `P.f`, where `P` is a type, a trait or the start of an item's path, names an item (RFC 0248 D2).
- **Conditions (R1557).** The condition of an `if` or `comptime if` is a `bool`: a binding of type `bool` or of a refinement of it (R1264), or a `bool` literal. Any other, such as an integer, a `Str`, a newtype of `bool` or a comptime integer, is E201 at the condition; Yan Core has no truth test, which Yan Agent's reader writes out (N15, R906) (RFC 0230 D1).
- **Patterns (R1558).** Each pattern of a `match` is of its scrutinee's type, and each part of a pattern of the type of the field, element or alternative it meets. A constructor pattern, with fields or a bare variant name, names a constructor of that type: the record itself, or a variant of the sum, bare or after its sum's name, `Option` and `Result` among them. A literal or range pattern's literals fit the type as a literal bound at it does, so a `StrView` has no literal pattern, and a range pattern is of an integer, a float or `char`, whose order it reads (R1650); a tuple pattern has as many parts as the tuple type, and a slice pattern matches a `List`, `View`, `MutView` or `Array`. A union matches a pattern one of its members does. Any other pattern is E201 at the `match`, naming it. A scrutinee whose type's values the module cannot name, such as a type parameter or a std type it does not declare, takes any pattern, as its coverage is not checked (R1545). The surfaces' `if e is P` and `let P = e else d` lower to a `match` (RFC 0230 D2).
- **Indexes (R1559).** An index into a `List`, `View`, `MutView`, `Deque` or `Array`, in a read and in an assignment's target, is an `i64`, the surfaces' `int`: a binding of type `i64` or of a refinement of it, or an integer literal. Any other, such as a `Str`, a `bool`, a float or another integer type, is E201 at the index. Yan Core has no range index, and reads a `Map` by `std.dict.index`, whose key is checked as its argument (RFC 0230 D3).
- **`let` patterns (R1560).** A `let` or `var` pattern is of its declared type as a `match` pattern is of its scrutinee's (R1558), part by part: a tuple pattern has as many parts as the tuple type, a constructor pattern names a constructor of it, and a literal part fits its part's type as a bound literal does. Any other is E201 at the pattern, naming the part that does not fit. A declared type whose values the module cannot name takes any pattern (RFC 0231 D1, amends R1558).
- **Irrefutable `let` patterns (R1563).** A `let` or `var` pattern matches every value of its declared type: the coverage check of a `match` on that type (R1545, R1546) decides it, with the pattern as the one case. One that leaves a value unmatched, such as a variant of a sum with two or more, a literal or a nested variant, is E503 at the pattern, naming a sum's missing variants or one witness value as R1545 does. A pattern that does not fit its type is E201 (R1560) and is not checked again, and a declared type whose values the module cannot name is not checked. A pattern that may fail goes in a `match`, which the surfaces' `let P = e else d` lowers to (R1558) (RFC 0232 D1).
- **Byte indexes (R1561).** An index into a `Bytes` or `ByteArray`, in a read and in an assignment's target, is an `i64` as R1559 says for a list, and the element it reads or writes is a `u8` (R579, R585). Any other index is E201 at the index, and an element bound or assigned at another type is E201 as any element read is (RFC 0231 D2, amends R1559).
- **Indexed types (R1562).** Yan Core indexes a `List`, `View`, `MutView`, `Deque`, `Array`, `Bytes` and `ByteArray` and nothing else. An index, read or in an assignment's target, into a value whose type the module can name as R1558 reads it (a scalar, `Str`, `BigInt`, a tuple, `Option`, `Result`, a `Map`, a `Set`, or a record or sum it holds) and that is not one of them is E201 at the index. A `Str` is read by `StrIndex` through a call (R1426), a tuple's parts are its fields `_0`, `_1`, and a `Map` is read by `std.dict.index`. A value whose type the module cannot name, such as a type parameter, is not checked (RFC 0231 D3).
- **Values of a dict (R1715).** `m[key k: K]` is the place of the value that a `Map[K, V]` or a `SortedMap[K, V]` holds under `k`, where the dict keeps it, and its type is `V`; `k` has type `K`. It stands wherever a place does and the parts after it go on from there: `m[key k: Str].hits = n`, `f(inout m[key k: Str])`, `xs[i][key k: i64]`. A key that the dict lacks panics with kind `bounds`, in a read and in a write, as `std.dict.index` does (R884), so no write inserts. Nothing moves out of it, as out of an element (E413). A value that is no dict, or a key that is no `K`, is E201. Yan and Yan Agent lower `m[k]` to it where the value is changed or lent (RFC 0280).
- **Type words beside a module's own type (R1565).** In a module that declares a record, sum or newtype named `Str`, `CStr` or `Unit`, the bare name is that type, and the built-in is the one-segment path `std.text.Str`, `std.ffi.CStr` or `std.prelude.Unit`, read where a type name stands as `std.time.TimeZone` is (17.2). The string literal then has type `std.text.Str` (`std.ffi.CStr` where one is declared) and the unit literal `std.prelude.Unit`.
- Dereferencing a `Ptr` (`read`, `write`), reading `Uninit`, `asm` and `RawCell` access are legal only inside `unsafe`. A `Ptr` may be built and passed wherever `unsafe` is permitted (12). `Ref`, `Ptr`, `Uninit` and `Vec` are Yan-only (L4 to L6) and MUST NOT appear in Yan Agent-elaborated code. `Ptr[T]` is never null; a nullable pointer is `Option[Ptr[T]]`.
- **`Uninit[T]` (R1662, RFC 0258)** is memory for one `T` with no value in it, named where `Ptr` is. `Uninit[T]()` makes one; `u.write(v)` takes `v` and puts it there, and `u.as_ptr()` is a `Ptr[T]` to the memory, each with `u` by `inout`. `u.assume_init()` takes `u` and returns the value: outside `unsafe` it is E903, and with any byte of the value not yet written it is undefined behavior, item 6 of 6.7. Nothing else reads the value, so a second `write` and the drop of an `Uninit` free no value that is in it. It is Send if `T` is and never copied, and its size and alignment are those of `T`.
- `unsafe fn` (R1010 to R1016). A call to an `unsafe fn` is an unsafe operation, legal only inside `unsafe` (E903, R1012); the caller's block asserts every `requires` holds. The body is not an `unsafe` block: each unsafe operation in it needs its own (E903, R1013). `Ptr` parameters and results are legal in any function where `unsafe` is permitted; only dereferencing needs `unsafe` (R1015). An `unsafe fn` is not a value: naming one anywhere but the callee of a call is E912, and there is no unsafe function type (R1016). A generator is never `unsafe` (R1010). A trait signature may be `unsafe`; an impl defines it with an `unsafe` method, and an impl method is `unsafe` only when it defines one (E298), so a method an impl adds beside the trait's is never `unsafe`; a call of an unsafe method is an unsafe operation (E903) (R1289, amends R1010).
- **Calls through a bound (R1343).** A call of a trait's function through a bound on a type parameter, or on a `dyn` value, names the trait that declares the function, `Same.same(let x, let y)`, as a call on a concrete type names the type, `P.same(let p, let q)`; it dispatches on the type of its first argument. A bare `same(let x, let y)` names the module's function `same` when there is one, and otherwise dispatches on its first argument as well. The surfaces print a call through a bound as `x.same(y)` (17.2).
- **Std trait declarations (R1351, R1352).** A module that names a trait of the std sources and declares no trait of that name declares it in its elaborated Yan Core, marked `@std`, with the std sources' signatures lowered as a module trait's are (R1216): `@std pub trait Sched { fn width(let self: Self) -> i64 }`. A call through a bound on it is checked against those signatures as a call through a trait of the module is: its result type (E201), its failure (E310) and its arguments (E202). A std trait with a method that has no signature in Yan Core yet is not declared (R1351). A `@std` declaration is the std trait, not a trait of the module: its functions are not functions of the module, so instantiating a bound on it at a std handler type whose operation a call through the bound does not reach is E017, as with no declaration (R1246), and the surfaces, raised from Yan Core, leave the declaration out (R1352).
- **Item attributes (R1354).** Yan Core's item attributes are `@linear` on a record or sum, `@newtype` on a record, `@layout` on a record, sum or newtype, `@thread_affine` on an extern block, `@shared` on a trait (R1624), `@cases(n)`, `@explore` and `@replay(path)` on a function or test, `@draws(p = f)` on a function (R1639), `@tool` on a function, `@export("name")` on a function without type parameters (R1656), `@inline` and `@cold` on a function or generator, and `@std` on the declaration of a std trait (R1351); each takes the arguments the elaborator writes. Any other item attribute, one of these on another item or with other arguments, and one written twice on an item, is E146 at the attribute, and none is dropped silently. So is `@std` on a trait the std sources do not declare, and a `@std` declaration other than the one R1351 gives its trait, line for line as Yan Core prints it, at the declaration.
- **Calls through an undeclared std trait (R1355).** A call through a bound on a std trait, or on a `dyn` value of one, in a module that does not declare that trait is E200: Yan Core declares each std trait it calls through (R1351). A module that names a std trait also names the types its signatures fail with, whichever std module declares them, so it can declare the trait: `Time` with `Cancelled` and `Timeout`. A call through a bound on a std trait the elaborator cannot declare is E017, whichever of its functions it calls.
- `Call?` propagates a failure; `via` names the `From` conversion when the error types differ and injection does not apply (8.1). `try Call` reifies the outcome as a `Result`.
- Arithmetic and comparison are calls to named intrinsics (`add_checked_i64`, `eq_f64`, ...); there are no infix operators in Yan.
- Value-producing `if` and `match` are written with join points: `jp k(x: T) { ... }` is declared before the branch, and each arm ends in `jump k(a)`. Join points map one to one to Cranelift block parameters. A join point body that ends without `ret`, `jump`, `fail`, `become` or `unreachable` continues after the statement of its block that jumped to it (R764). A join point body is a block: what the join point's parameters and its body bind is in scope in the rest of the body only, so before the jump, after it and after the block that declares the join point a read or an assignment of such a name is E200 and an outer binding of the name is in scope again (R1516). A value leaves the body through a jump's arguments, or by the code written in the body; what a `par` branch binds in its join point bodies follows 9.2 (R1517).
- **A body's end (R1538, R1539).** A function, method, `inst` or closure body leaves by `ret`, `fail` or `become`, or not at all: a path on which control reaches the end of the body is E201 at the body's last statement, or at the function's name when the body is empty, whatever its return type, so a `-> Unit` body ends each path with `ret ()`. The end of a generator's body ends its sequence and the end of a test's body passes it: each may be reached, and is an exit that hands the body's `inout` parameters back (R1528) (RFC 0220 D1). Whether a path reaches the end is read off the control-flow graph the move analysis builds for the body (4.2). A join point body that ends without an exit goes on as R764 says, after the statement of its block that jumped to it, and a jump from another join point's body leaves that join point's continuation in place. An `if` or `comptime if` on a literal `true` or `false` enters only the arm the literal selects, and the other arm is still checked; every arm of any other `if` and of a `match` is entered. A `loop` is left only by a `break` to it. `ret`, `fail`, `become` and `unreachable` end a path, and a call never does, whatever its result type (R1539, RFC 0220 D2).
- The runtime exclusivity check of section 4.3 is the intrinsic `exclusive_check(i, j)`, which panics with kind `exclusivity` if its two indices are equal. `exclusive_check[K](a, b)` takes two keys of a dict in their place, and panics if a dict finds one entry under both: if they are equal, and floats as `total_cmp` orders them, so a NaN and a NaN.
- **Place arguments (R1467).** An `inout` argument may be a place with a field or element projection, `bump(inout q.a)`, `swap(inout q.a, inout xs[i])` (RFC 0191 D1); `inout x` of a whole binding is an atom. Every backend and the reference interpreter pass it by value-result: after the call's other arguments, each place argument in order is read, its index atoms with it, into a fresh variable that the call takes `inout`, and once the call returns each variable is stored back into its place, in the same order. Under 4.3 no other access reaches the place during the call, so this gives the result passing the place itself would. The loan analysis lends the place itself, so a place argument that overlaps another argument of its call is E402 (4.3); Yan Core runs no solver, so two element steps of one root are distinct there only right after an `exclusive_check` of their indices or keys (4.3), and elaboration passes a pair that it guards so through variables. A place argument is E017 where its store could not run as R765 requires: in a call that propagates its failure (`Call?`) or is a `become`, or one in a contract, an assertion or a loop invariant; in a `let` whose pattern binds the place's root, or an assignment whose target's root is the place's root; and where Yan Core does not show the place's type. Elaboration takes such a call's outcome with `try` first and stores before it propagates.
- `drop` and `reuse Name as Ctor` appear only after the ownership passes (5.3); in checked Yan Core either is a validator error (R770). The same holds for the drop list of `?` (R871): `f(x)? drop a, b` drops the listed locals on the failing edge, after the call and before the function returns, in the order written; a local with a drop flag is listed too and is dropped only if its flag is set. `drop x` runs the drop glue of `x`'s type, which `yan-mir` generates per layout. `drop x except (a.b, c if _q0)`, in a drop list too, leaves out the parts of `x` that have moved: `a.b` moved on every path, and `c` where its flag `_q0` is clear; a boxed part's block is freed either way (R1590). `x.a except (a.b) = v` leaves the same parts, named from `x`, out of what the write drops (R1591). `reuse x as Ctor` gives `x` the value that `Ctor` makes, in the blocks of the value it held: the variant of `x` is known there and every field of it that owns something has moved, or the post-optimization check is I001. A field that is stored in a block takes one of the same size that `x` had, or a new one, and a block that no field takes is freed (R1666). There is no `dup`: Yan has no implicit reference counting.
- **Instances (R772).** An `inst` item is a generic `fn` or `gen` specialized by monomorphization or comptime specialization (`yan-opt`, 22.3). Its brackets hold concrete type, `Nat`, `Dim` and comptime arguments, never parameters: `inst fn id[i64](let x: i64) -> i64 { ... }`. A call `id[i64](x)` names the instance when one exists. The instance key is the generic item's hash plus the hashes of its arguments, so every module that instantiates `std.list.len[i64]` shares one instance. Instantiation depth is bounded at 64 nested instances; past the bound, polymorphic recursion is E275, reported once per cycle. `inst` items appear only in optimized Yan Core and are never item identities (3.6).
- **`par` function types (R1291).** `par Fn(...)` is the type of a callable that may run in several tasks at once; elaboration lowers the surface `par` prefix (R436) to it. A `par Fn` is accepted where an `Fn` of the same shape is expected, and an `Fn` is not accepted where a `par Fn` is. The prefix is part of the type's canonical text, so of every hash that covers it (3.6), and has no run-time representation.
- `comptime for` and `comptime if` are the only code-generation forms (section 10.4). `select` (Yan), `share` and `par for` have no Yan Core forms: they are calls to `std.chan.select`, `Share.share` and the bound `sched` handler. A collecting `par for` is a call of `std.sched.par_map`, or of `std.sched.par_map_concurrent` under `concurrent`, whose argument is the body as a `par` closure (9.3, R1574); a streaming one, whose body has type unit, is a call of `std.sched.par_each`, or of `std.sched.par_each_concurrent` under `concurrent`, whose last argument is the body as a `par` closure that returns unit (9.3, R1575).

**Guaranteed tail calls (R260).** `become f(args)` ends the current function by calling `f`, and it MUST NOT grow the stack on any backend, in any build mode, including the reference interpreter. It is legal only where `ret` is, and never inside `par`, `with` or a `Gen` body, nor in a function with a `post` on values that are not ghost, whose `ensures` checks the result after the call (E273, R1461). Its call MUST be a direct call or a call through an `Fn`-typed parameter, never a `dyn` method or a closure (E273 for both). The callee's parameter conventions and types, return type, failure type and capability set MUST equal the caller's after monomorphisation (E271). The caller's locals are dropped in reverse declaration order before the transfer. An argument that borrows a caller local, as a `let` or `inout` argument or a view `from` that local, is E420, whose fix moves or copies it. Cranelift lowers `become` to `return_call` with the `tail` convention, LLVM to a `musttail` call, and WebAssembly to `return_call`. Yan Agent and Yan spell it `become f(args)`.

**Become modulo constructor (R456).** `become` is also legal as the last-evaluated argument of a constructor in return position, as in `return Node(l, x, become insert(r, k))`, and constructors may nest. Every backend and the reference interpreter MUST lower it to destination passing: the constructor's block is allocated first, the call receives the open field as a `set` destination, and the recursion runs in constant stack. The R260 rules apply to the call (E273, E271, E420). A `become` in any other position inside a constructor is E143. Yan Agent and Yan spell it the same way.

**Visibility (R1069).** An item is private, `pkg` or `pub`. A private item is named in its own module only, a `pkg` item in every module of its package, a `pub` item also by dependents; a module is a file (19.1), so a child module does not see its parent's private items, nor a parent its child's. A path that names a private item of another module is E287, whose message proposes `pkg` and `pub`; a sum variant takes the visibility of its type. `pkg` is soft: it is the modifier only where a name or an item keyword follows it, and `pkg = 1` binds a variable. The modifier is part of an item's canonical Yan Core text and so of its hash, as `pub` is, while the exported API (20.6), contracts and certificates are computed over `pub` items alone. **Field visibility (R1159).** The same rule holds for the fields of a record: a field with no modifier is named in the module that declares its record only, a `pkg` field in every module of that package, a `pub` field also by dependents, and a field is reachable only where its record is, so a `pub` field of a `pkg` record is named within the package. Naming a field is a read `x.f`, an assignment to it or `&x.f`, a field of a record literal, of an `evolve` update or of a pattern. **Explicit codec schemas (R1442).** A schema written at a call of `json.parse`, `csv.parse` or `cli.parse_args` names every field of each record it reaches, through fields, variants and collections, so a field not visible at the call is E290 there; a record that derives `Wire`, and a CLI schema equal to the one its record derives, names none. Naming a field that is not visible is E290, whose message proposes `pkg` and `pub` as E287's does. **Literals and patterns (R1160, R1161).** A record literal names every field of its record, a field with a default included, so a module that cannot see one cannot build the record and calls a function its module offers. A pattern names the fields it matches, by name or by position: on a record with a field not visible at the site it leaves that field out, with `..` in Yan and by naming the others in Yan Agent, and a pattern that reaches it is E290. **Access is by module (R1162).** Visibility is decided by the module a name is written in, never by a type: an `impl` for `T` written in another module does not name the private fields of `T`. **Variants, newtypes and tuples (R1163).** A field of a sum variant has the visibility of its sum, as the variant does, and takes no modifier (E100); the `value` of a newtype has the visibility of the newtype; a tuple has no field visibility. **Public signatures (R1134, R1136).** A `pub` function, record, constant or type declaration names only `pub` items in its parameter, return, failure, field, variant field and alias or newtype types: a dependent could not name a `pkg` or private type, so naming one is E336, which proposes `pub`. A record field that is not `pub` is outside the exported API (20.6), so the rule binds only the `pub` fields of a `pub` record (R1164). **Trait and impl methods (R1139).** A method has no modifier of its own: it is public when its trait is `pub` (a trait signature) or when the trait or the implementing type of its `impl` is `pub`, and R1134 holds for its signature.

### 3.6 Item identity

Each item has a content hash: BLAKE3 over its canonical Yan Core text with references replaced by the hashes of the items they name. A strongly connected component of recursive items is hashed as one group with in-group references as indices; each member's hash is `H(group).index` (SQ5). Item hashes ignore editions (section 20.4) and are salted by toolchain version. Watch expressions and comments do not affect them; `ex` clauses and contracts do.

**Positional locals (R519).** In the hashed text, locals, closure parameters, labels and join points are named by binding order (`%0`, `%1`, ...), not by their written names. Parameters, fields, variants, capabilities, type parameters and items keep their names, because labelled arguments, `info(f)`, `Wire` and stage-0 reflection read them. Each surface keeps the written names in a per-item name table, which is hash-neutral trivia (16.5). Compiler-generated text that quotes source, such as the message of a failed `post` or `assert`, is fixed as a string literal before hashing. Renaming a local therefore never changes an item hash. Shadowing stays E230 in Yan Agent and Yan; Yan Meta admits it (16.6). Provenance, patch bases and spec freeze use the identity hash: the same hash without the toolchain salt, stable across toolchain versions (R348).

**Literal-sized arrays (R1501).** The hashed text of an item that mentions a literal-sized array names its sizes (3.5), so items over `Array[3, T]`, `Array[4, T]` and `List[T]` have different identities. Until RFC 0206 such an array was hashed as its storage list, and the items shared one identity hash; each item that mentions one took a new identity hash once, with that change, and keeps it. Items that mention none kept theirs.
