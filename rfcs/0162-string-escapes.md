# 0162: String literal escapes

- Status: accepted
- Research: [study "String escapes in Yan Agent and Yan"](https://claude.ai/artifact/2t5cLXr73yboEwhqHFFAUd) (2026-12-02, #2278); Python 3.12.3, 3.13.18 and 3.15.0b4 run on each escape; escape counts in the CPython 3.13 standard library and a Python 3.12 site-packages tree; the Rust Reference (tokens, character escapes); The Swift Programming Language (strings and characters); ECMAScript strict-mode octal escapes; the Go specification (rune and string literals)
- Rows: R1329 to R1331

## Summary

13.1 and 15.1 list the forms of string literal but no escape set. The two lexers disagree on the same
text: Yan Agent keeps `\q` as `q`, drops a short `\x4`, reads Python's `\uHHHH` as `u` and four
digits and `\012` as NUL then `12`, all without a diagnostic, while Yan reports E100 for anything
outside its own set and has no `\x` (#2278). A typo in an escape silently changes a string (DL7), and
a Python program can mean something different in Yan Agent (design law 10). This RFC fixes one escape
set shared by both surfaces, adds Python's own Unicode forms and line continuation to Yan Agent, makes
every other escape E100 at the escape, and has both printers emit only escapes that read back.

## Decisions

### D1: one shared escape set, everything else E100

Every non-raw literal of both surfaces (plain and triple-quoted strings, `c"..."`, a char `c'.'`, and
the literal parts of f- and t-strings) takes `\n`, `\r`, `\t`, `\\`, `\"`, `\'`, `\0`, `\xHH` and
`\u{H}` (D2, D3), and every other escape is E100, reported at the escape. Byte strings keep R1275 and
raw strings take no escapes. E100 is the code both lexers and R1275 already use for a malformed
literal; no new code.

Options weighed: (1) one set for both surfaces plus Yan Agent's Python forms (recommended); (2)
Python's whole set in Yan Agent and Rust's in Yan (two different meanings for `\0`, `\x` and octal
across surfaces that project into each other); (3) keep an unknown escape as written, as Python 3.12
does with a SyntaxWarning (silent acceptance, which DL7 forbids, and which Python itself is retiring:
3.15 says such sequences "will not work in the future").

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1329

### D2: `\xHH` is U+0000 to U+00FF

`\x` takes exactly two hex digits and stands for the code point U+00HH, as in Python; fewer digits
are E100. Rust caps `\x` at `\x7F` in strings because a higher value could be read as a byte; Yan,
like Python 3, has a separate `bytes` literal where `\xHH` is one byte (R1275), so the str meaning
can follow Python. In the CPython 3.13 standard library (tests and codec tables left out, 49,990
non-raw str literals) 256 literals use `\x80` to `\xff`, and `examples/props-std/strings.yag`
writes `\x85` for U+0085; capping would refuse them.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1329

### D3: `\u{H}` with one to six hex digits

`\u{H}` names a Unicode scalar value with one to six hex digits, as in Rust; no digits, more than six,
a missing `}`, a surrogate or a value past U+10FFFF is E100. Both surfaces, Yan Core text and the
MIR text already print and read this form, so it stays the form the printers emit (D9).

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1329

### D4: Yan Agent also takes `\uHHHH` and `\UHHHHHHHH`

Yan Agent takes Python's fixed-width forms, exactly four and eight hex digits, each a Unicode scalar
value. They are the commonest escape in Python after `\n`: 2,641 of the 49,990 standard-library
literals use `\uHHHH` and 356 use `\UHHHHHHHH`; in the site-packages tree (90,601 literals) 1,038
and 580. A surrogate such as `\ud800`, which Python keeps as a lone surrogate, is E100 because a Yan
`str` is UTF-8 and cannot hold one. `wire/json_value_strict_input.yag` already writes the
four-digit form for U+00A0 and U+FEFF and was reading `u00a0` until now. Yan does not take them:
one spelling per character on the human surface.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1330

### D5: no octal escapes; `\0` only before a non-digit

`\0` is NUL when the next character is not a digit. An octal escape (`\1` to `\7`, or `\0` followed
by a digit) is E100, with the `\xHH` or `\u{H}` form of Python's value as the fix. Python reads
`\012` as a line feed and `\033` as ESC, where Yan Agent read NUL and `12`: the same text meant two
things. Rust and Swift have no octal escapes, ECMAScript forbids them in strict mode and in template
literals, and `\1` in a non-raw `re.sub` replacement is a known Python bug (it is U+0001, not a group
reference). Octal escapes appear in 17 of 49,990 standard-library literals and 6 of 90,601
site-packages literals. `\08` and `\09`, NUL then a digit in Python, are refused too so that no
reader has to know where octal stops.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1329

### D6: no `\a`, `\b`, `\f`, `\v`

The four letter escapes for BEL, BS, FF and VT are E100 with `\x07`, `\x08`, `\x0c` or `\x0b` as the
fix. Python takes them; Rust and Swift do not. `\b` in a non-raw regex is backspace, not a word
boundary, the bug the Python regex HOWTO calls "the backslash plague"; refusing it turns that bug into
a diagnostic. They appear in 20 of 49,990 and 24 of 90,601 literals.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1329

### D7: no `\N{name}`

A named escape is E100 in both surfaces, its fix the character or `\u{H}`. Supporting it needs the
Unicode name table in the toolchain, tied to one Unicode version; Rust and Swift have none; it
appears in no standard-library literal outside tests and in 7 of 90,601 site-packages literals. In an
f- or t-string the escape is read whole, so its brace opens no interpolation and the error is the
escape's.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1329

### D8: a backslash before a line end continues the line in Yan Agent only

In Yan Agent a backslash before a line end stands for nothing, as in Python (26 standard-library
literals use it); `yan fmt` prints the joined value. In Yan it is E100: Yan has one printing and
writes a long string with `+` or a triple-quoted string. Yan also drops `\{` and `\}`, which its
lexer took but no spec row named, no source of the 2,176 in the repository used, and which repeat
`{{`, `}}` and a plain brace.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1329, R1330

### D9: printers emit only escapes that read back

`yan fmt` and `yan view` print `\n`, `\r`, `\t`, `\\` and the quote escaped, NUL as `\0` or, before
a digit, `\u{0}` (D5), and a control character or an E105 character as `\u{H}`; every other
character as itself. The Yan Agent printer printed control characters and E105 characters raw, so
`"\u{200b}"` came back as an invisible character, against 13.1's lexical safety rule.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: R1331

### D10: one decoder

The escape rules live in one function, `yan_core::escape`, used by both lexers, the Yan Agent
printer and constrained decoder, the Yan printer and the debugger's expressions (DL6). The
decoder keeps an open literal viable while its last escape can still be completed, and refuses it
at the first escape that cannot.

- Decision: accepted under standing acceptance (lead, 2026-11-30, #2437), 2026-12-02
- Row: none (implementation)

## Spec changes

13.1 Literals: the escape set (D1 to D8) and the printing rule (D9). 15.1 Literals: Yan's set (D1,
D3, D8).
