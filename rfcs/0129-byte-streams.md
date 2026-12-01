# 0129: Byte streams, `Reader` and `Writer`

- Status: accepted
- Research: #2199, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: pending

## Summary

17.3 promises "buffer-in-interface `Reader` and `Writer`" and says nothing more, and five parts of
std wait on them: `proc.spawn` and piped stdio (R693), the rest of `std.net` (`stream.split`,
`BufPool`), TLS over any `Reader` and `Writer` (17.6), streaming compression and streaming decoders.
`io` is `str`-only today, so a program cannot read binary standard input. This RFC defines the two
traits, which handles implement them, the in-memory test versions, text on top of bytes, and what
happens to bytes still in a writer's buffer.

## Decisions

### D1: two traits, each with its buffer in the interface

Recommended: `Reader` and `Writer` are traits whose required methods expose the implementor's own
buffer, so a parser takes bytes straight from that buffer and a formatter writes straight into it,
with no second buffer and no call per byte. In Yan Agent:

```
trait Reader:
    type Fail
    def buffered(self: Self) -> View[u8] from self: ...
    def toss(var self: Self, n: int) -> None: ...
    def fill(var self: Self, min: int) -> int fail Fail | Cancelled | Timeout: ...
    def capacity(self: Self) -> int: ...

trait Writer:
    type Fail
    def unused(var self: Self) -> MutView[u8] from self: ...
    def advance(var self: Self, n: int) -> None: ...
    def drain(var self: Self, min: int) -> int fail Fail | Cancelled | Timeout: ...
    def flush(var self: Self) -> None fail Fail | Cancelled | Timeout: ...
```

- `buffered` is the bytes read and not yet taken; `toss(n)` takes the first `n` (`pre 0 <= n <=
  len(buffered)`). `fill(min)` reads from the source until at least `min` bytes are buffered and
  returns how many are (`pre 0 <= min <= capacity`); it returns fewer than `min` only at the end of
  the stream, and 0 then means the stream is done.
- `unused` is the free space at the end of the writer's buffer; `advance(n)` marks its first `n`
  bytes as written. `drain(min)` sends buffered bytes to the sink until at least `min` bytes are
  free and returns how many are; `flush` sends all of them and asks the sink to flush its own.
- Each operation takes its buffer and returns how many bytes moved, the completion shape of 9.7, so
  io\_uring and IOCP handlers fit without a readiness layer.

Provided methods, defined once on the trait through the required ones, which an implementor may
replace with a faster version that keeps their meaning:

- `Reader`: `read(dst: MutView[u8]) -> int` (0 at end), `read_exact(dst)` (fails `EndOfStream` when
  the stream ends first), `peek(n) -> View[u8] from self`, `take_byte() -> u8 | None`,
  `read_until(delim: u8, limit: int) -> bytes`, `read_all(limit: int) -> bytes`, and
  `copy_to[W: Writer](var w: W) -> int`, which moves bytes from this buffer into `w.unused()` with no
  third buffer. `read` reads straight into `dst` when the buffer is empty and `dst` is at least
  `capacity`, so a large read is not copied twice.
- `Writer`: `write(b: View[u8]) -> int`, `write_all(b: View[u8])`, `write_byte(b: u8)`, and the
  same direct path as `read` for a write of at least `capacity`.

Options weighed. Rust splits `Read` (unbuffered) from `BufRead` and wraps with `BufReader` and
`BufWriter`, so generic code must choose a layer and an unwrapped `Read` gets one system call per
small read. Go's `io.Reader` is unbuffered with `bufio` beside it, the same split. Zig 0.15 put the
buffer in the interface (`std.Io.Reader` and `std.Io.Writer`, 2025) so the fast path through the
buffer is never a virtual call, and its `peek`, `toss` and `takeByte` are this RFC's `peek`, `toss`
and `take_byte`. Yan monomorphizes generic code, so the buffer in the interface costs nothing there
and removes the layer choice; through `dyn Reader` (RFC 0127) the provided methods still work on the
buffer without a call per byte. Recommended: one trait per direction with the buffer in it.

The failure type is an associated type, `type Fail`, not a parameter `Reader[E]`: a handle has
exactly one way to fail, and a parameter would let one type implement `Reader` twice with no rule
to choose between them. The `embedded-io` crate made the same choice (`ErrorType` with `type
Error`, which `Read` and `Write` extend). A `dyn` reader names it as `dyn Reader[Fail = NetError]`
(RFC 0127 D5).

- Decision: accepted as recommended, 2026-11-30, under Antonio's standing instruction of
  2026-11-30 to accept the most correct long-term option (#2199).
- Row: pending, with run cases for each provided method over `mem_reader` and `mem_writer`.

### D2: cancellation and deadlines lose no byte

Recommended: `fill`, `drain` and `flush` are the blocking operations of 9.4, so their failure type
has `Cancelled | Timeout`, each carrying `transferred` (9.7, R1111). Bytes that arrived before the
stop are in the reader's buffer, and bytes sent before it have left the writer's buffer; the rest
stays where it was. Retrying after a `Timeout` therefore neither repeats nor loses a byte. A
provided method that fails part way leaves the buffers in the same state, and its `transferred` is
the bytes it moved before the stop.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with a case that times out part way through a `read_exact` over a slow `mem_reader`.

### D3: which handles implement them

Recommended:

| Handle | Implements | `Fail` |
| --- | --- | --- |
| `io.stdin()` | `Reader` | `IoError` |
| `io.stdout()`, `io.stderr()` | `Writer` | `IoError` |
| `fs.open(p)` (`File`) | `Reader` | `FsError` |
| `fs.create(p)`, `fs.append_to(p)` (`FileWriter`) | `Writer` | `FsError` |
| `TcpStream`, and its `ReadHalf` and `WriteHalf` from `split()` | both, `Reader`, `Writer` | `NetError` |
| the child pipes of `proc.spawn` (R693) | `Writer` for stdin, `Reader` for stdout and stderr | `ProcError` |
| `test.mem_reader(data, chunk=0)`, `test.mem_writer()` | `Reader`, `Writer` | `Never` |

Each opening call takes `buffer: int = 8192`, the size of the handle's buffer (`pre buffer >= 1`);
8192 is glibc's `BUFSIZ` and the default of Rust's `BufReader` and `BufWriter`. `IoError` is new,
with `reason` and `message` as `FsError` has. `mem_reader` hands out at most `chunk` bytes per
`fill` when `chunk > 0`, so a test can exercise short reads; `mem_writer().bytes()` reads back what
was written. `std.sim` gets the same two with injected delays and faults (17.7). The existing
`stream.send` and `stream.recv` (R789) stay and are defined through the traits.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, one per handle family, each with a case.

### D4: bytes left in a writer's buffer

Recommended: `FileWriter`, a `TcpStream` write half and a child's stdin pipe are `@linear` (10.6):
each must end in `close(take self) -> None fail Fail`, which drains, flushes and closes and
reports any failure; dropping one otherwise is E412, except on a path already propagating a failure
(10.6). `io.stdout()` and `io.stderr()` are not linear, since the process shares them: the runtime
drains them at a newline when the stream is a terminal, at `flush`, and at exit.

Options weighed: Rust's `BufWriter` flushes when dropped and ignores the failure, and its
documentation tells users to call `flush` first; Zig 0.15 drops unflushed bytes. Both lose data
without a word. Yan already has `@linear` for values that must be consumed by a closing call, so
the check is a compile error, not silent data loss.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with a fail case for E412 on an unclosed `FileWriter`.

### D5: text on top of bytes

Recommended: text is built on `Reader` and `Writer`, never the other way round.
`r.read_to_str(limit)` reads the rest as UTF-8, `r.lines()` yields each line without its `\n` or
`\r\n` (R934's rule), and `w.write_str(s)` and `w.print(x)` write UTF-8; invalid UTF-8 fails with
`EncodingError`, the failure of `decode_utf8` (R580), so std has one UTF-8 failure. The existing `io.read_line`, `io.read_all`, `io.print` and
`io.eprint` keep their behaviour and become `stdin().lines()`, `stdin().read_to_str()`,
`stdout().print` and `stderr().print`.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with run cases for `lines` over CRLF input and a fail case for invalid UTF-8.

## Spec changes

- 17.3: the `io`, `fs`, `std.net`, `std.proc` and `test` rows gain D3's handles; a new paragraph
  states D1, D2, D4 and D5.
- 9.7: the completion-shaped operations name `fill`, `drain` and `flush`.
- 17.6 (TLS) and 17.7 (`std.sim`): point at the traits.
- 17.3: `IoError` and `EndOfStream` join the std failure types.
- Appendix A: rows for D1 to D5.

Cases, one per row, over `mem_reader` and `mem_writer` so they run under `yan test` with no host
I/O: each provided method, a short-read `chunk`, a timeout part way, an unclosed `FileWriter`
(E412), `lines` over CRLF and invalid UTF-8.
