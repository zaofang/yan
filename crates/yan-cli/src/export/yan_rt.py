# yan runtime shim (17.8): what Python lacks for exported Yan Agent programs.
import math as _m
import re as _re
import struct as _struct
import sys
from bisect import bisect_left, bisect_right, insort  # noqa: F401  (named by std_map.rs)
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass, field
from itertools import chain as _chain
from itertools import count as _count
from itertools import dropwhile as _dropwhile
from itertools import islice as _islice
from itertools import repeat as _repeat
from itertools import takewhile as _takewhile
from types import SimpleNamespace
from typing import NoReturn


class YanFail(Exception):
    pass


@dataclass
class FsError(YanFail):
    path: str
    reason: str


@dataclass
class NotFound(YanFail):
    value: object


@dataclass
class ParseError(YanFail):
    text: str


class _Io:
    def print(self, text: object) -> None:
        print(text)


io = _Io()


class _FakeFs:
    def __init__(self, files: dict[str, str]) -> None:
        self.files = files

    def read(self, path: str) -> str:
        if path not in self.files:
            raise FsError(path=path, reason="not found")
        return self.files[path]


def fake_fs(files: dict[str, str]) -> _FakeFs:
    return _FakeFs(files)


def copy[T](x: T) -> T:
    return x.copy() if hasattr(x, "copy") else x


def parse_int(s: str) -> int:
    try:
        return int(s)
    except ValueError:
        raise ParseError(s) from None


def parse_float(s: str) -> float:
    try:
        return float(s)
    except ValueError:
        raise ParseError(s) from None


def byte_len(s: str) -> int:
    return len(s.encode())


def chars(s: str) -> list[str]:
    return list(s)


@dataclass(frozen=True, order=True, repr=False)
class StrIndex:
    """Prints as its UTF-8 byte offset, as Yan's does; slices a `str` by its char offset."""

    # One offset determines the other, so the byte offset alone compares and hashes.
    char: int = field(compare=False)
    byte: int

    def __index__(self) -> int:
        return self.char

    def byte_offset(self) -> int:
        return self.byte

    def __repr__(self) -> str:
        return str(self.byte)


def _boundary(e: bytes, n: int) -> bool:
    return n == len(e) or (0 <= n < len(e) and e[n] & 0xC0 != 0x80)


# `start` and `end` name a `str`'s ends and, on another type, that type's own method.
def start(s):
    return StrIndex(0, 0) if isinstance(s, str) else s.start()


def end(s):
    return StrIndex(len(s), len(s.encode())) if isinstance(s, str) else s.end()


def char_at_index(s: str, i: StrIndex) -> str:
    e = s.encode()
    if i.byte == len(e) or not _boundary(e, i.byte):
        raise IndexError(f"byte {i.byte} is not the start of a char of a {len(e)}-byte str")
    return e[i.byte :].decode()[0]


# Exact, as Yan's: a bound past the end or inside a char raises instead of clamping.
def slice_bytes(s: str, a: int, b: int) -> str:
    e = s.encode()
    if not (a <= b and _boundary(e, a) and _boundary(e, b)):
        raise IndexError(
            f"slice {a}..{b} is reversed or not on char boundaries of a {len(e)}-byte str"
        )
    return e[a:b].decode()


# A `StrView` exports as a `str`, so `copy` of one is the `str` itself.
text = SimpleNamespace(of_view=str)


def _str_index(s: str, i: int) -> StrIndex | None:
    return None if i < 0 else StrIndex(i, len(s[:i].encode()))


# `find` names a `str` search and, on an iterator or a list, that type's own method.
def find_of(s, part):
    return _str_index(s, s.find(part)) if isinstance(s, str) else s.find(part)


def rfind_of(s, part):
    return _str_index(s, s.rfind(part)) if isinstance(s, str) else s.rfind(part)


def index_of[T](xs: list[T], x: T) -> int:
    try:
        return xs.index(x)
    except ValueError:
        raise NotFound(x) from None


def slice_exact[T](xs: list[T], lo: int, hi: int) -> list[T]:
    if not 0 <= lo <= hi <= len(xs):
        raise IndexError(f"slice {lo}..{hi} out of range for length {len(xs)}")
    return xs[lo:hi]


class Iter[T]:
    def __init__(self, it: Iterable[T]) -> None:
        self._it: Iterator[T] = _iter(it)

    def __iter__(self) -> Iterator[T]:
        return self._it

    def next(self) -> T | None:
        return next(self._it, None)

    def collect(self) -> list[T]:
        return list(self._it)

    def count(self) -> int:
        return sum(1 for _ in self._it)

    def sum(self) -> T:
        return sum(self._it)

    def fold[A](self, init: A, f: Callable[[A, T], A]) -> A:
        for x in self._it:
            init = f(init, x)
        return init

    def any(self, f: Callable[[T], bool]) -> bool:
        return any(f(x) for x in self._it)

    def all(self, f: Callable[[T], bool]) -> bool:
        return all(f(x) for x in self._it)

    def find(self, f: Callable[[T], bool]) -> T | None:
        return next((x for x in self._it if f(x)), None)

    def min(self, key: Callable[[T], object] | None = None) -> T | None:
        xs = list(self._it)
        return min(xs, key=key) if xs else None

    def max(self, key: Callable[[T], object] | None = None) -> T | None:
        xs = list(self._it)
        return max(xs, key=key) if xs else None

    def map[U](self, f: Callable[[T], U]) -> Iter[U]:
        return Iter(map(f, self._it))

    def filter(self, f: Callable[[T], bool]) -> Iter[T]:
        return Iter(filter(f, self._it))

    def take(self, n: int) -> Iter[T]:
        return Iter(_islice(self._it, n))

    def skip(self, n: int) -> Iter[T]:
        return Iter(_islice(self._it, n, None))

    def step_by(self, n: int) -> Iter[T]:
        return Iter(_islice(self._it, 0, None, n))

    def take_while(self, f: Callable[[T], bool]) -> Iter[T]:
        return Iter(_takewhile(f, self._it))

    def drop_while(self, f: Callable[[T], bool]) -> Iter[T]:
        return Iter(_dropwhile(f, self._it))

    def enumerate(self) -> Iter[tuple[int, T]]:
        return Iter(enumerate(self._it))

    def zip[U](self, other: Iter[U]) -> Iter[tuple[T, U]]:
        return Iter(zip(self._it, other._it, strict=False))

    def chain(self, other: Iter[T]) -> Iter[T]:
        return Iter(_chain(self._it, other._it))


_iter = iter


def iter_of[T](xs: Iterable[T]) -> Iter[T]:
    return Iter(xs)


iter = SimpleNamespace(
    count=lambda start=0, step=1: Iter(_count(start, step)),
    repeat=lambda x, n=None: Iter(_repeat(x) if n is None else _repeat(x, n)),
    once=lambda x: Iter([x]),
    empty=lambda: Iter([]),
)


def _total(f: Callable[..., float]) -> Callable[..., float]:
    # IEEE results instead of Python's domain and overflow exceptions.
    def g(*a: float) -> float:
        try:
            return f(*a)
        except ValueError:
            return _m.nan
        except OverflowError:
            return _m.inf

    return g


def _integral(f: Callable[[float], int]) -> Callable[[float], float]:
    return lambda x: float(f(x)) if _m.isfinite(x) else x


def _log(x: float, base: float | None = None) -> float:
    if x == 0:
        return -_m.inf
    return _total(_m.log)(*((x,) if base is None else (x, base)))


def _tgamma(x: float) -> float:
    return _m.copysign(_m.inf, x) if x == 0 else _total(_m.gamma)(x)


def _powr(x: float, y: float) -> float:
    if x < 0 or (x == 1 and _m.isinf(y)):
        return _m.nan
    return _total(_m.pow)(x, y)


def _to_bits(x: float) -> int:
    return _struct.unpack("<Q", _struct.pack("<d", x))[0]


def _from_bits(b: int) -> float:
    return _struct.unpack("<d", _struct.pack("<Q", b))[0]


# IEEE 754 class (5.7.2), the variants of `math.FpClass` (R1400).
class FpClass:
    pass


@dataclass(frozen=True)
class SignalingNan(FpClass):
    pass


@dataclass(frozen=True)
class QuietNan(FpClass):
    pass


@dataclass(frozen=True)
class NegativeInfinity(FpClass):
    pass


@dataclass(frozen=True)
class NegativeNormal(FpClass):
    pass


@dataclass(frozen=True)
class NegativeSubnormal(FpClass):
    pass


@dataclass(frozen=True)
class NegativeZero(FpClass):
    pass


@dataclass(frozen=True)
class PositiveZero(FpClass):
    pass


@dataclass(frozen=True)
class PositiveSubnormal(FpClass):
    pass


@dataclass(frozen=True)
class PositiveNormal(FpClass):
    pass


@dataclass(frozen=True)
class PositiveInfinity(FpClass):
    pass


def _fp_class(x: float) -> FpClass:
    b = _to_bits(x)
    m = b & 0x7FFFFFFFFFFFFFFF
    neg = b != m
    if m > 0x7FF0000000000000:
        return QuietNan() if m >= 0x7FF8000000000000 else SignalingNan()
    if m == 0x7FF0000000000000:
        return NegativeInfinity() if neg else PositiveInfinity()
    if m >= 0x0010000000000000:
        return NegativeNormal() if neg else PositiveNormal()
    if m != 0:
        return NegativeSubnormal() if neg else PositiveSubnormal()
    return NegativeZero() if neg else PositiveZero()


def _is_normal(x: float) -> bool:
    e = _to_bits(x) & 0x7FF0000000000000
    return e not in (0, 0x7FF0000000000000)


def _is_subnormal(x: float) -> bool:
    return 0 < _to_bits(x) & 0x7FFFFFFFFFFFFFFF < 0x0010000000000000


def _is_signaling(x: float) -> bool:
    return 0x7FF0000000000000 < _to_bits(x) & 0x7FFFFFFFFFFFFFFF < 0x7FF8000000000000


def _totalorder(x: float, y: float) -> bool:
    a, b = _to_bits(x), _to_bits(y)
    if a >> 63:
        return not b >> 63 or a >= b
    return not b >> 63 and a <= b


def _totalordermag(x: float, y: float) -> bool:
    return _to_bits(x) & 0x7FFFFFFFFFFFFFFF <= _to_bits(y) & 0x7FFFFFFFFFFFFFFF


def _roundeven(x: float) -> float:
    if not _m.isfinite(x):
        return _m.nan if _m.isnan(x) else x
    return _m.copysign(float(round(x)), x)


def _round_away(x: float) -> float:
    if not _m.isfinite(x):
        return _m.nan if _m.isnan(x) else x
    t = _m.trunc(x)
    if abs(x - t) >= 0.5:
        t += _m.copysign(1.0, x)
    return _m.copysign(t, x)


def _logb(x: float) -> float:
    if _m.isnan(x):
        return _m.nan
    if _m.isinf(x):
        return _m.inf
    if x == 0:
        return -_m.inf
    return float(_m.frexp(x)[1] - 1)


def _signbit(x: float) -> bool:
    return bool(_to_bits(x) >> 63)


# The IEEE 754 clause 9.6 operations (R1404), as std.math's own bodies.
def _minimum(x: float, y: float) -> float:
    if _m.isnan(x) or _m.isnan(y):
        return _m.nan
    if x < y:
        return x
    if y < x:
        return y
    return x if _signbit(x) else y


def _maximum(x: float, y: float) -> float:
    if _m.isnan(x) or _m.isnan(y):
        return _m.nan
    if x > y:
        return x
    if y > x:
        return y
    return y if _signbit(x) else x


def _number(f: Callable[[float, float], float]) -> Callable[[float, float], float]:
    def g(x: float, y: float) -> float:
        if _m.isnan(x):
            return _m.nan if _m.isnan(y) else y
        if _m.isnan(y):
            return x
        return f(x, y)

    return g


def _minimum_magnitude(x: float, y: float) -> float:
    if abs(x) < abs(y):
        return x
    if abs(y) < abs(x):
        return y
    return _minimum(x, y)


def _maximum_magnitude(x: float, y: float) -> float:
    if abs(x) > abs(y):
        return x
    if abs(y) > abs(x):
        return y
    return _maximum(x, y)


math = SimpleNamespace(
    pi=_m.pi,
    e=_m.e,
    inf=_m.inf,
    nan=_m.nan,
    is_inf=_m.isinf,
    is_finite=_m.isfinite,
    is_nan=_m.isnan,
    sqrt=_total(_m.sqrt),
    log=_log,
    log2=_total(_m.log2),
    log10=_total(_m.log10),
    exp=_total(_m.exp),
    sin=_total(_m.sin),
    cos=_total(_m.cos),
    tan=_total(_m.tan),
    acos=_total(_m.acos),
    atan2=_m.atan2,
    hypot=_m.hypot,
    pow=_total(_m.pow),
    powr=_powr,
    tgamma=_tgamma,
    abs=abs,
    floor=_integral(_m.floor),
    ceil=_integral(_m.ceil),
    trunc=_integral(_m.trunc),
    fmod=_m.fmod,
    remainder=_m.remainder,
    copysign=_m.copysign,
    frexp=_m.frexp,
    ldexp=_m.ldexp,
    next_up=lambda x: _m.nextafter(x, _m.inf),
    next_down=lambda x: _m.nextafter(x, -_m.inf),
    signbit=_signbit,
    is_normal=_is_normal,
    is_subnormal=_is_subnormal,
    is_zero=lambda x: x == 0,
    is_signaling=_is_signaling,
    is_canonical=lambda x: True,
    radix=lambda x: 2,
    fp_class=_fp_class,
    totalorder=_totalorder,
    totalordermag=_totalordermag,
    to_bits=_to_bits,
    from_bits=_from_bits,
    roundeven=_roundeven,
    round=_round_away,
    logb=_logb,
    minimum=_minimum,
    maximum=_maximum,
    minimum_number=_number(_minimum),
    maximum_number=_number(_maximum),
    minimum_magnitude=_minimum_magnitude,
    maximum_magnitude=_maximum_magnitude,
    minimum_magnitude_number=_number(_minimum_magnitude),
    maximum_magnitude_number=_number(_maximum_magnitude),
    FpClass=FpClass,
    SignalingNan=SignalingNan,
    QuietNan=QuietNan,
    NegativeInfinity=NegativeInfinity,
    NegativeNormal=NegativeNormal,
    NegativeSubnormal=NegativeSubnormal,
    NegativeZero=NegativeZero,
    PositiveZero=PositiveZero,
    PositiveSubnormal=PositiveSubnormal,
    PositiveNormal=PositiveNormal,
    PositiveInfinity=PositiveInfinity,
)

_HEX_FLOAT = _re.compile(
    r"[+-]?0[xX](?=\.?[0-9a-fA-F])[0-9a-fA-F]*(\.[0-9a-fA-F]*)?([pP][+-]?[0-9]+)?"
)


def parse_hex_float(s: str) -> float | None:
    # convertFromHexCharacter (R1405): `0x` required, no space or `_`; overflow is an infinity.
    if s.lstrip("+-").lower() in ("inf", "infinity", "nan") and len(s) - len(s.lstrip("+-")) <= 1:
        return float(s)
    if not _HEX_FLOAT.fullmatch(s):
        return None
    try:
        return float.fromhex(s)
    except OverflowError:
        return -_m.inf if s.startswith("-") else _m.inf


# `std.num`, the methods of the number types (R475).
num = SimpleNamespace(
    hex=float.hex,
    bit_length=int.bit_length,
)


def _bounds(bits: int, signed: bool) -> tuple[int, int]:
    return (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) if signed else (0, (1 << bits) - 1)


# The integer conversions (R1112, R1122, R1397), given the target's width and signedness: Python
# has one `int`, so the range is an argument. A failed checked conversion is Yan's `overflow`
# panic.
def wrap_as(x: int, bits: int, signed: bool) -> int:
    x &= (1 << bits) - 1
    return x - (1 << bits) if signed and x >> (bits - 1) else x


def sat_as(x: int, bits: int, signed: bool) -> int:
    lo, hi = _bounds(bits, signed)
    return min(max(x, lo), hi)


def checked_as(x: int, bits: int, signed: bool) -> int:
    lo, hi = _bounds(bits, signed)
    if not lo <= x <= hi:
        raise OverflowError("integer overflow")
    return x


def try_as(x: int, bits: int, signed: bool) -> int | None:
    lo, hi = _bounds(bits, signed)
    return x if lo <= x <= hi else None


def trunc_as(x: float, bits: int | None, signed: bool) -> int:
    if not _m.isfinite(x):
        raise OverflowError("float to integer conversion")
    t = _m.trunc(x)
    return t if bits is None else checked_as(t, bits, signed)


# `float(x)` (R1396): an integer converts correctly rounded, and one too large for binary64 to
# an infinity of its sign, where CPython's `float(int)` raises.
def float_(x: float) -> float:
    try:
        return float(x)
    except OverflowError:
        return _m.inf if x > 0 else -_m.inf


def raise_(e: BaseException) -> NoReturn:
    raise e


class _Missing:
    def __init__(self, err: YanFail | None) -> None:
        self.err = err


def attempt[T](f: Callable[[], T | None]) -> T | _Missing:
    try:
        v = f()
    except YanFail as e:
        return _Missing(e)
    return _Missing(None) if v is None else v


def else_[T](f: Callable[[], T | None], g: Callable[[YanFail | None], T]) -> T:
    v = attempt(f)
    return g(v.err) if isinstance(v, _Missing) else v


def run_main(f: Callable[[], object]) -> None:
    try:
        f()
    except YanFail as e:
        print(f"fail: {e}", file=sys.stderr)
        sys.exit(1)
