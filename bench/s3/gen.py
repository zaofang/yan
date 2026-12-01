# ruff: noqa: E501
"""Generate the S3 dev-loop benchmark program in each language.

M modules of F functions. f_j in module i folds a list, builds a shape, matches on it, and calls
f_{j-1} (or the last function of module i-1). One test per module, one main.
`edit` toggles one function body in the middle module without changing behaviour.
"""

import sys
from pathlib import Path

XS_TEST = [1, 2, 3, 4, 5]
XS_MAIN = list(range(1, 11))


def ref(M: int, F: int, xs: list[int], k: int, upto: int) -> int:
    """Value of f_{F-1} in module `upto`, evaluated bottom-up."""
    calls = []  # (i, j, k) from the top call down
    i, j = upto, F - 1
    while True:
        calls.append((i, j, k))
        if j > 0:
            j, k = j - 1, k + 1
        elif i > 0:
            i, j = i - 1, F - 1
        else:
            break
    v = 0
    for _i, j, k in reversed(calls):
        acc = sum(x * k if x % 3 == j % 3 else -1 for x in xs)
        a = k * (j + 1) if j % 2 == 0 else 3 * (j % 5 + 1) ** 2
        v = acc + a + v
    return v


def shape(j: int) -> tuple[str, int | None]:
    return ("rect", j + 1) if j % 2 == 0 else ("circle", j % 5 + 1)


class Lang:
    comment = "#"

    def __init__(self, M: int, F: int, nonce: str, edit: bool):
        self.M, self.F, self.nonce, self.edit = M, F, nonce, edit
        self.mid = M // 2

    def dec(self, i: int, j: int) -> str:
        return "(2 - 1)" if self.edit and i == self.mid and j == self.F // 2 else "1"

    def head(self) -> str:
        return f"{self.comment} nonce {self.nonce}\n"

    def files(self) -> dict[str, str]:
        raise NotImplementedError


class Yan(Lang):
    def module(self, i: int) -> str:
        F = self.F
        out = [
            self.head(),
            f'"""Module {i}."""\n',
            f"pub type Shape = Circle{i}(r: int) | Rect{i}(w: int, h: int)\n",
            "pub def area(s: Shape) -> int:",
            '    """Area, with pi taken as 3."""',
            "    match s:",
            f"        case Circle{i}(r):",
            "            return 3 * r * r",
            f"        case Rect{i}(w, h):",
            "            return w * h",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"Rect{i}(w=k, h={n})" if kind == "rect" else f"Circle{i}(r={n})"
            prev = f"f{j - 1}(xs, k + 1)" if j else (f"m{i - 1}.f{F - 1}(xs, k)" if i else "0")
            out += [
                f"pub def f{j}(xs: list[int], k: int) -> int:",
                f'    """Step {j}."""',
                "    acc = 0",
                "    for x in xs:",
                f"        if x % 3 == {j % 3}:",
                "            acc += x * k",
                "        else:",
                f"            acc -= {self.dec(i, j)}",
                f"    return acc + area({sh}) + {prev}",
                "",
            ]
        v = ref(self.M, F, XS_TEST, 2, i)
        out += [f"def test_m{i}():", f"    assert f{F - 1}({XS_TEST}, 2) == {v}", ""]
        return "\n".join(out)

    def files(self):
        fs = {
            "package.yag": self.head() + 'package: Package = Package(\n    name="@local/bench",\n'
            '    version="0.1.0",\n    edition="next",\n    yan="1.x",\n    platform="cli",\n'
            '    capabilities=["io"],\n)\n'
        }
        for i in range(self.M):
            fs[f"src/m{i}.yag"] = self.module(i)
        fs["src/main.yag"] = (
            self.head() + '"""Entry point."""\n\npub def main() uses io:\n'
            f'    io.print(f"{{m{self.M - 1}.f{self.F - 1}({XS_MAIN}, 3)}}")\n'
        )
        return fs


class Rust(Lang):
    comment = "//"

    def module(self, i):
        F = self.F
        out = [
            self.head(),
            "pub enum Shape { Circle { r: i64 }, Rect { w: i64, h: i64 } }\n",
            "pub fn area(s: Shape) -> i64 {",
            "    match s {",
            "        Shape::Circle { r } => 3 * r * r,",
            "        Shape::Rect { w, h } => w * h,",
            "    }",
            "}",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = (
                f"Shape::Rect {{ w: k, h: {n} }}"
                if kind == "rect"
                else f"Shape::Circle {{ r: {n} }}"
            )
            prev = (
                f"f{j - 1}(xs, k + 1)" if j else (f"crate::m{i - 1}::f{F - 1}(xs, k)" if i else "0")
            )
            out += [
                f"pub fn f{j}(xs: &[i64], k: i64) -> i64 {{",
                "    let mut acc = 0;",
                "    for &x in xs {",
                f"        if x % 3 == {j % 3} {{",
                "            acc += x * k;",
                "        } else {",
                f"            acc -= {self.dec(i, j)};",
                "        }",
                "    }",
                f"    acc + area({sh}) + {prev}",
                "}",
                "",
            ]
        v = ref(self.M, F, XS_TEST, 2, i)
        out += [
            "#[cfg(test)]",
            "mod tests {",
            "    #[test]",
            "    fn last() {",
            f"        assert_eq!(super::f{F - 1}(&{XS_TEST}, 2), {v});",
            "    }",
            "}",
            "",
        ]
        return "\n".join(out)

    def files(self):
        fs = {"Cargo.toml": '[package]\nname = "bench"\nversion = "0.1.0"\nedition = "2024"\n'}
        mods = "".join(f"mod m{i};\n" for i in range(self.M))
        fs["src/main.rs"] = (
            self.head() + mods + "\nfn main() {\n"
            f'    println!("{{}}", m{self.M - 1}::f{self.F - 1}(&{XS_MAIN}, 3));\n}}\n'
        )
        for i in range(self.M):
            fs[f"src/m{i}.rs"] = self.module(i)
        return fs


class Go(Lang):
    comment = "//"

    def module(self, i):
        F = self.F
        imp = f'import "bench/m{i - 1}"\n\n' if i else ""
        out = [
            self.head() + f"package m{i}\n",
            imp + "type Shape interface{ isShape() }\n",
            "type Circle struct{ R int64 }\n",
            "type Rect struct{ W, H int64 }\n",
            "func (Circle) isShape() {}\n",
            "func (Rect) isShape() {}\n",
            "func Area(s Shape) int64 {",
            "\tswitch v := s.(type) {",
            "\tcase Circle:",
            "\t\treturn 3 * v.R * v.R",
            "\tcase Rect:",
            "\t\treturn v.W * v.H",
            "\t}",
            '\tpanic("unreachable")',
            "}",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"Rect{{W: k, H: {n}}}" if kind == "rect" else f"Circle{{R: {n}}}"
            prev = f"F{j - 1}(xs, k+1)" if j else (f"m{i - 1}.F{F - 1}(xs, k)" if i else "0")
            out += [
                f"func F{j}(xs []int64, k int64) int64 {{",
                "\tvar acc int64",
                "\tfor _, x := range xs {",
                f"\t\tif x%3 == {j % 3} {{",
                "\t\t\tacc += x * k",
                "\t\t} else {",
                f"\t\t\tacc -= {self.dec(i, j)}",
                "\t\t}",
                "\t}",
                f"\treturn acc + Area({sh}) + {prev}",
                "}",
                "",
            ]
        return "\n".join(out)

    def test(self, i):
        v = ref(self.M, self.F, XS_TEST, 2, i)
        xs = ", ".join(map(str, XS_TEST))
        return (
            self.head() + f'package m{i}\n\nimport "testing"\n\nfunc TestLast(t *testing.T) {{\n'
            f"\tif got := F{self.F - 1}([]int64{{{xs}}}, 2); got != {v} {{\n"
            '\t\tt.Fatalf("got %d", got)\n\t}\n}\n'
        )

    def files(self):
        fs = {"go.mod": "module bench\n\ngo 1.24\n"}
        xs = ", ".join(map(str, XS_MAIN))
        fs["main.go"] = (
            self.head() + f'package main\n\nimport (\n\t"fmt"\n\n\t"bench/m{self.M - 1}"\n)\n\n'
            f"func main() {{\n\tfmt.Println(m{self.M - 1}.F{self.F - 1}([]int64{{{xs}}}, 3))\n}}\n"
        )
        for i in range(self.M):
            fs[f"m{i}/m.go"] = self.module(i)
            fs[f"m{i}/m_test.go"] = self.test(i)
        return fs


class Zig(Lang):
    comment = "//"

    def module(self, i):
        F = self.F
        out = [self.head() + 'const std = @import("std");']
        if i:
            out.append(f'const prev = @import("m{i - 1}.zig");')
        out += [
            "",
            "pub const Shape = union(enum) {",
            "    circle: i64,",
            "    rect: struct { w: i64, h: i64 },",
            "};",
            "",
            "pub fn area(s: Shape) i64 {",
            "    return switch (s) {",
            "        .circle => |r| 3 * r * r,",
            "        .rect => |p| p.w * p.h,",
            "    };",
            "}",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = (
                f".{{ .rect = .{{ .w = k, .h = {n} }} }}"
                if kind == "rect"
                else f".{{ .circle = {n} }}"
            )
            pv = f"step{j - 1}(xs, k + 1)" if j else (f"prev.step{F - 1}(xs, k)" if i else "0")
            out += [
                f"pub fn step{j}(xs: []const i64, k: i64) i64 {{",
                "    var acc: i64 = 0;",
                "    for (xs) |x| {",
                f"        if (@mod(x, 3) == {j % 3}) {{",
                "            acc += x * k;",
                "        } else {",
                f"            acc -= {self.dec(i, j)};",
                "        }",
                "    }",
                f"    return acc + area({sh}) + {pv};",
                "}",
                "",
            ]
        v = ref(self.M, F, XS_TEST, 2, i)
        xs = ", ".join(map(str, XS_TEST))
        out += [
            f'test "m{i}" {{',
            f"    try std.testing.expectEqual(@as(i64, {v}), step{F - 1}(&[_]i64{{ {xs} }}, 2));",
            "}",
            "",
        ]
        return "\n".join(out)

    def files(self):
        xs = ", ".join(map(str, XS_MAIN))
        refs = "".join(f'    _ = @import("m{i}.zig");\n' for i in range(self.M))
        fs = {
            "main.zig": (
                self.head() + 'const std = @import("std");\n'
                f'const last = @import("m{self.M - 1}.zig");\n\n'
                f'pub fn main() void {{\n    std.debug.print("{{d}}\\n", .{{last.step{self.F - 1}(&[_]i64{{ {xs} }}, 3)}});\n}}\n\n'
                f"test {{\n{refs}}}\n"
            )
        }
        for i in range(self.M):
            fs[f"m{i}.zig"] = self.module(i)
        return fs


class OCaml(Lang):
    comment = ""

    def head(self):
        return f"(* nonce {self.nonce} *)\n"

    def module(self, i):
        F = self.F
        out = [
            self.head(),
            "type shape = Circle of int | Rect of int * int\n",
            "let area = function Circle r -> 3 * r * r | Rect (w, h) -> w * h\n",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"Rect (k, {n})" if kind == "rect" else f"Circle {n}"
            prev = f"f{j - 1} xs (k + 1)" if j else (f"M{i - 1}.f{F - 1} xs k" if i else "0")
            out += [
                f"let f{j} xs k =",
                "  let acc =",
                "    List.fold_left",
                f"      (fun acc x -> if x mod 3 = {j % 3} then acc + (x * k) else acc - {self.dec(i, j)})",
                "      0 xs",
                "  in",
                f"  acc + area ({sh}) + {prev}",
                "",
            ]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        xs = "; ".join(map(str, XS_MAIN))
        txs = "; ".join(map(str, XS_TEST))
        fs = {
            "dune-project": "(lang dune 3.0)\n",
            "lib/dune": "(library (name bench))\n",
            "bin/dune": "(executable (name main) (libraries bench))\n",
            "test/dune": "(test (name test_all) (libraries bench))\n",
            "bin/main.ml": self.head()
            + f"let () = print_endline (string_of_int (Bench.M{M - 1}.f{F - 1} [{xs}] 3))\n",
        }
        tests = "".join(
            f"  assert (Bench.M{i}.f{F - 1} [{txs}] 2 = {ref(M, F, XS_TEST, 2, i)});\n"
            for i in range(M)
        )
        fs["test/test_all.ml"] = self.head() + f"let () =\n{tests}  ()\n"
        for i in range(M):
            fs[f"lib/m{i}.ml"] = self.module(i)
        return fs


class Haskell(Lang):
    comment = "--"

    def module(self, i):
        F = self.F
        imp = f"import qualified M{i - 1}\n" if i else ""
        out = [
            self.head() + f"module M{i} where\n",
            imp,
            "data Shape = Circle Int | Rect Int Int\n",
            "area :: Shape -> Int",
            "area (Circle r) = 3 * r * r",
            "area (Rect w h) = w * h",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"Rect k {n}" if kind == "rect" else f"Circle {n}"
            prev = f"f{j - 1} xs (k + 1)" if j else (f"M{i - 1}.f{F - 1} xs k" if i else "0")
            out += [
                f"f{j} :: [Int] -> Int -> Int",
                f"f{j} xs k = acc + area ({sh}) + {prev}",
                "  where",
                f"    acc = foldl (\\a x -> if x `mod` 3 == {j % 3} then a + x * k else a - {self.dec(i, j)}) 0 xs",
                "",
            ]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        imps = "".join(f"import qualified M{i}\n" for i in range(M))
        fs = {
            "Main.hs": self.head() + f"module Main where\n\nimport qualified M{M - 1}\n\n"
            f"main :: IO ()\nmain = print (M{M - 1}.f{F - 1} {XS_MAIN} 3)\n"
        }
        checks = "".join(
            f'  when (M{i}.f{F - 1} {XS_TEST} 2 /= {ref(M, F, XS_TEST, 2, i)}) (error "m{i}")\n'
            for i in range(M)
        )
        fs["Test.hs"] = (
            self.head()
            + "module Test where\n\nimport Control.Monad (when)\n"
            + imps
            + f"\nmain :: IO ()\nmain = do\n{checks}  pure ()\n"
        )
        for i in range(M):
            fs[f"M{i}.hs"] = self.module(i)
        return fs


class Kotlin(Lang):
    comment = "//"

    def module(self, i):
        F = self.F
        out = [
            self.head() + f"package m{i}\n",
            "sealed interface Shape",
            "data class Circle(val r: Long) : Shape",
            "data class Rect(val w: Long, val h: Long) : Shape",
            "",
            "fun area(s: Shape): Long = when (s) {",
            "    is Circle -> 3 * s.r * s.r",
            "    is Rect -> s.w * s.h",
            "}",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"Rect(k, {n})" if kind == "rect" else f"Circle({n})"
            prev = f"f{j - 1}(xs, k + 1)" if j else (f"m{i - 1}.f{F - 1}(xs, k)" if i else "0")
            out += [
                f"fun f{j}(xs: List<Long>, k: Long): Long {{",
                "    var acc = 0L",
                "    for (x in xs) {",
                f"        if (x % 3 == {j % 3}L) acc += x * k else acc -= {self.dec(i, j)}",
                "    }",
                f"    return acc + area({sh}) + {prev}",
                "}",
                "",
            ]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        xs = ", ".join(f"{x}L" for x in XS_MAIN)
        txs = ", ".join(f"{x}L" for x in XS_TEST)
        fs = {
            "src/Main.kt": self.head()
            + f"fun main() {{\n    println(m{M - 1}.f{F - 1}(listOf({xs}), 3))\n}}\n"
        }
        checks = "".join(
            f"    check(m{i}.f{F - 1}(listOf({txs}), 2) == {ref(M, F, XS_TEST, 2, i)}L)\n"
            for i in range(M)
        )
        fs["test/Tests.kt"] = self.head() + f"package tests\n\nfun main() {{\n{checks}}}\n"
        for i in range(M):
            fs[f"src/m{i}.kt"] = self.module(i)
        return fs


class CSharp(Lang):
    comment = "//"

    def module(self, i):
        F = self.F
        out = [
            self.head() + f"namespace M{i};\n",
            "public abstract record Shape;",
            "public sealed record Circle(long R) : Shape;",
            "public sealed record Rect(long W, long H) : Shape;",
            "",
            "public static class Mod",
            "{",
            "    public static long Area(Shape s) => s switch",
            "    {",
            "        Circle c => 3 * c.R * c.R,",
            "        Rect r => r.W * r.H,",
            "        _ => throw new InvalidOperationException(),",
            "    };",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"new Rect(k, {n})" if kind == "rect" else f"new Circle({n})"
            prev = f"F{j - 1}(xs, k + 1)" if j else (f"M{i - 1}.Mod.F{F - 1}(xs, k)" if i else "0")
            out += [
                f"    public static long F{j}(long[] xs, long k)",
                "    {",
                "        long acc = 0;",
                "        foreach (var x in xs)",
                "        {",
                f"            if (x % 3 == {j % 3}) acc += x * k; else acc -= {self.dec(i, j)};",
                "        }",
                f"        return acc + Area({sh}) + {prev};",
                "    }",
                "",
            ]
        out += ["}", ""]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        xs = ", ".join(map(str, XS_MAIN))
        txs = ", ".join(map(str, XS_TEST))
        fs = {
            "app/App.csproj": '<Project Sdk="Microsoft.NET.Sdk">\n  <PropertyGroup>\n    <OutputType>Exe</OutputType>\n'
            "    <TargetFramework>net8.0</TargetFramework>\n    <ImplicitUsings>enable</ImplicitUsings>\n"
            "    <Nullable>enable</Nullable>\n  </PropertyGroup>\n</Project>\n",
            "app/Program.cs": self.head()
            + f"Console.WriteLine(M{M - 1}.Mod.F{F - 1}(new long[] {{ {xs} }}, 3));\n",
            "tests/Tests.csproj": '<Project Sdk="Microsoft.NET.Sdk">\n  <PropertyGroup>\n'
            "    <TargetFramework>net8.0</TargetFramework>\n    <ImplicitUsings>enable</ImplicitUsings>\n"
            "    <IsPackable>false</IsPackable>\n  </PropertyGroup>\n  <ItemGroup>\n"
            '    <PackageReference Include="Microsoft.NET.Test.Sdk" Version="17.11.1" />\n'
            '    <PackageReference Include="xunit" Version="2.9.2" />\n'
            '    <PackageReference Include="xunit.runner.visualstudio" Version="2.8.2" />\n'
            '  </ItemGroup>\n  <ItemGroup>\n    <ProjectReference Include="../app/App.csproj" />\n'
            "  </ItemGroup>\n</Project>\n",
        }
        facts = "".join(
            f"    [Fact] public void T{i}() => Assert.Equal({ref(M, F, XS_TEST, 2, i)}L, "
            f"M{i}.Mod.F{F - 1}(new long[] {{ {txs} }}, 2));\n"
            for i in range(M)
        )
        fs["tests/Tests.cs"] = self.head() + f"using Xunit;\n\npublic class Tests\n{{\n{facts}}}\n"
        for i in range(M):
            fs[f"app/M{i}.cs"] = self.module(i)
        return fs


class TS(Lang):
    comment = "//"

    def module(self, i):
        F = self.F
        imp = f'import * as m{i - 1} from "./m{i - 1}";\n\n' if i else ""
        out = [
            self.head()
            + imp
            + 'export type Shape = { kind: "circle"; r: number } | { kind: "rect"; w: number; h: number };\n',
            "export function area(s: Shape): number {",
            "  switch (s.kind) {",
            '    case "circle":',
            "      return 3 * s.r * s.r;",
            '    case "rect":',
            "      return s.w * s.h;",
            "  }",
            "}",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = (
                f'{{ kind: "rect", w: k, h: {n} }}'
                if kind == "rect"
                else f'{{ kind: "circle", r: {n} }}'
            )
            prev = f"f{j - 1}(xs, k + 1)" if j else (f"m{i - 1}.f{F - 1}(xs, k)" if i else "0")
            out += [
                f"export function f{j}(xs: readonly number[], k: number): number {{",
                "  let acc = 0;",
                "  for (const x of xs) {",
                f"    if (x % 3 === {j % 3}) acc += x * k;",
                f"    else acc -= {self.dec(i, j)};",
                "  }",
                f"  return acc + area({sh}) + {prev};",
                "}",
                "",
            ]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        imps = "".join(f'import * as m{i} from "./m{i}";\n' for i in range(M))
        fs = {
            "tsconfig.json": '{\n  "compilerOptions": {\n    "target": "es2022",\n    "module": "commonjs",\n'
            '    "strict": true,\n    "outDir": "dist",\n    "incremental": true,\n    "types": ["node"],\n'
            '    "skipLibCheck": true\n  },\n  "exclude": ["*.test.ts", "dist", "node_modules"]\n}\n',
            "main.ts": self.head()
            + f'import * as m{M - 1} from "./m{M - 1}";\n\nconsole.log(m{M - 1}.f{F - 1}({XS_MAIN}, 3));\n',
        }
        nt = "".join(
            f'test("m{i}", () => assert.equal(m{i}.f{F - 1}({XS_TEST}, 2), {ref(M, F, XS_TEST, 2, i)}));\n'
            for i in range(M)
        )
        fs["node_all.ts"] = (
            self.head()
            + 'import { test } from "node:test";\nimport assert from "node:assert/strict";\n'
            + imps
            + "\n"
            + nt
        )
        bt = "".join(
            f'test("m{i}", () => expect(m{i}.f{F - 1}({XS_TEST}, 2)).toBe({ref(M, F, XS_TEST, 2, i)}));\n'
            for i in range(M)
        )
        fs["all.test.ts"] = (
            self.head() + 'import { test, expect } from "bun:test";\n' + imps + "\n" + bt
        )
        for i in range(M):
            fs[f"m{i}.ts"] = self.module(i)
        return fs


class Py(Lang):
    def module(self, i):
        F = self.F
        imp = f"import m{i - 1}\n" if i else ""
        out = [
            self.head() + "from dataclasses import dataclass\n" + imp,
            "\n@dataclass(frozen=True)\nclass Circle:\n    r: int\n",
            "\n@dataclass(frozen=True)\nclass Rect:\n    w: int\n    h: int\n",
            "\ntype Shape = Circle | Rect\n\n",
            "def area(s: Shape) -> int:",
            "    match s:",
            "        case Circle(r=r):",
            "            return 3 * r * r",
            "        case Rect(w=w, h=h):",
            "            return w * h",
            "",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"Rect(w=k, h={n})" if kind == "rect" else f"Circle(r={n})"
            prev = f"f{j - 1}(xs, k + 1)" if j else (f"m{i - 1}.f{F - 1}(xs, k)" if i else "0")
            out += [
                f"def f{j}(xs: list[int], k: int) -> int:",
                "    acc = 0",
                "    for x in xs:",
                f"        if x % 3 == {j % 3}:",
                "            acc += x * k",
                "        else:",
                f"            acc -= {self.dec(i, j)}",
                f"    return acc + area({sh}) + {prev}",
                "",
                "",
            ]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        imps = "".join(f"import m{i}\n" for i in range(M))
        fs = {
            "main.py": self.head()
            + f'import m{M - 1}\n\nif __name__ == "__main__":\n    print(m{M - 1}.f{F - 1}({XS_MAIN}, 3))\n',
            "pyproject.toml": '[tool.mypy]\nstrict = true\n\n[tool.pyright]\ntypeCheckingMode = "strict"\n',
        }
        ts = "".join(
            f"\n\ndef test_m{i}() -> None:\n    assert m{i}.f{F - 1}({XS_TEST}, 2) == {ref(M, F, XS_TEST, 2, i)}\n"
            for i in range(M)
        )
        fs["test_all.py"] = self.head() + imps + ts
        for i in range(M):
            fs[f"m{i}.py"] = self.module(i)
        return fs


class Nim(Lang):
    def module(self, i):
        F = self.F
        imp = f"from m{i - 1} import nil\n" if i else ""
        out = [
            self.head() + imp,
            "type",
            "  ShapeKind* = enum skCircle, skRect",
            "  Shape* = object",
            "    case kind*: ShapeKind",
            "    of skCircle: r*: int",
            "    of skRect: w*, h*: int",
            "",
            "proc area*(s: Shape): int =",
            "  case s.kind",
            "  of skCircle: 3 * s.r * s.r",
            "  of skRect: s.w * s.h",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = (
                f"Shape(kind: skRect, w: k, h: {n})"
                if kind == "rect"
                else f"Shape(kind: skCircle, r: {n})"
            )
            prev = f"f{j - 1}(xs, k + 1)" if j else (f"m{i - 1}.f{F - 1}(xs, k)" if i else "0")
            out += [
                f"proc f{j}*(xs: openArray[int], k: int): int =",
                "  var acc = 0",
                "  for x in xs:",
                f"    if x mod 3 == {j % 3}: acc += x * k",
                f"    else: acc -= {self.dec(i, j)}",
                f"  acc + area({sh}) + {prev}",
                "",
            ]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        fs = {
            "main.nim": self.head() + f"import m{M - 1}\n\necho m{M - 1}.f{F - 1}({XS_MAIN}, 3)\n"
        }
        imps = "".join(f"from m{i} import nil\n" for i in range(M))
        ts = "".join(
            f'  test "m{i}":\n    check m{i}.f{F - 1}({XS_TEST}, 2) == {ref(M, F, XS_TEST, 2, i)}\n'
            for i in range(M)
        )
        fs["tests.nim"] = self.head() + "import unittest\n" + imps + '\nsuite "all":\n' + ts
        for i in range(M):
            fs[f"m{i}.nim"] = self.module(i)
        return fs


class Elixir(Lang):
    def module(self, i):
        F = self.F
        out = [
            self.head() + f"defmodule M{i} do",
            "  def area({:circle, r}), do: 3 * r * r",
            "  def area({:rect, w, h}), do: w * h",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"{{:rect, k, {n}}}" if kind == "rect" else f"{{:circle, {n}}}"
            prev = f"f{j - 1}(xs, k + 1)" if j else (f"M{i - 1}.f{F - 1}(xs, k)" if i else "0")
            out += [
                f"  def f{j}(xs, k) do",
                f"    acc = Enum.reduce(xs, 0, fn x, acc -> if rem(x, 3) == {j % 3}, do: acc + x * k, else: acc - {self.dec(i, j)} end)",
                f"    acc + area({sh}) + {prev}",
                "  end",
                "",
            ]
        out += ["end", ""]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        fs = {
            "mix.exs": self.head()
            + "defmodule Bench.MixProject do\n  use Mix.Project\n\n  def project do\n"
            '    [app: :bench, version: "0.1.0", elixir: "~> 1.14", deps: []]\n  end\nend\n',
            "lib/main.ex": self.head()
            + f"defmodule Main do\n  def run, do: IO.puts(M{M - 1}.f{F - 1}({XS_MAIN}, 3))\nend\n",
            "test/test_helper.exs": "ExUnit.start()\n",
        }
        ts = "".join(
            f'  test "m{i}", do: assert M{i}.f{F - 1}({XS_TEST}, 2) == {ref(M, F, XS_TEST, 2, i)}\n'
            for i in range(M)
        )
        fs["test/all_test.exs"] = (
            self.head() + f"defmodule AllTest do\n  use ExUnit.Case\n\n{ts}end\n"
        )
        for i in range(M):
            fs[f"lib/m{i}.ex"] = self.module(i)
        return fs


class Mojo(Lang):
    def module(self, i):
        F = self.F
        imp = f"import m{i - 1}\n\n" if i else ""
        out = [
            self.head() + imp,
            "@fieldwise_init",
            "struct Shape(Copyable, Movable):",
            "    var kind: Int",
            "    var a: Int",
            "    var b: Int",
            "",
            "",
            "def area(s: Shape) -> Int:",
            "    if s.kind == 0:",
            "        return 3 * s.a * s.a",
            "    return s.a * s.b",
            "",
            "",
        ]
        for j in range(F):
            kind, n = shape(j)
            sh = f"Shape(1, k, {n})" if kind == "rect" else f"Shape(0, {n}, 0)"
            prev = f"f{j - 1}(xs, k + 1)" if j else (f"m{i - 1}.f{F - 1}(xs, k)" if i else "0")
            out += [
                f"def f{j}(xs: List[Int], k: Int) -> Int:",
                "    var acc = 0",
                "    for x in xs:",
                f"        if x % 3 == {j % 3}:",
                "            acc += x * k",
                "        else:",
                f"            acc -= {self.dec(i, j)}",
                f"    return acc + area({sh}) + {prev}",
                "",
                "",
            ]
        return "\n".join(out)

    def files(self):
        F, M = self.F, self.M
        fs = {
            "main.mojo": self.head()
            + f"import m{M - 1}\n\n\ndef main():\n    print(m{M - 1}.f{F - 1}({XS_MAIN}, 3))\n"
        }
        imps = "".join(f"import m{i}\n" for i in range(M))
        ts = "".join(
            f'    if m{i}.f{F - 1}({XS_TEST}, 2) != {ref(M, F, XS_TEST, 2, i)}:\n        raise Error("m{i}")\n'
            for i in range(M)
        )
        fs["tests.mojo"] = self.head() + imps + f"\n\ndef main() raises:\n{ts}"
        for i in range(M):
            fs[f"m{i}.mojo"] = self.module(i)
        return fs


LANGS = {
    "yan": Yan,
    "rust": Rust,
    "go": Go,
    "zig": Zig,
    "ocaml": OCaml,
    "haskell": Haskell,
    "kotlin": Kotlin,
    "csharp": CSharp,
    "ts": TS,
    "python": Py,
    "nim": Nim,
    "elixir": Elixir,
    "mojo": Mojo,
}


def write(lang: str, root: Path, M: int, F: int, nonce: str, edit: bool) -> list[str]:
    """Write the project; return the files whose content changed."""
    changed = []
    for rel, text in LANGS[lang](M, F, nonce, edit).files().items():
        p = root / rel
        if p.exists() and p.read_text() == text:
            continue
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
        changed.append(rel)
    return changed


if __name__ == "__main__":
    lang, root, M, F = sys.argv[1], Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    print(write(lang, root, M, F, "0", False))
    print("main", ref(M, F, XS_MAIN, 3, M - 1))
