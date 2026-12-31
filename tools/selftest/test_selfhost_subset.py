from tools import scale_probe, selfhost_subset


def found(source: str, rel: str = "selfhost/mir/src/a.yn") -> list[str]:
    return [e.split("`")[1] for e in selfhost_subset.scan(rel, source)]


def test_words_outside_the_subset() -> None:
    assert found("type A = { r: Rc[int], n: AtomicInt }\n") == ["Rc", "AtomicInt"]
    assert found("f() uses io, rand = g()\n") == ["rand"]
    assert found("f(p: Ptr[int]) =\n  unsafe\n    p.read()\n") == ["Ptr", "unsafe"]
    assert found("f(p: Ptr[int]) = ()\n", "selfhost/llvm/ffi/a.yn") == []


def test_names_a_package_declares_are_its_own() -> None:
    source = "pkg type Ty = Int(n: int) | Ptr()\n\nf(t: Ty, a: Atomic) -> Ty = Ptr()\n"
    own = selfhost_subset.declared([source])
    assert own == {"Ty", "Int", "Ptr"}
    found = list(selfhost_subset.scan("selfhost/mir/src/a.yn", source, own))
    assert [e.split("`")[1] for e in found] == ["Atomic"]


def test_comments_and_text_are_no_code() -> None:
    assert found('-- an Rc\nf() -> str = "extern \\"Arc\\" Ptr"\n') == []
    assert found('f() -> str = "Rc \\(g(Mutex(1), "Arc")) Weak"\n') == ["Mutex"]


def test_rows_name_run_cases() -> None:
    head = "| Feature | Run case |\n| --- | --- |\n"
    assert not list(selfhost_subset.rows(head + "| a | `conformance/yn/run/hello.yn` |\n"))
    assert len(list(selfhost_subset.rows(head + "| a | none |\n"))) == 1
    assert len(list(selfhost_subset.rows(head + "| a | `conformance/yn/run/gone.yn` |\n"))) == 1


def test_main_is_clean() -> None:
    assert selfhost_subset.main() == 0


def test_the_probe_renames_every_variant() -> None:
    source = "type A = One(n: int) | Two()\n\ntype R = { one: int }\n\nf(a: A) -> int = 1\n"
    assert scale_probe.variants(source) == ["One", "Two"]
