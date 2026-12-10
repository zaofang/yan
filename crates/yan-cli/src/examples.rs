//! `ex` lines and doc fences as tests: the shared code is `yan_ide::examples`, so `yan check`,
//! `yan test`, `yan mcp` and the language server read them one way (practice 12).

pub use yan_ide::examples::*;

#[cfg(test)]
mod tests {
    use super::augment;
    use crate::test;

    #[test]
    fn pre_check_types_empty_literals_by_parameter() {
        let src = "def f(xs: list[int], d: dict[str, int]) -> int:\n    pre len(xs) >= 0\n    ex f([], {}) == 0\n    return 0\n";
        let (text, _) = augment("m.yag", src, true);
        assert!(text.contains("    xs: list[int] = []\n    d: dict[str, int] = {}\n"));
    }

    fn verdicts(files: &[(&str, &str)]) -> Vec<(String, bool)> {
        let dir = std::env::temp_dir().join(format!(
            "yan-fence-test-{}-{}",
            std::process::id(),
            files[0].0.replace('/', "_")
        ));
        let _ = std::fs::remove_dir_all(&dir);
        for (path, text) in files {
            let p = dir.join(path);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        crate::graph::install();
        let r = test::run(&dir, None, false, None, None).unwrap();
        let mut v: Vec<(String, bool)> = r
            .tests
            .iter()
            .map(|t| (t.id.clone(), t.verdict == test::Verdict::Pass))
            .collect();
        v.sort();
        v
    }

    #[test]
    fn doc_fences_run_with_fixtures_and_text_fences_do_not() {
        let src = "def f(n: int) -> int:\n    \"\"\"Doubles.\n\n    ```\n    print(f(2))\n    assert f(3) == 6\n    ```\n\n    ```text\n    not code\n    ```\n\n    ```yag\n    assert f(3) == 7\n    ```\n\n    ```\n    assert (fs.read(\"a/b.txt\") else \"\") == \"hi\"\n    ```\n\n    ```yn\n    assert f(1) == 3\n    ```\n    \"\"\"\n    return n * 2\n";
        let v = verdicts(&[("m.yag", src), ("docs/fixtures/a/b.txt", "hi")]);
        let want = [
            ("m.f#fence1", true),
            ("m.f#fence2", false),
            ("m.f#fence3", true),
            ("m.f#fence4", false),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn module_and_method_doc_fences_run_and_other_surface_fences_are_translated() {
        let src = "\"\"\"The module.\n\n```\nassert 1 + 1 == 2\n```\n\"\"\"\n\n\ntrait Size:\n    def size(self: Self) -> int:\n        \"\"\"The size.\n\n        ```\n        assert Bag(n=2).size() == 2\n        ```\n        \"\"\"\n        ...\n\n\nclass Bag:\n    n: int\n\n\nimpl Size for Bag:\n    def size(self: Bag) -> int:\n        \"\"\"The count.\n\n        ```yn\n        let y = Bag(n: 4).size()\n        assert y == 4\n        ```\n\n        ```yn\n        assert Bag(n: 1).size() == 3\n        ```\n\n        ```yir\n        let x: i64 = 1\n        ```\n        \"\"\"\n        return self.n\n";
        let v = verdicts(&[("n.yag", src)]);
        let want = [
            ("n#fence1", true),
            ("n.Bag.size#fence1", true),
            ("n.Bag.size#fence2", false),
            ("n.Bag.size#fence3", false),
            ("n.Size.size#fence1", true),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn yan_module_method_and_agent_fences_run_in_yan() {
        let src = "--- The module.\n---\n--- ```\n--- assert 1 + 1 == 2\n--- ```\n\n--- Has a size.\npub trait Size\n  --- The size.\n  ---\n  --- ```\n  --- assert Bag(n: 2).size() == 2\n  --- ```\n  size(self) -> int\n\npub type Bag = { n: int }\n\nimpl Size for Bag\n  --- The count.\n  ---\n  --- ```yag\n  --- x = Bag(n=4).size()\n  --- assert x == 4\n  --- ```\n  size(self) -> int = self.n\n";
        let v = verdicts(&[("n.yn", src)]);
        let want = [
            ("n#fence1", true),
            ("n.Bag.size#fence1", true),
            ("n.Size.size#fence1", true),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn yan_doc_fences_run_in_yan() {
        let src = "--- Doubles.\n---\n--- ```\n--- assert double(3) == 6\n--- ```\n---\n--- ```\n--- ```\npub double(n: int) -> int uses none =\n  n * 2\n\n--- A point.\n---\n--- ```yn\n--- assert Point(x: 1).x == 2\n--- ```\ntype Point = { x: int }\n";
        let v = verdicts(&[("m.yn", src)]);
        let want = [
            ("m.Point#fence1", false),
            ("m.double#fence1", true),
            ("m.double#fence2", true),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn guide_fences_share_a_scope_and_see_the_package_within_its_ceiling() {
        let manifest = "package: Package = Package(\n    name=\"@t/g\",\n    version=\"0.1.0\",\n    yan=\"1.x\",\n    platform=\"cli\",\n    capabilities=[\"io\", \"fs\"],\n    edition=\"next\",\n)\n";
        let page = "# Guide\n\n```\nx = g.fees.fee(1)\nprint(x)\n```\n\n```yag\ndef twice(n: int) -> int:\n    return n * 2\n\nassert twice(x) == 4\nassert (fs.read(\"a.txt\") else \"\") == \"hi\"\n```\n\n```text\nnot run\n```\n\n```\nassert x == 3\n```\n";
        let caps = "---\nuses: io\n---\n# Caps\n\n```\nprint(\"hi\")\n```\n";
        let v = verdicts(&[
            ("package.yag", manifest),
            (
                "src/fees.yag",
                "pub def fee(n: int) -> int:\n    return n + 1\n",
            ),
            ("docs/index.md", page),
            ("docs/caps.md", caps),
            ("docs/fixtures/a.txt", "hi"),
        ]);
        let want = [
            ("docs/caps.md#fence1", true),
            ("docs/index.md#fence1", true),
            ("docs/index.md#fence2", true),
            ("docs/index.md#fence3", false),
        ];
        let want: Vec<(String, bool)> = want.iter().map(|(i, p)| ((*i).into(), *p)).collect();
        assert_eq!(v, want);
    }

    #[test]
    fn a_fence_compile_error_is_reported_on_its_line() {
        let src = "def f() -> int:\n    \"\"\"One.\n\n    ```\n    y: int = \"s\"\n    ```\n    \"\"\"\n    return 1\n";
        let (text, _) = augment("m.yag", src, false);
        let (text, found, _) = super::fences("m.yag", src, text, "m", None, None);
        let line = text
            .lines()
            .collect::<Vec<_>>()
            .iter()
            .rposition(|l| l.contains("y: int"))
            .unwrap() as u32
            + 1;
        let x = &found[0];
        assert_eq!(
            (x.id("m"), x.source_line(line)),
            ("m.f#fence1".into(), Some(5))
        );
    }

    #[test]
    fn ex_lines_run_and_compare_outcomes() {
        let dir = std::env::temp_dir().join(format!("yan-ex-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let src = "class P:\n    x: int\n\ndef f(n: int) -> P fail str:\n    ex f(0) == Ok(P(0))\n    ex Err(\"no\") == f(1)\n    ex f(1) == Ok(P(1))\n    if n > 0:\n        fail \"no\"\n    return P(n)\n";
        std::fs::write(dir.join("m.yag"), src).unwrap();
        let r = test::run(&dir, None, false, None, None).unwrap();
        let v: Vec<(&str, bool)> = r
            .tests
            .iter()
            .map(|t| (t.id.as_str(), t.verdict == test::Verdict::Pass))
            .collect();
        assert_eq!(
            v,
            [("m.f#ex1", true), ("m.f#ex2", true), ("m.f#ex3", false)]
        );
    }
}
