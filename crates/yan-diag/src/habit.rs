//! The habit table (R662): diagnostics that a Python habit triggers in Yan Agent, or a TypeScript
//! habit in Yan, gain a `habit` child that names the habit and the Yan form for it.

use crate::{Child, Diagnostic};

struct Habit {
    /// The file extension of the surface the habit shows up in.
    ext: &'static str,
    lang: &'static str,
    /// The codes it explains; empty for any.
    codes: &'static [&'static str],
    /// Whether the diagnostic's source line shows the habit.
    on: fn(&str) -> bool,
    text: &'static str,
}

const BIT_OPS: &[&str] = &[" & ", " | ", " ^ ", "<<", ">>"];

/// Whether `l` applies a bit operator. A `|` in a type is a union, not a bit operator (#3895): in
/// a function header, in the annotation of a binding (`x: int | None = ...`) and inside the
/// brackets of a type's arguments (`Result[int, A | B]`). A `|` inside an index (`xs[i | m]`)
/// reads as a type argument too and gets no note.
fn bit_op(l: &str) -> bool {
    let t = l.trim_start();
    let header = ["def ", "async def ", "fn ", "pub def ", "pub fn "]
        .iter()
        .any(|k| t.starts_with(k));
    BIT_OPS.iter().any(|o| {
        if *o != " | " {
            return l.contains(o);
        }
        !header && unbracketed(value_part(t)).contains(o)
    })
}

/// The value of an annotated binding (`x: T = v`, `let x: T = v`), or all of `t`.
fn value_part(t: &str) -> &str {
    let named = t
        .strip_prefix("let ")
        .or_else(|| t.strip_prefix("var "))
        .or_else(|| t.strip_prefix("const "))
        .unwrap_or(t);
    let ident = named
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(named.len());
    // A keyword's colon opens a block (`else: return a | b`), not an annotation.
    let keyword = ["else", "try", "finally", "lambda"].contains(&&named[..ident]);
    match named[ident..].trim_start().strip_prefix(':') {
        Some(rest) if ident > 0 && !keyword => rest.find(" = ").map_or("", |i| &rest[i + 3..]),
        _ => t,
    }
}

/// `t` without the type arguments in it: the text inside square brackets that follow a name
/// (`Result[int, A | B]`, `f[int | None](x)`). A list literal's brackets (`[a | b]`) stay.
fn unbracketed(t: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    let mut prev = ' ';
    for c in t.chars() {
        match c {
            '[' if depth > 0 || prev.is_alphanumeric() || prev == '_' || prev == ']' => depth += 1,
            ']' if depth > 0 => depth -= 1,
            _ if depth == 0 => out.push(c),
            _ => {}
        }
        prev = c;
    }
    out
}

/// Whether `l` names a sized integer type: `prefix` ("u" or "uint") followed by a width.
fn sized_name(l: &str, prefix: &str) -> bool {
    sized_at(l, prefix, |_| true)
}

/// Whether `l` calls a sized integer type as a function, as in `uint8(x)`.
fn sized_call(l: &str, prefix: &str) -> bool {
    sized_at(l, prefix, |rest| rest.starts_with('('))
}

fn sized_at(l: &str, prefix: &str, after: impl Fn(&str) -> bool) -> bool {
    let signed = prefix.replacen('u', "", 1);
    [prefix, signed.as_str()].iter().any(|p| {
        l.match_indices(p).any(|(i, _)| {
            let before = l[..i].chars().next_back();
            let tail = &l[i + p.len()..];
            let w = tail.chars().take_while(char::is_ascii_digit).count();
            !before.is_some_and(|c| c.is_alphanumeric() || c == '_')
                && ["8", "16", "32", "64", "128"].contains(&&tail[..w])
                && after(&tail[w..])
        })
    })
}

/// Whether `l` calls one of `methods` on a receiver, as in `x.round()`.
fn calls_method(l: &str, methods: &[&str]) -> bool {
    methods.iter().any(|m| l.contains(&format!(".{m}(")))
}

/// Whether `l` names the module `m` as a qualifier, as in `heapq.heappush` or `re.search`.
fn names_module(l: &str, m: &str) -> bool {
    l.match_indices(&format!("{m}.")).any(|(i, _)| {
        !l[..i]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '.')
    })
}

const TABLE: &[Habit] = &[
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E120"],
        on: |l| l.trim_start().starts_with("try") || l.trim_start().starts_with("except"),
        text: "habit.python_try_except_yan",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &[],
        on: |l| l.contains("(Exception)"),
        text: "habit.python_class_exception_error",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &[],
        on: |l| l.contains("with open("),
        text: "habit.python_with_open_as",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E100"],
        on: |l| l.starts_with(char::is_whitespace) && l.trim_start().starts_with("def "),
        text: "habit.python_nested_def_that",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E100"],
        on: |l| {
            let l = l.trim_start();
            l.starts_with("ex ")
                && (l.contains("raises") || l.contains("fails ") || l.contains("pytest."))
        },
        text: "habit.python_pytest_raises_or",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E100"],
        on: |l| {
            let l = l.trim_start();
            l.starts_with("ex ") && l.contains(" fail ") && !l.contains("== fail ")
        },
        text: "habit.fail_in_ex_line",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E504"],
        on: |l| l.contains('[') && !l.contains(':'),
        text: "habit.python_i_on_str",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E504"],
        on: |l| l.contains('[') && l.contains(':'),
        text: "habit.python_slice_b_on",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E403"],
        on: |l| {
            let l = l.trim_start();
            l.contains(" = ") || l.contains(" += ") || l.contains(" -= ") || l.contains(" *= ")
        },
        text: "habit.python_assigns_to_parameter",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E301"],
        on: |l| l.trim_start().starts_with("ex "),
        text: "habit.ex_line_binds_no",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E315"],
        on: |l| l.contains('[') && l.contains(" for ") && l.contains(" in "),
        text: "habit.python_raises_callee_error",
    },
    Habit {
        ext: "yn",
        lang: "python",
        codes: &["E201", "E315", "E709"],
        on: |l| l.contains(".try_send("),
        text: "habit.try_send_returns_no",
    },
    Habit {
        ext: "yn",
        lang: "python",
        codes: &["E017"],
        on: |l| l.trim_start().starts_with("par for "),
        text: "habit.par_for_takes_binding",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E315"],
        on: |_| true,
        text: "habit.python_raises_callee_error_2",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["W823"],
        on: |_| true,
        text: "habit.python_annotates_locals_yan",
    },
    Habit {
        ext: "yn",
        lang: "python",
        codes: &["E100"],
        on: |l| l.trim_end().ends_with(':'),
        text: "habit.python_block_colon_yan",
    },
    // Python names an agent reaches for on a first draft (R567, #3201).
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E200", "E203"],
        on: |l| names_module(l, "heapq") || calls_method(l, &["heapify", "heappush", "heappop"]),
        text: "habit.python_heapq",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E200"],
        on: |l| names_module(l, "re"),
        text: "habit.python_re_module",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E203"],
        on: |l| calls_method(l, &["round"]),
        text: "habit.python_round_function",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E203"],
        on: |l| calls_method(l, &["isdecimal", "isnumeric"]),
        text: "habit.python_isdecimal",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E203"],
        on: |l| calls_method(l, &["to_string", "to_str", "__str__"]),
        text: "habit.python_str_of_value",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E203"],
        on: |l| calls_method(l, &["to_byte", "to_ord", "ord"]),
        text: "habit.python_ord",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E203"],
        on: |l| calls_method(l, &["parse_int", "parse_float"]),
        text: "habit.parse_is_a_str_method",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E203"],
        on: |l| calls_method(l, &["join"]),
        text: "habit.python_join_on_separator",
    },
    Habit {
        ext: "yn",
        lang: "javascript",
        codes: &["E203"],
        on: |l| l.contains(".push("),
        text: "habit.javascript_xs_push_v",
    },
    Habit {
        ext: "yag",
        lang: "javascript",
        codes: &["E203"],
        on: |l| l.contains(".push("),
        text: "habit.javascript_xs_push_v_2",
    },
    Habit {
        ext: "yn",
        lang: "rust",
        codes: &["E017"],
        on: |l| {
            let l = l.trim();
            l.ends_with('?') && !l.contains('(')
        },
        text: "habit.applies_to_call_write",
    },
    Habit {
        ext: "yn",
        lang: "typescript",
        codes: &["E100"],
        on: |l| l.contains("=>"),
        text: "habit.typescript_arrow_function_yan",
    },
    Habit {
        ext: "yn",
        lang: "typescript",
        codes: &["W854"],
        on: |_| true,
        text: "habit.typescript_template_literal_yan",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E200", "E201"],
        on: |l| {
            let l = l.replace("ctypes.c_", "");
            sized_call(&l, "uint") || sized_call(&l, "u")
        },
        text: "habit.there_is_no_uint8",
    },
    Habit {
        ext: "yn",
        lang: "typescript",
        codes: &["E200", "E201"],
        on: |l| sized_call(l, "u"),
        text: "habit.there_is_no_u8",
    },
    Habit {
        ext: "yn",
        lang: "typescript",
        codes: &["E203"],
        on: |l| l.contains(".to_int(") || l.contains(".to_u8("),
        text: "habit.sized_integer_has_no",
    },
    Habit {
        ext: "yag",
        lang: "python",
        codes: &["E201"],
        on: |l| sized_name(l, "uint") || bit_op(l),
        text: "habit.sized_integer_uint8_int32",
    },
    Habit {
        ext: "yn",
        lang: "typescript",
        codes: &["E201"],
        on: |l| sized_name(l, "u") || bit_op(l),
        text: "habit.sized_integer_u8_i32",
    },
    Habit {
        ext: "yn",
        lang: "typescript",
        codes: &["E403"],
        on: |_| true,
        text: "habit.typescript_let_for_variable",
    },
];

/// Adds the habit child to each diagnostic whose code and source line match a habit. `src` is
/// the text of the diagnostics' file.
pub fn annotate(src: &str, diags: &mut [Diagnostic]) {
    let lines: Vec<&str> = src.lines().collect();
    for d in diags {
        let ext = d.file.rsplit('.').next().unwrap_or("");
        let Some(line) = lines.get((d.span.line as usize).wrapping_sub(1)) else {
            continue;
        };
        let probe = method_at(line, d);
        let text = probe.as_deref().unwrap_or(line);
        let found = TABLE.iter().find(|h| {
            h.ext == ext
                && (h.codes.is_empty() || h.codes.contains(&d.code.as_str()))
                && (h.on)(text)
        });
        if let Some(h) = found
            && !d.children.iter().any(|c| c.kind == "habit")
        {
            d.push_child(Child {
                kind: "habit".into(),
                lang: Some(h.lang.into()),
                text: crate::message(h.text, &[]),
            });
        }
    }
}

/// The call `.m(` that an E203 names at its span, so only the method it is about picks a habit
/// on a line that calls several (#3408).
fn method_at(line: &str, d: &Diagnostic) -> Option<String> {
    if d.code != "E203" || d.span.end_line != d.span.line {
        return None;
    }
    // Columns count bytes, and the lexer lets whitespace stand between the dot and the name.
    let start = (d.span.col as usize).checked_sub(1)?;
    let end = (d.span.end_col as usize).checked_sub(1)?;
    let name = line.get(start..end).filter(|n| !n.is_empty())?;
    line.get(..start)?
        .trim_end()
        .ends_with('.')
        .then(|| format!(".{name}("))
}

#[cfg(test)]
mod selftest {
    use super::*;
    use crate::Span;

    fn diag(code: &str, file: &str, line: u32) -> Diagnostic {
        let at = Span {
            line,
            col: 1,
            end_line: line,
            end_col: 2,
        };
        Diagnostic::error(code, file, at, "", "m")
    }

    #[test]
    fn ex_failure_forms_get_the_fix() {
        let src = "    ex f(0) fail E\n    ex f(0) fails E\n    ex f(0) == fail E\n";
        let mut ds = vec![
            diag("E100", "a.yag", 1),
            diag("E100", "a.yag", 2),
            diag("E100", "a.yag", 3),
        ];
        annotate(src, &mut ds);
        assert!(ds[0].children[0].text.contains("ex f(x) == fail E"));
        assert!(ds[1].children[0].text.contains("ex f(x) == fail E"));
        assert!(ds[2].children.is_empty());
    }

    #[test]
    fn remaining_yag_hints() {
        let src = "    c = s[0]\n    c = s[1:2]\n    x = x + 1\n    n = f(a)\n    y: int = 1\n";
        let mut ds = vec![
            diag("E504", "a.yag", 1),
            diag("E504", "a.yag", 2),
            diag("E403", "a.yag", 3),
            diag("E315", "a.yag", 4),
            diag("W823", "a.yag", 5),
        ];
        annotate(src, &mut ds);
        let t = |i: usize| ds[i].children[0].text.as_str();
        assert!(t(0).contains("char_at"));
        assert!(t(1).contains("cs[a:b]"));
        assert!(t(2).contains("var x: T"));
        assert!(t(3).contains("f(x)?"));
        assert!(t(4).contains("xs: list[int]"));
    }

    #[test]
    fn benchmark_gap_hints() {
        let src = "  with fs = fs.sub(\"n\"):\n  o.push(x)\n  ys?\n";
        let mut ds = vec![
            diag("E100", "a.yn", 1),
            diag("E203", "a.yn", 2),
            diag("E017", "a.yn", 3),
        ];
        annotate(src, &mut ds);
        let t = |i: usize| ds[i].children[0].text.as_str();
        assert!(t(0).contains("no trailing `:`"));
        assert!(t(1).contains("append"));
        assert!(t(2).contains("check(x)?"));
    }

    #[test]
    fn r567_hard_gap_hints() {
        let src = "    ex f(1) == 2\n    return [check(x) for x in xs]\n    if tx.try_send(x)\n  par for x in xs:\n";
        let mut ds = vec![
            diag("E301", "a.yag", 1),
            diag("E315", "a.yag", 2),
            diag("E201", "a.yn", 3),
            diag("E017", "a.yn", 4),
        ];
        annotate(src, &mut ds);
        let t = |i: usize| ds[i].children[0].text.as_str();
        assert!(t(0).contains("binds no capability"));
        assert!(t(1).contains("[f(x)? for x in xs]"));
        assert!(t(2).contains("try_send"));
        assert!(t(3).contains("let ys = par for"));
    }

    #[test]
    fn a_union_type_is_not_a_bit_operator() {
        // #3895: an E201 on a line with a union type gets no sized-integer note.
        for l in [
            "    r: Result[int, A | B] = f()",
            "    x: int | None = g()",
            "    x : int | None = g()",
            "    r = f[int | None](x)",
            "  let x: number | null = g()",
            "def f(x: int | None) -> A | B:",
        ] {
            for file in ["a.yag", "a.yn"] {
                let mut ds = vec![diag("E201", file, 1)];
                annotate(l, &mut ds);
                assert!(ds[0].children.is_empty(), "{l} {file}");
            }
        }
        for l in [
            "    return n | parity",
            "    m: uint8 = a | b",
            "  let m: u32 = a | b",
            "    else: return a | b",
            "    return [a | b]",
        ] {
            let mut ds = vec![diag("E201", "a.yag", 1)];
            annotate(l, &mut ds);
            assert!(!ds[0].children.is_empty(), "{l}");
        }
    }

    #[test]
    fn sized_integer_hints() {
        let src = "    r = uint8(x)\n  let r = u8(x)\n  x.to_int()\n    return n & parity\n  let m: u32 = a + b\n";
        let mut ds = vec![
            diag("E200", "a.yag", 1),
            diag("E200", "a.yn", 2),
            diag("E203", "a.yn", 3),
            diag("E201", "a.yag", 4),
            diag("E201", "a.yn", 5),
        ];
        annotate(src, &mut ds);
        let t = |i: usize| ds[i].children[0].text.as_str();
        assert!(t(0).contains("checked_as[uint8]"));
        assert!(t(0).contains("wrap_as[uint8]"));
        assert!(t(1).contains("x as u8"));
        assert!(t(2).contains("int(b)"));
        assert!(t(3).contains("widen it with `int(x)`"));
        assert!(t(4).contains("wrap_as[u8]"));
        for l in ["r = u8(x)", "r = np.uint8(x)", "r = ctypes.c_uint8(x)"] {
            let mut ds = vec![diag("E200", "a.yag", 1)];
            annotate(l, &mut ds);
            assert!(ds[0].children[0].text.contains("checked_as[uint8]"), "{l}");
        }
        assert!(!sized_call("print_u8(x)", "u"));
        assert!(!sized_name("let uint = 8", "uint"));
    }

    #[test]
    fn python_names_from_first_drafts_name_the_yan_form() {
        // #3201: the E203 and E200 names of the R567 first drafts.
        let cases = [
            (
                "E203",
                "    return int(w.round())",
                "habit.python_round_function",
            ),
            ("E203", "    if s.isdecimal():", "habit.python_isdecimal"),
            (
                "E203",
                "    s = total.to_str()",
                "habit.python_str_of_value",
            ),
            (
                "E203",
                "    for ch in n.to_string().chars():",
                "habit.python_str_of_value",
            ),
            ("E203", "    total += ch.to_byte()", "habit.python_ord"),
            (
                "E203",
                "    n = m.parse_int() else -1",
                "habit.parse_is_a_str_method",
            ),
            (
                "E203",
                "    out.append(cs.join(\"\"))",
                "habit.python_join_on_separator",
            ),
            ("E203", "    heap.heapify()", "habit.python_heapq"),
            ("E200", "    heapq.heapify(h)", "habit.python_heapq"),
            ("E200", "    m = re.search(p, s)", "habit.python_re_module"),
        ];
        for (code, line, text) in cases {
            let mut ds = vec![diag(code, "a.yag", 1)];
            annotate(line, &mut ds);
            assert_eq!(ds[0].children.len(), 1, "{line}");
            assert_eq!(ds[0].children[0].text, crate::message(text, &[]), "{line}");
        }
        // A module name inside another name or after a dot is not the module.
        for line in ["    x = score.y", "    x = a.re.b", "    pre_x = 1"] {
            let mut ds = vec![diag("E200", "a.yag", 1)];
            annotate(line, &mut ds);
            assert!(ds[0].children.is_empty(), "{line}");
        }
    }

    #[test]
    fn an_e203_habit_matches_the_method_at_its_span() {
        // #3408: the `join` error on a line that also calls `to_str` gets the `join` note, also
        // after multibyte text (columns count bytes) and with a space after the dot.
        let want = crate::message("habit.python_join_on_separator", &[]);
        for body in [
            "c.to_str() + parts.join(\"\")",
            "\"\u{e9}\" + c.to_str() + parts.join(\"\")",
            "c.to_str() + parts. join(\"\")",
        ] {
            let line = format!("    return {body}");
            let col = line.find("join").unwrap() as u32 + 1;
            let src = format!("def f(c: char, parts: list[str]) -> str:\n{line}\n");
            let at = Span {
                line: 2,
                col,
                end_line: 2,
                end_col: col + 4,
            };
            let mut ds = vec![Diagnostic::error("E203", "a.yag", at, "", "m")];
            annotate(&src, &mut ds);
            assert_eq!(ds[0].children[0].text, want, "{body}");
        }
    }

    #[test]
    fn habits_match_code_surface_and_line() {
        let src = "def f():\n    try:\n        pass\n";
        let mut ds = vec![
            diag("E120", "a.yag", 2),
            diag("E120", "a.yn", 2),
            diag("E201", "a.yag", 2),
        ];
        annotate(src, &mut ds);
        assert_eq!(ds[0].children[0].lang.as_deref(), Some("python"));
        assert!(ds[1].children.is_empty() && ds[2].children.is_empty());
        let v = serde_json::to_value(&ds[0]).unwrap();
        assert_eq!(v["children"][0]["kind"], "habit");
        // R290: `notes` keeps the child's text; the line form leaves the child out, and prose
        // shows it once.
        let text = v["children"][0]["text"].as_str().unwrap();
        assert_eq!(v["notes"][0].as_str(), Some(text));
        assert!(!ds[0].render_line(None).contains("Python"));
        assert_eq!(ds[0].render_prose(src).matches("Python `try`").count(), 1);
        assert!(
            serde_json::to_value(&ds[2])
                .unwrap()
                .get("children")
                .is_none()
        );
    }
}
