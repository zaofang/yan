//! `yan test --ub` (6.7): each selected test runs in the checked interpreter, the abstract-byte
//! machine that `yan run --ub` runs `main` on, as the entry of its module. One engine serves both
//! commands; nothing here checks memory itself.
//!
//! The machine's entry is the module's `main` (22.4), so a test becomes the entry by taking that
//! name in a copy of its module, with the module's own `main`, if any, left out.

use yan_core::ast::{self as y, ItemKind};
use yan_interp::Stop;

/// What one test's run on the checked interpreter came to.
pub(crate) struct Ran {
    /// As the interpreter's runner reports it: `Ok(true)` when the test returned, `Ok(false)`
    /// when it returned a failure, or its panic.
    pub result: Result<bool, Stop>,
    /// A UB report (6.7 item and message), which fails the test whatever `result` says.
    pub ub: Option<(u8, String)>,
    /// What the test printed.
    pub output: String,
    /// Allocations still live when the test returned (the 6.9 leak report, R1098): size and the
    /// function that made each one.
    pub leaks: Vec<(usize, String)>,
}

/// The capabilities a test may hold under `--ub`: those whose handler in the test handler set
/// (7.3) the checked interpreter binds as the interpreter does, or that have no handler. `io`
/// writes to the test's captured output there too; `fault` is `never` in both; `nondet` and
/// `shield` are markers; `rand`, `time`, `env`, `proc`, `fs` and `log` are bound to their test
/// handlers around the test's body ([`TEST_HANDLERS`]). The test handler set binds no `net` (a
/// test binds `mem_net()` itself, R792), and every other capability has a test handler the
/// checked interpreter does not bind, so a test using one is refused rather than run against the
/// live handler (law 13).
const UB_CAPS: [&str; 10] = [
    "io", "fault", "nondet", "shield", "rand", "time", "env", "proc", "fs", "log",
];

/// The test handlers of 7.3, as the interpreter binds them for a test: the Core statements that
/// build each into `_yan_<cap>_h`. `rand = seeded(0)` (ChaCha8), `time = virtual` at
/// 2000-01-01T00:00Z, `env = fake_env()` with no arguments or variables in UTC,
/// `proc = fake_proc()` with no outputs, `fs = fake_fs({})`, the empty in-memory file system,
/// and `log = log_stdout(DebugLevel())`, whose events the test's output holds (R1488, R1489,
/// R1490, R1493, R1494).
const TEST_HANDLERS: [(&str, &str); 6] = [
    (
        "rand",
        "let _yan_rand_h: Rand = std.test.seeded(let 0, let ChaCha8, let 0)",
    ),
    (
        "time",
        "let _yan_time_t: Instant = std.time.instant.from_unix_seconds(let 946684800)\n    \
         let _yan_time_h: Time = std.test.virtual(let _yan_time_t)",
    ),
    (
        "env",
        "var _yan_env_a: List[Str] = std.list.new[Str]()\n    \
         var _yan_env_v: Map[Str, Str] = std.dict.new[Str, Str]()\n    \
         let _yan_env_z: TimeZone = std.time.zone.utc()\n    \
         let _yan_env_h: Env = std.test.fake_env(let _yan_env_a, let _yan_env_v, let _yan_env_z)",
    ),
    (
        "proc",
        "var _yan_proc_o: Map[Str, Output] = std.dict.new[Str, Output]()\n    \
         let _yan_proc_h: Proc = std.test.fake_proc(let _yan_proc_o)",
    ),
    (
        "fs",
        "var _yan_fs_f: Map[Str, Str] = std.dict.new[Str, Str]()\n    \
         var _yan_fs_o: Map[OsStr, Str] = std.dict.new[OsStr, Str]()\n    \
         let _yan_fs_h: Fs = std.test.fake_fs(sink _yan_fs_f, sink _yan_fs_o)",
    ),
    (
        "log",
        "let _yan_log_h: Log = std.test.log_stdout(let DebugLevel)",
    ),
];

/// Why a test did not run on the checked interpreter.
#[derive(Debug)]
pub(crate) enum Refused {
    /// A construct the checked interpreter cannot run yet: the test's E017 record (law 13).
    Unsupported(String),
    /// A diagnostic from optimizing the test's module, reported as it is.
    Diag(Box<yan_diag::Diagnostic>),
    /// The machine itself failed: a tool failure, never a verdict.
    Fault(String),
}

/// Run test function `fname` of `m` (the checked module, before drop elaboration) on the checked
/// interpreter, its run seeded with `seed` (R1104). `file` names the module in messages. A test
/// the machine cannot run is refused, never given a verdict (8.3, law 13).
pub(crate) fn run(m: &y::Module, fname: &str, file: &str, seed: u64) -> Result<Ran, Refused> {
    let entry = entry_module(m, fname)?;
    let module = yan_opt::optimize(file, &entry).map_err(|e| match e {
        yan_opt::Error::Diag(d) => Refused::Diag(d),
        yan_opt::Error::Unsupported(w) => Refused::Unsupported(format!("{w} under `--ub`")),
    })?;
    let program = yan_mir::lower_located(&module, &entry, Default::default())
        .map(|(p, _)| p)
        .map_err(|r| {
            Refused::Unsupported(match r.item {
                Some(item) if item != "main" => format!("{} in `{item}` under `--ub`", r.what),
                _ => format!("{} under `--ub`", r.what),
            })
        })?;
    let (result, out) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, || yan_machine::run_captured(&program, true, seed))
            .expect("a thread starts")
            .join()
            .expect("the machine does not panic")
    });
    let output = String::from_utf8_lossy(&out).into_owned();
    let panic = |kind: String, message: String| {
        Err(Stop::Panic(Box::new(yan_interp::Panic {
            kind,
            message,
            trace: Vec::new(),
            fields: Vec::new(),
        })))
    };
    let (result, ub, leaks) = match result {
        Ok(leaks) => (
            Ok(true),
            None,
            leaks
                .into_iter()
                // The test took `main`'s name to be the entry; its allocations are its own.
                .map(|l| {
                    (
                        l.size,
                        if l.site == "main" {
                            fname.to_owned()
                        } else {
                            l.site
                        },
                    )
                })
                .collect(),
        ),
        Err(yan_machine::Stop::Panic { kind, message }) => {
            (panic(kind.to_owned(), message), None, Vec::new())
        }
        Err(yan_machine::Stop::Fail(..)) => (Ok(false), None, Vec::new()),
        Err(yan_machine::Stop::Ub(item, what)) => (Ok(true), Some((item, what)), Vec::new()),
        Err(yan_machine::Stop::Unsupported(what)) => {
            return Err(Refused::Unsupported(format!("{what} under `--ub`")));
        }
        Err(yan_machine::Stop::Fault(what)) => {
            return Err(Refused::Fault(format!("machine fault: {what}")));
        }
    };
    Ok(Ran {
        result,
        ub,
        output,
        leaks,
    })
}

/// A copy of `m` whose `main` is test function `fname`, or why that test cannot run under
/// `--ub`: it is a property test, whose generators run on the interpreter, or it uses a
/// capability outside [`UB_CAPS`].
fn entry_module(m: &y::Module, fname: &str) -> Result<y::Module, Refused> {
    let mut m = m.clone();
    m.items
        .retain(|it| !matches!(&it.kind, ItemKind::Fn(d) if d.path == ["main"] && fname != "main"));
    let def = m
        .items
        .iter_mut()
        .find_map(|it| match &mut it.kind {
            ItemKind::Fn(d) if d.path.join(".") == fname => Some(d),
            _ => None,
        })
        .ok_or_else(|| Refused::Fault(format!("no function `{fname}` to test")))?;
    if def
        .params
        .iter()
        .any(|p| matches!(p, y::Param::Value { .. }))
    {
        return Err(Refused::Unsupported(
            "a property test under `--ub` (its generators run on the interpreter)".into(),
        ));
    }
    if let Some(cap) = def.params.iter().find_map(|p| match p {
        y::Param::Cap { ty, .. }
            if !matches!(ty.path.as_slice(), [cap] if UB_CAPS.iter().any(|name| yan_core::facts::capability_type(name) == *cap)) =>
        {
            Some(yan_core::facts::capability_binding(&ty.path.join(".")))
        }
        _ => None,
    }) {
        return Err(Refused::Unsupported(format!(
            "`uses {cap}` in a test under `--ub` (its test handler, 7.3, is not the checked \
             interpreter's; a test there uses only `io`, `fault`, `nondet`, `shield`, `rand`, `time`, `env`, `proc`, `fs` and `log`)"
        )));
    }
    for (cap, setup) in TEST_HANDLERS {
        let Some(at) = def.params.iter().position(|p| {
            matches!(p, y::Param::Cap { ty, .. } if ty.path.as_slice() == [yan_core::facts::capability_type(cap)])
        }) else {
            continue;
        };
        let y::Param::Cap { name, .. } = def.params.remove(at) else {
            unreachable!("found as a capability parameter")
        };
        if name != cap {
            return Err(Refused::Unsupported(format!(
                "`uses {cap} as {name}` in a test under `--ub` (the test handler binds `{cap}` by \
                 its own name)"
            )));
        }
        let src = format!(
            "module ub_handler\n\nfn w() -> Unit {{\n    {setup}\n    with {cap} = _yan_{cap}_h {{\n    }}\n    ret ()\n}}\n"
        );
        let (Some(w), _) = yan_core::parse("ub_handler", &src) else {
            unreachable!("the test handler wrapper of `{cap}` parses")
        };
        let mut stmts = match w.items.into_iter().next().map(|it| it.kind) {
            Some(ItemKind::Fn(w)) => w.body.expect("a body").into_stmts(),
            _ => unreachable!("the wrapper is one function"),
        };
        let with = stmts.len() - 2;
        if let y::StmtKind::With { body, .. } = &mut stmts[with].kind {
            let mut inner = def.body.take().expect("a test has a body");
            // The test's closing `ret ()` would leave the function from inside the `with`, past
            // the end of the handler's scope; the wrapper's own `ret ()` follows the `with`.
            if matches!(
                inner.stmts.last().map(|s| &s.kind),
                Some(y::StmtKind::Ret(y::Atom::Lit(y::Literal::Unit, _)))
            ) {
                inner.stmts.pop();
            }
            *body = inner;
        }
        def.body = Some(y::Block { stmts });
    }
    def.path = vec!["main".to_owned()];
    Ok(m)
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use crate::test::{Report, Verdict, run_ub};

    /// A directory holding `files`; a module under `ub/` may use raw memory (conformance
    /// assumption A9).
    fn package(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("yan-ubtest-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (path, text) in files {
            let p = dir.join(path);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(p, text).unwrap();
        }
        dir
    }

    fn verdict<'r>(r: &'r Report, id: &str) -> &'r Verdict {
        &r.tests.iter().find(|t| t.id == id).expect(id).verdict
    }

    const DEAD: &str = "make() -> Ptr[int] =\n  let xs = [1]\n  xs.as_ptr()\n\n\
                        test_clean() =\n  let xs = [1, 2, 3]\n  assert xs[1] == 2\n\n\
                        -- safety: none; the read is of a freed block on purpose\n\
                        test_dead() =\n  let p = make()\n  unsafe\n    assert p.read() == 1\n";

    #[test]
    fn checked_tests_admit_io_by_type_under_an_alias() {
        let src = "def test_alias() uses io as output:\n    pass\n";
        let dir = package("io-alias", &[("m.yag", src)]);
        let report = run_ub(&dir, None, false, None).unwrap();
        assert!(report.diags.is_empty(), "{:?}", report.diags);
        assert_eq!(report.tests[0].verdict, Verdict::Pass);
    }

    #[test]
    fn a_ub_fails_its_test_with_the_item_and_the_other_tests_still_run() {
        let dir = package("dead", &[("ub/m.yn", DEAD)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        assert_eq!(verdict(&r, "ub.m.test_clean"), &Verdict::Pass);
        let Verdict::Fail(why) = verdict(&r, "ub.m.test_dead") else {
            panic!("ub.m.test_dead passed");
        };
        assert!(why.starts_with("ub(2): "), "{why}");
        let t = r.tests.iter().find(|t| t.id == "ub.m.test_dead").unwrap();
        assert_eq!(
            t.repro.as_deref(),
            Some("yan test --ub --only ub.m.test_dead")
        );
        assert!(!t.cached && t.hash.starts_with("blake3:"));
    }

    #[test]
    fn a_leak_is_a_w862_warning_on_the_test_and_not_a_failure() {
        let src = "type Link = { rx: Receiver[Link], s: str }\n\n\
                   test_leak() fail Cancelled uses nondet =\n  \
                   let (tx, rx) = Channel[Link](1)\n  \
                   var t = tx\n  \
                   t.send(Link(rx, \"abc\".upper()))?\n";
        let dir = package("leak", &[("m.yn", src)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        assert_eq!(verdict(&r, "m.test_leak"), &Verdict::Pass);
        let [d] = r.diags.as_slice() else {
            panic!("{:?}", r.diags);
        };
        assert_eq!(d.code, "W862");
        assert_eq!(d.severity, yan_diag::Severity::Warning);
        assert_eq!(d.item, "m.test_leak");
        assert_eq!(
            d.message,
            "leak: 3 bytes allocated in `test_leak` live when the test returned"
        );
    }

    #[test]
    fn a_test_prints_into_its_own_output_and_the_module_main_is_left_out() {
        let src = "def main():\n    assert 1 == 2\n\n\
                   def test_hello() uses io:\n    print(\"hello\")\n";
        let dir = package("hello", &[("m.yag", src)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        let t = &r.tests[0];
        assert_eq!(t.verdict, Verdict::Pass);
        assert_eq!(t.output, "hello\n");
    }

    #[test]
    fn a_property_test_or_a_test_handler_capability_is_an_e017_and_not_run() {
        let src = "def test_p(x: int):\n    assert x == x\n\n\
                   def test_f() uses net:\n    pass\n\n\
                   def test_ok():\n    assert 1 + 1 == 2\n";
        let dir = package("refused", &[("m.yag", src)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        let ids: Vec<&str> = r.tests.iter().map(|t| t.id.as_str()).collect();
        assert_eq!(ids, ["m.test_ok"]);
        let got: Vec<(&str, &str, u32)> = r
            .diags
            .iter()
            .map(|d| (d.code.as_str(), d.item.as_str(), d.span.line))
            .collect();
        assert_eq!(got, [("E017", "m.test_p", 1), ("E017", "m.test_f", 4)]);
        assert!(
            r.diags[0]
                .message
                .starts_with("a property test under `--ub`")
        );
        assert!(
            r.diags[1]
                .message
                .starts_with("`uses net` in a test under `--ub`")
        );
    }

    #[test]
    fn fs_and_log_run_under_their_test_handlers_as_on_the_interpreter() {
        let src = "def test_fs() uses fs:\n    \
                   assert (fs.read(\"a\") else e -> e.reason) == \"not found\"\n\n\
                   def test_log() uses log:\n    log.debug(\"hi\", k=\"v\")\n";
        let dir = package("fs-log", &[("m.yag", src)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        assert!(r.diags.is_empty(), "{:?}", r.diags);
        assert_eq!(verdict(&r, "m.test_fs"), &Verdict::Pass);
        assert_eq!(verdict(&r, "m.test_log"), &Verdict::Pass);
        let t = r.tests.iter().find(|t| t.id == "m.test_log").unwrap();
        assert_eq!(t.output, "level=debug msg=hi k=v\n");
    }

    #[test]
    fn a_failing_assert_reads_as_it_does_in_a_plain_run() {
        // The machine's `assert` panic names the line and both sides (R885, R1492), so a failing
        // assert under `--ub` reads `assert failed at file:line: ...` as `yan test` words it, in
        // a helper as in the test itself (#2890 item 6). No side is text: whether text shows as
        // an excerpt follows the process-wide local debug mode, which tests running alongside
        // this one set and reset.
        let src = "helper(n: int) =\n  assert n < 0\n\n\
                   test_helper() =\n  helper(5)\n\n\
                   test_list() =\n  let xs = [1, 2]\n  assert xs == [1, 3]\n\n\
                   test_float() =\n  let f = 1.5\n  assert f > 2.0\n\n\
                   test_plain() =\n  assert False\n";
        let dir = package("assert-sides", &[("m.yn", src)]);
        let plain = crate::test::run(&dir, None, false, None, None).unwrap();
        let ub = run_ub(&dir, None, false, None).unwrap();
        let verdicts = |r: &Report| -> Vec<(String, Verdict)> {
            r.tests
                .iter()
                .map(|t| (t.id.clone(), t.verdict.clone()))
                .collect()
        };
        assert_eq!(verdicts(&ub), verdicts(&plain));
        assert_eq!(ub.tests.len(), 4);
        assert_eq!(
            verdict(&ub, "m.test_helper"),
            &Verdict::Fail("assert failed at m.yn:2: `n < 0`; left is 5, right is 0".into())
        );
        assert_eq!(
            verdict(&ub, "m.test_list"),
            &Verdict::Fail(
                "assert failed at m.yn:9: `xs == [1, 3]`; left is List[i64], right is List[i64]"
                    .into()
            )
        );
    }

    #[test]
    fn only_selects_the_tests_that_run() {
        let dir = package("only", &[("ub/m.yn", DEAD)]);
        let r = run_ub(&dir, Some("ub.m.test_clean"), false, None).unwrap();
        let ids: Vec<&str> = r.tests.iter().map(|t| t.id.as_str()).collect();
        assert_eq!(ids, ["ub.m.test_clean"]);
        assert!(Path::new(&dir).join("ub/m.yn").is_file());
    }
}
