//! `yan test --ub` (6.7): each selected test runs in the checked interpreter, the abstract-byte
//! machine that `yan run --ub` runs `main` on, as the entry of its module. One engine serves both
//! commands; nothing here checks memory itself.
//!
//! The machine's entry is the module's `main` (22.4), so a test becomes the entry by taking that
//! name in a copy of its module, with the module's own `main`, if any, left out. The copy is
//! lowered as a test (`yan_mir::lower_test`), so each `note` writes its value to the test's
//! output, in order with what it prints and its `log` events, as on the interpreter (#4099).
//!
//! A property test (R301) keeps its name, and a generated `main` draws each value argument with
//! its derived generator (`yan_core::arbitrary`) and calls it, lowered once with `prop_choice`, `target` and
//! `assume` bound to the case (`yan_mir::lower_property_case`). Each case is one run of that
//! program, its choices read from the case's [`yan_interp::Drawing`]; the case, target and shrink
//! loops are the interpreter's own ([`yan_interp::run_prop`]), over the machine (#4092).

use std::rc::Rc;

use crate::own_main;
use yan_core::ast::{self as y, ItemKind};
use yan_interp::Stop;

/// What one test's run on the checked interpreter came to.
pub(crate) struct Ran {
    /// As the interpreter's runner reports it: `Ok(true)` when the test returned, `Ok(false)`
    /// when it returned a failure, or its panic.
    pub result: Result<bool, Stop>,
    /// A UB report (6.7 item and message), which fails the test whatever `result` says.
    pub ub: Option<(u8, String)>,
    /// What the process of a test in native code did where it gave no verdict: it ended with a
    /// signal or an exit of its own, say.
    pub died: Option<String>,
    /// What the test printed.
    pub output: String,
    /// Allocations still live when the test returned (the 6.9 leak report, R1098): size and the
    /// function that made each one. For a property test, those of the case reported.
    pub leaks: Vec<(usize, String)>,
    /// A property test's failing case: `name = value` for each value argument, shrunk.
    pub counterexample: Option<String>,
    /// A property test's case budget, when its `Ok(false)` says it gave up on discards (R301).
    pub gave_up: Option<u32>,
}

/// How a property test's cases are chosen, as `yan test` chooses them (R301): the generator
/// seed, the case budget and the saved choice sequences replayed first.
pub(crate) struct Cases<'a> {
    pub seed: u64,
    pub budget: u32,
    pub replay: &'a [Vec<u64>],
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
/// R1490, R1493, R1494). `{epoch}` is the test clock's start, [`yan_rt::civil::TEST_EPOCH_NS`].
/// A test that does not name `time` runs on a fresh such clock all the same ([`Prepared::clock`]).
const TEST_HANDLERS: [(&str, &str); 6] = [
    (
        "rand",
        "let _yan_rand_h: Rand = std.test.seeded(let 0, let ChaCha8, let 0)",
    ),
    (
        "time",
        "let _yan_time_t: Instant = std.time.instant.from_unix_seconds(let {epoch})\n    \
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
/// interpreter, its run seeded with `seed` (R1104). `file` names the module in messages. A
/// property test runs its cases as `cases` chooses them, each under `seed`. The run, all cases
/// together for a property test, spends `limits` as the interpreter's run of the test does
/// (R309). A test the machine cannot run is refused, never given a verdict (8.3, law 13).
pub(crate) fn run(
    m: &y::Module,
    fname: &str,
    file: &str,
    seed: u64,
    cases: Option<Cases>,
    limits: yan_interp::Limits,
) -> Result<Ran, Refused> {
    let Prepared {
        program,
        missing,
        test,
        clock,
    } = prepare(m, fname, file, cases.is_some())?;
    let ran = on_machine(|| match cases {
        None => {
            let mut limits = limits;
            if clock {
                yan_rt::civil::test_clock();
            }
            let (end, out) = yan_machine::run_captured(&program, true, seed, &mut limits);
            Machined {
                end,
                out,
                prop: None,
                fault: None,
            }
        }
        Some(c) => {
            let Some(test) = test else {
                unreachable!("a property test is prepared with its function")
            };
            let mut engine = Engine::new(&program, test, missing.into(), (m, fname), seed, limits);
            engine.clock = clock;
            let mut out = Vec::new();
            let p = yan_interp::run_prop(&mut engine, &mut out, c.seed, c.budget, c.replay);
            Machined {
                end: Ok(std::mem::take(&mut engine.leaks)),
                out,
                prop: Some((p, c.budget)),
                fault: engine.fault,
            }
        }
    });
    if let Some(what) = ran.fault {
        return Err(Refused::Fault(format!("machine fault: {what}")));
    }
    let output = String::from_utf8_lossy(&ran.out).into_owned();
    let leaks = |l: Vec<yan_machine::Leak>| leaks(fname, l);
    if let Some((p, budget)) = ran.prop {
        let (ub, gave_up) = (p.ub.clone(), p.gave_up.then_some(budget));
        let (result, _, witness) = crate::test::property_result(p);
        if let Err(Stop::Unsupported(what)) = result {
            return Err(Refused::Unsupported(if what.ends_with("under `--ub`") {
                what
            } else {
                format!("{what} under `--ub`")
            }));
        }
        let leaks = match ran.end {
            Ok(l) => leaks(l),
            Err(_) => Vec::new(),
        };
        return Ok(Ran {
            result,
            ub,
            died: None,
            output,
            leaks,
            counterexample: witness,
            gave_up,
        });
    }
    let (result, ub, leaks) = match ran.end {
        Ok(l) => (Ok(true), None, leaks(l)),
        Err(yan_machine::Stop::Panic {
            kind,
            message,
            fields,
        }) => (Err(panic(kind, message, fields)), None, Vec::new()),
        // A test has no `abort` handler, so none halts.
        Err(yan_machine::Stop::Fail(..) | yan_machine::Stop::Halted(_)) => {
            (Ok(false), None, Vec::new())
        }
        Err(yan_machine::Stop::Ub(item, what)) => (Ok(true), Some((item, what)), Vec::new()),
        Err(yan_machine::Stop::Unsupported(what)) => {
            return Err(Refused::Unsupported(format!("{what} under `--ub`")));
        }
        Err(yan_machine::Stop::Fault(what)) => {
            return Err(Refused::Fault(format!("machine fault: {what}")));
        }
        Err(yan_machine::Stop::Discarded) => {
            return Err(Refused::Fault(
                "machine fault: a test that is not a property test discarded its case".into(),
            ));
        }
        // Past a budget: the interpreter's budget verdict (R309).
        Err(yan_machine::Stop::Limit(l)) => (Err(Stop::Limit(l)), None, Vec::new()),
    };
    Ok(Ran {
        result,
        ub,
        died: None,
        output,
        leaks,
        counterexample: None,
        gave_up: None,
    })
}

/// A test lowered for the machine: for a property test, the program whose `main` draws the
/// arguments and calls the test, the reasons of its missing generators, and the test's function.
pub(crate) struct Prepared {
    program: yan_mir::Program,
    missing: Vec<String>,
    test: Option<yan_mir::FuncId>,
    /// The test does not name `time`, so each run makes a fresh test clock of 7.3 first, outside
    /// the program, as the interpreter binds it for every test (R377, #4210): std's own timers
    /// read it, so a drain's grace advances it and never waits on the host (R1082), and its
    /// setup charges the test no steps, heap or coverage (R303, R309).
    clock: bool,
}

/// Lower test function `fname` of `m` for the machine, as a property test when `property`.
pub(crate) fn prepare(
    m: &y::Module,
    fname: &str,
    file: &str,
    property: bool,
) -> Result<Prepared, Refused> {
    let arb = match property {
        true => {
            let params = yan_core::arbitrary::params(test_item(m, fname)?);
            Some(
                yan_core::arbitrary::derive(m, &params)
                    .map_err(|e| Refused::Unsupported(format!("{e} under `--ub`")))?,
            )
        }
        false => None,
    };
    let clock = !test_def(m, fname)?.params.iter().any(|p| {
        matches!(p, y::Param::Cap { ty, .. } if ty.path.as_slice() == [yan_core::facts::capability_type("time")])
    });
    let entry = entry_module(m, fname, arb.as_ref())?;
    let module = yan_opt::optimize(file, &entry).map_err(|e| match e {
        yan_opt::Error::Diag(d) => Refused::Diag(d),
        yan_opt::Error::Unsupported(w) => Refused::Unsupported(format!("{w} under `--ub`")),
    })?;
    let lower = match arb {
        Some(_) => yan_mir::lower_property_case,
        None => yan_mir::lower_test,
    };
    let program = lower(&module, &entry, Default::default())
        .map(|(p, _)| p)
        .map_err(|r| match r.code {
            // An error of the program on every native build (E275, R772), as `yan_opt` reports
            // its own: the same diagnostic, not a construct the machine lacks.
            Some(code) => {
                let at = r.at.unwrap_or_default();
                // The test takes `main`'s place in the copy it runs in.
                let item = r.item.filter(|i| i != "main").map(own_main::name);
                let d = yan_diag::Diagnostic::error(code, file, at, "", r.what);
                Refused::Diag(Box::new(d.with_item(item.as_deref().unwrap_or(fname))))
            }
            None => Refused::Unsupported(match r.item {
                Some(item) if item != "main" => {
                    format!("{} in `{}` under `--ub`", r.what, own_main::name(item))
                }
                _ => format!("{} under `--ub`", r.what),
            }),
        })?;
    let missing: Vec<String> = arb.map(|a| a.missing).unwrap_or_default();
    // The test keeps its name in a property test's program; its run is what fuzzing covers.
    let test = match property {
        true => Some(
            program
                .funcs
                .iter()
                .position(|f| f.name == fname)
                .and_then(|i| yan_mir::FuncId::try_from(i).ok())
                .ok_or_else(|| {
                    Refused::Fault(format!("no function `{fname}` in the test's program"))
                })?,
        ),
        false => None,
    };
    Ok(Prepared {
        program,
        missing,
        test,
        clock,
    })
}

/// A shrunk failure of `yan test --fuzz NAME --ub` as the runner reports it, and the
/// allocations its reported case left live (6.9), as [`Ran::leaks`] has them.
pub(crate) type Found = (yan_interp::Prop, Vec<(usize, String)>);

/// One turn of `yan test --fuzz NAME --ub` (R303, #4093): up to `execs` more cases of the property
/// test `p` was prepared from (`fname` of `m`), fuzzed as [`yan_interp::fuzz_prop`] fuzzes on the
/// interpreter, each one run of the machine under `seed` steered by the coverage of the test's
/// own run; stops early at `until` once it has run one. The turn spends `limits` as the
/// interpreter's turn does (R309). The failure, shrunk, as the runner reports it, with the leaks
/// of its reported case, which the runner runs last as [`run`]'s does; `Err` is a machine fault,
/// a tool failure.
#[allow(clippy::too_many_arguments)]
pub(crate) fn fuzz(
    p: &Prepared,
    m: &y::Module,
    fname: &str,
    seed: u64,
    fuzz: &mut yan_interp::Fuzz,
    execs: u64,
    until: Option<std::time::Instant>,
    out: &mut Vec<u8>,
    limits: yan_interp::Limits,
) -> Result<Option<Found>, String> {
    let Some(test) = p.test else {
        return Err(format!("`{fname}` was not prepared as a property test"));
    };
    on_machine(|| {
        let missing = p.missing.clone().into();
        let mut engine = Engine::new(&p.program, test, missing, (m, fname), seed, limits);
        engine.clock = p.clock;
        let found = yan_interp::fuzz_on(&mut engine, out, fuzz, execs, until);
        match engine.fault {
            Some(what) => Err(format!("machine fault: {what}")),
            None => Ok(found.map(|f| (f, leaks(fname, engine.leaks)))),
        }
    })
}

/// The allocations left live by the case a passing property test reports, the simplest one
/// (R301), when fuzzing `p` under `--ub` found no failure: the leaks plain `--ub` reports for
/// that test (6.9, R1380), from a run under `seed` that spends `limits` (R309). The runner with
/// no case to run reports that case, as it does after a passing plain run's cases; `Err` is a
/// machine fault.
pub(crate) fn passing_leaks(
    p: &Prepared,
    m: &y::Module,
    fname: &str,
    seed: u64,
    limits: yan_interp::Limits,
) -> Result<Vec<(usize, String)>, String> {
    let Some(test) = p.test else {
        return Err(format!("`{fname}` was not prepared as a property test"));
    };
    on_machine(|| {
        let missing = p.missing.clone().into();
        let mut engine = Engine::new(&p.program, test, missing, (m, fname), seed, limits);
        engine.clock = p.clock;
        yan_interp::run_prop(&mut engine, &mut Vec::new(), 0, 0, &[]);
        match engine.fault {
            Some(what) => Err(format!("machine fault: {what}")),
            None => Ok(leaks(fname, engine.leaks)),
        }
    })
}

/// The W862 warning on test `id` (function `fname` of `shown`, at `at`) of each allocation still
/// live when the test returned (6.9, R1380), as [`Ran::leaks`] has them.
pub(crate) fn leak_warnings(
    leaks: &[(usize, String)],
    (shown, at): (&str, yan_diag::Span),
    (fname, id): (&str, &str),
) -> Vec<yan_diag::Diagnostic> {
    leaks
        .iter()
        .map(|(size, site)| {
            let mut d = yan_diag::Diagnostic::error(
                "W862",
                shown,
                at,
                fname,
                format!("leak: {size} bytes allocated in `{site}` live when the test returned"),
            )
            .with_item(id);
            d.severity = yan_diag::Severity::Warning;
            d
        })
        .collect()
}

/// The machine's leaks as a test's: the test took `main`'s name to be the entry, so what `main`
/// allocated, `fname` did.
fn leaks(fname: &str, leaks: Vec<yan_machine::Leak>) -> Vec<(usize, String)> {
    leaks
        .into_iter()
        .map(|l| match l.site == "main" {
            true => (l.size, fname.to_owned()),
            false => (l.size, own_main::name(l.site)),
        })
        .collect()
}

/// Run `f` on a thread of its own with the deep stack every run of the machine gets.
/// The thread runs in the caller's local debug mode (8.3), as the interpreter's test thread does.
fn on_machine<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    let debug_mode = yan_rt::panic_text::Mode::here();
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, || debug_mode.enter(f))
            .expect("a thread starts")
            .join()
            .expect("the machine does not panic")
    })
}

/// What one run on the machine came to: the end of `main`, what it printed, and for a property
/// test the runner's outcome with its case budget; `fault` is a machine fault in a case.
struct Machined {
    end: Result<Vec<yan_machine::Leak>, yan_machine::Stop>,
    out: Vec<u8>,
    prop: Option<(yan_interp::Prop, u32)>,
    fault: Option<String>,
}

/// The interpreter's panic for one the machine raised, with its operand fields (R796).
pub(crate) fn panic(
    kind: &str,
    message: String,
    fields: Vec<(String, yan_rt::abi::PanicOperand)>,
) -> Stop {
    Stop::Panic(Box::new(yan_interp::Panic {
        kind: kind.to_owned(),
        message,
        trace: Vec::new(),
        fields: (fields.into_iter())
            .map(|(n, v)| (n, yan_interp::Operand::from(v)))
            .collect(),
    }))
}

/// The checked machine as the engine of a property test's cases (#4092): each case is one run
/// of `program`, the test's entry with its arguments drawn first.
struct Engine<'a> {
    program: &'a yan_mir::Program,
    /// The test's function, whose run the case's budget meters as the interpreter's and a
    /// covered case records (R303).
    test: yan_mir::FuncId,
    /// What is left of the budget the cases spend together, as on the interpreter (R309).
    limits: yan_interp::Limits,
    /// The machine's seed, the same for every case (R1486), so a case is a function of its
    /// choices and shrinking reruns it exactly.
    seed: u64,
    missing: Rc<[String]>,
    /// The test's module and name, from which the reported case's arguments are shown.
    m: &'a y::Module,
    fname: &'a str,
    /// The allocations the last case left live.
    leaks: Vec<yan_machine::Leak>,
    /// A machine fault in a case: a tool failure, never a verdict.
    fault: Option<String>,
    /// The bound of each choice the last case drew.
    bounds: Vec<u64>,
    /// Each case makes a fresh test clock first ([`Prepared::clock`]), as each case's run on the
    /// interpreter binds one, so a case's timers do not depend on the cases before it.
    clock: bool,
}

impl<'a> Engine<'a> {
    fn new(
        program: &'a yan_mir::Program,
        test: yan_mir::FuncId,
        missing: Rc<[String]>,
        (m, fname): (&'a y::Module, &'a str),
        seed: u64,
        limits: yan_interp::Limits,
    ) -> Engine<'a> {
        Engine {
            program,
            test,
            limits,
            seed,
            missing,
            m,
            fname,
            leaks: Vec::new(),
            fault: None,
            bounds: Vec::new(),
            clock: false,
        }
    }
}

/// The host of one case: its drawing and highest `target` score.
struct Host {
    drawing: yan_interp::Drawing,
    score: Option<f64>,
}

impl yan_machine::Case for Host {
    fn choice(&mut self, kind: u64, bound: u64) -> Result<u64, yan_machine::Stop> {
        let c = self.drawing.choice(kind, bound).map_err(|e| match e {
            Stop::Unsupported(what) => yan_machine::Stop::Unsupported(what),
            e => yan_machine::Stop::Fault(format!("a choice stopped with {e:?}")),
        })?;
        // An overrun case is discarded unrun, as on the interpreter.
        if self.drawing.overrun() {
            return Err(yan_machine::Stop::Discarded);
        }
        Ok(c)
    }

    fn target(&mut self, score: f64) -> Result<(), yan_machine::Stop> {
        let s = yan_interp::target_score(self.score, score)
            .map_err(|m| yan_machine::Stop::panic_with("contract", m))?;
        self.score = Some(s);
        Ok(())
    }

    fn assume(&mut self, holds: bool) -> Result<(), yan_machine::Stop> {
        match holds {
            true => Ok(()),
            false => Err(yan_machine::Stop::Discarded),
        }
    }
}

impl yan_interp::Engine for Engine<'_> {
    fn run(
        &mut self,
        prefix: &[u64],
        rng: Option<yan_rt::rand::ChaCha8>,
        args: Option<&mut Vec<String>>,
        out: &mut Vec<u8>,
        cov: Option<&mut yan_rt::cov::Trace>,
    ) -> yan_interp::Ran {
        use yan_interp::End;
        let mut host = Host {
            drawing: yan_interp::Drawing::new(prefix, rng, self.missing.clone()),
            score: None,
        };
        if self.clock {
            yan_rt::civil::test_clock();
        }
        let (r, printed) = yan_machine::run_case(
            self.program,
            self.seed,
            self.test,
            &mut host,
            cov,
            &mut self.limits,
        );
        out.extend_from_slice(&printed);
        self.leaks = Vec::new();
        let overrun = host.drawing.overrun();
        let score = host.score;
        let (drawn, bounds) = host.drawing.finish();
        self.bounds = bounds;
        if overrun {
            return yan_interp::Ran {
                end: End::Overrun,
                drawn: Vec::new(),
                score: None,
                fired: Vec::new(),
            };
        }
        let end = match r {
            Ok(leaks) => {
                self.leaks = leaks;
                End::Returned(Ok(true))
            }
            Err(yan_machine::Stop::Panic {
                kind,
                message,
                fields,
            }) => End::Returned(Err(panic(kind, message, fields))),
            Err(yan_machine::Stop::Fail(..) | yan_machine::Stop::Halted(_)) => {
                End::Returned(Ok(false))
            }
            Err(yan_machine::Stop::Ub(item, what)) => End::Ub(item, what),
            Err(yan_machine::Stop::Discarded) => End::Discarded,
            // The runner stops at a spent budget and saves no counterexample (R309).
            Err(yan_machine::Stop::Limit(l)) => End::Returned(Err(Stop::Limit(l))),
            Err(yan_machine::Stop::Unsupported(what)) => {
                End::Returned(Err(Stop::Unsupported(format!("{what} under `--ub`"))))
            }
            Err(yan_machine::Stop::Fault(what)) => {
                let stop = Stop::Unsupported(format!("machine fault: {what}"));
                self.fault.get_or_insert(what);
                End::Returned(Err(stop))
            }
        };
        if let Some(args) = args {
            match yan_interp::shown_args(self.m, self.fname, &drawn) {
                Ok(shown) => *args = shown,
                Err(e) => {
                    self.fault
                        .get_or_insert_with(|| format!("showing the arguments: {e:?}"));
                }
            }
        }
        yan_interp::Ran {
            end,
            drawn,
            score,
            fired: Vec::new(),
        }
    }

    fn take_bounds(&mut self) -> Vec<u64> {
        std::mem::take(&mut self.bounds)
    }
}

/// The last `fn fname` of `m`.
fn test_item<'m>(m: &'m y::Module, fname: &str) -> Result<&'m y::Item, Refused> {
    (m.items.iter().rev())
        .find(|it| matches!(&it.kind, ItemKind::Fn(d) if d.path.join(".") == fname))
        .ok_or_else(|| Refused::Fault(format!("no function `{fname}` to test")))
}

fn test_def<'m>(m: &'m y::Module, fname: &str) -> Result<&'m y::FnDef, Refused> {
    match &test_item(m, fname)?.kind {
        ItemKind::Fn(d) => Ok(d),
        _ => unreachable!("`test_item` finds a function"),
    }
}

/// A copy of `m` whose `main` is test function `fname`, or why that test cannot run under
/// `--ub`: it uses a capability outside [`UB_CAPS`]. A property test keeps its name and a new
/// `main` draws its value arguments, each with its generator in `arb`, which joins the module,
/// and calls it.
fn entry_module(
    m: &y::Module,
    fname: &str,
    arb: Option<&yan_core::arbitrary::Arbitrary>,
) -> Result<y::Module, Refused> {
    let mut m = m.clone();
    if fname != "main" {
        own_main::set_aside(&mut m);
    }
    let def = m
        .items
        .iter_mut()
        .find_map(|it| match &mut it.kind {
            ItemKind::Fn(d) if d.path.join(".") == fname => Some(d),
            _ => None,
        })
        .ok_or_else(|| Refused::Fault(format!("no function `{fname}` to test")))?;
    bind_handlers(def, &UNDER_UB)?;
    let Some(a) = arb else {
        def.path = vec!["main".to_owned()];
        return Ok(m);
    };
    // The test keeps its name, parameters and contracts, so its `requires` is checked after the
    // draws as in a plain run; `main` draws the arguments and calls it.
    let main = property_main(def, a)?;
    m.items.push(main);
    add_generators(&mut m, a, &UNDER_UB)?;
    Ok(m)
}

/// How an engine other than the interpreter names itself where it refuses a test.
pub(crate) struct Named {
    /// After a construct it cannot run.
    pub place: &'static str,
    /// Whose test handlers a capability outside [`UB_CAPS`] is not one of.
    pub owner: &'static str,
}

const UNDER_UB: Named = Named {
    place: "under `--ub`",
    owner: "the checked interpreter's",
};

/// Binds the capabilities of test `def` to their test handlers ([`TEST_HANDLERS`]) around its
/// body, or says why `by` cannot run it: it uses a capability outside [`UB_CAPS`].
pub(crate) fn bind_handlers(def: &mut y::FnDef, by: &Named) -> Result<(), Refused> {
    let place = by.place;
    if let Some(cap) = def.params.iter().find_map(|p| match p {
        y::Param::Cap { ty, .. }
            if !matches!(ty.path.as_slice(), [cap] if UB_CAPS.iter().any(|name| yan_core::facts::capability_type(name) == *cap)) =>
        {
            Some(yan_core::facts::capability_binding(&ty.path.join(".")))
        }
        _ => None,
    }) {
        return Err(Refused::Unsupported(format!(
            "`uses {cap}` in a test {place} (its test handler, 7.3, is not {}; a test there uses \
             only `io`, `fault`, `nondet`, `shield`, `rand`, `time`, `env`, `proc`, `fs` and `log`)",
            by.owner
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
                "`uses {cap} as {name}` in a test {place} (the test handler binds `{cap}` by \
                 its own name)"
            )));
        }
        let setup = setup.replace(
            "{epoch}",
            &(yan_rt::civil::TEST_EPOCH_NS / 1_000_000_000).to_string(),
        );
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
    Ok(())
}

/// Adds the generators `a` to `m`, and the std types that they name.
pub(crate) fn add_generators(
    m: &mut y::Module,
    a: &yan_core::arbitrary::Arbitrary,
    by: &Named,
) -> Result<(), Refused> {
    // The generators' names start with a prefix no item of `m` starts with; the other functions
    // there are `m`'s own.
    let of = |it: &y::Item| match &it.kind {
        ItemKind::Fn(d) => Some(d.path.clone()),
        _ => None,
    };
    let own: std::collections::HashSet<y::Path> = m.items.iter().filter_map(of).collect();
    let made = a.module.items.iter();
    let made = made.filter(|it| of(it).is_some_and(|p| !own.contains(&p)));
    m.items.extend(made.cloned());
    yan_core::arbitrary::derived_calls(&mut m.items, &a.any);
    // The std types the generators name, declared as the std declares them where the test's
    // module does not, so the machine has their layouts: a character's draw names `chr`'s
    // `EncodingError` (#4098). The module's own declaration of one of them, or of a type their
    // fields name, with another layout leaves the draw no `EncodingError` to fail with (#4102).
    let std = yan_elab::std_types(&a.std_types, m).map_err(|name| {
        Refused::Unsupported(format!(
            "the module's own `{name}`, whose layout differs from the std's that the generators \
             of this test's parameters name, {}",
            by.place
        ))
    })?;
    m.items.extend(std);
    Ok(())
}

/// What the entry of a test does before it calls the test, and the call's arguments.
pub(crate) struct Draws {
    /// One line for each value argument, drawn by its generator.
    pub lines: String,
    /// The arguments of the call, capabilities among them.
    pub args: String,
    /// The capabilities that the entry takes, `(name, type)`: those the test still takes once its
    /// test handlers bind theirs ([`UB_CAPS`] less [`TEST_HANDLERS`]).
    pub caps: Vec<(String, String)>,
}

/// The draws of test `def`, each value argument by its generator in `params`, in order.
pub(crate) fn draws(def: &y::FnDef, params: &[String], by: &Named) -> Result<Draws, Refused> {
    let mut lines = String::new();
    let mut args = Vec::new();
    let mut caps = Vec::new();
    let mut drawn = 0;
    for p in &def.params {
        let (comptime, conv, name, ty) = match p {
            y::Param::Value {
                comptime,
                conv,
                name,
                ty,
            } => (comptime, conv, name, ty),
            y::Param::Cap { name, ty } => {
                let ty = yan_core::type_text(&y::Type::Named(ty.clone())).to_string();
                caps.push((name.clone(), ty));
                args.push(format!("cap {name}"));
                continue;
            }
        };
        let Some(f) = params.get(drawn) else {
            return Err(Refused::Fault(format!(
                "no generator for the parameter `{name}` of a property test"
            )));
        };
        if *comptime {
            return Err(Refused::Unsupported(format!(
                "the `comptime` parameter `{name}` of a property test {}",
                by.place
            )));
        }
        let (binding, pass) = match conv {
            y::Conv::Let => ("let", "let"),
            y::Conv::Inout => ("var", "inout"),
            y::Conv::Sink => ("var", "sink"),
        };
        lines.push_str(&format!(
            "    {binding} {name}: {} = {f}(let 0)\n",
            yan_core::type_text(ty)
        ));
        args.push(format!("{pass} {name}"));
        drawn += 1;
    }
    Ok(Draws {
        lines,
        args: args.join(", "),
        caps,
    })
}

/// The parameters of an entry that takes `caps`.
pub(crate) fn cap_params(caps: &[(String, String)]) -> String {
    let caps: Vec<String> = (caps.iter())
        .map(|(name, ty)| format!("cap {name}: {ty}"))
        .collect();
    caps.join(", ")
}

/// The one function that `src` declares.
pub(crate) fn entry(src: &str) -> Result<y::Item, Refused> {
    match yan_core::parse("test_entry", &format!("module test_entry\n\n{src}")) {
        (Some(w), _) if w.items.len() == 1 => Ok(w.items.into_iter().next().expect("one item")),
        _ => Err(Refused::Fault(format!(
            "the entry of a test does not parse: {src}"
        ))),
    }
}

/// The entry of property test `def`: `main` draws each value argument with its generator in
/// `arb`, in order, then calls the test with them and returns, or fails, as it does. `main`
/// passes on the capabilities that it holds, as the entry of a test that is not a property test
/// holds them itself.
fn property_main(def: &y::FnDef, arb: &yan_core::arbitrary::Arbitrary) -> Result<y::Item, Refused> {
    let Draws { lines, args, caps } = draws(def, &arb.params, &UNDER_UB)?;
    let ret = yan_core::type_text(&def.ret);
    let (fail, propagate) = match &def.fail {
        Some(e) => (format!(" fail {}", yan_core::type_text(e)), "?"),
        None => (String::new(), ""),
    };
    entry(&format!(
        "fn main({}) -> {ret}{fail} {{\n{lines}    \
         let _yan_ret: {ret} = {}({args}){propagate}\n    ret _yan_ret\n}}\n",
        cap_params(&caps),
        def.path.join("."),
    ))
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::{Stop, y};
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
    fn a_test_handler_capability_is_an_e017_and_not_run() {
        let src = "def test_p(x: int):\n    assert x == x\n\n\
                   def test_f() uses net:\n    pass\n\n\
                   def test_ok():\n    assert 1 + 1 == 2\n";
        let dir = package("refused", &[("m.yag", src)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        let ids: Vec<&str> = r.tests.iter().map(|t| t.id.as_str()).collect();
        assert_eq!(ids, ["m.test_p", "m.test_ok"]);
        assert_eq!(verdict(&r, "m.test_p"), &Verdict::Pass);
        let got: Vec<(&str, &str, u32)> = r
            .diags
            .iter()
            .map(|d| (d.code.as_str(), d.item.as_str(), d.span.line))
            .collect();
        assert_eq!(got, [("E017", "m.test_f", 4)]);
        assert!(
            r.diags[0]
                .message
                .starts_with("`uses net` in a test under `--ub`")
        );
    }

    #[test]
    fn property_tests_run_their_cases_targeting_and_shrinking_on_the_machine() {
        // The cases, discards, targeting and shrinking of a plain run, each case on the machine
        // (#4092): the same verdicts and counterexamples.
        let src = "def test_bound(a: int, xs: list[int]):\n    assert a < 1000 or len(xs) < 2\n\n\
                   def test_even(n: int, xs: list[int]):\n    assume(n % 2 == 0)\n    \
                   assert n < 10\n\n\
                   def test_never(n: int):\n    assume(False)\n\n\
                   def test_pos(n: int):\n    assume(n > 0)\n    assert n > 0\n\n\
                   def test_climb(n: int):\n    if n >= 0 and n < 100000:\n        \
                   target(float(n))\n    assert n < 99990 or n >= 100000\n\n\
                   def test_flat(n: int):\n    target(1.0)\n\n\
                   def test_inf(n: int):\n    target(float(\"inf\"))\n\n\
                   def test_d(d: deque[int], t: tuple[int, bool]):\n    assert len(d) < 3\n\n\
                   def test_pre(n: int):\n    pre n >= 0\n    assert n - n == 0\n";
        let dir = package("prop", &[("m.yag", src)]);
        let ub = run_ub(&dir, None, false, None).unwrap();
        // A `--ub` run reads the saved examples and writes none.
        assert!(!dir.join(".yan/examples").exists());
        assert!(ub.diags.is_empty(), "{:?}", ub.diags);
        let plain = crate::test::run(&dir, None, false, None, None).unwrap();
        let seen = |r: &Report| -> Vec<(String, Verdict, Option<String>)> {
            r.tests
                .iter()
                .map(|t| (t.id.clone(), t.verdict.clone(), t.counterexample.clone()))
                .collect()
        };
        assert_eq!(seen(&ub), seen(&plain));
        assert_eq!(ub.tests.len(), 9);
        // The test keeps its contracts: its `pre` reads the drawn argument after the draws.
        let t = ub.tests.iter().find(|t| t.id == "m.test_pre").unwrap();
        assert_eq!(
            t.verdict,
            Verdict::Fail("panic(contract): precondition failed".into())
        );
        assert_eq!(t.counterexample.as_deref(), Some("n = -1"));
        let t = ub.tests.iter().find(|t| t.id == "m.test_climb").unwrap();
        assert_eq!(t.counterexample.as_deref(), Some("n = 99990"));
        assert_eq!(
            t.repro.as_deref(),
            Some("yan test --ub --only m.test_climb")
        );
        assert_eq!(
            verdict(&ub, "m.test_never"),
            &Verdict::Fail("gave up: more than 1000 cases discarded".into())
        );
    }

    #[test]
    fn a_ub_in_a_property_case_fails_with_its_item_and_the_shrunk_input() {
        // The index is clamped so a failing case is near certain and shrinks to the least index
        // past the list's end whatever the seed. Its block holds four elements and no more.
        let src = "-- safety: none; the read is outside the list once `i` passes its end\n\
                   test_read(i: int) =\n  let xs = [1, 2, 3, 4]\n  var k = i\n  if k > 7\n    \
                   k = 7\n  if k < 0\n    k = 0\n  unsafe\n    \
                   assert xs.as_ptr().offset(k).read() >= 0\n";
        let dir = package("prop-ub", &[("ub/m.yn", src)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        let t = r.tests.iter().find(|t| t.id == "ub.m.test_read").unwrap();
        let Verdict::Fail(why) = &t.verdict else {
            panic!("ub.m.test_read passed");
        };
        assert!(why.starts_with("ub(3): read of 8 bytes at "), "{why}");
        // Shrinking kept the item: the least index whose read is outside the allocation.
        assert_eq!(t.counterexample.as_deref(), Some("i = 4"));
        assert_eq!(
            t.repro.as_deref(),
            Some("yan test --ub --only ub.m.test_read")
        );
    }

    #[test]
    fn str_and_char_parameters_draw_on_the_machine_as_on_the_interpreter() {
        // A character's draw names `chr`'s `EncodingError`, whose declaration the machine takes
        // from the std where the module has none (#4098); `test_chr` declares it itself.
        let src = "def test_s(s: str):\n    assert len(s) < 3\n\n\
                   def test_c(c: char):\n    assert ord(c) < 100\n\n\
                   def test_ok(s: str, c: char):\n    assert s == s and c == c\n\n\
                   def test_more(x: list[str], y: char | None, d: dict[str, char]):\n    \
                   assert len(x) < 2\n\n\
                   def test_chr(n: int, s: str):\n    c = chr(n % 100 + 32) else e -> 'x'\n    \
                   assert c != 'q'\n";
        let dir = package("prop-char", &[("m.yag", src)]);
        let ub = run_ub(&dir, None, false, None).unwrap();
        assert!(ub.diags.is_empty(), "{:?}", ub.diags);
        let plain = crate::test::run(&dir, None, false, None, None).unwrap();
        let seen = |r: &Report| -> Vec<(String, Verdict, Option<String>)> {
            r.tests
                .iter()
                .map(|t| (t.id.clone(), t.verdict.clone(), t.counterexample.clone()))
                .collect()
        };
        assert_eq!(seen(&ub), seen(&plain));
        assert_eq!(ub.tests.len(), 5);
        assert_eq!(verdict(&ub, "m.test_ok"), &Verdict::Pass);
        let shrunk = |id: &str| {
            let t = ub.tests.iter().find(|t| t.id == id).unwrap();
            t.counterexample.clone()
        };
        // Each shrunk case fails as the test says, and the engines agree on it (above). Which
        // string shrinking stops at depends on the case the generator seed, a function of the
        // toolchain's hash, first failed with; a character reaches the least failing choice
        // whatever the seed (#4104).
        let quoted = |id: &str, name: &str| {
            let c = shrunk(id).unwrap_or_else(|| panic!("{id} has no counterexample"));
            c.strip_prefix(&format!("{name} = '"))
                .and_then(|r| r.strip_suffix('\''))
                .unwrap_or_else(|| panic!("{c}"))
                .to_owned()
        };
        assert_eq!(quoted("m.test_s", "s").chars().count(), 3);
        assert_eq!(quoted("m.test_c", "c"), "d");
        assert!(
            shrunk("m.test_more").is_some_and(|c| c.starts_with("x = [") && c.contains("], y = ")),
            "{:?}",
            shrunk("m.test_more")
        );
    }

    #[test]
    fn a_char_shrinks_to_the_least_failing_choice_from_a_later_failing_one() {
        // A saved `{` fails, but the choices below it are uppercase, digits and punctuation that
        // pass; both engines still shrink to 'd', the least failing choice (#4104).
        let src = "def test_c(c: char):\n    assert ord(c) < 100\n";
        let dir = package("prop-char-least", &[("m.yag", src)]);
        let first = crate::test::run(&dir, None, false, None, None).unwrap();
        let file = crate::test::examples_file(&dir, &first.tests[0].hash);
        let brace = yan_core::arbitrary::ASCII
            .iter()
            .position(|&b| b == b'{')
            .unwrap();
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, format!("{brace}\n")).unwrap();
        let ub = run_ub(&dir, None, false, None).unwrap();
        assert!(ub.diags.is_empty(), "{:?}", ub.diags);
        std::fs::write(&file, format!("{brace}\n")).unwrap();
        let plain = crate::test::run(&dir, None, false, None, None).unwrap();
        for r in [&ub, &plain] {
            assert_eq!(r.tests[0].counterexample.as_deref(), Some("c = 'd'"));
        }
    }

    #[test]
    fn a_char_draw_beside_an_own_encoding_type_of_another_layout_is_an_e017() {
        // #4102: the draw fails with `chr`'s `EncodingError`, whose `reason` is the std's
        // `EncodingReason`; the module's own one of another layout serves neither, so the test
        // is refused, not lowered, and the others run. A declaration with the std's layout, or
        // none, runs.
        let own = |decl: &str| {
            format!(
                "{decl}\n\ndef test_c(c: char):\n    pass\n\n\
                 def test_ok():\n    assert 1 + 1 == 2\n"
            )
        };
        let shadow = own("type EncodingReason = Custom()");
        let dir = package("prop-own-reason", &[("m.yag", &shadow)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        let got: Vec<(&str, &str)> = (r.diags.iter())
            .map(|d| (d.code.as_str(), d.item.as_str()))
            .collect();
        assert_eq!(got, [("E017", "m.test_c")]);
        assert!(
            r.diags[0]
                .message
                .starts_with("the module's own `EncodingReason`, whose layout differs"),
            "{}",
            r.diags[0].message
        );
        let ids: Vec<&str> = r.tests.iter().map(|t| t.id.as_str()).collect();
        assert_eq!(ids, ["m.test_ok"]);
        assert_eq!(verdict(&r, "m.test_ok"), &Verdict::Pass);
        let error =
            own("type Kind = Custom()\n\nclass EncodingError:\n    at: int\n    reason: Kind");
        let dir = package("prop-own-error", &[("m.yag", &error)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        let got: Vec<(&str, &str)> = (r.diags.iter())
            .map(|d| (d.code.as_str(), d.item.as_str()))
            .collect();
        assert_eq!(got, [("E017", "m.test_c")], "{:?}", r.diags);
        for decl in [
            "type EncodingReason = Utf8() | Hex() | Base64() | Scalar()\n\ntype Kind = Custom()",
            "type EncodingReason = Utf8() | Hex() | Base64() | Scalar()\n\n\
             class EncodingError:\n    at: int\n    reason: EncodingReason\n\ntype Kind = Custom()",
            "type Kind = Custom()",
        ] {
            let src = own(decl);
            let dir = package("prop-std-reason", &[("m.yag", &src)]);
            let ub = run_ub(&dir, None, false, None).unwrap();
            assert!(ub.diags.is_empty(), "{decl}: {:?}", ub.diags);
            let plain = crate::test::run(&dir, None, false, None, None).unwrap();
            let seen = |r: &Report| -> Vec<(String, Verdict)> {
                r.tests
                    .iter()
                    .map(|t| (t.id.clone(), t.verdict.clone()))
                    .collect()
            };
            assert_eq!(seen(&ub), seen(&plain), "{decl}");
            assert_eq!(verdict(&ub, "m.test_c"), &Verdict::Pass, "{decl}");
        }
    }

    #[test]
    fn a_surrogate_choice_draws_the_replacement_character_on_the_machine() {
        // The one choice of `c` past printable ASCII by U+D800 is a surrogate, which `chr`
        // refuses and the draw makes U+FFFD; a saved example replays it in both runs.
        let src = "def test_rep(c: char):\n    assert ord(c) != 65533\n";
        let dir = package("prop-surrogate", &[("m.yag", src)]);
        let first = crate::test::run(&dir, None, false, None, None).unwrap();
        let hash = first.tests[0].hash.clone();
        let surrogate = yan_core::arbitrary::ASCII.len() as u64 + 0xD800;
        let file = crate::test::examples_file(&dir, &hash);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, format!("{surrogate}\n")).unwrap();
        let ub = run_ub(&dir, None, false, None).unwrap();
        assert!(ub.diags.is_empty(), "{:?}", ub.diags);
        let plain = crate::test::run(&dir, None, false, None, None).unwrap();
        let (u, p) = (&ub.tests[0], &plain.tests[0]);
        assert!(matches!(u.verdict, Verdict::Fail(_)), "{:?}", u.verdict);
        assert_eq!(
            (&u.verdict, &u.counterexample),
            (&p.verdict, &p.counterexample)
        );
        assert!(
            u.counterexample
                .as_deref()
                .is_some_and(|c| c.starts_with("c = ")),
            "{:?}",
            u.counterexample
        );
    }

    #[test]
    fn a_ub_in_a_case_with_a_str_argument_shrinks_it() {
        // The read passes the end of the list's block, which its elements fill, once `s` has as
        // many bytes as it has elements.
        let src = "-- safety: none; the read is outside the list once `s` is longer than it\n\
                   test_read(s: str, c: char) =\n  let xs = [1, 2, 3, 4]\n  var k = s.byte_len()\n  \
                   if k > 7\n    k = 7\n  unsafe\n    \
                   assert xs.as_ptr().offset(k).read() >= 0\n";
        let dir = package("prop-ub-str", &[("ub/m.yn", src)]);
        let r = run_ub(&dir, None, false, None).unwrap();
        assert!(r.diags.is_empty(), "{:?}", r.diags);
        let t = r.tests.iter().find(|t| t.id == "ub.m.test_read").unwrap();
        let Verdict::Fail(why) = &t.verdict else {
            panic!("ub.m.test_read passed");
        };
        assert!(why.starts_with("ub(3): read of 8 bytes at "), "{why}");
        // Shrinking keeps the item and reaches the least index past the list's end: `s` of four
        // bytes. Which four-byte string depends on the case the generator seed, a function of
        // the toolchain's hash, first failed with: one four-byte character or four ASCII ones.
        let shrunk = t.counterexample.as_deref().unwrap_or_default();
        let s = shrunk
            .strip_prefix("s = '")
            .and_then(|r| r.strip_suffix("', c = 'a'"))
            .unwrap_or_else(|| panic!("{shrunk}"));
        assert_eq!(s.len(), 4, "{shrunk}");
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
    fn notes_reach_the_output_in_order_as_in_a_plain_run() {
        // `note` writes its value as `str` shows it to the test's output, between what the test
        // prints and logs, in plain and property tests, passing and failing (#4099).
        let src = "def test_pass() uses io:\n    note(\"start\")\n    print(\"mid\")\n    \
                   note([1, 2])\n\n\
                   def test_fail():\n    note(3)\n    note((1, \"a\"))\n    assert 1 == 2\n\n\
                   def test_logged() uses log:\n    note(\"before\")\n    \
                   log.debug(\"hi\", k=\"v\")\n    note(\"after\")\n\n\
                   def test_even(n: int, xs: list[int]):\n    assume(n % 2 == 0)\n    \
                   note(f\"n is {n}\")\n    note(xs)\n    assert n < 10\n\n\
                   def test_noted(n: int):\n    note(n)\n";
        let dir = package("notes", &[("m.yag", src)]);
        let ub = run_ub(&dir, None, false, None).unwrap();
        assert!(ub.diags.is_empty(), "{:?}", ub.diags);
        let plain = crate::test::run(&dir, None, false, None, None).unwrap();
        let seen = |r: &Report| -> Vec<(String, Verdict, Option<String>, String)> {
            r.tests
                .iter()
                .map(|t| {
                    (
                        t.id.clone(),
                        t.verdict.clone(),
                        t.counterexample.clone(),
                        t.output.clone(),
                    )
                })
                .collect()
        };
        assert_eq!(seen(&ub), seen(&plain));
        assert_eq!(ub.tests.len(), 5);
        let output = |id: &str| {
            let t = ub.tests.iter().find(|t| t.id == id).expect(id);
            t.output.as_str()
        };
        assert_eq!(output("m.test_pass"), "start\nmid\n[1, 2]\n");
        assert_eq!(output("m.test_fail"), "3\n(1, 'a')\n");
        assert_eq!(
            output("m.test_logged"),
            "before\nlevel=debug msg=hi k=v\nafter\n"
        );
        assert_eq!(output("m.test_even"), "n is 10\n[]\n");
        assert!(matches!(verdict(&ub, "m.test_fail"), Verdict::Fail(_)));
    }

    #[test]
    fn a_failing_assert_reads_as_it_does_in_a_plain_run() {
        // The machine's `assert` panic names the line and both sides (R885, R1492), so a failing
        // assert under `--ub` reads `assert failed at file:line: ...` as `yan test` words it, in
        // a helper as in the test itself (#2890 item 6). A test run is a local debug run, so a
        // text side shows its excerpt on both; the mode is this thread's run's, whatever tests
        // running alongside this one start and end (#4091).
        let src = "helper(n: int) =\n  assert n < 0\n\n\
                   test_helper() =\n  helper(5)\n\n\
                   test_list() =\n  let xs = [1, 2]\n  assert xs == [1, 3]\n\n\
                   test_float() =\n  let f = 1.5\n  assert f > 2.0\n\n\
                   test_text() =\n  let s = \"al\\\"ice\"\n  assert s == \"bob\"\n\n\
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
        assert_eq!(ub.tests.len(), 5);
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
        assert_eq!(
            verdict(&ub, "m.test_text"),
            &Verdict::Fail(
                "assert failed at m.yn:17: `s == \"bob\"`; left is 'al\"ice', right is 'bob'"
                    .into()
            )
        );
    }

    fn fuzz_opts(name: &str) -> crate::fuzz::Opts {
        crate::fuzz::Opts {
            name: Some(name.into()),
            time: None,
        }
    }

    /// Reads outside the list only when `a` and `b` both land in narrow ranges, which 100 random
    /// cases miss and fuzzing reaches by the machine's branch coverage and compare log.
    const RARE_UB: &str = "-- safety: none; the read is outside the list in the rare branch\n\
                           test_rare(a: int, b: int) =\n  let xs = [1, 2, 3]\n  var k = 0\n  \
                           if a >= 1000 and a < 1010\n    if b >= 5000 and b < 5005\n      \
                           k = 7\n  unsafe\n    assert xs.as_ptr().offset(k).read() >= 0\n\n\
                           -- safety: the read is of an element of the list\n\
                           test_inside(a: int, b: int) =\n  let xs = [1, 2, 3]\n  var k = 0\n  \
                           if a >= 1000 and a < 1010\n    if b >= 5000 and b < 5005\n      \
                           k = 2\n  unsafe\n    assert xs.as_ptr().offset(k).read() == k + 1\n";

    #[test]
    fn fuzzing_under_ub_reaches_a_rare_ub_and_saves_it_for_replay() {
        let dir = package("fuzz-ub", &[("ub/m.yn", RARE_UB)]);
        let plain = run_ub(&dir, None, false, None).unwrap();
        assert_eq!(verdict(&plain, "ub.m.test_rare"), &Verdict::Pass);
        let r = crate::test::run_fuzz_ub(&dir, &fuzz_opts("ub.m.test_rare"), None).unwrap();
        assert!(r.diags.is_empty(), "{:?}", r.diags);
        let t = &r.tests[0];
        let Verdict::Fail(why) = &t.verdict else {
            panic!("{:?}", t.verdict);
        };
        assert!(why.starts_with("ub(3): read of 8 bytes at "), "{why}");
        assert_eq!(t.counterexample.as_deref(), Some("a = 1000, b = 5000"));
        assert_eq!(
            t.repro.as_deref(),
            Some("yan test --ub --only ub.m.test_rare")
        );
        let f = &r.fuzz[0];
        assert!(
            f.execs < 1000 && f.corpus > 0 && f.edges > 0,
            "{}",
            f.line()
        );
        let found = std::fs::read_to_string(dir.join(f.found.as_ref().unwrap())).unwrap();
        for want in [
            "failure = \"ub(3): read of 8 bytes at ",
            "args = [\"a = 1000\", \"b = 5000\"]",
            "choices = \"0 1000 0 5000\"",
            "repro = \"yan test --ub --only ub.m.test_rare\"",
        ] {
            assert!(found.contains(want), "{want} in {found}");
        }
        // The saved input is replayed first, so the repro fails the same way.
        let again = run_ub(&dir, Some("ub.m.test_rare"), false, None).unwrap();
        assert_eq!(again.tests[0].verdict, t.verdict);
        assert_eq!(again.tests[0].counterexample, t.counterexample);
        // Reads that stay inside the list pass, as the plain fuzz run would pass them.
        let r = crate::test::run_fuzz_ub(&dir, &fuzz_opts("ub.m.test_inside"), None).unwrap();
        assert_eq!(r.tests[0].verdict, Verdict::Pass);
        assert_eq!(r.fuzz[0].execs, crate::fuzz::DEFAULT_CASES);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn fuzzing_under_ub_gives_the_verdicts_of_plain_fuzzing() {
        let src = "def test_rare(a: int, b: int, c: int):\n    \
                   if a >= 1000 and a < 1010:\n        if b >= 5000 and b < 5005:\n            \
                   assert c != 4321\n\n\
                   def test_wide(a: int, xs: list[int]):\n    if a > 10:\n        \
                   if len(xs) > 3:\n            assert len(xs) > 0\n";
        let seen = |r: &Report| -> Vec<(String, Verdict, Option<String>)> {
            r.tests
                .iter()
                .map(|t| (t.id.clone(), t.verdict.clone(), t.counterexample.clone()))
                .collect()
        };
        let all = crate::fuzz::Opts {
            name: None,
            time: None,
        };
        let plain_dir = package("fuzz-plain", &[("m.yag", src)]);
        let plain = crate::test::run_fuzz(&plain_dir, &all).unwrap();
        let ub_dir = package("fuzz-ub-same", &[("m.yag", src)]);
        let ub = crate::test::run_fuzz_ub(&ub_dir, &all, None).unwrap();
        assert!(ub.diags.is_empty(), "{:?}", ub.diags);
        assert_eq!(seen(&ub), seen(&plain));
        assert_eq!(
            ub.tests[0].counterexample.as_deref(),
            Some("a = 1000, b = 5000, c = 4321")
        );
        assert_eq!(ub.tests[1].verdict, Verdict::Pass);
        // The same saved input: either run's failure replays in the other.
        let example = |d: &Path| {
            std::fs::read_to_string(
                d.join(".yan/examples")
                    .join(ub.tests[0].hash.trim_start_matches("blake3:")),
            )
            .unwrap()
        };
        assert_eq!(example(&plain_dir), example(&ub_dir));
        let _ = std::fs::remove_dir_all(&plain_dir);
        let _ = std::fs::remove_dir_all(&ub_dir);
    }

    #[test]
    fn the_generators_of_a_fuzzed_case_are_no_part_of_its_coverage() {
        // The derived generators of a list and a string branch on every draw; a body with no
        // branch of its own reaches no edge, as on the interpreter.
        let src = "def test_flat(xs: list[int], s: str, n: int):\n    pass\n";
        let dir = package("fuzz-flat", &[("m.yag", src)]);
        let r = crate::test::run_fuzz_ub(&dir, &fuzz_opts("m.test_flat"), None).unwrap();
        assert_eq!(r.tests[0].verdict, Verdict::Pass);
        let f = &r.fuzz[0];
        assert_eq!((f.edges, f.corpus), (0, 0), "{}", f.line());
        let plain = crate::test::run_fuzz(&dir, &fuzz_opts("m.test_flat")).unwrap();
        assert_eq!((plain.fuzz[0].edges, plain.fuzz[0].corpus), (0, 0));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A value queued on a channel that holds its own receiver is never released (6.9).
    const LEAKS: &str = "type Link = { rx: Receiver[Link], s: str }\n\n\
                         test_leak(n: int) fail Cancelled uses nondet =\n  \
                         let (tx, rx) = Channel[Link](1)\n  var t = tx\n  \
                         t.send(Link(rx, \"abc\".upper()))?\n\n\
                         test_leak_rare(a: int) fail Cancelled uses nondet =\n  \
                         let (tx, rx) = Channel[Link](1)\n  var t = tx\n  \
                         t.send(Link(rx, \"abc\".upper()))?\n  assert a != 1234\n";

    /// Each W862 as the report shows it: its item, place and message.
    fn leak_lines(r: &Report) -> Vec<(String, u32, String)> {
        r.diags
            .iter()
            .filter(|d| d.code == "W862")
            .inspect(|d| assert_eq!(d.severity, yan_diag::Severity::Warning))
            .map(|d| (d.item.clone(), d.span.line, d.message.clone()))
            .collect()
    }

    #[test]
    fn fuzzing_under_ub_reports_the_leaks_of_its_reported_case_as_plain_ub_does() {
        let dir = package("fuzz-leak", &[("m.yn", LEAKS)]);
        let plain = run_ub(&dir, None, false, None).unwrap();
        assert_eq!(verdict(&plain, "m.test_leak"), &Verdict::Pass);
        let leak = |id: &str, line| {
            let site = id.trim_start_matches("m.");
            (
                id.to_owned(),
                line,
                format!("leak: 3 bytes allocated in `{site}` live when the test returned"),
            )
        };
        // The property tests run on the machine with the capability they declare, and the
        // passing case each reports leaks.
        assert_eq!(
            leak_lines(&plain),
            [leak("m.test_leak", 3), leak("m.test_leak_rare", 8)]
        );
        let r = crate::test::run_fuzz_ub(&dir, &fuzz_opts("m.test_leak"), None).unwrap();
        assert_eq!(r.tests[0].verdict, Verdict::Pass);
        let only = |r: &Report, id: &str| {
            let mut l = leak_lines(r);
            l.retain(|(item, ..)| item == id);
            l
        };
        assert_eq!(leak_lines(&r), only(&plain, "m.test_leak"));
        // Fuzzing reaches the rare failure: the case it reports fails, so it leaves no leak
        // reported, whatever the passing cases before it left.
        let r = crate::test::run_fuzz_ub(&dir, &fuzz_opts("m.test_leak_rare"), None).unwrap();
        assert!(
            matches!(&r.tests[0].verdict, Verdict::Fail(_)),
            "{:?}",
            r.tests[0].verdict
        );
        assert_eq!(r.tests[0].counterexample.as_deref(), Some("a = 1234"));
        assert_eq!(leak_lines(&r), []);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_str_argument_of_a_runtime_call_covers_as_on_the_interpreter() {
        // One runtime call on the drawn text and no branch: the coverage is the call's classes
        // of its argument and outcome, the text's length and whether it is ASCII.
        let src = "test_chars(s: str) =\n  let n = s.char_count()\n";
        let plain_dir = package("cov-str-plain", &[("m.yn", src)]);
        let plain = crate::test::run_fuzz(&plain_dir, &fuzz_opts("m.test_chars")).unwrap();
        let ub_dir = package("cov-str-ub", &[("m.yn", src)]);
        let ub = crate::test::run_fuzz_ub(&ub_dir, &fuzz_opts("m.test_chars"), None).unwrap();
        assert!(ub.diags.is_empty(), "{:?}", ub.diags);
        let (p, u) = (&plain.fuzz[0], &ub.fuzz[0]);
        assert!(p.corpus > 2, "{}", p.line());
        assert_eq!(
            (u.corpus, u.edges),
            (p.corpus, p.edges),
            "{} | {}",
            u.line(),
            p.line()
        );
        // The same cases are new coverage on both engines, so both keep the same corpus.
        let corpus = |d: &Path| -> Vec<(String, String)> {
            let dir = d.join(".yan/corpus");
            let mut files = Vec::new();
            for test in std::fs::read_dir(&dir).unwrap() {
                for f in std::fs::read_dir(test.unwrap().path()).unwrap() {
                    let f = f.unwrap();
                    files.push((
                        f.file_name().to_string_lossy().into_owned(),
                        std::fs::read_to_string(f.path()).unwrap(),
                    ));
                }
            }
            files.sort();
            files
        };
        assert_eq!(corpus(&ub_dir), corpus(&plain_dir));
        let _ = std::fs::remove_dir_all(&plain_dir);
        let _ = std::fs::remove_dir_all(&ub_dir);
    }

    #[test]
    fn a_fuzz_target_the_machine_cannot_run_is_an_e017() {
        let src = "def test_n(n: int) uses net:\n    assert n == n\n\n\
                   def test_ok(n: int):\n    assert n == n\n";
        let dir = package("fuzz-e017", &[("m.yag", src)]);
        let all = crate::fuzz::Opts {
            name: None,
            time: None,
        };
        let r = crate::test::run_fuzz_ub(&dir, &all, None).unwrap();
        let ids: Vec<&str> = r.tests.iter().map(|t| t.id.as_str()).collect();
        assert_eq!(ids, ["m.test_ok"]);
        let got: Vec<(&str, &str)> = r
            .diags
            .iter()
            .map(|d| (d.code.as_str(), d.item.as_str()))
            .collect();
        assert_eq!(got, [("E017", "m.test_n")]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Loops that never end: a plain test, a property test, and one that loops only in a rare
    /// branch, which shrinking would otherwise save.
    const SPIN: &str = "def test_spin():\n    while True:\n        pass\n\n\
                        def test_spin_p(n: int):\n    while True:\n        pass\n\n\
                        def test_spin_rare(a: int):\n    if a >= 1000 and a < 1010:\n        \
                        while True:\n            pass\n";

    #[test]
    fn a_test_that_never_returns_gets_the_budget_verdict_under_ub() {
        // The machine spends the interpreter's budget (R309): the budget verdict, as plain
        // `yan test` gives it, and no counterexample.
        let dir = package("spin", &[("m.yag", SPIN)]);
        let ub = run_ub(&dir, None, false, None).unwrap();
        assert!(ub.diags.is_empty(), "{:?}", ub.diags);
        let plain = crate::test::run(&dir, None, false, None, None).unwrap();
        for id in ["m.test_spin", "m.test_spin_p"] {
            assert_eq!(verdict(&ub, id), &Verdict::Budget, "{id}");
            assert_eq!(verdict(&plain, id), &Verdict::Budget, "{id}");
            let t = ub.tests.iter().find(|t| t.id == id).unwrap();
            assert_eq!(t.counterexample, None, "{id}");
        }
        assert!(!dir.join(".yan/examples").exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn a_fuzzed_case_that_never_returns_ends_with_the_budget_and_saves_nothing() {
        let dir = package("spin-fuzz", &[("m.yag", SPIN)]);
        for id in ["m.test_spin_p", "m.test_spin_rare"] {
            let opts = crate::fuzz::Opts {
                name: Some(id.into()),
                time: Some(std::time::Duration::from_secs(1)),
            };
            let r = crate::test::run_fuzz_ub(&dir, &opts, None).unwrap();
            assert!(r.diags.is_empty(), "{:?}", r.diags);
            assert_eq!(r.tests[0].verdict, Verdict::Budget, "{id}");
            assert_eq!(r.tests[0].counterexample, None, "{id}");
            assert!(r.fuzz[0].found.is_none(), "{id}");
            let plain = crate::test::run_fuzz(&dir, &opts).unwrap();
            assert_eq!(plain.tests[0].verdict, Verdict::Budget, "{id}");
        }
        assert!(!dir.join(".yan/found").exists() && !dir.join(".yan/examples").exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn only_selects_the_tests_that_run() {
        let dir = package("only", &[("ub/m.yn", DEAD)]);
        let r = run_ub(&dir, Some("ub.m.test_clean"), false, None).unwrap();
        let ids: Vec<&str> = r.tests.iter().map(|t| t.id.as_str()).collect();
        assert_eq!(ids, ["ub.m.test_clean"]);
        assert!(Path::new(&dir).join("ub/m.yn").is_file());
    }

    /// `int128` and `uint128` keys for [`a_missing_key_payload_is_one_on_both_engines`].
    const WIDE: &str = "def i(x: int128) -> int128:\n    return x\n\n\
        def u(x: uint128) -> uint128:\n    return x\n\n\
        def umax() -> uint128:\n    return 340282366920938463463374607431768211455\n\n";

    /// The `key_hash` of the missing key `key` of a `dict[key_ty, int]` holding `held`, on the
    /// interpreter and on the checked machine.
    fn missing_key_hashes(
        decls: &str,
        key_ty: &str,
        held: &str,
        key: &str,
    ) -> [yan_interp::Operand; 2] {
        let src = format!(
            "{decls}def test_k():\n    d: dict[{key_ty}, int] = {{}}\n    d[{held}] = 1\n    \
             v = d[{key}]\n    assert v == 1\n"
        );
        let (m, run_m) = engines_module(&src);
        let limits = yan_interp::Limits::default();
        let (mut out, mut spent) = (Vec::new(), 0);
        let hash = |r: Result<bool, Stop>| match r {
            Err(Stop::Panic(p)) if p.kind == "bounds" => p.fields[0].1.clone(),
            other => panic!("{src}: {other:?}"),
        };
        let interp = hash(yan_interp::test_metered(
            &run_m, &m, "test_k", limits, &mut out, &mut spent,
        ));
        let machine = hash(
            super::run(&m, "test_k", "m.yag", 0, None, limits)
                .unwrap_or_else(|e| panic!("{src} refused: {e:?}"))
                .result,
        );
        [interp, machine]
    }

    /// A `uint128` key hashes its value (#4174): two keys that differ, in either word or only
    /// past `2**127`, hash differently, and on both engines alike.
    #[test]
    fn uint128_keys_hash_their_value() {
        let keys = [
            "u(0)",
            "u(1)",
            "u(18446744073709551616)",
            "umax()",
            "half()",
        ];
        let decls = format!(
            "{WIDE}def half() -> uint128:\n    return 170141183460469231731687303715884105728\n\n"
        );
        let hashes: Vec<_> = keys
            .iter()
            .map(|k| {
                let [interp, machine] = missing_key_hashes(&decls, "uint128", "u(9)", k);
                assert_eq!(interp, machine, "{k}");
                interp
            })
            .collect();
        for (i, a) in hashes.iter().enumerate() {
            for (j, b) in hashes.iter().enumerate().skip(i + 1) {
                assert_ne!(a, b, "{} and {} hash alike", keys[i], keys[j]);
            }
        }
    }

    /// A missing dict or sorted-dict key panics `bounds` with one payload on the interpreter and
    /// on the checked machine of `yan test --ub`, for every kind of key: R884's `key_hash` over
    /// the key's canonical encoding, then `key_type`, its static type as Yan Core prints it
    /// (#4088).
    #[test]
    fn a_missing_key_payload_is_one_on_both_engines() {
        // (declarations, the dict and its entry, the missing key, the payload's `key_type`)
        let cases = [
            ("", "d = {1: 1}", "2", "i64"),
            ("", "d = {\"a\": 1}", "\"b\"", "Str"),
            ("", "d = {True: 1}", "False", "bool"),
            ("", "d = {b\"a\": 1}", "b\"b\"", "Bytes"),
            ("", "d = {(1, \"a\"): 1}", "(2, \"b\")", "Tuple(i64, Str)"),
            (
                "@derive(Eq, Hash)\nclass P:\n    x: int\n\n",
                "d = {P(x=1): 1}",
                "P(x=2)",
                "P",
            ),
            (
                "def b() -> char:\n    for c in \"b\".chars():\n        return c\n    return b()\n\n",
                "d: dict[char, int] = {}\n    for c in \"a\".chars():\n        d[c] = 1",
                "b()",
                "char",
            ),
            (
                "",
                "d: sorted_dict[int, int] = sorted_dict()\n    d[1] = 1",
                "2",
                "i64",
            ),
            (
                "",
                "d: sorted_dict[float, int] = sorted_dict()\n    d[1.5] = 1",
                "2.5",
                "f64",
            ),
            (
                "",
                "d: sorted_dict[str, int] = sorted_dict()\n    d[\"a\"] = 1",
                "\"b\"",
                "Str",
            ),
            (
                "",
                "d: sorted_dict[tuple[int, str], int] = sorted_dict()\n    d[(1, \"a\")] = 1",
                "(2, \"b\")",
                "Tuple(i64, Str)",
            ),
            // A `bigint` key, schema `g` (#4172): negative, zero and past 64 bits.
            (
                "",
                "d: dict[bigint, int] = {}\n    d[bigint(0)] = 1",
                "bigint(-2) ** 71",
                "bigint",
            ),
            (
                "",
                "d: dict[bigint, int] = {}\n    d[bigint(-1)] = 1",
                "bigint(0)",
                "bigint",
            ),
            (
                "",
                "d: sorted_dict[bigint, int] = sorted_dict()\n    d[bigint(2) ** 80] = 1",
                "bigint(-5)",
                "bigint",
            ),
            // The wide, time and civil keys (#4174): native code holds them in two or more
            // words, the interpreter as one value, and both encode the value.
            (
                WIDE,
                "d: dict[int128, int] = {}\n    d[i(0)] = 1",
                "i(-1267650600228229401496703205376)",
                "i128",
            ),
            (
                WIDE,
                "d: sorted_dict[int128, int] = sorted_dict()\n    d[i(0)] = 1",
                "i(5)",
                "i128",
            ),
            (
                WIDE,
                "d: dict[uint128, int] = {}\n    d[u(0)] = 1",
                "umax()",
                "u128",
            ),
            (
                WIDE,
                "d: sorted_dict[uint128, int] = sorted_dict()\n    d[u(0)] = 1",
                "u(7)",
                "u128",
            ),
            (
                "",
                "d: dict[Duration, int] = {}\n    d[Duration.seconds(1)] = 1",
                "Duration.seconds(-90) - Duration.millis(1)",
                "Duration",
            ),
            (
                "",
                "d: sorted_dict[Instant, int] = sorted_dict()\n    d[Instant.from_unix_seconds(0)] = 1",
                "Instant.from_unix_seconds(5)",
                "Instant",
            ),
            (
                "",
                "d: dict[PlainDate, int] = {}\n    d[PlainDate(2024, 1, 1)] = 1",
                "PlainDate(2024, 2, 29)",
                "PlainDate",
            ),
            (
                "",
                "d: sorted_dict[PlainTime, int] = sorted_dict()\n    d[PlainTime(0, 0)] = 1",
                "PlainTime(9, 5, 0, 500000000)",
                "PlainTime",
            ),
            (
                "",
                "d: dict[PlainDateTime, int] = {}\n    d[PlainDateTime(PlainDate(2024, 1, 1), PlainTime(0, 0))] = 1",
                "PlainDateTime(PlainDate(2024, 2, 29), PlainTime(9, 5))",
                "PlainDateTime",
            ),
            (
                "",
                "d: dict[Period, int] = {}\n    d[Period(days=1)] = 1",
                "Period(years=-1, months=-2, weeks=-3, days=-4)",
                "Period",
            ),
            (
                "",
                "d: dict[TimeZone, int] = {}\n    d[TimeZone.utc()] = 1",
                "TimeZone(\"America/New_York\")",
                "TimeZone",
            ),
            (
                "",
                "d: dict[tuple[Duration, PlainDate], int] = {}\n    d[(Duration.seconds(1), PlainDate(2024, 1, 1))] = 1",
                "(Duration.seconds(2), PlainDate(1999, 12, 31))",
                "Tuple(Duration, PlainDate)",
            ),
            // A module's own records of std names keep their own layout and encode by their
            // fields (R1417, #4182 review): an `id` of 0 is no zone, an `ns` past a day no time.
            (
                "@derive(Eq, Hash)\nclass TimeZone:\n    id: int\n\n",
                "d = {TimeZone(id=0): 1}",
                "TimeZone(id=7)",
                "TimeZone",
            ),
            (
                "@derive(Eq, Hash)\nclass PlainTime:\n    ns: int\n\n",
                "d = {PlainTime(ns=-1): 1}",
                "PlainTime(ns=100000000000000)",
                "PlainTime",
            ),
            // A std record of them: its instant, wall-clock reading and zone.
            (
                "def z(h: int) -> ZonedDateTime:\n    return PlainDateTime(PlainDate(2024, 2, 29), \
                 PlainTime(h, 5)).in_zone(TimeZone(\"America/New_York\"), Disambiguation.Compatible())\n\n",
                "d: dict[ZonedDateTime, int] = {}\n    d[z(1)] = 1",
                "z(2)",
                "ZonedDateTime",
            ),
        ];
        let payload = |r: Result<bool, Stop>, how: &str| match r {
            Err(Stop::Panic(p)) if p.kind == "bounds" => p.fields,
            other => panic!("{how}: {other:?}"),
        };
        for (decls, dict, key, ty) in cases {
            let src =
                format!("{decls}def test_k():\n    {dict}\n    v = d[{key}]\n    assert v == 1\n");
            let (m, run_m) = engines_module(&src);
            let limits = yan_interp::Limits::default();
            let (mut out, mut spent) = (Vec::new(), 0);
            let interp =
                yan_interp::test_metered(&run_m, &m, "test_k", limits, &mut out, &mut spent);
            let interp = payload(interp, &src);
            let ran = super::run(&m, "test_k", "m.yag", 0, None, limits)
                .unwrap_or_else(|e| panic!("{src} refused: {e:?}"));
            let machine = payload(ran.result, &src);
            assert_eq!(interp, machine, "{src}");
            let names: Vec<_> = interp.iter().map(|(n, _)| n.as_str()).collect();
            assert_eq!(names, ["key_hash", "key_type"], "{src}");
            assert_eq!(interp[1].1, yan_interp::Operand::Type(ty.into()), "{src}");
            assert!(
                matches!(interp[0].1, yan_interp::Operand::Int(h) if (0..=u64::MAX.into()).contains(&h)),
                "{src}"
            );
        }
    }

    /// The checked module of `src`, a `.yag` module `m`, and its interpreter module.
    fn engines_module(src: &str) -> (y::Module, y::Module) {
        let mut db = yan_db::Database::new(false, false);
        let f = db.file(Path::new("m.yag"), src);
        let Ok(yan_db::Loaded::Ready(m, _, _)) = yan_db::load(&db, f) else {
            panic!(
                "m.yag does not load: {:?}",
                yan_db::load(&db, f).as_ref().err()
            );
        };
        let m = m.clone();
        let run_m = yan_opt::interp_module("m", &m).expect("drops elaborate");
        (m, run_m)
    }

    /// How test `fname` of `m` ends on the interpreter and on the checked machine under `limits`,
    /// a property test with `cases` cases from seed 7: `pass`, `fail` or the budget's name; and the
    /// steps the interpreter spent.
    fn verdicts(
        (m, run_m): &(y::Module, y::Module),
        fname: &str,
        cases: Option<u32>,
        limits: yan_interp::Limits,
    ) -> (String, String, u64) {
        fn named(r: Result<bool, Stop>) -> String {
            match r {
                Ok(true) => "pass".into(),
                Ok(false) => "fail".into(),
                Err(Stop::Limit(l)) => l.into(),
                Err(e) => format!("{e:?}"),
            }
        }
        let (mut out, mut spent) = (Vec::new(), 0);
        let interp = match cases {
            None => yan_interp::test_metered(run_m, m, fname, limits, &mut out, &mut spent),
            Some(n) => {
                let p = yan_interp::test_prop(
                    run_m,
                    m,
                    fname,
                    limits,
                    &mut out,
                    &mut spent,
                    None,
                    7,
                    n,
                    &[],
                );
                crate::test::property_result(p).0
            }
        };
        let c = cases.map(|budget| super::Cases {
            seed: 7,
            budget,
            replay: &[],
        });
        let ran = super::run(m, fname, "m.yag", 0, c, limits)
            .unwrap_or_else(|e| panic!("{fname} refused: {e:?}"));
        assert_eq!(ran.ub, None, "{fname}");
        (named(interp), named(ran.result), spent)
    }

    #[test]
    fn the_machine_allows_the_nested_calls_the_interpreter_allows() {
        // The interpreter enters a test at depth 0 and stops at call 1,001 below it (R309); a
        // property test's body is entered the same way after its arguments are drawn (#4109).
        let src = "def down(n: int) -> int:\n    if n == 0:\n        return 0\n    \
                   return down(n - 1)\n\n\
                   def test_at():\n    assert down(999) == 0\n\n\
                   def test_past():\n    assert down(1000) == 0\n\n\
                   def test_p_at(k: int):\n    assert down(999) == 0\n\n\
                   def test_p_past(k: int):\n    assert down(1000) == 0\n\n\
                   def test_h_at() uses rand:\n    assert down(999) == 0\n\n\
                   def test_h_past() uses rand:\n    assert down(1000) == 0\n";
        let m = engines_module(src);
        let limits = yan_interp::Limits::default();
        for (fname, cases, want) in [
            ("test_at", None, "pass"),
            ("test_past", None, "depth"),
            ("test_p_at", Some(3), "pass"),
            ("test_p_past", Some(3), "depth"),
            ("test_h_at", None, "pass"),
            ("test_h_past", None, "depth"),
        ] {
            let (interp, machine, _) = verdicts(&m, fname, cases, limits);
            assert_eq!(interp, want, "{fname} on the interpreter");
            assert_eq!(machine, want, "{fname} on the machine");
        }
    }

    #[test]
    fn a_test_that_can_fail_has_the_depth_of_one_that_cannot() {
        // The lowering wraps a `main` that can fail, and the wrapper's call of it is no call of
        // the program (#4122).
        let src = "class Bad:\n    n: int\n\n\
                   def down(n: int) -> int:\n    if n == 0:\n        return 0\n    \
                   return down(n - 1)\n\n\
                   def need(n: int) -> int fail Bad:\n    if n < 0:\n        fail Bad(n)\n    return n\n\n\
                   def test_at() -> None fail Bad:\n    assert down(need(999)?) == 0\n\n\
                   def test_past() -> None fail Bad:\n    assert down(need(1000)?) == 0\n";
        let m = engines_module(src);
        for (fname, want) in [("test_at", "pass"), ("test_past", "depth")] {
            let (interp, machine, _) = verdicts(&m, fname, None, yan_interp::Limits::default());
            assert_eq!(interp, want, "{fname} on the interpreter");
            assert_eq!(machine, want, "{fname} on the machine");
        }
    }

    #[test]
    fn a_walk_over_a_long_chain_charges_neither_depth_nor_steps() {
        // Showing, comparing, copying and dropping a chain calls a function for each link in MIR,
        // and the interpreter does all of it in the call that asks (#4122).
        let src = "type Node = End(z: int) | Cons(value: int, next: Node)\n\n\
                   def chain(n: int) -> Node:\n    head: Node = End(0)\n    \
                   for i in range(n):\n        head = Cons(i, head)\n    return head\n\n\
                   def test_chain():\n    c = chain(2000)\n    d = c.copy()\n    \
                   assert c == d\n    assert len(f\"{c}\") > 2000\n";
        let m = engines_module(src);
        let (interp, machine, spent) =
            verdicts(&m, "test_chain", None, yan_interp::Limits::default());
        assert_eq!((&*interp, &*machine), ("pass", "pass"));
        for (steps, want) in [(spent, "pass"), (spent - 1, "steps")] {
            let limits = yan_interp::Limits {
                steps,
                ..yan_interp::Limits::default()
            };
            let (interp, machine, _) = verdicts(&m, "test_chain", None, limits);
            assert_eq!(interp, want, "{steps} steps on the interpreter");
            assert_eq!(machine, want, "{steps} steps on the machine");
        }
    }

    #[test]
    fn generating_a_case_charges_the_steps_the_interpreter_charges() {
        // The interpreter draws with no step budget of its own: a case charges one step and one
        // for each value and element drawn (`yan_core::arbitrary::kind::STEP`), so the machine
        // passes with exactly the steps the interpreter spent and stops one short (#4109).
        let src = "def test_gen(xss: list[list[int]], s: str):\n    pass\n";
        let m = engines_module(src);
        let (_, _, spent) = verdicts(&m, "test_gen", Some(20), yan_interp::Limits::default());
        assert!(spent > 100, "{spent}");
        for (steps, want) in [(spent, "pass"), (spent - 1, "steps")] {
            let limits = yan_interp::Limits {
                steps,
                ..yan_interp::Limits::default()
            };
            let (interp, machine, _) = verdicts(&m, "test_gen", Some(20), limits);
            assert_eq!(interp, want, "{steps} steps on the interpreter");
            assert_eq!(machine, want, "{steps} steps on the machine");
        }
    }

    #[test]
    fn an_allocation_after_the_last_step_counts_against_a_finite_heap() {
        // The interpreter checks a text's allocation before making it and the heap when the test
        // returns, so an allocation after the last step is still past the budget; the machine
        // checks after each runtime call and at its entry's return (#4109).
        // Twenty doublings of an 8-byte text, 8 MiB, with no call or loop: no step after the
        // test's entry.
        let doubled = "    s = s + s\n".repeat(20);
        let src = format!(
            "def test_big():\n    s = \"abcdefgh\"\n{doubled}    assert len(s) > 0\n\n\
             def test_p_big(k: int):\n    s = \"abcdefgh\"\n{doubled}    assert len(s) > 0\n"
        );
        let m = engines_module(&src);
        let limits = yan_interp::Limits {
            heap: 1 << 20,
            ..yan_interp::Limits::default()
        };
        // As `main` does.
        yan_rt::heap::count();
        for (fname, cases) in [("test_big", None), ("test_p_big", Some(1))] {
            let (interp, machine, _) = verdicts(&m, fname, cases, limits);
            assert_eq!(interp, "heap", "{fname} on the interpreter");
            assert_eq!(machine, "heap", "{fname} on the machine");
        }
    }
}
