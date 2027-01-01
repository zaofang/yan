//! `yan --backend cranelift test` (RFC 0128 D6): the tests of a module run as native code. They
//! are built into one executable, whose entry asks which test to run, and each test, or each case
//! of a property test, is a process of its own: a panic ends the process and nothing else. The
//! process and this runner talk over a socket pair ([`yan_rt::testhost`]), so a verdict never
//! rests on what the test printed.

use std::collections::HashMap;
use std::io::Read;
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::time::{Duration, Instant};

use yan_core::ast::{self as y, ItemKind};
use yan_interp::explore::{Explorer, Policy, Schedule};
use yan_interp::{Drawing, End, Stop};
use yan_rt::explore;
use yan_rt::panic_text::ASSUME_OUTSIDE;
use yan_rt::testhost::{self, Message};

use crate::ubtest::{self, Cases, Named, Ran, Refused};

const NATIVE: Named = Named {
    place: "in native code",
    owner: "one that native code binds",
};

/// How long a test that is no I/O test may run, all the cases of a property test together:
/// native code counts no steps (R309).
pub(crate) const LIMIT: Duration = Duration::from_secs(60);

/// The panic kind of a process that did not say how its test ended, which no panic has.
const DIED: &str = "died";

/// How often the runner looks whether a silent process has ended.
const LOOK: Duration = Duration::from_millis(50);

/// What the process did whose C code wrote to a descriptor of the runtime.
const STRAY: &str = "wrote to the channel of the test runner";

/// How long the output of a test may stay silent once its process has ended: a daemon that the
/// test started may hold it open.
const SILENCE: Duration = Duration::from_secs(1);

/// The tests of one module, built.
pub(crate) struct Tests {
    /// The executable and its directory; none where no test can run.
    exe: Option<(tempfile::TempDir, PathBuf)>,
    /// The number of each test in the executable.
    numbers: HashMap<String, u64>,
    /// Why each of the other tests does not run.
    refused: HashMap<String, Refused>,
    /// What a type without a generator is, by index.
    missing: Rc<[String]>,
}

/// Builds the tests `names`, functions of `m`, the checked module of `file`. A test that native
/// code cannot run is left out of the executable, with its reason.
/// With `explore`, tasks have the scheduling points of `yan test --explore`.
pub(crate) fn build(
    m: &y::Module,
    names: &[String],
    file: &str,
    explore: bool,
) -> Result<Tests, String> {
    let object = |names: &[String]| object(m, names, file, explore);
    let mut refused = HashMap::new();
    let built = match object(names) {
        Ok(o) => Some((o, names.to_vec())),
        Err(Refused::Fault(why)) => return Err(why),
        Err(why) => {
            // One test's reason names a construct, not the test, so each is built alone.
            let mut runs = Vec::new();
            if let [name] = names {
                refused.insert(name.clone(), why);
            } else {
                for name in names {
                    match object(std::slice::from_ref(name)) {
                        Ok(_) => runs.push(name.clone()),
                        Err(Refused::Fault(why)) => return Err(why),
                        Err(why) => _ = refused.insert(name.clone(), why),
                    }
                }
            }
            match runs.is_empty() {
                true => None,
                false => match object(&runs) {
                    Ok(o) => Some((o, runs)),
                    Err(why) => return Err(format!("{file}: its tests build alone only: {why:?}")),
                },
            }
        }
    };
    let Some(((object, missing), runs)) = built else {
        return Ok(Tests {
            exe: None,
            numbers: HashMap::new(),
            refused,
            missing: Rc::new([]),
        });
    };
    let dir = crate::scratch::private("yan-test-").map_err(|e| format!("test scratch: {e}"))?;
    let root = (dir.path().canonicalize()).map_err(|e| format!("{}: {e}", dir.path().display()))?;
    let exe = crate::build::host_executable(&object, &root)?;
    Ok(Tests {
        exe: Some((dir, exe)),
        numbers: runs.into_iter().zip(0..).collect(),
        refused,
        missing: missing.into(),
    })
}

/// The object code of a program that runs one of the tests `names` of `m`, and the reasons of its
/// missing generators.
fn object(
    m: &y::Module,
    names: &[String],
    file: &str,
    explore: bool,
) -> Result<(Vec<u8>, Vec<String>), Refused> {
    let (module, missing) = program(m, names)?;
    let unsupported = |what: String| match what.ends_with(NATIVE.place) {
        true => Refused::Unsupported(what),
        false => Refused::Unsupported(format!("{what} {}", NATIVE.place)),
    };
    let optimized = yan_opt::optimize(file, &module).map_err(|e| match e {
        yan_opt::Error::Diag(d) => Refused::Diag(d),
        yan_opt::Error::Unsupported(w) => unsupported(w),
    })?;
    let lower = match explore {
        true => yan_mir::lower_explored,
        false => yan_mir::lower_property_case,
    };
    let (program, _) =
        lower(&optimized, &module, Default::default()).map_err(|r| match r.code {
            Some(code) => {
                let at = r.at.unwrap_or_default();
                Refused::Diag(Box::new(yan_diag::Diagnostic::error(
                    code, file, at, "", r.what,
                )))
            }
            None => unsupported(r.what),
        })?;
    let object = yan_cg_cranelift::compile_object(&program).map_err(unsupported)?;
    Ok((object, missing))
}

fn is_property(def: &y::FnDef) -> bool {
    (def.params.iter()).any(|p| matches!(p, y::Param::Value { .. }))
}

/// A copy of `m` whose `main` runs the test that it is told to, of `names` by number. A copy of
/// the test binds its test handlers, and its entry draws its arguments and reports its failure.
fn program(m: &y::Module, names: &[String]) -> Result<(y::Module, Vec<String>), Refused> {
    let mut m = m.clone();
    crate::own_main::set_aside(&mut m);
    let mut defs = Vec::new();
    for name in names {
        let item = (m.items.iter().rev())
            .find(|it| matches!(&it.kind, ItemKind::Fn(d) if d.path.join(".") == *name))
            .ok_or_else(|| Refused::Fault(format!("no function `{name}` to test")))?;
        let ItemKind::Fn(def) = &item.kind else {
            unreachable!("found as a function")
        };
        defs.push((item, def));
    }
    let params: Vec<_> = (defs.iter())
        .flat_map(|(item, _)| yan_core::arbitrary::params(item))
        .collect();
    let arb = (!params.is_empty())
        .then(|| yan_core::arbitrary::derive(&m, &params))
        .transpose()
        .map_err(|e| Refused::Unsupported(format!("{e} {}", NATIVE.place)))?;
    let mut generators = arb.as_ref().map_or(&[][..], |a| &a.params);

    let mut added = Vec::new();
    let mut caps: Vec<(String, String)> = Vec::new();
    let mut picks = String::new();
    for (i, (item, def)) in defs.iter().enumerate() {
        let mut test = (*def).clone();
        test.path = vec![format!("_yan_test_{i}")];
        ubtest::bind_handlers(&mut test, &NATIVE)?;
        let drawn = ubtest::draws(&test, generators, &NATIVE)?;
        if is_property(def) {
            let values = |p: &&y::Param| matches!(p, y::Param::Value { .. });
            generators = &generators[def.params.iter().filter(values).count()..];
        }
        added.push(ubtest::entry(&entry(i, &test, &drawn))?);
        added.push(y::Item {
            kind: ItemKind::Fn(test),
            ..(*item).clone()
        });
        // The same capability under two names is one in `main`.
        let passed: Vec<String> = (drawn.caps.iter())
            .map(|(_, ty)| match caps.iter().find(|(_, t)| t == ty) {
                Some((given, _)) => format!("cap {given}"),
                None => {
                    caps.push((format!("_yan_cap_{}", caps.len()), ty.clone()));
                    format!("cap {}", caps.last().expect("one pushed").0)
                }
            })
            .collect();
        picks.push_str(&format!(
            "    let _yan_is_{i}: bool = eq_u64(let _yan_k, let {i})\n    \
             if _yan_is_{i} {{\n        _yan_case_{i}({})\n    }}\n",
            passed.join(", ")
        ));
    }
    added.push(ubtest::entry(&format!(
        "fn main({}) -> Unit {{\n    let _yan_k: u64 = prop_choice(let {}, let {})\n{picks}    \
         ret ()\n}}\n",
        ubtest::cap_params(&caps),
        testhost::TEST,
        names.len(),
    ))?);
    m.items.extend(added);
    if let Some(a) = &arb {
        ubtest::add_generators(&mut m, a, &NATIVE)?;
    }
    Ok((m, arb.map_or_else(Vec::new, |a| a.missing)))
}

/// The entry of `test`, which is number `i`: it draws the arguments, calls the test, and says
/// whether it failed.
fn entry(i: usize, test: &y::FnDef, drawn: &ubtest::Draws) -> String {
    let (ret, args) = (yan_core::type_text(&test.ret), &drawn.args);
    let call = match &test.fail {
        None => format!("    let _yan_r: {ret} = _yan_test_{i}({args})\n"),
        Some(e) => format!(
            "    let _yan_r: Result[{ret}, {}] = try _yan_test_{i}({args})\n    \
             match _yan_r {{\n        Ok {{ value: _ }} => {{\n        }}\n        Err {{ error: _ }} => {{\n            \
             let _yan_f: u64 = prop_choice(let {}, let 0)\n        }}\n    }}\n",
            yan_core::type_text(e),
            testhost::FAILED,
        ),
    };
    format!(
        "fn _yan_case_{i}({}) -> Unit {{\n{}{call}    \
         let _yan_d: u64 = prop_choice(let {}, let 0)\n    ret ()\n}}\n",
        ubtest::cap_params(&drawn.caps),
        drawn.lines,
        testhost::RETURNED,
    )
}

/// How a test's process ended.
enum Ended {
    Returned(Result<bool, Stop>),
    Discarded,
    Overrun,
}

/// One run of test `number` of `exe`: its choices, if it draws any, come from `drawing`, and
/// `score` gets its highest `target`. An `explorer` chooses which task runs next.
fn process(
    exe: &PathBuf,
    number: u64,
    until: Instant,
    drawing: &mut Drawing,
    score: &mut Option<f64>,
    mut explorer: Option<&mut Explorer>,
) -> std::io::Result<(Ended, Vec<u8>)> {
    let (mut host, theirs) = UnixStream::pair()?;
    let mut child = Command::new(exe)
        .stdin(Stdio::from(OwnedFd::from(theirs)))
        .stdout(Stdio::piped())
        // Of its own, so that the processes that the test leaves behind end with it.
        .process_group(0)
        .spawn()?;
    let mut stdout = child.stdout.take().expect("a piped output");
    let (printed, output) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut part = [0; 1 << 16];
        while let Ok(n @ 1..) = stdout.read(&mut part)
            && printed.send(part[..n].to_vec()).is_ok()
        {}
    });
    let panic = |kind: &str, message: String| {
        Ended::Returned(Err(ubtest::panic(kind, message, Vec::new())))
    };
    // Whether the test returned, and whether its process had ended at the last look.
    let (mut returned, mut gone) = (false, false);
    // None when the process ended by itself.
    let said = loop {
        let left = until.saturating_duration_since(Instant::now());
        if left.is_zero() {
            break Some(Ended::Returned(Err(Stop::Limit("time"))));
        }
        use std::io::ErrorKind::{
            ConnectionReset, InvalidData, TimedOut, UnexpectedEof, WouldBlock,
        };
        // A process that the test left behind holds the channel open, so its end is no sign.
        host.set_read_timeout(Some(left.min(LOOK)))?;
        let mut tag = [0];
        match host.read(&mut tag) {
            Ok(0) => break None,
            Ok(_) => {}
            Err(e) if e.kind() == ConnectionReset => break None,
            Err(e) if matches!(e.kind(), TimedOut | WouldBlock) => {
                if gone {
                    break None;
                }
                gone = child.try_wait()?.is_some();
                continue;
            }
            Err(e) => return Err(e),
        }
        host.set_read_timeout(Some(left))?;
        let answer = match Message::read(&mut (&tag[..]).chain(&host)) {
            Ok(None) => break None,
            Err(e) if e.kind() == ConnectionReset => break None,
            Err(e)
                if matches!(
                    e.kind(),
                    InvalidData | UnexpectedEof | TimedOut | WouldBlock
                ) =>
            {
                break Some(panic(DIED, STRAY.into()));
            }
            Err(e) => return Err(e),
            Ok(Some(Message::Choice(testhost::TEST, _))) => {
                // The runner named the build for this test.
                let mode = match &explorer {
                    None => explore::OFF,
                    Some(e) if e.every_step() => explore::EVERY_STEP,
                    Some(_) => explore::ON,
                };
                let build = yan_rt::tracewire::build();
                let _ = testhost::write_start(&mut host, number, mode, &build);
                continue;
            }
            Ok(Some(Message::Choice(kind, bound))) => match drawing.choice(kind, bound) {
                Ok(_) if drawing.overrun() => break Some(Ended::Overrun),
                Ok(c) => c,
                Err(stop) => break Some(Ended::Returned(Err(stop))),
            },
            Ok(Some(Message::Target(s))) => match yan_interp::target_score(*score, s) {
                Ok(best) => {
                    *score = Some(best);
                    0
                }
                Err(why) => break Some(panic("contract", why)),
            },
            Ok(Some(Message::Tasks(block, tasks))) if let Some(e) = &mut explorer => {
                e.entered(block, tasks as usize);
                continue;
            }
            Ok(Some(Message::Pick(block, runnable, last)))
                if let Some(i) =
                    (explorer.as_mut()).and_then(|e| e.pick(block, &runnable, last)) =>
            {
                i as u64
            }
            Ok(Some(Message::Tasks(..) | Message::Pick(..))) => {
                break Some(panic(DIED, STRAY.into()));
            }
            Ok(Some(Message::Discarded)) => break Some(Ended::Discarded),
            Ok(Some(Message::Failed)) => break Some(Ended::Returned(Ok(false))),
            // What runs at the exit of the process may still fail.
            Ok(Some(Message::Returned)) => {
                returned = true;
                continue;
            }
            Ok(Some(Message::Panic(kind, message))) => break Some(panic(&kind, message)),
        };
        // A process that ended meanwhile is seen at the next read.
        let _ = std::io::Write::write_all(&mut host, &answer.to_le_bytes());
    };
    if said.is_none() {
        child.wait()?;
    }
    // After a last word the process has nothing more to print: each one follows a flush.
    testhost::end(child.id());
    let status = child.wait()?;
    let mut out = Vec::new();
    while let left = until.saturating_duration_since(Instant::now())
        && let Ok(part) = output.recv_timeout(SILENCE.min(left.max(Duration::from_millis(10))))
    {
        out.extend(part);
    }
    let ended = said.unwrap_or_else(|| match returned && status.success() {
        true => Ended::Returned(Ok(true)),
        false => panic(DIED, format!("ended with {status}")),
    });
    Ok((ended, out))
}

/// The processes of one property test as the engine of its cases.
struct Engine<'a> {
    exe: &'a PathBuf,
    number: u64,
    until: Instant,
    missing: Rc<[String]>,
    /// The test's module and name, from which the reported case's arguments are shown.
    m: &'a y::Module,
    fname: &'a str,
    bounds: Vec<u64>,
    /// A case that could not be run at all: a tool failure.
    fault: Option<String>,
}

impl yan_interp::Engine for Engine<'_> {
    fn run(
        &mut self,
        prefix: &[u64],
        rng: Option<yan_rt::rand::ChaCha8>,
        args: Option<&mut Vec<String>>,
        out: &mut Vec<u8>,
        _: Option<&mut yan_rt::cov::Trace>,
    ) -> yan_interp::Ran {
        let mut drawing = Drawing::new(prefix, rng, self.missing.clone());
        let mut score = None;
        let ran = process(
            self.exe,
            self.number,
            self.until,
            &mut drawing,
            &mut score,
            None,
        );
        let (drawn, bounds) = drawing.finish();
        self.bounds = bounds;
        let end = match ran {
            Ok((ended, printed)) => {
                out.extend(printed);
                match ended {
                    Ended::Returned(r) => End::Returned(r),
                    Ended::Discarded => End::Discarded,
                    Ended::Overrun => {
                        return yan_interp::Ran {
                            end: End::Overrun,
                            drawn: Vec::new(),
                            score: None,
                            fired: Vec::new(),
                        };
                    }
                }
            }
            Err(e) => {
                self.fault.get_or_insert(e.to_string());
                End::Returned(Err(Stop::Unsupported("a process for the test".into())))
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

/// One run of a test under the explorer.
pub(crate) struct Explored {
    pub result: Result<bool, Stop>,
    /// How its process ended, when it ended without saying what the test came to.
    pub died: Option<String>,
    pub output: Vec<u8>,
    pub schedule: Schedule,
}

impl Tests {
    /// Whether test `fname` was built, so that it runs.
    pub(crate) fn has(&self, fname: &str) -> bool {
        self.numbers.contains_key(fname)
    }

    /// One run of test `fname`, built for the explorer, under `policy`.
    pub(crate) fn explore(&self, fname: &str, policy: Policy) -> Result<Explored, String> {
        let (_, exe) = self.exe.as_ref().expect("a test that was built");
        let mut explorer = Explorer::new(policy);
        let until = Instant::now() + LIMIT;
        let (ended, output) = process(
            exe,
            self.numbers[fname],
            until,
            &mut Drawing::new(&[], None, self.missing.clone()),
            &mut None,
            Some(&mut explorer),
        )
        .map_err(|e| format!("running the test: {e}"))?;
        let (result, died) = match ended {
            Ended::Returned(Err(Stop::Panic(p))) if p.kind == DIED => (Ok(false), Some(p.message)),
            Ended::Returned(r) => (r, None),
            // It has no case to discard.
            _ => {
                let p = ubtest::panic("assert", ASSUME_OUTSIDE.into(), Vec::new());
                (Err(p), None)
            }
        };
        Ok(Explored {
            result,
            died,
            output,
            schedule: explorer.schedule(),
        })
    }

    /// Runs test `fname` of `m`, a property test over `cases`, for `limit` at most.
    pub(crate) fn run(
        &mut self,
        m: &y::Module,
        fname: &str,
        cases: Option<Cases>,
        limit: Duration,
    ) -> Result<Ran, Refused> {
        if let Some(why) = self.refused.remove(fname) {
            return Err(why);
        }
        let fault = |e: String| Refused::Fault(format!("running the test: {e}"));
        let (Some((_, exe)), Some(&number)) = (&self.exe, self.numbers.get(fname)) else {
            return Err(fault("it was not built".into()));
        };
        let until = Instant::now() + limit;
        let missing = || self.missing.clone();
        let (result, output, counterexample, gave_up) = match cases {
            None => {
                let mut drawing = Drawing::new(&[], None, missing());
                let (ended, out) = process(exe, number, until, &mut drawing, &mut None, None)
                    .map_err(|e| fault(e.to_string()))?;
                let r = match ended {
                    Ended::Returned(r) => r,
                    // It has no case to discard.
                    _ => Err(ubtest::panic("assert", ASSUME_OUTSIDE.into(), Vec::new())),
                };
                (r, out, None, None)
            }
            Some(c) => {
                let mut engine = Engine {
                    exe,
                    number,
                    until,
                    missing: missing(),
                    m,
                    fname,
                    bounds: Vec::new(),
                    fault: None,
                };
                let mut out = Vec::new();
                let p = yan_interp::run_prop(&mut engine, &mut out, c.seed, c.budget, c.replay);
                if let Some(e) = engine.fault {
                    return Err(fault(e));
                }
                let gave_up = p.gave_up.then_some(c.budget);
                let (result, _, witness) = crate::test::property_result(p);
                (result, out, witness, gave_up)
            }
        };
        let (result, died) = match result {
            Err(Stop::Panic(p)) if p.kind == DIED => (Ok(false), Some(p.message)),
            Err(Stop::Unsupported(what)) => {
                return Err(Refused::Unsupported(format!("{what} {}", NATIVE.place)));
            }
            r => (r, None),
        };
        Ok(Ran {
            result,
            ub: None,
            died,
            output: String::from_utf8_lossy(&output).into_owned(),
            leaks: Vec::new(),
            counterexample,
            gave_up,
        })
    }
}
