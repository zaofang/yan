//! `bench_` functions (R307, R309): run one nullary function repeatedly on the interpreter, with
//! the module compiled once, counting each run's abstract steps and timing each run's call alone.

use std::io::Write;
use std::time::{Duration, Instant};

use yan_core::ast::Module;

use crate::{Limits, Mode, R, compile, entry_in};

/// What [`bench`] measured.
pub struct Bench {
    /// The first run's result: `Ok(true)` when it returned normally. Later runs that end
    /// differently replace it.
    pub result: R<bool>,
    /// The abstract steps of each run, the first one included.
    pub steps: Vec<u64>,
    /// The wall time of each timed run: every run after the first, which warms up.
    pub times: Vec<Duration>,
}

/// Run `fn f` of `m` once to count and warm up, writing what it prints to `out`, then, if it
/// returned normally, `samples(first run's time)` more times with their output discarded. Each
/// run gets fresh capabilities and `limits`, as a test does; only the call is timed, not
/// compiling the module or binding its arguments.
pub fn bench(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    samples: &(dyn Fn(Duration) -> u32 + Sync),
) -> Bench {
    let crashed = || Bench {
        result: crate::unsupported("the interpreter crashed"),
        steps: Vec::new(),
        times: Vec::new(),
    };
    let debug_mode = yan_rt::panic_text::Mode::here();
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                debug_mode.enter(|| measure(m, written, f, limits, out, samples))
            })
            .expect("spawn the bench thread")
            .join()
            .unwrap_or_else(|_| crashed())
    })
}

/// One run of `fn f` as a bench counts it: fresh capabilities under `limits`, with the result,
/// the abstract steps the call took and its wall time. `yan profile --bench` runs the same call
/// (R307), so its count is the bench's.
pub(crate) fn once(
    m: &Module,
    program: compile::Program,
    f: &str,
    limits: Limits,
    out: &mut dyn Write,
) -> (R<bool>, u64, Duration) {
    let mut spent = 0;
    let start = Instant::now();
    let r = entry_in(
        m,
        program,
        f,
        out,
        Some(limits),
        Vec::new(),
        &mut spent,
        Mode::Run,
        &mut None,
    );
    (r.map(|r| r.is_ok()), spent, start.elapsed())
}

fn measure(
    m: &Module,
    written: &Module,
    f: &str,
    limits: Limits,
    out: &mut (dyn Write + Send),
    samples: &(dyn Fn(Duration) -> u32 + Sync),
) -> Bench {
    let program = match compile::compile_for(
        m,
        written,
        None,
        yan_core::build_mode::BuildMode::CheckedAll,
    ) {
        Ok(program) => program,
        Err(e) => {
            return Bench {
                result: crate::unsupported(e.to_string()),
                steps: Vec::new(),
                times: Vec::new(),
            };
        }
    };
    let run = |out: &mut dyn Write| once(m, program.clone(), f, limits, out);
    let (result, steps, first) = run(out);
    let mut b = Bench {
        result,
        steps: vec![steps],
        times: Vec::new(),
    };
    if !matches!(b.result, Ok(true)) {
        return b;
    }
    for _ in 0..samples(first) {
        let (r, steps, took) = run(&mut std::io::sink());
        b.steps.push(steps);
        b.times.push(took);
        if !matches!(r, Ok(true)) {
            b.result = r;
            break;
        }
    }
    b
}
