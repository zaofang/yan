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

/// The capabilities a test binds to the test handler set (7.3), which the checked interpreter
/// does not provide: it binds the live handlers only.
const TEST_HANDLERS: [&str; 3] = ["rand", "env", "proc"];

/// Run test function `fname` of `m` (the checked module, before drop elaboration) on the checked
/// interpreter, its run seeded with `seed` (R1104). `file` names the module in messages. A
/// construct the machine cannot run yet is an error, never a verdict (8.3, law 13).
pub(crate) fn run(m: &y::Module, fname: &str, file: &str, seed: u64) -> Result<Ran, String> {
    let entry = entry_module(m, fname)?;
    let module = yan_opt::optimize(file, &entry).map_err(|e| match e {
        yan_opt::Error::Diag(d) => d.render_line(None),
        yan_opt::Error::Unsupported(w) => format!("not supported yet: {w} in native code"),
    })?;
    let program = yan_mir::lower_located(&module)
        .map(|(p, _)| p)
        .map_err(|r| {
            format!(
                "not supported yet: {} on the checked interpreter (6.7)",
                r.what
            )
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
            return Err(format!(
                "not supported yet: {what} on the checked interpreter (6.7)"
            ));
        }
        Err(yan_machine::Stop::Fault(what)) => return Err(format!("machine fault: {what}")),
    };
    Ok(Ran {
        result,
        ub,
        output,
        leaks,
    })
}

/// A copy of `m` whose `main` is test function `fname`.
fn entry_module(m: &y::Module, fname: &str) -> Result<y::Module, String> {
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
        .ok_or_else(|| format!("no function `{fname}` to test"))?;
    if let Some(cap) = def.params.iter().find_map(|p| match p {
        y::Param::Cap { name, .. } if TEST_HANDLERS.contains(&name.as_str()) => Some(name),
        _ => None,
    }) {
        return Err(format!(
            "not supported yet: `{fname}` uses `{cap}`, which a test binds to the test handler \
             set (7.3), and the checked interpreter binds live handlers only"
        ));
    }
    def.path = vec!["main".to_owned()];
    Ok(m)
}
