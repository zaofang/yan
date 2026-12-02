//! `yan profile` (18.4, R307) on the interpreter.
//!
//! `--count` attributes abstract steps, the counter `yan test --bench` gates on
//! ([`crate::bench::COUNTER`]), to items and tasks, self and inclusive, as callgrind attributes
//! instructions; `--diff REV` reports each item's change from another revision of the program, as
//! `pprof -diff_base` does. Without `--count` the profile is of wall time: the run's on-CPU and
//! off-CPU time, the off-CPU time split by capability operation and call site. Hardware counters
//! on native code (M2a) and `--causal` (M2b) are refused.

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

use yan_db::Database;
use yan_diag::Span;
use yan_interp::prof::{ItemCount, Profile};

use crate::debug::rev_file;
use crate::{checked, interp_module, print_diags, run_exit, tool_failure, touches_raw_memory};

/// What `yan profile` was asked for.
pub struct Opts<'a> {
    pub file: &'a Path,
    /// Whether `--backend` is the interpreter.
    pub interp: bool,
    pub count: bool,
    pub diff: Option<&'a str>,
    pub bench: Option<&'a str>,
    pub causal: bool,
    pub json: bool,
    pub output: Option<&'a Path>,
    pub args: Vec<String>,
}

pub fn command(o: &Opts) -> ExitCode {
    if o.causal {
        return tool_failure(
            "not supported yet: `yan profile --causal`; causal profiling through the `pool` \
             scheduler is M2b (R307)",
        );
    }
    if !o.interp {
        return tool_failure(
            "not supported yet: `yan profile` on native code; hardware counters are M2a (R307), \
             and the interpreter counts abstract steps",
        );
    }
    let files = module_files(o.file);
    // The revision is read before anything runs, so a bad one stops the command first.
    let scratch = std::env::temp_dir().join(format!("yan-profile-rev-{}", std::process::id()));
    let profiles = o
        .diff
        .map(|rev| rev_file(o.file, rev, &scratch).map(|f| (rev, f)))
        .transpose()
        .map_err(|msg| tool_failure(&msg))
        .and_then(|old| {
            let now = profile(o.file, o.bench, &o.args, &mut std::io::stdout().lock())?;
            let base = old
                .map(|(rev, f)| base_profile(&f, rev, o.bench, &o.args).map(|b| (rev, b)))
                .transpose()?;
            Ok((now, base))
        });
    let _ = std::fs::remove_dir_all(&scratch);
    let ((run, p), base) = match profiles {
        Ok(r) => r,
        Err(code) => return code,
    };
    let shown = o.file.display().to_string();
    let file_of = |item: &str| yan_db::file_of_item(&files, item).map(|f| f.display().to_string());
    let at = |i: &ItemCount| yan_interp::site(i.decl, &i.name, &shown, &file_of);
    let site = |item: &str, at: Span| yan_interp::site(at, item, &shown, &file_of);
    let entry = o.bench.unwrap_or("main");
    let report = match (o.count, o.json) {
        (true, true) => {
            let mut j = count_json(&p, entry, &at);
            if let Some((rev, b)) = &base {
                j["diff"] = diff_json(rev, b, &p);
            }
            format!("{j}\n")
        }
        (true, false) => {
            let mut t = count_text(&p, entry, &at);
            if let Some((rev, b)) = &base {
                t.push_str(&diff_text(rev, b, &p));
            }
            t
        }
        (false, true) => format!("{}\n", wall_json(&p, entry, &site)),
        (false, false) => wall_text(&p, entry, &site),
    };
    let written = match o.output {
        Some(path) => std::fs::write(path, &report).map_err(|e| format!("{}: {e}", path.display())),
        None => std::io::stderr()
            .write_all(report.as_bytes())
            .map_err(|e| e.to_string()),
    };
    if let Err(msg) = written {
        return tool_failure(&msg);
    }
    run_exit(run, o.file, &files)
}

/// The modules of the program at `file`, for naming the file an item is in.
fn module_files(file: &Path) -> Vec<(String, PathBuf)> {
    let mut db = Database::new(false, false);
    db.open(file)
        .map(|f| yan_db::module_files(&db, f))
        .unwrap_or_default()
}

type Run = Result<(i32, Option<String>), yan_interp::Stop>;

/// Profile `main` of `file` as `yan run` runs it, or its `bench_` function `bench` as `yan test
/// --bench` runs it, writing the program's output to `out`.
fn profile(
    file: &Path,
    bench: Option<&str>,
    args: &[String],
    out: &mut dyn std::io::Write,
) -> Result<(Run, Profile), ExitCode> {
    let mut db = Database::new(false, false);
    let module = checked(&mut db, file)?;
    if let Some(f) = bench {
        return bench_profile(file, module, f, out);
    }
    let name = file.display().to_string();
    yan_rt::signal::yan_rt_signals();
    yan_rt::envhandler::set_program_args(args.to_vec());
    // `yan run` runs a program that touches raw memory on the abstract-byte machine (6.1).
    if let Ok(m) = yan_opt::optimize(&name, module)
        && let Ok(p) = yan_mir::lower(&m)
        && touches_raw_memory(&p)
    {
        return Err(tool_failure(
            "not supported yet: `yan profile` of a program that touches raw memory, which runs \
             on the abstract-byte machine",
        ));
    }
    let m = match interp_module(&name, module) {
        Ok(m) => m,
        Err(yan_opt::Error::Diag(d)) => {
            print_diags(&[*d]);
            return Err(ExitCode::FAILURE);
        }
        Err(yan_opt::Error::Unsupported(what)) => {
            return Err(tool_failure(&format!(
                "not supported yet: {what} in drop elaboration"
            )));
        }
    };
    Ok(yan_interp::prof::run(&m, out, args.to_vec()))
}

/// Profile one run of the `bench_` function `f` of `m`, on the module `yan test` runs.
fn bench_profile(
    file: &Path,
    m: &yan_core::ast::Module,
    f: &str,
    out: &mut dyn std::io::Write,
) -> Result<(Run, Profile), ExitCode> {
    let def = m.items.iter().find_map(|i| match &i.kind {
        yan_core::ast::ItemKind::Fn(d) if d.path.join(".") == f => Some(d),
        _ => None,
    });
    let Some(def) = def.filter(|_| f.starts_with("bench_")) else {
        return Err(tool_failure(&format!(
            "{}: no `bench_` function `{f}` to profile",
            file.display()
        )));
    };
    if def
        .params
        .iter()
        .any(|p| matches!(p, yan_core::ast::Param::Value { .. }))
    {
        return Err(tool_failure(
            "a `bench_` function takes no parameters (R307)",
        ));
    }
    let mut buf = Vec::new();
    let (r, p) = yan_interp::prof::bench(m, f, &mut buf);
    let _ = out.write_all(&buf);
    let run = r.map(|ok| {
        if ok {
            (0, None)
        } else {
            (1, Some(format!("`{f}` returned a failure")))
        }
    });
    Ok((run, p))
}

/// The profile of the program at `rev`, read into `file`, run the same way with its output
/// discarded.
fn base_profile(
    file: &Path,
    rev: &str,
    bench: Option<&str>,
    args: &[String],
) -> Result<Profile, ExitCode> {
    let (run, p) = profile(file, bench, args, &mut std::io::sink()).inspect_err(|_| {
        eprintln!("yan: the program at `{rev}` cannot be profiled");
    })?;
    match run {
        Ok(_) => Ok(p),
        Err(yan_interp::Stop::Panic(_)) => Ok(p),
        Err(e) => Err(tool_failure(&format!(
            "the program at `{rev}` did not run: {}",
            match e {
                yan_interp::Stop::Unsupported(w) => format!("not supported yet: {w}"),
                yan_interp::Stop::Limit(w) => format!("{w} limit"),
                yan_interp::Stop::Panic(_) => unreachable!("handled above"),
            }
        ))),
    }
}

/// `n` as a percentage of `total`, one decimal.
fn pct(n: u64, total: u64) -> String {
    format!("{:.1}%", n as f64 * 100.0 / total.max(1) as f64)
}

/// `+4`, `-2` or `0`.
fn signed(after: u64, before: u64) -> String {
    match after.cmp(&before) {
        std::cmp::Ordering::Greater => format!("+{}", after - before),
        std::cmp::Ordering::Less => format!("-{}", before - after),
        std::cmp::Ordering::Equal => "0".to_owned(),
    }
}

/// Rows of cells as text, two spaces apart: the first `numeric` columns right-aligned to their
/// widest cell, the rest left-aligned.
fn table(rows: &[Vec<String>], numeric: usize) -> String {
    let cols = rows.iter().map(Vec::len).max().unwrap_or(0);
    let width: Vec<usize> = (0..cols)
        .map(|c| {
            rows.iter()
                .filter_map(|r| r.get(c))
                .map(|s| s.chars().count())
                .max()
                .unwrap_or(0)
        })
        .collect();
    let mut out = String::new();
    for r in rows {
        let mut line = String::new();
        for (c, cell) in r.iter().enumerate() {
            if c > 0 {
                line.push_str("  ");
            }
            if c < numeric {
                let _ = write!(line, "{cell:>w$}", w = width[c]);
            } else {
                let _ = write!(line, "{cell:<w$}", w = width[c]);
            }
        }
        out.push_str(line.trim_end());
        out.push('\n');
    }
    out
}

/// The root task's name in text; JSON keeps the trace's `""`.
fn task_name(t: &str) -> String {
    if t.is_empty() {
        "(root)".to_owned()
    } else {
        t.to_owned()
    }
}

fn count_text(p: &Profile, entry: &str, at: &dyn Fn(&ItemCount) -> String) -> String {
    let mut out = format!(
        "profile of `{entry}`: {} steps ({})\n",
        p.total,
        crate::bench::COUNTER
    );
    let mut rows = vec![
        ["self", "self%", "inclusive", "incl%", "calls", "item"]
            .map(str::to_owned)
            .to_vec(),
    ];
    for i in &p.items {
        rows.push(vec![
            i.own.to_string(),
            pct(i.own, p.total),
            i.inclusive.to_string(),
            pct(i.inclusive, p.total),
            i.calls.to_string(),
            format!("{} {}", i.name, at(i)),
        ]);
    }
    out.push_str(&table(&rows, 5));
    let mut rows = vec![["self", "inclusive", "task"].map(str::to_owned).to_vec()];
    for t in &p.tasks {
        rows.push(vec![
            t.own.to_string(),
            t.inclusive.to_string(),
            task_name(&t.task),
        ]);
    }
    out.push_str(&table(&rows, 2));
    out
}

fn count_json(p: &Profile, entry: &str, at: &dyn Fn(&ItemCount) -> String) -> serde_json::Value {
    serde_json::json!({
        "kind": "profile",
        "mode": "count",
        "entry": entry,
        "counter": crate::bench::COUNTER,
        "total": p.total,
        "items": p.items.iter().map(|i| serde_json::json!({
            "item": i.name,
            "at": at(i),
            "self": i.own,
            "inclusive": i.inclusive,
            "calls": i.calls,
        })).collect::<Vec<_>>(),
        "tasks": p.tasks.iter().map(|t| serde_json::json!({
            "task": t.task,
            "self": t.own,
            "inclusive": t.inclusive,
        })).collect::<Vec<_>>(),
    })
}

/// One item's counts on each side of a diff, by name: (self, inclusive) before and after.
struct Delta {
    item: String,
    before: Option<(u64, u64)>,
    after: Option<(u64, u64)>,
}

/// Every item whose counts differ between `base` and `p`, the largest change of self steps
/// first, then of inclusive steps, then by name; and how many items are the same.
fn deltas(base: &Profile, p: &Profile) -> (Vec<Delta>, usize) {
    let by_name = |p: &Profile| {
        let mut m: std::collections::BTreeMap<String, (u64, u64)> = Default::default();
        for i in &p.items {
            let e = m.entry(i.name.clone()).or_default();
            e.0 += i.own;
            e.1 += i.inclusive;
        }
        m
    };
    let (b, a) = (by_name(base), by_name(p));
    let mut names: Vec<&String> = b.keys().chain(a.keys()).collect();
    names.sort();
    names.dedup();
    let mut same = 0;
    let mut out = Vec::new();
    for n in names {
        let (before, after) = (b.get(n).copied(), a.get(n).copied());
        if before == after {
            same += 1;
            continue;
        }
        out.push(Delta {
            item: n.clone(),
            before,
            after,
        });
    }
    let change = |d: &Delta, k: fn((u64, u64)) -> u64| {
        let (x, y) = (d.before.map_or(0, k), d.after.map_or(0, k));
        x.abs_diff(y)
    };
    out.sort_by(|x, y| {
        (change(y, |c| c.0), change(y, |c| c.1))
            .cmp(&(change(x, |c| c.0), change(x, |c| c.1)))
            .then_with(|| x.item.cmp(&y.item))
    });
    (out, same)
}

fn diff_text(rev: &str, base: &Profile, p: &Profile) -> String {
    let mut out = format!(
        "diff from `{rev}`: {} -> {} steps ({}, {})\n",
        base.total,
        p.total,
        signed(p.total, base.total),
        {
            let d = (p.total as f64 - base.total as f64) * 100.0 / base.total.max(1) as f64;
            format!("{d:+.1}%")
        }
    );
    let (ds, same) = deltas(base, p);
    if !ds.is_empty() {
        let cell = |c: Option<(u64, u64)>, k: fn((u64, u64)) -> u64| {
            c.map_or("-".into(), |c| k(c).to_string())
        };
        let mut rows = vec![
            [
                "self before",
                "after",
                "delta",
                "inclusive before",
                "after",
                "delta",
                "item",
            ]
            .map(str::to_owned)
            .to_vec(),
        ];
        for d in &ds {
            let (b, a) = (d.before.unwrap_or_default(), d.after.unwrap_or_default());
            rows.push(vec![
                cell(d.before, |c| c.0),
                cell(d.after, |c| c.0),
                signed(a.0, b.0),
                cell(d.before, |c| c.1),
                cell(d.after, |c| c.1),
                signed(a.1, b.1),
                d.item.clone(),
            ]);
        }
        out.push_str(&table(&rows, 6));
    }
    let _ = writeln!(
        out,
        "{same} item{} unchanged",
        if same == 1 { "" } else { "s" }
    );
    out
}

fn diff_json(rev: &str, base: &Profile, p: &Profile) -> serde_json::Value {
    let (ds, same) = deltas(base, p);
    let side = |c: Option<(u64, u64)>| {
        c.map(|(own, incl)| serde_json::json!({"self": own, "inclusive": incl}))
    };
    serde_json::json!({
        "base": rev,
        "base_total": base.total,
        "unchanged": same,
        "items": ds.iter().map(|d| serde_json::json!({
            "item": d.item,
            "before": side(d.before),
            "after": side(d.after),
        })).collect::<Vec<_>>(),
    })
}

/// Nanoseconds in the largest unit that keeps them at 1 or more.
fn duration(d: Duration) -> String {
    let ns = d.as_nanos() as f64;
    let (v, unit) = match ns {
        n if n >= 1e9 => (ns / 1e9, "s"),
        n if n >= 1e6 => (ns / 1e6, "ms"),
        n if n >= 1e3 => (ns / 1e3, "µs"),
        _ => (ns, "ns"),
    };
    format!("{v:.2} {unit}")
}

/// Off-CPU time of the run outside every capability operation: descheduling and faults.
fn other_off_cpu(p: &Profile) -> Option<Duration> {
    let ops: Duration = p.ops.iter().filter_map(|o| o.off_cpu()).sum();
    p.off_cpu().map(|t| t.saturating_sub(ops))
}

fn wall_text(p: &Profile, entry: &str, site: &dyn Fn(&str, Span) -> String) -> String {
    let opt = |d: Option<Duration>| d.map_or("unknown".to_owned(), duration);
    let mut out = format!(
        "profile of `{entry}`: wall {}, on-CPU {}, off-CPU {}; {} steps\n",
        duration(p.wall),
        opt(p.cpu),
        opt(p.off_cpu()),
        p.total
    );
    if p.ops.is_empty() {
        out.push_str("no capability operations\n");
    } else {
        out.push_str("off-CPU time by capability operation and call site:\n");
        let mut rows = vec![
            ["off-CPU", "wall", "calls", "operation", "site"]
                .map(str::to_owned)
                .to_vec(),
        ];
        for o in &p.ops {
            rows.push(vec![
                opt(o.off_cpu()),
                duration(o.wall),
                o.calls.to_string(),
                o.op.clone(),
                format!("{} {}", o.item, site(&o.item, o.at)),
            ]);
        }
        out.push_str(&table(&rows, 3));
    }
    let _ = writeln!(
        out,
        "off-CPU outside capability operations: {}",
        opt(other_off_cpu(p))
    );
    out
}

fn wall_json(p: &Profile, entry: &str, site: &dyn Fn(&str, Span) -> String) -> serde_json::Value {
    let ns = |d: Duration| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX);
    serde_json::json!({
        "kind": "profile",
        "mode": "wall",
        "entry": entry,
        "steps": p.total,
        "wall_ns": ns(p.wall),
        "cpu_ns": p.cpu.map(ns),
        "off_cpu_ns": p.off_cpu().map(ns),
        "other_off_cpu_ns": other_off_cpu(p).map(ns),
        "ops": p.ops.iter().map(|o| serde_json::json!({
            "op": o.op,
            "item": o.item,
            "at": site(&o.item, o.at),
            "calls": o.calls,
            "wall_ns": ns(o.wall),
            "cpu_ns": o.cpu.map(ns),
            "off_cpu_ns": o.off_cpu().map(ns),
        })).collect::<Vec<_>>(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_right_align_all_but_the_last_column() {
        let rows = vec![
            vec!["self".to_owned(), "item".to_owned()],
            vec!["12".to_owned(), "main".to_owned()],
        ];
        assert_eq!(table(&rows, 1), "self  item\n  12  main\n");
        assert_eq!(
            (signed(5, 3), signed(3, 5), signed(4, 4)),
            ("+2".into(), "-2".into(), "0".into())
        );
        assert_eq!(pct(1, 3), "33.3%");
        assert_eq!(task_name(""), "(root)");
    }

    #[test]
    fn a_revision_that_reads_as_an_option_is_refused() {
        let scratch = std::env::temp_dir().join("yan-profile-rev-test");
        let e = rev_file(Path::new("m.yag"), "--output=/tmp/x", &scratch).unwrap_err();
        assert_eq!(e, "`--output=/tmp/x` is neither a file nor a git revision");
        assert!(!scratch.exists());
    }

    fn item(name: &str, own: u64, inclusive: u64) -> ItemCount {
        ItemCount {
            name: name.into(),
            decl: yan_diag::Span::default(),
            own,
            inclusive,
            calls: 1,
        }
    }

    #[test]
    fn a_diff_lists_changed_items_largest_first() {
        let base = Profile {
            total: 30,
            items: vec![item("main", 10, 30), item("a", 5, 5), item("b", 15, 15)],
            ..Profile::default()
        };
        let now = Profile {
            total: 34,
            items: vec![item("main", 10, 34), item("b", 22, 22), item("c", 2, 2)],
            ..Profile::default()
        };
        let text = diff_text("HEAD~1", &base, &now);
        assert_eq!(
            text,
            "diff from `HEAD~1`: 30 -> 34 steps (+4, +13.3%)\n\
             self before  after  delta  inclusive before  after  delta  item\n\
             \x20        15     22     +7                15     22     +7  b\n\
             \x20         5      -     -5                 5      -     -5  a\n\
             \x20         -      2     +2                 -      2     +2  c\n\
             \x20        10     10      0                30     34     +4  main\n\
             0 items unchanged\n"
        );
    }
}
