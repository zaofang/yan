use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand, ValueEnum};

mod agent;
mod all_targets;
mod artifact;
mod audit;
mod bench;
mod bind;
mod build;
mod closure;
mod coverage;
mod dap;
mod debug;
mod deps;
mod doc;
mod doc_checks;
mod doc_site;
mod examples;
mod explore;
mod export;
mod ffi;
mod fix;
mod fuzz;
mod gains;
mod graph;
mod llvm;
mod lock;
mod mcp;
mod metadata;
mod mv;
mod nativetest;
mod new;
mod own_main;
mod patch;
mod pgo;
mod pins;
mod profile;
mod publish;
mod pyimport;
mod registry;
mod replace_file;
mod review;
mod schema;
mod schema_footer;
mod scratch;
mod semver;
mod serve;
mod sig;
mod snapshot;
mod store;
mod term;
mod test;
mod toolchain;
mod tracebuild;
mod trust;
mod ubtest;
mod vendor;
mod w806;
mod why;
mod x;
use yan_core::target::Target;
use yan_db::{Database, Loaded};
use yan_diag::{DEFAULT_MAX_ERRORS, Diagnostic, Severity, finish};
use yan_ide::ViewError;
use yan_interp::{EXIT_PANIC, Stop};
use yan_mir::Made;

/// Exit status for a failure of the tool itself, as opposed to errors in the program.
const TOOL_FAILURE: u8 = 2;

#[derive(Parser)]
#[command(name = "yan", version)]
struct Cli {
    /// What `run` executes on: the interpreter, or native code from Cranelift (M1b).
    #[arg(long, global = true, value_enum, default_value_t = Backend::Interp)]
    backend: Backend,
    /// With the Cranelift backend: compile each function at its first call (debug), or all of
    /// them before `main` starts.
    #[arg(long, global = true, value_enum, default_value_t = Jit::Lazy)]
    jit: Jit,
    /// Colour in prose output: `auto` follows `NO_COLOR`, `FORCE_COLOR` and the terminal.
    #[arg(long, global = true, value_enum, default_value_t = term::ColorChoice::Auto)]
    color: term::ColorChoice,
    /// What to compile for: `host`, or for `check`, `view` and `run` any target of 17.1 by its name,
    /// such as `x86_64-pc-windows-msvc` or `wasm32`. `wasm32-freestanding` has no operating system,
    /// and `build --release` makes a module for it that imports nothing.
    #[arg(long, global = true, value_name = "TARGET", value_parser = target)]
    target: Option<&'static Target>,
    #[command(subcommand)]
    command: Command,
}

fn target(name: &str) -> Result<&'static Target, String> {
    Target::named(name).ok_or_else(|| {
        let known: Vec<_> = Target::names().collect();
        format!("no such target; there are {}", known.join(", "))
    })
}

/// What `run --ub` does with a leak: report it (W862) or also fail the run.
#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum UbMode {
    Check,
    DenyLeaks,
}

/// The `--ub` options of one run.
#[derive(Clone, Copy)]
struct UbRun {
    mode: UbMode,
    seed: u64,
}

#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum GrammarFormat {
    Gbnf,
    Xgrammar,
    #[value(alias = "lark")]
    Llguidance,
}

#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum GrammarSurface {
    Yag,
    Yn,
}

#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum Backend {
    Interp,
    Cranelift,
    Machine,
}

#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum Jit {
    Lazy,
    Eager,
}

/// A level of 8.5, the value of `--level` (18.1): `check` builds `checked-all`, `release`
/// builds `unchecked-proven`, and `prove` adds the static goals of R1277. Any other value is a
/// usage error that names these three (#4215).
#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum Level {
    Check,
    Release,
    Prove,
}

impl Level {
    /// The level a conformance case's `flags:` header gives (`--level L` or `--level=L`), or
    /// `check` when it gives none.
    fn of_flags(flags: &str) -> Result<Level, String> {
        let mut words = flags.split_whitespace();
        while let Some(w) = words.next() {
            let value = if w == "--level" {
                Some(words.next().unwrap_or(""))
            } else {
                w.strip_prefix("--level=")
            };
            if let Some(v) = value {
                return Level::from_str(v, false)
                    .map_err(|_| format!("flags `{flags}` name `{v}`, not a level of 8.5"));
            }
        }
        Ok(Level::Check)
    }

    /// The database that checks and builds at this level; `release` is `yan build --release`
    /// (18.1), the same as `--level release`.
    fn database(self, strict: bool, release: bool) -> Database {
        Database::new(strict, release || self == Level::Release).prove(self == Level::Prove)
    }
}

#[derive(Subcommand)]
enum OpCommand {
    /// List the logged operations, oldest first.
    Log,
}

#[derive(Subcommand)]
enum McpCommand {
    /// Print the JSON Schema of every tool's input.
    Schema,
    /// Serve a package's public functions as tools (RFC 0062).
    Package {
        #[arg(default_value = ".")]
        dir: PathBuf,
        /// Capabilities a call may use, comma-separated; none by default. `fs` resolves beneath
        /// the package.
        #[arg(long, value_delimiter = ',')]
        allow: Vec<String>,
        /// Print the tools as `tools/list` returns them, and exit.
        #[arg(long)]
        list: bool,
    },
}

/// The agent skill file; committed as golden text.
const SKILL: &str = include_str!("../skill.md");

#[derive(Subcommand)]
enum SchemaCommand {
    /// Print the row record of a Parquet file and the hash of its schema.
    Gen { file: PathBuf },
}

#[derive(Subcommand)]
enum Command {
    /// Print the resolved package graph, each package's manifest fields and its module tree as JSON
    /// (RFC 0084 D13).
    Metadata {
        #[arg(long, required = true)]
        json: bool,
    },
    /// Print the modules of the package in the current directory, one per line (RFC 0084 D11).
    Tree {
        /// `prose` when output is a terminal, `line` otherwise (18.2); `json` prints the layout errors as records.
        #[arg(long, value_enum)]
        format: Option<Format>,
    },
    /// Create a package directory from a template: `package.yag` and `src/` (18.1).
    New {
        /// `@org/name`, or `name` for `@local/name`; the directory is `name`.
        name: String,
        #[arg(long, value_enum, default_value = "cli")]
        template: new::Template,
        /// Create the package as a member of the workspace in the current directory (RFC 0084 D7).
        #[arg(long)]
        member: bool,
    },
    /// Move a module of the package in the current directory and rewrite every `use` and
    /// qualified name that reaches it (RFC 0084 D11).
    Mv {
        /// The module's dotted path under `src/`.
        from: String,
        to: String,
    },
    /// Print the Yan Agent or Yan grammar for constrained decoding (21.3).
    Grammar {
        #[arg(long = "as", value_enum, default_value = "yag")]
        surface: GrammarSurface,
        #[arg(long, value_enum, default_value = "gbnf")]
        format: GrammarFormat,
    },
    /// Write the row record type of a data file as Yan Agent source (11.9).
    Schema {
        #[command(subcommand)]
        command: SchemaCommand,
    },
    /// Refuse a manifest that cannot be published (19.4, E016).
    Publish {
        /// Only check the manifest; publishing itself waits for the registry.
        #[arg(long, required_unless_present = "dry_run")]
        check: bool,
        /// Run every refusal short of uploading: the manifest, previews at 1.0 (E002) and, with
        /// `--base`, the version bump (E008).
        #[arg(long)]
        dry_run: bool,
        /// The last published version's package directory.
        #[arg(long)]
        base: Option<PathBuf>,
        /// Print the `ffi` and `libs` fields the version's `.info` will carry (19.2).
        #[arg(long)]
        info: bool,
        #[arg(long, value_enum)]
        format: Option<Format>,
    },
    /// Classify the API change since a published version and check the declared bump (20.6).
    Semver {
        /// The published version's package directory.
        #[arg(long)]
        base: PathBuf,
        #[arg(long, value_enum)]
        format: Option<Format>,
        /// With a directory, print the bump between the two as `{"bump": ...}`; with none, check
        /// the package in the current directory against its declared version (E013).
        new: Option<PathBuf>,
    },
    /// Write `yan.lock` from the manifest and the workspace members (19.1, R896).
    Lock {
        /// `prose` when output is a terminal, `line` otherwise (18.2).
        #[arg(long, value_enum)]
        format: Option<Format>,
        /// Rebuild a `yan.lock` that does not parse, keeping the records that still parse one by
        /// one and printing to stderr each publisher record it drops; on a lock that parses, the
        /// same as `yan lock` (R896).
        #[arg(long)]
        recover: bool,
    },
    /// Add a registry dependency: the newest version outside the cool-off window (19.4, R894).
    Add {
        /// `@org/name`, `@org/name@1.4` or `@org/name@=1.4.2` (exact, skips the cool-off).
        spec: String,
        /// Add as the `toolchain` capability does for an agent: an unlocked package is E004 (R947).
        #[arg(long)]
        agent: bool,
    },
    /// Record a local approval of `@org/name@x.y.z` (19.4, R948): `signer = "local"`, which clears
    /// local gates and fails CI's `approvers` check.
    Approve {
        /// `@org/name@x.y.z`.
        spec: String,
    },
    /// Copy every locked archive and referenced bundle into `vendor/` and prune the rest (R948).
    Vendor,
    /// Remove a registry dependency and rewrite the lock (19.4, R896).
    Remove {
        /// `@org/name`.
        name: String,
    },
    /// Move registry requirements to the newest version outside the cool-off window (19.4).
    Update {
        /// With none, every registry requirement.
        name: Option<String>,
    },
    /// Check files and report diagnostics.
    Check {
        /// `prose` when output is a terminal, `line` otherwise (18.2).
        #[arg(long, value_enum)]
        format: Option<Format>,
        #[arg(long, default_value_t = DEFAULT_MAX_ERRORS)]
        max_errors: usize,
        /// Disable the lenient reader (14.4).
        #[arg(long)]
        strict: bool,
        /// Check level (8.5); `release` enables the release-only rules.
        #[arg(long, value_enum, default_value_t = Level::Check)]
        level: Level,
        /// Fail with E020 unless `yan.lock` pins every requirement of the manifest (R896).
        #[arg(long)]
        locked: bool,
        /// With `--locked`, fail with E020 when a pinned archive is in neither `.yan/store` nor `vendor` (R896).
        #[arg(long, requires = "locked")]
        offline: bool,
        /// Check for every supported target, and name the targets of a diagnostic that only some have (R1687).
        #[arg(long, conflicts_with = "target")]
        all_targets: bool,
        /// Report on stderr the steps of each evaluation at stage 0 (10.4).
        #[arg(long)]
        stage0_profile: bool,
        /// With none, the package in the current directory: `package.yag` and its modules.
        files: Vec<PathBuf>,
    },
    /// Print a module in another surface: Yan Agent or Yan as Yan Core, Yan as Yan Agent, or as MIR text.
    View {
        #[arg(long = "as", required_unless_present = "steps")]
        as_: Option<String>,
        /// Print the function FN, or a method as `Type.method`, one operation on each line, in the order they run; `$` is what the line above gave (R265).
        #[arg(long, value_name = "FN", conflicts_with_all = ["as_", "strict", "bare", "check"])]
        steps: Option<String>,
        /// Fail on spelling marks that raise did not use (RFC 0034).
        #[arg(long)]
        strict: bool,
        /// Raise without spelling marks (the bare check of RFC 0034 D7).
        #[arg(long)]
        bare: bool,
        /// With `--as mir`, validate the program (RFC 0097 D7, R1114) and fail on any violation; F may be a `.mir` text.
        #[arg(long)]
        check: bool,
        file: PathBuf,
    },
    /// Build the package's docs: the HTML site, the JSON index, the agent view or the coverage report (18.9).
    Doc {
        /// Write the HTML site into DIR (R312).
        #[arg(long, value_name = "DIR", default_value = "target/doc", conflicts_with_all = ["json", "agent", "coverage"])]
        out: PathBuf,
        /// Print the JSON doc index (R312).
        #[arg(long, conflicts_with_all = ["agent", "coverage"])]
        json: bool,
        /// Print the agent view, or write it to PATH (R312).
        #[arg(long, value_name = "PATH", num_args = 0..=1, conflicts_with = "coverage")]
        agent: Option<Option<PathBuf>>,
        /// List `pub` items without a doc (R317).
        #[arg(long)]
        coverage: bool,
    },
    /// Print a module's signatures, contracts and examples only (18.1).
    Sig {
        /// The module's dotted path under `src/`.
        module: String,
        /// Keep the most relevant items within this many tokens.
        #[arg(long)]
        budget: Option<usize>,
    },
    /// Debug a program on the interpreter (18.4, R306): record its run, replaying `--trace` when
    /// given, and answer queries from the record; with no query, read session commands from stdin.
    Debug {
        /// The program; with `--dap`, the client's `launch` request names it instead.
        #[arg(required_unless_present = "dap")]
        file: Option<PathBuf>,
        /// Queries: `at(POS, EXPR)`, `why(POS, EXPR)`, `last_write(POS, PLACE)`, `diverge(REV)`, and
        /// `state`, `step`, `next`, `out`, `back`, `back_into` of a POS. POS is `[FILE:]LINE[#N]` or `@STEP`.
        queries: Vec<String>,
        /// A trace from `yan run --record` (7.6) whose capability results the run replays.
        #[arg(long)]
        trace: Option<PathBuf>,
        /// Debug this test function instead of `main`, under the test handler set (7.3).
        #[arg(long)]
        test: Option<String>,
        /// `json` prints each answer as one JSON object.
        #[arg(long, value_enum)]
        format: Option<Format>,
        /// Cut each answer to about this many tokens.
        #[arg(long)]
        max_tokens: Option<usize>,
        /// Ops the debugger records before it stops the run.
        #[arg(long, default_value_t = yan_interp::debug::MAX_OPS)]
        max_ops: usize,
        /// Serve the Debug Adapter Protocol on stdio.
        #[arg(long, conflicts_with_all = ["queries", "format"])]
        dap: bool,
        /// The program's arguments, after `--`.
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Replay a trace from `yan run --record` (7.6, R305): re-run the program
    /// on the trace's capability results and report the first operation that differs, with its
    /// source line. Without FILE, the program is the module of the package that holds every root
    /// item the trace names.
    Replay {
        /// The trace file.
        trace: PathBuf,
        /// The program the trace was recorded from.
        file: Option<PathBuf>,
        /// Replay against the program at this git revision, or this file, instead (7.6).
        #[arg(long)]
        against: Option<String>,
        /// Store the trace under `tests/traces/` and write a proposed test that replays it and
        /// passes without a panic (7.6, R300).
        #[arg(long, conflicts_with = "against")]
        to_test: bool,
        /// Ops the replay runs before it stops.
        #[arg(long, default_value_t = yan_interp::debug::MAX_OPS)]
        max_ops: usize,
        /// The program's arguments, after `--`.
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Print the shortest chain that makes an item need a capability, `fail` member or panic kind (18.4, R612).
    Why {
        /// The item as `module.name`, the module's dotted path under `src/`.
        item: String,
        fact: String,
        /// `json` prints the chain as an array of `{file, line, col, text}` steps.
        #[arg(long, value_enum)]
        format: Option<Format>,
    },
    /// Report whether the installed toolchain meets the `yan` requirement of the package and its dependencies (20.3, RFC 0100 D2).
    Toolchain {
        #[arg(long, value_enum)]
        format: Option<Format>,
    },
    /// Run a `tools` package's `bins` entry point under that package's own ceiling (RFC 0100 D1).
    X {
        /// The tool package, as `@org/name`.
        pkg: String,
        /// The entry point, a key of the package's `bins`.
        tool: String,
        /// `json` checks the tool under its ceiling and prints the diagnostic records without running it.
        #[arg(long, value_enum)]
        format: Option<Format>,
        /// The tool's arguments, after `--`.
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Rewrite files in canonical form (18.4): print(parse(F)) (R559).
    Fmt {
        /// Change nothing; print the files that are not canonical and exit 1.
        #[arg(long)]
        check: bool,
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
    /// Export a module as typed Python 3.12 (17.8): the program text on stdout.
    Export {
        #[arg(long, required = true)]
        python: bool,
        file: PathBuf,
    },
    /// Import typed Python 3.12 as Yan Agent (17.8): the program text on stdout.
    Import {
        #[arg(long, required = true)]
        python: bool,
        file: PathBuf,
    },
    /// Write what another language needs to call the `@export` functions of a library (12.7).
    Bind {
        #[arg(long, value_enum)]
        lang: bind::Lang,
        /// The file to write; standard output without it.
        #[arg(short, long)]
        output: Option<PathBuf>,
        file: PathBuf,
    },
    /// The Yan side of a C library (12.6).
    Ffi {
        #[command(subcommand)]
        command: ffi::Command,
    },
    /// Apply the `auto` fixes of the diagnostics to files (18.2, R292).
    Fix {
        /// Change nothing; report what would change.
        #[arg(long)]
        dry_run: bool,
        #[arg(long)]
        json: bool,
        /// Insert a doc skeleton for each undocumented item, or for `--doc=ITEM` alone, in place
        /// of the diagnostics' fixes (R1319).
        #[arg(long, value_name = "ITEM", num_args = 0..=1, require_equals = true, default_missing_value = "")]
        doc: Option<String>,
        /// Move the package in the current directory to the newest edition of this toolchain (20.4).
        #[arg(long, conflicts_with_all = ["doc", "files", "json"])]
        edition: bool,
        #[arg(required_unless_present = "edition")]
        files: Vec<PathBuf>,
    },
    /// Demangle Yan symbols (18.7, RFC 0141): each argument, or every symbol in stdin's lines
    Demangle {
        /// Also print the symbol's hash, and whether it names an instance
        #[arg(long)]
        hash: bool,
        symbols: Vec<String>,
    },
    /// Print the item hashes (3.6): key, salted hash and identity hash, one item per line.
    Hash {
        #[arg(long, value_enum, default_value_t = Format::Line)]
        format: Format,
        /// Reverse the item order before elaborating, for checking law 4 (16.5).
        #[arg(long, hide = true)]
        reverse_items: bool,
        file: PathBuf,
    },
    /// Apply a patch (18.3): JSON, or a plain file of whole items.
    Patch {
        #[arg(long, value_enum, default_value_t = Format::Line)]
        format: Format,
        /// Reject the patch if it introduces an error (P003).
        #[arg(long)]
        check: bool,
        /// The module a plain file patch applies to.
        #[arg(long)]
        module: Option<String>,
        patch: PathBuf,
    },
    /// Revert the last operations in `.yan/oplog.jsonl` (18.3 rule 7).
    Undo {
        /// How many operations to revert.
        #[arg(default_value_t = 1)]
        count: usize,
    },
    /// Operations (18.1).
    Op {
        #[command(subcommand)]
        command: OpCommand,
    },
    /// Print the agent skill file: the Yan Agent primer and its canonical examples (21.3).
    Skill,
    /// Serve the agent tools over MCP on stdio (21.4), for the modules under the current directory.
    Mcp {
        #[command(subcommand)]
        command: Option<McpCommand>,
    },
    /// Serve the language server over LSP on stdio (18.6).
    Lsp,
    /// Run a query that panics, to show the internal compiler error record (#2231).
    #[command(hide = true, name = "debug-ice")]
    DebugIce { file: PathBuf },
    /// Trust a directory, so `yan mcp` runs its tests and stage 0 there (21.4, R676).
    Trust {
        #[arg(default_value = ".")]
        dir: PathBuf,
    },
    /// Run the package's tests (18.4): its `test_` functions, `ex` lines and doc fences, under the
    /// current directory.
    #[command(group = clap::ArgGroup::new("seeded").multiple(true).args(["sim", "ub"]))]
    Test {
        #[arg(long, value_enum, default_value_t = Format::Line)]
        format: Format,
        /// Hold approved tests to tests.lock (R300): a changed, missing or failing approved
        /// test fails the run, and proposed tests only report.
        #[arg(long)]
        gate: bool,
        /// Run only this test (`module.test_name`, `module.f#ex1`, `module.f#fence1`, `module#fence1` for the
        /// module's doc, `docs/page.md#fence1` for a guide page), or the tests under a module or function prefix.
        #[arg(long)]
        only: Option<String>,
        /// Run every test instead of reusing cached verdicts (18.4).
        #[arg(long)]
        no_cache: bool,
        /// Fail with E020 unless `yan.lock` pins every requirement of the manifest (R896).
        #[arg(long)]
        locked: bool,
        /// With `--locked`, fail with E020 when a pinned archive is in neither `.yan/store` nor `vendor` (R896).
        #[arg(long, requires = "locked")]
        offline: bool,
        /// Run every selected test, none from the cache, in the checked interpreter with the 6.7
        /// undefined-behavior checks, as `yan run --ub` runs `main`: a UB fails the test as
        /// `ub(N)`, and an allocation still live when a test returns is reported (W862)
        #[arg(long)]
        ub: bool,
        /// Run each simulated test under N seeds derived from its hash (default 1; RFC 0070 D3).
        #[arg(long, num_args = 0..=1, default_missing_value = "1", value_name = "N")]
        sim: Option<u32>,
        /// With `--sim`, run exactly this seed; with `--ub`, run every test's checked
        /// interpreter under it instead of the seed derived from the test's hash (R1104).
        #[arg(long, requires = "seeded")]
        seed: Option<i128>,
        /// Cases per property test without its own `@cases(n)` (default 100; R301).
        #[arg(long, value_name = "N", value_parser = clap::value_parser!(u32).range(1..))]
        cases: Option<u32>,
        /// Fuzz property test NAME (an id or prefix, as `--only` takes), or `all` of them, on the
        /// interpreter with edge coverage, or with `--ub` on the checked interpreter (R303); a
        /// failure is shrunk and written to `.yan/found/`.
        #[arg(long, value_name = "NAME", conflicts_with_all = ["only", "sim", "cases", "gate"])]
        fuzz: Option<String>,
        /// With `--fuzz`, how long to fuzz in all: `30s`, `5m`, `1h` (default 10,000 cases per test).
        #[arg(long = "for", value_name = "DURATION", requires = "fuzz", value_parser = fuzz::parse_duration)]
        for_: Option<std::time::Duration>,
        /// Run every selected test, none from the cache, and report line, region, branch and
        /// contract-clause coverage per item to `.yan/coverage/lcov.info` (LCOV) and
        /// `.yan/coverage/coverage.json` (R303).
        #[arg(long)]
        coverage: bool,
        /// Also run the `bench_` functions on the interpreter (R307, R449): each gates on its
        /// abstract-step count against its baseline in `.yan/bench/`, and fails when the count
        /// rises; wall time and its 95% confidence interval are reported beside it.
        #[arg(long, conflicts_with_all = ["fuzz", "coverage"])]
        bench: bool,
        /// Apply every new or changed snapshot, and remove those no longer taken, as one patch
        /// logged for `yan undo`, for the tests that otherwise pass; the files stay proposed
        /// until tests.lock approves them (R302, R300).
        /// With `--bench`, also record this run's counts as the baselines in `.yan/bench/` (R307).
        #[arg(long, conflicts_with_all = ["gate", "fuzz", "coverage"])]
        update: bool,
        /// Explore the schedules of the `@explore` tests on the interpreter (R304): estimate the
        /// executions first and run `explore` when they fit the budget N (default 100,000
        /// executions), otherwise `pct(3, N)`, unless the test pins one; a failing schedule is
        /// shrunk and written to `.yan/found/`.
        #[arg(
            long,
            num_args = 0..=1,
            default_missing_value = "100000",
            value_name = "N",
            value_parser = clap::value_parser!(u64).range(1..),
            conflicts_with_all = ["fuzz", "coverage", "bench", "update", "sim"]
        )]
        explore: Option<u64>,
        /// With `--explore`, report each `@explore` test's estimated execution count and run
        /// only the probes behind it (R304).
        #[arg(long, requires = "explore")]
        estimate: bool,
    },
    /// Run one task through the spec gate as a client of `yan mcp` (the reference agent
    /// loop), and print its run record.
    Agent {
        /// The task: a JSON file with `id` and `prompt`.
        task: PathBuf,
        /// `stub:FILE` (scripted replies) or `cmd:PROGRAM` (one JSON line per turn).
        #[arg(long)]
        model: String,
        /// The system prompt; the Yan Agent primer. Without it, `yan skill`, examples included.
        #[arg(long)]
        primer: Option<PathBuf>,
        /// A directory of `.yag` examples appended to the system prompt; without `--primer`, they
        /// take the place of the skill's examples.
        #[arg(long)]
        shots: Option<PathBuf>,
        /// The work directory; a new temporary one by default.
        #[arg(long)]
        dir: Option<PathBuf>,
        /// The module the task is written in.
        #[arg(long, default_value = "task")]
        module: String,
        #[arg(long, default_value_t = 2)]
        spec_repairs: usize,
        #[arg(long, default_value_t = 3)]
        body_repairs: usize,
        /// The output budget of each model turn.
        #[arg(long, default_value_t = 16000)]
        max_tokens: u64,
        /// Write the run record here instead of stdout.
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Explain a diagnostic code, with its conformance examples and their fixes (R299).
    Explain { code: String },
    /// Compare two revisions of the package item by item (RFC 0023); exit 1 when a change
    /// needs a human.
    Review {
        /// `BASE` or `BASE..HEAD`, git revisions; HEAD left out is the working tree.
        #[arg(default_value = "HEAD")]
        range: String,
        #[arg(long, value_enum, default_value_t = ReviewFormat::Line)]
        format: ReviewFormat,
    },
    /// List the claims taken on trust: `unsafe` items and preconditions, extern `safe`,
    /// `uses none` and `@access` claims, and shields (6, 9.4, 11.2, 12).
    Audit {
        #[arg(long, value_enum, default_value_t = ReviewFormat::Line)]
        format: ReviewFormat,
    },
    /// Compile a program to an executable with the system linker (`cc`).
    Build {
        #[arg(long)]
        strict: bool,
        /// Check level and build mode (8.5).
        #[arg(long, value_enum, default_value_t = Level::Check)]
        level: Level,
        /// Release build (18.1); same as `--level release`.
        #[arg(long)]
        release: bool,
        /// Build twice in separate roots and fail on any byte difference (E010).
        #[arg(long)]
        verify: bool,
        /// Make a program that counts what runs and adds it to `yan-N.profraw` in the directory it
        /// runs in, for `yan profile --merge` (RFC 0277). Release builds only.
        #[arg(long, conflicts_with = "pgo")]
        instrument: bool,
        /// Make the program for what this profile says runs most; `yan profile --merge` writes it.
        /// Release builds only.
        #[arg(long, value_name = "PROFILE")]
        pgo: Option<PathBuf>,
        /// What to write: an executable, or the canonical MIR text that native code is built from (22.4).
        #[arg(long, value_enum, default_value_t = build::Emit::Exe)]
        emit: build::Emit,
        /// The file to write.
        #[arg(short, long)]
        output: PathBuf,
        file: PathBuf,
    },
    /// Run a program.
    Run {
        #[arg(long)]
        strict: bool,
        /// Check level and build mode (8.5).
        #[arg(long, value_enum, default_value_t = Level::Check)]
        level: Level,
        /// Print `live: N` to stderr at exit: runtime blocks (Str, List, closure captures) of native code not freed.
        #[arg(long)]
        report_live: bool,
        /// Interpret optimized Yan Core (R771).
        #[arg(long)]
        opt: bool,
        /// Execute on the abstract-byte machine with the 6.7 undefined-behavior checks; `--ub=deny-leaks`
        /// also exits non-zero when a leak is reported (W862).
        #[arg(long, num_args = 0..=1, default_missing_value = "check", require_equals = true)]
        ub: Option<UbMode>,
        /// With `--ub`, the seed of the run's nondeterministic choices (default 0).
        #[arg(long, requires = "ub", default_value_t = 0)]
        seed: u64,
        /// Write a trace of every capability operation and its result to this file (7.6, R305).
        #[arg(long, value_name = "FILE", conflicts_with = "ub")]
        record: Option<PathBuf>,
        /// How `yan replay` runs native code: in a process of its own, under this trace.
        #[arg(long, value_name = "FILE", hide = true, conflicts_with_all = ["ub", "record"])]
        replaying: Option<PathBuf>,
        file: PathBuf,
        /// The program's arguments, after `--`.
        #[arg(last = true)]
        args: Vec<String>,
    },
    /// Profile a program on the interpreter as `yan run` runs it (18.4, R307). With `--count`,
    /// attribute its abstract steps, the count `yan test --bench` gates on, to items and tasks,
    /// self and inclusive; otherwise report its wall time with the off-CPU time split by
    /// capability operation and call site. The report goes to stderr.
    Profile {
        #[arg(required_unless_present = "merge")]
        file: Option<PathBuf>,
        /// Make the one profile that `yan build --pgo` reads, at `--output`, of these files, which
        /// programs of `yan build --instrument` wrote, and pin its digest in `yan.lock` (RFC 0277).
        #[arg(long, value_name = "FILE", num_args = 1.., requires = "output")]
        #[arg(conflicts_with_all = ["file", "count", "bench", "causal", "format", "args"])]
        merge: Vec<PathBuf>,
        /// Count abstract steps (each executed call and loop iteration) by item and task.
        #[arg(long)]
        count: bool,
        /// With `--count`, report each item's change in steps from REV: a file, or a git
        /// revision of FILE.
        #[arg(long, value_name = "REV", requires = "count")]
        diff: Option<String>,
        /// Profile one run of the `bench_` function NAME of FILE, as `yan test --bench` counts
        /// it, instead of `main`.
        #[arg(long, value_name = "NAME", conflicts_with = "args")]
        bench: Option<String>,
        /// Virtually speed up one line and report the effect on `progress` throughput (M2b; not
        /// supported yet).
        #[arg(long)]
        causal: bool,
        /// `json` writes the report as one JSON object.
        #[arg(long, value_enum)]
        format: Option<Format>,
        /// Write the report to this file instead of stderr.
        #[arg(long, short)]
        output: Option<PathBuf>,
        /// The program's arguments, after `--`.
        #[arg(last = true)]
        args: Vec<String>,
    },
}

#[derive(Clone, Copy, ValueEnum)]
enum Format {
    Line,
    Prose,
    Json,
}

#[derive(Clone, Copy, ValueEnum)]
enum ReviewFormat {
    Line,
    Json,
    Md,
}

fn main() -> ExitCode {
    yan_rt::heap::count();
    graph::install();
    let cli = Cli::parse();
    term::set_choice(cli.color);
    if let Some(t) = cli.target.filter(|t| !t.is_host()) {
        let native = cli.backend == Backend::Cranelift;
        match cli.command {
            Command::Check { .. } | Command::View { .. } => t.select(),
            Command::Run { .. } if !native => t.select(),
            Command::Build { release: true, .. } if t.freestanding.is_some() => t.select(),
            _ => {
                return tool_failure(&format!(
                    "not supported yet: `--target {}` with anything but `check`, `view` and `run` \
                     on the interpreter or the machine, and `build --release` for \
                     `wasm32-freestanding`",
                    t.name
                ));
            }
        }
    }
    let json = matches!(
        cli.command,
        Command::Check {
            format: Some(Format::Json),
            ..
        }
    );
    let file = match &cli.command {
        Command::Check { files, .. } => files.first().map(|f| f.display().to_string()),
        Command::DebugIce { file } => Some(file.display().to_string()),
        _ => None,
    };
    match yan_db::ice::catch(|| run(cli)) {
        Ok(code) => code,
        Err(ice) => internal_error(&ice, file.as_deref().unwrap_or(""), json),
    }
}

/// An internal compiler error (#2231): the record goes to `.yan/ice/`, the I002 diagnostic to
/// stderr (and to stdout as a JSON record under `--format json`), and the exit status is 70.
fn internal_error(ice: &yan_db::ice::Ice, file: &str, json: bool) -> ExitCode {
    let d = ice.report(file, Path::new("."));
    if json {
        println!(
            "{}",
            serde_json::to_string(&[&d]).expect("records serialize")
        );
    }
    eprintln!("{}", d.render_line(None));
    ExitCode::from(yan_db::ice::EXIT)
}

fn run(cli: Cli) -> ExitCode {
    // Runs the toolchain starts for the person at the terminal at level `check` are local debug
    // runs: a failed `assert` shows an excerpt of a text side (8.3). `yan run` decides by its
    // build mode, and `yan test` in its runner; `yan x` runs a tool, never a local debug run.
    if matches!(
        cli.command,
        Command::Debug { .. } | Command::Replay { .. } | Command::Profile { .. }
    ) {
        yan_rt::panic_text::set_local_debug(true);
    }
    match cli.command {
        Command::DebugIce { file } => {
            let mut db = Database::new(false, false);
            match db.open(&file) {
                Ok(f) => ExitCode::from(*yan_db::ice::probe(&db, f) as u8),
                Err(msg) => tool_failure(&msg),
            }
        }
        Command::Check {
            all_targets: true,
            format,
            ..
        } => all_targets::run(matches!(format, Some(Format::Json))),
        Command::Check {
            format,
            max_errors,
            strict,
            level,
            locked,
            offline,
            all_targets: _,
            stage0_profile,
            files,
        } => {
            if stage0_profile {
                yan_elab::stage0_profile::start();
            }
            let code = check(
                &files,
                (locked, offline),
                format,
                max_errors,
                level.database(strict, false),
            );
            if stage0_profile {
                eprint!("{}", yan_elab::stage0_profile::report());
            }
            code
        }
        Command::New {
            name,
            template,
            member,
        } => match if member {
            new::create_member(Path::new("."), &name)
        } else {
            new::create(Path::new("."), &name, template)
        } {
            Ok(_) => ExitCode::SUCCESS,
            Err(msg) => tool_failure(&msg),
        },
        Command::Mv { from, to } => match mv::run(Path::new("."), &from, &to) {
            Ok(files) => {
                for f in files {
                    println!("{}", f.display());
                }
                ExitCode::SUCCESS
            }
            Err(msg) => tool_failure(&msg),
        },
        Command::Lock { format, recover } => {
            let root = Path::new(".");
            let written = if recover {
                lock::recover(root, &mut std::io::stderr())
            } else {
                lock::write(root)
            };
            lock_result(written, format)
        }
        Command::Add { spec, agent } => {
            let caller = if agent {
                deps::Caller::Agent
            } else {
                deps::Caller::Human
            };
            dep_result(deps::add(Path::new("."), &spec, registry::now(), caller).map(|m| vec![m]))
        }
        Command::Approve { spec } => {
            dep_result(vendor::approve(Path::new("."), &spec).map(|m| vec![m]))
        }
        Command::Metadata { json } => metadata::run(Path::new("."), json),
        Command::Tree { format } => tree(Path::new("."), format),
        Command::Vendor => dep_result(vendor::vendor(Path::new("."))),
        Command::Remove { name } => {
            dep_result(deps::remove(Path::new("."), &name).map(|m| vec![m]))
        }
        Command::Update { name } => {
            let moved = deps::update(Path::new("."), name.as_deref(), registry::now());
            dep_result(moved.map(|m| {
                if m.is_empty() {
                    vec!["nothing to update".into()]
                } else {
                    m
                }
            }))
        }
        Command::Publish {
            base, format, info, ..
        } => {
            let found = publish::check(Path::new(".")).and_then(|mut d| {
                if let Some(base) = &base {
                    d.extend(semver::findings(Path::new("."), base, "E008")?);
                }
                Ok(d)
            });
            match found {
                Ok(d) => {
                    if info {
                        println!("{}", publish::info_fields(Path::new(".")));
                    }
                    emit_records(&d, format)
                }
                Err(msg) => tool_failure(&msg),
            }
        }
        Command::Semver { base, format, new } => match new {
            Some(new) => match semver::compare(&base, &new) {
                Ok(r) => {
                    println!("{}", serde_json::json!({"bump": r.bump.name()}));
                    ExitCode::SUCCESS
                }
                Err(msg) => tool_failure(&msg),
            },
            None => match semver::findings(Path::new("."), &base, "E013") {
                Ok(d) => emit_records(&d, format),
                Err(msg) => tool_failure(&msg),
            },
        },
        Command::Explain { code } => explain(&code),
        Command::Run {
            file,
            strict,
            level,
            report_live,
            opt,
            ub,
            seed,
            record,
            replaying,
            args,
        } => {
            let db = level.database(strict, false);
            // `yan run` at level `check` is a local debug run (8.3, R1492); a tool `yan x` runs
            // is not, so `run_program` leaves the mode to its command.
            yan_rt::panic_text::set_local_debug(
                db.build_mode() == yan_core::build_mode::BuildMode::CheckedAll,
            );
            if report_live {
                yan_rt::heap::report_live_at_exit();
            }
            let code = run_program(
                &file,
                db,
                cli.backend,
                cli.jit,
                args,
                opt,
                ub.map(|mode| UbRun { mode, seed }),
                match (&record, &replaying) {
                    (Some(f), _) => Tape::Record(f),
                    (_, Some(f)) => Tape::Replay(f),
                    _ => Tape::None,
                },
            );
            if report_live {
                eprintln!("live: {}", yan_rt::heap::live_blocks());
            }
            code
        }
        Command::Profile {
            file: None,
            merge,
            output,
            ..
        } => pgo::merge(&merge, &output.unwrap_or_default()),
        Command::Profile {
            file: Some(file),
            merge: _,
            count,
            diff,
            bench,
            causal,
            format,
            output,
            args,
        } => profile::command(&profile::Opts {
            file: &file,
            interp: cli.backend == Backend::Interp,
            count,
            diff: diff.as_deref(),
            bench: bench.as_deref(),
            causal,
            json: matches!(format, Some(Format::Json)),
            output: output.as_deref(),
            args,
        }),
        Command::Build {
            file,
            strict,
            level,
            release,
            verify,
            instrument,
            pgo,
            emit,
            output,
        } => build::run(
            &file,
            &output,
            verify,
            &pgo::Profiling::of(instrument, pgo),
            emit,
            level.database(strict, release),
        ),
        Command::Test {
            format,
            gate,
            only,
            no_cache,
            locked,
            offline,
            ub,
            sim,
            seed,
            cases,
            fuzz,
            for_,
            coverage,
            bench,
            update,
            explore,
            estimate,
        } => {
            if explore.is_some() && cli.backend == Backend::Machine {
                return tool_failure(
                    "not supported yet: `yan test --explore` on the checked machine: schedules are \
                     explored on the interpreter or as native code (R304)",
                );
            }
            if explore.is_some() && ub {
                return tool_failure(
                    "not supported yet: `yan test --explore --ub`: schedules are explored on \
                     the interpreter, not the checked interpreter (6.7)",
                );
            }
            if bench && cli.backend != Backend::Interp {
                return tool_failure(
                    "not supported yet: `yan test --bench` on a native backend: benches gate on \
                     the interpreter's abstract steps, and native counts come from hardware \
                     counters (R307)",
                );
            }
            if coverage && (fuzz.is_some() || ub) {
                let with = if ub { "--ub" } else { "--fuzz" };
                return tool_failure(&format!(
                    "not supported yet: `yan test --coverage {with}`: coverage runs the tests \
                     once each on the interpreter"
                ));
            }
            // `--ub` checks its flags and seed first, for `--fuzz NAME --ub` too (R1381).
            let ub_seed = if ub {
                let with = UbWith {
                    sim: sim.is_some(),
                    cases: cases.is_some(),
                    bench,
                    update,
                };
                if let Some(why) = ub_refused(with) {
                    return tool_failure(&why);
                }
                match seed.map(u64::try_from).transpose() {
                    Ok(s) => Some(s),
                    Err(_) => {
                        return tool_failure(
                            "`yan test --ub --seed N` takes a seed from 0 to 2^64 - 1 (R1104)",
                        );
                    }
                }
            } else {
                None
            };
            if fuzz.is_some() && ub_seed.is_none() && cli.backend != Backend::Interp {
                return tool_failure(
                    "not supported yet: `yan test --fuzz` on a native backend: fuzzing runs on \
                     the interpreter, or with `--ub` on the checked interpreter, until native \
                     fuzzing lands (R303, #4093)",
                );
            }
            if cli.backend == Backend::Machine && ub_seed.is_none() {
                return tool_failure(
                    "not supported yet: `yan test` on the machine backend: tests run on the \
                     checked interpreter with `--ub`",
                );
            }
            if cli.backend == Backend::Cranelift && explore.is_none() && ub_seed.is_none() {
                let flag = [
                    (sim.is_some(), "--sim"),
                    (coverage, "--coverage"),
                    (update, "--update"),
                ];
                if let Some((_, flag)) = flag.iter().find(|(given, _)| *given) {
                    return tool_failure(&format!(
                        "not supported yet: `yan test {flag}` on a native backend: it runs on \
                         the interpreter"
                    ));
                }
                if let Err(code) = lock_gate((locked, offline), Some(format)) {
                    return code;
                }
                let report = test::run_native(Path::new("."), only.as_deref(), gate, cases);
                return test_report(format, report, gate);
            }
            if let Some(name) = fuzz {
                let opts = fuzz::Opts {
                    name: (name != "all").then_some(name),
                    time: for_,
                };
                return fuzz_tests(format, (locked, offline), &opts, ub_seed);
            }
            if let Some(seed) = ub_seed {
                return ub_tests(format, gate, only.as_deref(), (locked, offline), seed);
            }
            if let Some(budget) = explore {
                let opts = explore::Opts {
                    budget,
                    estimate_only: estimate,
                    native: cli.backend == Backend::Cranelift,
                };
                return explore_tests(
                    format,
                    gate,
                    only.as_deref(),
                    no_cache,
                    (locked, offline),
                    cases,
                    &opts,
                );
            }
            let sim = sim.map(|sweep| test::Sim { sweep, seed });
            if bench {
                return bench_tests(
                    format,
                    gate,
                    only.as_deref(),
                    no_cache,
                    (locked, offline),
                    sim,
                    cases,
                    bench::Opts { update },
                );
            }
            if update {
                return update_snapshots(
                    format,
                    only.as_deref(),
                    no_cache,
                    (locked, offline),
                    sim,
                    cases,
                );
            }
            if coverage {
                return coverage_tests(
                    format,
                    gate,
                    only.as_deref(),
                    (locked, offline),
                    sim,
                    cases,
                );
            }
            run_tests(
                format,
                gate,
                only.as_deref(),
                no_cache,
                (locked, offline),
                sim,
                cases,
            )
        }
        Command::Review { range, format } => review(&range, format),
        Command::Audit { format } => audit(format),
        Command::View {
            steps: Some(name),
            file,
            ..
        } => view_steps(&name, &file),
        Command::View {
            as_,
            file,
            strict,
            bare,
            check,
            steps: None,
        } => {
            let as_ = as_.expect("clap asks for one of the two");
            view(&as_, &file, yan_ide::Marks { strict, bare }, check)
        }
        Command::Export { file, .. } => export::run(&file),
        Command::Import { file, .. } => pyimport::run(&file),
        Command::Bind { lang, output, file } => {
            bind::run(&file, lang, output, Level::Check.database(false, false))
        }
        Command::Ffi { command } => ffi::run(command),
        Command::Grammar { surface, format } => {
            let g = match surface {
                GrammarSurface::Yag => yan_yag::agent_grammar(),
                GrammarSurface::Yn => yan_yn::grammar(),
            };
            match format {
                GrammarFormat::Gbnf => print!("{}", g.gbnf()),
                GrammarFormat::Xgrammar => print!("{}", g.xgrammar()),
                GrammarFormat::Llguidance => print!("{}", g.llguidance()),
            }
            ExitCode::SUCCESS
        }
        Command::Schema {
            command: SchemaCommand::Gen { file },
        } => match schema::generate(&file) {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        },
        Command::Doc {
            out,
            json,
            agent,
            coverage,
        } => doc::command(match (json, agent, coverage) {
            (true, _, _) => doc::Output::Json,
            (_, Some(path), _) => doc::Output::Agent(path),
            (_, _, true) => doc::Output::Coverage,
            _ => doc::Output::Site(out),
        }),
        Command::Sig { module, budget } => sig::command(&module, budget),
        Command::Toolchain { format } => match toolchain::check(Path::new(".")) {
            Ok(line) => {
                if !matches!(format, Some(Format::Json)) {
                    println!("{line}");
                    ExitCode::SUCCESS
                } else {
                    emit_records(&[], format)
                }
            }
            Err(Ok(d)) => emit_records(&[*d], format),
            Err(Err(msg)) => tool_failure(&msg),
        },
        Command::X {
            pkg,
            tool,
            format,
            args,
        } => match x::resolve(Path::new("."), &pkg, &tool) {
            Ok(file) if matches!(format, Some(Format::Json)) => check(
                &[file],
                (false, false),
                format,
                DEFAULT_MAX_ERRORS,
                Database::new(false, false),
            ),
            Ok(file) => run_program(
                &file,
                Database::new(false, false),
                cli.backend,
                cli.jit,
                args,
                false,
                None,
                Tape::None,
            ),
            Err(deps::Failure::Diag(d)) => emit_records(&[*d], format),
            Err(deps::Failure::Msg(msg)) => tool_failure(&msg),
        },
        Command::Replay { .. } if cli.backend == Backend::Machine => {
            tool_failure("not supported yet: `yan replay` on the machine backend (#1973)")
        }
        Command::Debug { .. } if cli.backend != Backend::Interp => tool_failure(
            "not supported yet: `yan debug` on native code; fork checkpoints for native debug builds are M2b (R306), and the interpreter answers every query",
        ),
        Command::Debug {
            file,
            queries,
            trace,
            test,
            format,
            max_tokens,
            max_ops,
            dap,
            args,
        } => {
            if dap {
                return dap::serve(max_ops);
            }
            let file = file.expect("clap requires a file without --dap");
            let trace = match trace
                .map(|p| std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display())))
            {
                Some(Ok(t)) => Some(t),
                Some(Err(msg)) => return tool_failure(&msg),
                None => None,
            };
            let t = debug::Target {
                file: &file,
                trace,
                test,
                args,
                max_ops,
            };
            debug::command(
                &t,
                &queries,
                matches!(format, Some(Format::Json)),
                max_tokens,
            )
        }
        Command::Replay {
            trace,
            file,
            against,
            to_test,
            max_ops,
            args,
        } => debug::replay(
            &trace,
            file.as_deref(),
            against.as_deref(),
            args,
            to_test,
            max_ops,
            cli.backend == Backend::Cranelift,
        ),
        Command::Why { item, fact, format } => {
            why::command(&item, &fact, matches!(format, Some(Format::Json)))
        }
        Command::Fmt { check, files } => fmt(&files, check),
        Command::Fix { edition: true, .. } => fix_edition(),
        Command::Fix {
            dry_run,
            json,
            doc: Some(item),
            files,
            ..
        } => fix_doc(
            &files,
            (!item.is_empty()).then_some(item.as_str()),
            dry_run,
            json,
        ),
        Command::Fix {
            dry_run,
            json,
            doc: None,
            files,
            ..
        } => fix(&files, dry_run, json),
        Command::Demangle { hash, symbols } => demangle(&symbols, hash),
        Command::Hash {
            format,
            reverse_items,
            file,
        } => hash(&file, reverse_items, format),
        Command::Patch {
            format,
            check,
            module,
            patch,
        } => apply_patch(&patch, module.as_deref(), check, format),
        Command::Agent {
            task,
            model,
            primer,
            shots,
            dir,
            module,
            spec_repairs,
            body_repairs,
            max_tokens,
            out,
        } => {
            let o = agent::Options {
                task,
                model,
                primer,
                shots,
                dir,
                module,
                spec_repairs,
                body_repairs,
                max_tokens,
            };
            match agent::run(&o) {
                Ok((rec, green)) => {
                    let text = format!("{rec:#}\n");
                    match out {
                        Some(f) => {
                            if let Err(e) = std::fs::write(&f, text) {
                                return tool_failure(&format!("{}: {e}", f.display()));
                            }
                        }
                        None => print!("{text}"),
                    }
                    ExitCode::from(u8::from(!green))
                }
                Err(msg) => tool_failure(&msg),
            }
        }
        Command::Undo { count } => match patch::undo(Path::new("."), count) {
            Ok(ops) => {
                ops.iter()
                    .rev()
                    .for_each(|o| println!("reverted {}", o.file));
                ExitCode::SUCCESS
            }
            Err(msg) => tool_failure(&msg),
        },
        Command::Op {
            command: OpCommand::Log,
        } => match patch::log(Path::new(".")) {
            Ok(ops) => {
                for (i, o) in ops.iter().enumerate() {
                    let (before, after) = o.hashes();
                    println!("{} {} {before} -> {after}", i + 1, o.file);
                }
                ExitCode::SUCCESS
            }
            Err(msg) => tool_failure(&msg),
        },
        Command::Skill => {
            print!("{SKILL}");
            ExitCode::SUCCESS
        }
        Command::Mcp {
            command: Some(McpCommand::Schema),
        } => {
            println!("{}", mcp::input_schemas());
            ExitCode::SUCCESS
        }
        Command::Mcp {
            command: Some(McpCommand::Package { dir, allow, list }),
        } => match trust::is_trusted(&dir)
            .and_then(|trusted| serve::Package::open(&dir, allow, trusted))
        {
            Ok(p) if list => {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&p.list()).unwrap_or_default()
                );
                ExitCode::SUCCESS
            }
            Ok(p) => match p.serve() {
                Ok(()) => ExitCode::SUCCESS,
                Err(msg) => tool_failure(&msg),
            },
            Err(msg) => tool_failure(&msg),
        },
        Command::Mcp { command: None } => match mcp::serve(Path::new(".")) {
            Ok(()) => ExitCode::SUCCESS,
            Err(msg) => tool_failure(&msg),
        },
        Command::Lsp => match yan_lsp::run() {
            Ok(()) => ExitCode::SUCCESS,
            Err(msg) => tool_failure(&msg),
        },
        Command::Trust { dir } => match trust::add(&dir) {
            Ok(d) => {
                println!("trusted {}", d.display());
                ExitCode::SUCCESS
            }
            Err(msg) => tool_failure(&msg),
        },
    }
}

/// Report `yan lock`: the recovery lines on stderr, then whether the file changed.
fn lock_result(written: Result<bool, Box<Diagnostic>>, format: Option<Format>) -> ExitCode {
    match written {
        Ok(changed) => {
            if matches!(format, Some(Format::Json)) {
                return emit_records(&[], format);
            }
            println!(
                "{}",
                if changed {
                    "wrote yan.lock"
                } else {
                    "yan.lock is up to date"
                }
            );
            ExitCode::SUCCESS
        }
        Err(d) => emit_records(&[*d], format),
    }
}

/// Read `yan.lock` of the package in the current directory (E019, and E020 under `--locked`).
fn lock_gate((locked, offline): (bool, bool), format: Option<Format>) -> Result<(), ExitCode> {
    check_project_lock(Path::new("."), locked, offline).map_err(|d| emit_records(&[*d], format))
}

fn check_project_lock(root: &Path, locked: bool, offline: bool) -> Result<(), Box<Diagnostic>> {
    let reqs = if locked {
        let path = root.join("package.yag");
        match std::fs::read_to_string(&path) {
            Ok(src) => deps::manifest_data(&deps::parse_manifest(&src)?)?.requirements,
            Err(e)
                if e.kind() == std::io::ErrorKind::NotFound
                    && std::fs::symlink_metadata(&path)
                        .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound) =>
            {
                Vec::new()
            }
            Err(e) => {
                return Err(Box::new(Diagnostic::error(
                    "E018",
                    &path.display().to_string(),
                    Default::default(),
                    "",
                    format!("cannot read package.yag: {e}"),
                )));
            }
        }
    } else {
        Vec::new()
    };
    lock::check(root, &reqs, locked, offline)
}

fn run_tests(
    format: Format,
    gate: bool,
    only: Option<&str>,
    no_cache: bool,
    locked: (bool, bool),
    sim: Option<test::Sim>,
    cases: Option<u32>,
) -> ExitCode {
    if let Err(code) = lock_gate(locked, Some(format)) {
        return code;
    }
    let root = Path::new(".");
    let cache = (!no_cache).then_some(root);
    let report = test::run_sim(root, only, gate, cache, None, sim, cases);
    test_report(format, report, gate)
}

/// `yan test --update` (R302): run the tests and apply the snapshots that differ as one patch.
fn update_snapshots(
    format: Format,
    only: Option<&str>,
    no_cache: bool,
    locked: (bool, bool),
    sim: Option<test::Sim>,
    cases: Option<u32>,
) -> ExitCode {
    if let Err(code) = lock_gate(locked, Some(format)) {
        return code;
    }
    let root = Path::new(".");
    let cache = (!no_cache).then_some(root);
    let report = test::run_update(root, only, cache, sim, cases);
    test_report(format, report, false)
}

/// Print a `yan test` report; exit 1 when it failed.
fn test_report(format: Format, report: Result<test::Report, String>, gate: bool) -> ExitCode {
    let report = match report {
        Ok(r) => r,
        Err(msg) => return tool_failure(&msg),
    };
    match format {
        Format::Json => println!("{}", report.json()),
        Format::Line | Format::Prose => report.lines().iter().for_each(|l| println!("{l}")),
    }
    if report.failed(gate) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// `yan test --bench` (R307): run the tests as `yan test` does and the `bench_` functions, each
/// held to its baseline, and report both.
#[allow(clippy::too_many_arguments)]
fn bench_tests(
    format: Format,
    gate: bool,
    only: Option<&str>,
    no_cache: bool,
    locked: (bool, bool),
    sim: Option<test::Sim>,
    cases: Option<u32>,
    opts: bench::Opts,
) -> ExitCode {
    if let Err(code) = lock_gate(locked, Some(format)) {
        return code;
    }
    let root = Path::new(".");
    let cache = (!no_cache).then_some(root);
    let report = test::run_bench(root, only, gate, cache, sim, cases, opts);
    test_report(format, report, gate)
}

/// `yan test --coverage` (R303): run the tests under the coverage sink, report as `yan test`
/// does with the package totals, and write the LCOV and JSON reports.
fn coverage_tests(
    format: Format,
    gate: bool,
    only: Option<&str>,
    locked: (bool, bool),
    sim: Option<test::Sim>,
    cases: Option<u32>,
) -> ExitCode {
    if let Err(code) = lock_gate(locked, Some(format)) {
        return code;
    }
    let report = test::run_coverage(Path::new("."), only, gate, sim, cases);
    test_report(format, report, gate)
}

/// `yan test --explore` (R304): run the tests as `yan test` does, explore the schedules of the
/// `@explore` tests, and report which handler ran for each.
fn explore_tests(
    format: Format,
    gate: bool,
    only: Option<&str>,
    no_cache: bool,
    locked: (bool, bool),
    cases: Option<u32>,
    opts: &explore::Opts,
) -> ExitCode {
    if let Err(code) = lock_gate(locked, Some(format)) {
        return code;
    }
    let root = Path::new(".");
    let cache = (!no_cache).then_some(root);
    let report = test::run_explore(root, only, gate, cache, cases, opts);
    test_report(format, report, gate)
}

/// The flags given with `yan test --ub` that it refuses.
#[derive(Clone, Copy, Default)]
struct UbWith {
    sim: bool,
    cases: bool,
    bench: bool,
    update: bool,
}

/// Why `yan test --ub` refuses the other flags given with it, if it does: `--ub` runs each test
/// once, on the checked interpreter's own engine and seed, and property tests, simulated runs,
/// benches and snapshot updates run on the interpreter (6.7, R1104).
fn ub_refused(with: UbWith) -> Option<String> {
    let flag = [
        (with.sim, "--sim"),
        (with.cases, "--cases"),
        (with.bench, "--bench"),
        (with.update, "--update"),
    ]
    .into_iter()
    .find_map(|(given, flag)| given.then_some(flag))?;
    Some(format!(
        "not supported yet: `yan test --ub {flag}`: `--ub` runs each test once in the checked \
         interpreter (6.7)"
    ))
}

/// `yan test --ub` (6.7): run the tests in the checked interpreter and report as `yan test` does.
fn ub_tests(
    format: Format,
    gate: bool,
    only: Option<&str>,
    locked: (bool, bool),
    seed: Option<u64>,
) -> ExitCode {
    if let Err(code) = lock_gate(locked, Some(format)) {
        return code;
    }
    test_report(format, test::run_ub(Path::new("."), only, gate, seed), gate)
}

/// `yan test --fuzz` (R303): fuzz property tests and report as `yan test` does, with each fuzzed
/// test's executions, corpus and edges; with `ub` (its `--seed`, if any) on the checked
/// interpreter (#4093).
fn fuzz_tests(
    format: Format,
    locked: (bool, bool),
    opts: &fuzz::Opts,
    ub: Option<Option<u64>>,
) -> ExitCode {
    if let Err(code) = lock_gate(locked, Some(format)) {
        return code;
    }
    let report = match ub {
        Some(seed) => test::run_fuzz_ub(Path::new("."), opts, seed),
        None => test::run_fuzz(Path::new("."), opts),
    };
    test_report(format, report, false)
}

fn audit(format: ReviewFormat) -> ExitCode {
    let findings = match audit::audit(Path::new(".")) {
        Ok(f) => f,
        Err(msg) => return tool_failure(&msg),
    };
    match format {
        ReviewFormat::Line => findings.iter().for_each(|f| println!("{}", f.line())),
        ReviewFormat::Json => println!(
            "{}",
            serde_json::Value::Array(findings.iter().map(audit::Finding::json).collect())
        ),
        ReviewFormat::Md => findings
            .iter()
            .for_each(|f| println!("- `{}` {}: {}", f.kind, f.item, f.detail)),
    }
    ExitCode::SUCCESS
}

fn review(range: &str, format: ReviewFormat) -> ExitCode {
    let (base, head) = match range.split_once("..") {
        Some((b, h)) => (b, Some(h)),
        None => (range, None),
    };
    let r = match review::review(Path::new("."), base, head) {
        Ok(r) => r,
        Err(msg) => return tool_failure(&msg),
    };
    match format {
        ReviewFormat::Line => r.lines().iter().for_each(|l| println!("{l}")),
        ReviewFormat::Json => println!("{}", r.json()),
        ReviewFormat::Md => print!("{}", r.markdown()),
    }
    if r.needs_human() {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

mod cases {
    include!(concat!(env!("OUT_DIR"), "/explain_cases.rs"));
}

/// `yan explain CODE`: the catalogue entry, then each surface's first `fail/` conformance
/// case for the code, checked and rendered as prose, so its fixes show as diffs.
fn explain(code: &str) -> ExitCode {
    let Some((meaning, sections)) = yan_diag::explanation(code) else {
        return tool_failure(&format!("`{code}` is not in the diagnostics catalogue"));
    };
    println!("{code}: {meaning}");
    if !sections.is_empty() {
        println!("spec: {sections}");
    }
    let mut any = false;
    for (_, path, flags, text) in cases::CASES.iter().filter(|c| c.0 == code) {
        let level = match Level::of_flags(flags) {
            Ok(level) => level,
            Err(msg) => return tool_failure(&format!("{path}: {msg}")),
        };
        let mut db = level.database(flags.contains("--strict"), false);
        let f = db.file(Path::new(path), text);
        let Ok(diags) = yan_ide::diagnostics(&db, f) else {
            continue;
        };
        for d in diags.iter().filter(|d| d.code == code) {
            println!("\nexample: {path}\n{}", d.render_prose(text));
            any = true;
        }
    }
    if !any {
        println!("\nNo conformance example for {code} yet.");
    }
    ExitCode::SUCCESS
}

fn emit_records(diags: &[Diagnostic], format: Option<Format>) -> ExitCode {
    match format {
        Some(Format::Json) => println!(
            "{}",
            serde_json::to_string(diags).expect("records serialize")
        ),
        _ => print_diags(diags),
    }
    if diags.iter().any(|d| d.severity == Severity::Error) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn print_diags(diags: &[Diagnostic]) {
    diags
        .iter()
        .for_each(|d| eprintln!("{}", d.render_line(None)));
}

fn view(as_: &str, file: &Path, marks: yan_ide::Marks, check: bool) -> ExitCode {
    if as_ == "mir" {
        return view_mir(file, check);
    }
    if check {
        return tool_failure("--check applies to --as mir");
    }
    let as_ = match as_ {
        "yir" => yan_names::Surface::Yir,
        "yag" => yan_names::Surface::Yag,
        "yn" => yan_names::Surface::Yn,
        _ => return tool_failure(&format!("no printer for `{as_}` yet")),
    };
    let mut db = Database::new(false, false);
    let f = match db.open(file) {
        Ok(f) => f,
        Err(msg) => return tool_failure(&msg),
    };
    match yan_ide::view(&db, f, as_, marks) {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(ViewError::Diagnostics(d)) => {
            print_diags(&d);
            ExitCode::FAILURE
        }
        Err(ViewError::Outside(what)) => {
            eprintln!(
                "yan: outside the {} subset: {what}",
                yan_ide::surface_title(as_)
            );
            ExitCode::FAILURE
        }
        Err(ViewError::Tool(msg)) => tool_failure(&msg),
    }
}

/// `yan view --steps FN` ([`yan_core::steps`]).
fn view_steps(name: &str, file: &Path) -> ExitCode {
    let mut db = Database::new(false, false);
    let module = match checked(&mut db, file) {
        Ok(m) => m,
        Err(code) => return code,
    };
    match yan_core::steps::steps(module, name) {
        Some(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        None => tool_failure(&format!("no function `{name}` in {}", file.display())),
    }
}

/// Canonical MIR text (RFC 0097) of the optimized module, as native code sees it.
fn view_mir(file: &Path, check: bool) -> ExitCode {
    if file.extension().is_some_and(|e| e == "mir") {
        return check_mir_text(file, check);
    }
    let mut db = Database::new(false, false);
    let files = db
        .open(file)
        .map(|f| yan_db::module_files(&db, f))
        .unwrap_or_default();
    let module = match checked(&mut db, file) {
        Ok(m) => m,
        Err(code) => return code,
    };
    let build = yan_core::build_mode::BuildMode::CheckedAll;
    let name = file.display().to_string();
    match lower_native_reporting(&name, &files, module, build, Made::Program) {
        Ok((p, inline)) => {
            print!("{p}");
            print_diags(&inline_arms(&name, &inline));
            let violations = if check {
                p.validate(yan_mir::Form::Backend)
            } else {
                Vec::new()
            };
            violations.iter().for_each(|v| eprintln!("{v}"));
            if violations.is_empty() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(code) => code,
    }
}

/// W864 (RFC 0086 D5): a plain `par` whose arms run inline on the forking thread, and why.
pub(crate) fn inline_arms(file: &str, inline: &[yan_mir::Inline]) -> Vec<Diagnostic> {
    inline
        .iter()
        .map(|i| {
            let at = yan_diag::Span {
                line: i.line,
                col: 1,
                end_line: i.line,
                end_col: 1,
            };
            let mut d = yan_diag::Diagnostic::error(
                "W864",
                file,
                at,
                "",
                yan_diag::message("W864", &[("why", &i.why)]),
            )
            .with_item(i.func.as_str());
            d.severity = yan_diag::Severity::Warning;
            d
        })
        .collect()
}

/// A `.mir` file: read the text, print its canonical form, and with `--check` validate it.
fn check_mir_text(file: &Path, check: bool) -> ExitCode {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) => return tool_failure(&format!("{}: {e}", file.display())),
    };
    let p = match text.parse::<yan_mir::Program>() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let violations = if check {
        p.validate(yan_mir::Form::Backend)
    } else {
        Vec::new()
    };
    violations.iter().for_each(|v| eprintln!("{v}"));
    if !violations.is_empty() {
        return ExitCode::FAILURE;
    }
    print!("{p}");
    ExitCode::SUCCESS
}

/// 18.5: an item that fails to read keeps its bytes and the rest of the file and every later
/// file are still formatted; the exit is non-zero when any file has an error.
fn fmt(files: &[PathBuf], check: bool) -> ExitCode {
    let mut changed = false;
    let mut broken = false;
    for file in files {
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => return tool_failure(&format!("{}: {e}", file.display())),
        };
        let (text, diags) = match yan_ide::format(file, &src) {
            Ok(r) => r,
            Err(ViewError::Diagnostics(d)) => (None, d),
            Err(ViewError::Outside(msg) | ViewError::Tool(msg)) => return tool_failure(&msg),
        };
        if yan_db::has_error(&diags) {
            print_diags(&diags);
            broken = true;
        }
        let Some(text) = text.filter(|t| *t != src) else {
            continue;
        };
        changed = true;
        if check {
            println!("{}", file.display());
        } else if let Err(e) = std::fs::write(file, text) {
            return tool_failure(&format!("{}: {e}", file.display()));
        }
    }
    if broken || (check && changed) {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn demangle(symbols: &[String], hash: bool) -> ExitCode {
    use std::io::BufRead;
    let show = |t: &str| println!("{}", yan_core::mangle::demangle_text(t, hash));
    if symbols.is_empty() {
        for line in std::io::stdin().lock().lines() {
            match line {
                Ok(l) => show(&l),
                Err(e) => {
                    eprintln!("yan: {e}");
                    return ExitCode::from(2);
                }
            }
        }
    } else {
        symbols.iter().for_each(|s| show(s));
    }
    ExitCode::SUCCESS
}

fn hash(file: &Path, reverse: bool, format: Format) -> ExitCode {
    let mut db = Database::new(false, false);
    let f = match db.open(file) {
        Ok(f) => f,
        Err(msg) => return tool_failure(&msg),
    };
    let hashes = match yan_db::load(&db, f) {
        Ok(Loaded::Ready(m, _, _)) if !reverse => yan_core::hash::hash_module(m),
        Ok(Loaded::Ready(..)) => match yan_db::load_reversed(&db, f) {
            Ok(Loaded::Ready(m, _, _)) => yan_core::hash::hash_module(&m),
            _ => return tool_failure("the reversed module does not elaborate"),
        },
        Ok(Loaded::Stopped(d)) => {
            print_diags(d);
            return ExitCode::FAILURE;
        }
        Err(msg) => return tool_failure(msg),
    };
    let hashes = match hashes {
        Ok(hashes) => hashes,
        Err(e) => return tool_failure(&e.to_string()),
    };
    match format {
        Format::Line | Format::Prose => {
            for h in hashes {
                println!("{}\t{}\t{}", h.key, h.salted, h.identity);
            }
        }
        Format::Json => {
            let items: Vec<_> = hashes
                .iter()
                .map(|h| {
                    serde_json::json!({
                        "key": h.key,
                        "hash": h.salted.to_string(),
                        "identity": h.identity.to_string(),
                    })
                })
                .collect();
            println!("{}", serde_json::Value::Array(items));
        }
    }
    ExitCode::SUCCESS
}

/// The module of `file` once it loads and checks clean; otherwise the failure is reported and
/// its exit code returned.
fn checked<'a>(db: &'a mut Database, file: &Path) -> Result<&'a yan_core::ast::Module, ExitCode> {
    checked_or(db, file).map_err(|e| match e {
        Ok(diags) => {
            print_diags(&diags);
            ExitCode::FAILURE
        }
        Err(msg) => tool_failure(&msg),
    })
}

/// The checked module of `file`, or the diagnostics that stop it (`Ok`) or why it cannot be
/// loaded (`Err`).
fn checked_or<'a>(
    db: &'a mut Database,
    file: &Path,
) -> Result<&'a yan_core::ast::Module, Result<Vec<Diagnostic>, String>> {
    // A run elaborates its root's closure, as `check FILE` does, and takes its program from that
    // unit (RFC 0187 D3).
    db.check_named(&[file.to_path_buf()]);
    let f = db.open(file).map_err(Err)?;
    let key = f.path(db).display().to_string();
    // A run stops on the errors `check FILE` reports: the file's and those of every module its
    // link reads, also when the file itself stops (#2785).
    let mut diags = linked_errors(db, f).map_err(Err)?;
    match yan_db::program(db, f) {
        Ok(yan_db::Program::Ready(m)) => {
            merge(&mut diags, &key, yan_ide::diagnostics(db, f).map_err(Err)?);
            diags.extend(db.graph_diagnostics());
            diags.extend(yan_db::export_collisions(db, f));
            let diags = finish(diags, DEFAULT_MAX_ERRORS);
            if diags.iter().any(|d| d.severity == Severity::Error) {
                return Err(Ok(diags));
            }
            Ok(m)
        }
        Ok(yan_db::Program::Stopped(d)) => {
            merge(&mut diags, &key, d.to_vec());
            if yan_db::has_error(&diags) {
                Err(Ok(finish(diags, DEFAULT_MAX_ERRORS)))
            } else {
                Err(Err(format!("{} does not parse", file.display())))
            }
        }
        Err(msg) => Err(Err(msg)),
    }
}

/// The errors of every module the link of `file` reads, each by its own check.
fn linked_errors(db: &Database, file: yan_db::SourceFile) -> Result<Vec<Diagnostic>, String> {
    let mut diags = Vec::new();
    let mut carried = Vec::new();
    for dep in yan_db::named_modules(db, file) {
        add_own(
            &mut diags,
            &mut carried,
            dep.path(db),
            dependency_errors(db, dep)?,
        );
    }
    carried.into_iter().for_each(|d| push_new(&mut diags, d));
    Ok(diags)
}

/// Add the errors of a linked module whose file is `path` to `diags`, and set aside in `carried`
/// those it carries for another module. A carried copy is added after every module's own report,
/// so it gives way to that report, whose quote is grown against its own file (R293).
fn add_own(
    diags: &mut Vec<Diagnostic>,
    carried: &mut Vec<Diagnostic>,
    path: &Path,
    errors: Vec<Diagnostic>,
) {
    let key = path.display().to_string();
    for d in errors {
        if d.file == key {
            diags.push(d);
        } else {
            carried.push(d);
        }
    }
}

/// Add `d` to `diags` unless a diagnostic with its code, file, span and message is there: a
/// copy another module carries, not a second error at the same place.
fn push_new(diags: &mut Vec<Diagnostic>, d: Diagnostic) {
    if !diags
        .iter()
        .any(|x| x.code == d.code && x.file == d.file && x.span == d.span && x.message == d.message)
    {
        diags.push(d);
    }
}

/// Add the diagnostics of checking `file` to `diags`. One in another file, which `file` carries
/// as a module stopped by a linked module's front end carries that module's errors, is added
/// only once: that module's own check, added first, reports each of its errors once (#2785).
fn merge(diags: &mut Vec<Diagnostic>, file: &str, own: Vec<Diagnostic>) {
    for d in own {
        if d.file == file {
            diags.push(d);
        } else {
            push_new(diags, d);
        }
    }
}

/// The errors of linked module `dep`; a failure to check it names the module's file.
fn dependency_errors(db: &Database, dep: yan_db::SourceFile) -> Result<Vec<Diagnostic>, String> {
    yan_ide::errors(db, dep).map_err(|msg| format!("dependency {}: {msg}", dep.path(db).display()))
}

/// The trace file of a run (7.6).
#[derive(Clone, Copy, PartialEq)]
enum Tape<'a> {
    None,
    Record(&'a Path),
    Replay(&'a Path),
}

#[allow(clippy::too_many_arguments)]
fn run_program(
    file: &Path,
    mut db: Database,
    backend: Backend,
    jit: Jit,
    args: Vec<String>,
    opt: bool,
    ub: Option<UbRun>,
    tape: Tape,
) -> ExitCode {
    let record = match tape {
        Tape::Record(f) => Some(f),
        _ => None,
    };
    let build = db.build_mode();
    let files = db
        .open(file)
        .map(|f| yan_db::module_files(&db, f))
        .unwrap_or_default();
    let edition = tracebuild::edition(&mut db, file);
    let module = match checked(&mut db, file) {
        Ok(m) => m,
        Err(code) => return code,
    };
    if let Err(e) = tracebuild::set(edition, module, &["main"]) {
        return tool_failure(&e);
    }
    if record.is_some() && !matches!(backend, Backend::Interp | Backend::Cranelift) {
        return tool_failure("not supported yet: `--record` on the machine backend (#1973)");
    }
    if record.is_some() && build != yan_core::build_mode::BuildMode::CheckedAll {
        return tool_failure(
            "not supported yet: `--record` at `--level release`, whose trace does not name the \
             build mode `yan debug` replays it in (#3615)",
        );
    }
    yan_rt::signal::yan_rt_signals();
    yan_rt::envhandler::set_program_args(args.clone());
    if backend == Backend::Cranelift {
        return native(
            &file.display().to_string(),
            &files,
            module,
            build,
            jit,
            tape,
        );
    }
    if let Tape::Replay(_) = tape {
        return tool_failure("`--replaying` is how `yan replay` runs native code");
    }
    let name = file.display().to_string();
    if backend == Backend::Machine || ub.is_some() {
        return match lower_native(&name, &files, module, build) {
            Ok(p) => machine(&p, ub, false),
            Err(code) => code,
        };
    }
    // The choice is made from the MIR, not from names (6.1).
    if let Ok(m) = yan_opt::optimize(&name, module)
        && let Ok((p, _)) = yan_mir::lower_in(&m, module, build, Made::Program)
        && (touches_raw_memory(&p)
            || p.calls_back()
            || reads_pointers(&m)
            || yan_opt::has_drop_bodies(&m))
        && record.is_none()
    {
        return machine(&p, None, true);
    }
    let (optimized, written);
    written = module;
    let module = if opt {
        match yan_opt::optimize(&file.display().to_string(), module) {
            Ok(m) => {
                optimized = m;
                &optimized
            }
            Err(yan_opt::Error::Diag(d)) => {
                print_diags(&[*d]);
                return ExitCode::FAILURE;
            }
            Err(yan_opt::Error::Unsupported(what)) => {
                return tool_failure(&format!("not supported yet: {what} in optimized Yan Core"));
            }
        }
    } else {
        match yan_opt::interp_module(&name, module) {
            Ok(m) => {
                optimized = m;
                &optimized
            }
            Err(yan_opt::Error::Diag(d)) => {
                print_diags(&[*d]);
                return ExitCode::FAILURE;
            }
            Err(yan_opt::Error::Unsupported(what)) => {
                return tool_failure(&format!("not supported yet: {what} in drop elaboration"));
            }
        }
    };
    let mut out = std::io::stdout().lock();
    let run = match record {
        Some(path) => {
            let (run, trace) = yan_interp::run_recording(module, written, &mut out, args);
            if let Err(e) = std::fs::write(path, trace) {
                return tool_failure(&format!("cannot write `{}`: {e}", path.display()));
            }
            run
        }
        None => yan_interp::run_in(module, written, &mut out, args, build),
    };
    run_exit(run, file, &files)
}

/// The exit of an interpreter run of `file`, whose modules are `files`: its status, with a
/// failure or panic reported on stderr.
fn run_exit(
    run: Result<(i32, Option<String>), Stop>,
    file: &Path,
    files: &[(String, PathBuf)],
) -> ExitCode {
    match run {
        Ok((status, failure)) => {
            if let Some(f) = failure {
                eprintln!("{f}");
            }
            ExitCode::from(status as u8)
        }
        Err(Stop::Panic(p)) => {
            let file_of =
                |item: &str| yan_db::file_of_item(files, item).map(|f| f.display().to_string());
            eprintln!("{}", p.render_in(&file.display().to_string(), &file_of));
            ExitCode::from(yan_rt::abi::panic_exit(&p.kind) as u8)
        }
        Err(Stop::Unsupported(what)) => tool_failure(&format!("not supported yet: {what}")),
        Err(Stop::Limit(what)) => tool_failure(&format!("stage-0 {what} limit at run time")),
    }
}

/// The modules of the package rooted at `root`, its `package.yag` first, as paths below it.
fn package_files(root: &Path) -> Result<Vec<PathBuf>, String> {
    if !root.join("package.yag").is_file() {
        return Err("no files given and no package.yag in the current directory".into());
    }
    fn walk(dir: &Path, rel: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
        let mut entries: Vec<_> = std::fs::read_dir(dir)
            .map_err(|e| format!("{}: {e}", dir.display()))?
            .filter_map(Result::ok)
            .collect();
        entries.sort_by_key(|e| e.file_name());
        for e in entries {
            let name = e.file_name();
            let (path, rel) = (e.path(), rel.join(&name));
            if name.to_string_lossy().starts_with('.') {
                continue;
            }
            if path.is_dir() {
                walk(&path, &rel, out)?;
            } else if path.extension().is_some_and(|x| x == "yag" || x == "yn")
                && !yan_db::is_overlay(&rel)
            {
                out.push(rel);
            }
        }
        Ok(())
    }
    let mut out = Vec::new();
    walk(root, Path::new(""), &mut out)?;
    out.sort_by_key(|p| p != Path::new("package.yag"));
    Ok(out)
}

fn check(
    files: &[PathBuf],
    locked: (bool, bool),
    format: Option<Format>,
    max_errors: usize,
    mut db: Database,
) -> ExitCode {
    use std::io::IsTerminal;
    if let Err(code) = lock_gate(locked, format) {
        return code;
    }
    let mut diags = Vec::new();
    let mut texts = std::collections::HashMap::new();
    let package;
    let files = if files.is_empty() {
        package = match package_files(Path::new(".")) {
            Ok(fs) => yan_db::for_target(fs),
            Err(msg) => return tool_failure(&msg),
        };
        &package[..]
    } else {
        // Named files are checked with the closure they reach, not their whole package (D3).
        db.check_named(files);
        files
    };
    let mut budget = mcp::PER_CALL;
    // What a checked file carries of another module's errors is added once that module's own
    // check is in, so each error is reported once and as its own module reports it (#2785).
    let mut carried = Vec::new();
    for file in files {
        let key = file.display().to_string();
        let d = db.open(file).and_then(|f| {
            texts.insert(key.clone(), f.text(&db).clone());
            let d = yan_ide::diagnostics(&db, f)?;
            Ok(w806::confirm(&key, f.text(&db), d, Some(&mut budget)))
        });
        match d {
            Ok(d) => {
                let (own, other): (Vec<_>, Vec<_>) = d.into_iter().partition(|d| d.file == key);
                diags.extend(own);
                carried.push((key, other));
            }
            Err(msg) => return tool_failure(&msg),
        }
    }
    // A module a checked file names, of its own package or another, is judged by its own check
    // under its own package's manifest and ceiling; only its errors are reported here (#2785).
    // A package's unit read its modules' links once (RFC 0187 D3).
    let opened: Vec<_> = files.iter().filter_map(|f| db.open(f).ok()).collect();
    let (collisions, named) = yan_db::linked_of(&db, &opened);
    for d in collisions {
        push_new(&mut diags, d);
    }
    let mut linked = Vec::new();
    for dep in named {
        let key = dep.path(&db).display().to_string();
        if texts.contains_key(&key) {
            continue;
        }
        texts.insert(key, dep.text(&db).clone());
        match dependency_errors(&db, dep) {
            Ok(d) => add_own(&mut diags, &mut linked, dep.path(&db), d),
            Err(msg) => return tool_failure(&msg),
        }
    }
    linked.into_iter().for_each(|d| push_new(&mut diags, d));
    for (key, other) in carried {
        merge(&mut diags, &key, other);
    }
    diags.extend(db.graph_diagnostics());
    // `ex` lines are part of the header (R210). A failed `ex` pass still reports the rest.
    let mut failed = Vec::new();
    for file in files {
        let text = &texts[&file.display().to_string()];
        match examples::ex_errors(&mut db, file, text) {
            Ok(d) => diags.extend(d),
            Err(msg) => failed.push(format!("{}: {}", file.display(), examples::failure(&msg))),
        }
    }
    // The cap limits what is shown, never whether the check fails (18.2).
    let failing = diags.iter().any(|d| d.severity == Severity::Error);
    let diags = finish(diags, max_errors);
    let format = format.unwrap_or(if std::io::stdout().is_terminal() {
        Format::Prose
    } else {
        Format::Line
    });
    match format {
        Format::Prose => {
            let term = term::Term::stdout();
            println!("{}\n", term.header());
            for d in &diags {
                let src = texts.get(&d.file).map_or("", String::as_str);
                let prose = d.render_prose_with(src, |f| texts.get(f).map(String::as_str));
                println!("{}", term.diagnostic(d.severity, &prose));
            }
            let count = |s| diags.iter().filter(|d| d.severity == s).count();
            println!(
                "{}",
                term.summary(
                    files.len(),
                    count(Severity::Error),
                    count(Severity::Warning)
                )
            );
        }
        Format::Json => println!(
            "{}",
            serde_json::to_string(&diags).expect("records serialize")
        ),
        Format::Line => yan_diag::render_lines(&diags)
            .iter()
            .for_each(|l| println!("{l}")),
    }
    if let Some(last) = failed.pop() {
        failed.iter().for_each(|m| eprintln!("yan: {m}"));
        tool_failure(&last)
    } else if failing {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// `yan fix --edition` (20.4). An edition comes with a rule for each change that it gates, and the
/// edition in progress, `next`, is the only one that there is.
fn fix_edition() -> ExitCode {
    if !Path::new("package.yag").is_file() {
        return tool_failure("no package.yag in the current directory");
    }
    println!("the newest edition of this toolchain is `next`, which no package has to move to");
    ExitCode::SUCCESS
}

fn fix(files: &[PathBuf], dry_run: bool, json: bool) -> ExitCode {
    let db = RefCell::new(Database::new(false, false));
    let diagnose = |p: &Path, src: &str| {
        let mut db = db.borrow_mut();
        let f = db.file(p, src);
        yan_ide::diagnostics(&*db, f)
    };
    // A failure stops the run, but the files fixed before it are written and logged: report them.
    let (report, done) = fix::run_all(files, dry_run, &diagnose);
    if json {
        let rows: Vec<_> = report
            .iter()
            .map(|(f, r)| serde_json::json!({"file": f.display().to_string(), "fixes": r.applied}))
            .collect();
        println!("{}", serde_json::Value::Array(rows));
    } else {
        for (f, r) in report.iter().filter(|(_, r)| r.applied > 0) {
            println!("{}: {} fixes", f.display(), r.applied);
        }
    }
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => tool_failure(&msg),
    }
}

/// `yan fix --doc [ITEM]`: insert the doc skeletons of R1319.
fn fix_doc(files: &[PathBuf], item: Option<&str>, dry_run: bool, json: bool) -> ExitCode {
    let mut db = Database::new(false, false);
    let mut rows = Vec::new();
    for file in files {
        let src = match std::fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => return tool_failure(&format!("{}: {e}", file.display())),
        };
        let f = db.file(file, &src);
        let stubs = match yan_ide::doc_stubs(&db, f, item) {
            Ok(s) => s,
            Err(msg) => return tool_failure(&format!("{}: {msg}", file.display())),
        };
        if !dry_run && !stubs.is_empty() {
            let mut lines: Vec<String> = src.lines().map(|l| format!("{l}\n")).collect();
            for s in stubs.iter().rev() {
                lines.insert(s.line as usize - 1, s.text.clone());
            }
            if let Err(e) = std::fs::write(file, lines.concat()) {
                return tool_failure(&format!("{}: {e}", file.display()));
            }
        }
        rows.push((file, stubs));
    }
    if json {
        let rows: Vec<_> = rows
            .iter()
            .map(|(f, s)| serde_json::json!({"file": f.display().to_string(), "docs": s}))
            .collect();
        println!("{}", serde_json::Value::Array(rows));
    } else {
        for (f, stubs) in rows.iter().filter(|(_, s)| !s.is_empty()) {
            let names: Vec<&str> = stubs.iter().map(|s| s.item.as_str()).collect();
            println!("{}: doc skeletons for {}", f.display(), names.join(", "));
        }
    }
    ExitCode::SUCCESS
}

fn apply_patch(file: &Path, module: Option<&str>, check: bool, format: Format) -> ExitCode {
    let db = RefCell::new(Database::new(false, false));
    let diagnose = |p: &Path, src: &str| {
        let mut db = db.borrow_mut();
        let f = db.file(p, src);
        yan_ide::diagnostics(&*db, f)
    };
    match patch::apply_file(file, module, check, &diagnose) {
        Err(msg) => tool_failure(&msg),
        Ok(Ok(_)) => ExitCode::SUCCESS,
        Ok(Err(diags)) => {
            match format {
                Format::Json => println!(
                    "{}",
                    serde_json::to_string(&diags).expect("records serialize")
                ),
                Format::Line | Format::Prose => yan_diag::render_lines(&diags)
                    .iter()
                    .for_each(|l| println!("{l}")),
            }
            ExitCode::FAILURE
        }
    }
}

/// Run `m` as native code. A panic exits from inside the program.
/// Optimized Yan Core of `m` lowered for the native backends; failures are reported.
fn lower_native(
    file: &str,
    files: &[(String, PathBuf)],
    m: &yan_core::ast::Module,
    build: yan_core::build_mode::BuildMode,
) -> Result<yan_mir::Program, ExitCode> {
    lower_native_reporting(file, files, m, build, Made::Program).map(|(p, _)| p)
}

/// [`lower_native`], with the plain `par` blocks whose arms stay off the worker pool.
fn lower_native_reporting(
    file: &str,
    files: &[(String, PathBuf)],
    m: &yan_core::ast::Module,
    build: yan_core::build_mode::BuildMode,
    made: Made,
) -> Result<(yan_mir::Program, Vec<yan_mir::Inline>), ExitCode> {
    let optimized = match yan_opt::optimize(file, m) {
        Ok(m) => m,
        Err(yan_opt::Error::Diag(d)) => {
            print_diags(&[*d]);
            return Err(ExitCode::FAILURE);
        }
        Err(yan_opt::Error::Unsupported(what)) => {
            return Err(tool_failure(&format!(
                "not supported yet: {what} in native code"
            )));
        }
    };
    yan_mir::lower_located(&optimized, m, build, made).map_err(|r| {
        print_diags(&[native_refusal(file, files, &r)]);
        ExitCode::FAILURE
    })
}

/// E017 at the construct native code cannot run yet (R649), in the file of the item it is in:
/// a record, like any construct the toolchain does not support, not a tool failure (#2587).
/// A refusal with its own code (E275, R772) keeps it.
fn native_refusal(file: &str, files: &[(String, PathBuf)], r: &yan_mir::Refusal) -> Diagnostic {
    let path = r
        .item
        .as_deref()
        .and_then(|i| yan_db::file_of_item(files, i))
        .map_or_else(|| file.to_owned(), |p| p.display().to_string());
    let src = std::fs::read_to_string(&path).unwrap_or_default();
    let at = r.at.map(yan_diag::Span::unlinked);
    let d = yan_db::refusal_record(&path, &src, &r.what, at, r.code);
    match &r.item {
        Some(item) => d.with_item(item.as_str()),
        None => d,
    }
}

/// Whether `p` makes a pointer to its own memory. One from C is the interpreter's: the machine
/// does not have C's memory.
fn touches_raw_memory(p: &yan_mir::Program) -> bool {
    use yan_mir::{Inst, PtrOp};
    let own = |i: &Inst| {
        matches!(
            i,
            Inst::AddrOf { .. }
                | Inst::Rt {
                    f: yan_mir::RtFn::HeapBind,
                    ..
                }
                | Inst::Ptr {
                    op: PtrOp::Root | PtrOp::Expose | PtrOp::Exposed,
                    ..
                }
        )
    };
    p.funcs.iter().any(|f| {
        // A key's address goes to the runtime alone, which the interpreter has its own of.
        let keys = || f.pinned.iter().filter(|p| p.key).flat_map(|p| &p.slots);
        let key =
            |i: &Inst| matches!(i, Inst::AddrOf { local, .. } if keys().any(|(l, _)| l == local));
        f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| own(i) && !key(i))
    })
}

/// Whether `m` looks through a pointer or at its address. The pointer may be C's, and the
/// interpreter has no memory that it could name: a view it passes to C is a copy.
fn reads_pointers(m: &yan_core::ast::Module) -> bool {
    use yan_core::ast::ItemKind as K;
    let ops = ["read", "take", "write", "offset", "addr"].map(|f| format!("std.ptr.{f}"));
    let body = |f: &yan_core::ast::FnDef| {
        let calls = |b| ops.iter().any(|p| yan_core::facts::calls(b, p));
        f.body.as_ref().is_some_and(calls)
    };
    m.items.iter().any(|i| match &i.kind {
        K::Fn(f) => body(f),
        K::Inst(i) => body(&i.def),
        K::Impl(i) => i.fns.iter().any(body),
        _ => false,
    })
}

/// The leak report of 6.9 (R1098).
const LEAK_CODE: &str = "W862";

/// Run `p` on the abstract-byte machine, on a thread with room for deep recursion. A `hosted` run
/// makes C calls for real, in place of the interpreter (RFC 0237).
fn machine(p: &yan_mir::Program, ub: Option<UbRun>, hosted: bool) -> ExitCode {
    // The thread runs in the command's local debug mode (8.3, R1492).
    let debug_mode = yan_rt::panic_text::Mode::here();
    let result = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, || {
                let _guard = yan_rt::stack_guard::enter_thread();
                debug_mode.enter(|| match ub {
                    None if hosted => yan_machine::run_hosted(p, leave),
                    _ => yan_machine::run_seeded(p, ub.is_some(), ub.map_or(0, |u| u.seed)),
                })
            })
            .expect("a thread starts")
            .join()
            .expect("the machine does not panic")
    });
    let _ = std::io::Write::flush(&mut std::io::stdout());
    match result {
        Ok(leaks) => {
            if ub.is_none() || leaks.is_empty() {
                return ExitCode::SUCCESS;
            }
            for l in &leaks {
                eprintln!(
                    "warning[{LEAK_CODE}]: leak: {} bytes allocated in `{}` live when main returned",
                    l.size, l.site
                );
            }
            if ub.is_some_and(|u| u.mode == UbMode::DenyLeaks) {
                ExitCode::from(EXIT_PANIC as u8)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(stop) => ExitCode::from(stopped(stop)),
    }
}

/// Reports why a machine run stopped; the exit code.
fn stopped(stop: yan_machine::Stop) -> u8 {
    use yan_machine::Stop;
    let tool_failure = |m: &str| {
        eprintln!("yan: {m}");
        TOOL_FAILURE
    };
    match stop {
        Stop::Panic { kind, message, .. } => {
            eprintln!("panic({kind}): {message}");
            yan_rt::abi::panic_exit(kind) as u8
        }
        Stop::Fail(msg, code) => {
            eprintln!("{msg}");
            code as u8
        }
        Stop::Halted(status) => status as u8,
        Stop::Unsupported(what) => tool_failure(&format!("not supported yet: {what}")),
        Stop::Ub(item, what) => {
            eprintln!("ub({item}): {what}");
            EXIT_PANIC as u8
        }
        Stop::Fault(what) => tool_failure(&format!("machine fault: {what}")),
        // Only a property test case is discarded, and `yan run` runs none.
        Stop::Discarded => {
            tool_failure("machine fault: a discarded property test case outside `yan test`")
        }
        // `yan run --ub` runs under no budget.
        Stop::Limit(l) => tool_failure(&format!(
            "machine fault: a `{l}` limit on a run with no budget"
        )),
    }
}

/// Ends a hosted run that stopped inside a callback: no one can unwind the C frames above it.
fn leave(stop: yan_machine::Stop) -> ! {
    let _ = std::io::Write::flush(&mut std::io::stdout());
    std::process::exit(stopped(stop).into())
}

fn native(
    file: &str,
    files: &[(String, PathBuf)],
    m: &yan_core::ast::Module,
    build: yan_core::build_mode::BuildMode,
    jit: Jit,
    tape: Tape,
) -> ExitCode {
    let jit = match jit {
        Jit::Lazy => yan_cg_cranelift::Jit::Lazy,
        Jit::Eager => yan_cg_cranelift::Jit::Eager,
    };
    let program = match lower_native(file, files, m, build) {
        Ok(p) => p,
        Err(code) => return code,
    };
    let compiled = yan_cg_cranelift::compile_with(&program, jit);
    match compiled {
        Ok(c) => {
            match tape {
                Tape::None => {}
                Tape::Record(path) => yan_rt::replay::record_run(path.to_path_buf()),
                Tape::Replay(path) => {
                    let read = std::fs::read(path).map_err(|e| e.to_string());
                    if let Err(e) = read.and_then(|t| yan_rt::replay::replay_run(&t)) {
                        return tool_failure(&format!("{}: {e}", path.display()));
                    }
                    println!("{}", debug::STARTED);
                }
            }
            c.run();
            ExitCode::SUCCESS
        }
        Err(what) => tool_failure(&format!("not supported yet: {what}")),
    }
}

fn tree(dir: &Path, format: Option<Format>) -> ExitCode {
    let (modules, issues) = yan_db::scan_layout(dir);
    let diags = yan_db::layout_diagnostics(&issues);
    if matches!(format, Some(Format::Json)) {
        emit_records(&diags, format);
    } else {
        for m in &modules {
            println!("{}\t{}", m.path.join("."), m.file.display());
        }
        print_diags(&diags);
    }
    if diags.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn dep_result(r: Result<Vec<String>, deps::Failure>) -> ExitCode {
    match r {
        Ok(lines) => {
            lines.iter().for_each(|l| println!("{l}"));
            ExitCode::SUCCESS
        }
        Err(deps::Failure::Diag(d)) => {
            print_diags(&[*d]);
            ExitCode::FAILURE
        }
        Err(deps::Failure::Msg(m)) => tool_failure(&m),
    }
}

fn tool_failure(msg: &str) -> ExitCode {
    eprintln!("yan: {msg}");
    ExitCode::from(TOOL_FAILURE)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn case_flags_name_a_level_of_8_5_or_none() {
        let level = |f: &str| Level::of_flags(f).ok();
        assert!(level("") == Some(Level::Check));
        assert!(level("--strict") == Some(Level::Check));
        assert!(level("--level release") == Some(Level::Release));
        assert!(level("--strict --level=prove") == Some(Level::Prove));
        assert!(level("--level relase").is_none());
        assert!(level("--level").is_none());
    }

    #[test]
    fn locked_check_distinguishes_absent_invalid_and_unreadable_manifests() {
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("package.yag");
        let check = || check_project_lock(root.path(), true, false);
        assert!(check().is_ok());
        std::fs::write(
            &path,
            r#"package: Package = Package(dependencies=["@a/b 1"], dependencies=[])"#,
        )
        .unwrap();
        assert_eq!(check().unwrap_err().code, "E018");
        std::fs::write(
            &path,
            r#"package: Package = Package(dependencies=["@a/b 1"])"#,
        )
        .unwrap();
        assert_eq!(check().unwrap_err().code, "E020");
        std::fs::write(&path, [0xff]).unwrap();
        assert_eq!(check().unwrap_err().code, "E018");
    }

    #[test]
    fn a_dependency_check_failure_names_the_dependency() {
        // Each misspelt name is an error with a fix to verify; more than the budget fail.
        let src: String = (0..65)
            .map(|i| format!("def f{i}(count: int) -> int:\n    return coutn\n"))
            .collect();
        let mut db = Database::new(false, false);
        let dep = db.file(Path::new("vendor/dep/m.yag"), &src);
        let err = dependency_errors(&db, dep).unwrap_err();
        assert_eq!(
            err,
            "dependency vendor/dep/m.yag: automatic fix verification exceeded its work budget"
        );
    }

    #[test]
    fn selfhost_reader_distinguishes_projection_from_generic_call() {
        let src = concat!(
            include_str!("../../../selfhost/s0/core_lex.yn"),
            include_str!("../../../selfhost/s0/core_parse.yn"),
            include_str!("../../../selfhost/s0/core_print.yn"),
            r#"
main() uses io =
  let parsed = parse("module m\nfn f() -> Unit {\n    a[\"x\"]\n    ()\n    f[i64]()\n}\n")
  match parsed.module
    Some(m) -> io.print(print_module(m))
    None -> io.print("parse failed")
"#,
        );
        let mut db = yan_db::Database::new(false, false);
        let input = db.file(std::path::Path::new("core_reader.yn"), src);
        let yan_db::Loaded::Ready(module, _, _) = yan_db::load(&db, input).as_ref().unwrap() else {
            panic!(
                "selfhost reader did not load: {:?}",
                yan_db::load(&db, input).as_ref().err()
            );
        };
        let mut output = Vec::new();
        assert_eq!(yan_interp::run(module, &mut output).unwrap(), 0);
        let output = String::from_utf8(output).unwrap();
        assert!(
            output.contains("a[\"x\"]\n    ()\n    f[i64]()"),
            "{output}"
        );
    }

    /// A failing check names its item by the hash `yan hash` gives it, on the interpreter and in
    /// native code, though both run the item rewritten: drops elaborated, a place argument
    /// passed by value-result, a generic made an instance (R796, #3673).
    #[test]
    fn a_contract_failure_names_the_checked_item_hash_on_both_backends() {
        use yan_core::build_mode::BuildMode;
        let failing = |item: &str, src: &str| {
            let m = yan_core::parse("t.yir", src).0.expect("parses");
            let want = (yan_core::hash::hash_module(&m).unwrap().into_iter())
                .find(|h| h.key == item)
                .expect("hashed")
                .identity
                .group;
            let run_m = yan_opt::interp_module("t.yir", &m).expect("elaborates");
            let named = |r: Result<_, yan_interp::Stop>, how: &str| {
                let Err(yan_interp::Stop::Panic(p)) = r else {
                    panic!("expected a panic, {how}")
                };
                let got = p.fields.iter().find_map(|(n, v)| match v {
                    yan_interp::Operand::Hash(h) if n == "item" => Some(*h),
                    _ => None,
                });
                assert_eq!(got, Some(*want.as_bytes()), "{how}, {item}");
            };
            let run = yan_interp::run_in(
                &run_m,
                &m,
                &mut Vec::new(),
                Vec::new(),
                BuildMode::CheckedAll,
            );
            named(run.map(|_| ()), "interpreter");
            // Every other interpreter entry point names it too (#3771).
            let limits = yan_interp::Limits::default();
            let test = yan_interp::test(&run_m, &m, "main", limits, &mut Vec::new());
            named(test.map(|_| ()), "test");
            let runs = |_| 0;
            let bench = yan_interp::bench(&run_m, &m, "main", limits, &mut Vec::new(), &runs);
            named(bench.result.map(|_| ()), "bench");
            let (prof, _) = yan_interp::prof::run(&run_m, &m, &mut Vec::new(), Vec::new());
            named(prof.map(|_| ()), "profile");
            let opt = yan_opt::optimize("t.yir", &m).expect("optimizes");
            let (prog, _) =
                yan_mir::lower_in(&opt, &m, BuildMode::CheckedAll, Made::Program).expect("lowers");
            let native: Vec<&str> = (prog.funcs.iter().flat_map(|f| &f.blocks))
                .filter_map(|b| match &b.term {
                    yan_mir::Term::PanicFields { kind, fields, .. }
                        if kind.starts_with("contract") =>
                    {
                        fields.iter().find_map(|(n, v)| match (n, v) {
                            (yan_mir::Operand::Str(n), yan_mir::Operand::Str(h))
                                if prog.strings[*n as usize] == "item" =>
                            {
                                Some(prog.strings[*h as usize].as_str())
                            }
                            _ => None,
                        })
                    }
                    _ => None,
                })
                .collect();
            assert_eq!(native, [want.to_hex().as_str()], "native, {item}");
        };
        failing(
            "f",
            "module t\nrecord P { x: i64 }\n\
             fn bump(inout p: P) -> Unit {\n let t: i64 = p.x\n p.x = add_checked_i64(let t, let 1)\n ret ()\n}\n\
             fn f(let n: i64) -> i64\n requires gt_i64(let n, let 0)\n{\n\
             let a: P = P { x: 1 }\n var b: List[P] = std.list.new[P]()\n\
             std.list.append[P](inout b, sink a)\n var s: List[P] = move b\n bump(inout s[0])\n\
             let c: i64 = s[0].x\n let d: i64 = add_checked_i64(let n, let c)\n ret d\n}\n\
             fn main() -> Unit {\n let r: i64 = f(let -1)\n ret ()\n}\n",
        );
        failing(
            "g",
            "module t\nfn g[T: Type](let x: T, let n: i64) -> T\n requires gt_i64(let n, let 0)\n{\n ret x\n}\n\
             fn main() -> Unit {\n let r: i64 = g[i64](let 1, let -1)\n ret ()\n}\n",
        );
    }

    /// The real selfhost driver with small parser and printer stubs, run on `args`: its exit code
    /// and output. The corpus parity script checks the full reader on both backends.
    fn selfhost_core_reader(args: Vec<String>) -> (i32, String) {
        let src = concat!(
            include_str!("../../../selfhost/s0/core_main.yn"),
            r#"
type StubSpan = { line: int, col: int }
type StubDiag = { code: str, span: StubSpan }
type StubParse = { diags: List[StubDiag], module: Option[str] }
parse(src: str) -> StubParse uses none =
  StubParse(diags: [], module: None)
print_module(m: str) -> str uses none =
  m.copy()
"#,
        );
        let mut db = yan_db::Database::new(false, false);
        let input = db.file(std::path::Path::new("core_main.yn"), src);
        let yan_db::Loaded::Ready(module, _, _) = yan_db::load(&db, input).as_ref().unwrap() else {
            panic!("selfhost reader did not load");
        };
        let mut out = Vec::new();
        let (code, _) = yan_interp::run_reporting(module, &mut out, args).unwrap();
        (code, String::from_utf8(out).unwrap())
    }

    #[cfg(unix)]
    #[test]
    fn selfhost_core_reader_skips_directory_aliases() {
        let root = tempfile::tempdir().unwrap();
        let corpus = root.path().join("corpus");
        std::fs::create_dir_all(corpus.join("real")).unwrap();
        std::fs::write(corpus.join("real/t.yir"), "").unwrap();
        std::os::unix::fs::symlink("real", corpus.join("alias")).unwrap();
        let (code, out) = selfhost_core_reader(vec![corpus.display().to_string()]);
        assert_eq!(code, 0);
        assert_eq!(
            out.lines()
                .filter(|l| l.starts_with("file "))
                .collect::<Vec<_>>(),
            [format!("file {}", corpus.join("real/t.yir").display())]
        );
    }

    #[test]
    fn selfhost_core_reader_fails_an_argument_its_grant_refuses() {
        // A leading `..` is outside the argument's own grant, so neither form is read.
        for arg in ["../corpus", "../corpus/t.yir"] {
            let (code, out) = selfhost_core_reader(vec![arg.to_owned()]);
            assert_ne!(code, 0, "{arg}: {out}");
            assert!(
                out.contains(&format!("cannot read {arg}: not granted")),
                "{out}"
            );
        }
    }

    #[test]
    fn the_skill_is_the_primer_and_its_examples() {
        assert!(SKILL.starts_with("You write Yan Agent"));
        assert_eq!(SKILL.matches("```yag").count(), 5);
    }

    #[test]
    fn test_ub_refuses_each_flag_it_cannot_honour_and_names_it() {
        assert_eq!(ub_refused(UbWith::default()), None);
        let cases = [
            (
                UbWith {
                    sim: true,
                    ..UbWith::default()
                },
                "--sim",
            ),
            (
                UbWith {
                    cases: true,
                    ..UbWith::default()
                },
                "--cases",
            ),
            (
                UbWith {
                    bench: true,
                    ..UbWith::default()
                },
                "--bench",
            ),
            (
                UbWith {
                    update: true,
                    ..UbWith::default()
                },
                "--update",
            ),
        ];
        for (with, flag) in cases {
            let why = ub_refused(with).expect("refused");
            assert!(
                why.starts_with(&format!("not supported yet: `yan test --ub {flag}`")),
                "{why}"
            );
        }
    }
}
