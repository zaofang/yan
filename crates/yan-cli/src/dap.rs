//! `yan debug --dap` (18.7, R306): the interpreter's Debug Adapter Protocol server on stdio, over
//! the same trace query engine as `yan debug` and the MCP `debug` tool.
//!
//! `launch` records the run (replaying `trace` when given); every request after it reads the
//! record, so reverse execution (`stepBack`, `reverseContinue`) is as cheap as forward. The
//! record is of a finished run, so `setVariable` is refused until a live VM backs a session.

use std::io::{BufRead, Write};
use std::path::PathBuf;
use std::process::ExitCode;

use serde_json::{Value, json};
use yan_interp::debug::{Db, Hit, Loc, Motion, Query};

use crate::debug::{Target, answer, record};

/// Serve DAP on stdin and stdout until `disconnect` or the end of input.
pub(crate) fn serve(max_ops: usize) -> ExitCode {
    let mut input = std::io::stdin().lock();
    let mut out = std::io::stdout().lock();
    serve_on(&mut input, &mut out, max_ops);
    ExitCode::SUCCESS
}

/// One message: its `Content-Length` header and JSON body.
fn read_message(input: &mut dyn BufRead) -> Option<Value> {
    let mut len = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(n) = line.strip_prefix("Content-Length:") {
            len = n.trim().parse().ok();
        }
    }
    let mut body = vec![0; len?];
    input.read_exact(&mut body).ok()?;
    serde_json::from_slice(&body).ok()
}

/// The launched program: file, trace, test function and arguments.
type Launch = (PathBuf, Option<Vec<u8>>, Option<String>, Vec<String>);

struct Server<'o> {
    out: &'o mut dyn Write,
    seq: u64,
    max_ops: usize,
    db: Option<Db>,
    target: Option<Launch>,
    cursor: u32,
    breaks: Vec<Loc>,
    stop_on_entry: bool,
    /// Where the request being answered moves the cursor, and why, sent after its response.
    pending: Option<u32>,
    reason: &'static str,
    /// Whether that move went backward, so running out of statements stops at the start.
    moved_back: bool,
}

impl Server<'_> {
    fn send(&mut self, mut v: Value) {
        self.seq += 1;
        v["seq"] = json!(self.seq);
        let body = v.to_string();
        let _ = write!(self.out, "Content-Length: {}\r\n\r\n{body}", body.len());
        let _ = self.out.flush();
    }

    fn event(&mut self, event: &str, body: Value) {
        self.send(json!({"type": "event", "event": event, "body": body}));
    }

    fn stopped(&mut self) {
        let (to, reason) = (self.pending, self.reason);
        match to {
            Some(s) => {
                self.cursor = s;
                self.event(
                    "stopped",
                    json!({"reason": reason, "threadId": 1, "allThreadsStopped": true}),
                );
            }
            None if self.moved_back => {
                self.event(
                    "stopped",
                    json!({"reason": "step", "threadId": 1, "description": "the start of the run"}),
                );
            }
            None => {
                let end = self.db.as_ref().map_or(String::new(), |d| d.end().render());
                self.event(
                    "output",
                    json!({"category": "console", "output": format!("the run {end}\n")}),
                );
                self.event("terminated", json!({}));
            }
        }
    }
}

/// Serve DAP messages from `input` to `out`.
pub(crate) fn serve_on(input: &mut dyn BufRead, out: &mut dyn Write, max_ops: usize) {
    let mut s = Server {
        out,
        seq: 0,
        max_ops,
        db: None,
        target: None,
        cursor: 0,
        breaks: Vec::new(),
        stop_on_entry: false,
        pending: None,
        reason: "step",
        moved_back: false,
    };
    while let Some(req) = read_message(input) {
        let command = req["command"].as_str().unwrap_or("").to_owned();
        let args = req["arguments"].clone();
        let r = s.request(&command, &args);
        let done = matches!(command.as_str(), "disconnect" | "terminate");
        let mut resp = json!({
            "type": "response",
            "request_seq": req["seq"],
            "command": command,
            "success": r.is_ok(),
        });
        match &r {
            Ok((body, _)) => resp["body"] = body.clone(),
            Err(msg) => resp["message"] = json!(msg),
        }
        s.send(resp);
        if let Ok((_, Some(after))) = r {
            after(&mut s);
        }
        if done {
            break;
        }
    }
}

type After = fn(&mut Server);

/// Send the `stopped` (or `terminated`) event of the move a request made.
const STOP: Option<After> = Some(|s: &mut Server| s.stopped());

impl Server<'_> {
    fn db(&self) -> Result<&Db, String> {
        self.db
            .as_ref()
            .ok_or_else(|| "no program: send `launch` first".to_owned())
    }

    fn motion(&mut self, m: Motion) -> Result<(Value, Option<After>), String> {
        let to = self.db()?.motion(m, self.cursor);
        self.go(to, "step", matches!(m, Motion::Back | Motion::BackInto));
        Ok((json!({}), STOP))
    }

    fn go(&mut self, to: Option<u32>, reason: &'static str, back: bool) {
        self.pending = to;
        self.reason = reason;
        self.moved_back = back;
    }

    fn request(&mut self, command: &str, args: &Value) -> Result<(Value, Option<After>), String> {
        Ok(match command {
            "initialize" => (
                json!({
                    "supportsConfigurationDoneRequest": true,
                    "supportsStepBack": true,
                    "supportsEvaluateForHovers": true,
                    "supportsSetVariable": false,
                }),
                None,
            ),
            "launch" => {
                let program = args["program"].as_str().ok_or("`launch` needs `program`")?;
                let trace = match args["trace"].as_str() {
                    Some(p) => Some(std::fs::read(p).map_err(|e| format!("{p}: {e}"))?),
                    None => None,
                };
                let test = args["test"].as_str().map(str::to_owned);
                let argv: Vec<String> = args["args"]
                    .as_array()
                    .map(|a| {
                        a.iter()
                            .filter_map(|x| x.as_str().map(str::to_owned))
                            .collect()
                    })
                    .unwrap_or_default();
                let file = PathBuf::from(program);
                let db = record(&Target {
                    file: &file,
                    trace: trace.clone(),
                    test: test.clone(),
                    args: argv.clone(),
                    max_ops: self.max_ops,
                })?;
                self.cursor = db.first().unwrap_or(0);
                self.db = Some(db);
                self.target = Some((file, trace, test, argv));
                self.stop_on_entry = args["stopOnEntry"].as_bool() == Some(true);
                (
                    json!({}),
                    Some(|s: &mut Server| s.event("initialized", json!({}))),
                )
            }
            "setBreakpoints" => {
                let path = args["source"]["path"].as_str().map(str::to_owned);
                let lines: Vec<u32> = args["breakpoints"]
                    .as_array()
                    .map(|bs| {
                        bs.iter()
                            .filter_map(|b| b["line"].as_u64())
                            .map(|l| l as u32)
                            .collect()
                    })
                    .unwrap_or_default();
                self.breaks.retain(|b| b.file != path);
                let db = self.db()?;
                let verified: Vec<Value> = lines
                    .iter()
                    .map(|&line| {
                        let loc = Loc {
                            file: path.clone(),
                            line,
                            hit: Hit::All,
                        };
                        let ok = db.step_at(&yan_interp::debug::Pos::Loc(loc)).is_ok();
                        json!({"verified": ok, "line": line})
                    })
                    .collect();
                self.breaks.extend(lines.into_iter().map(|line| Loc {
                    file: path.clone(),
                    line,
                    hit: Hit::All,
                }));
                (json!({"breakpoints": verified}), None)
            }
            "configurationDone" => {
                let db = self.db()?;
                let first = db.first();
                let (to, reason) = if self.stop_on_entry || self.breaks.is_empty() {
                    (first, "entry")
                } else {
                    let to = match first {
                        Some(f) if db.at_break(f, &self.breaks) => Some(f),
                        Some(f) => db.continue_to(f, &self.breaks, false),
                        None => None,
                    };
                    (to, "breakpoint")
                };
                self.go(to, reason, false);
                (json!({}), STOP)
            }
            "threads" => (json!({"threads": [{"id": 1, "name": "main"}]}), None),
            "stackTrace" => {
                let db = self.db()?;
                let frames: Vec<Value> = db
                    .stack(self.cursor)
                    .iter()
                    .enumerate()
                    .map(|(i, f)| {
                        json!({
                            "id": i,
                            "name": f.func,
                            "source": {"path": f.file, "name": PathBuf::from(&f.file).file_name().map(|n| n.to_string_lossy().into_owned())},
                            "line": f.line,
                            "column": f.col,
                        })
                    })
                    .collect();
                (
                    json!({"stackFrames": frames, "totalFrames": frames.len()}),
                    None,
                )
            }
            "scopes" => {
                let id = args["frameId"].as_u64().unwrap_or(0);
                (
                    json!({"scopes": [{"name": "Locals", "variablesReference": id + 1, "expensive": false}]}),
                    None,
                )
            }
            "variables" => {
                let db = self.db()?;
                let i = args["variablesReference"]
                    .as_u64()
                    .unwrap_or(1)
                    .saturating_sub(1) as usize;
                let stack = db.stack(self.cursor);
                let f = stack.get(i).ok_or("no such frame")?;
                let vars: Vec<Value> = db
                    .locals(f.frame, self.cursor)
                    .into_iter()
                    .map(|(n, v)| json!({"name": n, "value": v, "variablesReference": 0}))
                    .collect();
                (json!({"variables": vars}), None)
            }
            "evaluate" => {
                let db = self.db()?;
                let text = args["expression"]
                    .as_str()
                    .ok_or("`evaluate` needs `expression`")?;
                let i = args["frameId"].as_u64().unwrap_or(0) as usize;
                let stack = db.stack(self.cursor);
                let f = stack.get(i).ok_or("no such frame")?.frame;
                let result = if Query::parse(text).is_ok() {
                    let (file, trace, test, argv) = self.target.clone().ok_or("no program")?;
                    let t = Target {
                        file: &file,
                        trace,
                        test,
                        args: argv,
                        max_ops: self.max_ops,
                    };
                    answer(db, &t, text)?.render(None).1
                } else {
                    db.eval_text(f, self.cursor, text)?
                };
                (json!({"result": result, "variablesReference": 0}), None)
            }
            "continue" => {
                let to = self.db()?.continue_to(self.cursor, &self.breaks, false);
                self.go(to, "breakpoint", false);
                (json!({"allThreadsContinued": true}), STOP)
            }
            "reverseContinue" => {
                let db = self.db()?;
                let to = db
                    .continue_to(self.cursor, &self.breaks, true)
                    .or_else(|| db.first());
                self.go(to, "breakpoint", true);
                (json!({}), STOP)
            }
            "next" => return self.motion(Motion::Next),
            "stepIn" => return self.motion(Motion::Step),
            "stepOut" => return self.motion(Motion::Out),
            "stepBack" => return self.motion(Motion::Back),
            "setVariable" => {
                return Err("not supported yet: setting a variable; the session reads a recorded run, and changing a value needs a live VM (R306)".into());
            }
            "disconnect" | "terminate" => (json!({}), None),
            c => return Err(format!("not supported yet: the `{c}` request")),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frame(v: Value) -> String {
        let body = v.to_string();
        format!("Content-Length: {}\r\n\r\n{body}", body.len())
    }

    fn messages(mut out: &[u8]) -> Vec<Value> {
        let mut all = Vec::new();
        while let Some(m) = read_message(&mut out) {
            all.push(m);
        }
        all
    }

    #[test]
    fn a_dap_client_breaks_steps_back_and_reads_variables() {
        let dir = std::env::temp_dir().join(format!("yan-dap-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("m.yag");
        std::fs::write(
            &p,
            "def sq(x: int) -> int:\n    y = x * x\n    return y\n\npub def main() uses io:\n    a = sq(3)\n    b = sq(a)\n    io.print(b)\n",
        )
        .unwrap();
        let path = p.display().to_string();
        let reqs = [
            json!({"command": "initialize", "arguments": {}}),
            json!({"command": "launch", "arguments": {"program": path}}),
            json!({"command": "setBreakpoints", "arguments": {"source": {"path": path}, "breakpoints": [{"line": 3}, {"line": 40}]}}),
            json!({"command": "configurationDone"}),
            json!({"command": "stackTrace", "arguments": {"threadId": 1}}),
            json!({"command": "variables", "arguments": {"variablesReference": 1}}),
            json!({"command": "continue", "arguments": {"threadId": 1}}),
            json!({"command": "evaluate", "arguments": {"expression": "y + 1", "frameId": 0}}),
            json!({"command": "stepBack", "arguments": {"threadId": 1}}),
            json!({"command": "variables", "arguments": {"variablesReference": 1}}),
            json!({"command": "setVariable", "arguments": {"variablesReference": 1, "name": "y", "value": "0"}}),
            json!({"command": "continue", "arguments": {"threadId": 1}}),
            json!({"command": "continue", "arguments": {"threadId": 1}}),
            json!({"command": "disconnect"}),
        ];
        let input: String = reqs
            .iter()
            .enumerate()
            .map(|(i, r)| {
                let mut r = r.clone();
                r["seq"] = json!(i + 1);
                r["type"] = json!("request");
                frame(r)
            })
            .collect();
        let mut out = Vec::new();
        serve_on(&mut input.as_bytes(), &mut out, yan_interp::debug::MAX_OPS);
        let all = messages(&out);
        let resp = |cmd: &str, n: usize| {
            all.iter()
                .filter(|m| m["type"] == "response" && m["command"] == cmd)
                .nth(n)
                .cloned()
                .unwrap_or_else(|| panic!("no response {n} to {cmd}: {all:?}"))
        };
        let events: Vec<&str> = all
            .iter()
            .filter(|m| m["type"] == "event")
            .map(|m| m["event"].as_str().unwrap())
            .collect();
        assert_eq!(resp("initialize", 0)["body"]["supportsStepBack"], true);
        let bps = &resp("setBreakpoints", 0)["body"]["breakpoints"];
        assert_eq!(
            (&bps[0]["verified"], &bps[1]["verified"]),
            (&json!(true), &json!(false))
        );
        assert_eq!(
            resp("stackTrace", 0)["body"]["stackFrames"][0]["name"],
            "sq"
        );
        assert_eq!(
            resp("stackTrace", 0)["body"]["stackFrames"][1]["name"],
            "main"
        );
        let vars = &resp("variables", 0)["body"]["variables"];
        assert_eq!(
            vars[1],
            json!({"name": "y", "value": "9", "variablesReference": 0})
        );
        assert_eq!(resp("evaluate", 0)["body"]["result"], "82");
        let vars = resp("variables", 1)["body"]["variables"].clone();
        assert_eq!(
            vars,
            json!([{"name": "x", "value": "9", "variablesReference": 0}]),
            "stepBack goes to the statement before the breakpoint, before `y` is written: {all:?}"
        );
        assert_eq!(resp("setVariable", 0)["success"], false);
        assert_eq!(
            events,
            [
                "initialized",
                "stopped",
                "stopped",
                "stopped",
                "stopped",
                "output",
                "terminated"
            ],
            "{all:?}"
        );
    }
}
