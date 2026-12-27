//! `yan lsp` (18.6): the language server over stdio. This crate is only the protocol shell:
//! it maps LSP messages to `yan-ide` calls and back. No analysis lives here, and no LSP type
//! reaches `yan-ide`.

mod pos;

use lsp_server::{Connection, ErrorCode, Message, Notification, Request, RequestId, Response};
use pos::Encoding;
use serde_json::{Value, json};
use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;
use yan_diag::{Diagnostic, Severity, Span};
use yan_ide::{Database, SourceFile, SymbolKind};

/// Serve one client on stdio until it asks to exit.
pub fn run() -> Result<(), String> {
    let (conn, io) = Connection::stdio();
    let mut server = Server::new();
    let (id, params) = conn.initialize_start().map_err(|e| e.to_string())?;
    let result = server.initialize(&params);
    conn.initialize_finish(id, result)
        .map_err(|e| e.to_string())?;
    while let Ok(msg) = conn.receiver.recv() {
        if let Message::Request(r) = &msg
            && conn.handle_shutdown(r).map_err(|e| e.to_string())?
        {
            break;
        }
        for out in server.on_message(msg) {
            conn.sender.send(out).map_err(|e| e.to_string())?;
        }
    }
    drop(conn);
    io.join().map_err(|e| e.to_string())
}

struct Doc {
    file: SourceFile,
    lines: Arc<pos::LineOffsets>,
}

/// Session state: the query database and the open documents, keyed by URI.
pub struct Server {
    db: Database,
    docs: HashMap<String, Doc>,
    encoding: Encoding,
}

impl Default for Server {
    fn default() -> Self {
        Self::new()
    }
}

impl Server {
    pub fn new() -> Self {
        Self {
            db: Database::new(false, false).with_analysis(yan_ide::Analysis::Editor),
            docs: HashMap::new(),
            encoding: Encoding::Utf16,
        }
    }

    /// The `initialize` result. Negotiates `utf-8` positions when the client offers them (3.3).
    pub fn initialize(&mut self, params: &Value) -> Value {
        let offered = &params["capabilities"]["general"]["positionEncodings"];
        if offered
            .as_array()
            .is_some_and(|a| a.iter().any(|e| e == "utf-8"))
        {
            self.encoding = Encoding::Utf8;
        }
        json!({
            "capabilities": {
                "positionEncoding": self.encoding.name(),
                "textDocumentSync": { "openClose": true, "change": 1 },
                "hoverProvider": true,
                "signatureHelpProvider": { "triggerCharacters": ["(", ","] },
                "completionProvider": {},
                "documentFormattingProvider": true,
                "documentSymbolProvider": true,
                "codeActionProvider": { "codeActionKinds": ["quickfix", "refactor.rewrite"] },
            },
            "serverInfo": { "name": "yan", "version": env!("CARGO_PKG_VERSION") },
        })
    }

    /// The messages the server sends in answer to one from the client. A panic while handling
    /// one becomes an I002 record (#2231): a request fails with `InternalError`, a notification
    /// is answered with an error log message, and the server keeps serving.
    pub fn on_message(&mut self, msg: Message) -> Vec<Message> {
        let id = match &msg {
            Message::Request(r) => Some(r.id.clone()),
            _ => None,
        };
        guarded(id, || match msg {
            Message::Request(r) => vec![Message::Response(self.request(r))],
            Message::Notification(n) => self.notification(n),
            Message::Response(_) => Vec::new(),
        })
    }

    fn notification(&mut self, n: Notification) -> Vec<Message> {
        let p = &n.params;
        match n.method.as_str() {
            "textDocument/didOpen" => {
                let d = &p["textDocument"];
                match (d["uri"].as_str(), d["text"].as_str()) {
                    (Some(uri), Some(text)) => self.update(uri, text),
                    _ => Vec::new(),
                }
            }
            "textDocument/didChange" => {
                let uri = p["textDocument"]["uri"].as_str();
                // Full sync: the last change carries the whole text.
                let text = p["contentChanges"]
                    .as_array()
                    .and_then(|c| c.last())
                    .and_then(|c| c["text"].as_str());
                match (uri, text) {
                    (Some(uri), Some(text)) => self.update(uri, text),
                    _ => Vec::new(),
                }
            }
            "textDocument/didClose" => match p["textDocument"]["uri"].as_str() {
                Some(uri) if self.docs.remove(uri).is_some() => {
                    vec![publish(uri, Vec::new())]
                }
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// The text of the file at `path` as the session sees it: an open document's, else what is
    /// on disk.
    fn text_at(&self, path: &str) -> Option<String> {
        self.docs
            .values()
            .find(|d| d.file.path(&self.db).display().to_string() == path)
            .map(|d| d.file.text(&self.db).clone())
            .or_else(|| std::fs::read_to_string(path).ok())
    }

    fn update(&mut self, uri: &str, text: &str) -> Vec<Message> {
        let path = pos::uri_to_path(uri);
        let file = self.db.file(&path, text);
        let lines = Arc::new(pos::LineOffsets::new(text));
        for doc in self.docs.values_mut().filter(|doc| doc.file == file) {
            doc.lines = lines.clone();
        }
        self.docs.insert(uri.to_owned(), Doc { file, lines });
        // `ex` lines are part of the header (R210), checked as `yan check` checks them.
        // When only the `ex` pass fails, the written text's diagnostics still go out with it.
        let diags = match yan_ide::diagnostics(&self.db, file) {
            Ok(mut d) => {
                let ex = yan_ide::examples::ex_errors(&mut self.db, &path, text);
                let failed = ex
                    .as_ref()
                    .err()
                    .map(|msg| tool_failure(&yan_ide::examples::failure(msg)));
                d.extend(ex.unwrap_or_default());
                d.iter()
                    .map(|d| diagnostic(d, uri, text, self.encoding, &|p| self.text_at(p)))
                    .chain(failed)
                    .collect()
            }
            Err(msg) => vec![tool_failure(&msg)],
        };
        vec![publish(uri, diags)]
    }

    fn request(&mut self, r: Request) -> Response {
        let Request { id, method, params } = r;
        let result = match method.as_str() {
            "textDocument/hover" => self.hover(&params),
            "textDocument/signatureHelp" => self.signature_help(&params),
            "textDocument/completion" => self.completion(&params),
            "textDocument/formatting" => self.formatting(&params),
            "textDocument/documentSymbol" => self.symbols(&params),
            "textDocument/codeAction" => self.code_actions(&params),
            _ => {
                return Response::new_err(
                    id,
                    ErrorCode::MethodNotFound as i32,
                    format!("unsupported: {method}"),
                );
            }
        };
        match result {
            Ok(v) => Response::new_ok(id, v),
            Err(msg) => Response::new_err(id, ErrorCode::RequestFailed as i32, msg),
        }
    }

    /// The open document a request names: its text and database input.
    fn doc(&self, params: &Value) -> Result<(String, SourceFile), String> {
        let uri = params["textDocument"]["uri"]
            .as_str()
            .ok_or("no textDocument.uri")?;
        let doc = self
            .docs
            .get(uri)
            .ok_or_else(|| format!("not open: {uri}"))?;
        Ok((uri.to_owned(), doc.file))
    }

    fn hover(&self, params: &Value) -> Result<Value, String> {
        let (_, file) = self.doc(params)?;
        let text = file.text(&self.db);
        let (line, col) = pos::from_lsp(text, &params["position"], self.encoding);
        Ok(match yan_ide::hover(&self.db, file, line, col) {
            None => Value::Null,
            Some(h) => json!({
                "contents": {
                    "kind": if h.markdown { "markdown" } else { "plaintext" },
                    "value": h.text,
                },
                "range": range(h.span, text, self.encoding),
            }),
        })
    }

    /// The signature of the call at the position, its active parameter and that parameter's
    /// doc (RFC 0120 D7).
    fn signature_help(&self, params: &Value) -> Result<Value, String> {
        let (_, file) = self.doc(params)?;
        let text = file.text(&self.db);
        let (line, col) = pos::from_lsp(text, &params["position"], self.encoding);
        Ok(match yan_ide::signature_help(&self.db, file, line, col) {
            None => Value::Null,
            Some(h) => json!({
                "signatures": [{
                    "label": h.label,
                    "documentation": h.doc.map(|d| json!({ "kind": "markdown", "value": d })),
                    "parameters": h.params.iter().map(|p| json!({
                        "label": p.label,
                        "documentation": p.doc.as_ref().map(|d| json!({ "kind": "markdown", "value": d })),
                    })).collect::<Vec<_>>(),
                }],
                "activeSignature": 0,
                "activeParameter": h.active,
            }),
        })
    }

    /// The module's names with their summaries; deprecated ones are tagged (RFC 0120 D7, R1321).
    fn completion(&self, params: &Value) -> Result<Value, String> {
        let (_, file) = self.doc(params)?;
        let text = file.text(&self.db);
        let (line, col) = pos::from_lsp(text, &params["position"], self.encoding);
        let items: Vec<Value> = yan_ide::completions(&self.db, file, line, col)
            .into_iter()
            .map(|c| {
                let kind = match c.kind {
                    yan_ide::CompletionKind::Function => 3,
                    yan_ide::CompletionKind::Type => 22,
                    yan_ide::CompletionKind::Trait => 8,
                    yan_ide::CompletionKind::Variant => 20,
                    yan_ide::CompletionKind::Const => 21,
                };
                let doc = [c.summary.clone(), c.deprecated.clone()]
                    .into_iter()
                    .flatten()
                    .collect::<Vec<_>>()
                    .join("\n\n");
                let mut item = json!({
                    "label": c.label,
                    "kind": kind,
                    "detail": c.detail,
                });
                if !doc.is_empty() {
                    item["documentation"] = json!({ "kind": "markdown", "value": doc });
                }
                if c.deprecated.is_some() {
                    item["tags"] = json!([1]);
                }
                item
            })
            .collect();
        Ok(Value::Array(items))
    }

    fn formatting(&self, params: &Value) -> Result<Value, String> {
        let (_, file) = self.doc(params)?;
        let text = file.text(&self.db);
        match yan_ide::canonical(file.path(&self.db), text) {
            Ok(new) if new == *text => Ok(json!([])),
            Ok(new) => {
                let end = pos::end_of(text, self.encoding);
                Ok(json!([{
                    "range": { "start": { "line": 0, "character": 0 }, "end": end },
                    "newText": new,
                }]))
            }
            // The module has errors: diagnostics already say so, and there is nothing to format.
            Err(yan_ide::ViewError::Diagnostics(_)) => Ok(Value::Null),
            Err(yan_ide::ViewError::Outside(m) | yan_ide::ViewError::Tool(m)) => Err(m),
        }
    }

    /// One quick fix per verified `auto` or `choice` fix of each diagnostic that touches the
    /// requested range. `auto` fixes are preferred.
    fn code_actions(&self, params: &Value) -> Result<Value, String> {
        let (_, file) = self.doc(params)?;
        let text = file.text(&self.db);
        let (uri, _) = self.doc(params)?;
        let (l0, c0) = pos::from_lsp(text, &params["range"]["start"], self.encoding);
        let (l1, c1) = pos::from_lsp(text, &params["range"]["end"], self.encoding);
        let diags = yan_ide::diagnostics(&self.db, file)?;
        let mut out = Vec::new();
        for d in &diags {
            let s = d.span;
            let touches = (s.line, s.col) <= (l1, c1) && (l0, c0) <= (s.end_line, s.end_col);
            if !touches {
                continue;
            }
            for fix in &d.fixes {
                let preferred = fix["applicability"] == "auto";
                if fix["verified"] != true || !(preferred || fix["applicability"] == "choice") {
                    continue;
                }
                let Some(title) = fix["title"].as_str() else {
                    continue;
                };
                let Some(edits) = fix["edits"].as_array().and_then(|es| {
                    es.iter()
                        .map(|e| text_edit(e, text, self.encoding))
                        .collect::<Option<Vec<_>>>()
                }) else {
                    continue;
                };
                out.push(json!({
                    "title": title,
                    "kind": "quickfix",
                    "isPreferred": preferred,
                    "diagnostics": [diagnostic(d, &uri, text, self.encoding, &|p| self.text_at(p))],
                    "edit": { "changes": { uri.clone(): edits } },
                }));
            }
        }
        // A doc skeleton for an undocumented item whose name the range touches (R1319).
        for stub in yan_ide::doc_stubs(&self.db, file, None).unwrap_or_default() {
            let s = stub.at;
            if !((s.line, s.col) <= (l1, c1) && (l0, c0) <= (s.end_line, s.end_col)) {
                continue;
            }
            let at = pos::to_lsp(text, stub.line, 1, self.encoding);
            out.push(json!({
                "title": format!("Insert a doc skeleton for `{}`", stub.item),
                "kind": "refactor.rewrite",
                "edit": { "changes": { uri.clone(): [
                    {"range": {"start": at, "end": at}, "newText": stub.text}
                ] } },
            }));
        }
        Ok(Value::Array(out))
    }

    fn symbols(&self, params: &Value) -> Result<Value, String> {
        let (uri, file) = self.doc(params)?;
        let text = file.text(&self.db);
        let lines = &self.docs[&uri].lines;
        let indexed_range = |s: Span| {
            json!({
                "start": lines.to_lsp(text, s.line, s.col, self.encoding),
                "end": lines.to_lsp(text, s.end_line, s.end_col, self.encoding),
            })
        };
        let out: Vec<Value> = yan_ide::symbols(&self.db, file)
            .iter()
            .map(|s| {
                json!({
                    "name": s.name,
                    "kind": symbol_kind(s.kind),
                    "range": indexed_range(s.span),
                    "selectionRange": indexed_range(s.name_span),
                })
            })
            .collect();
        Ok(Value::Array(out))
    }
}

/// A fix edit as an LSP text edit. The end of the replaced text follows from `search`, whose
/// length is in bytes like the span columns.
fn text_edit(e: &Value, text: &str, enc: Encoding) -> Option<Value> {
    let span: Span = serde_json::from_value(e["span"].clone()).ok()?;
    let search = e["search"].as_str()?;
    let mut lines = search.split('\n');
    let first = lines.next()?;
    let (end_line, end_col) = match lines.next_back() {
        None => (span.line, span.col + first.len() as u32),
        Some(last) => (
            span.line + search.matches('\n').count() as u32,
            last.len() as u32 + 1,
        ),
    };
    Some(json!({
        "range": {
            "start": pos::to_lsp(text, span.line, span.col, enc),
            "end": pos::to_lsp(text, end_line, end_col, enc),
        },
        "newText": e["text"].as_str()?,
    }))
}

fn symbol_kind(k: SymbolKind) -> u32 {
    match k {
        SymbolKind::Function => 12,
        SymbolKind::Record => 23,
        SymbolKind::Type => 5,
        SymbolKind::Trait => 11,
        SymbolKind::Impl => 3,
        SymbolKind::Const => 14,
        SymbolKind::Extern => 2,
    }
}

fn range(s: Span, text: &str, enc: Encoding) -> Value {
    json!({
        "start": pos::to_lsp(text, s.line, s.col, enc),
        "end": pos::to_lsp(text, s.end_line, s.end_col, enc),
    })
}

/// The LSP form of `d`, a diagnostic of the document `uri` whose text is `text`. A label in another
/// file (R290) is related information at that file's URI, its position read in `other`'s text of
/// it, or by byte column when that is not known. An error of another module the document's link
/// reads (R1477) sits at the document's start, names its file, and has its place as the first
/// related information (#3818).
fn diagnostic(
    d: &Diagnostic,
    uri: &str,
    text: &str,
    enc: Encoding,
    other: &dyn Fn(&str) -> Option<String>,
) -> Value {
    let elsewhere = !d.file.is_empty() && Path::new(&d.file) != pos::uri_to_path(uri);
    let at_other = |file: &str, span: Span| match other(file) {
        Some(t) => range(span, &t, enc),
        None => range(span, "", Encoding::Utf8),
    };
    let mut message = if elsewhere {
        format!("{}: {}", d.file, d.message)
    } else {
        d.message.clone()
    };
    for n in &d.notes {
        message.push_str("\nnote: ");
        message.push_str(n);
    }
    let own = elsewhere.then(|| {
        json!({
            "location": { "uri": pos::path_to_uri(&d.file), "range": at_other(&d.file, d.span) },
            "message": d.message,
        })
    });
    let related: Vec<Value> = own
        .into_iter()
        .chain(d.labels.iter().map(|l| {
            let location = match (l.file.is_empty(), elsewhere) {
                (true, false) => json!({ "uri": uri, "range": range(l.span, text, enc) }),
                (true, true) => {
                    json!({ "uri": pos::path_to_uri(&d.file), "range": at_other(&d.file, l.span) })
                }
                (false, _) => {
                    json!({ "uri": pos::path_to_uri(&l.file), "range": at_other(&l.file, l.span) })
                }
            };
            json!({ "location": location, "message": l.text })
        }))
        .collect();
    let at = if elsewhere {
        json!({ "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } })
    } else {
        range(d.span, text, enc)
    };
    json!({
        "range": at,
        "severity": match d.severity {
            Severity::Error => 1,
            Severity::Warning => 2,
            Severity::Note => 3,
        },
        "code": d.code,
        "source": "yan",
        "message": message,
        "relatedInformation": related,
    })
}

/// A failure of the tool itself (no front end, an unsupported construct), shown at the top.
fn tool_failure(msg: &str) -> Value {
    json!({
        "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } },
        "severity": 1,
        "source": "yan",
        "message": msg,
    })
}

/// Runs the handler for one message; a panic becomes an I002 record under the working directory
/// and an answer: an `InternalError` response to request `id`, or an error log message.
fn guarded(id: Option<RequestId>, handle: impl FnOnce() -> Vec<Message>) -> Vec<Message> {
    yan_ide::ice::catch(handle).unwrap_or_else(|ice| {
        let line = ice.report("", std::path::Path::new(".")).render_line(None);
        vec![match id {
            Some(id) => {
                Message::Response(Response::new_err(id, ErrorCode::InternalError as i32, line))
            }
            None => Message::Notification(Notification::new(
                "window/logMessage".to_owned(),
                json!({ "type": 1, "message": line }),
            )),
        }]
    })
}

fn publish(uri: &str, diagnostics: Vec<Value>) -> Message {
    Message::Notification(Notification::new(
        "textDocument/publishDiagnostics".to_owned(),
        json!({ "uri": uri, "diagnostics": diagnostics }),
    ))
}

#[cfg(test)]
mod alias_tests {
    use super::*;

    #[test]
    fn symbols_use_current_offsets_for_every_uri_of_a_file() {
        let mut server = Server::new();
        let uri = "file:///tmp/alias.yn";
        let alias = "file:///tmp/%61lias.yn";
        server.update(uri, &format!("-- {}\n", "x".repeat(80)));
        server.update(alias, "add(a: int, b: int) -> int = a + b\n");
        let symbols = |uri: &str| json!({ "textDocument": { "uri": uri } });
        let got = server.symbols(&symbols(uri)).unwrap();
        assert_eq!(got[0]["name"], "add");
        assert_eq!(got, server.symbols(&symbols(alias)).unwrap());
    }

    #[test]
    fn ex_line_errors_are_published_on_the_written_line() {
        let mut server = Server::new();
        let uri = "file:///tmp/ex_lsp.yag";
        let src = "def f(n: int) -> int:\n    ex f(1) == \"a\"\n    return n\n";
        let out = server.update(uri, src);
        let [Message::Notification(n)] = out.as_slice() else {
            panic!("one publish")
        };
        let diags = n.params["diagnostics"].as_array().unwrap();
        let e = diags.iter().find(|d| d["code"] == "E201").expect("E201");
        assert_eq!(e["range"]["start"]["line"], 1, "{e}");
        // The open buffer keeps its written text, not the appended `ex` functions.
        let got = server
            .symbols(&json!({ "textDocument": { "uri": uri } }))
            .unwrap();
        assert_eq!(got.as_array().unwrap().len(), 1, "{got}");
    }

    #[test]
    fn an_ex_pass_over_its_budget_keeps_the_written_diagnostics() {
        // 65 `ex` errors with a fix each run the example pass past its 64-candidate budget.
        let mut src = "def g(n: int) -> int | None:\n".to_owned();
        for k in 0..65 {
            src += &format!("    ex g({k}) + 1 == 2\n");
        }
        src += "    return n\n\ndef h() -> int:\n    return \"a\"\n";
        let mut server = Server::new();
        let out = server.update("file:///tmp/ex_budget_lsp.yag", &src);
        let [Message::Notification(n)] = out.as_slice() else {
            panic!("one publish")
        };
        let diags = n.params["diagnostics"].as_array().unwrap();
        let written = diags.iter().find(|d| d["code"] == "E201").expect("E201");
        assert_eq!(written["range"]["start"]["line"], 69, "{written}");
        let failed = diags.last().unwrap()["message"].as_str().unwrap();
        assert!(failed.starts_with("`ex` lines not checked") && failed.contains("budget"));
        assert_eq!(diags.len(), 2, "{diags:?}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_error_of_a_linked_module_points_to_its_own_file() {
        let at = Span {
            line: 3,
            col: 18,
            end_line: 3,
            end_col: 20,
        };
        let d = Diagnostic::error("E102", "/p/src/sib.yn", at, "f", "unclosed bracket");
        let other =
            |p: &str| (p == "/p/src/sib.yn").then(|| "a\nb\npub f() -> int = (1 +\n".to_owned());
        let v = diagnostic(
            &d,
            "file:///p/src/main.yn",
            "main\n",
            Encoding::Utf16,
            &other,
        );
        assert_eq!(v["range"]["start"], json!({"line": 0, "character": 0}));
        assert_eq!(v["message"], "/p/src/sib.yn: unclosed bracket");
        let related = &v["relatedInformation"][0]["location"];
        assert_eq!(related["uri"], "file:///p/src/sib.yn");
        assert_eq!(
            related["range"]["start"],
            json!({"line": 2, "character": 17})
        );
        let own = diagnostic(
            &Diagnostic::error("E102", "/p/src/main.yn", at, "f", "x"),
            "file:///p/src/main.yn",
            "a\nb\npub f() -> int = (1 +\n",
            Encoding::Utf16,
            &other,
        );
        assert_eq!(own["range"]["start"], json!({"line": 2, "character": 17}));
        assert_eq!(own["relatedInformation"], json!([]));
    }

    #[test]
    fn a_label_in_another_file_is_related_information_there() {
        let at = |line, col| Span {
            line,
            col,
            end_line: line,
            end_col: col + 4,
        };
        let mut d = Diagnostic::error("E220", "/p/src/main.yn", at(1, 1), "impl", "again")
            .with_label(at(1, 1), "here");
        d.labels.push(yan_diag::Label {
            file: "/p/src/traits.yn".into(),
            ..yan_diag::Label::new(at(2, 6), "first implemented")
        });
        let other = |p: &str| (p == "/p/src/traits.yn").then(|| "x\n😀 impl\n".to_owned());
        let v = diagnostic(
            &d,
            "file:///p/src/main.yn",
            "impl\n",
            Encoding::Utf16,
            &other,
        );
        let related = &v["relatedInformation"];
        assert_eq!(related[0]["location"]["uri"], "file:///p/src/main.yn");
        assert_eq!(related[1]["location"]["uri"], "file:///p/src/traits.yn");
        assert_eq!(
            related[1]["location"]["range"]["start"],
            json!({"line": 1, "character": 3})
        );
        assert_eq!(related[1]["message"], "first implemented");
        let v = diagnostic(
            &d,
            "file:///p/src/main.yn",
            "impl\n",
            Encoding::Utf16,
            &|_| None,
        );
        let start = &v["relatedInformation"][1]["location"]["range"]["start"];
        assert_eq!(*start, json!({"line": 1, "character": 5}));
    }

    #[test]
    fn a_panicking_handler_answers_with_i002() {
        let out = guarded(Some(RequestId::from(3)), || panic!("boom"));
        let [Message::Response(r)] = out.as_slice() else {
            panic!("{out:?}")
        };
        let e = &serde_json::to_value(r).unwrap()["error"];
        assert_eq!(e["code"], ErrorCode::InternalError as i32);
        assert!(e["message"].as_str().unwrap().starts_with("I002"), "{e}");
        let out = guarded(None, || panic!("boom"));
        assert!(
            matches!(out.as_slice(), [Message::Notification(n)] if n.method == "window/logMessage")
        );
        let _ = std::fs::remove_dir_all(".yan");
    }
}
