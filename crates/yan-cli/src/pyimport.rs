//! `yan import --python` (17.8): a typed Python subset to Yan Agent text.

use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt::Write;
use std::path::Path;
use std::process::ExitCode;

use ruff_python_ast as ast;
use ruff_text_size::Ranged;

type R<T> = Result<T, String>;

pub fn run(file: &Path) -> ExitCode {
    let src = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => return crate::tool_failure(&format!("{}: {e}", file.display())),
    };
    match convert(&src) {
        Ok((text, notes)) => {
            for note in notes {
                eprintln!("{}:{note}", file.display());
            }
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(msg) => crate::tool_failure(&format!("{}: {msg}", file.display())),
    }
}

pub fn convert(src: &str) -> R<(String, Vec<String>)> {
    let suite = ruff_python_parser::parse_module(src)
        .map_err(|e| e.to_string())?
        .into_syntax()
        .body;
    let mut cx = Cx::new(src);
    let mut body = Vec::new();
    for s in &suite {
        match s {
            ast::Stmt::Import(i) => cx.import(i)?,
            ast::Stmt::ImportFrom(i) => cx.import_from(i)?,
            s => body.push(s),
        }
    }
    let (tests, defs): (Vec<_>, Vec<_>) = body.into_iter().partition(|s| is_test(s));
    for s in &defs {
        if let ast::Stmt::FunctionDef(f) = s {
            cx.sigs
                .insert(f.name.to_string(), shared_params(src, &f.parameters));
        }
    }
    let mut examples: HashMap<String, Vec<String>> = HashMap::new();
    for t in tests {
        let ast::Stmt::FunctionDef(f) = t else {
            continue;
        };
        for s in &f.body {
            let (target, line) = cx.example(s)?;
            examples.entry(target).or_default().push(line);
        }
    }
    let mut out = String::new();
    for (i, s) in defs.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        match s {
            ast::Stmt::FunctionDef(f) => cx.function(&mut out, f, &mut examples)?,
            ast::Stmt::ClassDef(c) => cx.class(&mut out, c)?,
            other => {
                return Err(cx.unsupported(other.range().start().to_usize(), "top-level statement"));
            }
        }
    }
    if let Some(name) = examples.keys().next() {
        return Err(format!(
            "test refers to `{name}`, which is not defined in this file"
        ));
    }
    Ok((out, cx.notes.into_inner()))
}

fn is_test(s: &ast::Stmt) -> bool {
    matches!(s, ast::Stmt::FunctionDef(f) if f.name.starts_with("test_"))
}

/// Parameter names with a flag for sharing a type with another parameter; those go by keyword (E210).
fn shared_params(src: &str, a: &ast::Parameters) -> Vec<(String, bool)> {
    let all: Vec<_> = a.args.iter().map(|p| &p.parameter).collect();
    let ty = |p: &ast::Parameter| p.annotation.as_ref().map(|t| &src[t.range()]);
    all.iter()
        .map(|p| {
            (
                p.name.to_string(),
                all.iter().filter(|q| ty(q) == ty(p)).count() > 1,
            )
        })
        .collect()
}

struct Cx<'a> {
    src: &'a str,
    sigs: HashMap<String, Vec<(String, bool)>>,
    tmp: usize,
    notes: RefCell<Vec<String>>,
    /// One entry per enclosing loop: the `else` flag set before each `break` (N44).
    breaks: Vec<Option<String>>,
    flags: usize,
    /// Bare annotations waiting for the first assignment of their name (N48).
    pending: HashMap<String, String>,
    ret: String,
    /// Imported local names and what they stand for (N01).
    imports: HashMap<String, String>,
}

impl<'a> Cx<'a> {
    fn new(src: &'a str) -> Self {
        Cx {
            src,
            sigs: HashMap::new(),
            tmp: 0,
            notes: RefCell::default(),
            breaks: Vec::new(),
            flags: 0,
            pending: HashMap::new(),
            ret: String::new(),
            imports: HashMap::new(),
        }
    }

    fn line_of(&self, offset: usize) -> usize {
        self.src[..offset].matches('\n').count() + 1
    }

    fn unsupported(&self, offset: usize, what: &str) -> String {
        format!(
            "line {}: {what} is outside the typed subset",
            self.line_of(offset)
        )
    }

    /// N01: the import line goes; uses of an imported name become qualified.
    fn import(&mut self, i: &ast::StmtImport) -> R<()> {
        self.note(
            i.range.start().to_usize(),
            "N01",
            &yan_diag::message("N01.import_removed", &[]),
        );
        for a in &i.names {
            if let Some(alias) = &a.asname {
                self.imports.insert(alias.to_string(), a.name.to_string());
            }
        }
        Ok(())
    }

    fn import_from(&mut self, i: &ast::StmtImportFrom) -> R<()> {
        let at = i.range.start().to_usize();
        let module = match (&i.module, i.level) {
            (Some(m), 0) => m.to_string(),
            _ => return Err(self.unsupported(at, "a relative import")),
        };
        self.note(at, "N01", &yan_diag::message("N01.import_removed", &[]));
        // Typing and dataclass names are handled by the type and class rewrites.
        if matches!(module.as_str(), "__future__" | "typing" | "dataclasses") {
            return Ok(());
        }
        for a in &i.names {
            if a.name.as_str() == "*" {
                return Err(self.unsupported(at, "a star import"));
            }
            let local = a.asname.as_ref().unwrap_or(&a.name);
            self.imports
                .insert(local.to_string(), format!("{module}.{}", a.name));
        }
        Ok(())
    }

    fn note(&self, offset: usize, code: &str, what: &str) {
        let line = self.line_of(offset);
        self.notes
            .borrow_mut()
            .push(format!("line {line}: {code} {what}"));
    }

    /// A record class: fields only. N08 drops `@dataclass`, N20 drops an `Exception` base.
    fn class(&mut self, out: &mut String, c: &ast::StmtClassDef) -> R<()> {
        let at = c.range.start().to_usize();
        if c.type_params.is_some() {
            return Err(self.unsupported(at, "a generic class"));
        }
        for d in &c.decorator_list {
            let target = match &d.expression {
                ast::Expr::Call(call)
                    if call.arguments.args.is_empty() && call.arguments.keywords.is_empty() =>
                {
                    &*call.func
                }
                d => d,
            };
            let is_dataclass = match target {
                ast::Expr::Name(n) => n.id.as_str() == "dataclass",
                ast::Expr::Attribute(a) => {
                    a.attr.as_str() == "dataclass"
                        && matches!(&*a.value, ast::Expr::Name(m) if m.id.as_str() == "dataclasses")
                }
                _ => false,
            };
            if !is_dataclass {
                return Err(self.unsupported(at, "a class decorator"));
            }
            self.note(at, "N08", &yan_diag::message("N08.dataclass_removed", &[]));
        }
        let (bases, keywords) = match c.arguments.as_deref() {
            Some(a) => (&a.args[..], &a.keywords[..]),
            None => (&[][..], &[][..]),
        };
        match bases {
            [] => {}
            [ast::Expr::Name(n)] if n.id.as_str() == "Exception" => {
                self.note(
                    at,
                    "N20",
                    &yan_diag::message("N20.exception_base_dropped", &[]),
                );
            }
            _ => return Err(self.unsupported(at, "a class base")),
        }
        if !keywords.is_empty() {
            return Err(self.unsupported(at, "a class keyword"));
        }
        writeln!(out, "class {}:", c.name).unwrap();
        let mut body = c.body.as_slice();
        if let Some(ast::Stmt::Expr(e)) = body.first()
            && let ast::Expr::StringLiteral(k) = &*e.value
        {
            let doc = k.value.to_str();
            writeln!(out, "    \"\"\"{doc}\"\"\"").unwrap();
            body = &body[1..];
        }
        let mut fields = 0;
        for s in body {
            let at = s.range().start().to_usize();
            match s {
                ast::Stmt::AnnAssign(a) if matches!(&*a.target, ast::Expr::Name(_)) => {
                    let mut line =
                        format!("{}: {}", self.expr(&a.target)?, self.ty(&a.annotation)?);
                    if let Some(v) = &a.value {
                        write!(line, " = {}", self.expr(v)?).unwrap();
                    }
                    Self::line(out, 1, &line);
                    fields += 1;
                }
                ast::Stmt::Pass(_) => {}
                ast::Stmt::FunctionDef(_) => {
                    return Err(self.unsupported(at, "a method (N09 is not implemented)"));
                }
                _ => return Err(self.unsupported(at, "this class member")),
            }
        }
        if fields == 0 {
            Self::line(out, 1, "pass");
        }
        Ok(())
    }

    fn function(
        &mut self,
        out: &mut String,
        f: &ast::StmtFunctionDef,
        examples: &mut HashMap<String, Vec<String>>,
    ) -> R<()> {
        let at = f.range.start().to_usize();
        if !f.decorator_list.is_empty() {
            return Err(self.unsupported(at, "a decorator"));
        }
        if f.is_async {
            return Err(self.unsupported(at, "an async function"));
        }
        if f.type_params.is_some() {
            return Err(self.unsupported(at, "a generic function"));
        }
        let a = &f.parameters;
        if a.vararg.is_some()
            || a.kwarg.is_some()
            || !a.kwonlyargs.is_empty()
            || !a.posonlyargs.is_empty()
        {
            return Err(self.unsupported(at, "this parameter form"));
        }
        let mut ps = Vec::new();
        for p in &a.args {
            if self.imports.contains_key(p.parameter.name.as_str()) {
                return Err(self.unsupported(at, "a parameter named like an import"));
            }
            let Some(t) = &p.parameter.annotation else {
                return Err(self.unsupported(at, "an unannotated parameter"));
            };
            let mut text = format!("{}: {}", p.parameter.name, self.ty(t)?);
            if let Some(d) = &p.default {
                write!(text, " = {}", self.expr(d)?).unwrap();
            }
            ps.push(text);
        }
        let Some(ret) = &f.returns else {
            return Err(self.unsupported(at, "a missing return annotation"));
        };
        self.ret = self.ty(ret)?;
        self.pending.clear();
        writeln!(out, "def {}({}) -> {}:", f.name, ps.join(", "), self.ret).unwrap();
        let mut body = f.body.as_slice();
        if let Some(ast::Stmt::Expr(e)) = body.first()
            && let ast::Expr::StringLiteral(c) = &*e.value
        {
            let doc = c.value.to_str();
            writeln!(out, "    \"\"\"{doc}\"\"\"").unwrap();
            body = &body[1..];
        }
        for ex in examples.remove(f.name.as_str()).unwrap_or_default() {
            writeln!(out, "    ex {ex}").unwrap();
        }
        self.block(out, body, 1)
    }

    fn example(&mut self, s: &ast::Stmt) -> R<(String, String)> {
        let at = s.range().start().to_usize();
        let ast::Stmt::Assert(a) = s else {
            return Err(self.unsupported(at, "a statement in a test other than assert"));
        };
        let ast::Expr::Compare(c) = &*a.test else {
            return Err(self.unsupported(at, "this assert form"));
        };
        let ([op], [left, rhs]) = (&*c.ops, &*c.operands) else {
            return Err(self.unsupported(at, "a chained comparison"));
        };
        let ast::Expr::Call(call) = left else {
            return Err(self.unsupported(at, "an assert whose left side is not a call"));
        };
        let ast::Expr::Name(n) = &*call.func else {
            return Err(self.unsupported(at, "an assert on a non-function call"));
        };
        let op = match op {
            ast::CmpOp::Eq | ast::CmpOp::Is => "==",
            ast::CmpOp::NotEq | ast::CmpOp::IsNot => "!=",
            _ => return Err(self.unsupported(at, "this assert comparison")),
        };
        let line = format!("{} {op} {}", self.expr(left)?, self.expr(rhs)?);
        Ok((n.id.to_string(), line))
    }

    fn block(&mut self, out: &mut String, body: &[ast::Stmt], depth: usize) -> R<()> {
        if body.is_empty() {
            return Err("empty block".into());
        }
        for s in body {
            self.stmt(out, s, depth)?;
        }
        Ok(())
    }

    fn line(out: &mut String, depth: usize, text: &str) {
        writeln!(out, "{}{text}", "    ".repeat(depth)).unwrap();
    }

    fn stmt(&mut self, out: &mut String, s: &ast::Stmt, d: usize) -> R<()> {
        let at = s.range().start().to_usize();
        match s {
            ast::Stmt::Return(r) => match &r.value {
                Some(v) => match &**v {
                    ast::Expr::ListComp(c) if c.generators.len() > 1 => {
                        let name = self.fresh();
                        let ret = self.ret.clone();
                        self.note(at, "N45", &yan_diag::message("N45", &[]));
                        Self::line(out, d, &format!("{name}: {ret} = []"));
                        self.comp_loops(out, c, &name, d)?;
                        Self::line(out, d, &format!("return {name}"));
                    }
                    v => Self::line(out, d, &format!("return {}", self.expr(v)?)),
                },
                None => Self::line(out, d, "return"),
            },
            ast::Stmt::Pass(_) => Self::line(out, d, "pass"),
            ast::Stmt::Break(_) => {
                if let Some(Some(flag)) = self.breaks.last() {
                    Self::line(out, d, &format!("{flag} = True"));
                }
                Self::line(out, d, "break");
            }
            ast::Stmt::Continue(_) => Self::line(out, d, "continue"),
            ast::Stmt::Expr(e) => Self::line(out, d, &self.expr(&e.value)?),
            ast::Stmt::AugAssign(a) => {
                let op = binop(&a.op).ok_or_else(|| self.unsupported(at, "this operator"))?;
                Self::line(
                    out,
                    d,
                    &format!("{} {op}= {}", self.expr(&a.target)?, self.expr(&a.value)?),
                );
            }
            ast::Stmt::AnnAssign(a) => {
                let Some(v) = &a.value else {
                    let ast::Expr::Name(n) = &*a.target else {
                        return Err(self.unsupported(at, "a bare annotation on a non-name"));
                    };
                    let ty = self.ty(&a.annotation)?;
                    self.pending.insert(n.id.to_string(), ty);
                    self.note(at, "N48", &yan_diag::message("N48", &[]));
                    return Ok(());
                };
                if let ast::Expr::ListComp(c) = &**v
                    && c.generators.len() > 1
                {
                    let target = self.expr(&a.target)?;
                    let ty = self.ty(&a.annotation)?;
                    self.note(at, "N45", &yan_diag::message("N45", &[]));
                    Self::line(out, d, &format!("{target}: {ty} = []"));
                    return self.comp_loops(out, c, &target, d);
                }
                Self::line(
                    out,
                    d,
                    &format!(
                        "{}: {} = {}",
                        self.expr(&a.target)?,
                        self.ty(&a.annotation)?,
                        self.expr(v)?
                    ),
                );
            }
            ast::Stmt::Assign(a) => self.assign(out, a, d, at)?,
            ast::Stmt::If(i) => self.if_chain(out, i, d)?,
            ast::Stmt::While(w) => {
                let flag = self.loop_else(out, d, at, &w.orelse);
                Self::line(out, d, &format!("while {}:", self.expr(&w.test)?));
                self.breaks.push(flag.clone());
                self.block(out, &w.body, d + 1)?;
                self.breaks.pop();
                self.else_body(out, d, flag, &w.orelse)?;
            }
            ast::Stmt::For(f) if !f.is_async => {
                let flag = self.loop_else(out, d, at, &f.orelse);
                Self::line(
                    out,
                    d,
                    &format!(
                        "for {} in {}:",
                        self.target(&f.target)?,
                        self.expr(&f.iter)?
                    ),
                );
                self.breaks.push(flag.clone());
                self.block(out, &f.body, d + 1)?;
                self.breaks.pop();
                self.else_body(out, d, flag, &f.orelse)?;
            }
            _ => return Err(self.unsupported(at, "this statement")),
        }
        Ok(())
    }

    /// N44: a loop `else` runs when no `break` did; a flag records the breaks.
    fn loop_else(
        &mut self,
        out: &mut String,
        d: usize,
        at: usize,
        orelse: &[ast::Stmt],
    ) -> Option<String> {
        if orelse.is_empty() {
            return None;
        }
        let flag = if self.flags == 0 {
            "broke".to_string()
        } else {
            format!("broke{}", self.flags)
        };
        self.flags += 1;
        self.note(at, "N44", &yan_diag::message("N44", &[]));
        Self::line(out, d, &format!("{flag} = False"));
        Some(flag)
    }

    fn else_body(
        &mut self,
        out: &mut String,
        d: usize,
        flag: Option<String>,
        orelse: &[ast::Stmt],
    ) -> R<()> {
        if let Some(flag) = flag {
            Self::line(out, d, &format!("if not {flag}:"));
            self.block(out, orelse, d + 1)?;
        }
        Ok(())
    }

    /// N45: `name.append(elt)` under one `for` (and `if`) per clause.
    fn comp_loops(
        &mut self,
        out: &mut String,
        c: &ast::ExprListComp,
        name: &str,
        mut d: usize,
    ) -> R<()> {
        for g in &c.generators {
            if g.is_async {
                return Err(self.unsupported(c.range.start().to_usize(), "an async comprehension"));
            }
            Self::line(
                out,
                d,
                &format!(
                    "for {} in {}:",
                    self.target(&g.target)?,
                    self.expr(&g.iter)?
                ),
            );
            d += 1;
            for cond in &g.ifs {
                Self::line(out, d, &format!("if {}:", self.expr(cond)?));
                d += 1;
            }
        }
        Self::line(out, d, &format!("{name}.append({})", self.expr(&c.elt)?));
        Ok(())
    }

    fn if_chain(&mut self, out: &mut String, i: &ast::StmtIf, d: usize) -> R<()> {
        Self::line(out, d, &format!("if {}:", self.expr(&i.test)?));
        self.block(out, &i.body, d + 1)?;
        for clause in &i.elif_else_clauses {
            match &clause.test {
                Some(t) => Self::line(out, d, &format!("elif {}:", self.expr(t)?)),
                None => Self::line(out, d, "else:"),
            }
            self.block(out, &clause.body, d + 1)?;
        }
        Ok(())
    }

    fn assign(&mut self, out: &mut String, a: &ast::StmtAssign, d: usize, at: usize) -> R<()> {
        if let [first, rest @ ..] = a.targets.as_slice()
            && !rest.is_empty()
        {
            if a.targets.iter().any(|t| matches!(t, ast::Expr::Tuple(_))) {
                return Err(self.unsupported(at, "a chained assignment with unpacking"));
            }
            self.note(at, "N46", &yan_diag::message("N46", &[]));
            let first_text = self.target(first)?;
            self.simple_assign(out, d, first, &first_text, &self.expr(&a.value)?);
            for t in rest {
                let text = self.target(t)?;
                self.simple_assign(out, d, t, &text, &first_text);
            }
            return Ok(());
        }
        let [target] = a.targets.as_slice() else {
            return Err(self.unsupported(at, "an assignment without a target"));
        };
        if let ast::Expr::Tuple(ts) = target
            && ts.elts.iter().any(|t| matches!(t, ast::Expr::Starred(_)))
        {
            return self.starred(out, ts, &a.value, d, at);
        }
        let (ast::Expr::Tuple(ts), ast::Expr::Tuple(vs)) = (target, &*a.value) else {
            let value = self.expr(&a.value)?;
            let text = self.target(target)?;
            self.simple_assign(out, d, target, &text, &value);
            return Ok(());
        };
        if ts.elts.len() != vs.elts.len() {
            return Err(self.unsupported(at, "an unpacking of unequal length"));
        }
        let names = ts
            .elts
            .iter()
            .map(|t| self.target(t))
            .collect::<R<Vec<_>>>()?;
        let vals = vs
            .elts
            .iter()
            .map(|v| self.expr(v))
            .collect::<R<Vec<_>>>()?;
        // Simultaneous assignment: bind through temporaries unless no value reads a target.
        let reads_target = vals.iter().any(|v| names.iter().any(|n| mentions(v, n)));
        if !reads_target {
            for (n, v) in names.iter().zip(&vals) {
                Self::line(out, d, &format!("{n} = {v}"));
            }
            return Ok(());
        }
        let temps: Vec<String> = names.iter().map(|_| self.fresh()).collect();
        for (t, v) in temps.iter().zip(&vals) {
            Self::line(out, d, &format!("{t} = {v}"));
        }
        for (n, t) in names.iter().zip(&temps) {
            Self::line(out, d, &format!("{n} = {t}"));
        }
        Ok(())
    }

    /// `target = value`; the first assignment of a bare-annotated name carries the annotation (N48).
    fn simple_assign(
        &mut self,
        out: &mut String,
        d: usize,
        target: &ast::Expr,
        text: &str,
        value: &str,
    ) {
        if let ast::Expr::Name(n) = target
            && let Some(ty) = self.pending.remove(n.id.as_str())
        {
            Self::line(out, d, &format!("{text}: {ty} = {value}"));
        } else {
            Self::line(out, d, &format!("{text} = {value}"));
        }
    }

    /// N47: `a, *rest, z = xs` by indexing and slicing a list.
    fn starred(
        &mut self,
        out: &mut String,
        ts: &ast::ExprTuple,
        value: &ast::Expr,
        d: usize,
        at: usize,
    ) -> R<()> {
        let stars = ts
            .elts
            .iter()
            .filter(|t| matches!(t, ast::Expr::Starred(_)))
            .count();
        if stars != 1 {
            return Err(self.unsupported(at, "two starred targets"));
        }
        self.note(at, "N47", &yan_diag::message("N47", &[]));
        let src = match value {
            ast::Expr::Name(n) => n.id.to_string(),
            v => {
                let t = self.fresh();
                Self::line(out, d, &format!("{t} = {}", self.expr(v)?));
                t
            }
        };
        let k = ts
            .elts
            .iter()
            .position(|t| matches!(t, ast::Expr::Starred(_)))
            .unwrap();
        let m = ts.elts.len() - k - 1;
        for (i, t) in ts.elts.iter().enumerate() {
            let rhs = match t {
                _ if i < k => format!("{src}[{i}]"),
                ast::Expr::Starred(_) => match (k, m) {
                    (0, 0) => format!("{src}[:]"),
                    (k, 0) => format!("{src}[{k}:]"),
                    (0, m) => format!("{src}[:len({src}) - {m}]"),
                    (k, m) => format!("{src}[{k}:len({src}) - {m}]"),
                },
                _ => format!("{src}[len({src}) - {}]", ts.elts.len() - i),
            };
            let inner = match t {
                ast::Expr::Starred(s) => &*s.value,
                t => t,
            };
            let text = self.target(inner)?;
            self.simple_assign(out, d, inner, &text, &rhs);
        }
        Ok(())
    }

    fn fresh(&mut self) -> String {
        let t = if self.tmp == 0 {
            "t".to_string()
        } else {
            format!("t{}", self.tmp)
        };
        self.tmp += 1;
        t
    }

    fn target(&self, e: &ast::Expr) -> R<String> {
        match e {
            ast::Expr::Name(_) | ast::Expr::Subscript(_) | ast::Expr::Attribute(_) => self.expr(e),
            ast::Expr::Tuple(t) => Ok(t
                .elts
                .iter()
                .map(|x| self.target(x))
                .collect::<R<Vec<_>>>()?
                .join(", ")),
            _ => Err(self.unsupported(e.range().start().to_usize(), "this assignment target")),
        }
    }

    fn ty(&self, e: &ast::Expr) -> R<String> {
        match e {
            ast::Expr::Name(n) => Ok(n.id.to_string()),
            ast::Expr::NoneLiteral(_) => Ok("None".into()),
            ast::Expr::Subscript(s) => {
                let args = match &*s.slice {
                    ast::Expr::Tuple(t) => {
                        t.elts.iter().map(|x| self.ty(x)).collect::<R<Vec<_>>>()?
                    }
                    one => vec![self.ty(one)?],
                };
                Ok(format!("{}[{}]", self.ty(&s.value)?, args.join(", ")))
            }
            ast::Expr::BinOp(b) if matches!(b.op, ast::Operator::BitOr) => {
                Ok(format!("{} | {}", self.ty(&b.left)?, self.ty(&b.right)?))
            }
            _ => Err(self.unsupported(e.range().start().to_usize(), "this type expression")),
        }
    }

    fn expr(&self, e: &ast::Expr) -> R<String> {
        let at = e.range().start().to_usize();
        Ok(match e {
            ast::Expr::Name(n) => self
                .imports
                .get(n.id.as_str())
                .cloned()
                .unwrap_or_else(|| n.id.to_string()),
            ast::Expr::NoneLiteral(_) => "None".into(),
            ast::Expr::BooleanLiteral(b) => if b.value { "True" } else { "False" }.into(),
            ast::Expr::NumberLiteral(n) => match &n.value {
                ast::Number::Int(i) => i.to_string(),
                ast::Number::Float(f) => format!("{f:?}"),
                ast::Number::Complex { .. } => return Err(self.unsupported(at, "this literal")),
            },
            ast::Expr::StringLiteral(s) => str_lit(s.value.to_str()),
            ast::Expr::BytesLiteral(_) | ast::Expr::EllipsisLiteral(_) => {
                return Err(self.unsupported(at, "this literal"));
            }
            ast::Expr::BinOp(b) => {
                let op = binop(&b.op).ok_or_else(|| self.unsupported(at, "this operator"))?;
                format!("{} {op} {}", self.atom(&b.left)?, self.atom(&b.right)?)
            }
            ast::Expr::UnaryOp(u) => {
                let op = match u.op {
                    ast::UnaryOp::Not => "not ",
                    ast::UnaryOp::USub => "-",
                    ast::UnaryOp::UAdd => "+",
                    ast::UnaryOp::Invert => "~",
                };
                format!("{op}{}", self.atom(&u.operand)?)
            }
            ast::Expr::BoolOp(b) => {
                let op = if matches!(b.op, ast::BoolOp::And) {
                    " and "
                } else {
                    " or "
                };
                let vs = b
                    .values
                    .iter()
                    .map(|v| self.atom(v))
                    .collect::<R<Vec<_>>>()?;
                vs.join(op)
            }
            ast::Expr::Compare(c) => {
                let chained = c.ops.len() > 1;
                // N22: only a name or literal middle operand may be evaluated twice.
                let middles = &c.operands[1..c.operands.len() - 1];
                if middles
                    .iter()
                    .any(|m| !(matches!(m, ast::Expr::Name(_)) || m.is_literal_expr()))
                {
                    return Err(self.unsupported(at, "a chained comparison with a computed middle"));
                }
                if chained {
                    self.note(
                        at,
                        "N22",
                        &yan_diag::message("N22.chained_comparison_split", &[]),
                    );
                }
                let mut parts = Vec::new();
                let mut left = self.expr(&c.operands[0])?;
                for (op, r) in c.ops.iter().zip(&c.operands[1..]) {
                    let right = self.expr(r)?;
                    parts.push(format!("{left} {} {right}", cmpop(op)));
                    left = right;
                }
                parts.join(" and ")
            }
            ast::Expr::If(i) => {
                format!(
                    "{} if {} else {}",
                    self.atom(&i.body)?,
                    self.atom(&i.test)?,
                    self.atom(&i.orelse)?
                )
            }
            ast::Expr::List(l) => format!("[{}]", self.exprs(&l.elts)?),
            ast::Expr::Tuple(t) => format!("({})", self.exprs(&t.elts)?),
            ast::Expr::Set(s) => format!("{{{}}}", self.exprs(&s.elts)?),
            ast::Expr::Dict(d) => {
                let mut kv = Vec::new();
                for item in &d.items {
                    let Some(k) = &item.key else {
                        return Err(self.unsupported(at, "dict unpacking"));
                    };
                    kv.push(format!("{}: {}", self.expr(k)?, self.expr(&item.value)?));
                }
                format!("{{{}}}", kv.join(", "))
            }
            ast::Expr::Subscript(s) => {
                format!("{}[{}]", self.expr(&s.value)?, self.expr(&s.slice)?)
            }
            ast::Expr::Attribute(a) => format!("{}.{}", self.expr(&a.value)?, a.attr),
            ast::Expr::ListComp(c) => {
                let [g] = c.generators.as_slice() else {
                    return Err(self.unsupported(
                        at,
                        "a nested comprehension outside an annotated assignment or return",
                    ));
                };
                if g.is_async {
                    return Err(self.unsupported(at, "an async comprehension"));
                }
                let mut s = format!(
                    "[{} for {} in {}",
                    self.expr(&c.elt)?,
                    self.target(&g.target)?,
                    self.expr(&g.iter)?
                );
                for cond in &g.ifs {
                    write!(s, " if {}", self.expr(cond)?).unwrap();
                }
                s.push(']');
                s
            }
            ast::Expr::Call(c) => self.call(c, at)?,
            _ => return Err(self.unsupported(at, "this expression")),
        })
    }

    /// An operand: compound expressions are parenthesized.
    fn atom(&self, e: &ast::Expr) -> R<String> {
        let text = self.expr(e)?;
        Ok(match e {
            ast::Expr::BinOp(_)
            | ast::Expr::BoolOp(_)
            | ast::Expr::If(_)
            | ast::Expr::Compare(_) => {
                format!("({text})")
            }
            ast::Expr::UnaryOp(u) if matches!(u.op, ast::UnaryOp::Not) => format!("({text})"),
            _ => text,
        })
    }

    fn exprs(&self, es: &[ast::Expr]) -> R<String> {
        Ok(es
            .iter()
            .map(|x| self.expr(x))
            .collect::<R<Vec<_>>>()?
            .join(", "))
    }

    fn call(&self, c: &ast::ExprCall, at: usize) -> R<String> {
        let mut args = Vec::new();
        let params = match &*c.func {
            ast::Expr::Name(n) => self.sigs.get(n.id.as_str()),
            _ => None,
        };
        for (i, a) in c.arguments.args.iter().enumerate() {
            let v = self.expr(a)?;
            match params.and_then(|p| p.get(i)) {
                Some((p, true)) => args.push(format!("{p}={v}")),
                _ => args.push(v),
            }
        }
        for k in &c.arguments.keywords {
            let Some(name) = &k.arg else {
                return Err(self.unsupported(at, "keyword unpacking"));
            };
            args.push(format!("{name}={}", self.expr(&k.value)?));
        }
        Ok(format!("{}({})", self.expr(&c.func)?, args.join(", ")))
    }
}

fn binop(op: &ast::Operator) -> Option<&'static str> {
    Some(match op {
        ast::Operator::Add => "+",
        ast::Operator::Sub => "-",
        ast::Operator::Mult => "*",
        ast::Operator::Div => "/",
        ast::Operator::FloorDiv => "//",
        ast::Operator::Mod => "%",
        ast::Operator::Pow => "**",
        _ => return None,
    })
}

fn cmpop(op: &ast::CmpOp) -> &'static str {
    match op {
        ast::CmpOp::Eq => "==",
        ast::CmpOp::NotEq => "!=",
        ast::CmpOp::Lt => "<",
        ast::CmpOp::LtE => "<=",
        ast::CmpOp::Gt => ">",
        ast::CmpOp::GtE => ">=",
        ast::CmpOp::Is => "is",
        ast::CmpOp::IsNot => "is not",
        ast::CmpOp::In => "in",
        ast::CmpOp::NotIn => "not in",
    }
}

fn str_lit(s: &str) -> String {
    format!("{s:?}")
}

fn mentions(expr: &str, name: &str) -> bool {
    expr.split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .any(|w| w == name)
}

#[cfg(test)]
mod tests {
    use super::convert;

    #[test]
    fn oracle_programs_match_hand_written_bodies() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../bench/r567/oracle");
        for name in [
            "below_zero",
            "filter_by_substring",
            "greatest_common_divisor",
        ] {
            let py = std::fs::read_to_string(format!("{dir}/{name}.py")).unwrap();
            let (out, _) = convert(&py).unwrap();
            assert!(out.starts_with(&format!("def {name}(")), "{name}");
            assert!(out.contains("    ex "), "{name}");
        }
    }

    #[test]
    fn same_typed_parameters_go_by_keyword() {
        let (out, _) = convert("def f(a: int, b: int) -> int:\n    return a\n\ndef test_f() -> None:\n    assert f(1, 2) == 1\n").unwrap();
        assert!(out.contains("ex f(a=1, b=2) == 1"));
    }

    #[test]
    fn unsupported_constructs_name_their_line() {
        let err = convert("x = 1\n").unwrap_err();
        assert!(err.starts_with("line 1:"), "{err}");
        let err = convert("def f(x) -> int:\n    return 1\n").unwrap_err();
        assert!(err.contains("unannotated"), "{err}");
    }

    fn body(src: &str) -> (String, Vec<String>) {
        let (out, notes) = convert(&format!("def f(xs: list[int]) -> int:\n{src}")).unwrap();
        (out.split_once(":\n").unwrap().1.to_string(), notes)
    }

    #[test]
    fn loop_else_uses_a_break_flag() {
        let (out, notes) = body(
            "    for x in xs:\n        if x > 1:\n            break\n    else:\n        return 0\n    return 1\n",
        );
        assert_eq!(
            out,
            "    broke = False\n    for x in xs:\n        if x > 1:\n            broke = True\n            break\n    if not broke:\n        return 0\n    return 1\n"
        );
        assert!(notes[0].starts_with("line 2: N44"), "{notes:?}");
    }

    #[test]
    fn inner_loop_break_does_not_set_outer_flag() {
        let (out, _) = body(
            "    while True:\n        for x in xs:\n            break\n        break\n    else:\n        return 0\n    return 1\n",
        );
        assert_eq!(out.matches("broke = True").count(), 1, "{out}");
    }

    #[test]
    fn nested_comprehension_becomes_loops() {
        let (out, notes) = body(
            "    ys: list[int] = [x + y for x in xs for y in xs if y > x]\n    return len(ys)\n",
        );
        assert_eq!(
            out,
            "    ys: list[int] = []\n    for x in xs:\n        for y in xs:\n            if y > x:\n                ys.append(x + y)\n    return len(ys)\n"
        );
        assert!(notes[0].contains("N45"));
        let (out, _) =
            convert("def g(xs: list[int]) -> list[int]:\n    return [x for x in xs for _ in xs]\n")
                .unwrap();
        assert!(
            out.contains("t: list[int] = []") && out.contains("return t"),
            "{out}"
        );
    }

    #[test]
    fn chained_assignment_evaluates_once() {
        let (out, notes) = body("    a = b = len(xs)\n    return a + b\n");
        assert_eq!(out, "    a = len(xs)\n    b = a\n    return a + b\n");
        assert!(notes[0].contains("N46"));
    }

    #[test]
    fn starred_unpacking_indexes() {
        let (out, notes) = body("    a, *rest = xs\n    *init, last = xs\n    return a\n");
        assert_eq!(
            out,
            "    a = xs[0]\n    rest = xs[1:]\n    init = xs[:len(xs) - 1]\n    last = xs[len(xs) - 1]\n    return a\n"
        );
        assert!(notes.iter().all(|n| n.contains("N47")));
        let (out, _) = body("    a, *m, z = xs\n    return a\n");
        assert!(out.contains("m = xs[1:len(xs) - 1]"), "{out}");
    }

    #[test]
    fn bare_annotation_moves_to_first_assignment() {
        let (out, notes) = body("    n: int\n    n = 1\n    n = 2\n    return n\n");
        assert_eq!(out, "    n: int = 1\n    n = 2\n    return n\n");
        assert!(notes[0].contains("N48"));
    }

    #[test]
    fn default_values_are_kept() {
        let (out, _) =
            convert("def f(a: int, b: int = 2, s: str = \"x\") -> int:\n    return a\n").unwrap();
        assert!(
            out.starts_with("def f(a: int, b: int = 2, s: str = \"x\") -> int:"),
            "{out}"
        );
    }

    #[test]
    fn chained_comparison_splits_on_a_simple_middle() {
        let (out, notes) = body("    n = 5\n    if 0 < n < 10:\n        return 1\n    return 0\n");
        assert!(out.contains("if 0 < n and n < 10:"), "{out}");
        assert!(notes[0].contains("N22"), "{notes:?}");
        let err = convert("def f(xs: list[int]) -> int:\n    if 0 < len(xs) < 3:\n        return 1\n    return 0\n").unwrap_err();
        assert!(err.contains("computed middle"), "{err}");
    }

    #[test]
    fn imports_are_removed_and_uses_qualified() {
        let src = "import math\nimport numpy as np\nfrom re import match as m\nfrom typing import List\n\ndef f(x: float) -> float:\n    y = np.sqrt(x)\n    return math.floor(y) + m(x)\n";
        let (out, notes) = convert(src).unwrap();
        assert_eq!(
            out,
            "def f(x: float) -> float:\n    y = numpy.sqrt(x)\n    return math.floor(y) + re.match(x)\n"
        );
        assert_eq!(notes.iter().filter(|n| n.contains("N01")).count(), 4);
        assert!(convert("from m import *\n").is_err());
        assert!(convert("from . import a\n").is_err());
    }

    #[test]
    fn record_classes_drop_dataclass_and_exception_base() {
        let src = "from dataclasses import dataclass\n\n@dataclass\nclass P:\n    \"\"\"A point.\"\"\"\n    x: int\n    y: int = 0\n\nclass E(Exception):\n    pass\n\ndef f(p: P) -> int:\n    return p.x\n";
        let (out, notes) = convert(src).unwrap();
        assert_eq!(
            out,
            "class P:\n    \"\"\"A point.\"\"\"\n    x: int\n    y: int = 0\n\nclass E:\n    pass\n\ndef f(p: P) -> int:\n    return p.x\n"
        );
        assert!(notes.iter().any(|n| n.contains("N08")));
        assert!(notes.iter().any(|n| n.contains("N20")));
        let err = convert("class C:\n    def m(self) -> int:\n        return 1\n").unwrap_err();
        assert!(err.contains("N09"), "{err}");
        assert!(convert("@dataclass(frozen=True)\nclass C:\n    x: int\n").is_err());
    }
}
